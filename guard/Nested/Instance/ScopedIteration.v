(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionDeltaHeights TemplateStaged.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst PCUICTyping PCUICGuard.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape
  TemplateDirectListGuardSoundness TemplateThunkSoundness.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets ScopedFold
  ScopedDescent ScopedTransport ScopedFoldTrace ScopedCover.

Module ScopedIteration (Import Z : IZFU) (D : ScopedFold.FoldBase Z).
Module T := ScopedTransport.ScopedTransport Z D.
Module I := ScopedFoldTrace.ScopedFoldTrace Z D.
Module F := I.F.
Module C := ScopedCover.ScopedCover Z D.
Import D D.L F.Ls ThunkSoundness TemplateConversionContexts TemplateConversionTranslation.
Set Default Goal Selector "!".

(** Construct an annotated witness for the inspected bodies. The
    equations agree at arbitrary assignments, including before a typed
    recursive assignment has been obtained. *)
Fixpoint expose arities offset (t : term) :=
  match t with
  | tUp s r A => tUp s r (expose arities offset A)
  | tUpA T s f => tUpA T s (expose arities offset f)
  | tLambda na s r A B b => tLambda na s r A B (expose arities (S offset) b)
  | tLetIn _ _ value ty body _ =>
      if ScopedDescent.partial_call arities offset (PCUICToTemplate.trans value) (PCUICToTemplate.trans ty) &&
         negb (Ast.noccur_between 0 1 (PCUICToTemplate.trans body))
      then body{0 := value} else t
  | _ => t
  end.

Lemma erase_expose arities t : forall offset,
  PCUICToTemplate.trans (expose arities offset t) = ScopedDescent.expose arities offset (PCUICToTemplate.trans t).
Proof.
  induction t; intro offset; try reflexivity.
  - exact (IHt offset).
  - cbn [PCUICToTemplate.trans expose ScopedDescent.expose]. now rw IHt3.
  - cbn [PCUICToTemplate.trans expose ScopedDescent.expose]. destruct (_ && _); [|reflexivity].
    cbn [TemplateDeltaHeights.prepare_zeta]. unfold subst1. now rw trans_subst.
  - cbn [expose PCUICToTemplate.trans]. now destruct (PCUICToTemplate.trans t3).
  - destruct args; reflexivity.
  - destruct args; reflexivity.
  - destruct prim as [tag payload]. destruct tag; destruct payload; reflexivity.
  - exact (IHt2 offset).
Qed.

Lemma expose_eq g v arities t : forall offset γ,
  interp g v γ (expose arities offset t) ≡ interp g v γ t.
Proof.
  induction t; intros offset γ; try reflexivity.
  - exact (IHt offset γ).
  - cbn [expose interp]. destruct (Sort.is_propositional _); [reflexivity|].
    apply lam_ext; [reflexivity|]. intros x _. apply IHt3.
  - cbn [expose]. destruct (_ && _); [apply interp_subst0|reflexivity].
  - exact (IHt2 offset γ).
Qed.

Definition raw (mf : mfixpoint) := map template_erased_definition mf.
Definition inspected (mf : mfixpoint) :=
  let arities := rev (map (@TemplateBasicAst.rarg Ast.term) (raw mf)) in
  map (map_def (@id term) (expose arities 0)) mf.

Lemma erase_inspected mf : raw (inspected mf) = ScopedDescent.view (raw mf).
Proof.
  unfold inspected, ScopedDescent.view, raw. rw !map_map.
  apply map_ext. intro d. unfold template_erased_definition, map_def, TemplateBasicAst.map_def.
  cbn. now rw erase_expose.
Qed.

Lemma inspected_eq g v γ mf :
    T.same (T.equations g v γ (inspected mf)) (T.equations g v γ mf).
Proof.
  apply T.mapped; [intros; reflexivity|]. intros d vals. apply expose_eq.
Qed.

(** Expose the equations of a transported block at the annotated version of
    the scanned block. The callback sees the staged declarations and
    the original certificate at exactly the erasure it inspects. *)
Theorem with_scan {cf : checker_flags} {gc : GuardChecker} Σ g Γ mf
    (hp : @fix_prems cf ScopedDescent.policy Σ g Γ mf)
    (env : guard_environment (cf:=cf) Σ g) v γ (P : SProp) :
  satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
  (forall prefix ds original depth w δ,
    ∥ staged_declarations_translation prefix.(declarations) ds ∥ ->
    ScopedDescent.family Fix prefix original Σ.1 mf ->
    ScopedDescent.certificate depth ds (raw (inspected original)) ->
    T.revalued v w ->
    T.same (T.equations g v γ mf) (T.equations g w δ (inspected original)) ->
    T.maps (T.equations g w δ (inspected original)) ->
    P) -> P.
Proof.
  intros hv hγ solve. destruct hp.2.1 as [prefix [original [ds [staged [evidence path]]]]].
  destruct evidence as [depth [_ [_ cert]]].
  destruct (T.pull_family g _ _ _ _ (ge_ok _ _ env) path v γ) as [w [δ [vw e]]].
  assert (same : T.same (T.equations g v γ mf) (T.equations g w δ (inspected original))).
  { exact (T.compose _ _ _ e (T.reverse _ _ (inspected_eq _ _ _ _))). }
  refine (solve prefix ds original depth w δ staged path _ vw same _).
  - rw erase_inspected. exact cert.
  - exact (T.pull_maps _ _ same (T.ordinary_maps g _ _ _ hp _ _ hv hγ)).
Qed.

(** A single invocation may traverse several fields and force thunks.
    The same bound works for every child, including across members. *)
Lemma call_mass depth ds defs (cert : ScopedDescent.certificate depth ds defs) a b :
  DirectListSoundness.block_call force defs a b -> mass a < mass b.
Proof.
  intro edge. have lt := ScopedDescent.decreasing _ _ _ cert force a b edge.
  clear edge. induction lt as [x y step|x y z _ ih _ ih'].
  - destruct step as [i k u args x mem|f n v applied].
    + cbn [mass]. fold total. have h := field_lt _ _ mem. lia.
    + exact (force_lt _ _ _ applied).
  - exact (Nat.lt_trans _ _ _ ih ih').
Qed.

Section Stabilization.
Context {A J : Set} (nodes : A -> SProp) (answers : A -> ZFSet)
    (render : J -> Ast.term) (rep : A -> J -> SProp)
    depth ds defs (cert : ScopedDescent.certificate depth ds defs)
    (step : A -> (A -> ZFSet) -> ZFSet).
Definition total_table (r : A -> ZFSet) := forall t, nodes t -> r t ∈ answers t.
Definition local_on_calls :=
  forall t j, nodes t -> rep t j -> forall r s, total_table r -> total_table s ->
    (forall c w, nodes c -> rep c w ->
      DirectListSoundness.block_call force defs (render w) (render j) -> r c ≡ s c) ->
    step t r ≡ step t s.

Context (preserves : forall r, total_table r -> total_table (fun t => step t r))
    (local : local_on_calls).
Fixpoint run n (r : A -> ZFSet) :=
  match n with
  | 0 => r
  | S k => fun t => step t (run k r)
  end.

Lemma run_total n r : total_table r -> total_table (run n r).
Proof. intro ok. induction n; [exact ok|exact (preserves _ IHn)]. Qed.

(** The bound depends only on the rendered major. No decidable equality
    of semantic nodes or global choice of representatives is required. *)
Lemma stable n : forall m t j, nodes t -> rep t j ->
    mass (render j) < n -> mass (render j) < m ->
    forall r s, total_table r -> total_table s -> run n r t ≡ run m s t.
Proof.
  induction n as [|n ih]; intros [|m] t j ht hj hn hm r s hr hs; try lia.
  apply (local t j ht hj _ _ (run_total n r hr) (run_total m s hs)).
  intros c w hc hw edge. have lt := call_mass _ _ _ cert _ _ edge.
  exact (ih m c w hc hw ltac:(lia) ltac:(lia) r s hr hs).
Qed.

Context (represented : forall t, nodes t -> exS J (rep t))
  (seed : A -> ZFSet) (initial : total_table seed).
Definition eventually t x := exS nat (fun n => forall m, n <= m -> x ≡ run m seed t).
Definition limit t := read_value (eventually t).

Lemma limit_at t j (ht : nodes t) (hj : rep t j) n :
  mass (render j) < n -> limit t ≡ run n seed t.
Proof.
  intro hn. apply read_value_eq. split.
  - exists n. intros m le. exact (stable n m t j ht hj hn ltac:(lia) _ _ initial initial).
  - intros y [m later].
    exact (trans (stable n (n+m) t j ht hj hn ltac:(lia) _ _ initial initial)
      (sym (later (n+m) ltac:(lia)))).
Qed.

Lemma limit_total : total_table limit.
Proof.
  intros t ht. destruct (represented _ ht) as [j hj].
  exact (transpS (fun z => z ∈ answers t) (sym (limit_at _ _ ht hj _ (Nat.lt_succ_diag_r _)))
    (run_total _ _ initial _ ht)).
Qed.

Lemma limit_eq t (ht : nodes t) : limit t ≡ step t limit.
Proof.
  destruct (represented _ ht) as [j hj].
  refine (trans (limit_at _ _ ht hj _ (Nat.lt_succ_diag_r _)) _).
  apply (local t j ht hj _ _ (run_total _ _ initial) limit_total).
  intros c w hc hw edge. exact (sym (limit_at _ _ hc hw _ (call_mass _ _ _ cert _ _ edge))).
Qed.

Lemma limit_unique r (hr : total_table r) (eq : forall t, nodes t -> r t ≡ step t r) :
  forall t, nodes t -> r t ≡ limit t.
Proof.
  assert (fixed : forall n t, nodes t -> r t ≡ run n r t).
  { induction n as [|n ih]; intros t ht; [reflexivity|].
    destruct (represented _ ht) as [j hj].
    refine (trans (eq _ ht) (local _ _ ht hj _ _ hr (run_total n r hr) _)).
    intros c w hc _ _. exact (ih c hc). }
  intros t ht. destruct (represented _ ht) as [j hj].
  have bound := Nat.lt_succ_diag_r (mass (render j)).
  exact (trans (fixed _ _ ht) (trans (stable _ _ _ _ ht hj bound bound _ _ hr initial)
    (sym (limit_at _ _ ht hj _ bound)))).
Qed.
End Stabilization.

(** Use the actual annotated bodies throughout. Only values on typed
    recursive assignments are inspected, so ordinary typing supplies
    the preservation premise even for mutually dependent result types. *)
Section Block.
Context (g : genv) (v : valuation) (γ : nat -> ZFSet) (mf : mfixpoint)
  (ar : nat -> nat)
  (rel : forall k, k < #|mf| -> FixShape.relprods (ar k) (fdty mf k))
  (heads : forall k, k < #|mf| -> headok g v γ (fdty mf k))
  (typed : T.maps (T.equations g v γ mf)).
Let nodes := fnodes g v γ mf ar.
Let answers := fconcl g v γ mf ar.

Lemma table_members r : total_table nodes answers r ->
    forall i, i < #|mf| -> nth i (fvals g v γ mf ar r) ∅ ∈ interp g v γ (fdty mf i).
Proof.
  intros hr i hi. rw (nth_fvals _ _ _ _ _ _ _ hi).
  apply curn_in; [exact (rel _ hi)|exact (heads _ hi)|].
  intros e h. exact (hr _ (fnodes_intro _ _ _ _ _ _ _ hi h)).
Qed.

(** Evaluate the scanned source at the final typed assignment. Its
    signatures need neither a second typing derivation nor a new
    product decomposition. All observations use the final types. *)
Definition observe (Q : T.system) (t : fnode) r :=
  uncn (ar t.1) (fdty mf t.1)
    (nth t.1 (T.bodies Q) (fun _ => ∅) (List.rev (fvals g v γ mf ar r))) t.2.

Let system := T.equations g v γ mf.
Let step := observe system.
Let vals := fvals g v γ mf ar.

(** The inspected source may live in a different context, where a typing
    derivation for its signatures is unavailable. It suffices to type the
    curried tables, which can also be done directly for unary products. *)
Section Curried.
Context (members : forall r, total_table nodes answers r ->
    forall i, i < #|mf| -> nth i (vals r) ∅ ∈ interp g v γ (fdty mf i)).

Lemma table_typed r : total_table nodes answers r ->
    forall k, k < #|mf| -> nth k (vals r) ∅ ∈ nth k (T.types system) ∅.
Proof.
  intros hr k hk. unfold system. cbn [T.equations T.types].
  rw (nth_tys g v γ mf k hk). exact (members _ hr _ hk).
Qed.

Lemma result_typed r : total_table nodes answers r ->
    forall k, k < #|mf| ->
    nth k (T.bodies system) (fun _ => ∅) (List.rev (vals r)) ∈ interp g v γ (fdty mf k).
Proof.
  intros hr k hk. rw -(nth_tys g v γ mf k hk).
  exact (typed _ (length_fvals _ _ _ _ _ r) (table_typed _ hr) _ hk).
Qed.

Lemma step_total r : total_table nodes answers r ->
    total_table nodes answers (fun t => step t r).
Proof.
  intros hr t ht. destruct (fnodes_inv _ _ _ _ _ _ ht) as [hk [he]].
  exact (uncn_in g v _ _ _ _ _ (rel _ hk) (result_typed _ hr _ hk) he).
Qed.

Lemma observed_local {J : Set} (render : J -> Ast.term) (rep : fnode -> J -> SProp)
    defs Q (same : T.same system Q) :
    local_on_calls nodes answers render rep defs (observe Q) ->
    local_on_calls nodes answers render rep defs step.
Proof.
  intros local t j ht hj r s hr hs agree.
  have e a : step t a ≡ observe Q t a :=
    fequal (fun u => uncn (ar t.1) (fdty mf t.1) u t.2)
      (sndS (sndS same) t.1 (List.rev (vals a))).
  exact (trans (e r) (trans (local _ _ ht hj r s hr hs agree) (sym (e s)))).
Qed.

Definition tabulate (l : list ZFSet) (t : fnode) :=
  uncn (ar t.1) (fdty mf t.1) (nth t.1 l ∅) t.2.

Lemma tabulate_total l :
    (forall k, k < #|mf| -> nth k l ∅ ∈ interp g v γ (fdty mf k)) ->
    total_table nodes answers (tabulate l).
Proof.
  intros mem t ht. destruct (fnodes_inv _ _ _ _ _ _ ht) as [hk [he]].
  exact (uncn_in g v _ _ _ _ _ (rel _ hk) (mem _ hk) he).
Qed.

(** The whole-body equation commutes with currying on typed
    assignments. No syntactic lambda prefix is required. *)
Lemma fixed_table V (total : total_table nodes answers V)
    (fixed : forall t, nodes t -> V t ≡ step t V)
    (unique : forall r, total_table nodes answers r ->
      (forall t, nodes t -> r t ≡ step t r) -> forall t, nodes t -> r t ≡ V t) :
    exS (list ZFSet) (uniqueS (T.solves system)).
Proof.
  exists (vals V). split.
  - split.
    + exact (eqS_of_eq _ _ (length_fvals g v γ mf ar V)).
    + intros k hk. split; [exact (table_typed _ total _ hk)|].
      apply (uncn_funext g v (ar k) (fdty mf k) γ _ _
        (rel _ hk) (members _ total _ hk) (result_typed _ total _ hk)).
      intros e he. unfold vals. rw (nth_fvals _ _ _ _ _ _ _ hk).
      refine (trans (uncn_curn _ _ _ _ _ _ _ (rel _ hk) he) _).
      exact (fixed (k,e) (fnodes_intro _ _ _ _ _ _ _ hk he)).
  - intros l [size eq]. apply (eqS_nat_elim _ _ _ size). intros len.
    assert (mem : forall k, k < #|mf| -> nth k l ∅ ∈ interp g v γ (fdty mf k)).
    { intros k hk. rw -(nth_tys g v γ mf k hk). exact (fstS (eq k hk)). }
    assert (eta : vals (tabulate l) ≡ l).
    { unfold vals. apply list_eqS_nth; [rw length_fvals; symmetry; exact len|].
      intros k hk. rw length_fvals in hk. rw (nth_fvals _ _ _ _ _ _ _ hk).
      exact (curn_uncn _ _ _ _ _ _ (rel _ hk) (mem _ hk)). }
    assert (sol : forall t, nodes t -> tabulate l t ≡ step t (tabulate l)).
    { intros t ht. destruct (fnodes_inv _ _ _ _ _ _ ht) as [hk _].
      refine (fequal (fun u => uncn (ar t.1) (fdty mf t.1) u t.2) _).
      exact (trans (sndS (eq _ hk))
        (fequal (fun l' => nth t.1 (T.bodies system) (fun _ => ∅) (List.rev l')) (sym eta))). }
    refine (trans _ eta). unfold vals. apply list_eqS_nth; [rw !length_fvals; reflexivity|].
    intros k hk. rw length_fvals in hk. rw !nth_fvals; try exact hk.
    apply curn_ext. intros e he.
    exact (sym (unique _ (tabulate_total _ mem) sol (k,e) (fnodes_intro _ _ _ _ _ _ _ hk he))).
Qed.

Theorem iterated_curried {J : Set} (render : J -> Ast.term) (rep : fnode -> J -> SProp)
    depth ds defs (cert : ScopedDescent.certificate depth ds defs)
    (represented : forall t, nodes t -> exS J (rep t))
    (local : local_on_calls nodes answers render rep defs step)
    (inhabited : exS (list ZFSet) (fun l =>
      #|l| ≡ #|mf| ∧ forall k, k < #|mf| -> nth k l ∅ ∈ interp g v γ (fdty mf k))) :
    exS (list ZFSet) (uniqueS (fix_sol #|mf| (fix_tys g v γ mf) (fix_bods g v γ mf))).
Proof.
  destruct inhabited as [l [_ mem]].
  pose (r := tabulate l).
  have hr := tabulate_total _ mem.
  exact (fixed_table (limit step r)
    (limit_total _ _ _ _ _ _ _ cert _ step_total local represented _ hr)
    (limit_eq _ _ _ _ _ _ _ cert _ step_total local represented _ hr)
    (limit_unique _ _ _ _ _ _ _ cert _ step_total local represented _ hr)).
Qed.

End Curried.

Definition iterated_solution {J : Set} := @iterated_curried table_members J.

(** A partial computation can give the first total table as well as
    locality. Its values on invalid assignments need never agree with
    evaluation of the annotated term. *)
Theorem from_trace {J : Set} (render : J -> Ast.term) (rep : fnode -> J -> SProp)
    depth ds defs (cert : ScopedDescent.certificate depth ds defs)
    Q (same : T.same system Q) (partial : fnode -> (fnode -> ZFSet) -> ZFSet)
    (represented : forall t, nodes t -> exS J (rep t))
    (trace : forall t j, nodes t -> rep t j ->
      I.M.trace render nodes answers rep defs j (answers t) (partial t) (observe Q t)) :
    exS (list ZFSet) (uniqueS (T.solves system)).
Proof.
  have cover := C.certified_cover nodes answers render rep defs partial (observe Q)
    represented trace depth ds cert.
  pose (V := F.F.solution nodes answers partial).
  have total : total_table nodes answers V :=
    fun t ht => fstS (F.F.solution_step nodes answers partial t (cover t ht)).
  assert (agree : forall r, total_table nodes answers r ->
    forall t, nodes t -> partial t r ≡ step t r).
  { intros r hr t ht. refine (trans
      (I.M.guarded_agreement render nodes answers rep defs partial (observe Q)
        represented trace r hr t ht) _).
    exact (fequal (fun u => uncn (ar t.1) (fdty mf t.1) u t.2)
      (sym (sndS (sndS same) t.1 (List.rev (vals r))))). }
  refine (fixed_table table_members V total _ _).
  - intros t ht. exact (trans (sndS (F.F.solution_step nodes answers partial t (cover t ht)))
      (agree V total t ht)).
  - intros r hr eq t ht. refine (F.F.solution_unique nodes answers partial r _ t (cover t ht)).
    intros c hc. exact (trans (eq c hc) (sym (agree r hr c hc))).
Qed.
End Block.

(** For accepted blocks with this locality property, simultaneous
    inhabitation is both necessary and sufficient. The seed can be
    arbitrary, with no equation or compatibility between members. *)
Theorem scoped_iff {cf : checker_flags} {gc : GuardChecker} Σ g Γ mf
    (hp : @fix_prems cf ScopedDescent.policy Σ g Γ mf)
    (env : guard_environment (cf:=cf) Σ g) v γ (hv : satisfies v (global_ext_constraints Σ)) (hγ : sat_ctx g v γ Γ)
    (ar : nat -> nat)
    (rel : forall k, k < #|mf| -> FixShape.relprods (ar k) (fdty mf k))
    {J : Set} (render : J -> Ast.term) (rep : fnode -> J -> SProp)
    (represented : forall t, fnodes g v γ mf ar t -> exS J (rep t))
    (local : forall prefix ds original depth w δ,
      ∥ staged_declarations_translation prefix.(declarations) ds ∥ ->
      ScopedDescent.family Fix prefix original Σ.1 mf ->
      ScopedDescent.certificate depth ds (raw (inspected original)) ->
      T.revalued v w ->
      T.same (T.equations g v γ mf) (T.equations g w δ (inspected original)) ->
      T.maps (T.equations g w δ (inspected original)) ->
      local_on_calls (fnodes g v γ mf ar) (fconcl g v γ mf ar) render rep
        (raw (inspected original)) (observe g v γ mf ar (T.equations g w δ (inspected original)))) :
    exS (list ZFSet) (uniqueS (fix_sol #|mf| (fix_tys g v γ mf) (fix_bods g v γ mf))) ↔
    exS (list ZFSet) (fun l =>
      #|l| ≡ #|mf| ∧ forall k, k < #|mf| -> nth k l ∅ ∈ interp g v γ (fdty mf k)).
Proof.
  split.
  - intros [l [[len ty] _]]. exists l. split; [exact len|].
    intros k hk. rw -(nth_tys g v γ mf k hk). exact (fstS (ty k hk)).
  - intro seed.
    refine (with_scan _ _ _ _ hp env v γ _ hv hγ _).
    intros prefix ds original depth w δ staged path cert vw same maps.
    have heads := ordinary_fix_headok Σ g (fun Δ b U => @typing cf ScopedDescent.policy Σ Δ b U)
        Γ mf hp.2.2.1 v γ hv hγ.
    have typed := T.ordinary_maps g _ _ _ hp _ _ hv hγ.
    exact (iterated_solution g v γ mf ar rel heads typed render rep _ _ _ cert represented
      (observed_local g v γ mf ar render rep _ _ same
        (local _ _ _ _ _ _ staged path cert vw same maps)) seed).
Qed.

(** Use the certified source to solve a transformed block without
    assuming an inhabitant of any member signature. The trace is for
    the scanned term at the source valuation. All domains and results
    are those of the final block. *)
Theorem scoped_trace {cf : checker_flags} {gc : GuardChecker} Σ g Γ mf
    (hp : @fix_prems cf ScopedDescent.policy Σ g Γ mf)
    (env : guard_environment (cf:=cf) Σ g) v γ
    (hv : satisfies v (global_ext_constraints Σ)) (hγ : sat_ctx g v γ Γ)
    (ar : nat -> nat)
    (rel : forall k, k < #|mf| -> FixShape.relprods (ar k) (fdty mf k))
    {J : Set} (render : J -> Ast.term) (rep : fnode -> J -> SProp)
    (represented : forall t, fnodes g v γ mf ar t -> exS J (rep t))
    (trace : forall prefix ds original depth w δ,
      ∥ staged_declarations_translation prefix.(declarations) ds ∥ ->
      ScopedDescent.family Fix prefix original Σ.1 mf ->
      ScopedDescent.certificate depth ds (raw (inspected original)) ->
      T.revalued v w ->
      T.same (T.equations g v γ mf) (T.equations g w δ (inspected original)) ->
      T.maps (T.equations g w δ (inspected original)) ->
      exS (fnode -> (fnode -> ZFSet) -> ZFSet) (fun partial =>
        forall t j, fnodes g v γ mf ar t -> rep t j ->
        I.M.trace render (fnodes g v γ mf ar) (fconcl g v γ mf ar) rep
          (raw (inspected original)) j (fconcl g v γ mf ar t) (partial t)
          (observe g v γ mf ar (T.equations g w δ (inspected original)) t))) :
    exS (list ZFSet) (uniqueS (fix_sol #|mf| (fix_tys g v γ mf) (fix_bods g v γ mf))).
Proof.
  refine (with_scan _ _ _ _ hp env v γ _ hv hγ _).
  intros prefix ds original depth w δ staged path cert vw same maps.
  destruct (trace _ _ _ _ _ _ staged path cert vw same maps) as [partial tr].
  have heads := ordinary_fix_headok Σ g (fun Δ b U => @typing cf ScopedDescent.policy Σ Δ b U)
      Γ mf hp.2.2.1 v γ hv hγ.
  exact (from_trace g v γ mf ar rel heads (T.ordinary_maps g _ _ _ hp _ _ hv hγ)
    render rep depth ds _ cert _ same partial represented tr).
Qed.

(** A trace provides both totality and locality of the original
    evaluation. The result bound applies to the actual bodies, even
    if the trace uses a different computation on partial tables. *)
Section Traced.
Context {A J : Set} (nodes : A -> SProp) (answers : A -> ZFSet)
    (render : J -> Ast.term) (rep : A -> J -> SProp)
    depth ds defs (cert : ScopedDescent.certificate depth ds defs)
    (partial step : A -> (A -> ZFSet) -> ZFSet)
    (represented : forall t, nodes t -> exS J (rep t))
    (trace : forall t j, nodes t -> rep t j ->
      I.M.trace render nodes answers rep defs j (answers t) (partial t) (step t)).
Lemma trace_locality : local_on_calls nodes answers render rep defs step.
Proof.
  intros t j ht hj r s hr hs agree.
  have tr := trace _ _ ht hj.
  refine (trans (sym (sndS (I.M.trace_total _ _ _ _ _ _ _ _ _ tr r hr))) _).
  refine (trans _ (sndS (I.M.trace_total _ _ _ _ _ _ _ _ _ tr s hs))).
  exact (sndS (I.M.trace_local _ _ _ _ _ _ _ _ _ tr r s
    (fun c w hc hw edge => mkAndS (hr c hc) (agree c w hc hw edge)))).
Qed.

Theorem trace_stable n m t j : nodes t -> rep t j ->
    mass (render j) < n -> mass (render j) < m ->
    forall r s, total_table nodes answers r -> total_table nodes answers s ->
      run step n r t ≡ run step m s t.
Proof.
  refine (stable _ _ _ _ _ _ _ cert step _ trace_locality n m t j).
  intros r hr u hu. destruct (represented _ hu) as [w hw].
  destruct (I.M.trace_total _ _ _ _ _ _ _ _ _ (trace _ _ hu hw) r hr) as [mem e].
  exact (transpS (fun z => z ∈ answers u) e mem).
Qed.
End Traced.

End ScopedIteration.
