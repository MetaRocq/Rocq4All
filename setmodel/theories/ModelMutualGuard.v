(* Distributed under the terms of the MIT license. *)
(** Mutual nested recursion. A call records the callee and its entire
    argument telescope. Only the major is used to prove termination. *)
From Stdlib Require Import ssreflect Bool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPositivityDefault
  PCUICGuardSpecification.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations TemplateStaged.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape
  PCUICStructuralGuard TemplateDirectListGuardSoundness TemplateThunkSoundness.
From MetaRocq.SafeChecker.GuardChecker Require TemplateMixedGuard.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets ModelInterp
  ModelFix ModelSound NestedFixedPoint ModelGlobalGuard.

Module ModelMutualGuard (Import Z : IZFU) (Import C : ChoiceOp Z).
Module G := ModelGlobalGuard.ModelGlobalGuard Z C.
Module M := TemplateMixedGuard.
Import G.W G.W.L.
Set Default Goal Selector "!".

Definition erased defs := map template_erased_definition defs.
Definition checked (Γ : context) ds defs :=
  let r := M.checked_dispatch #|Γ| ds (erased defs) in
  r = M.ConstructorPath \/ r = M.ListCallback.

(** A minor consumes a heterogeneous sequence of recursive answers.
    The order, multiplicities and target indices can depend on the caller
    and all its arguments. The empty sequence covers terminal branches. *)
Fixpoint answers_fit (B : fnode -> ZFSet) (cs : list fnode) (ys : list ZFSet) : SProp :=
  match cs, ys with
  | [], [] => TrueS
  | c::cs', y::ys' => y ∈ B c ∧ answers_fit B cs' ys'
  | _, _ => FalseS
  end.

Inductive witness (P : Ast.term -> SProp) : SProp :=
| witnessed (t : Ast.term) : P t -> witness P.

Inductive holds (P : Prop) : SProp :=
| proven : P -> holds P.

Section Calls.
Context (D : fnode -> SProp) (B : fnode -> ZFSet) (defs : mfixpoint)
  (rep : fnode -> Ast.term -> SProp)
  (calls : fnode -> list fnode) (minor : fnode -> list ZFSet -> ZFSet).

Definition step t (r : fnode -> ZFSet) := minor t (map r (calls t)).

Definition local_rules : SProp :=
  (forall t, D t -> witness (rep t)) ∧
  (forall t major, D t -> rep t major ->
    forall c, In c (calls t) -> D c ∧ witness (fun child =>
      rep c child ∧ holds (DirectListSoundness.block_call ThunkSoundness.force
        (erased defs) child major))) ∧
  (forall t, D t -> forall ys, answers_fit B (calls t) ys -> minor t ys ∈ B t).

Lemma answers_local cs (r s : fnode -> ZFSet) :
  (forall c, In c cs -> r c ∈ B c ∧ r c ≡ s c) ->
  answers_fit B cs (map r cs) ∧ map r cs ≡ map s cs.
Proof.
  induction cs as [|c cs ih]; intro h; cbn.
  - split; [exact ttS|reflexivity].
  - destruct (h c (or_introl eq_refl)) as [typed eq].
    destruct (ih (fun u hu => h u (or_intror hu))) as [rest same].
    split; [now split|exact (fequal2 cons eq same)].
Qed.
Theorem covered Γ ds :
  checked Γ ds defs -> local_rules ->
  nested_le D (nested_lfp (determined D B step)).
Proof.
  intros ok [total [edges typed]] t dt.
  destruct (M.direct_certificate _ _ _ ok) as [_ [_ [_ wf]]].
  destruct (total t dt) as [major hmajor].
  pose (X := nested_lfp (determined D B step)).
  assert (by_major : forall v, Acc (DirectListSoundness.block_call ThunkSoundness.force
    (erased defs)) v -> forall u, D u -> rep u v -> X u).
  { intros v acc. induction acc as [v _ ih]. intros u du hu.
    apply (nested_lfp_closed _ (determined_mono D B step)).
    split; [exact du|]. intros r s local.
    assert (answers : forall c, In c (calls u) -> r c ∈ B c ∧ r c ≡ s c).
    { intros c mem. destruct (edges u v du hu c mem) as [dc [child [hc [edge]]]].
      exact (local c (ih child edge c dc hc)). }
    destruct (answers_local _ r s answers) as [fit same].
    split; [exact (typed u du _ fit)|exact (fequal (minor u) same)]. }
  exact (by_major major (wf major) t dt hmajor).
Qed.
End Calls.
Section Equations.
Context (g : genv) (v : valuation) (γ : nat -> ZFSet) (defs : mfixpoint)
  (m : nat -> nat) (inner : nat -> term).
Let D := fnodes g v γ defs m.
Let B := fconcl g v γ defs m.

(** Interpret a cross-call by looking up its own curried function and
    consuming its own telescope, independently of the caller's arity. *)
Definition invoke (l : list ZFSet) (c : fnode) :=
  uncn (m c.1) (fdty defs c.1) (nth c.1 l ∅) c.2.

Lemma invoke_fvals (rel : forall k, k < #|defs| -> relprods (m k) (fdty defs k))
    r c : D c -> invoke (fvals g v γ defs m r) c ≡ r c.
Proof.
  destruct c as [k e]. unfold D, fnodes, invoke. cbn [fst snd].
  destruct (k <? #|defs|) eqn:bound; [|intros []].
  apply Nat.ltb_lt in bound. intro he.
  rw nth_fvals; [exact bound|]. exact (uncn_curn _ _ _ _ _ _ _ (rel k bound) he).
Qed.

Definition table_ok (l : list ZFSet) : SProp :=
  forall k, k < #|defs| -> nth k l ∅ ∈ interp g v γ (fdty defs k).

Lemma curried_table (rel : forall k, k < #|defs| -> relprods (m k) (fdty defs k))
    (ok : forall k, k < #|defs| -> headok g v γ (fdty defs k))
    (r : fnode -> ZFSet) : (forall c, D c -> r c ∈ B c) ->
  table_ok (fvals g v γ defs m r).
Proof.
  intros typed k hk. rw nth_fvals; [exact hk|].
  apply curn_in; [exact (rel k hk)|exact (ok k hk)|].
  intros e he. apply (typed (k,e)). unfold D, fnodes. cbn [fst snd].
  now rw (proj2 (Nat.ltb_lt _ _) hk).
Qed.
Context (rep : fnode -> Ast.term -> SProp)
  (calls : fnode -> list fnode) (minor : fnode -> list ZFSet -> ZFSet).

(** A local equation for the branch selected by each input. This
    compares against an ordinary typed recursive environment. It never
    assumes that the supplied functions solve the fixed point. *)
Definition equations : SProp :=
  forall l, #|l| = #|defs| -> table_ok l ->
  forall t, D t ->
    minor t (map (invoke l) (calls t)) ≡ finner g v γ defs m inner l t.

Lemma agree
    (rel : forall k, k < #|defs| -> relprods (m k) (fdty defs k))
    (ok : forall k, k < #|defs| -> headok g v γ (fdty defs k))
    (rules : local_rules D B defs rep calls minor) (eq : equations)
    (r : fnode -> ZFSet) (typed : forall c, D c -> r c ∈ B c) :
    forall t, D t -> step calls minor t r ≡ fstep g v γ defs m inner t r.
Proof.
  intros t dt. destruct rules as [total [edges _]].
  destruct (total t dt) as [major h].
  pose (l := fvals g v γ defs m r).
  refine (trans _ (eq l (length_fvals _ _ _ _ _ _) (curried_table rel ok r typed) t dt)).
  apply (fequal (minor t)).
  refine (sndS (answers_local B (calls t) r (invoke l) _)).
  intros c mem. destruct (edges _ _ dt h c mem) as [dc _].
  split; [exact (typed c dc)|exact (sym (invoke_fvals rel r c dc))].
Qed.

Theorem mutual_solution Γ ds
    (admitted : checked Γ ds defs)
    (rel : forall k, k < #|defs| -> relprods (m k) (fdty defs k))
    (strip : forall k, k < #|defs| ->
       FixShape.strip_lambdas (m k) (fdbody defs k) = Some (inner k))
    (ok : forall k, k < #|defs| -> headok g v γ (fdty defs k))
    (body : forall l, #|l| = #|defs| -> table_ok l ->
      forall k, k < #|defs| ->
      interp g v (ctx_env #|defs| (List.rev l) γ) (fdbody defs k) ∈ interp g v γ (fdty defs k))
    (rules : local_rules D B defs rep calls minor) (eq : equations) :
  exS (list ZFSet) (uniqueS (fix_sol #|defs| (fix_tys g v γ defs) (fix_bods g v γ defs))).
Proof.
  exact (fix_sol_nested g v γ defs m body inner (step calls minor) rel strip ok
    (covered D B defs rep calls minor Γ ds admitted rules) (agree rel ok rules eq)).
Qed.
End Equations.
(** These are branch obligations, not a decision procedure. The
    executable guard supplies the call relation. Local rules justify
    the meaning of each emitted branch in the model. *)
Definition local_env (Σ : global_env) :=
  let env := Ls.genv_of Σ.(declarations) in
  mk_genv env.(Ls.g_const) env.(Ls.g_ind) env.(Ls.g_ctor) env.(Ls.g_branch).

Definition data_branches (Σ : global_env_ext) (Γ : context) (defs : mfixpoint) : Prop :=
  exists m inner,
   (forall k, k < #|defs| -> relprods (m k) (fdty defs k)) /\
   (forall k, k < #|defs| ->
       FixShape.strip_lambdas (m k) (fdbody defs k) = Some (inner k)) /\
   (forall v γ, satisfies v (global_ext_constraints Σ) ->
     Box (sat_ctx (local_env Σ.1) v γ Γ) ->
     let g := local_env Σ.1 in
     exists rep calls minor,
       Box2 (local_rules (fnodes g v γ defs m) (fconcl g v γ defs m) defs rep calls minor)
            (equations g v γ defs m inner calls minor)).

(** A proof-valued minor must inhabit its conclusion given proofs for
    the requested calls. Proof erasure supplies the computation law. *)
Definition erased_answer (_ : fnode) (_ : list ZFSet) := ∅.

Definition proof_branches (Σ : global_env_ext) (Γ : context) (defs : mfixpoint) : Prop :=
  exists m, (forall k, k < #|defs| -> 0 < m k /\ proprods (m k) (fdty defs k)) /\
    (forall v γ, satisfies v (global_ext_constraints Σ) ->
      Box (sat_ctx (local_env Σ.1) v γ Γ) ->
      let g := local_env Σ.1 in
      exists rep calls, Box (local_rules (proof_node g v γ defs m)
        (fconcl g v γ defs m) defs rep calls erased_answer)).

Definition certificate (Σ : global_env_ext) (Γ : context) (defs : mfixpoint) : Prop :=
  exists ds, inhabited (staged_declarations_translation Σ.1.(declarations) ds) /\
    checked Γ ds defs /\ (data_branches Σ Γ defs \/ proof_branches Σ Γ defs).

Definition mutual_guard : GuardChecker :=
  {| guard := fun kind Σ Γ defs =>
        match kind with
        | Fix => if FixShape.skeleton_accepted Σ.1 defs then True else certificate Σ Γ defs
        | CoFix => False
        end;
     guard_obligations := fun Σ defs =>
       if FixShape.skeleton_accepted Σ.1 defs then FixShape.fix_obligation_list Σ.1 defs
       else [] |}.

Lemma reject_cofix : RejectsCoFix mutual_guard.
Proof. exact (fun _ _ _ h => h). Qed.

Section Global.
Context {cf : checker_flags} (Σ : global_env) (φ : universes_decl)
  (modeled : Ls.env_model Σ) (Σ0 : global_env) (wellformed : wf Σ0)
  (univs : Σ0.(universes) = Σ.(universes)).
Let Σe := (Σ,φ).
Let env := Ls.genv_of Σ.(declarations).

Lemma mutual_solutions : Ls.guard_solutions Σe env mutual_guard.
Proof.
  intros Γ defs (ctx & admitted & types & bodies & wff & obs).
  change (if FixShape.skeleton_accepted Σe.1 defs then True
          else certificate Σe Γ defs) in admitted.
  cbn [mutual_guard guard_obligations] in obs.
  destruct (FixShape.skeleton_accepted Σe.1 defs) eqn:plan.
  - refine (@Ls.structural_solution cf Σ φ Σ0 modeled wellformed univs
      mutual_guard (@Ls.structural_blocks_of_checks cf mutual_guard Σe env
        (Ls.kernel_fix_checks_ok Σ)) Γ defs _).
    refine (ctx, (_, (types, (bodies, (wff, _))))).
    + apply structural_guard_spec. exact plan.
    + now rw structural_obligations_spec.
  - constructor. intros v γ hv hγ.
    destruct admitted as (ds & _ & direct & kind).
    have sat := G.local_context Σ v Γ γ hγ.
    apply (G.global_solution Σ v γ defs).
    pose (R := @typing cf mutual_guard Σe).
    pose (P := Prop_local_conj R (Pty Σe (local_env Σ))).
    assert (ty : All (on_def_type (lift_typing1 P) Γ) defs).
    { eapply All_impl; [exact types|]. intros x h.
      eapply lift_typing_impl; [exact h|]. intros t T [ht hT]. exact (ht,G.local_typing Σ φ _ _ _ hT). }
    assert (bd : All (on_def_body (lift_typing1 P) (fix_context defs) Γ) defs).
    { eapply All_impl; [exact bodies|]. intros x h.
      eapply lift_typing_impl; [exact h|]. intros t T [ht hT]. exact (ht,G.local_typing Σ φ _ _ _ hT). }
    have body := ordinary_fix_bodies Σe _ R Γ defs bd v γ hv sat.
    destruct kind as [(m & inner & rel & strip & branches)|(m & pr & branches)].
    + destruct (branches v γ hv (box sat)) as (rep & calls & minor & [rules eq]).
      exact (mutual_solution (local_env Σ) v γ defs m inner rep calls minor Γ ds direct rel strip
        (ordinary_fix_headok Σe _ R Γ defs ty v γ hv sat) body rules eq).
    + destruct (branches v γ hv (box sat)) as (rep & calls & [rules]).
      exact (fix_sol_nested_prop (local_env Σ) v γ defs m body pr
        (covered _ _ defs rep calls erased_answer Γ ds direct rules)).
Qed.

Theorem mutual_sound :
  @Ls.sound_par cf mutual_guard Σe env ×
  (forall Γ t T, @typing cf mutual_guard Σe Γ t T -> Ls.PtyX Σe env Γ t T).
Proof.
  exact (@Ls.sound_in_guard cf Σ φ Σ0 modeled wellformed univs
    mutual_guard reject_cofix mutual_solutions).
Qed.
End Global.
End ModelMutualGuard.
