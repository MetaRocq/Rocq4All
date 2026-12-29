(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICInduction PCUICAstUtils PCUICNamelessDef
  PCUICAnnotationSkeleton PCUICTyping PCUICGuard PCUICLiftSubst PCUICFixObligation
  PCUICGuardSpecification PCUICRecursionSyntax PCUICPositivityDefault.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape PCUICGuardCorrectProofs
  PCUICNestedStructural PCUICNestedMatches PCUICNestedMatchesCorrect PCUICListMethod PCUICListMethodCorrect.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets CertifiedCallbacks
  NestedPlain RecursorView ScopedDescent ScopedIndependence RecursorStructural Nonrecursive ReplayDepth.

Module ReadbackSolves (Import Z : IZFU) (Import C : ChoiceOp Z).
Module P := NestedPlain.NestedPlain Z C.
Module B := P.A.B.
Module N := B.U.Methods.N.
Module D := N.D.
Module R := N.R.
Module V := RecursorStructural.RecursorStructural Z D.
Import D D.L.
Set Default Goal Selector "!".

Lemma independent_view mf :
    Nonrecursive.independent mf = true -> RecursorView.block mf = mf.
Proof.
  rw ScopedIndependence.free_iff.
  unfold Nonrecursive.free, RecursorView.block.
  move/forallb_forall => free. etransitivity; [|apply map_id].
  apply map_ext_in. intros d hd. unfold map_def.
  rw RecursorView.view_eq (free d hd). now destruct d.
Qed.

(** The exact residual premise for an independent block is inhabitation
    of the simultaneous signature. A seed need not solve any equations.
    The body judgment in the recursive context can only be used after
    such a seed has been obtained. *)
Definition inhabited_signature g v γ mf :=
  exS (list ZFSet) (fun l => (#|l| ≡ #|mf|) ∧
    forall k, k < #|mf| -> nth k l ∅ ∈ interp g v γ (fdty mf k)).

Lemma independent_iff {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) g Γ mf (hp : @fix_prems cf gc Σ g Γ mf)
    (free : forallb (fun d => noccur_plain_idx 0 #|mf| d.(BasicAst.dbody)) mf = true)
    v γ (hv : satisfies v (global_ext_constraints Σ)) (hγ : sat_ctx g v γ Γ) :
  exS (list ZFSet) (uniqueS (fix_sol #|mf| (fix_tys g v γ mf) (fix_bods g v γ mf))) ↔
  inhabited_signature g v γ mf.
Proof.
  split.
  - intros [l [[size eq] _]]. exists l. split; [exact size|].
    intros k hk. rw -(nth_tys g v γ mf k hk). exact (fstS (eq k hk)).
  - intros [seed [size mem]]. apply (eqS_nat_elim _ _ _ size). intros len.
    pose (value := fun d : def sort term => interp g v (ctx_env #|mf| (List.rev seed) γ) d.(BasicAst.dbody)).
    pose (values := map value mf).
    have count : #|values| = #|mf| by apply length_map.
    assert (entry : forall k, k < #|mf| ->
        nth k values ∅ ∈ nth k (fix_tys g v γ mf) ∅ ∧
        forall xs, nth k values ∅ ≡ nth k (fix_bods g v γ mf) (fun _ => ∅) xs).
    { intros k bound. destruct (nth_error mf k) as [d|] eqn:sel.
      2: { apply nth_error_None in sel. lia. }
      have get : nth k values ∅ = value d.
      { apply nth_error_nth. unfold values. now rw nth_error_map sel. }
      rw get (nth_tys g v γ mf k bound). split.
      - have ok := typed_fix_bodies Σ g Γ mf hp.2.2.2.1 v γ hv hγ seed len mem k bound.
        unfold fdbody in ok. now rw sel in ok.
      - intros xs. rw (nth_fix_bods g v γ mf k d xs sel).
        apply (interp_noccur_idx g v d.(BasicAst.dbody) (fun i => Nat.ltb i #|mf|)).
        + intros i small. apply (N.free_at _ 0 #|mf| i); [lia|now apply Nat.ltb_lt|].
          move/forallb_forall: free => free. exact (free d (nth_error_In _ _ sel)).
        + intros i outside. apply Nat.ltb_ge in outside.
          replace i with (#|mf| + (i - #|mf|)) by lia. now rw !ctx_env_after. }
    exists values. split.
    + split; [now rw count|]. intros k bound.
      split; [exact (fstS (entry k bound))|exact (sndS (entry k bound) _)].
    + intros other [size' eq]. apply (eqS_nat_elim _ _ _ size'). intros len'.
      apply list_eqS_nth; [now rw count len'|]. intros k bound. rw count in bound.
      exact (trans (sndS (entry k bound) _) (sym (sndS (eq k bound)))).
Qed.

(** Build an initial value for each member independently of the
    recursive context. The witnesses below are semantic terms, never
    inserted into the block or sent to the executable. *)
Section Seeds.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext).

Inductive seed : term -> term -> Prop :=
| seed_product na s r A B t :
    seed B t -> seed (tProd na s r A B) (tLambda na s r A B t)
| seed_identity na s r A :
    seed (tProd na s r A (lift0 1 A)) (tLambda na s r A (lift0 1 A) (tRel 0))
| seed_up s r A t : seed A t -> seed (tUp s r A) t
| seed_constant c cb u :
    declared_constant Σ c cb -> consistent_instance_ext Σ cb.(cst_universes) u ->
    seed (subst_instance u cb.(cst_type)) (tConst c u)
| seed_constructor i md id k cd u :
    declared_inductive Σ i md id ->
    consistent_instance_ext Σ md.(ind_universes) u ->
    md.(ind_npars) = 0 -> md.(ind_params) = [] ->
    nth_error id.(ind_ctors) k = Some cd ->
    cd.(cstr_args) = [] -> cd.(cstr_indices) = [] ->
    seed (tInd i u []) (tConstruct i k u []).

Context (g : genv) (env : guard_environment (cf:=cf) Σ g)
    (v : valuation) (hv : satisfies v (global_ext_constraints Σ)).

Lemma seed_lambda na s r A B t γ :
  headok g v γ (tProd na s r A B) ->
  (forall a, a ∈ interp g v γ A ->
    interp g v (scons a γ) t ∈ interp g v (scons a γ) B) ->
  interp g v γ (tLambda na s r A B t) ∈ interp g v γ (tProd na s r A B).
Proof.
  intros [_ cod] member. cbn [interp].
  destruct (Sort.is_propositional r) eqn:pr.
  - apply empty_in_propPi. intros a ha.
    have sort := fstS (cod a ha). rw (interp_sort_prop v r pr) in sort.
    exact (transpS (fun x => x ∈ _) (in_prop_empty _ _ sort (member a ha)) (member a ha)).
  - now apply InformativeProducts.lam_in_pi.
Qed.

Lemma seed_sound A t : seed A t -> forall γ, headok g v γ A ->
    interp g v γ t ∈ interp g v γ A.
Proof.
  induction 1 as [na s r A B t _ ih|na s r A|s r A t _ ih|c cb u hd hu|
    i md id k cd u hd hu np params ctor args idx]; intros γ head.
  - apply seed_lambda; [exact head|].
    intros a ha. exact (ih _ (sndS (sndS head a ha))).
  - apply seed_lambda; [exact head|].
    intros a ha. refine (transpS (fun X => a ∈ X) _ ha).
    apply sym. exact (interp_lift0 g v 1 A (scons a γ)).
  - exact (ih _ head).
  - exact (ci_const _ _ (ge_constants _ _ env) c cb u v γ hd hu hv).
  - have info : ind_informative id.
    { left. intro e. rw e in ctor. destruct k; discriminate. }
    assert (fit : pars_fit g md (PCUICUnivSubstitutionConv.subst_instance_valuation u v) []).
    { unfold pars_fit, ptel. rw np params. split; constructor. }
    have ind := ge_ind Σ g env i md id u v [] hd info hu hv fit.
    have con := ge_ctor Σ g env i k md id u v [] hd.
    refine (transpS (fun X => _ ∈ X) (sym ind) _).
    refine (transpS (fun x => x ∈ _) (sym con) _).
    apply (ind_sem_intro g md id k u v [] [] [] (eq_sym np)).
    unfold ctor_fits. rw ctor. unfold ctel, cindices. rw args idx. repeat constructor.
Qed.

Lemma seed_vector γ mf :
    (forall d, In d mf -> exists t, seed d.(dtype) t) ->
    (forall k, k < #|mf| -> headok g v γ (fdty mf k)) ->
    inhabited_signature g v γ mf.
Proof.
  induction mf as [|d ds ih]; intros witnesses heads.
  - exists []. split; [reflexivity|intros k hk; cbn in hk; lia].
  - destruct (witnesses d (or_introl eq_refl)) as [t ok].
    destruct (ih (fun d hd => witnesses d (or_intror hd))
      (fun k hk => heads (S k) (proj1 (Nat.succ_lt_mono _ _) hk))) as [l [len members]].
    exists (interp g v γ t :: l). split.
    + exact (fequal S len).
    + intros [|k] hk.
      * exact (seed_sound _ _ ok γ (heads 0 hk)).
      * exact (members k (proj2 (Nat.succ_lt_mono _ _) hk)).
Qed.
End Seeds.

Theorem independent_seed_solution {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) g (env : guard_environment (cf:=cf) Σ g)
    Γ mf (hp : @fix_prems cf gc Σ g Γ mf)
    (free : forallb (fun d => noccur_plain_idx 0 #|mf| d.(BasicAst.dbody)) mf = true)
    (witnesses : forall d, In d mf -> exists t, seed (cf:=cf) Σ d.(dtype) t) :
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
      exS (list ZFSet) (uniqueS (fix_sol #|mf| (fix_tys g v γ mf) (fix_bods g v γ mf)))).
Proof.
  constructor. intros v γ hv hγ.
  apply (sndS (independent_iff Σ g Γ mf hp free v γ hv hγ)).
  exact (seed_vector Σ g env v hv γ mf witnesses
    (ordinary_fix_headok Σ g (fun Δ t T => @typing cf gc Σ Δ t T) Γ mf hp.2.2.1 v γ hv hγ)).
Qed.

(** Any independent member of type [A -> c@{u}], where [c@{u}]
    unfolds to [A], can use the identity as a seed. Its actual body
    need not be the identity. No guard obligation is added. *)
Lemma independent_alias_solution {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) g (env : guard_environment (cf:=cf) Σ g)
    Γ d (hp : @fix_prems cf gc Σ g Γ [d])
    (free : noccur_plain_idx 0 1 d.(BasicAst.dbody) = true)
    na s s' A c cb b u
    (sig : d.(dtype) = tProd na s s' A (tConst c u))
    (decl : declared_constant Σ c cb) (body : cb.(cst_body) = Some b)
    (inst : subst_instance u b = A) :
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
      exS (list ZFSet) (uniqueS (fix_sol 1 (fix_tys g v γ [d]) (fix_bods g v γ [d])))).
Proof.
  constructor. intros v γ hv hγ.
  apply (sndS (independent_iff Σ g Γ [d] hp ltac:(cbn; now rw free) v γ hv hγ)).
  have delta := ci_delta _ _ (ge_constants _ _ env) c cb b u v γ decl body.
  rw inst in delta.
  have into : forall a, a ∈ interp g v γ A -> a ∈ g.(g_const) c u v
    := fun a ha => transpS (fun X => a ∈ X) (sym delta) ha.
  exists [if Sort.is_propositional s' then ∅ else lam (interp g v γ A) (fun a => a)].
  split; [reflexivity|]. intros [|k] hk; [|cbn in hk; lia].
  cbn [fdty nth_error nth]. rw sig. cbn [interp].
  destruct (Sort.is_propositional s') eqn:prop.
  - apply empty_in_propPi. intros a ha.
    have head := ordinary_fix_headok Σ g (fun Δ t T => @typing cf gc Σ Δ t T)
      Γ [d] hp.2.2.1 v γ hv hγ 0 (le_n _).
    cbn [fdty nth_error] in head. rw sig in head.
    have cod := fstS (sndS head a ha). rw (interp_sort_prop v s' prop) in cod.
    exact (transpS (fun x => x ∈ _) (in_prop_empty _ _ cod (into a ha)) (into a ha)).
  - apply InformativeProducts.lam_in_pi. exact into.
Qed.

(** The original recursor policy, with its own obligations. The proof
    for blocks without recursive references needs no assumptions on
    constructor fields. *)
Section Original.
Context {cf : checker_flags} {gc0 : GuardChecker} (Σ : global_env_ext) (g : genv)
  (Γ : context) (mf : mfixpoint) (hp : @fix_prems cf RecursorView.checker Σ g Γ mf).

Local Abbreviation Sol := (Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
  exS (list ZFSet) (uniqueS (fix_sol #|mf| (fix_tys g v γ mf) (fix_bods g v γ mf))))).

Lemma independent_solution : Nonrecursive.independent mf = true -> Sol.
Proof.
  intro free. refine (B.independent_solution Σ g Γ mf hp _).
  change (Nonrecursive.obligations Σ.1 (RecursorView.block mf) = Nonrecursive.steps mf).
  unfold Nonrecursive.obligations. now rw (independent_view mf free) free.
Qed.

Lemma viewed_obligations (free : Nonrecursive.independent mf = false) :
    @guard_obligations RecursorView.checker Σ mf =
    MethodStructural.obligations Σ.1 (RecursorView.block mf).
Proof.
  change (Nonrecursive.obligations Σ.1 (RecursorView.block mf) =
    MethodStructural.obligations Σ.1 (RecursorView.block mf)).
  unfold Nonrecursive.obligations. now rw ScopedIndependence.recursor_free free.
Qed.

(** The surrounding environment may contain nested inductives. Only the
    block under inspection needs to take one of these routes. The list
    method rule is disjoint from a successful structural check. *)
Theorem original_recursor_fix (env : guard_environment (cf:=cf) (gc:=gc0) Σ g) (em : em_hyp) :
    Nonrecursive.independent mf = true \/
    FixShape.skeleton_accepted Σ.1 (RecursorView.block mf) = true \/
    (exists obs, NestedMatches.check (FixShape.lookup_ind Σ.1)
      (map ClosedBlock.canonical_def (RecursorView.block mf)) = Some obs) ->
    Sol.
Proof.
  destruct (Nonrecursive.independent mf) eqn:free.
  - intros _. exact (independent_solution free).
  - intros [bad|[structural|[obs matched]]]; [discriminate| |].
    + refine (V.structural_view N.rule_agreement Σ g env Γ mf hp em (fun d => le_n _) _).
      rw (viewed_obligations free). unfold MethodStructural.obligations.
      destruct (ListMethod.extra _ _) eqn:extra.
      * have fail := ListMethod.exclusive _ _ extra. congruence.
      * unfold OpenStructural.obligations, NestedStructural.accepts,
          NestedStructural.obligations. now rw structural.
    + exact (N.recursor_matches_solution Σ g env Γ mf hp (fun d => le_n _) obs matched).
Qed.

Lemma unchanged_solution (env : guard_environment (cf:=cf) (gc:=gc0) Σ g)
    (fields : environment_constructor_fields Σ.1)
    (nd : NoDup (map fst Σ.1.(declarations))) :
    RecursorView.block mf = mf -> Sol.
Proof.
  intros unchanged. destruct (Nonrecursive.independent mf) eqn:free.
  - exact (independent_solution free).
  - refine (P.method_rule Σ g env fields nd Γ mf hp (fun d => le_n _) _).
    change (Nonrecursive.obligations Σ.1 (RecursorView.block mf) = MethodStructural.obligations Σ.1 mf).
    unfold Nonrecursive.obligations. now rw unchanged free.
Qed.
End Original.

(** In the direct model the method rule also handles genuine nested
    fields. Its hypotheses are the ones in [guard_solutions_at]. *)
Lemma direct_unchanged_solution {cf : checker_flags} {gc : GuardChecker} (Σ : global_env) φ
    (hm : env_model Σ) (hpb : params_below Σ)
    (hbm : nested_blocks_mono Σ) (hu : on_global_univs Σ.(universes))
    (nd : NoDup (map fst Σ.(declarations))) Γ mf
    (hp : @fix_prems cf RecursorView.checker (Σ, φ) (genv_of Σ.(declarations)) Γ mf)
    (unchanged : RecursorView.block mf = mf) :
  Box (forall v γ, satisfies v (global_ext_constraints (Σ, φ)) ->
    sat_ctx (genv_of Σ.(declarations)) v γ Γ ->
    exS (list ZFSet) (uniqueS (fix_sol #|mf| (fix_tys (genv_of Σ.(declarations)) v γ mf)
      (fix_bods (genv_of Σ.(declarations)) v γ mf)))).
Proof.
  destruct (Nonrecursive.independent mf) eqn:free.
  - exact (independent_solution _ _ _ _ hp free).
  - refine (B.U.Methods.method_structural_solution_for Σ φ hm hpb hbm hu nd Γ mf hp (fun d => le_n _) _).
    change (Nonrecursive.obligations Σ (RecursorView.block mf) = MethodStructural.obligations Σ mf).
    unfold Nonrecursive.obligations. now rw unchanged free.
Qed.

Definition replay Σ mf kn md u obs :=
  @R.replay_check (R.with_obs (fun _ _ => obs)) Σ [] mf
    (R.erased_hint (R.lean_stage Σ) (ReplayDepth.bound mf) mf) kn md u.

(** A leading let can bind a partial recursive application. Unfold it
    under the parameters before replay. Zeta is valid even when the
    recursive variables are assigned arbitrary candidate values. *)
Fixpoint expand t :=
  match t with
  | tLambda na s r A B b => tLambda na s r A B (expand b)
  | tLetIn _ _ value _ b _ => b{0 := value}
  | _ => t end.

Definition expanded (mf : mfixpoint) := map (map_def (@id term) expand) mf.

Lemma expand_sound g v γ t :
  interp g v γ (expand t) ≡ interp g v γ t.
Proof.
  revert t γ. fix ih 1. intros t γ. destruct t; try reflexivity.
  - cbn [expand interp]. destruct (Sort.is_propositional _); [reflexivity|].
    apply lam_ext; [reflexivity|intros a _; apply ih].
  - exact (interp_subst0 _ _ _ _ _).
Qed.

Lemma same_type mf k : fdty (expanded mf) k = fdty mf k.
Proof. unfold expanded, fdty. rw nth_error_map. now destruct (nth_error mf k). Qed.

Lemma same_data Σ mf : R.replay_data Σ (expanded mf) = R.replay_data Σ mf.
Proof.
  unfold R.replay_data, R.major_type. rw same_type. unfold R.nargs, expanded.
  rw nth_error_map. now destruct (nth_error mf 0).
Qed.

Lemma same_body g v γ mf k :
  interp g v γ (fdbody (expanded mf) k) ≡ interp g v γ (fdbody mf k).
Proof.
  unfold expanded, fdbody. rw nth_error_map. destruct (nth_error mf k); [apply expand_sound|reflexivity].
Qed.

Lemma same_equations g v γ mf l :
  fix_sol #|expanded mf| (fix_tys g v γ (expanded mf)) (fix_bods g v γ (expanded mf)) l ↔
  fix_sol #|mf| (fix_tys g v γ mf) (fix_bods g v γ mf) l.
Proof.
  assert (he : forall k vals, nth k (fix_bods g v γ (expanded mf)) (fun _ => ∅) vals ≡
      nth k (fix_bods g v γ mf) (fun _ => ∅) vals).
  { intros k vals. unfold fix_bods, expanded. rw length_map map_map.
    generalize #|mf|. intro n. induction mf as [|d mf ih] in k |- *; destruct k; try reflexivity.
    - apply expand_sound.
    - apply ih. }
  have ty : fix_tys g v γ (expanded mf) = fix_tys g v γ mf.
  { unfold fix_tys, expanded. now rw map_map. }
  have len : #|expanded mf| = #|mf| by apply length_map.
  rw len ty. split; intro sol.
  - exact (fix_sol_ext _ _ _ _ _ _ (eqS_refl _) he sol).
  - exact (fix_sol_ext _ _ _ _ _ _ (eqS_refl _) (fun k vals => sym (he k vals)) sol).
Qed.

(** Unfolding a let must not expose a new leading abstraction: the
    domain facts of the typed block are the ones of its own abstractions. *)
Fixpoint plain (t : term) : bool :=
  match t with
  | tLambda _ _ _ _ _ b => plain b
  | tLetIn _ _ value _ b _ =>
    match b{0 := value} with tLambda _ _ _ _ _ _ => false | _ => true end
  | _ => true end.
Definition plain_block (mf : mfixpoint) := forallb (fun d : def sort term => plain d.(BasicAst.dbody)) mf.

Lemma plain_strip m : forall t inner, plain t = true ->
  FixShape.strip_lambdas m (expand t) = Some inner ->
  exists inner', FixShape.strip_lambdas m t = Some inner'.
Proof.
  induction m as [|m ih]; intros t inner ok h; [now exists t|].
  destruct t; try discriminate h.
  - exact (ih t3 inner ok h).
  - cbn [plain] in ok. cbn [expand] in h. destruct (_ {0 := _}); discriminate.
Qed.

Lemma dom_sem_expand g v m : forall T γ E b,
  dom_sem g v m T γ E b -> dom_sem g v m T γ E (expand b).
Proof.
  induction m as [|m ih]; intros T γ E b h; [exact ttS|]. cbn [dom_sem] in h |- *.
  destruct b; try (destruct h). cbn [expand]. destruct (strip_up T); try (destruct h).
  intros a ha. destruct (h a ha) as [h1 [h2 h3]].
  split; [exact h1|]. split.
  - intros hs. destruct (h2 hs) as [h4 h5]. split; [|exact h5].
    exact (transpS (fun x => x ∈ _) (sym (expand_sound _ _ _ _)) h4).
  - exact (ih _ _ _ _ h3).
Qed.

Lemma dom_ok_expanded g v γ mf : plain_block mf = true ->
  dom_ok g v γ mf -> dom_ok g v γ (expanded mf).
Proof.
  intros ok h l len mem k m inner hk strip rel.
  have size : #|expanded mf| = #|mf| by apply length_map.
  rw size in len, hk |- *. rw same_type in rel |- *.
  have eb : fdbody (expanded mf) k = expand (fdbody mf k).
  { unfold expanded, fdbody. rw nth_error_map. now destruct (nth_error mf k). }
  rw eb in strip |- *.
  have pl : plain (fdbody mf k) = true.
  { unfold fdbody. destruct (nth_error mf k) as [d|] eqn:sel; [|reflexivity].
    unfold plain_block in ok. rw forallb_forall in ok. exact (ok _ (nth_error_In _ _ sel)). }
  destruct (plain_strip m _ _ pl strip) as [inner' strip'].
  apply dom_sem_expand.
  refine (h l len _ k m inner' hk strip' rel).
  intros j hj. rw -(same_type mf j). apply mem. now rw size.
Qed.

(** A descent test may inspect a different presentation of the block.
    Generate the induction premises at the annotated bodies which occur
    in the fixpoint equation. No conversion of partial recursive values
    is assumed. *)
Definition required (Σ : global_env_ext) mf :=
  if Nonrecursive.independent mf then Nonrecursive.steps mf else
  match FixShape.fix_obligations Σ.1 mf with
  | Some obs => obs
  | None =>
    match NestedMatches.check (FixShape.lookup_ind Σ.1) (map ClosedBlock.canonical_def mf) with
    | Some _ => []
    | None =>
      match R.replay_data Σ mf with
      | Some (kn,md,u) =>
        let obs := R.emitted (expanded mf) md (ReplayDepth.bound (expanded mf)) in
        if plain_block mf && replay Σ (expanded mf) kn md u obs then obs
        else [FixShape.annotation_mismatch]
      | None => [FixShape.annotation_mismatch]
      end
    end
  end.

Lemma restrict_obs (Q : fix_obligation -> Type) xs ys :
  incl xs ys -> All Q ys -> All Q xs.
Proof.
  intros sub all. induction xs as [|x xs ih]; constructor.
  - exact (All_In_ob Q ys all x (sub x (or_introl eq_refl))).
  - apply ih. intros y hy. exact (sub y (or_intror hy)).
Qed.

Section Block.
Context {cf : checker_flags} {gc0 : GuardChecker} {gc : GuardChecker} (Σ : global_env_ext) (g : genv)
  (env : guard_environment (cf:=cf) (gc:=gc0) Σ g)
  (Γ : context) (mf : mfixpoint) (hp : @fix_prems cf gc Σ g Γ mf)
  (hdepth : forall d, PCUICGuardDepth.def_depth d <= @guard_depth gc Σ d).

Local Abbreviation Sol := (Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
  exS (list ZFSet) (uniqueS (fix_sol #|mf| (fix_tys g v γ mf) (fix_bods g v γ mf))))).

Lemma structural :
  incl (FixShape.fix_obligation_list Σ.1 mf) (@guard_obligations gc Σ mf) -> Sol.
Proof.
  intros sub. have prem : structural_prems (gc:=gc) Σ g Γ mf.
  { destruct hp as (ctx & gd & ty & bd & wff & obs & dobs).
    exact (ctx, (gd, (ty, (bd, (wff, (restrict_obs _ _ _ sub obs, dobs)))))). }
  apply (structural_solution_of_environment (gc:=gc) Σ g env Γ mf hdepth prem).
  intros obs bf. destruct (fix_prems_obligations_real _ _ _ _ prem) as [obs' ho].
  exact (kernel_fix_checks_ok Σ.1 mf obs' _ _ _ ho (bf_map _ _ _ bf)
    (bf_lookup _ _ _ bf) (bf_kn_eq _ _ _ bf)).
Qed.

Lemma expanded_solution : plain_block mf = true ->
  (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
      R.nested_block g v γ (expanded mf)) -> Sol.
Proof.
  intros pl cert. constructor. intros v γ hv hγ.
  have hdom := dom_ok_expanded g v γ mf pl
    (typed_fix_dom_ok Σ g Γ mf hdepth hp.2.2.2.2.2.2 v γ hv hγ).
  have len : #|expanded mf| = #|mf| by apply length_map.
  assert (body : forall l, #|l| = #|expanded mf| ->
      (forall k, k < #|expanded mf| -> nth k l ∅ ∈ interp g v γ (fdty (expanded mf) k)) ->
      forall k, k < #|expanded mf| ->
        interp g v (ctx_env #|expanded mf| (List.rev l) γ) (fdbody (expanded mf) k)
          ∈ interp g v γ (fdty (expanded mf) k)).
  { rw len. intros l size mem k bound. rw same_type.
    refine (transpS (fun x => x ∈ _) (sym (same_body _ _ _ _ _)) _).
    refine (typed_fix_bodies Σ g Γ mf hp.2.2.2.1 v γ hv hγ l size _ k bound).
    intros i hi. rw -(same_type mf i). exact (mem i hi). }
  assert (head : forall k, k < #|expanded mf| -> headok g v γ (fdty (expanded mf) k)).
  { rw len. intros k hk. rw same_type. exact (typed_fix_headok Σ g Γ mf hp.2.2.1 v γ hv hγ k hk). }
  assert (sol : exS (list ZFSet) (uniqueS (fix_sol #|expanded mf|
      (fix_tys g v γ (expanded mf)) (fix_bods g v γ (expanded mf))))).
  { destruct (cert v γ hv hγ) as [kn md u n nest m family params major ind evidence].
    destruct evidence as [inner hm hr hs branches|hm hp' branches].
    - exact (R.nested_fix_solution g kn md u v n nest γ (expanded mf) m family params major inner
        ind hm hr branches hs head body hdom).
    - exact (R.nested_proof_solution g kn md u v n nest γ (expanded mf) m family params major
        ind hm hp' branches body). }
  destruct sol as [l [sat uniq]]. exists l. split.
  - exact (fstS (same_equations g v γ mf l) sat).
  - intros other ok. exact (uniq other (sndS (same_equations g v γ mf other) ok)).
Qed.

Lemma replay_solution kn md u obs : plain_block mf = true ->
  R.replay_data Σ mf = Some (kn,md,u) ->
  replay Σ (expanded mf) kn md u obs = true ->
  incl obs (@guard_obligations gc Σ mf) -> Sol.
Proof.
  intros pl data checked sub. apply (expanded_solution pl).
  intros v γ hv hγ.
  refine (@R.checked_replay_entries cf gc0 (R.with_obs (fun _ _ => obs)) Σ g env (expanded mf) []
    _ kn md u (eq_trans (same_data Σ mf) data) checked (R.replay_finite _ _ _ _ _ hp.2.2.2.2.1 data) v γ hv _).
  intros i ob sel.
  destruct (All_In_ob _ _ hp.2.2.2.2.2.1 ob (sub ob (nth_error_In _ _ sel))) as [ht _].
  destruct (tpx_tp Σ g ht) as [_ [_ both]].
  destruct (box2_fst both) as [mem]. exact (mem v γ hv hγ).
Qed.

(** This statement also applies directly to the original policies when
    their existing obligations cover the selected derivation. *)
Theorem block_solution :
  incl (required Σ mf) (@guard_obligations gc Σ mf) -> Sol.
Proof.
  unfold required. destruct (Nonrecursive.independent mf).
  - exact (B.independent_solution_incl Σ g Γ mf hp).
  - destruct (FixShape.fix_obligations Σ.1 mf) as [obs|] eqn:ordinary.
    + have h := structural. unfold FixShape.fix_obligation_list in h. now rw ordinary in h.
    + destruct (NestedMatches.check _ _) as [obs|] eqn:chain.
      * intros _. exact (N.matches_solution_from_body Σ g env Γ mf hp hdepth obs chain).
      * have fail : incl [FixShape.annotation_mismatch] (@guard_obligations gc Σ mf) -> Sol.
        { intro sub. destruct (All_In_ob _ _ hp.2.2.2.2.2.1 _ (sub _ (or_introl eq_refl)))
            as [[ill _] _]. exact (False_rect _ (typing_annotation_mismatch ill)). }
        destruct (R.replay_data Σ mf) as [[[kn md] u]|] eqn:data; [|exact fail].
        destruct (plain_block mf) eqn:pl; [|exact fail]. cbn [andb].
        destruct (replay _ _ _ _ _ _) eqn:ok; [|exact fail].
        exact (replay_solution _ _ _ _ pl data ok).
Qed.
End Block.

(** All fixpoints of the executable recursor guard in the plain model.
    The structural case uses membership excluded middle when extending
    answers at the children to a total assignment. *)
Theorem original_recursor_solves {cf : checker_flags} {pc : PositivityCriterion}
    (em : em_hyp) :
    @GuardSolves cf RecursorView.checker pc true.
Proof.
  constructor.
  - intros Σ g [_ wf] env sp Γ mf hp.
    destruct (Nonrecursive.independent mf) eqn:free; [exact (independent_solution Σ g Γ mf hp free)|].
    apply (original_recursor_fix Σ g Γ mf hp env em). right.
    destruct (P.method_cases Σ g (sp eq_refl).2 (NoDup_on_global_decls _ _ _ _ wf)
      Γ mf hp _ (viewed_obligations Σ mf free)) as [[ok _]|[obs [a _]]].
    + now left.
    + right. now exists obs.
  - intros Σ g _ Γ mf [_ [bad _]]. exact bad.
Qed.

Definition original_recursor_consistency {cf : checker_flags} (em : em_hyp) :=
  @production_consistency cf RecursorView.checker true (original_recursor_solves em).
Definition original_recursor_model {cf : checker_flags} (em : em_hyp) :=
  @production_typing_model cf RecursorView.checker true (original_recursor_solves em).

(** Retain all the original obligations, adding only missing entries. *)
Definition supplement (old needed : list fix_obligation) :=
  old ++ filter (fun ob => if in_dec fix_obligation_eq_dec ob old then false else true) needed.

Lemma covers old needed : incl needed (supplement old needed).
Proof.
  intros ob h. apply in_or_app. destruct (in_dec fix_obligation_eq_dec ob old) as [yes|no].
  - now left.
  - right. apply filter_In. split; [exact h|].
    destruct (in_dec fix_obligation_eq_dec ob old); [contradiction|reflexivity].
Qed.

Definition fix_only (base : GuardChecker) : GuardChecker :=
  {| guard := fun kind Σ Γ mf =>
       match kind with Fix => @fix_guard base Σ Γ mf | CoFix => False end;
     guard_obligations := fun Σ mf =>
       supplement (@guard_obligations base Σ mf) (required Σ mf);
     guard_depth := fun _ d => MetaRocq.PCUIC.PCUICGuardDepth.def_depth d |}.

Theorem solves {cf : checker_flags} {pc : PositivityCriterion} base spines :
  @GuardSolves cf (fix_only base) pc spines.
Proof.
  constructor.
  - intros Σ g _ env _ Γ mf hp. exact (block_solution Σ g env Γ mf hp (fun d => le_n _) (covers _ _)).
  - intros Σ g _ Γ mf [_ [bad _]]. exact bad.
Qed.

Definition recursor := fix_only RecursorView.checker.
Definition scoped := fix_only ScopedDescent.policy.

#[export] Instance recursor_solves {cf : checker_flags} {pc : PositivityCriterion} {spines} :
  @GuardSolves cf recursor pc spines := solves RecursorView.checker spines.
#[export] Instance scoped_solves {cf : checker_flags} {pc : PositivityCriterion} {spines} :
  @GuardSolves cf scoped pc spines := solves ScopedDescent.policy spines.

Definition env_model_production {cf : checker_flags} base :=
  @whole_env_model cf (fix_only base) (solves (pc:=postel_positivity_criterion) base false).
Definition typing_model_production {cf : checker_flags} base :=
  @whole_typing_model cf (fix_only base) (solves (pc:=postel_positivity_criterion) base false).
Definition consistency_production {cf : checker_flags} base :=
  @whole_consistency cf (fix_only base) (solves (pc:=postel_positivity_criterion) base false).
End ReadbackSolves.
