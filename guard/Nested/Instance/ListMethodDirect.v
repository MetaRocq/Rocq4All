(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification PCUICPositivityDefault.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ConsistencySpec.
From MetaRocq.SetModel Require Import GuardShape PositivityShape ModelAxioms ModelNestedShapeC.
From MetaRocq.SetModel Require Import GuardInst PositivityInst NestedDirectConsistency NestedGuardDirect.
From MetaRocq.SetModel Require Import ModelLeanGuard ReplaySelection.

From MetaRocq.PCUIC Require Import PCUICInduction PCUICRecursionSyntax PCUICFixObligation.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape PCUICGuardCorrectProofs
  PCUICNestedStructural PCUICNestedStructuralCorrect PCUICNestedMatches PCUICNestedMatchesCorrect.
From MetaRocq.SetModel Require Import NestedListGuardDirect.

From MetaRocq.SafeChecker.GuardChecker Require Import PCUICNestedListGuard PCUICListMethod PCUICListMethodCorrect.
From MetaRocq.SetModel Require Import NestedMatchesDirect.

Module ListMethodDirect (Import Z : IZFU) (Import C : ChoiceOp Z).
Module N := NestedMatchesDirect.NestedMatchesDirect Z C.
Import N D R L ClosedBlock NestedListGuard ListMethod MethodStructural.
Set Default Goal Selector "!".

(** The let introduced in the outer step reduces in the interpretation,
    even for an open value containing fixpoints of its own. *)
Lemma same_body g v γ r b :
  interp g v γ (body r (seal r b)) ≡ interp g v γ (body r (lift0 3 b)).
Proof. reflexivity. Qed.

Lemma method_evidence {gc : GuardChecker} {cf : checker_flags} (Σ : global_env) φ Γ d r b
    (hp : @fix_prems cf gc (Σ, φ) (genv_of Σ.(declarations)) Γ [d])
    (hdepth : forall d, PCUICGuardDepth.def_depth d <= @guard_depth gc (Σ, φ) d)
    (canon : canonical_def d = build r (lift0 3 b))
    (eq : @guard_obligations gc (Σ, φ) [d] = steps r b) :
  @nested_evidence cf gc Σ φ Γ (build r (seal r b)).
Proof.
  have ty : forall k, fdty (sealed r b) k = fdty [canonical_def d] k.
  { rw canon. now intros [|[|]]. }
  have hdom0 := typed_fix_dom_ok (Σ, φ) _ Γ [d] hdepth hp.2.2.2.2.2.2.
  constructor.
  - intros ob hin. destruct hp as (_ & _ & _ & _ & _ & obs).
    change (In ob (steps r b)) in hin. rw -eq in hin. exact (All_In_ob _ _ obs.1 ob hin).
  - intros v γ hv hγ. change (headok (genv_of Σ.(declarations)) v γ (fdty (sealed r b) 0)).
    rw ty. cbn [fdty nth_error canonical_def dtype]. rw RecursionSyntax.strip_up_s_fst.
    apply nested_signature_head. exact (nested_prems_headok Σ φ Γ d hp v γ hv hγ).
  - intros v γ hv hγ l len mem k hk.
    have old := nested_prems_bodies Σ φ Γ d hp v γ hv hγ.
    have same : fdbody [canonical_def d] k = fdbody [d] k by now destruct k as [|[|]].
    rw canon in same.
    unfold sealed in ty. rw ty. refine (transpS (fun X => _ ∈ X) (sym (nested_signature_at _ _ _ d k)) _).
    assert (good : forall j, j < #|[d]| -> nth j l ∅ ∈ interp (genv_of Σ.(declarations)) v γ (fdty [d] j)).
    { intros j hj. refine (transpS (fun X => _ ∈ X) (nested_signature_at _ _ _ d j) _).
      rw -ty. exact (mem j hj). }
    have at_k := old l len good k hk. rw -same in at_k.
    destruct k as [|[|]]; exact at_k.
  - intros v γ hv hγ l len mem k m inner hk strip rel.
    have base := dom_ok_canonical _ v γ d (hdom0 v γ hv hγ). rw canon in base.
    destruct k as [|k]; [|cbn in hk; lia].
    destruct m as [|[|m]]; [exact ttS| |discriminate strip].
    refine (base l len _ 0 1 _ (le_n _) eq_refl rel).
    intros [|[|j]] hj; exact (mem _ hj).
Qed.

Lemma method_structural_solution_for {cf : checker_flags} {base : GuardChecker} {gc : GuardChecker}
    (Σ : global_env) φ (hm : env_model (gc:=base) Σ) (hpb : params_below Σ)
    (hbm : nested_blocks_mono Σ) (hu : on_global_univs Σ.(universes))
    (nd : NoDup (map fst Σ.(declarations))) Γ mf
    (hp : @fix_prems cf gc (Σ, φ) (genv_of Σ.(declarations)) Γ mf)
    (hdepth : forall d, PCUICGuardDepth.def_depth d <= @guard_depth gc (Σ, φ) d)
    (agree : @guard_obligations gc (Σ, φ) mf = MethodStructural.obligations Σ mf) :
  Box (forall v γ, satisfies v (global_ext_constraints (Σ, φ)) ->
    sat_ctx (genv_of Σ.(declarations)) v γ Γ ->
    exS (list ZFSet) (uniqueS (fix_sol #|mf| (fix_tys (genv_of Σ.(declarations)) v γ mf)
      (fix_bods (genv_of Σ.(declarations)) v γ mf)))).
Proof.
  destruct (extra Σ mf) eqn:route.
  2: { refine (open_structural_solution_for Σ φ hm hpb hbm hu nd Γ mf hp hdepth _).
       rw agree. unfold obligations. now rw route. }
  have eq : @guard_obligations gc (Σ,φ) mf =
    match RecursionSyntax.obind (local_env Σ mf) (fun small => annotated small (map canonical_def mf)) with
    | Some obs => obs | None => [FixShape.annotation_mismatch] end.
  { rw agree. unfold obligations. now rw route. }
  have valid : @guard_obligations gc (Σ,φ) mf <> [FixShape.annotation_mismatch].
  { intro bad. destruct hp as (_ & _ & _ & _ & _ & obs & _).
    rw bad in obs. inversion obs as [|? ? [[ill _] _]]. exact (typing_annotation_mismatch ill). }
  unfold local_env in eq.
  destruct project as [[s a]|]; [|contradiction]. cbn [RecursionSyntax.obind] in eq.
  destruct NestedStructural.dependencies as [small|] eqn:dep; [|contradiction].
  cbn [RecursionSyntax.obind] in eq. unfold annotated in eq.
  destruct (project _) as [[r b]|] eqn:p; [|contradiction].
  destruct (_ && nested_listb small (proxy r)) eqn:h; [|contradiction].
  apply andb_prop in h as [_ ok].
  have real := valid_sealed _ _ b (NestedLookup.lift_block _ _ (NestedLookup.selected _ _ _ dep) nd _ ok).
  destruct (projected _ _ _ p) as [canon _].
  destruct mf as [|d [|]]; try discriminate.
  have e : canonical_def d = build r (lift0 3 b) := f_equal (hd d) canon.
  have ev := method_evidence Σ φ Γ d r b hp hdepth e eq.
  destruct (nested_evidence_solution Σ φ hm hpb hbm hu Γ _ real ev) as [sol].
  constructor. intros v γ hv hγ.
  destruct (sol v γ hv hγ) as [l [hl uniq]]. exists l.
  assert (et : fix_tys (genv_of Σ.(declarations)) v γ (sealed r b) ≡
            fix_tys (genv_of Σ.(declarations)) v γ [d]).
  { cbn [fix_tys sealed map]. apply (fequal (fun x => [x])).
    have ht := nested_signature_at (genv_of Σ.(declarations)) v γ d 0. rw e in ht. exact ht. }
  assert (eb : forall k vals, nth k (fix_bods (genv_of Σ.(declarations)) v γ (sealed r b)) (fun _ => ∅) vals ≡
    nth k (fix_bods (genv_of Σ.(declarations)) v γ [d]) (fun _ => ∅) vals).
  { have bd := f_equal (fun d : def sort term => d.(BasicAst.dbody)) e. cbn [canonical_def BasicAst.dbody build] in bd.
    intros [|[|]] vals; try reflexivity. cbn [fix_bods map nth]. rw bd. apply same_body. }
  split.
  - exact (fix_sol_ext _ _ _ _ _ _ et eb hl).
  - intros l' hl'. apply uniq. exact (fix_sol_ext _ _ _ _ _ _ (sym et) (fun k vals => sym (eb k vals)) hl').
Qed.
Theorem method_structural_solutions {cf : checker_flags} {gc : GuardChecker} : guard_solutions_at checker.
Proof.
  intros Σ φ hm hpb hbm hu nd Γ mf hp.
  exact (method_structural_solution_for Σ φ hm hpb hbm hu nd Γ mf hp (fun d => le_n _) eq_refl).
Qed.

Definition method_structural_model {cf : checker_flags} :=
  @direct_model_for cf MethodStructural.checker (fun _ _ _ h => h) (fun _ d => le_n _) method_structural_solutions.
Definition method_structural_consistency {cf : checker_flags} :=
  @direct_consistency_for cf MethodStructural.checker (fun _ _ _ h => h) (fun _ d => le_n _) method_structural_solutions.
Definition method_structural_empty {cf : checker_flags} :=
  @direct_empty_for cf MethodStructural.checker (fun _ _ _ h => h) (fun _ d => le_n _) method_structural_solutions.

End ListMethodDirect.
