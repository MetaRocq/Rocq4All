(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuard
  PCUICLiftSubst PCUICFixObligation PCUICCumulativitySpec PCUICAstUtils
  PCUICWfUniverses PCUICPositivityDefault PCUICReflect.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateGuardSpecification TemplateConversionFoundations
  TemplateDirectCheckEliminations TemplateConversionDeltaHeightSoundness.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuardTests
  PCUICStructuralGuard PCUICGuardCorrectProofs.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets GuardPositivity GuardInst ScopedFieldReplay
  ReplayObligations LeanGuardBoundary
  CandidateTyping ReadbackEnvironmentTests ScopedDescent ScopedFields.
Import EnvironmentTests TemplateConversionContexts.

Module MutualFields (Import Z : IZFU).
Module C := NoChoice Z.
Module D := GuardPositivity.GuardPositivityF Z C.
Module R := ScopedFieldReplay.ScopedFieldReplay Z C D.
Module F := R.F.
Local Existing Instance sprop_checker_flags.
Local Existing Instance ScopedDescent.policy.
(** Reuse the monomorphic test names, with two fields in the
    second constructor. Both are recursive and visible to the guard. *)
Definition data : one_inductive_body :=
  {| ind_name := "tree"; ind_indices := []; ind_sort := g_sort; ind_type := tSort g_sort;
     ind_type_sort := Sort.super g_sort; ind_kelim := Some IntoAny;
     ind_ctors := [ctor_at "tip" []; ctor_at "fork" [field; field]];
     ind_projs := []; ind_relevance := Relevant |}.
Definition binary := block_with data.
Definition decls := [(nat_kn,InductiveDecl binary)].
Definition input := match trans_global_decl nat_kn (InductiveDecl binary) with
  | Some d => [(nat_kn,d)] | None => [] end.
Definition Σ := (mk_global_env u decls r, Monomorphic_ctx).
Definition on_root b :=
  tCase (mk_case_info (mkInd nat_kn 0) 0 Relevant)
    {| puinst := g_inst; pparams := []; pindices := []; psort := g_sort;
       pcontext := [field]; preturn := natT |} (tRel 0)
    [mk_branch [] zero; mk_branch [field;field] b].
Definition fork l r := tConstruct (mkInd nat_kn 0) 1 g_inst [l;r].
Definition step f x := tApp g_name g_sort g_sort natT natT (tRel f) (tRel x).
Definition member body : def sort term :=
  mkdef _ _ g_name arrow (tLambda g_name g_sort g_sort natT natT body) 0 g_sort.
(** The first member calls the second beneath a constructor. The
    second calls back under a method applied to the second child. *)
Definition callback := apply_nat (tLambda g_name g_sort g_sort natT natT (step 5 0)) (tRel 0).
Definition alternate x := [member (on_root (fork (step 3 x) (step 3 0))); member (on_root callback)].
Definition ds := stage_completed input.

Example descent :
  ScopedDescent.test 0 ds (F.I.raw (alternate 1)) = true /\
  ScopedDescent.test 0 ds (F.I.raw (alternate 2)) = false.
Proof. vm_compute. split; reflexivity. Qed.

Definition executable x := @template_recursive_guard ScopedDescent.template
  Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds false [] (F.I.raw (alternate x)).
Example decisions : executable 1 = true /\ executable 2 = false.
Proof. vm_compute. split; reflexivity. Qed.

Lemma evidence : ScopedDescent.evidence Fix Σ.1 ds (alternate 1).
Proof.
  apply (R.checked_evidence Σ ds (alternate 1)).
  - vm_compute. reflexivity.
  - reflexivity.
  - exact (proj1 descent).
Qed.

Lemma accepted : fix_guard Σ [] (alternate 1).
Proof.
  exists Σ.1, (alternate 1), ds. split.
  - constructor. apply staged_translation_completed. vm_compute. reflexivity.
  - split; [exact evidence|constructor].
Qed.

Example typed i (hi : i < 2) : Σ ⨾ [] ⊢ tFix (alternate 1) i : arrow.
Proof.
  have local : wf_local Σ [] by constructor.
  destruct (CandidateTyping.block_sound Σ [] (alternate 1) local
    ltac:(vm_compute; reflexivity)) as [sigs bodies].
  destruct i as [|[|i]]; [| |lia].
  all: match goal with |- typing _ _ (tFix ?mf ?k) _ =>
    apply (type_Fix Σ [] mf k (nth k mf (member zero))) end; [exact local|exact accepted|reflexivity|
    exact (All_def_type_c_of sigs)|exact (All_def_body_c_of bodies)|reflexivity|constructor].
Qed.

Lemma syntax x (hx : x < 3) : F.endomorphisms nat_kn data (F.I.inspected (alternate x)).
Proof.
  intros d [<-|[<-|[]]]; split; try (exists g_name, g_sort, g_sort; split; reflexivity).
  all: split; [reflexivity|]; split; [exists g_name, g_sort, g_sort, natT; split; reflexivity|].
  all: exists g_name, g_sort, g_sort, natT; eexists; split; [reflexivity|].
  all: apply F.select; try reflexivity; try lia; try solve [intros []].
  1,3: intros [|[|[|k]]] c e; cbn in e; try discriminate; injection e as <-;
       eexists; split; reflexivity.
  all: intros [|[|[|k]]] c b hc hb; cbn in hc,hb; try discriminate;
       injection hc as <-; injection hb as <-; try solve [apply F.construct; intros a []].
  - apply F.construct. intros a [<-|[<-|[]]]; apply F.call; cbn; intuition lia.
  - apply F.apply_local; [cbn; lia|intros []|]. apply F.call; cbn; intuition lia.
Qed.

Import D D.L.

(** The same two-member data flow includes the rejected call on the
    original argument. Only the successful scan supplies a certificate. *)
Example nondecreasing_shape : F.endomorphisms nat_kn data (F.I.inspected (alternate 2)).
Proof. apply syntax. lia. Qed.

Theorem solution g (env : guard_environment Σ g) Γ final
    (hp : @fix_prems sprop_checker_flags ScopedDescent.policy Σ g Γ final)
    (path : ScopedDescent.family Fix Σ.1 (alternate 1) Σ.1 final)
    v γ (sat : satisfies v (global_ext_constraints Σ)) (ctx : sat_ctx g v γ Γ) :
    exS (list ZFSet) (uniqueS (fix_sol #|final| (fix_tys g v γ final) (fix_bods g v γ final))).
Proof.
  refine (F.scoped_fields Σ g env nat_kn binary data _ _ _ _ _ _
    Γ final hp Σ.1 ds _ evidence path (syntax 1 ltac:(lia)) v γ sat ctx).
  - left. vm_compute. reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

(** Both members have a closed leaf branch. The replay proof
    synthesizes a constant function for each, without using the
    identity or the endomorphism hypothesis. *)
Example replay_mutual g (env : guard_environment Σ g) :
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ [] ->
      exS (list ZFSet) (uniqueS (fix_sol 2 (fix_tys g v γ (alternate 1)) (fix_bods g v γ (alternate 1))))).
Proof.
  refine (R.checked_block Σ g env nat_kn binary data _ eq_refl eq_refl eq_refl eq_refl eq_refl
    ds (alternate 1) _ eq_refl _ eq_refl _ _ _).
  1: left.
  2: constructor; apply staged_translation_completed.
  all: vm_compute; reflexivity.
Qed.

(** The recursive slots in [fork_context] are separated by a natural
    number. The guard checks the calls. The locality proof also has
    to distinguish the label from either child. *)
Module Labelled.
Definition child := vass g_name g_sort accT.
Definition fork_context := [child; field; child].
Definition ctor (name : ident) args : constructor_body :=
  {| cstr_name := name; cstr_args := args; cstr_indices := [];
     cstr_type := it_mkProd_or_LetIn args g_sort accT;
     cstr_arity := context_assumptions args |}.
Definition data : one_inductive_body :=
  {| ind_name := "labelled"; ind_indices := []; ind_sort := g_sort; ind_type := tSort g_sort;
     ind_type_sort := Sort.super g_sort; ind_kelim := Some IntoAny;
     ind_ctors := [ctor "tip" []; ctor "fork" fork_context];
     ind_projs := []; ind_relevance := Relevant |}.
Definition binary := block_with data.
Definition Σ := (mk_global_env u [(acc_kn,InductiveDecl binary); (nat_kn,InductiveDecl numbers)] r,
  Monomorphic_ctx).
Definition ds := stage_completed
  (match trans_global_decl acc_kn (InductiveDecl binary) with
   | Some d => (acc_kn,d) :: inputs | None => [] end).

(** [tree -> forall X : Type, (nat -> X -> X) -> X -> X].
    The label is passed to the combining function between the two visits.
    The branch context starts with right, label, left, accumulator,
    combining function and result type, followed by the root and self. *)
Definition poly_sort := Sort.sort_of_product Sort.type1 g_sort.
Definition block_sort := Sort.sort_of_product g_sort poly_sort.
Definition endo j := tProd g_name g_sort g_sort (tRel j) (tRel (S j)).
Definition combine j := tProd g_name g_sort g_sort natT (endo (S j)).
Definition pass := tProd g_name g_sort g_sort (combine 0) (endo 1).
Definition polymorphic := tProd g_name Sort.type1 g_sort (tSort g_sort) pass.
Definition accumulator_type := tProd g_name g_sort poly_sort accT polymorphic.
Definition visit pos acc :=
  tApp g_name g_sort g_sort (tRel 5) (tRel 6)
    (tApp g_name g_sort g_sort (combine 5) (endo 6)
      (tApp g_name Sort.type1 g_sort (tSort g_sort) pass
        (tApp g_name g_sort poly_sort accT polymorphic (tRel 7) (tRel pos))
        (tRel 5)) (tRel 4)) acc.
Definition fold_branch x :=
  visit x (tApp g_name g_sort g_sort (tRel 5) (tRel 6)
    (tApp g_name g_sort g_sort natT (endo 6) (tRel 4) (tRel 1))
    (visit 0 (tRel 3))).
Definition fold_body x :=
  tCase (mk_case_info (mkInd acc_kn 0) 0 Relevant)
    {| puinst := g_inst; pparams := []; pindices := []; psort := g_sort;
       pcontext := [child]; preturn := tRel 3 |} (tRel 3)
    [mk_branch [] (tRel 0); mk_branch fork_context (fold_branch x)].
Definition accumulate x : mfixpoint :=
  [mkdef _ _ g_name accumulator_type
    (tLambda g_name g_sort poly_sort accT polymorphic
      (tLambda g_name Sort.type1 g_sort (tSort g_sort) pass
        (tLambda g_name g_sort g_sort (combine 0) (endo 1)
          (tLambda g_name g_sort g_sort (tRel 1) (tRel 2) (fold_body x))))) 0 block_sort].
Definition check_accumulator x := @template_recursive_guard ScopedDescent.template
  Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds false [] (F.I.raw (accumulate x)).

Example accumulator_checks :
    check_accumulator 2 = true /\ check_accumulator 6 = false /\
    ScopedDescent.test 0 ds (F.I.raw (accumulate 2)) = true /\
    ScopedDescent.test 0 ds (F.I.raw (accumulate 6)) = false.
Proof. vm_compute. repeat split. Qed.

Example accumulator_bodies : CandidateTyping.block Σ [] (accumulate 2) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma accumulator_evidence : ScopedDescent.evidence Fix Σ.1 ds (accumulate 2).
Proof.
  exact (R.checked_evidence Σ ds (accumulate 2) accumulator_bodies eq_refl
    (proj1 (proj2 (proj2 accumulator_checks)))).
Qed.

Lemma accumulator_accepted : fix_guard Σ [] (accumulate 2).
Proof.
  exists Σ.1, (accumulate 2), ds. split.
  - constructor. apply staged_translation_completed. vm_compute. reflexivity.
  - split; [exact accumulator_evidence|constructor].
Qed.

Example accumulator_typed : Σ ⨾ [] ⊢ tFix (accumulate 2) 0 : accumulator_type.
Proof.
  have local : wf_local Σ [] by constructor.
  destruct (CandidateTyping.block_sound Σ [] (accumulate 2) local accumulator_bodies)
    as [sigs bodies].
  apply (type_Fix Σ [] (accumulate 2) 0 (nth 0 (accumulate 2) (member zero)));
    [exact local|exact accumulator_accepted|reflexivity|exact (All_def_type_c_of sigs)|
     exact (All_def_body_c_of bodies)|reflexivity|constructor].
Qed.

Example payload_position :
    F.payloads acc_kn 4 (ctor "fork" fork_context) = [5].
Proof. vm_compute. reflexivity. Qed.

Lemma accumulator_shape :
    forall d, In d (F.I.inspected (accumulate 2)) ->
      F.shape acc_kn data (F.I.inspected (accumulate 2)) d.
Proof. apply R.fields_ok. vm_compute. reflexivity. Qed.

Theorem accumulator_solution g (env : guard_environment Σ g) Γ final
    (hp : @fix_prems sprop_checker_flags ScopedDescent.policy Σ g Γ final)
    (path : ScopedDescent.family Fix Σ.1 (accumulate 2) Σ.1 final)
    v γ (sat : satisfies v (global_ext_constraints Σ)) (ctx : sat_ctx g v γ Γ) :
    exS (list ZFSet) (uniqueS (fix_sol #|final| (fix_tys g v γ final) (fix_bods g v γ final))).
Proof.
  refine (F.scoped_arguments Σ g env acc_kn binary data _ _ _ _ _ _
    Γ final hp Σ.1 ds _ accumulator_evidence path accumulator_shape _ v γ sat ctx).
  - left. vm_compute. reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - intros d [<-|[]]. eexists.
    apply F.abstract_arg; [reflexivity|]. apply F.abstract_arg; [reflexivity|].
    apply F.abstract_arg; [reflexivity|]. apply F.abstract_arg; [reflexivity|].
    eapply F.parameter with (j:=0) (d:=vass g_name g_sort (tRel 1)). reflexivity.
Qed.

(** The leaf returns the accumulator under four binders. *)
Example replay_accumulator g (env : guard_environment Σ g) :
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ [] ->
      exS (list ZFSet) (uniqueS (fix_sol 1 (fix_tys g v γ (accumulate 2)) (fix_bods g v γ (accumulate 2))))).
Proof.
  refine (R.checked_block Σ g env acc_kn binary data _ eq_refl eq_refl eq_refl eq_refl eq_refl
    ds (accumulate 2) _ eq_refl _ eq_refl _ _ _).
  1: left.
  2: constructor; apply staged_translation_completed.
  all: vm_compute; reflexivity.
Qed.

(** Reading the label as a subtree fails even though the same child
    position works on either side of it. *)
Example reject_payload :
    R.fields acc_kn data (F.I.inspected (accumulate 1)) = false.
Proof. vm_compute. reflexivity. Qed.

End Labelled.

Module Concrete.
Local Existing Instance structural_guard_checker.
Local Abbreviation base := (empty_ext empty_global_env).
Local Abbreviation nums := (empty_ext (add_global_decl empty_global_env (nat_kn,InductiveDecl numbers))).

(** The three declarations have a nullary constructor and a constructor
    with a telescope of direct recursive or previously declared fields. *)
Ltac binder_context :=
  first [solve [constructor] |
    constructor; [binder_context|apply ReplayObligations.checked_binder; [reflexivity|];
      apply (ReplayObligations.check_sound _ 4); [binder_context|vm_compute; reflexivity]]].
Ltac sorted_fields :=
  first [exact tt |
    split; [sorted_fields|split; [|constructor; reflexivity];
      apply ReplayObligations.checked_binder; [reflexivity|];
      apply (ReplayObligations.check_sound _ 4); [binder_context|vm_compute; reflexivity]]].
Ltac check_ctor :=
  constructor;
  [reflexivity|reflexivity|split; [exact tt|]; exists g_sort; split;
    [apply (ReplayObligations.check_sound _ 12); [constructor|vm_compute; reflexivity]
    |constructor; split; [exact I|reflexivity]]
  |sorted_fields|constructor|exact I].
Ltac check_data sorts idecl :=
  refine {| onInductives := _; onParams := _; onNpars := _; onVariance := _; onNparsRec := _ |};
  [constructor; [|constructor]; refine {| ind_cunivs := [[];sorts] |};
    [reflexivity|reflexivity
    |split; [exact tt|]; exists (Sort.super g_sort); split;
       [apply type_Sort; [constructor|apply wf_sort_type0]|constructor; split; reflexivity]
    |constructor; [check_ctor|constructor; [check_ctor|constructor]]
    |exact tt
    |split; constructor; try (left; reflexivity); repeat first [right; apply leq_sort_refl | constructor]
    |reflexivity]
  |constructor|reflexivity|reflexivity|constructor|exact (bodies_sorts_uniform_singleton _)
  |reflexivity
  |right; constructor; [|constructor]; constructor; [apply cpc_outer_conclusion; constructor|];
    constructor; [|constructor]; repeat apply cpc_outer_product;
    first [apply cpa_closed; reflexivity
      |apply cpa_recursive with (body:=idecl); [reflexivity|constructor|split; reflexivity]
      |apply cpc_outer_conclusion; constructor]
  |repeat constructor].

Lemma tree_decl : on_inductive (lift_typing typing) base nat_kn binary.
Proof. check_data [g_sort;g_sort] data. Qed.
Lemma nat_decl : on_inductive (lift_typing typing) base nat_kn numbers.
Proof. check_data [g_sort] (hd data numbers.(ind_bodies)). Qed.
Lemma labelled_decl : on_inductive (lift_typing typing) nums acc_kn Labelled.binary.
Proof. check_data [g_sort;g_sort;g_sort] Labelled.data. Qed.

Lemma tree_wf : wf Σ.1.
Proof.
  split; [exact (LeanGuardBoundary.environment_wf (gc:=structural_guard_checker)).1|].
  constructor; [constructor|]. constructor; [constructor|exact LeanGuardBoundary.empty_udecl|exact tree_decl].
Qed.
Lemma labelled_wf : wf Labelled.Σ.1.
Proof.
  split; [exact tree_wf.1|]. constructor.
  - constructor; [constructor|]. constructor; [constructor|exact LeanGuardBoundary.empty_udecl|exact nat_decl].
  - constructor; [constructor; [discriminate|constructor]|exact LeanGuardBoundary.empty_udecl|exact labelled_decl].
Qed.

(** Construct the interpretation of the declarations independently
    with the structural guard, then solve the scoped equations in it. *)
Ltac build_environment E well :=
  let full := fresh "full" in
  assert (full : @TypingModel sprop_checker_flags structural_guard_checker E) by
    (refine (@production_typing_model sprop_checker_flags structural_guard_checker false
       shape_guard_solves E eq_refl _ _ _ _);
     [split; [exact well|constructor; exact LeanGuardBoundary.empty_udecl]
     |repeat constructor|vm_compute; reflexivity|discriminate]);
  destruct full as [model _];
  exact (@gm_guard_environment sprop_checker_flags structural_guard_checker postel_positivity_criterion
    postel_positivity_stable _ (fun _ _ _ _ => Logic.I) E.1 _ Monomorphic_ctx E.1
    (env_gm _ model) (wf_postel _ well) eq_refl).

Definition trees := genv_of Σ.1.(declarations).
Definition labelled := genv_of Labelled.Σ.1.(declarations).

Example mutual_in_model :
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx trees v γ [] ->
      exS (list ZFSet) (uniqueS (fix_sol 2 (fix_tys trees v γ (alternate 1))
        (fix_bods trees v γ (alternate 1))))).
Proof. apply replay_mutual. build_environment Σ tree_wf. Qed.

Example accumulator_in_model :
    Box (forall v γ, satisfies v (global_ext_constraints Labelled.Σ) -> sat_ctx labelled v γ [] ->
      exS (list ZFSet) (uniqueS (fix_sol 1 (fix_tys labelled v γ (Labelled.accumulate 2))
        (fix_bods labelled v γ (Labelled.accumulate 2))))).
Proof. apply Labelled.replay_accumulator. build_environment Labelled.Σ labelled_wf. Qed.

End Concrete.
End MutualFields.
