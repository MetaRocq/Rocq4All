(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICWfUniverses PCUICPositivityDefault PCUICReflect.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard.
From MetaRocq.SetModel Require Import SetTheory ReplayObligations ModelLeanGuard ConsistencySpec LeanReplayDirect.
From MetaRocq.SetModel Require CandidateTyping.
Set Default Goal Selector "!".
Local Existing Instance sprop_checker_flags.

(** * A closed instance of the replay consistency theorem

    A concrete global environment with [nat], proved well formed (with
    [Qed]) at the production positivity criterion and under the replay
    guard. [LeanReplayDirect.replay_consistency_production] then yields
    consistency with no hypothesis left. *)
Module NatEnv.
Definition g_name : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition g_sort := Sort.type0.
Definition nat_kn : kername := (MPfile ["ReplayClosedNat"], "nat").
Definition nat_ind := mkInd nat_kn 0.
Definition g_inst : Instance.t := [].
Definition natT := tInd nat_ind g_inst [].
Definition zero := tConstruct nat_ind 0 g_inst [].
Definition succ t := tConstruct nat_ind 1 g_inst [t].
Definition ctorO : constructor_body :=
  {| cstr_name := "O"; cstr_args := []; cstr_indices := []; cstr_type := natT; cstr_arity := 0 |}.
Definition ctorS : constructor_body :=
  {| cstr_name := "S"; cstr_args := [vass g_name g_sort natT]; cstr_indices := [];
     cstr_type := tProd g_name g_sort g_sort natT natT; cstr_arity := 1 |}.
Definition nat_body : one_inductive_body :=
  {| ind_name := "nat"; ind_indices := []; ind_sort := g_sort; ind_type := tSort g_sort;
     ind_type_sort := Sort.super g_sort; ind_kelim := Some IntoAny; ind_ctors := [ctorO; ctorS];
     ind_projs := []; ind_relevance := Relevant |}.
Definition nat_block : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 0; ind_npars_rec := 0; ind_params := []; ind_bodies := [nat_body];
     ind_universes := Monomorphic_ctx; ind_variance := None |}.
Definition env0 := add_global_decl empty_global_env (nat_kn, InductiveDecl nat_block).
Definition Σ0 : global_env_ext := (env0, Monomorphic_ctx).

Section Wf.
Context {gc : GuardChecker}.
Local Abbreviation prefix := (empty_ext empty_global_env).

Local Lemma ctorO_wf : on_constructor (lift_typing typing) prefix nat_kn nat_block 0 nat_body [] ctorO [].
Proof.
  constructor; try reflexivity.
  - split; [exact tt|]. exists g_sort. split.
    + apply (ReplayObligations.check_sound _ 2); [constructor|vm_compute; reflexivity].
    + constructor. split; [exact I|reflexivity].
  - constructor.
Qed.

Local Lemma ctorS_wf : on_constructor (lift_typing typing) prefix nat_kn nat_block 0 nat_body [] ctorS [g_sort].
Proof.
  constructor; try reflexivity.
  - split; [exact tt|]. exists g_sort. split.
    + apply (ReplayObligations.check_sound _ 3); [constructor|vm_compute; reflexivity].
    + constructor. split; [exact I|reflexivity].
  - cbn. refine (tt, (_, _)); [|constructor; reflexivity].
    split; [exact tt|]. exists g_sort. split.
    + apply (ReplayObligations.check_sound _ 2); [constructor|vm_compute; reflexivity].
    + constructor. split; reflexivity.
  - constructor.
Qed.

Local Lemma block_wf : on_inductive (lift_typing typing) prefix nat_kn nat_block.
Proof.
  refine {| onInductives := _; onParams := _; onNpars := _; onVariance := _; onNparsRec := _ |}.
  - constructor; [|constructor]. refine {| ind_cunivs := [[];[g_sort]] |}.
    + reflexivity.
    + reflexivity.
    + split; [exact tt|]. exists (Sort.super g_sort). split.
      * apply type_Sort; [constructor|apply wf_sort_type0].
      * constructor. split; reflexivity.
    + constructor; [exact ctorO_wf|].
      constructor; [exact ctorS_wf|constructor].
    + exact tt.
    + split; [constructor; left; reflexivity|].
      constructor. constructor; [constructor|].
      constructor; [|constructor]. constructor; [|constructor].
      right. apply leq_sort_refl.
    + reflexivity.
  - constructor.
  - reflexivity.
  - reflexivity.
  - constructor.
  - exact (bodies_sorts_uniform_singleton _).
  - reflexivity.
  - right. constructor; [|constructor].
    constructor; [apply cpc_outer_conclusion; constructor|].
    constructor; [|constructor].
    eapply cpc_outer_product; [change natT with (tInd nat_ind (abstract_ind_instance nat_block) []); eapply cpa_recursive with (body := nat_body)|apply cpc_outer_conclusion; constructor].
    all: try reflexivity; try constructor.
    all: reflexivity.
  - repeat constructor.
Qed.
Local Lemma empty_universes : on_global_univs ContextSet.empty.
Proof.
 repeat split.
 - intros x member. exfalso. now apply UnivConstraintSet.empty_spec in member.
 - intros x member. unfold global_levels in member. cbn in member.
   apply LevelSet.singleton_spec in member. subst x. reflexivity.
 - exists {|valuation_mono:=fun _=>xH;valuation_poly:=fun _=>0|}.
   intros x member. exfalso. now apply UnivConstraintSet.empty_spec in member.
Qed.
Local Lemma empty_udecl : on_udecl ContextSet.empty Monomorphic_ctx.
Proof.
 repeat split.
 - intros x member. exfalso. now apply LevelSet.empty_spec in member.
 - intros x member. exfalso. now apply UnivConstraintSet.empty_spec in member.
 - exists {|valuation_mono:=fun _=>xH;valuation_poly:=fun _=>0|}.
   intros x member. apply UnivConstraintSet.union_spec in member.
   destruct member as[member|member];exfalso;now apply UnivConstraintSet.empty_spec in member.
Qed.
Lemma env0_wf : wf env0.
Proof.
  split; [exact (box empty_universes)|].
  constructor; [constructor|]. constructor; [constructor|exact empty_udecl|exact block_wf].
Qed.
Lemma env0_wf_ext : wf_ext Σ0.
Proof. split; [exact env0_wf|exact (box empty_udecl)]. Qed.
End Wf.

(** A recursive constant on [nat]. In the successor branch the recursive
    call sits under a beta-redex: [f n] matches [n], and on [S m] applies
    [fun y => match y with O => O | S k => f k end] to [m]. The structural
    guard rejects it (the nested match is on [y], not on a subterm of [n]
    until after beta); the replay guard accepts it. *)
Definition x := vass g_name g_sort natT.
Definition fn := tProd g_name g_sort g_sort natT natT.
Definition ci := mk_case_info nat_ind 0 Relevant.
Definition pred1 : predicate term :=
  {| puinst := g_inst; pparams := []; pindices := []; psort := g_sort;
     pcontext := [x]; preturn := natT |}.
Definition ncase i t := tCase ci pred1 (tRel i) [mk_branch [] zero; mk_branch [x] t].
Definition apply_nat f a := tApp g_name g_sort g_sort natT natT f a.
Definition lam_nat t := tLambda g_name g_sort g_sort natT natT t.
Definition rule_def := {| dname := g_name; dtype := fn;
   dbody := lam_nat (ncase 0 (apply_nat (lam_nat (ncase 0 (apply_nat (tRel 4) (tRel 0)))) (tRel 0)));
   rarg := 0; dsort := g_sort |}.
Definition rule := [rule_def].
Definition f_kn : kername := (MPfile ["ReplayClosedNat"],"f").
Definition f_body : constant_body :=
  {| cst_type := fn; cst_body := Some (tFix rule 0); cst_universes := Monomorphic_ctx;
     cst_relevance := Relevant; cst_quot := None; cst_height := 0; cst_abbrev := false;
     cst_opaque := false |}.
Definition env1 := add_global_decl env0 (f_kn, ConstantDecl f_body).
Definition Σ1 : global_env_ext := (env1, Monomorphic_ctx).

Section RuleBody.
Context {gc : GuardChecker}.
Local Definition result a :=
  let U := tSort g_sort in
  let s := Sort.super g_sort in
  tApp g_name g_sort s natT U (tLambda g_name g_sort s natT U natT) a.

Local Lemma push Γ : wf_local Σ0 Γ -> wf_local Σ0 (x :: Γ).
Proof.
  intro w. constructor; [exact w|].
  apply ReplayObligations.checked_binder; [reflexivity|].
  apply (ReplayObligations.check_sound Σ0 2); [exact w|vm_compute; reflexivity].
Qed.

Local Lemma motive_beta Γ a :
  wf_local Σ0 Γ -> Σ0 ⨾ Γ ⊢ a : natT ->
  convSpec0 typing Σ0 Γ (result a) natT (tSort g_sort).
Proof.
  intros w arg. pose proof (push Γ w) as ext.
  unfold result. eapply (conv_beta _ _ _ g_name natT natT a (tSort g_sort)
    g_sort (Sort.super g_sort)
    g_name natT (tSort g_sort) g_sort (Sort.super g_sort)).
  - apply ReplayObligations.checked_binder; [reflexivity|].
    apply (ReplayObligations.check_sound Σ0 2); [exact w|vm_compute; reflexivity].
  - apply (ReplayObligations.check_sound Σ0 2); [exact ext|vm_compute; reflexivity].
  - apply (ReplayObligations.check_sound Σ0 2); [exact ext|vm_compute; reflexivity].
  - exact arg.
  - apply ReplayObligations.checked_binder; [reflexivity|].
    apply (ReplayObligations.check_sound Σ0 2); [exact w|vm_compute; reflexivity].
  - apply (ReplayObligations.check_sound Σ0 2); [exact ext|vm_compute; reflexivity].
  - apply (ReplayObligations.check_sound Σ0 2); [exact ext|vm_compute; reflexivity].
  - exact arg.
  - apply (ReplayObligations.check_sound Σ0 3); [exact w|vm_compute; reflexivity].
Qed.

Local Lemma typed_case i Γ b :
  wf_local Σ0 Γ -> Σ0 ⨾ Γ ⊢ tRel i : natT ->
  Σ0 ⨾ (x :: Γ) ⊢ b : natT -> Σ0 ⨾ Γ ⊢ ncase i b : natT.
Proof.
  intros w arg step.
  have ext := push Γ w.
  have ctx : case_predicate_context ci nat_block nat_body pred1 = [x].
  { apply eqb_eq. vm_compute. reflexivity. }
  have ret : case_type [x] pred1 [] (tRel i) = result (tRel i).
  { reflexivity. }
  apply (type_Conv _ _ _ (result (tRel i)) _ g_sort); [|apply (ReplayObligations.check_sound Σ0 2); [exact w|vm_compute; reflexivity]
                     |exact (motive_beta _ _ w arg)].
  rw -ret -ctx.
  apply (type_Case Σ0 Γ ci pred1 (tRel i) [mk_branch [] zero; mk_branch [x] b] []
    g_sort nat_block nat_body).
  - split; [apply lookup_global_Some_if_In; reflexivity|reflexivity].
  - rw ctx. apply (ReplayObligations.check_sound Σ0 2); [exact ext|vm_compute; reflexivity].
  - exact arg.
  - constructor; try reflexivity.
    + split; [reflexivity|constructor; [reflexivity|constructor]].
    + rw ctx. exact (wf_local_c_of_wf_local ext).
    + vm_compute. repeat constructor.
    + constructor.
  - constructor.
    + repeat constructor.
    + constructor.
      * split; [constructor|].
        cbn zeta. match goal with |- context [case_branch_type ?i ?m ?d ?p ?br ?mot ?k ?cd] =>
          have E : case_branch_type i m d p br mot k cd = ([],result zero)
            by (apply eqb_eq; vm_compute; reflexivity) end. rw E.
        split; [exact (wf_local_c_of_wf_local w)|].
        split.
        -- eapply (type_Conv _ _ _ natT _ g_sort).
           ++ apply (ReplayObligations.check_sound Σ0 2); [exact w|vm_compute; reflexivity].
           ++ apply (ReplayObligations.check_sound Σ0 5); [exact w|vm_compute; reflexivity].
           ++ apply conv_Sym. apply (motive_beta Γ zero w).
              apply (ReplayObligations.check_sound Σ0 2); [exact w|vm_compute; reflexivity].
        -- apply (ReplayObligations.check_sound Σ0 5); [exact w|vm_compute; reflexivity].
      * constructor; [|constructor]. split; [vm_compute; repeat constructor|].
        cbn zeta. match goal with |- context [case_branch_type ?i ?m ?d ?p ?br ?mot ?k ?cd] =>
          have E : case_branch_type i m d p br mot k cd = ([x],result (succ (tRel 0)))
            by (apply eqb_eq; vm_compute; reflexivity) end. rw E.
        split; [exact (wf_local_c_of_wf_local ext)|]. split.
        -- eapply (type_Conv _ _ _ natT _ g_sort).
           ++ exact step.
           ++ apply (ReplayObligations.check_sound Σ0 5); [exact ext|vm_compute; reflexivity].
           ++ apply conv_Sym. apply (motive_beta _ (succ (tRel 0)) ext).
              apply (ReplayObligations.check_sound Σ0 2); [exact ext|vm_compute; reflexivity].
        -- apply (ReplayObligations.check_sound Σ0 5); [exact ext|vm_compute; reflexivity].
  - rw ctx ret. apply (type_App _ _ _ g_name natT (tSort g_sort)
      g_sort (Sort.super g_sort) _).
    + apply ReplayObligations.checked_binder; [reflexivity|].
      apply (ReplayObligations.check_sound Σ0 2); [exact w|vm_compute; reflexivity].
    + apply (ReplayObligations.check_sound Σ0 2); [exact ext|vm_compute; reflexivity].
    + apply (ReplayObligations.check_sound Σ0 3); [exact w|vm_compute; reflexivity].
    + exact arg.
Qed.

Lemma fn_ctx : wf_local Σ0 (fix_context rule).
Proof.
  constructor; [constructor|].
  apply ReplayObligations.checked_binder; [reflexivity|].
  apply (ReplayObligations.check_sound Σ0 4); [constructor|vm_compute; reflexivity].
Qed.

Lemma typed_body : Σ0 ⨾ (fix_context rule) ⊢ rule_def.(dbody) : fn.
Proof.
  have w := fn_ctx.
  have w1 := push _ w. have w2 := push _ w1.
  have w3 := push _ w2. have w4 := push _ w3.
  apply type_Lambda.
  - apply ReplayObligations.checked_binder; [reflexivity|].
    apply (ReplayObligations.check_sound Σ0 2); [exact w|vm_compute; reflexivity].
  - apply (ReplayObligations.check_sound Σ0 2); [exact w1|vm_compute; reflexivity].
  - apply typed_case; [exact w1| |].
    + apply (ReplayObligations.check_sound Σ0 2); [exact w1|vm_compute; reflexivity].
    + apply (type_App _ _ _ g_name natT natT g_sort g_sort _).
      * apply ReplayObligations.checked_binder; [reflexivity|].
        apply (ReplayObligations.check_sound Σ0 2); [exact w2|vm_compute; reflexivity].
      * apply (ReplayObligations.check_sound Σ0 2); [exact w3|vm_compute; reflexivity].
      * apply type_Lambda.
        -- apply ReplayObligations.checked_binder; [reflexivity|].
           apply (ReplayObligations.check_sound Σ0 2); [exact w2|vm_compute; reflexivity].
        -- apply (ReplayObligations.check_sound Σ0 2); [exact w3|vm_compute; reflexivity].
        -- apply typed_case; [exact w3| |].
           ++ apply (ReplayObligations.check_sound Σ0 2); [exact w3|vm_compute; reflexivity].
           ++ apply (ReplayObligations.check_sound Σ0 4); [exact w4|vm_compute; reflexivity].
      * apply (ReplayObligations.check_sound Σ0 2); [exact w2|vm_compute; reflexivity].
Qed.
End RuleBody.
End NatEnv.

(** The closed instance of [replay_consistency_production]: every premise
    is discharged for the concrete environment [NatEnv.Σ0] under the replay
    guard with the production hint selection. *)
Module ClosedNat (Import Z : IZFU) (Import C : ChoiceOp Z).
Module LR := LeanReplayDirect.LeanReplayDirect Z C.
Module R := LR.R.
Import NatEnv.

Definition find : R.hints := R.bounded_stages R.completed_stage.

Lemma env0_axiom_free : axiom_free env0.
Proof. repeat constructor. Qed.

Lemma env0_wf_replay :
  @wf_ext (@pcuic_positivity_criterion sprop_checker_flags (R.replay_guard find))
    sprop_checker_flags (R.replay_guard find) Σ0.
Proof. exact (@env0_wf_ext (R.replay_guard find)). Qed.

Section Replay.
Local Instance replay_gc : GuardChecker := R.replay_guard find.

(** The replay guard decides [rule]; the structural guard does not. *)
Example rule_replay_specific :
  R.replay_guardb find Σ0 [] rule = true /\ GuardDef.structural_guard Fix env0 rule = false.
Proof. vm_compute. split; reflexivity. Qed.

Lemma f_typed : Σ0 ⨾ [] ⊢ tFix rule 0 : fn.
Proof.
  eapply (ReplayObligations.checked_fix Σ0 6 [] rule 0 rule_def).
  - constructor.
  - vm_compute. reflexivity.
  - reflexivity.
  - econstructor 2 with (s:=g_sort); [repeat constructor| |constructor].
    apply (ReplayObligations.check_sound Σ0 4); [constructor|vm_compute; reflexivity].
  - econstructor 2 with (s:=g_sort); [repeat constructor|exact typed_body| |constructor].
    apply (ReplayObligations.check_sound Σ0 4); [exact fn_ctx|vm_compute; reflexivity].
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - apply (CandidateTyping.CandidateTyping.domains_check_sound Σ0 [] rule);
      [exact fn_ctx|vm_compute; reflexivity].
Qed.

Lemma env1_wf : wf env1.
Proof.
  split; [exact (box NatEnv.empty_universes)|].
  constructor.
  - constructor; [constructor|]. constructor; [constructor|exact NatEnv.empty_udecl|exact NatEnv.block_wf].
  - constructor.
    + constructor; [|constructor]. cbn. intros h; inversion h.
    + exact NatEnv.empty_udecl.
    + split.
      * split; [exact f_typed|]. exists g_sort. split.
        -- apply (ReplayObligations.check_sound Σ0 2); [constructor|vm_compute; reflexivity].
        -- constructor; split; [exact I|reflexivity].
      * constructor. rw /on_quot_decl. cbn. exact I.
Qed.

Lemma env1_wf_replay :
  @wf_ext (@pcuic_positivity_criterion sprop_checker_flags (R.replay_guard find))
    sprop_checker_flags (R.replay_guard find) Σ1.
Proof. split; [exact env1_wf|exact (box NatEnv.empty_udecl)]. Qed.
End Replay.

Theorem nat_only_consistent : forall na s t, Sort.is_propositional s = true ->
  @typing sprop_checker_flags (R.replay_guard find) Σ0 []
    t (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False.
Proof.
  intros na s t hs ht.
  refine (LR.replay_consistency_production find Σ0 na s t eq_refl env0_wf_replay
           env0_axiom_free _ hs ht).
  (* [direct_okb] of the production instance, by computation. *)
  vm_compute. reflexivity.
Qed.
(** Stage 2: [nat] together with the replay-specific recursive constant
    [f := tFix rule 0]. *)
Theorem nat_env_consistent : forall na s t, Sort.is_propositional s = true ->
  @typing sprop_checker_flags (R.replay_guard find) Σ1 []
    t (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False.
Proof.
  intros na s t hs ht.
  refine (LR.replay_consistency_production find Σ1 na s t eq_refl env1_wf_replay
           _ _ hs ht).
  - repeat constructor; cbn; intros _; discriminate.
  - vm_compute. reflexivity.
Qed.
End ClosedNat.
