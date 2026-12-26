(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuard
  PCUICLiftSubst PCUICFixObligation PCUICCumulativitySpec.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateGuardSpecification TemplateConversionFoundations
  TemplateDirectCheckEliminations TemplateConversionDeltaHeightSoundness.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuardTests.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets SetModelGuardSpecification
  CandidateTyping ReadbackEnvironmentTests ScopedDescent ScopedFields.
Import EnvironmentTests TemplateConversionContexts.

Module MutualFields (Import Z : IZFU).
Module D := SetModelGuardSpecification.SetModelGuardSpecification Z.
Module F := ScopedFields.ScopedFields Z D.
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
  exists 0. split; [vm_compute; reflexivity|]. split.
  - exists sprop_checker_flags, ScopedDescent.policy, [], Monomorphic_ctx. split; [reflexivity|].
    destruct (@CandidateTyping.block_sound sprop_checker_flags Σ ScopedDescent.policy [] (alternate 1)
      ltac:(constructor) ltac:(vm_compute; reflexivity)) as [_ bodies].
    inversion bodies as [|? ? h1 rest]. inversion rest as [|? ? h2 _].
    constructor. constructor; [exact (rewrites_refl _ _ _ h1.1)|].
    constructor; [exact (rewrites_refl _ _ _ h2.1)|constructor].
  - apply ScopedDescent.certify. exact (proj1 descent).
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
  all: apply F.select; try reflexivity; try lia.
  1,3: intros [|[|[|k]]] c e; cbn in e; try discriminate; injection e as <-;
       eexists; split; reflexivity.
  all: intros b [<-|[<-|[]]]; cbn; try solve [apply F.construct; intros a []].
  - apply F.construct. intros a [<-|[<-|[]]]; apply F.call; cbn; lia.
  - apply F.apply_local; [cbn; lia|]. apply F.call; cbn; lia.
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
  refine (F.scoped_fields Σ g env nat_kn binary data _ _ _ _ _ _ _
    Γ final hp Σ.1 ds _ evidence path (syntax 1 ltac:(lia)) v γ sat ctx).
  - left. vm_compute. reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - intros c [<-|[<-|[]]] d hd; [contradiction|].
    destruct hd as [<-|[<-|[]]]; split; reflexivity.
Qed.

End MutualFields.
