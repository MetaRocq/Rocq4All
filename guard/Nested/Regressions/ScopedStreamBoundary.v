(* Distributed under the terms of the MIT license. *)

(** A well-typed cofixpoint accepted by the scoped guard contradicts the
    cofixpoint exclusion required by GuardSolves. The fixpoint field is
    independent of this counterexample. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICWfUniverses PCUICFixObligation PCUICPositivityDefault PCUICReflect.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuardTests.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateGuardSpecification
  TemplateConversionFoundations TemplateDirectCheckEliminations TemplateConversionDeltaHeightSoundness.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets GuardPositivity ScopedFixSoundness GuardInst
  LeanGuardBoundary ReplayObligations ScopedDescent StreamGuard CandidateTyping.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard PCUICGuardCorrectProofs.
Import TemplateConversionContexts TemplateStaged.
Set Default Goal Selector "!".
Local Existing Instance ScopedDescent.policy.

(** The declarations are [Bit] and [Stream] with
    [Cons : Bit -> Stream -> Stream]. The closed cofixpoint
    [repeat := Cons lo repeat] passes the executable stream check.
    We construct the model of the declarations independently, using
    the structural guard. Constructor induction rules out any finite
    value of [Stream] in that model. *)
Module ScopedStream.
Module A := LeanGuardBoundary.
Definition key : kername := (MPfile ["Scoped"], "Stream").
Definition i := mkInd key 0.
Definition S := tInd i [] [].
Definition arg := vass g_name g_sort S.
Definition headarg := vass g_name g_sort A.U.
Definition cons : constructor_body :=
  {| cstr_name := "Cons"; cstr_args := [arg;headarg]; cstr_indices := [];
     cstr_type := it_mkProd_or_LetIn [arg;headarg] g_sort S; cstr_arity := 2 |}.
Definition data : one_inductive_body :=
  {| ind_name := "Stream"; ind_indices := []; ind_sort := g_sort; ind_type := tSort g_sort;
     ind_type_sort := Sort.super g_sort; ind_kelim := Some IntoAny;
     ind_ctors := [cons]; ind_projs := []; ind_relevance := Relevant |}.
Definition md : mutual_inductive_body :=
  {| ind_finite := CoFinite; ind_npars := 0; ind_npars_rec := 0;
     ind_params := []; ind_bodies := [data]; ind_universes := Monomorphic_ctx;
     ind_variance := None |}.
Definition Σ := empty_ext (add_global_decl A.env (key, InductiveDecl md)).
Definition ds := stage_completed (match trans_global_decls Σ.1.(declarations) with
  | Some t => t | None => [] end).
Definition repeat : def sort term := mkdef _ _ g_name S
  (tConstruct i 0 [] [A.u;tRel 0]) 0 g_sort.
Definition mf := [repeat].

Section Flags.
Context {cf : checker_flags}.
Example executable : @template_recursive_guard ScopedDescent.template
    Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds true [] (map template_erased_definition mf) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma accepted Γ : cofix_guard Σ Γ mf.
Proof.
  exists Σ.1, mf, ds. split.
  - constructor. apply staged_translation_completed. vm_compute. reflexivity.
  - split; [apply StreamGuard.certify; vm_compute; reflexivity|constructor].
Qed.
Lemma typed Γ (local : wf_local Σ Γ) : Σ ⨾ Γ ⊢ tCoFix mf 0 : S.
Proof.
  destruct (CandidateTyping.block_sound Σ Γ mf local
    ltac:(vm_compute; reflexivity)) as [sigs bodies].
  apply (type_CoFix Σ Γ mf 0 repeat); [exact local|apply accepted|reflexivity|
    exact (All_def_type_c_of sigs)|exact (All_def_body_c_of bodies)|reflexivity].
Qed.

Local Abbreviation prefix := A.Σ.
Local Abbreviation Ar := (arities_env prefix key md).
Section Decl.
Context {gc : GuardChecker}.
Lemma declaration : on_inductive (lift_typing typing) prefix key md.
Proof.
  refine {| onInductives := _; onParams := _; onNpars := _; onVariance := _; onNparsRec := _ |}.
  - constructor; [|constructor]. refine {| ind_cunivs := [[g_sort;g_sort]] |}.
    + reflexivity.
    + reflexivity.
    + split; [exact tt|]. exists (Sort.super g_sort). split.
      * apply type_Sort; [constructor|apply wf_sort_type0].
      * constructor. split; reflexivity.
    + constructor; [|constructor]. constructor; try reflexivity.
      * split; [exact tt|]. exists g_sort. split.
        -- apply (ReplayObligations.check_sound Ar 10); [constructor|vm_compute; reflexivity].
        -- constructor; split; [exact I|reflexivity].
      * split.
        -- split; [exact tt|]. split; [|constructor; reflexivity].
           apply ReplayObligations.checked_binder; [reflexivity|].
           apply (ReplayObligations.check_sound Ar 3); [constructor|reflexivity].
        -- split; [|constructor; reflexivity].
           apply ReplayObligations.checked_binder; [reflexivity|].
           apply (ReplayObligations.check_sound Ar 3); [|reflexivity].
           constructor; [constructor|]. apply ReplayObligations.checked_binder; [reflexivity|].
           apply (ReplayObligations.check_sound Ar 3); [constructor|reflexivity].
      * constructor.
    + exact tt.
    + split; constructor; try (left; reflexivity).
      repeat first [right; apply leq_sort_refl | constructor].
    + reflexivity.
  - constructor.
  - reflexivity.
  - reflexivity.
  - constructor.
  - exact (bodies_sorts_uniform_singleton _).
  - reflexivity.
  - right. constructor; [|constructor]. constructor; [|constructor].
    apply cpc_outer_product; [apply cpa_closed; reflexivity|].
    apply cpc_outer_product; [apply cpa_recursive with (body:=data);
      [reflexivity|constructor|split; reflexivity]|].
    apply cpc_outer_conclusion; constructor.
  - repeat constructor.
Qed.

Lemma well : wf Σ.
Proof.
  split; [exact (A.environment_wf (gc:=gc)).1|].
  constructor; [exact (A.environment_wf (gc:=gc)).2|]. constructor;
    [constructor; [discriminate|constructor]|exact A.empty_udecl|exact declaration].
Qed.
End Decl.


End Flags.
Module Boundary (Import Z : IZFU) (C : ChoiceOp Z).
Module F := FixSoundness Z C.
Module D := F.D.
Import D D.L BasicAst.
Section Flags.
Context {cf : checker_flags}.

Lemma full_model : @TypingModel cf structural_guard_checker structural_guard_checker Σ.
Proof.
  refine (@production_typing_model cf structural_guard_checker false
    shape_guard_solves Σ eq_refl _ _ _ _).
  - split; [exact (well (gc:=structural_guard_checker))|constructor; exact A.empty_udecl].
  - repeat constructor.
  - vm_compute. reflexivity.
  - discriminate.
Qed.

Definition g := genv_of Σ.1.(declarations).
Lemma environment : guard_environment (gc:=structural_guard_checker) Σ g.
Proof.
  destruct full_model as [model interp_ok].
  exact (@gm_guard_environment cf structural_guard_checker postel_positivity_criterion
    postel_positivity_stable _ (fun _ _ _ _ => I) Σ.1 g Monomorphic_ctx Σ.1
    (env_gm _ model) (wf_postel _ (well (gc:=structural_guard_checker))) eq_refl).
Qed.

Lemma no_stream v x : x ∈ g.(g_ind) i [] v [] -> FalseS.
Proof.
  intro hx. destruct full_model as [model _].
  assert (step : rec_step g key md [] v (fun _ _ _ => FalseS)).
  { intros [|[|j]] b k c pv iv bs hb hk _ _ fit ih; try discriminate.
    injection hb as <-. destruct k as [|[|k]]; try discriminate. injection hk as <-.
    destruct fit as [len [sat _]]. change (#|bs| ≡ 2) in len.
    eapply eqS_nat_elim; [exact len|]. destruct bs as [|a [|t []]]; cbn [List.length]; try discriminate. intros _.
    destruct sat as [_ [ht _]].
    refine (ih 0 arg [] i [] [] sProp eq_refl eq_refl eq_refl eq_refl ∅ empty_in_oneS _).
    exact (transpS (fun z => t ∈ z) (g_ind_abstract g (genv_of_ok _) md [] v i [] eq_refl) ht). }
  destruct (em_rec Σ.1 model key md [] v (fun _ _ _ => FalseS)
    ltac:(left; reflexivity) eq_refl step 0 [] x hx) as [bad]. exact bad.
Qed.


(** The model excludes a cofixpoint term itself. The premises only
    require its body to be in the model fragment. The recursive context
    would have to contain a stream, so its semantic judgment holds. *)
Lemma body : Pty Σ g (fix_context mf) repeat.(dbody) S.
Proof.
  split; [reflexivity|]. constructor.
  - intros v γ hv [_ [hx _]]. destruct (no_stream v (γ 0) hx).
  - intros. constructor.
Qed.

Lemma premises : cofix_prems Σ g [] mf.
Proof.
  destruct full_model as [_ sem].
  assert (sig : forall (gc : GuardChecker), @typing cf gc Σ [] S (tSort g_sort)).
  { intros gc. apply (ReplayObligations.check_sound _ 5); [constructor|reflexivity]. }
  assert (sig' : forall (gc : GuardChecker), @typing cf gc Σ (fix_context mf) S (tSort g_sort)).
  { intros gc. apply (ReplayObligations.check_sound _ 5); [|reflexivity].
    constructor; [constructor|]. apply ReplayObligations.checked_binder; [reflexivity|]. apply sig. }
  destruct (CandidateTyping.block_sound Σ [] mf localenv_nil
    ltac:(vm_compute; reflexivity)) as [_ bodies].
  inversion bodies as [|? ? [bd _] _]; subst.
  split; [constructor|]. split; [apply accepted|]. split.
  - constructor; [|constructor]. split; [exact tt|]. exists g_sort.
    split; [exact (sig _, sem _ _ _ (sig _))|constructor; split; reflexivity].
  - split; [|reflexivity]. constructor; [|constructor]. split; [exact (bd, body)|].
    exists g_sort. split; [exact (sig' _, sem _ _ _ (sig' _))|constructor; split; reflexivity].
Qed.

Theorem no_guard_solves spines :
    @GuardSolves cf ScopedDescent.policy
      (@pcuic_positivity_criterion cf ScopedDescent.policy) spines -> False.
Proof.
  intro sound. exact (sgs_cofix _ _ _ _ sound Σ g well [] mf premises).
Qed.

Theorem no_production_guard_solves spines :
    @GuardSolves cf ScopedDescent.policy postel_positivity_criterion spines -> False.
Proof.
  intro sound. exact (sgs_cofix _ _ _ _ sound Σ g (wf_postel _ well) [] mf premises).
Qed.
End Flags.
End Boundary.
End ScopedStream.
