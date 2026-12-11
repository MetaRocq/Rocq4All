(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICInduction
  PCUICPrimitiveFree PCUICCumulSize PCUICCases PCUICCaseInstantiation.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelInterp ModelTelescope ModelInductive.
From MetaRocq.SetModel Require ModelSound.
Import PCUICEnvironment.

Module ModelSyntax (Z : IZFU).
Include ModelInductive.ModelInductive Z.
Module Sound := ModelSound.ModelSound Z.

Lemma wfm_it_mkProd P Γ : forall k s T, wfm P k (it_mkProd_or_LetIn Γ s T) ->
  tclosed P k (List.rev Γ) /\ wfm P (#|Γ| + k) T.
Proof.
  induction Γ as [|d Γ IH]; intros k s T h.
  - split; [reflexivity|exact h].
  - change (it_mkProd_or_LetIn (d :: Γ) s T) with
      (it_mkProd_or_LetIn Γ (sort_of_prod_or_LetIn d s) (mkProd_or_LetIn d s T)) in h.
    destruct (IH _ _ _ h) as [h1 h2]. cbn [List.rev]. rw tclosed_app h1 List.length_rev. cbn [length].
    unfold mkProd_or_LetIn in h2. destruct d as [na [b|] ty sd]; cbn in h2 |- *.
    + apply andb_prop in h2 as [h2 h4]. apply andb_prop in h2 as [h2 h3]. apply andb_prop in h2 as [hb hty].
      rw hb hty. split; [reflexivity|exact h3].
    + apply andb_prop in h2 as [hty h3]. rw hty. split; [reflexivity|exact h3].
Qed.

Section FormationScope.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext).
Context (term_scope : forall Γ t T, Σ ;;; Γ |- t : T -> wfm (declared_name Σ) #|Γ| t).

Lemma wfl_tclosed_of_typing_scope Γ :
  All_local_env (lift_typing typing Σ) Γ -> tclosed (declared_name Σ.1) 0 (List.rev Γ).
Proof.
  induction 1 as [|Γ na s t context ih formed|Γ na s b t context ih formed]; cbn; [reflexivity| |];
    rw tclosed_app ih List.length_rev Nat.add_0_r; cbn.
  - destruct (Sound.lift_sort formed) as [typed _].
    pose proof (term_scope _ _ _ typed) as scope. now rw scope.
  - destruct (Sound.lift_sort formed) as [typed body].
    pose proof (term_scope _ _ _ typed) as scope.
    pose proof (term_scope _ _ _ body) as scope_body. now rw scope scope_body.
Qed.

Lemma sorts_tclosed_of_typing_scope Γ Δ sorts :
  sorts_local_ctx (lift_typing typing) Σ Γ Δ sorts ->
  tclosed (declared_name Σ.1) #|Γ| (List.rev Δ).
Proof.
  induction Δ as [|[na [b|] ty sort] Δ ih] in sorts |- *; cbn [List.rev]; [reflexivity| |].
  - intros [formed rest]. rw tclosed_app (ih _ formed) List.length_rev. cbn.
    destruct (Sound.lift_sort rest) as [typed body].
    pose proof (term_scope _ _ _ typed) as scope.
    pose proof (term_scope _ _ _ body) as scope_body.
    cbn in scope, scope_body. rw app_context_length in scope scope_body. now rw scope scope_body.
  - destruct sorts as [|u sorts]; [intros []|]. intros [formed [rest _]].
    rw tclosed_app (ih _ formed) List.length_rev. cbn.
    destruct (Sound.lift_sort rest) as [typed _]. pose proof (term_scope _ _ _ typed) as scope.
    cbn in scope. rw app_context_length in scope. now rw scope.
Qed.

End FormationScope.

Section Scope.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}.
Context (Σ : global_env_ext).
Context (cofix_rejected : forall Γ mfix, cofix_guard Σ Γ mfix -> False).
Context (primitive_free : PrimitiveFree Σ).

Abbreviation scope_typing := (fun Γ t T => ((Σ ;;; Γ |- t : T) ×
  is_true (wfm (declared_name Σ) #|Γ| t))%type).

Lemma scope_ctx_inst Γ args Δ :
  ctx_inst scope_typing Γ args Δ -> forallb (wfm (declared_name Σ) #|Γ|) args.
Proof.
  induction 1 as [|na s t i inst Δ [_ scope] _ ih|na s b t inst Δ _ ih]; cbn;
    [reflexivity|now rw scope ih|exact ih].
Qed.

Lemma scope_case_branches Γ ci mib component p ps brs :
  let motive := case_motive (case_predicate_context ci.(ci_ind) mib component p) p in
  case_branch_typing (fun _ Δ => All_local_env (lift_typing1 scope_typing) Δ)
    (fun _ => scope_typing) Σ Γ ci p ps mib component motive brs ->
  forallb (fun br => wfm (declared_name Σ) (#|br.(bcontext)| + #|Γ|) br.(bbody)) brs.
Proof.
  intros motive [_ branches]. apply (Sound.All2i_forallb _ _ _ _ _ branches).
  intros k ctor br [same [_ [[_ scope] _]]].
  len in scope. rw case_branch_type_fst in scope.
  unfold case_branch_context, case_branch_context_gen in scope.
  rw MRList.map2_length in scope. unfold pre_case_branch_context_gen in scope.
  rw inst_case_context_length cstr_branch_context_length in scope.
  have length_context : #|br.(bcontext)| = #|ctor.(cstr_args)|
    by (rw (All2_length same); apply cstr_branch_context_length).
  unfold forget_types in scope. rw length_map length_context Nat.min_id in scope.
  now rw length_context.
Qed.

Lemma typing_wfm_ind :
  (forall Γ t T, Σ ;;; Γ |- t : T -> is_true (wfm (declared_name Σ) #|Γ| t)) ×
  (forall Γ pb t u A, cumulSpec0 typing Σ Γ pb t u A -> unit).
Proof.
  apply (typing_cumulSpec0_ind Σ
    (fun Γ t _ => is_true (wfm (declared_name Σ) #|Γ| t))
    (fun _ _ _ _ _ => unit)); try solve [intros; exact tt].
  - intros Γ n decl _ found. cbn. apply Nat.ltb_lt. now apply nth_error_Some_length in found.
  - intros. reflexivity.
  - intros Γ na A B s1 s2 hA _ hB.
    destruct (Sound.lift_sort hA) as [[_ scopeA] _]. cbn. now rw scopeA hB.
  - intros Γ na A t B s1 s2 hA _ hB _ ht.
    destruct (Sound.lift_sort hA) as [[_ scopeA] _]. cbn. now rw scopeA hB ht.
  - intros Γ na b B t A s sA hb _ hA _ ht.
    destruct (Sound.lift_sort hb) as [[_ scopeB] [_ scopeb]]. cbn. now rw scopeb scopeB ht hA.
  - intros Γ t na A B sA sB u hA _ hB _ ht _ hu.
    destruct (Sound.lift_sort hA) as [[_ scopeA] _]. cbn. now rw scopeA hB ht hu.
  - intros Γ c u cb _ declared instance. cbn.
    unfold declared_name. apply existsb_exists. exists (c, ConstantDecl cb). split; [exact declared|]. cbn. apply eqb_refl.
  - intros Γ ind u args mib component _ declared instance arguments.
    cbn. apply andb_true_intro. split.
    + unfold declared_name. apply existsb_exists. exists (ind.(inductive_mind), InductiveDecl mib).
      split; [exact (proj1 declared)|]. cbn. apply eqb_refl.
    + exact (scope_ctx_inst _ _ _ arguments).
  - intros Γ ind k u args mib component ctor _ declared instance arguments.
    cbn. apply andb_true_intro. split.
    + unfold declared_name. apply existsb_exists. exists (ind.(inductive_mind), InductiveDecl mib).
      split; [exact (proj1 (proj1 declared))|]. cbn. apply eqb_refl.
    + exact (scope_ctx_inst _ _ _ arguments).
  - intros Γ ci p c brs indices ps mib component predctx motive declared _ _ _ scope_c sides branches _ _.
    have scope_branches := scope_case_branches _ _ _ _ _ _ _ branches.
    destruct sides as [_ _ _ _ _ _ _ arguments _ _ _ _].
    have scope_arguments := scope_ctx_inst _ _ _ arguments.
    cbn. rw scope_c scope_branches.
    rw forallb_app in scope_arguments. apply andb_prop in scope_arguments as [params _]. rw params. rw !andb_true_r.
    unfold declared_name. apply existsb_exists. exists (ci.(ci_ind).(inductive_mind), InductiveDecl mib).
    split; [exact (proj1 declared)|]. cbn. apply eqb_refl.
  - intros Γ p c u mib component ctor projection args s declared instance _ scope_c _ _ _ _ _.
    cbn. rw scope_c andb_true_r. unfold declared_name. apply existsb_exists.
    exists (p.(proj_ind).(inductive_mind), InductiveDecl mib).
    split; [exact (proj1 (proj1 (proj1 declared)))|]. cbn. apply eqb_refl.
  - intros Γ mfix n decl context guard found types bodies context_fix formed obligations.
    cbn. apply All_forallb. eapply All_impl; [exact (All_mix types bodies)|].
    intros d [type body]. apply andb_true_intro. split.
    + exact type.2.π2.1.2.
    + have scope := body.1.2. rw app_context_length fix_context_length in scope. exact scope.
  - intros. exfalso. match goal with h : cofix_guard _ _ _ |- _ => exact (cofix_rejected _ _ h) end.
  - intros. exfalso. match goal with h : primitive_constant _ _ = Some _ |- _ =>
      rw (primitive_free_constant _ _ (@primitive_free_ext _ primitive_free)) in h; discriminate h end.
  - intros Γ t A B s _ scope_t _ _ _ _. exact scope_t.
Qed.

Lemma typing_wfm Γ t T : Σ ;;; Γ |- t : T -> wfm (declared_name Σ) #|Γ| t.
Proof. exact (fst typing_wfm_ind Γ t T). Qed.
Lemma wfl_tclosed Γ :
  All_local_env (lift_typing typing Σ) Γ -> tclosed (declared_name Σ.1) 0 (List.rev Γ).
Proof. exact (wfl_tclosed_of_typing_scope Σ typing_wfm Γ). Qed.

Lemma sorts_tclosed Γ Δ sorts :
  sorts_local_ctx (lift_typing typing) Σ Γ Δ sorts ->
  tclosed (declared_name Σ.1) #|Γ| (List.rev Δ).
Proof. exact (sorts_tclosed_of_typing_scope Σ typing_wfm Γ Δ sorts). Qed.

End Scope.
End ModelSyntax.
