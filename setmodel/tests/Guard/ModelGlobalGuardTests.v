(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From Stdlib Require Import ssreflect Bool.
From Equations Require Import Equations.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICAnnotationSkeleton.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard.
From MetaRocq.SafeChecker.GuardChecker Require PCUICStructuralGuardTests PCUICGuardCorrectProofs.
From MetaRocq.SetModel Require Import SetTheory ModelRecursorFamily ModelGlobalGuard ModelClosedRecursorTests
  NestedGenericHeadCapturesTests.
Import MetaRocq.SetModel.Nested.NestedGenericHeadCapturesTests.NestedFiniteTargetTests MetaRocq.SetModel.Nested.NestedGenericHeadCapturesTests.NestedPolynomialOpeningTests.

From MetaRocq.SafeChecker Require Import TemplateStaged TemplateConversionFoundations.
From MetaRocq.SafeChecker.GuardChecker Require TemplateMixedGuard.
Import TemplateConversionContexts.

Module GlobalTests (Z : IZFU).
Module T := ClosedTests Z.
Module G := ModelGlobalGuard.ModelGlobalGuard Z T.C.
Import T.

Example nested_dispatch :
  @fix_guard G.nested_guard fixture [] [rose 18 2 5 0].
Proof.
  apply G.dispatch_spec. vm_compute. reflexivity.
Qed.

Example nested_annotations :
  @guard_obligations G.nested_guard fixture [rose 18 2 5 0] = [].
Proof. vm_compute. reflexivity. Qed.

Example wrong_child :
  G.dispatchb fixture [rose 18 1 5 0] = true /\
  @guard_obligations G.nested_guard fixture [rose 18 1 5 0] =
    [FixShape.annotation_mismatch].
Proof. vm_compute. split; reflexivity. Qed.

Example missing_registration :
  @guard_obligations G.nested_guard npo_env [rose 18 2 5 0] =
    [FixShape.annotation_mismatch].
Proof. vm_compute. reflexivity. Qed.

(** Even when the inductives are unchanged, the referenced constant
    can disappear. The definition component rules out this change. *)
Definition without_rec : global_env_ext :=
  (mk_global_env ContextSet.empty (List.tl fixture.1.(declarations))
    Retroknowledge.empty, Monomorphic_ctx).

Lemma same_inductives : inductive_lookup_agree fixture.1 without_rec.1.
Proof.
  intros key md. change (
    (if key == kn then Some (ConstantDecl rec_decl) else lookup_env without_rec.1 key)
    = Some (InductiveDecl md) -> lookup_env without_rec.1 key = Some (InductiveDecl md)).
  destruct (key == kn); [discriminate|auto].
Qed.

Example missing_rec :
  @guard_obligations G.nested_guard without_rec [rose 18 2 5 0] =
    [FixShape.annotation_mismatch].
Proof. vm_compute. reflexivity. Qed.

Theorem constant_lookup_required :
  ~ guard_lookup_agree fixture.1 without_rec.1.
Proof.
  intros [_ keep].
  have e := keep kn rec_decl (tFix [list_rec 0] 0) eq_refl eq_refl.
  vm_compute in e. discriminate.
Qed.

(** Keep the name and signature fixed and change only the body. *)
Definition with_helper (body : option term) : global_env :=
  let decl := {| cst_type := rec_decl.(cst_type); cst_body := body;
    cst_universes := Monomorphic_ctx; cst_relevance := Relevant; cst_quot := None;
    cst_height := 0; cst_abbrev := false; cst_opaque := false |} in
  mk_global_env ContextSet.empty
    ((kn, ConstantDecl decl) :: without_rec.1.(declarations)) Retroknowledge.empty.

Lemma helper_body_required body :
  guard_lookup_agree fixture.1 (with_helper body) ->
  body = rec_decl.(cst_body).
Proof.
  intros [_ keep].
  have e := keep kn rec_decl (tFix [list_rec 0] 0) eq_refl eq_refl.
  unfold with_helper, lookup_env in e. cbn [declarations lookup_global fst snd] in e.
  now inversion e.
Qed.

Lemma helper_body_may_be_added :
  guard_lookup_agree (with_helper None) fixture.1.
Proof.
  split.
  - intros key md. unfold with_helper, fixture, lookup_env.
    cbn [declarations lookup_global fst snd].
    destruct (key == kn); [discriminate|auto].
  - intros key d b found body.
    unfold with_helper, lookup_env in found. unfold fixture, lookup_env.
    cbn [declarations lookup_global fst snd] in found |- *.
    destruct (key == kn); [|exact found].
    injection found as e. subst d. discriminate.
Qed.

(** Adding the recursor in the other direction preserves all successful
    lookups but changes the failed check. This explains the typing premise. *)
Lemma add_rec_agrees : guard_lookup_agree without_rec.1 fixture.1.
Proof.
  have keep : forall key decl, lookup_env without_rec.1 key = Some decl ->
    lookup_env fixture.1 key = Some decl.
  { intros key decl found. change (
      (if key == kn then Some (ConstantDecl rec_decl) else lookup_env without_rec.1 key)
      = Some decl).
    destruct (ReflectEq.eqb_spec key kn) as [->|]; [|exact found].
    vm_compute in found. discriminate. }
  split.
  - intros key md. apply keep.
  - intros key d b found _. exact (keep _ _ found).
Qed.

Example failed_obligations_change :
  @fix_guard G.nested_guard without_rec [] [rose 18 2 5 0] /\
  @guard_obligations G.nested_guard fixture [rose 18 2 5 0] <>
    @guard_obligations G.nested_guard without_rec [rose 18 2 5 0].
Proof.
  split.
  - apply G.dispatch_spec. vm_compute. reflexivity.
  - rw nested_annotations missing_rec. discriminate.
Qed.

Example mixed_lookup {cf : checker_flags} (Σ' : global_env_ext) :
  guard_lookup_agree fixture.1 Σ'.1 ->
  @guard_obligations G.nested_guard Σ' [rose 18 2 5 0] = [].
Proof.
  intro agree.
  have typed : All (on_obligation (@typing cf G.nested_guard fixture) [])
    (@guard_obligations G.nested_guard fixture [rose 18 2 5 0]).
  { rw nested_annotations. constructor. }
  rw (@G.nested_obligations_lookup cf fixture Σ' [] _ agree nested_dispatch typed).
  exact nested_annotations.
Qed.

(** Arity completion has a separate, unconditional law. While the
    registered list is still being declared, its arities shadow the
    complete block. The candidate passes, but registration fails. *)
Definition list_arities := arities_env fixture npo_name npo_block.

Example arities_pending :
  @fix_guard G.nested_guard list_arities [] [rose 18 2 5 0] /\
  @guard_obligations G.nested_guard list_arities [rose 18 2 5 0] =
    [FixShape.annotation_mismatch].
Proof.
  split.
  - apply G.dispatch_spec. vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.

Theorem mixed_completion_fails {cf : checker_flags} :
  ~ @GuardObligationsCorrect cf G.nested_guard.
Proof.
  intro laws.
  have declared : declared_minductive fixture.1 npo_name npo_block.
  { right. right. left. reflexivity. }
  have e := @guard_obligations_complete cf G.nested_guard laws
    fixture npo_name npo_block [] [rose 18 2 5 0] declared (proj1 arities_pending).
  rw nested_annotations (proj2 arities_pending) in e. discriminate.
Qed.

Example no_cofix :
  ~ @cofix_guard G.nested_guard fixture [] [rose 18 2 5 0].
Proof. exact (fun h => h). Qed.
Module S := PCUICStructuralGuardTests.
Definition structural_env : global_env_ext := (S.g_env, Monomorphic_ctx).
Example structural_dispatch :
  @fix_guard G.nested_guard structural_env [] S.structural /\
  @guard_obligations G.nested_guard structural_env S.structural =
  @guard_obligations structural_guard_checker structural_env S.structural /\
  #|@guard_obligations G.nested_guard structural_env S.structural| = 2.
Proof.
  have n := S.obligations_structural.
  destruct (FixShape.fix_obligations S.g_env S.structural) as [obs|] eqn:plan; [|discriminate].
  have guard : @fix_guard structural_guard_checker structural_env [] S.structural.
  { apply structural_guard_spec. exact S.guard_accepts_structural. }
  destruct (G.structural_path structural_env [] S.structural obs plan guard) as [ok eq].
  split; [exact ok|]. rw eq. split.
  - rw structural_obligations_spec. unfold FixShape.fix_obligation_list, structural_env.
    cbn [fst]. now rw plan.
  - now injection n.
Qed.

(** Raising is a genuine change of the annotated type. *)
Definition raised_rose := up_def Sort.type1 (rose 18 2 5 0).
Example raised_dispatch :
  @fix_guard G.nested_guard fixture [] [raised_rose] /\
  @guard_obligations G.nested_guard fixture [raised_rose] =
    @guard_obligations G.nested_guard fixture [rose 18 2 5 0].
Proof.
  have r : raised_mfix [rose 18 2 5 0] [raised_rose].
  { constructor; [right; now exists Sort.type1|constructor]. }
  split; [exact (G.raise_guard _ _ _ _ r nested_dispatch)|exact (G.raise_obligations _ _ _ r)].
Qed.

(** The skeleton forgets the result sort of an application. Replacing
    this sort by Prop makes the call erase in the model. The skeleton guard
    admits both versions. The obligations rule out the erased result. *)
Definition erased_result :=
  let d := rose 18 2 5 0 in
  {| dname := d.(dname); dsort := d.(dsort); rarg := d.(rarg); dbody := d.(dbody);
     dtype := fold_right (tProd na u u)
       (tApp na u Sort.sProp (tSort u) (tSort u) (tRel 6) (tRel 0)) (pre ++ [A]) |}.

Example same_skeleton :
  map skeleton_def [rose 18 2 5 0] = map skeleton_def [erased_result].
Proof. reflexivity. Qed.

Example erased_skeleton_admitted :
  @fix_guard G.nested_guard fixture [] [erased_result].
Proof. exact (G.reannotate _ _ _ _ same_skeleton nested_dispatch). Qed.

Example erased_obligation :
  @guard_obligations G.nested_guard fixture [erased_result] = [FixShape.annotation_mismatch].
Proof. vm_compute. reflexivity. Qed.

(** Both annotations produce the very same Template syntax. A decision
    on that syntax alone cannot recover the two PCUIC obligation lists. *)
Definition erased_block (d : def sort term) := [template_erased_definition d].

Example same_template : erased_block (rose 18 2 5 0) = erased_block erased_result.
Proof. reflexivity. Qed.

Example template_candidate_found :
  TemplateMixedGuard.route (stage_completed []) (erased_block (rose 18 2 5 0)) =
    TemplateMixedGuard.NeedsAnnotations.
Proof. vm_compute. reflexivity. Qed.

Example template_annotation_decisions :
  let r := TemplateMixedGuard.route (stage_completed []) (erased_block (rose 18 2 5 0)) in
  TemplateMixedGuard.template_only r = false /\
  TemplateMixedGuard.decide (fun _ => G.annotations fixture.1 [rose 18 2 5 0]) r = true /\
  TemplateMixedGuard.decide (fun _ => G.annotations fixture.1 [erased_result]) r = false.
Proof. vm_compute. repeat split. Qed.

Theorem no_template_obligation_recovery
    (recover : TemplateBasicAst.mfixpoint Ast.term -> list fix_obligation) :
  ~ (forall d, recover (erased_block d) = @guard_obligations G.nested_guard fixture [d]).
Proof.
  intro all. have h := all (rose 18 2 5 0).
  rw same_template (all erased_result) nested_annotations erased_obligation in h. discriminate.
Qed.

Example erased_result_rejected {cf : checker_flags} Γ :
  All (on_obligation (@typing cf G.nested_guard fixture) Γ)
    (@guard_obligations G.nested_guard fixture [erased_result]) -> False.
Proof.
  rw erased_obligation. intro typed.
  pose proof (All_nth_error _ _ _ 0 FixShape.annotation_mismatch typed eq_refl) as mismatch.
  exact (PCUICGuardCorrectProofs.typing_annotation_mismatch mismatch.1).
Qed.

(** Invert just the obligation premise, including through conversion
    and universe lifts. This uses no guard correctness instance. *)
Lemma fix_obligations_of_typing {cf : checker_flags} {gc : GuardChecker}
    {Σ : global_env_ext} {Γ defs n A} :
  @typing cf gc Σ Γ (tFix defs n) A ->
  All (on_obligation (@typing cf gc Σ) Γ) (@guard_obligations gc Σ defs).
Proof. intro h. depind h; eauto. Qed.

Example erased_fix_untypable {cf : checker_flags} Γ n A :
  @typing cf G.nested_guard fixture Γ (tFix [erased_result] n) A -> False.
Proof. intro h. exact (@erased_result_rejected cf Γ (fix_obligations_of_typing h)). Qed.

Example wrong_child_untypable {cf : checker_flags} Γ n A :
  @typing cf G.nested_guard fixture Γ (tFix [rose 18 1 5 0] n) A -> False.
Proof.
  intro h. have typed := fix_obligations_of_typing h.
  rw (proj2 wrong_child) in typed.
  have mismatch := All_nth_error _ _ _ 0 FixShape.annotation_mismatch typed eq_refl.
  exact (PCUICGuardCorrectProofs.typing_annotation_mismatch mismatch.1).
Qed.
End GlobalTests.
