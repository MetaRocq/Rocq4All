(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect Bool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification
  PCUICLiftSubst PCUICReflect PCUICClosed PCUICInstDef PCUICCumulativitySpec
  PCUICPositivityDefault PCUICGuardCorrectSpec PCUICFixObligation.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateDirectCheckEliminations
  TemplateConversionFoundations TemplateDirectInductiveCorrectness TemplateRecursiveWellformed.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuardTests
  TemplateLeanGuard TemplateStructuralGuard TemplateStructuralGuardTyping PCUICFixShape
  TemplateDirectListGuard.
From MetaRocq.PCUIC Require PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonInduction.
From MetaRocq.SetModel Require Import CandidateTyping LeanGuardBoundary GuardNonrecursiveBranches
  ReplayCases ReplayObligations SetTheory MultipleBlocks AmbientMethods.
Import TemplateConversionContexts LeanGuardBoundary NonrecursiveBranches.
Set Default Goal Selector "!".

(** The first two definitions have different numbers of fixed arguments.
    As in [open_pair], the second calls an ambient method. Appending [n]
    copies of the first increases the index of the method by [n]. This
    preserves the Lean decision, typability and the two fallback failures. *)
Module RegistryBoundary.
Definition longer n : def sort term :=
  {| dname := g_name; dtype := long.(dtype); dsort := g_sort; rarg := 1;
     dbody := lam (arrow result_ty) (lam result_ty
        (matchU 0 (tApp g_name g_sort g_sort U U (tRel (4+n)) u))) |}.

Definition padded n := short :: longer n :: List.repeat short n.
Definition erased n := map template_erased_definition (padded n).

Lemma repeated {A} (p : A -> bool) x n :
  p x = true -> forallb p (List.repeat x n) = true.
Proof. intro ok. induction n; [reflexivity|]. cbn. now rw ok IHn. Qed.

Lemma arities n :
  map_option_out (map direct_check_one_fix (erased n)) =
    Some (key :: key :: List.repeat key n).
Proof.
  unfold erased, padded. cbn [map]. rw !List.map_repeat.
  have e : map_option_out (List.repeat (Some key) n) = Some (List.repeat key n).
  { induction n; [reflexivity|]. cbn [List.repeat map_option_out]. now rw IHn. }
  change (map_option_out (Some key :: Some key :: List.repeat (Some key) n) =
          Some (key :: key :: List.repeat key n)).
  cbn [map_option_out]. now rw e.
Qed.

Lemma accepted n : local_guard false (trans_local [method_arg]) (erased n) = true.
Proof.
  apply andb_true_iff. split.
  - change (match list_guard_route 1 ds false (LeanGuard.block (erased n)) with
            | Rejected => false | _ => true end = true).
    set (l := LeanGuard.block (erased n)).
    have rel : template_fix_relevance_uniform l = true.
    { unfold l, LeanGuard.block, erased, padded. cbn [map template_fix_relevance_uniform forallb].
      rw !List.map_repeat. apply andb_true_iff; split; [reflexivity|apply repeated; reflexivity]. }
    have g : DirectList.guard 1 ds l = true.
    { unfold DirectList.guard. apply andb_true_iff. split; [reflexivity|].
      set (ar := List.rev (map (fun d => TemplateBasicAst.rarg d) l)).
      have len : #|ar| = S (S n).
      { unfold ar,l,LeanGuard.block,erased,padded. rw List.length_rev !length_map.
        cbn [length]. now rw List.repeat_length. }
      unfold l, LeanGuard.block, erased, padded. cbn [map forallb]. rw !List.map_repeat.
      apply andb_true_iff; split; [|apply andb_true_iff; split; [|apply repeated]].
      all: unfold DirectList.check_body; cbn [DirectList.scan DirectList.independent_application];
        try reflexivity.
      clearbody ar.
      have scope : DirectList.independent_application 1 2 #|ar|
          (Ast.tApp (Ast.tRel (4+n)) [trans u]) = true.
      { rw len. change ((false || (4+n <=? 4+n)) && true && ((4+n <? 4+n+1) && true) = true).
        rw Nat.leb_refl. apply andb_true_iff; split; [reflexivity|].
        apply andb_true_iff; split; [apply Nat.ltb_lt; lia|reflexivity]. }
      cbv -[DirectList.independent_application DirectList.call_ok List.length ds].
      cbv -[DirectList.independent_application List.length] in scope.
      rw scope. reflexivity.
    }
    unfold list_guard_route. rw rel g. cbn [andb negb].
    destruct (template_structural_fix_guard _ _); [reflexivity|].
    destruct (DirectList.cases_only _ _ _); reflexivity.
  - unfold direct_wf_fixpoint. rw arities. unfold erased, padded.
    cbn [map forallb]. rw List.map_repeat.
    apply andb_true_iff. split.
    + apply andb_true_iff. split; [reflexivity|].
      apply andb_true_iff. split; [reflexivity|apply repeated; reflexivity].
    + apply andb_true_iff. split; [|reflexivity].
      apply andb_true_iff. split; [|reflexivity].
      apply andb_true_iff. split; [reflexivity|apply repeated; reflexivity].
Qed.

Lemma free n :
  closedn 0 (tFix (map template_guard_definition (erased n)) 0) = false.
Proof.
  unfold erased, padded. cbn [map closedn length forallb].
  rw !length_map List.repeat_length Nat.add_0_r.
  apply andb_false_iff. right. apply andb_false_iff. left.
  cbv -[Nat.ltb]. rw Nat.ltb_irrefl. reflexivity.
Qed.

Lemma different n :
  FixShape.fix_obligations_lk (FixShape.skeleton_lookup_ind env)
    (map template_guard_definition (erased n)) = None.
Proof.
  unfold FixShape.fix_obligations_lk, erased, padded. cbn [map map_option_out].
  destruct (map_option_out (map (FixShape.def_shape_lk (FixShape.skeleton_lookup_ind env))
      (map template_guard_definition (map template_erased_definition (List.repeat short n))))); reflexivity.
Qed.

Definition decl (d : def sort term) := vass d.(dname) d.(dsort) d.(dtype).
Lemma context_eq n :
  fix_context (padded n) = List.repeat (decl short) n ++ [decl long;decl short].
Proof.
  unfold fix_context, padded, mapi. cbn [mapi_rec List.rev].
  have eq : forall k,
    mapi_rec (fun i (d : def sort term) => vass d.(dname) d.(dsort) (lift i 0 d.(dtype)))
      (List.repeat short n) k = List.repeat (decl short) n.
  { intros k. induction n as [|n ih] in k |- *; [reflexivity|].
    cbn [List.repeat mapi_rec]. rw ih lift_closed; [reflexivity|reflexivity]. }
  rw eq List.rev_repeat -List.app_assoc. reflexivity.
Qed.

Lemma typed {cf : checker_flags} n :
  CandidateTyping.block Σ [method_arg] (padded n) = true.
Proof.
  unfold CandidateTyping.block. rw context_eq. apply andb_true_iff. split.
  - induction n; [reflexivity|]. change (ReplayCases.extend Σ [method_arg]
      (List.repeat (decl short) n ++ [decl long;decl short]) && true && true = true). now rw IHn.
  - set (Δ := List.repeat (decl short) n ++ [decl long;decl short]).
    have len : #|Δ| = 2+n.
    { unfold Δ. rw length_app List.repeat_length. cbn. lia. }
    have arg_at : nth_error ([method_arg] ,,, Δ) (2+n) = Some method_arg.
    { change (nth_error (Δ ++ [method_arg]) (2+n) = Some method_arg).
      have le : #|Δ| <= 2+n by now rw len.
      rw (List.nth_error_app2 Δ [method_arg] le). now rw len Nat.sub_diag. }
    have one : CandidateTyping.member Σ [method_arg] Δ short = true.
    { unfold CandidateTyping.member, CandidateTyping.member_with. rw lift_closed; [reflexivity|reflexivity]. }
    unfold padded. cbn [forallb]. rw one (repeated _ _ _ one) andb_true_l andb_true_r.
    unfold CandidateTyping.member, CandidateTyping.member_with. rw (lift_closed #|Δ| 0 (dtype (longer n)) eq_refl).
    apply andb_true_iff. split; [reflexivity|].
    clearbody Δ.
    repeat (apply andb_true_iff; split; try reflexivity).
    apply orb_true_iff. left. apply orb_true_iff. right.
    change (ReplayObligations.exactb Σ (arg :: arg :: ([method_arg] ,,, Δ))
        (tApp g_name g_sort g_sort U U (tRel (4+n)) u) U = true).
    repeat (apply andb_true_iff; split; try reflexivity).
    change (match nth_error ([method_arg] ,,, Δ) (2+n) with
      | Some d => ReplayObligations.field_type Σ (lift0 (S (4+n)) d.(decl_type)) fn
      | None => false end = true).
    rw arg_at (lift_closed (S (4+n)) 0 fn eq_refl). reflexivity.
Qed.

Module FiniteRegistries (Z : IZFU) (C : ChoiceOp Z).
Module B := MultipleBlocks Z C.
Import BlockIndex.

Definition width (entries : list entry) :=
  fold_right (fun e n => Nat.max #|AmbientMethods.source e.1| n) 0 entries.

Lemma unreserved depth entries mf :
  width entries < #|mf| -> B.reserved depth entries mf = false.
Proof.
  unfold B.reserved, candidates, width.
  induction entries as [|e es ih]; [reflexivity|].
  cbn [filter fold_right]. intros lt.
  destruct (tag depth e.1 == index depth mf) eqn:same.
  - apply eqb_eq in same. apply (f_equal (@length _)) in same.
    unfold tag,index,BlockIndex.key,nl_mfix,AmbientMethods.trim in same.
    rw !length_map in same. lia.
  - apply ih. lia.
Qed.

(** Any finite registry is too narrow for some accepted block.
    The number of members survives erasure and reannotation. *)
Theorem no_certificate_with_flags depth entries cf :
  ~ @direct_kernel_environment_certificate_with_flags (B.checker depth entries) lean_template_guard cf.
Proof.
  intros [gcc blocks assumptions].
  pose policy := B.checker depth entries.
  have well := @environment_wf cf policy.
  set (n := width entries).
  have witness := blocks Σ ds well translated [method_arg] false (erased n).
  destruct (@CandidateTyping.block_sound cf Σ policy [method_arg] (padded n)
    ambient_wf (typed n)) as [sigs defs].
  destruct (witness (padded n) eq_refl ambient_wf sigs defs (accepted n))
    as [[[|d rest] [same ready]]]; [discriminate|].
  destruct (PCUICAlphaAdmissible.inversion_tFix (wfΣ := well) (ready 0 d eq_refl))
    as (declared & local & gd & selected & types & bodies & shape & obs).
  destruct (kernel_injectivity assumptions Σ well) as [inj].
  destruct (kernel_normalization assumptions Σ well) as [norm].
  destruct (kernel_comparison assumptions Σ well) as [cmp].
  have sk := template_guard_definitions_of_typed inj
    (PCUICNormalComparisonInduction.comparison_neutral_injectivity cmp) norm [method_arg] (d :: rest)
    well (All_def_type_c_of types) (All_def_body_c_of bodies).
  rw same in sk.
  have wide : width entries < #|d :: rest|.
  { apply (f_equal (@length _)) in same. rw !length_map in same.
    rw same. unfold padded. cbn [length]. rw List.repeat_length. unfold n. lia. }
  change (B.accepts depth entries Σ (d :: rest)) in gd.
  unfold B.accepts in gd. rw (unreserved depth _ _ wide) in gd.
  destruct (proj1 (B.F.fallback_accepts _ _) gd) as [structural|replay].
  - unfold FixShape.skeleton_accepted in structural. rw -sk (different n) in structural.
    discriminate.
  - have cl := B.F.closed_replay_skeleton _ _ replay.
    rw -sk (free n) in cl. discriminate.
Qed.

Corollary no_certificate depth entries sprop :
  ~ @direct_kernel_environment_certificate (B.checker depth entries) lean_template_guard sprop.
Proof.
  exact (no_certificate_with_flags depth entries (TemplateDirectEnvCheck.cumulative_checker_flags sprop)).
Qed.

Section Kernel.
Context {cf : checker_flags} (depth : nat) (entries : list entry).
Local Instance policy : GuardChecker := B.checker depth entries.
Local Instance laws : GuardCheckerCorrect := B.correct depth entries cf.

Theorem no_coverage (kernel : direct_kernel_assumptions) :
  ~ @B.coverage depth entries cf pcuic_positivity_criterion.
Proof.
  intro covers. apply (no_certificate_with_flags depth entries cf).
  exact (certify_direct_blocks_with_flags cf (proj2 (B.kernel_blocks_iff depth entries) covers) kernel).
Qed.
End Kernel.
End FiniteRegistries.
End RegistryBoundary.
