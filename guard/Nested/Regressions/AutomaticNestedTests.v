(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICGuardSpecification PCUICPositivityDefault PCUICInstDef PCUICCases
  PCUICFixObligation PCUICReflect.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification
  TemplateDirectInductiveCorrectness TemplateDirectCheckEliminations TemplateConversionFoundations.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuardTests TemplateLeanGuard.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SetModel Require Import SetTheory ModelLeanGuardTests
  ReplayObligations ReplayDepth ReplayCases NestedCertificate NestedMethodTyping AutomaticNested.
From MetaRocq.PCUIC Require PCUICAlphaAdmissible PCUICComparisonPositivity.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonInduction.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateStructuralGuardTyping PCUICFixShape.
Import TemplateConversionContexts.
Set Default Goal Selector "!".

Module MutualCalls (Z : IZFU) (C : ChoiceOp Z).
Module A := AutomaticNested Z C.
Module T := NestedMethod Z C.
Module M := T.M.
Module R := T.R.
Module X := T.X.
Local Existing Instance sprop_checker_flags.
Local Abbreviation E := M.local_env.
Local Abbreviation fn := R.fn.
Local Abbreviation ds := M.staged_numbers.

(** f (S n) = g n n, g a (S n) = f n. The callee's
    signature determines which argument needs to decrease. *)
Definition wrapped_calls (wrap back : term -> term) (major : nat) : mfixpoint :=
  let to_g := R.apply_nat
     (tApp g_name g_sort g_sort natT fn (tRel 2) (tRel 0)) (tRel major) in
  let to_f := R.apply_nat (tRel 4) (tRel 0) in
  [{| dname := g_name; dtype := fn; dsort := g_sort; rarg := 0;
      dbody := R.lam_nat natT (X.target_case 1 (wrap to_g)) |};
   {| dname := g_name; dtype := R.binary; dsort := g_sort; rarg := 1;
      dbody := tLambda g_name g_sort g_sort natT fn
        (R.lam_nat natT (X.target_case 2 (back to_f))) |}].

Definition calls wrap := wrapped_calls wrap (fun t => t).
Definition block := calls (fun t => t).
Definition captured := calls (R.apply_nat (tRel 4)) 0.

Definition twice := calls (fun x => R.apply_nat (tRel 4) (R.apply_nat (tRel 4) x)) 0.
(** The first member calls method zero under four binders. The second
    calls method one under five binders, including its extra argument. *)
Definition methods := R.ambient ++ R.ambient.
Definition separate := wrapped_calls (R.apply_nat (tRel 4)) (R.apply_nat (tRel 6)) 0.

Definition raw := map template_erased_definition captured.
Local Ltac verify w := apply (ReplayObligations.check_sound E 12); [exact w|vm_compute; reflexivity].
Local Ltac binder w := apply ReplayObligations.checked_binder; [reflexivity|verify w].

Section Typing.
Context {gc : GuardChecker}.
Lemma two Γ : wf_local E Γ ->
  wf_local E (vass g_name g_sort R.binary :: vass g_name g_sort fn :: Γ).
Proof. intro w. have w1 := T.extend_fn _ w. constructor 2; [exact w1|binder w1]. Qed.

End Typing.
Local Ltac signatures w :=
  apply All_def_type_of_c;
  repeat (econstructor 2 with (s:=g_sort); [repeat constructor|verify w|]); constructor.

Local Ltac bodies w :=
  let w0 := fresh "w0" in let w1 := fresh "w1" in
  let w2 := fresh "w2" in let w3 := fresh "w3" in
  pose proof (two _ w) as w0;
  pose proof (T.extend _ w0) as w1; pose proof (T.extend _ w1) as w2;
  pose proof (T.extend _ w2) as w3;
  apply All_def_body_of_c;
  econstructor 2 with (s:=g_sort); [repeat constructor| |verify w0|];
  [apply type_Lambda; [binder w0|verify w1|];
   apply (T.step 1); [exact w1|verify w2|verify w1]|
   econstructor 2 with (s:=g_sort); [repeat constructor| |verify w0|constructor];
   apply type_Lambda; [binder w0|verify w1|];
   apply type_Lambda; [binder w1|verify w2|];
   apply (T.step 2); [exact w2|verify w3|verify w2]].

Section OpenTyping.
Context {gc : GuardChecker}.
Lemma open_types : All (on_def_type (lift_typing1 (typing E)) R.ambient) captured.
Proof. signatures T.ambient_wf. Qed.

Lemma open_bodies :
  All (on_def_body (lift_typing1 (typing E)) (fix_context captured) R.ambient) captured.
Proof. bodies T.ambient_wf. Qed.

Lemma twice_types : All (on_def_type (lift_typing1 (typing E)) R.ambient) twice.
Proof. signatures T.ambient_wf. Qed.

Lemma twice_bodies :
  All (on_def_body (lift_typing1 (typing E)) (fix_context twice) R.ambient) twice.
Proof. bodies T.ambient_wf. Qed.

Lemma methods_wf : wf_local E methods.
Proof. exact (T.extend_fn _ T.ambient_wf). Qed.

Lemma separate_types : All (on_def_type (lift_typing1 (typing E)) methods) separate.
Proof. signatures methods_wf. Qed.

Lemma separate_bodies :
  All (on_def_body (lift_typing1 (typing E)) (fix_context separate) methods) separate.
Proof. bodies methods_wf. Qed.

End OpenTyping.
Section Automatic.
Local Existing Instance A.checker.
Definition run mf := NestedCertificate.run E ds false [] (map template_erased_definition mf).
Definition remaining mf := ReplayCases.remaining E [] mf (A.obligations E mf).
Example mutual :
  run (block 0) = true /\ A.Base.accepts E.1 (block 0) = false /\
  A.accepts E (block 0) = true /\ wf_fixpoint E (block 0) = true /\
  remaining (block 0) = [] /\ run (block 1) = false /\ A.accepts E (block 1) = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

Example callback :
  run (R.closed_callback g_name) = true /\
  A.accepts E (R.closed_callback g_name) = true /\
  remaining (R.closed_callback g_name) = [].
Proof. vm_compute. repeat split; reflexivity. Qed.

Lemma empty : wf_local E [].
Proof. constructor. Qed.

Theorem cross_calls : direct_recursive_witness_at (Σ:=E)
  (NestedCertificate.run E ds) [] false (map template_erased_definition (block 0)).
Proof.
  apply A.witness.
  - signatures empty.
  - bodies empty.
  - vm_compute. reflexivity.
  - apply CandidateTyping.CandidateTyping.domains_check_sound;
      [apply CandidateTyping.CandidateTyping.bodies_context; [exact empty|bodies empty]|vm_compute; reflexivity].
Qed.

Theorem callback_witness : direct_recursive_witness_at (Σ:=E)
  (NestedCertificate.run E ds) [] false (map template_erased_definition (R.closed_callback g_name)).
Proof.
  apply A.witness.
  - signatures empty.
  - have w : wf_local E (fix_context (R.closed_callback g_name)).
    { constructor 2; [exact empty|binder empty]. }
    have m : wf_local E (vass g_name g_sort R.consumer :: fix_context (R.closed_callback g_name)).
    { constructor 2; [exact w|binder w]. }
    have w1 := T.extend _ m. have w2 := T.extend _ w1. have w3 := T.extend _ w2.
    apply All_def_body_of_c.
    econstructor 2 with (s:=g_sort); [repeat constructor| |verify w|constructor].
    apply type_Lambda; [binder w|verify m|].
    apply type_Lambda; [binder m|verify w1|].
    apply (T.step 1); [exact w1| |verify w1].
    apply (T.step 2); [exact w2|verify w3|verify w2].
  - vm_compute. reflexivity.
  - apply CandidateTyping.CandidateTyping.domains_check_sound; [|vm_compute; reflexivity].
    change (wf_local E (fix_context (R.closed_callback g_name))).
    constructor 2; [exact empty|binder empty].
Qed.
Local Instance laws : GuardCheckerCorrect := A.correct sprop_checker_flags.

(** A free method around a cross-call survives erasure. Closed
    alignment cannot discharge this accepted input, even after choosing
    another annotation of exactly the same raw definitions. *)

Example open_run : NestedCertificate.run E ds false (trans_local R.ambient) raw = true.
Proof. vm_compute. reflexivity. Qed.

Theorem no_open_witness (kernel : direct_kernel_assumptions) :
  ~ direct_recursive_witness_at (Σ:=E)
      (NestedCertificate.run E ds) R.ambient false raw.
Proof.
  intro witness.
  destruct (witness captured eq_refl T.ambient_wf open_types open_bodies open_run)
    as [[[|d rest] [same ready]]]; [discriminate|].
  pose proof (@M.prefix_wf A.checker) as well.
  destruct (PCUICAlphaAdmissible.inversion_tFix (wfΣ := well) (ready 0 d eq_refl))
    as (decl & local & gd & selected & types & defs & shape & obs).
  destruct (kernel_injectivity kernel E well) as [inj].
  destruct (kernel_normalization kernel E well) as [norm].
  destruct (kernel_comparison kernel E well) as [cmp].
  have sk := template_guard_definitions_of_typed inj
    (PCUICNormalComparisonInduction.comparison_neutral_injectivity cmp) norm R.ambient (d :: rest)
    well (All_def_type_c_of types) (All_def_body_c_of defs).
  rw same in sk.
  change (A.accepts E (d :: rest) = true) in gd.
  unfold A.accepts in gd. rw A.align_skeleton -sk in gd.
  change (A.F.fallbackb E (d :: rest) = true) in gd.
  destruct (proj1 (A.F.fallback_accepts _ _) gd) as [structural|replay].
  - unfold FixShape.skeleton_accepted in structural. rw -sk in structural.
    vm_compute in structural. discriminate.
  - have cl := A.F.closed_replay_skeleton _ _ replay.
    rw -sk in cl. vm_compute in cl. discriminate.
Qed.

Theorem recovery_fails (kernel : direct_kernel_assumptions) :
  ~ @A.recover sprop_checker_flags (@pcuic_positivity_criterion sprop_checker_flags A.checker) _.
Proof.
  intro recover. apply (no_open_witness kernel).
  exact (A.blocks recover kernel E ds M.prefix_wf M.numbers_translation R.ambient false raw).
Qed.
End Automatic.
Section Open.
Local Instance open_policy : GuardChecker := A.F.lookup_replay ReplayDepth.bound.
Example open_alignment :
  A.F.lookup_replayb ReplayDepth.bound E R.ambient captured = true /\
  ReplayCases.remaining E R.ambient captured (@guard_obligations open_policy E captured) = [] /\
  A.F.lookup_replayb ReplayDepth.bound E [] (inst_mfix captured M.replace_method) = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

Theorem open_witness :
  @direct_recursive_witness_at sprop_checker_flags open_policy E
    (NestedCertificate.run E ds) R.ambient false raw.
Proof.
  intros initial erased w _ _ _. constructor. exists captured.
  split; [now rw erased|]. intros i d sel.
  refine (@type_Fix _ open_policy E R.ambient captured i d w _ sel
    (All_def_type_c_of (@open_types open_policy)) (All_def_body_c_of (@open_bodies open_policy)) _ _ _).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - refine (ReplayCases.complete E R.ambient captured _ w (@open_bodies open_policy) _).
    rw (proj1 (proj2 open_alignment)). constructor.
  - apply CandidateTyping.CandidateTyping.domains_check_sound;
      [exact (CandidateTyping.CandidateTyping.bodies_context E R.ambient captured w (@open_bodies open_policy))|vm_compute; reflexivity].
Qed.

Theorem substitution_failure flags : ~ @GuardCheckerCorrect flags open_policy.
Proof.
  intro correct.
  have ok : @fix_guard open_policy E [M.number] captured by vm_compute; reflexivity.
  pose proof (@guard_inst flags open_policy correct sprop_checker_flags _
    Fix E M.prefix_wf [] [M.number] captured M.replace_zero M.typed_zero ok) as after.
  change (A.F.lookup_replayb ReplayDepth.bound E [] (inst_mfix captured M.replace_zero) = true) in after.
  vm_compute in after. discriminate.
Qed.
End Open.
End MutualCalls.
