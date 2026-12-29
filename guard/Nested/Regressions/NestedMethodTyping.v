(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICGuardSpecification PCUICGuardCorrectSpec PCUICPositivityDefault PCUICInstDef PCUICSigmaCalculus PCUICCases
  PCUICFixObligation PCUICReflect.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification
  TemplateDirectInductiveCorrectness TemplateDirectCheckEliminations TemplateConversionFoundations.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuardTests TemplateLeanGuard PCUICLeanGuard
  TemplateNestedStructuralGuard TemplateMethodSubstitution.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SetModel Require Import SetTheory ModelLeanGuardTests
  CandidateTyping ReplayObligations ReplayCases NestedCertificate.
Import TemplateConversionContexts.
Set Default Goal Selector "!".

Module NestedMethod (Z : IZFU) (C : ChoiceOp Z).
Module R := ReplayTests Z C.
Module X := R.X.
Module M := R.MethodSubstitution.
Module N := NestedCertificate.
Local Existing Instance sprop_checker_flags.
Local Abbreviation E := M.local_env.
Local Abbreviation A := R.ambient.
Local Abbreviation before := R.via_method.
Local Abbreviation after := (inst_mfix before M.replace_method).
Local Abbreviation returned := (inst_mfix before M.replace_returned).
Local Abbreviation let_block := (inst_mfix before M.replace_let).
Local Abbreviation capture := (inst_mfix before M.replace_capture).
Local Abbreviation nvar := M.number.
Local Abbreviation fn := R.fn.
Local Ltac verify w := apply (ReplayObligations.check_sound E 8); [exact w|vm_compute; reflexivity].
Local Ltac binder w := apply ReplayObligations.checked_binder; [reflexivity|verify w].

Section Typing.
Context {gc : GuardChecker}.

Lemma extend Γ : wf_local E Γ -> wf_local E (nvar :: Γ).
Proof. intro w. constructor 2; [exact w|binder w]. Qed.

Definition numbers_env (poly : bool) : global_env_ext :=
  (M.prefix, if poly then Polymorphic_ctx ([nAnon],UnivConstraintSet.empty) else Monomorphic_ctx).

Local Ltac check_in w :=
  match goal with p : bool |- _ =>
    apply (ReplayObligations.check_sound (numbers_env p) 8);
      [exact w|destruct p; vm_compute; reflexivity]
  end.

(** The same match is used at both depths. Its motive beta-reduces to nat. *)
Lemma step_in (poly : bool) h Δ b : let Γ := nvar :: Δ in
  wf_local (numbers_env poly) Γ -> (numbers_env poly) ⨾ (nvar :: Γ) ⊢ b : natT ->
  (numbers_env poly) ⨾ Γ ⊢ tRel 0 : natT -> (numbers_env poly) ⨾ Γ ⊢ X.target_case h b : natT.
Proof.
  intros Γ w body arg. have ext : wf_local (numbers_env poly) (nvar :: Γ).
  { constructor 2; [exact w|]. apply ReplayObligations.checked_binder; [reflexivity|check_in w]. }
  have ctx : case_predicate_context X.ci M.nums M.numbers X.pred1 = [nvar].
  { apply eqb_eq. vm_compute. reflexivity. }
  eapply (ReplayCases.matches_sound (numbers_env poly) _ _ (R.result (tRel 0))); [exact w| |].
  - change ((numbers_env poly) ⨾ Γ ⊢ X.target_case h b : case_type [nvar] X.pred1 [] (tRel 0)).
    rw -ctx. apply (type_Case (numbers_env poly) Γ X.ci X.pred1 (tRel 0)
      [X.right h b 0;X.right h b 1] [] g_sort M.nums M.numbers).
    + split; [apply lookup_global_Some_if_In; reflexivity|reflexivity].
    + rw ctx. check_in ext.
    + exact arg.
    + constructor; try reflexivity.
      * split; [reflexivity|constructor; [reflexivity|constructor]].
      * rw ctx. exact (wf_local_c_of_wf_local ext).
      * destruct poly; vm_compute; repeat constructor.
      * constructor.
    + constructor; [repeat constructor|]. constructor.
      * split; [constructor|]. cbn zeta.
        match goal with |- context [case_branch_type ?i ?m ?d ?p ?br ?mot ?k ?cd] =>
          have e : case_branch_type i m d p br mot k cd = ([],R.result zero)
            by (apply eqb_eq; vm_compute; reflexivity) end.
        rw e. split; [exact (wf_local_c_of_wf_local w)|]. split.
        -- apply (ReplayCases.matches_sound (numbers_env poly) _ _ natT); [exact w|check_in w|destruct poly; vm_compute; reflexivity].
        -- check_in w.
      * constructor; [|constructor]. split; [destruct poly; vm_compute; repeat constructor|]. cbn zeta.
        match goal with |- context [case_branch_type ?i ?m ?d ?p ?br ?mot ?k ?cd] =>
          have e : case_branch_type i m d p br mot k cd = ([nvar],R.result (succ (tRel 0)))
            by (apply eqb_eq; vm_compute; reflexivity) end.
        rw e. split; [exact (wf_local_c_of_wf_local ext)|]. split.
        -- apply (ReplayCases.matches_sound (numbers_env poly) _ _ natT); [exact ext|exact body|].
           (* The successor of the new binder is a closed constructor head. *)
           change (ReplayCases.matches (numbers_env poly) (nvar :: Γ) natT (R.result (succ (tRel 0))) = true).
           destruct poly; vm_compute; reflexivity.
        -- check_in ext.
    + rw ctx. apply (type_App _ _ _ g_name natT (tSort g_sort)
        g_sort (Sort.super g_sort) _); [apply ReplayObligations.checked_binder; [reflexivity|check_in w]|check_in ext|check_in w|exact arg].
  - destruct poly; vm_compute; reflexivity.
Qed.

Definition step := step_in false.

Lemma ambient_wf : wf_local E A.
Proof. have w : wf_local E [] by constructor. constructor 2; [exact w|binder w]. Qed.

Lemma extend_fn Γ : wf_local E Γ -> wf_local E (vass g_name g_sort fn :: Γ).
Proof. intro w. constructor 2; [exact w|binder w]. Qed.

Local Ltac prove_body w :=
  let w0 := fresh "w0" in let w1 := fresh "w1" in
  let w2 := fresh "w2" in let w3 := fresh "w3" in
  pose proof (extend_fn _ w) as w0;
  pose proof (extend _ w0) as w1; pose proof (extend _ w1) as w2; pose proof (extend _ w2) as w3;
  apply type_Lambda; [binder w0|verify w1|];
  apply (step 1); [exact w1| |verify w1];
  apply (step 2); [exact w2|verify w3|verify w2].

Local Ltac prove_signatures w :=
  apply All_def_type_of_c;
  econstructor 2 with (s:=g_sort); [repeat constructor|verify w|constructor].
Local Ltac prove_bodies w :=
  apply All_def_body_of_c;
  econstructor 2 with (s:=g_sort); [repeat constructor|prove_body w| |constructor];
  apply (ReplayObligations.check_sound E 8);
    [exact (extend_fn _ w)|vm_compute; reflexivity].

Lemma before_types : All (on_def_type (lift_typing1 (typing E)) A) before.
Proof. prove_signatures ambient_wf. Qed.
Lemma before_bodies :
  All (on_def_body (lift_typing1 (typing E)) (fix_context before) A) before.
Proof. prove_bodies ambient_wf. Qed.

Lemma after_types : All (on_def_type (lift_typing1 (typing E)) []) after.
Proof. have w : wf_local E [] by constructor. prove_signatures w. Qed.
Lemma after_bodies :
  All (on_def_body (lift_typing1 (typing E)) (fix_context after) []) after.
Proof. have w : wf_local E [] by constructor. prove_bodies w. Qed.

Lemma returned_types : All (on_def_type (lift_typing1 (typing E)) []) returned.
Proof. have w : wf_local E [] by constructor. prove_signatures w. Qed.
Lemma returned_bodies :
  All (on_def_body (lift_typing1 (typing E)) (fix_context returned) []) returned.
Proof. have w : wf_local E [] by constructor. prove_bodies w. Qed.

Lemma let_block_types : All (on_def_type (lift_typing1 (typing E)) []) let_block.
Proof. have w : wf_local E [] by constructor. prove_signatures w. Qed.
Lemma let_block_bodies :
  All (on_def_body (lift_typing1 (typing E)) (fix_context let_block) []) let_block.
Proof. have w : wf_local E [] by constructor. prove_bodies w. Qed.

Lemma capture_wf : wf_local E [nvar].
Proof. apply extend. constructor. Qed.
Lemma capture_types : All (on_def_type (lift_typing1 (typing E)) [nvar]) capture.
Proof. prove_signatures capture_wf. Qed.
Lemma capture_bodies :
  All (on_def_body (lift_typing1 (typing E)) (fix_context capture) [nvar]) capture.
Proof. prove_bodies capture_wf. Qed.
End Typing.

Local Ltac prove_domains :=
  constructor; apply CandidateTyping.CandidateTyping.domains_check_sound;
    [apply extend_fn; first [exact ambient_wf|exact capture_wf|constructor]
    |vm_compute; reflexivity].


Local Abbreviation ds := M.staged_numbers.
Local Abbreviation raw := (map template_erased_definition before).

Module MS := MethodSubstitution.
Local Definition locals := [Subterm [] [0]; Subterm [] [0]; Subterm [0] []].

(** The executable decision for the two nested matches is uniform in
    the substituted method. Its only argument is the recursive result. *)
Lemma method_accept Γ f :
  Ast.closedn #|Γ| (trans f) = true ->
  MS.supports [0] locals (Ast.lift 4 0 (trans f))
    [Ast.tApp (Ast.tRel 3) [Ast.tRel 0]] = true ->
  N.run E ds false (trans_local Γ)
    (map template_erased_definition (inst_mfix before (fun _ => f))) = true.
Proof.
  intros scope head.
  refine (ErasedMethods.executable_inst ds [f] E.1.(universes) E.2 E.1.(retroknowledge)
    Γ before _ _ eq_refl eq_refl eq_refl).
  - cbn [map forallb]. now rw scope.
  - unfold MS.block. constructor; [|constructor].
    unfold MS.member. split; [reflexivity|]. split; [apply MS.bare|].
    split; [apply MS.here|]. apply MS.bind; [reflexivity|].
    do 2 (apply MS.cases; [reflexivity|reflexivity|];
      intros [|[|[|i]]] br idx; try discriminate; injection idx as <-;
      [apply MS.leaf; reflexivity|]).
    apply MS.calls. apply (MS.method [0] locals [trans f] #|Γ| 0 (trans f));
      [reflexivity|exact scope|exact head|].
    constructor; [|constructor]. apply (MS.recursive [0] locals [trans f] #|Γ| 0 0);
      [reflexivity|reflexivity|].
    constructor; [apply MS.local; repeat constructor|constructor].
Qed.

Example method_supported : N.supported E ds A raw.
Proof. right. vm_compute. reflexivity. Qed.

Example decisions :
  N.run E ds false (trans_local A) raw = true /\
  N.run E ds false [] (map template_erased_definition after) = true /\
  N.check E A before = true /\ N.check E [] after = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** Soundness for the original guard input, even if the caller initially
    supplied other annotations. *)
Example certified_input evidence :
  @direct_recursive_witness_at sprop_checker_flags (N.policy evidence) E
    (N.run E ds) A false raw.
Proof.
  apply N.witness_at. exists before. split; [reflexivity|]. split.
  - apply N.checked. exact (proj1 (proj2 (proj2 decisions))).
  - split; [constructor; exact before_types|split; [constructor; exact before_bodies|prove_domains]].
Qed.

Example certified_before evidence : N.certificate evidence E A before.
Proof.
  split; [apply N.checked; exact (proj1 (proj2 (proj2 decisions)))|].
  split; [constructor; exact before_types|split; [constructor; exact before_bodies|prove_domains]].
Qed.

Example certified_instance evidence :
  N.certificate evidence E [] after.
Proof.
  split; [apply N.checked; exact (proj2 (proj2 (proj2 decisions)))|].
  split; [constructor; exact after_types|split; [constructor; exact after_bodies|prove_domains]].
Qed.

Example returned_decision :
  N.run E ds false [] (map template_erased_definition returned) = true /\
  N.check E [] returned = true.
Proof. vm_compute. split; reflexivity. Qed.

Example certified_returned evidence :
  N.certificate evidence E [] returned.
Proof.
  split; [apply N.checked; exact (proj2 returned_decision)|].
  split; [constructor; exact returned_types|split; [constructor; exact returned_bodies|prove_domains]].
Qed.

Example returned_witness evidence :
  @direct_recursive_witness_at sprop_checker_flags (N.policy evidence) E
    (N.run E ds) [] false (map template_erased_definition returned).
Proof.
  apply N.witness_at. exists returned. split; [reflexivity|apply certified_returned].
Qed.

Example let_decision :
  N.run E ds false [] (map template_erased_definition let_block) = true /\
  N.check E [] let_block = true.
Proof. vm_compute. split; reflexivity. Qed.

Example certified_let evidence :
  N.certificate evidence E [] let_block.
Proof.
  split; [apply N.checked; exact (proj2 let_decision)|].
  split; [constructor; exact let_block_types|split; [constructor; exact let_block_bodies|prove_domains]].
Qed.

Example let_witness evidence :
  @direct_recursive_witness_at sprop_checker_flags (N.policy evidence) E
    (N.run E ds) [] false (map template_erased_definition let_block).
Proof.
  apply N.witness_at. exists let_block. split; [reflexivity|apply certified_let].
Qed.

(** The method ignores the argument and returns an ambient number.
    The actual argument still has to pass the descent check. *)
Example capture_decision :
  N.run E ds false (trans_local [nvar]) (map template_erased_definition capture) = true /\
  N.check E [nvar] capture = true.
Proof. vm_compute. split; reflexivity. Qed.

Example certified_capture evidence :
  N.certificate evidence E [nvar] capture.
Proof.
  split; [apply N.checked; exact (proj2 capture_decision)|].
  split; [constructor; exact capture_types|split; [constructor; exact capture_bodies|prove_domains]].
Qed.

(** The certified policy transports the original witness for every typed
    method substitution, including substitutions into an open context. *)
Section Instances.
Context (evidence : global_env -> mfixpoint -> Prop).
Local Instance gc : GuardChecker := N.policy evidence.
Context {pst : PositivityStable}.

Theorem method_witness Γ σ :
  wf_local E Γ -> E ⨾ Γ ⊢s σ : A ->
  direct_recursive_witness_at (Σ := E) (N.run E ds) Γ false
    (map template_erased_definition (inst_mfix before σ)).
Proof.
  intros dst sub.
  eapply (N.witness_inst evidence E (wfΣ := M.prefix_wf) ds A Γ σ before);
    [exact ambient_wf|exact dst|exact sub|discriminate|exact (certified_before evidence)].
Qed.
End Instances.

(** [before] calls its ambient method on the result of a decreasing
    recursive call. Replace the method by the nonrecursive predecessor
    written as a local fixpoint. Its head is independent of the enclosing
    function, so the guard checks the recursive argument directly. *)
Definition pred_block := fix1 0 (R.lam_nat natT (X.target_case 1 (tRel 0))).
Definition pred_method (_ : nat) := tFix pred_block 0.
Definition replaced := inst_mfix before pred_method.

Section Replacement.
Context {gc : GuardChecker}.
Lemma pred_subst (method : E ⨾ [] ⊢ tFix pred_block 0 : fn) : E ⨾ [] ⊢s pred_method : A.
Proof.
  split.
  - intros [|[|x]] d atx; try discriminate. injection atx as <-.
    change (E ⨾ [] ⊢ tFix pred_block 0 : fn). exact method.
  - intros [|[|x]] d atx; try discriminate. injection atx as <-.
    intros b hb. discriminate.
Qed.

End Replacement.

Section TypedStability.
Local Instance sync : GuardChecker := R.M.pcuic_lean_guard.
Lemma pred_typed Γ (w : wf_local E Γ) : E ⨾ Γ ⊢ tFix pred_block 0 : fn.
Proof.
  have test : CandidateTyping.block E Γ pred_block = true by reflexivity.
  destruct (CandidateTyping.block_sound E Γ pred_block w test) as [sigs bodies].
  refine (type_Fix E Γ pred_block 0 _ w _ eq_refl (All_def_type_c_of sigs)
    (All_def_body_c_of bodies) _ _ _).
  - reflexivity.
  - reflexivity.
  - apply (ReplayCases.complete E Γ pred_block _ w bodies).
    constructor.
  - apply CandidateTyping.domains_check_sound; [apply extend_fn; exact w|reflexivity].
Qed.

Lemma pred_substitution : E ⨾ [] ⊢s pred_method : A.
Proof. apply pred_subst, pred_typed. constructor. Qed.

Lemma before_obs :
  All (on_obligation (typing E) A) (guard_obligations E before).
Proof.
  apply (ReplayCases.complete E A before _ ambient_wf before_bodies).
  constructor.
Qed.

Lemma before_typed : E ⨾ A ⊢ tFix before 0 : fn.
Proof.
  refine (type_Fix E A before 0 _ ambient_wf _ eq_refl
    (All_def_type_c_of before_types) (All_def_body_c_of before_bodies) _ before_obs _);
    [reflexivity|reflexivity|].
  apply CandidateTyping.domains_check_sound; [apply extend_fn; exact ambient_wf|reflexivity].
Qed.

(** The same two calls pass the Template decision and its PCUIC
    counterpart. The obligation list is exactly the instantiated list,
    including the lifted application of the local fixpoint. *)
Example executable_preserved :
  N.run E ds false (trans_local A) raw = true /\
  N.run E ds false [] (map template_erased_definition replaced) = true /\
  fix_guard E A before /\ fix_guard E [] replaced.
Proof.
  split; [reflexivity|]. split; [exact (method_accept [] (tFix pred_block 0) eq_refl eq_refl)|].
  split; reflexivity.
Qed.

Example obligations_preserved :
  guard_obligations E replaced = map (inst_ob pred_method) (guard_obligations E before).
Proof. vm_compute. reflexivity. Qed.

Local Definition decide := GuardStage.decision lean_template_guard Fix E.
Local Definition check := CandidateTyping.certificate E decide.

(** Replay alone leaves an application of the local predecessor.
    The second level of checking reconstructs both that obligation and
    the containing block without supplying a derivation of either body. *)
Example method_depth :
  check 1 [] replaced = false /\ check 2 [] replaced = true.
Proof. vm_compute. split; reflexivity. Qed.

(** A method independent of the enclosing block can still call itself
    on the original major. The outer decision alone cannot license it. *)
Local Definition looping :=
  fix1 0 (R.lam_nat natT (R.apply_nat (tRel 1) (tRel 0))).
Local Definition unsafe_method := inst_mfix before (fun _ => tFix looping 0).

Example invalid_inner :
  decide [] unsafe_method = true /\
  decide [] looping = false /\
  check 2 [] unsafe_method = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

Example residual_checked :
  let rest := ReplayCases.remaining E [] replaced (guard_obligations E replaced) in
  #|rest| = 1 /\
  forallb (CandidateTyping.resolves E (check 0) []) rest = false /\
  forallb (CandidateTyping.resolves E (check 1) []) rest = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** Under Aczel's encoding the certificate needs the typed domain
    obligations of every accepted block. The decision is paired with the
    executable domain test, which supplies them for the blocks met at the
    inner levels. Only a proof aid: no guard calls it. *)
Local Definition decide_tested := CandidateTyping.with_domains E decide.
Local Definition tested := CandidateTyping.certificate E decide_tested.

Lemma tested_valid depth : CandidateTyping.valid E (tested depth).
Proof.
  apply CandidateTyping.certificate_sound.
  - intros Γ mf [h _]%andb_prop. exact h.
  - exact (CandidateTyping.with_domains_typed E decide).
Qed.

(** The plain domain test fails on [replaced], whose body contains a
    local fixpoint. The same test with the inner certificate succeeds. *)
Local Definition domains_with methods Γ mf :=
  forallb (fun ob =>
    ReplayCases.extend E (Γ ,,, fix_context mf) (ob_ctx ob) &&
    CandidateTyping.body_with E methods (PCUICSize.size (ob_term ob))
      (Γ ,,, fix_context mf ,,, ob_ctx ob) (ob_term ob) (ob_type ob))
    (domain_obligations E mf).

Lemma domains_with_sound methods (ok : CandidateTyping.valid E methods) Γ mf :
  wf_local E (Γ ,,, fix_context mf) -> domains_with methods Γ mf = true ->
  All (fun ob => E ⨾ Γ ,,, fix_context mf ,,, ob_ctx ob ⊢ ob_term ob : ob_type ob)
    (domain_obligations E mf).
Proof.
  intros local. unfold domains_with.
  induction (domain_obligations E mf) as [|ob obs ih]; [constructor|].
  cbn [forallb]. intros [[ctx tm]%andb_prop tail]%andb_prop.
  constructor; [|exact (ih tail)].
  exact (CandidateTyping.body_with_sound E methods ok _ _ _ _
    (ReplayCases.extend_sound E _ _ local ctx) tm).
Qed.

Example replaced_domains :
  CandidateTyping.domains_check E [] replaced = false /\
  domains_with (tested 1) [] replaced = true.
Proof. vm_compute. split; reflexivity. Qed.

Lemma replaced_bodies :
  All (PCUICTyping.on_def_type (lift_typing1 (typing E)) []) replaced ×
  All (PCUICTyping.on_def_body (lift_typing1 (typing E)) (fix_context replaced) []) replaced.
Proof.
  have w : wf_local E [] by constructor.
  have test : CandidateTyping.block_with E (tested 1) [] replaced = true by reflexivity.
  exact (CandidateTyping.block_with_sound E (tested 1) (tested_valid 1) [] replaced w test).
Qed.

Lemma replaced_obs :
  All (on_obligation (typing E) []) (guard_obligations E replaced).
Proof.
  have w : wf_local E [] by constructor.
  have rest : forallb (CandidateTyping.resolves E (tested 1) [])
    (ReplayCases.remaining E [] replaced (guard_obligations E replaced)) = true by reflexivity.
  exact (ReplayCases.complete E [] replaced _ w (snd replaced_bodies)
    (CandidateTyping.resolve_all E (tested 1) (tested_valid 1) [] _ w rest)).
Qed.

Theorem replaced_typed :
  E ⨾ [] ⊢ PCUICSigmaCalculus.inst pred_method (tFix before 0) : fn.
Proof.
  have w : wf_local E [] by constructor.
  destruct replaced_bodies as [sigs bodies].
  refine (type_Fix E [] replaced 0 _ w _ eq_refl (All_def_type_c_of sigs)
    (All_def_body_c_of bodies) _ replaced_obs _); [reflexivity|reflexivity|].
  exact (domains_with_sound (tested 1) (tested_valid 1) [] replaced
    (CandidateTyping.bodies_context E [] replaced w bodies) (proj2 replaced_domains)).
Qed.

(** Template flattens [(fun x y => x) captured (f n)]. The captured
    number moves into the argument list, beyond all local and mutual
    binders. It must remain in scope without gaining a descent mark. *)
Definition partial := tApp g_name g_sort g_sort natT fn
  (tLambda g_name g_sort g_sort natT fn (R.lam_nat natT (tRel 1))) (tRel 0).
Definition open_sub (_ : nat) := partial.
Definition applied := inst_mfix before open_sub.

Lemma partial_substitution : E ⨾ [nvar] ⊢s open_sub : A.
Proof.
  split.
  - intros [|[|x]] d atx; try discriminate. injection atx as <-.
    change (E ⨾ [nvar] ⊢ partial : fn). verify capture_wf.
  - intros [|[|x]] d atx; try discriminate. injection atx as <-.
    intros b hb. discriminate.
Qed.

Example partial_preserved :
  N.run E ds false (trans_local [nvar]) (map template_erased_definition applied) = true /\
  fix_guard E [nvar] applied /\
  guard_obligations E applied = map (inst_ob open_sub) (guard_obligations E before).
Proof.
  split; [exact (method_accept [nvar] partial eq_refl eq_refl)|].
  vm_compute. split; reflexivity.
Qed.

Theorem partial_typed :
  E ⨾ [nvar] ⊢ PCUICSigmaCalculus.inst open_sub (tFix before 0) : fn.
Proof.
  have ok : tested 1 [nvar] applied = true by reflexivity.
  exact (tested_valid 1 [nvar] applied capture_wf ok 0 _ eq_refl).
Qed.
End TypedStability.

(** The policy used for one-way certificates can type the same instance.
    Transport the source certificate instead of rerunning the erased guard. *)
Section Transport.
Variable evidence : global_env -> mfixpoint -> Prop.
Local Instance stable : GuardChecker := N.policy evidence.
Local Instance stable_laws : GuardCheckerCorrect := N.C.correct evidence _.

Lemma stable_replacement : N.certificate evidence E [] replaced.
Proof.
  have local : wf_local E [] by constructor.
  have cert : N.certificate evidence E [] pred_block.
  { destruct (CandidateTyping.block_sound E [] pred_block local eq_refl) as [sigs bodies].
    split; [apply N.checked; reflexivity|].
    split; [constructor; exact sigs|split; [constructor; exact bodies|]].
    constructor.
    apply CandidateTyping.domains_check_sound; [apply extend_fn; exact local|reflexivity]. }
  destruct (N.members evidence E [] pred_block local cert) as [typed].
  have method : E ⨾ [] ⊢ tFix pred_block 0 : fn := typed 0 _ eq_refl.
  eapply (N.certificate_inst evidence E (wfΣ := M.prefix_wf) A [] pred_method before);
    [exact ambient_wf|exact local|exact (pred_subst method)|discriminate|].
  exact (certified_before evidence).
Qed.

Example stable_direct : N.validate evidence E [] replaced = true.
Proof. vm_compute. reflexivity. Qed.

Theorem stable_typed :
  ∥ E ⨾ [] ⊢ PCUICSigmaCalculus.inst pred_method (tFix before 0) : fn ∥.
Proof.
  have local : wf_local E [] by constructor.
  destruct (N.members evidence E [] replaced local stable_replacement) as [typed].
  constructor. exact (typed 0 _ eq_refl).
Qed.
End Transport.
End NestedMethod.

From MetaRocq.SetModel Require Import LeanGuardBoundary GuardNonrecursiveBranches.
From MetaRocq.PCUIC Require PCUICComparisonPositivity.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.

(** The SProp example has two different annotations of one erased input.
    Only the chosen block needs a certificate. *)
Module Reannotation.
Import LeanGuardBoundary.
Module N := NestedCertificate.
Section Input.
Context {cf : checker_flags} (evidence : global_env -> mfixpoint -> Prop).
Local Instance policy : GuardChecker := N.policy evidence.

Example same_source :
  N.check Σ [] bad = false /\ N.check Σ [] good = true /\
  N.supported Σ ds [] (map template_erased_definition bad).
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  left. vm_compute. repeat split; reflexivity.
Qed.

Example repaired :
  direct_recursive_witness_at (Σ := Σ) local_guard [] false (map template_erased_definition bad).
Proof.
  apply (N.witness_at evidence Σ ds). exists good.
  split; [symmetry; exact same_input|].
  split; [apply N.checked; exact (proj1 (proj2 same_source))|].
  split; [constructor|split; [constructor; exact canonical_bodies|]].
  - apply All_def_type_of_c. econstructor 2 with (s:=g_sort); [repeat constructor| |constructor].
    apply (ReplayObligations.check_sound Σ 4); [constructor|vm_compute; reflexivity].
  - constructor; apply CandidateTyping.CandidateTyping.domains_check_sound;
      [apply CandidateTyping.CandidateTyping.bodies_context; [constructor|exact canonical_bodies]|vm_compute; reflexivity].
Qed.
End Input.
End Reannotation.

(** The members have different arities and the longer one captures a
    method. Neither uses the recursive bindings. *)
Module OpenPair.
Import LeanGuardBoundary NonrecursiveBranches.
Module N := NestedCertificate.
Section Input.
Context {cf : checker_flags} (evidence : global_env -> mfixpoint -> Prop).
Local Instance policy : GuardChecker := N.policy evidence.

Example closed_witness :
  direct_recursive_witness_at (Σ := Σ) local_guard [] false raw.
Proof.
  apply (N.witness_at evidence Σ ds). exists pair. split; [reflexivity|].
  split; [apply N.checked; vm_compute; reflexivity|].
  split; [constructor; exact types_pair|split; [constructor; exact bodies_pair|]].
  constructor; apply CandidateTyping.CandidateTyping.domains_check_sound;
      [apply CandidateTyping.CandidateTyping.bodies_context; [constructor|exact bodies_pair]|vm_compute; reflexivity].
Qed.

(** The cached type of the let in the second member refers to the
    block. Erasure hides it, but a certificate for this annotation is
    impossible even with arbitrary callback evidence. *)
Example hidden_reference : ~ N.certificate evidence Σ [] Bidirectional.cast_pair.
Proof.
  intro cert.
  have free := N.independent_annotations evidence Σ [] Bidirectional.cast_pair
    localenv_nil ltac:(vm_compute; reflexivity) cert.
  specialize (free Bidirectional.cast_def (or_intror (or_introl eq_refl))).
  vm_compute in free. discriminate.
Qed.

Example independent : N.nonrecursive open_pair.
Proof.
  intros d [<-|[<-|[]]]; vm_compute; reflexivity.
Qed.

Example checked :
  N.scan Σ ds [method_arg] open_raw = true /\
  N.check Σ [method_arg] open_pair = true.
Proof. vm_compute. split; reflexivity. Qed.

Theorem certified : N.certificate evidence Σ [method_arg] open_pair.
Proof.
  split; [apply N.checked; exact (proj2 checked)|].
  split; [constructor; exact open_types|split; [constructor; exact open_bodies|]].
  constructor; apply CandidateTyping.CandidateTyping.domains_check_sound;
      [apply CandidateTyping.CandidateTyping.bodies_context; [exact ambient_wf|exact open_bodies]|vm_compute; reflexivity].
Qed.

Theorem witness :
  direct_recursive_witness_at (Σ := Σ) local_guard [method_arg] false open_raw.
Proof.
  apply (N.witness_at evidence Σ ds). exists open_pair. split; [reflexivity|exact certified].
Qed.

(** Check the same input through its bidirectional annotation trace. *)
Local Instance laws : GuardCheckerCorrect := N.C.correct evidence cf.
Context {pst : PositivityStable}.

Theorem from_annotation (assumptions : direct_kernel_assumptions) :
  direct_recursive_witness_at (Σ := Σ) local_guard [method_arg] false open_raw.
Proof.
  pose well := @environment_wf cf policy.
  destruct (kernel_injectivity assumptions Σ well) as [inj].
  destruct (kernel_normalization assumptions Σ well) as [norm].
  destruct (kernel_comparison assumptions Σ well) as [cmp].
  have trace := @Bidirectional.open_reannotates cf policy laws inj
    (comparison_neutral_injectivity cmp) norm cmp.
  have view := proj1 Bidirectional.open_view.
  refine (N.independent_witness evidence Σ ds [method_arg] open_raw open_pair
    well inj norm cmp translated (((independent, trace), open_types), open_bodies) view _ _).
  - have done : N.remaining Σ [method_arg] open_pair = [] by (vm_compute; reflexivity).
    rw done. constructor; constructor.
  - constructor; apply CandidateTyping.CandidateTyping.domains_check_sound;
      [apply CandidateTyping.CandidateTyping.bodies_context; [exact ambient_wf|exact open_bodies]|vm_compute; reflexivity].
Qed.
End Input.
End OpenPair.
