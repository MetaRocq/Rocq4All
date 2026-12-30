(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect Bool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICPrimitive PCUICTyping PCUICGuardSpecification
  PCUICClosed PCUICInstDef PCUICInstTyp PCUICCumulativitySpec
  PCUICPositivityDefault PCUICGuardCorrectSpec PCUICFixObligation.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateDirectCheckEliminations.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SetModel Require Import SetTheory AutomaticNestedTests AmbientMethods MultipleBlocks
  NestedCertificate ReplayObligations.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuardTests.
From MetaRocq.PCUIC Require PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require Import TemplateDirectInductiveCorrectness.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateStructuralGuardTyping PCUICFixShape.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateLeanGuard.
Import TemplateConversionContexts.
Set Default Goal Selector "!".

(** The local assumption x : A depends on ambient A. Instantiation
    must replace A in both the context and the result type, preserving x. *)
Definition dependent_entry : fix_obligation :=
  {| ob_ctx := [vass g_name g_sort (tRel 0)]; ob_term := tRel 0;
     ob_type := tRel 1; ob_sort := g_sort |}.

Example dependent_context :
  AmbientMethods.stable_entry dependent_entry = true /\
  inst_ob (fun _ => natT) dependent_entry =
    {| ob_ctx := [vass g_name g_sort natT]; ob_term := tRel 0;
       ob_type := natT; ob_sort := g_sort |}.
Proof. vm_compute. split; reflexivity. Qed.

Module CombinedExample (Z : IZFU) (C : ChoiceOp Z).
Module U := MutualCalls Z C.
Module B := MultipleBlocks Z C.
Module M := U.M.
Module R := U.R.
Local Existing Instance sprop_checker_flags.
Local Abbreviation E := M.local_env.

(** No registration means that every recursive path takes the
    fallback. Even replacing all annotations cannot justify this
    accepted input through the fallback alone. *)
Section MissingRegistration.
Variable depth : nat.
Local Instance empty_registry : GuardChecker := B.checker depth [].
Local Instance empty_laws : GuardCheckerCorrect := B.correct depth [] _ eq_refl.

Theorem no_unrestricted_witness (kernel : direct_kernel_assumptions) :
  ~ direct_recursive_witness_at (Σ:=E)
      (NestedCertificate.run E M.staged_numbers) R.ambient false U.raw.
Proof.
  intro witness.
  destruct (witness U.captured eq_refl U.T.ambient_wf U.open_types U.open_bodies U.open_run)
    as [[[|d rest] [same ready]]]; [discriminate|].
  pose proof (@M.prefix_wf empty_registry) as well.
  destruct (PCUICAlphaAdmissible.inversion_tFix (wfΣ := well) (ready 0 d eq_refl))
    as (decl & local & gd & selected & types & defs & shape & obs).
  destruct (kernel_injectivity kernel E well) as [inj].
  destruct (kernel_normalization kernel E well) as [norm].
  destruct (kernel_comparison kernel E well) as [cmp].
  have sk := template_guard_definitions_of_typed inj
    (PCUICNormalComparisonInduction.comparison_neutral_injectivity cmp) norm R.ambient (d :: rest)
    well (All_def_type_c_of types) (All_def_body_c_of defs).
  rw same in sk.
  change (B.F.fallbackb E (d :: rest) = true) in gd.
  destruct (proj1 (B.F.fallback_accepts _ _) gd) as [structural|replay].
  - unfold FixShape.skeleton_accepted in structural. rw -sk in structural.
    vm_compute in structural. discriminate.
  - have cl := B.F.closed_replay_skeleton _ _ replay.
    rw -sk in cl. vm_compute in cl. discriminate.
Qed.

Theorem no_kernel_blocks (kernel : direct_kernel_assumptions) :
  ~ @direct_kernel_blocks _ empty_registry pcuic_positivity_criterion lean_template_guard.
Proof.
  intro all. apply (no_unrestricted_witness kernel).
  exact (all E M.staged_numbers (@M.prefix_wf empty_registry) M.numbers_translation
    R.ambient false U.raw).
Qed.
End MissingRegistration.

(** f : A -> nat -> nat has an ambient type parameter. In its successor
    branch f x (S n) calls f x n. A is index 0 in the signature, index 1
    under the fixpoint, and index 4 in the branch. *)
Definition type_ctx := [vass g_name (Sort.super g_sort) (tSort g_sort)].
Definition open_fn := tProd g_name g_sort g_sort (tRel 0) R.fn.
Definition parametric major : mfixpoint :=
  let call := R.apply_nat
    (tApp g_name g_sort g_sort (tRel 4) R.fn (tRel 3) (tRel 2)) (tRel major) in
  [{| dname := g_name; dtype := open_fn; dsort := g_sort; rarg := 1;
      dbody := tLambda g_name g_sort g_sort (tRel 1) R.fn
        (R.lam_nat natT (U.X.target_case 2 call)) |}].
Definition specialize_nat := fun _ : nat => natT.

Local Abbreviation twice := U.twice.
Definition sources :=
  [(U.captured, R.ambient); (twice, R.ambient); (U.separate, U.methods); (U.block 0, []);
   (parametric 0, type_ctx)].
Definition found (o : option (list BlockIndex.entry)) :=
  match o with Some _ => true | _ => false end.
Definition require_blocks (o : option (list BlockIndex.entry))
    (h : found o = true) : list BlockIndex.entry.
Proof. destruct o as [entries|]; [exact entries|discriminate]. Defined.

Lemma located : found (BlockIndex.prepare_all 8 sources) = true.
Proof. vm_compute. reflexivity. Qed.
Definition blocks := require_blocks (BlockIndex.prepare_all 8 sources) located.

Example ambiguous :
  found (BlockIndex.prepare_all 8 ((U.captured,R.ambient) :: sources)) = false /\
  found (BlockIndex.prepare_all 1 sources) = false.
Proof. vm_compute. split; reflexivity. Qed.

(** Same open signature, same recursive call, different base case.
    Only a comparison inside the case branches separates the sources. *)
Definition different_base : mfixpoint :=
  let call := R.apply_nat
    (tApp g_name g_sort g_sort (tRel 4) R.fn (tRel 3) (tRel 2)) (tRel 0) in
  let body := match U.X.target_case 2 call with
              | tCase ci pred c (_ :: bs) => tCase ci pred c (mk_branch [] (succ zero) :: bs)
              | c => c
              end in
  [{| dname := g_name; dtype := open_fn; dsort := g_sort; rarg := 1;
      dbody := tLambda g_name g_sort g_sort (tRel 1) R.fn (R.lam_nat natT body) |}].

Definition branches := [(parametric 0,type_ctx); (different_base,type_ctx)].
Lemma branches_found : found (BlockIndex.prepare_all 8 branches) = true.
Proof. vm_compute. reflexivity. Qed.
Definition branch_registry := require_blocks (BlockIndex.prepare_all 8 branches) branches_found.

Example branch_checks :
  map dtype (parametric 0) = map dtype different_base /\
  BlockIndex.index 8 (parametric 0) = BlockIndex.index 8 different_base /\
  B.check 8 branch_registry E type_ctx (parametric 0) = true /\
  B.check 8 branch_registry E type_ctx different_base = true /\
  B.check 8 (List.rev branch_registry) E [] (inst_mfix different_base specialize_nat) = true /\
  B.check 8 branch_registry E [] (inst_mfix (parametric 0) specialize_nat) = true /\
  B.check 8 branch_registry E type_ctx (parametric 1) = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

Local Instance policy : GuardChecker := B.checker 8 blocks.
Lemma steady : B.steady_blocks blocks = true.
Proof. vm_compute. reflexivity. Qed.
Local Instance laws : GuardCheckerCorrect := B.correct 8 blocks _ steady.

(** The typed domain obligations of verified blocks are a premise of the
    certificate theorems of the model. The typing tests below are
    conditional on them, for every registry at fuel 8. *)
Definition typed_domains (registry : list BlockIndex.entry) : Type :=
  let gc : GuardChecker := B.checker 8 registry in
  forall (Σ : global_env_ext) Γ mf, wf_local Σ Γ -> B.verified 8 registry Σ mf = true ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mf) Γ) mf ->
  All (on_obligation (typing Σ) Γ) (guard_obligations Σ mf) ->
  All (fun ob => Σ ⨾ Γ ,,, fix_context mf ,,, ob_ctx ob ⊢ ob_term ob : ob_type ob)
    (domain_obligations Σ mf).

Section TypedDomains.
Hypothesis domains : forall registry, typed_domains registry.
Local Abbreviation run := (NestedCertificate.run E M.staged_numbers).

Example open_signature :
  run false (trans_local type_ctx) (map template_erased_definition (parametric 0)) = true /\
  B.check 8 blocks E type_ctx (parametric 0) = true /\
  B.check 8 blocks E [] (inst_mfix (parametric 0) specialize_nat) = true /\
  run false (trans_local type_ctx) (map template_erased_definition (parametric 1)) = false /\
  B.check 8 blocks E type_ctx (parametric 1) = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

Local Ltac verify w := apply (ReplayObligations.check_sound E 12); [exact w|vm_compute; reflexivity].
Local Ltac binder w := apply ReplayObligations.checked_binder; [reflexivity|verify w].

Lemma type_wf : wf_local E type_ctx.
Proof.
  have w : wf_local E [] by constructor. constructor 2; [exact w|binder w].
Qed.

Lemma parameter_types :
  All (on_def_type (lift_typing1 (typing E)) type_ctx) (parametric 0).
Proof.
  apply All_def_type_of_c.
  econstructor 2 with (s:=g_sort); [repeat constructor|verify type_wf|constructor].
Qed.

Lemma parameter_bodies :
  All (on_def_body (lift_typing1 (typing E)) (fix_context (parametric 0)) type_ctx) (parametric 0).
Proof.
  have w : wf_local E (vass g_name g_sort open_fn :: type_ctx).
  { constructor 2; [exact type_wf|binder type_wf]. }
  have wx : wf_local E (vass g_name g_sort (tRel 1) :: vass g_name g_sort open_fn :: type_ctx).
  { constructor 2; [exact w|binder w]. }
  have wn := U.T.extend _ wx. have wk := U.T.extend _ wn.
  apply All_def_body_of_c.
  econstructor 2 with (s:=g_sort); [repeat constructor| |verify w|constructor].
  apply type_Lambda; [binder w|verify wx|].
  apply type_Lambda; [binder wx|verify wn|].
  apply (U.T.step 2); [exact wn|verify wk|verify wn].
Qed.

Theorem parameter_witness :
  direct_recursive_witness_at (Σ:=E) run type_ctx false
    (map template_erased_definition (parametric 0)).
Proof.
  exact (B.witness 8 blocks (domains _) E M.staged_numbers type_ctx (parametric 0)
    parameter_types parameter_bodies (proj1 (proj2 open_signature))).
Qed.

Theorem specialize_witness {pst : PositivityStable} :
  direct_recursive_witness_at (Σ:=E) run [] false
    (map template_erased_definition (inst_mfix (parametric 0) specialize_nat)).
Proof.
  have sub : E ⨾ [] ⊢s specialize_nat : type_ctx.
  { split.
    - intros [|[|x]] d hd; try discriminate. injection hd as <-.
      have w : wf_local E [] by constructor. verify w.
    - intros [|[|x]] d hd; try discriminate. injection hd as <-. intros b hb. discriminate. }
  exact (B.witness_inst 8 blocks steady (domains _) E (wfΣ:=M.prefix_wf) M.staged_numbers
    type_ctx [] specialize_nat (parametric 0) type_wf sub parameter_types parameter_bodies
    (proj1 (proj2 open_signature))).
Qed.

(** Same signatures and recursive argument positions. The two paths to
    the binary call differ by one application of the ambient method. *)
Example checked : B.check 8 blocks E R.ambient U.captured = true /\
  B.check 8 blocks E R.ambient twice = true /\
  B.check 8 (List.rev blocks) E R.ambient U.captured = true /\
  B.check 8 (List.rev blocks) E R.ambient twice = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

Definition alternatives := [twice; U.captured].
Lemma alternatives_typed : All (B.typed_choice 8 blocks E R.ambient) alternatives.
Proof.
  constructor; [exact (U.twice_types,U.twice_bodies)|].
  constructor; [exact (U.open_types,U.open_bodies)|constructor].
Qed.

(** The signature's recorded sort disappears on erasure. An untrusted
    annotation with that same erasure must still fail validation. *)
Definition wrong_sort : mfixpoint :=
  match U.captured with
  | [] => []
  | d :: rest =>
    {| dname := d.(dname); dtype := d.(dtype); dsort := Sort.super g_sort;
       dbody := d.(dbody); rarg := d.(rarg) |} :: rest
  end.

(** Changing the cached type of the predicate binder is also invisible
    on erasure. The predicate context must agree with the declaration. *)
Definition wrong_cache : mfixpoint :=
  match U.captured with
  | d :: rest =>
    match d.(dbody) with
    | tLambda na s r A T (tCase ci p c bs) =>
      let bad := {| puinst := p.(puinst); pparams := p.(pparams);
                    pindices := p.(pindices); psort := p.(psort);
                    pcontext := [vass g_name g_sort R.fn]; preturn := p.(preturn) |} in
      {| dname := d.(dname); dtype := d.(dtype); dsort := d.(dsort);
         dbody := tLambda na s r A T (tCase ci bad c bs); rarg := d.(rarg) |} :: rest
    | _ => []
    end
  | [] => []
  end.

Example validated_checks :
  map template_erased_definition wrong_cache = U.raw /\
  B.validates 8 blocks E R.ambient [wrong_cache] U.raw = false /\
  map template_erased_definition wrong_sort = U.raw /\
  B.validates 8 blocks E R.ambient [wrong_sort] U.raw = false /\
  B.validates 8 blocks E R.ambient [twice] U.raw = false /\
  B.validates 8 blocks E [] [U.captured] U.raw = false /\
  B.validated_run 8 blocks E M.staged_numbers R.ambient [wrong_sort;twice;U.captured]
    false (trans_local R.ambient) U.raw = true /\
  B.validated_run 8 blocks E M.staged_numbers R.ambient alternatives
    true (trans_local R.ambient) U.raw = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

Theorem validated_all choices co raw :
  direct_recursive_witness_at (Σ:=E)
    (B.validated_run 8 blocks E M.staged_numbers R.ambient choices) R.ambient co raw.
Proof. apply B.validated_blocks. exact (domains _). Qed.

Theorem validated_original :
  direct_recursive_witness_at (Σ:=E) run R.ambient false U.raw.
Proof. apply (B.validated_witness 8 blocks (domains _) E M.staged_numbers R.ambient alternatives).
  vm_compute. reflexivity.
Qed.

Example checked_run :
  B.certified_run 8 blocks E M.staged_numbers R.ambient alternatives
    false (trans_local R.ambient) U.raw = true /\
  B.certified_run 8 blocks E M.staged_numbers R.ambient [twice]
    false (trans_local R.ambient) U.raw = false /\
  B.certified_run 8 blocks E M.staged_numbers R.ambient []
    false (trans_local R.ambient) U.raw = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

Theorem certified_all co raw :
  direct_recursive_witness_at (Σ:=E)
    (B.certified_run 8 blocks E M.staged_numbers R.ambient alternatives) R.ambient co raw.
Proof. exact (B.certified_blocks 8 blocks (domains _) E M.staged_numbers R.ambient alternatives alternatives_typed co raw). Qed.

Theorem original_run_witness :
  direct_recursive_witness_at (Σ:=E) run R.ambient false U.raw.
Proof.
  apply (B.certified_witness 8 blocks (domains _) E M.staged_numbers R.ambient alternatives U.raw alternatives_typed).
  vm_compute. reflexivity.
Qed.

Theorem both_witnesses :
  direct_recursive_witness_at (Σ:=E) run R.ambient false U.raw /\
  direct_recursive_witness_at (Σ:=E) run R.ambient false (map template_erased_definition twice).
Proof.
  split.
  - exact (B.witness 8 blocks (domains _) E M.staged_numbers R.ambient U.captured
      U.open_types U.open_bodies (proj1 checked)).
  - exact (B.witness 8 blocks (domains _) E M.staged_numbers R.ambient twice
      U.twice_types U.twice_bodies (proj1 (proj2 checked))).
Qed.

Theorem substituted {pst : PositivityStable} Δ σ :
  E ⨾ Δ ⊢s σ : R.ambient ->
  direct_recursive_witness_at (Σ:=E) run Δ false
    (map template_erased_definition (inst_mfix U.captured σ)) /\
  direct_recursive_witness_at (Σ:=E) run Δ false
    (map template_erased_definition (inst_mfix twice σ)).
Proof.
  intro sub. split.
  - exact (B.witness_inst 8 blocks steady (domains _) E (wfΣ:=M.prefix_wf)
      M.staged_numbers R.ambient Δ σ U.captured U.T.ambient_wf sub
      U.open_types U.open_bodies (proj1 checked)).
  - exact (B.witness_inst 8 blocks steady (domains _) E (wfΣ:=M.prefix_wf)
      M.staged_numbers R.ambient Δ σ twice U.T.ambient_wf sub
      U.twice_types U.twice_bodies (proj1 (proj2 checked))).
Qed.

(** The first member of the second block can itself serve as the
    method for the first block, with both checked by this policy. *)
Definition inner := fun _ : nat => tFix twice 0.

(** The validator checks the method block in the caller's context and
    recovers both blocks' obligations without supplied typing proofs. *)
Example validated_nested :
  let out := inst_mfix U.captured inner in
  B.validates 8 blocks E R.ambient [out] (map template_erased_definition out) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem validated_nested_witness :
  direct_recursive_witness_at (Σ:=E) run R.ambient false
    (map template_erased_definition (inst_mfix U.captured inner)).
Proof.
  exact (B.validated_witness 8 blocks (domains _) E M.staged_numbers R.ambient
    [inst_mfix U.captured inner] _ validated_nested).
Qed.

Lemma typed_inner : E ⨾ R.ambient ⊢s inner : R.ambient.
Proof.
  split.
  - intros [|[|x]] d atx; try discriminate. injection atx as <-.
    change (E ⨾ R.ambient ⊢ tFix twice 0 : R.fn).
    exact (B.members 8 blocks (domains _) E R.ambient twice U.T.ambient_wf
      U.twice_types U.twice_bodies (proj1 (proj2 checked)) 0 _ eq_refl).
  - intros [|[|x]] d atx; try discriminate. injection atx as <-.
    intros b hb. discriminate.
Qed.

Theorem nested_blocks {pst : PositivityStable} :
  E ⨾ R.ambient ⊢ tFix (inst_mfix U.captured inner) 0 : R.fn.
Proof.
  have outer : E ⨾ R.ambient ⊢ tFix U.captured 0 : R.fn :=
    B.members 8 blocks (domains _) E R.ambient U.captured U.T.ambient_wf
      U.open_types U.open_bodies (proj1 checked) 0 _ eq_refl.
  exact (type_inst (wfΣ:=M.prefix_wf) U.T.ambient_wf typed_inner outer).
Qed.

(** The two members use different methods. Substituting for one can
    leave the other open in a smaller context. *)
Example separate_checked :
  B.check 8 blocks E U.methods U.separate = true.
Proof. vm_compute. reflexivity. Qed.

Theorem separate_witness :
  direct_recursive_witness_at (Σ:=E) run U.methods false
    (map template_erased_definition U.separate).
Proof.
  exact (B.witness 8 blocks (domains _) E M.staged_numbers U.methods U.separate
    U.separate_types U.separate_bodies separate_checked).
Qed.

Theorem independent_substitution {pst : PositivityStable} Δ σ :
  E ⨾ Δ ⊢s σ : U.methods ->
  direct_recursive_witness_at (Σ:=E) run Δ false
    (map template_erased_definition (inst_mfix U.separate σ)).
Proof.
  intro sub. exact (B.witness_inst 8 blocks steady (domains _) E (wfΣ:=M.prefix_wf)
    M.staged_numbers U.methods Δ σ U.separate U.methods_wf sub
    U.separate_types U.separate_bodies separate_checked).
Qed.

Definition replace_first i := match i with 0 => M.replace_method 0 | _ => tRel 0 end.
Definition replace_second i := match i with 0 => tRel 0 | _ => M.replace_let 0 end.

Lemma typed_first : E ⨾ R.ambient ⊢s replace_first : U.methods.
Proof.
  split.
  - intros [|[|[|x]]] d atx; try discriminate; injection atx as <-;
      (apply (ReplayObligations.check_sound E 12); [exact U.T.ambient_wf|vm_compute; reflexivity]).
  - intros [|[|[|x]]] d atx; try discriminate; injection atx as <-; intros b hb; discriminate.
Qed.

Theorem partial_witness {pst : PositivityStable} :
  direct_recursive_witness_at (Σ:=E) run R.ambient false
    (map template_erased_definition (inst_mfix U.separate replace_first)).
Proof. exact (independent_substitution _ _ typed_first). Qed.

Example partial_changes :
  B.check 8 blocks E R.ambient (inst_mfix U.separate replace_first) = true /\
  B.check 8 blocks E R.ambient (inst_mfix U.separate replace_second) = true /\
  B.check 8 blocks E [] (inst_mfix (inst_mfix U.separate replace_first) M.replace_let) = true /\
  found (BlockIndex.prepare_all 8 [(U.separate,R.ambient)]) = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** The first method in the context is unused. The occurrence under
    four binders refers to the second method. *)
Definition skip_first := U.calls (R.apply_nat (tRel 5)) 0.
Definition sparse_sources := [(skip_first,U.methods)].
Lemma sparse_found : found (BlockIndex.prepare_all 8 sparse_sources) = true.
Proof. vm_compute. reflexivity. Qed.
Definition sparse := require_blocks (BlockIndex.prepare_all 8 sparse_sources) sparse_found.

Example context_sizes :
  B.check 8 sparse E U.methods skip_first = true /\
  B.check 8 sparse E R.ambient (inst_mfix skip_first replace_first) = true /\
  B.check 8 sparse E R.ambient (inst_mfix skip_first replace_second) = true /\
  B.check 8 blocks E [] (U.block 0) = true /\
  found (BlockIndex.prepare_all 8 [(skip_first,R.ambient)]) = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

Example method_changes :
  B.check 8 blocks E [] (inst_mfix U.captured M.replace_method) = true /\
  B.check 8 blocks E [] (inst_mfix twice M.replace_let) = true /\
  B.check 8 blocks E [M.number] (inst_mfix twice M.replace_capture) = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** Insufficient depth, duplicate keys and missing sources fail closed.
    Changing the major preserves the key but fails reconstruction. *)
Definition bad := U.calls (R.apply_nat (tRel 4)) 1.
Example rejected :
  B.check 0 blocks E R.ambient twice = false /\
  B.check 8 (blocks ++ blocks) E R.ambient U.captured = false /\
  B.check 8 (firstn 1 blocks) E R.ambient twice = false /\
  BlockIndex.index 8 bad = BlockIndex.index 8 U.captured /\
  B.check 8 blocks E R.ambient bad = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** A fixed argument in Type@{u}. The registry contains a different
    recursive path, so this block can use the general structural rule. *)
Definition poly_env : global_env_ext :=
  (M.prefix,Polymorphic_ctx ([nAnon],UnivConstraintSet.empty)).
Definition level := Universe.of_level (Level.lvar 0).
Definition carrier := Sort.sType level.
Definition poly_sort := Sort.sort_of_product (Sort.super carrier) g_sort.
Definition poly_fn := tProd g_name (Sort.super carrier) g_sort (tSort carrier) R.binary.
Definition poly major : mfixpoint :=
  let step := tApp g_name (Sort.super carrier) g_sort (tSort carrier) R.binary
    (tRel 4) (tRel 3) in
  let call := R.apply_nat (tApp g_name g_sort g_sort natT R.fn step (tRel 2)) (tRel major) in
  [{| dname := g_name; dtype := poly_fn; dsort := poly_sort; rarg := 2;
      dbody := tLambda g_name (Sort.super carrier) g_sort (tSort carrier) R.binary
        (tLambda g_name g_sort g_sort natT R.fn
          (R.lam_nat natT (U.X.target_case 3 call))) |}].

Example polymorphic :
  closedu 0 (tFix (poly 0) 0) = false /\
  B.reserved 8 blocks (poly 0) = false /\
  NestedCertificate.run poly_env M.staged_numbers false [] (map template_erased_definition (poly 0)) = true /\
  B.check 8 blocks poly_env [] (poly 0) = true /\
  B.check 8 blocks E [] (subst_instance_mfix (poly 0) [Universe.zero]) = true /\
  B.check 8 blocks poly_env [] (poly 1) = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

Local Ltac verify_poly w := apply (ReplayObligations.check_sound poly_env 12);
  [exact w|vm_compute; reflexivity].
Local Ltac bind_poly w := apply ReplayObligations.checked_binder; [reflexivity|verify_poly w].

Section PolyTyping.
Variable entries : list BlockIndex.entry.
Local Instance poly_policy : GuardChecker := B.checker 8 entries.
Lemma poly_typed (checked : B.check 8 entries poly_env [] (poly 0) = true) :
  direct_recursive_witness_at (Σ:=poly_env) (NestedCertificate.run poly_env M.staged_numbers)
    [] false (map template_erased_definition (poly 0)).
Proof.
  have w : wf_local poly_env [] by constructor.
  apply (B.witness 8 entries (domains _)).
  - apply All_def_type_of_c.
    econstructor 2 with (s:=poly_sort); [repeat constructor|verify_poly w|constructor].
  - have wf : wf_local poly_env [vass g_name poly_sort poly_fn].
    { constructor 2; [exact w|bind_poly w]. }
    have wa : wf_local poly_env [vass g_name (Sort.super carrier) (tSort carrier);
                                vass g_name poly_sort poly_fn].
    { constructor 2; [exact wf|bind_poly wf]. }
    have extend : forall Γ, wf_local poly_env Γ -> wf_local poly_env (M.number :: Γ).
    { intros Γ local. constructor 2; [exact local|bind_poly local]. }
    have wx := extend _ wa. have wn := extend _ wx. have wk := extend _ wn.
    apply All_def_body_of_c.
    econstructor 2 with (s:=poly_sort); [repeat constructor| |verify_poly wf|constructor].
    apply type_Lambda; [bind_poly wf|verify_poly wa|].
    apply type_Lambda; [bind_poly wa|verify_poly wx|].
    apply type_Lambda; [bind_poly wx|verify_poly wn|].
    apply (U.T.step_in true 3); [exact wn|verify_poly wk|verify_poly wn].
  - exact checked.
Qed.
End PolyTyping.

Theorem poly_witness :
  direct_recursive_witness_at (Σ:=poly_env) (NestedCertificate.run poly_env M.staged_numbers)
    [] false (map template_erased_definition (poly 0)).
Proof. exact (poly_typed blocks (proj1 (proj2 (proj2 (proj2 polymorphic))))). Qed.

(** The same definition must also pass through registered replay,
    including at a concrete universe and under a second substitution. *)
Section RegisteredUniverses.
Definition poly_sources := (poly 0, ([] : context)) :: sources.
Lemma poly_found : found (BlockIndex.prepare_all 8 poly_sources) = true.
Proof. vm_compute. reflexivity. Qed.
Definition registry := require_blocks (BlockIndex.prepare_all 8 poly_sources) poly_found.
Local Instance registered_policy : GuardChecker := B.checker 8 registry.

Example registered_checks :
  B.reserved 8 registry (poly 0) = true /\
  B.check 8 registry poly_env [] (poly 0) = true /\
  B.check 8 registry E [] (subst_instance_mfix (poly 0) [Universe.zero]) = true /\
  B.check 8 registry E [] (subst_instance_mfix (subst_instance_mfix (poly 0) [level])
    [Universe.make LevelExpr.type1]) = true /\
  B.check 8 registry poly_env [] (poly 1) = false /\
  B.check 8 registry E [] (subst_instance_mfix (poly 1) [Universe.zero]) = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** This exercises an obligation that the former fixed-universe
    requirement would have rejected. *)
Example changing_obligations :
  forallb AmbientMethods.stable_entry (B.obligations 8 registry poly_env (poly 0)) = false.
Proof. vm_compute. reflexivity. Qed.

Theorem registered_witness :
  direct_recursive_witness_at (Σ:=poly_env) (NestedCertificate.run poly_env M.staged_numbers)
    [] false (map template_erased_definition (poly 0)).
Proof. exact (poly_typed registry (proj1 (proj2 registered_checks))). Qed.

(** The first type is fixed, the second parameter is repeated and
    the universe variables appear out of declaration order. *)
Definition level1 := Universe.of_level (Level.lvar 1).
Definition multi_levels :=
  let decl a b := tProd g_name (Sort.super (Sort.sType a)) g_sort
      (tSort (Sort.sType a)) b in
  fix_on (decl Universe.zero (decl level1 (decl level1 (decl level natT)))) 0 (tRel 0).

Example read_levels :
  AmbientMethods.levels multi_levels multi_levels =
    [level;level1] /\
  AmbientMethods.levels multi_levels (subst_instance_mfix multi_levels
    [Universe.make LevelExpr.type1; Universe.zero]) =
    [Universe.make LevelExpr.type1; Universe.zero].
Proof. split; apply eqb_eq; vm_compute; reflexivity. Qed.

(** Syntactic decoder test. Only the result and body mention the
    levels. Unused parameters must keep their positions. *)
Definition sparse_levels : mfixpoint :=
  [{| dname := g_name; dsort := g_sort; rarg := 0;
      dtype := tProd g_name g_sort g_sort natT (tSort carrier);
      dbody := tSort (Sort.sType (Universe.of_level (Level.lvar 7))) |}].

Example read_sparse_levels :
  AmbientMethods.levels sparse_levels (subst_instance_mfix sparse_levels
    (level1 :: List.repeat level1 6 ++ [Universe.make LevelExpr.type1])) =
    level1 :: List.repeat Universe.zero 6 ++ [Universe.make LevelExpr.type1].
Proof. apply eqb_eq. vm_compute. reflexivity. Qed.

(** Even though the signatures differ, specialization would make the
    two entries indistinguishable. Reject the ambiguity at registration. *)
Example universe_collision :
  found (BlockIndex.prepare_all 8
    [(poly 0, []); (subst_instance_mfix (poly 0) [Universe.zero], [])]) = false.
Proof. vm_compute. reflexivity. Qed.

End RegisteredUniverses.

Definition composite := Universe.sup level level1.
Definition compound_block := subst_instance_mfix (poly 0) [composite].
Definition compound_inputs := [(compound_block, ([] : context))].
Lemma compound_found : found (BlockIndex.prepare_all 8 compound_inputs) = true.
Proof. vm_compute. reflexivity. Qed.
Definition compound_registry := require_blocks (BlockIndex.prepare_all 8 compound_inputs) compound_found.

Definition two_env : global_env_ext :=
  (M.prefix,Polymorphic_ctx ([nAnon;nAnon],UnivConstraintSet.empty)).

Example compound_checks :
  AmbientMethods.prepare_direct 8 0 compound_block = None /\
  B.reserved 8 compound_registry compound_block = true /\
  B.check 8 compound_registry two_env [] compound_block = true /\
  B.check 8 compound_registry poly_env [] (subst_instance_mfix compound_block [level;level]) = true /\
  B.check 8 compound_registry poly_env []
    (subst_instance_mfix compound_block [level;Universe.plus 1 level]) = true /\
  B.check 8 compound_registry E []
    (subst_instance_mfix compound_block [Universe.zero; Universe.make LevelExpr.type1]) = true /\
  B.check 8 compound_registry two_env [] (subst_instance_mfix (poly 1) [composite]) = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** Identifying the operands gives the original one-parameter
    definition. Its shared witness uses the generalized registry. *)
Section CompoundTyping.
Local Instance compound_policy : GuardChecker := B.checker 8 compound_registry.
Theorem compound_witness :
  direct_recursive_witness_at (Σ:=poly_env) (NestedCertificate.run poly_env M.staged_numbers)
    [] false (map template_erased_definition (subst_instance_mfix compound_block [level;level])).
Proof.
  have same : subst_instance_mfix compound_block [level;level] = poly 0.
  { apply eqb_eq. vm_compute. reflexivity. }
  rw same. apply (poly_typed compound_registry). vm_compute. reflexivity.
Qed.
End CompoundTyping.

(** The same recursive path, with the type and number arguments
    exchanged. Both signatures are universe-polymorphic. *)
Definition swapped_ty := tProd g_name (Sort.super carrier) g_sort (tSort carrier) R.fn.
Definition swapped_fn := tProd g_name g_sort poly_sort natT swapped_ty.
Definition swapped_sort := Sort.sort_of_product g_sort poly_sort.
Definition swapped major : mfixpoint :=
  let ty := swapped_ty in
  let step := tApp g_name g_sort poly_sort natT ty (tRel 4) (tRel 3) in
  let call := R.apply_nat
    (tApp g_name (Sort.super carrier) g_sort (tSort carrier) R.fn step (tRel 2)) (tRel major) in
  [{| dname := g_name; dtype := swapped_fn;
      dsort := swapped_sort; rarg := 2;
      dbody := tLambda g_name g_sort poly_sort natT ty
        (tLambda g_name (Sort.super carrier) g_sort (tSort carrier) R.fn
          (R.lam_nat natT (U.X.target_case 3 call))) |}].

Definition shared := [(poly 0, ([] : context)); (swapped 0, [])].
Lemma shared_found : found (BlockIndex.prepare_all 8 shared) = true.
Proof. vm_compute. reflexivity. Qed.
Definition pair_registry := require_blocks (BlockIndex.prepare_all 8 shared) shared_found.

Example shared_path :
  BlockIndex.index 8 (poly 0) = BlockIndex.index 8 (swapped 0) /\
  B.reserved 8 pair_registry (poly 0) = true /\
  B.check 8 pair_registry poly_env [] (poly 0) = true /\
  B.check 8 pair_registry poly_env [] (swapped 0) = true /\
  B.check 8 pair_registry E [] (subst_instance_mfix (poly 0) [Universe.zero]) = true /\
  B.check 8 pair_registry E [] (subst_instance_mfix (swapped 0) [Universe.zero]) = true /\
  B.check 8 pair_registry poly_env [] (swapped 1) = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** Decoder-only example. The four array fields and an existential
    argument are the only occurrences of five distinct variables. *)
Definition array_levels :=
  let var i := Universe.of_level (Level.lvar i) in
  let ty i := tSort (Sort.sType (var i)) in
  fix_on natT 0 (tPrim (primArray; primArrayModel
    {| array_universe := var 0; array_type := ty 1; array_default := ty 2;
       array_value := [ty 3; tEvar 0 [ty 4]] |})).

Example read_array_levels :
  let u := [level1;level;Universe.zero;Universe.make LevelExpr.type1;level1] in
  AmbientMethods.levels array_levels (subst_instance_mfix array_levels u) = u.
Proof. apply eqb_eq. vm_compute. reflexivity. Qed.

Section SharedTyping.
Local Instance pair_policy : GuardChecker := B.checker 8 pair_registry.

Theorem shared_poly_witness :
  direct_recursive_witness_at (Σ:=poly_env) (NestedCertificate.run poly_env M.staged_numbers)
    [] false (map template_erased_definition (poly 0)).
Proof. exact (poly_typed pair_registry (proj1 (proj2 (proj2 shared_path)))). Qed.

Theorem swapped_witness :
  direct_recursive_witness_at (Σ:=poly_env) (NestedCertificate.run poly_env M.staged_numbers)
    [] false (map template_erased_definition (swapped 0)).
Proof.
  have w : wf_local poly_env [] by constructor.
  apply (B.witness 8 pair_registry (domains _)).
  - apply All_def_type_of_c.
    econstructor 2 with (s:=swapped_sort); [repeat constructor|verify_poly w|constructor].
  - have wf : wf_local poly_env [vass g_name swapped_sort swapped_fn].
    { constructor 2; [exact w|bind_poly w]. }
    have extend : forall Γ, wf_local poly_env Γ -> wf_local poly_env (M.number :: Γ).
    { intros Γ local. constructor 2; [exact local|bind_poly local]. }
    have wx := extend _ wf.
    have wa : wf_local poly_env [vass g_name (Sort.super carrier) (tSort carrier);
                                M.number; vass g_name swapped_sort swapped_fn].
    { constructor 2; [exact wx|bind_poly wx]. }
    have wn := extend _ wa. have wk := extend _ wn.
    apply All_def_body_of_c.
    econstructor 2 with (s:=swapped_sort); [repeat constructor| |verify_poly wf|constructor].
    apply type_Lambda; [bind_poly wf|verify_poly wx|].
    apply type_Lambda; [bind_poly wx|verify_poly wa|].
    apply type_Lambda; [bind_poly wa|verify_poly wn|].
    apply (U.T.step_in true 3); [exact wn|verify_poly wk|verify_poly wn].
  - exact (proj1 (proj2 (proj2 (proj2 shared_path)))).
Qed.
End SharedTyping.

(** Both sources have the same call path. The fixed argument type of
    the first can specialize to that of the second. *)
Example specialization_collision :
  found (BlockIndex.prepare_all 8
    [(parametric 0, type_ctx); (inst_mfix (parametric 0) specialize_nat, [])]) = false.
Proof. vm_compute. reflexivity. Qed.

Example inferred_budget :
  match BlockIndex.build sources with
  | Some (fuel,entries) =>
    B.validated_run fuel entries E M.staged_numbers R.ambient (map fst sources)
      false (trans_local R.ambient) U.raw &&
    B.check fuel entries E type_ctx (parametric 0) &&
    B.check fuel entries E U.methods U.separate &&
    B.check fuel entries poly_env [] (poly 0) &&
    negb (B.check fuel entries E type_ctx (parametric 1))
  | None => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

End TypedDomains.

End CombinedExample.

From Stdlib Require Import BinNums.
From MetaRocq.Common Require Import UnivConstraintType.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.

(** A local universe declaration cannot be reused after changing only
    the valuation. The source constraints must be transported too. *)
Example valuation_change :
  exists cs v u, satisfies v cs /\ ~ satisfies (subst_instance_valuation u v) cs.
Proof.
  pose (c := (Universe.of_level (Level.lvar 0), ConstraintType.Eq, Universe.zero)).
  exists (UnivConstraintSet.singleton c),
    {| valuation_mono := fun _ => xH; valuation_poly := fun _ => 0 |},
    [Universe.make LevelExpr.type1].
  split.
  - intros c' mem. apply UnivConstraintSet.singleton_spec in mem.
    subst c'. constructor. vm_compute. reflexivity.
  - intros sat. specialize (sat c (proj2 (UnivConstraintSet.singleton_spec _ _) eq_refl)).
    unfold c in sat. inversion sat. discriminate.
Qed.
