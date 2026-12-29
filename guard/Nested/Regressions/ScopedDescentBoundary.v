(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICWfUniverses PCUICFixObligation PCUICPositivityDefault PCUICReflect.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuardTests PCUICFixShape.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets GuardPositivity.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateGuardSpecification
  TemplateConversionFoundations TemplateDirectCheckEliminations TemplateConversionDeltaHeightSoundness.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard PCUICGuardCorrectProofs.
From MetaRocq.SetModel Require CandidateTyping.
From MetaRocq.SetModel Require Import GuardInst RecursorView ScopedDescent LeanGuardBoundary ReadbackSolves.
Import TemplateConversionContexts TemplateStaged.
Set Default Goal Selector "!".

(** [Alias := Bit] makes the identity well typed at [Bit -> Alias].
    Reusing the interpretation of the prefix would leave [Alias] empty.
    The guard environment must rule out that interpretation even when
    the executable asks for no obligations. *)
Module ScopedDescentBoundary (Import Z : IZFU) (Import C : ChoiceOp Z).
Module S := ReadbackSolves.ReadbackSolves Z C.
Module D := S.D.
Module A := LeanGuardBoundary.
Import D D.L BasicAst.
Section Flags.
Context {cf : checker_flags}.

Definition name : kername := (MPfile ["LeanGuard"], "Alias").
Definition alias : constant_body :=
  {| cst_type := tSort g_sort; cst_body := Some A.U;
     cst_universes := Monomorphic_ctx; cst_relevance := Relevant; cst_quot := None;
     cst_height := 0; cst_abbrev := false; cst_opaque := false |}.
Definition Σ := empty_ext (add_global_decl A.env (name,ConstantDecl alias)).
Definition T := tConst name g_inst.
Definition arrow := tProd g_name g_sort g_sort A.U T.
Definition f : def sort term :=
  {| dname := g_name; dtype := arrow; dsort := g_sort; rarg := 0;
     dbody := tLambda g_name g_sort g_sort A.U T (tRel 0) |}.
Definition mf := [f].
Definition g := genv_of A.env.(declarations).

Section Kernel.
Context {gc : GuardChecker}.

Lemma bit_type : A.Σ ⨾ [] ⊢ A.U : tSort g_sort.
Proof.
  have e : tSort (A.unit_body.(ind_sort)@[g_inst]) = tSort g_sort by (apply eqb_eq; vm_compute; reflexivity).
  rw -e. apply (type_Ind _ _ A.ind g_inst [] A.md A.unit_body); [constructor| |reflexivity|constructor].
  split; [apply lookup_global_Some_if_In; reflexivity|reflexivity].
Qed.
Lemma lo_type : A.Σ ⨾ [] ⊢ A.u : A.U.
Proof.
  have e : cstr_node_type A.ind A.md A.ctor0 g_inst [] = A.U by (apply eqb_eq; vm_compute; reflexivity).
  rw -e. apply (type_Construct _ _ A.ind 0 g_inst [] A.md A.unit_body A.ctor0); [constructor| |reflexivity|constructor].
  split; [split; [apply lookup_global_Some_if_In|]|]; reflexivity.
Qed.

Lemma well (base : wf A.Σ) : wf Σ.
Proof.
  destruct base as [u w]. split; [exact u|].
  constructor; [exact w|]. constructor.
  - constructor; [discriminate|constructor].
  - exact A.empty_udecl.
  - split; [|constructor; exact I]. split; [exact bit_type|].
    exists (Sort.super g_sort). split.
    + apply type_Sort; [constructor|apply wf_sort_type0].
    + constructor. split; reflexivity.
Qed.

Lemma arg_type Γ (w : wf_local Σ Γ) : Σ ⨾ Γ ⊢ A.U : tSort g_sort.
Proof.
  have e : tSort (A.unit_body.(ind_sort)@[g_inst]) = tSort g_sort by (apply eqb_eq; vm_compute; reflexivity).
  rw -e. apply (type_Ind _ _ A.ind g_inst [] A.md A.unit_body); [exact (wf_local_c_of_wf_local w)| |reflexivity|constructor].
  split; [apply lookup_global_Some_if_In; reflexivity|reflexivity].
Qed.

Lemma alias_type : alias.(cst_type)@[g_inst] = tSort g_sort.
Proof. apply eqb_eq. vm_compute. reflexivity. Qed.

Lemma result_type Γ (w : wf_local Σ Γ) : Σ ⨾ Γ ⊢ T : tSort g_sort.
Proof.
  rw -alias_type. apply (type_Const _ _ name g_inst alias); [exact (wf_local_c_of_wf_local w)|left|]; reflexivity.
Qed.

Lemma arrow_type Γ (w : wf_local Σ Γ) : Σ ⨾ Γ ⊢ arrow : tSort g_sort.
Proof.
  have e : tSort (Sort.sort_of_product g_sort g_sort) = tSort g_sort by (apply eqb_eq; vm_compute; reflexivity).
  rw -e. apply (type_Prod _ _ _ _ _ g_sort g_sort).
  - split; [exact tt|]. exists g_sort. split; [exact (arg_type _ w)|constructor; split; reflexivity].
  - apply result_type. constructor; [exact w|]. split; [exact tt|]. exists g_sort.
    split; [exact (arg_type _ w)|constructor; split; reflexivity].
Qed.

Lemma ctx : wf_local Σ (fix_context mf).
Proof.
  constructor; [constructor|]. split; [exact tt|]. exists g_sort.
  split; [exact (arrow_type [] localenv_nil)|constructor; split; reflexivity].
Qed.

Lemma identity_typed Γ (local : wf_local Σ Γ) : Σ ⨾ Γ ⊢ f.(dbody) : arrow.
Proof.
  have w : wf_local Σ (Γ ,, vass g_name g_sort A.U).
  { constructor; [exact local|]. split; [exact tt|]. exists g_sort.
    split; [exact (arg_type _ local)|constructor; split; reflexivity]. }
  apply type_Lambda.
  - split; [exact tt|]. exists g_sort. split; [exact (arg_type _ local)|constructor; split; reflexivity].
  - exact (result_type _ w).
  - apply (type_Conv _ _ _ A.U _ g_sort).
    + exact (type_Rel _ _ 0 (vass g_name g_sort A.U) (wf_local_c_of_wf_local w) eq_refl).
    + exact (result_type _ w).
    + apply conv_Sym.
      have decl : declared_constant Σ name alias by left.
      have delta := @conv_delta _ gc typing Σ _ name alias A.U decl g_inst
        (type_Const _ _ name g_inst alias (wf_local_c_of_wf_local w) decl eq_refl) eq_refl.
      have inst : A.U@[g_inst] = A.U by (apply eqb_eq; vm_compute; reflexivity).
      now rw inst alias_type in delta.
Qed.
Lemma typed_body : Σ ⨾ fix_context mf ⊢ f.(dbody) : arrow.
Proof. exact (identity_typed _ ctx). Qed.

(** The four domain judgments of the single binder of the body. *)
Lemma domains_typed :
  (Σ ⨾ fix_context mf ⊢ A.U : tSort g_sort) ×
  (Σ ⨾ fix_context mf ,, vass g_name g_sort A.U ⊢ tRel 0 : lift0 1 A.U) ×
  (Σ ⨾ fix_context mf ,, vass g_name g_sort A.U ⊢ T : tSort g_sort) ×
  (Σ ⨾ fix_context mf ,, vass g_name g_sort A.U ⊢ tRel 0 : T).
Proof.
  have w1 : wf_local Σ (fix_context mf ,, vass g_name g_sort A.U).
  { constructor; [exact ctx|]. split; [exact tt|]. exists g_sort.
    split; [exact (arg_type _ ctx)|constructor; split; reflexivity]. }
  have var : Σ ⨾ fix_context mf ,, vass g_name g_sort A.U ⊢ tRel 0 : lift0 1 A.U
    by exact (type_Rel _ _ 0 (vass g_name g_sort A.U) (wf_local_c_of_wf_local w1) eq_refl).
  split; [exact (arg_type _ ctx)|]. split; [exact var|].
  split; [exact (result_type _ w1)|].
  apply (type_Conv _ _ _ A.U _ g_sort).
  - exact var.
  - exact (result_type _ w1).
  - apply conv_Sym.
    have decl : declared_constant Σ name alias by left.
    have delta := @conv_delta _ gc typing Σ _ name alias A.U decl g_inst
      (type_Const _ _ name g_inst alias (wf_local_c_of_wf_local w1) decl eq_refl) eq_refl.
    have inst : A.U@[g_inst] = A.U by (apply eqb_eq; vm_compute; reflexivity).
    now rw inst alias_type in delta.
Qed.
End Kernel.

(** The very same term passes the Template test and the PCUIC guard. *)
Definition ds := stage_completed (match trans_global_decls Σ.1.(declarations) with
  | Some l => l | None => [] end).

Lemma translated : staged_declarations_translation Σ.1.(declarations) ds.
Proof.
  unfold ds. generalize (staged_translation_completed Σ.1.(declarations)).
  destruct (trans_global_decls _) eqn:h; [intro step; exact (step _ eq_refl)|].
  vm_compute in h. discriminate.
Qed.

Example template_accepts :
  @template_recursive_guard ScopedDescent.template Σ.1.(universes) Σ.2 Σ.1.(retroknowledge)
    ds false [] (map template_erased_definition mf) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma accepts : @fix_guard ScopedDescent.policy Σ [] mf.
Proof.
  exists Σ.1,mf,ds. split; [exact (sq translated)|]. split; [|constructor].
  exists 0. split; [vm_compute; reflexivity|]. split.
  - exists cf, ScopedDescent.policy, [], Monomorphic_ctx. split; [reflexivity|].
    constructor. constructor; [|constructor].
    exact (rewrites_refl _ _ _ (typed_body (gc:=ScopedDescent.policy))).
  - apply ScopedDescent.certify. vm_compute. reflexivity.
Qed.

Example typed : @typing cf ScopedDescent.policy Σ [] (tFix mf 0) arrow.
Proof.
  apply (type_Fix Σ [] mf 0 f); [constructor|exact accepts|reflexivity| | |reflexivity|constructor|constructor].
  - econstructor 2 with (s:=g_sort); [repeat constructor|apply arrow_type; constructor|constructor].
  - econstructor 2 with (s:=g_sort); [repeat constructor|exact typed_body|exact (arrow_type _ ctx)|constructor].
Qed.

(** The first policy accepts the same block, but also checks the
    identity in the outer context. *)
Lemma outer_check : @guard_obligations RecursorView.checker Σ mf =
    [mk_fix_obligation [] f.(dbody) arrow g_sort].
Proof. vm_compute. reflexivity. Qed.

Example recursor_typed : @typing cf RecursorView.checker Σ [] (tFix mf 0) arrow.
Proof.
  apply (type_Fix Σ [] mf 0 f); [constructor|vm_compute; reflexivity|reflexivity| | |reflexivity| |].
  - econstructor 2 with (s:=g_sort); [repeat constructor|apply arrow_type; constructor|constructor].
  - econstructor 2 with (s:=g_sort); [repeat constructor|exact typed_body|exact (arrow_type _ ctx)|constructor].
  - rw outer_check. constructor; [|constructor]. split.
    + exact (identity_typed [] localenv_nil).
    + exact (arrow_type [] localenv_nil).
  - destruct (domains_typed (gc:=RecursorView.checker)) as [dom [var [res inner]]].
    constructor; [exact dom|].
    constructor; [exact var|].
    constructor; [exact res|].
    constructor; [exact inner|constructor].
Qed.

(** The exact conclusion required by [sgs_fix] for the accepted block.
    No extra obligation is requested from the executable. *)
(** The scoped policy has depth zero, so the domain field of an
    environment is vacuous for it: any environment is one for the policy. *)
Lemma policy_environment {gc0 : GuardChecker} g' :
  guard_environment (gc:=gc0) Σ g' -> guard_environment (gc:=ScopedDescent.policy) Σ g'.
Proof.
  intros e. destruct e. constructor; try assumption.
  intros c cb b u v γ mfix n _ depth. exfalso.
  have bad := depth Σ f. vm_compute in bad. lia.
Qed.

Lemma scoped_solution {gc0 : GuardChecker} g' (env : guard_environment (gc:=gc0) Σ g')
    (hp : @fix_prems cf ScopedDescent.policy Σ g' [] mf) :
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g' v γ [] ->
      exS (list ZFSet) (uniqueS (fix_sol #|mf| (fix_tys g' v γ mf) (fix_bods g' v γ mf)))).
Proof.
  refine (S.independent_alias_solution Σ g' (policy_environment g' env) [] f hp eq_refl
    g_name g_sort g_sort A.U name alias A.U g_inst eq_refl _ eq_refl _).
  - left. reflexivity.
  - apply eqb_eq. vm_compute. reflexivity.
Qed.

(** Reconstruct the fixpoint premises from the three semantic typing
    judgments. The kernel derivations use the original scoped policy. *)
Lemma scoped_premises g'
    (sig : Pty Σ g' [] arrow (tSort g_sort))
    (sig' : Pty Σ g' (fix_context mf) arrow (tSort g_sort))
    (bod : Pty Σ g' (fix_context mf) f.(dbody) arrow) :
    @fix_prems cf ScopedDescent.policy Σ g' [] mf.
Proof.
  split; [constructor|]. split; [exact accepts|]. split.
  - constructor; [|constructor]. split; [exact tt|]. exists g_sort.
    split; [exact (arrow_type [] localenv_nil, sig)|constructor; split; reflexivity].
  - split.
    + constructor; [|constructor]. split; [exact (typed_body, bod)|].
      exists g_sort. split; [exact (arrow_type _ ctx, sig')|constructor; split; reflexivity].
    + split; [vm_compute; reflexivity|split; constructor].
Qed.

(** Build the model independently using the structural guard for the
    two declarations preceding the fixpoint. *)
Lemma full_model : @TypingModel cf structural_guard_checker structural_guard_checker Σ.
Proof.
  refine (@production_typing_model cf structural_guard_checker false
    shape_guard_solves Σ eq_refl _ _ _ _).
  - split; [exact (well A.environment_wf)|constructor; exact A.empty_udecl].
  - constructor; [intros _; discriminate|repeat constructor].
  - vm_compute. reflexivity.
  - discriminate.
Qed.

Definition actual := genv_of Σ.1.(declarations).

Example scoped_in_model :
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx actual v γ [] ->
      exS (list ZFSet) (uniqueS (fix_sol #|mf| (fix_tys actual v γ mf) (fix_bods actual v γ mf)))).
Proof.
  destruct full_model as [model interp_ok].
  refine (scoped_solution actual _ (scoped_premises actual
    (interp_ok _ _ _ (arrow_type [] localenv_nil))
    (interp_ok _ _ _ (arrow_type _ ctx)) (interp_ok _ _ _ typed_body))).
  exact (@gm_guard_environment cf structural_guard_checker postel_positivity_criterion
    postel_positivity_stable _ (fun _ _ _ _ => I) Σ.1 actual Monomorphic_ctx Σ.1
    (env_gm _ model) (wf_postel _ (well A.environment_wf)) eq_refl).
Qed.

(** Negative control. The prefix model interprets [Bit] correctly and
    leaves the newly declared [Alias] empty. *)
Lemma prefix : @TypingModel cf structural_guard_checker structural_guard_checker A.Σ.
Proof.
  refine (@production_typing_model cf structural_guard_checker false
    shape_guard_solves A.Σ eq_refl _ _ _ _).
  - split; [exact A.environment_wf|constructor; exact A.empty_udecl].
  - repeat constructor.
  - vm_compute. reflexivity.
  - discriminate.
Qed.

Section Meaning.
Context (bit : Pty A.Σ g [] A.U (tSort g_sort))
        (lo : Pty A.Σ g [] A.u A.U).

Lemma signature Γ : Pty Σ g Γ arrow (tSort g_sort).
Proof.
  split; [reflexivity|]. constructor.
  - intros v γ hv _. destruct bit as [_ [h _]].
    exact (product_sorted v g_sort g_sort (interp g v γ A.U) (fun _ => ∅)
      (h v γ hv ttS) (fun _ _ => empty_in_univ _)).
  - intros v γ hv _. split; [constructor|]. intros a _. split; [apply empty_in_univ|constructor].
Qed.

Lemma no_value v γ : satisfies v (global_ext_constraints Σ) ->
  forall x, x ∈ interp g v γ arrow -> FalseS.
Proof.
  intros hv x hx. destruct lo as [_ [h _]].
  exact (ZFinempty _ (InformativeProducts.app_in_pi (interp g v γ A.U) (fun _ => ∅)
    x (interp g v γ A.u) hx (h v γ hv ttS))).
Qed.

Lemma body : Pty Σ g (fix_context mf) f.(dbody) arrow.
Proof.
  split; [reflexivity|]. constructor.
  - intros v γ hv [_ [hx _]]. destruct (no_value v (fun i => γ (S i)) hv (γ 0) hx).
  - intros. constructor.
Qed.

Lemma no_solution v γ : satisfies v (global_ext_constraints Σ) ->
    forall values, fix_sol #|mf| (fix_tys g v γ mf) (fix_bods g v γ mf) values -> FalseS.
Proof.
  intros hv values [_ h]. exact (no_value v γ hv _ (fstS (h 0 (Nat.lt_0_succ _)))).
Qed.
End Meaning.

Lemma prefix_premises : @fix_prems cf ScopedDescent.policy Σ g [] mf.
Proof.
  destruct prefix as [_ interp_ok].
  have bit := interp_ok _ _ _ bit_type.
  exact (scoped_premises g (signature bit []) (signature bit _) (body (interp_ok _ _ _ lo_type))).
Qed.

Lemma prefix_excluded : guard_environment Σ g -> False.
Proof.
  intro env. destruct (scoped_solution g env prefix_premises) as [solve].
  destruct prefix as [_ interp_ok]. destruct A.empty_udecl as [_ [_ [v hv]]].
  assert (impossible : FalseS).
  { destruct (solve v junk hv ttS) as [l [sat _]].
    exact (no_solution (interp_ok _ _ _ lo_type) v junk hv l sat). }
  destruct impossible.
Qed.

(** The additional judgment rules out this particular interpretation,
    without rejecting the term above. *)
Lemma recursor_excludes_model :
    @fix_prems cf RecursorView.checker Σ g [] mf -> False.
Proof.
  intros [_ [_ [_ [_ [_ [obs _]]]]]]. rw outer_check in obs.
  inversion obs as [|? ? [ht _] _].
  destruct (tpx_tp Σ g ht) as [_ [_ both]].
  destruct (box2_fst both) as [mem].
  destruct prefix as [_ interp_ok].
  destruct A.empty_udecl as [_ [_ [v hv]]].
  destruct (no_value (interp_ok _ _ _ lo_type) v junk hv _ (mem v junk hv ttS)).
Qed.

End Flags.
End ScopedDescentBoundary.
