(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst PCUICOnFreeVars PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICWfUniverses PCUICFixObligation PCUICPositivityDefault PCUICReflect.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuardTests PCUICFixShape.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets GuardPositivity ConsistencySpec.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateGuardSpecification
  TemplateConversionFoundations TemplateDirectCheckEliminations TemplateConversionDeltaHeightSoundness.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard PCUICGuardCorrectProofs.
From MetaRocq.SetModel Require Import GuardInst RecursorView ScopedDescent LeanGuardBoundary ScopedStreamBoundary
  ScopedFixSoundness StreamGuard ReplayObligations CandidateTyping.
Import TemplateConversionContexts TemplateStaged.
Set Default Goal Selector "!".

Local Existing Instance ScopedDescent.policy.

(** The fixpoint itself is an independent identity. The environment
    hides a cofixpoint in [Alias := (fun _ : Stream => Bit) repeat].
    Delta and beta identify [Alias] with [Bit]. The graph of [discard]
    has empty domain in the stream model, so [Alias] denotes the empty
    set. The recursive context is therefore unsatisfiable, even though
    all the required [fix_prems] hold. *)
Module ScopedFixBoundary.
Module B := ScopedStream.
Module A := LeanGuardBoundary.
Definition discard := tLambda g_name g_sort (Sort.super g_sort) B.S (tSort g_sort) A.U.
Definition redex := tApp g_name g_sort (Sort.super g_sort) B.S (tSort g_sort) discard (tCoFix B.mf 0).
Definition alias_key : kername := (MPfile ["LeanGuard"], "Alias").
Definition alias : constant_body :=
  {| cst_type := tSort g_sort; cst_body := Some redex;
     cst_universes := Monomorphic_ctx; cst_relevance := Relevant; cst_quot := None;
     cst_height := 0; cst_abbrev := false; cst_opaque := false |}.
Definition Σ := empty_ext (add_global_decl B.Σ.1 (alias_key,ConstantDecl alias)).
Definition T := tConst alias_key g_inst.
Definition arrow := tProd g_name g_sort g_sort A.U T.
Definition f : def sort term :=
  {| dname := g_name; dtype := arrow; dsort := g_sort; rarg := 0;
     dbody := tLambda g_name g_sort g_sort A.U T (tRel 0) |}.
Definition mf := [f].

Section Kernel.
Context {cf : checker_flags}.
Lemma redex_type : B.Σ ⨾ [] ⊢ redex : tSort g_sort.
Proof.
  have bd : lift_typing typing B.Σ [] (j_vass_s g_name B.S g_sort).
  { apply ReplayObligations.checked_binder; [reflexivity|].
    apply (ReplayObligations.check_sound _ 5); [constructor|reflexivity]. }
  have local : wf_local B.Σ [B.arg] by (constructor; [constructor|exact bd]).
  have sort : B.Σ ⨾ [B.arg] ⊢ tSort g_sort : tSort (Sort.super g_sort).
  { apply type_Sort; [exact local|apply wf_sort_type0]. }
  refine (type_App _ _ discard g_name B.S (tSort g_sort) g_sort (Sort.super g_sort)
    (tCoFix B.mf 0) bd sort _ (B.typed _ localenv_nil)).
  apply type_Lambda; [exact bd|exact sort|].
  apply (ReplayObligations.check_sound _ 5); [exact local|vm_compute; reflexivity].
Qed.

Lemma well : wf Σ.
Proof.
  destruct (B.well (cf:=cf) (gc:=ScopedDescent.policy)) as [u w]. split; [exact u|].
  constructor; [exact w|]. constructor.
  - constructor; [discriminate|constructor; [discriminate|constructor]].
  - exact A.empty_udecl.
  - split; [|constructor; exact I]. split; [exact redex_type|].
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
  rw -alias_type. apply (type_Const _ _ alias_key g_inst alias); [exact (wf_local_c_of_wf_local w)|left|]; reflexivity.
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

Lemma repeat_typed Γ (local : wf_local Σ Γ) : Σ ⨾ Γ ⊢ tCoFix B.mf 0 : B.S.
Proof.
  destruct (CandidateTyping.block_sound Σ Γ B.mf local
    ltac:(vm_compute; reflexivity)) as [sigs bodies].
  apply (type_CoFix Σ Γ B.mf 0 B.repeat); [exact local| |reflexivity|
    exact (All_def_type_c_of sigs)|exact (All_def_body_c_of bodies)|reflexivity].
  exists Σ.1, B.mf, (stage_completed (match trans_global_decls Σ.1.(declarations) with
    | Some l => l | None => [] end)). split.
  - constructor. apply staged_translation_completed. vm_compute. reflexivity.
  - split; [apply StreamGuard.certify; vm_compute; reflexivity|constructor].
Qed.

Lemma identity_typed Γ (local : wf_local Σ Γ)
    (closed : is_closed_context (Γ ,, vass g_name g_sort A.U)) : Σ ⨾ Γ ⊢ f.(dbody) : arrow.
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
      have decl : declared_constant Σ alias_key alias by left.
      have delta := @conv_delta cf ScopedDescent.policy typing Σ _ alias_key alias redex decl g_inst
        (type_Const _ _ alias_key g_inst alias (wf_local_c_of_wf_local w) decl eq_refl) eq_refl.
      have inst : redex@[g_inst] = redex by (apply eqb_eq; vm_compute; reflexivity).
      rw inst alias_type in delta.
      refine (@conv_Trans cf ScopedDescent.policy typing Σ _ _ redex _ _ _ delta _); [exact closed|].
      have bd : lift_typing typing Σ (Γ ,, vass g_name g_sort A.U) (j_vass_s g_name B.S g_sort).
      { apply ReplayObligations.checked_binder; [reflexivity|].
        apply (ReplayObligations.check_sound _ 5); [exact w|reflexivity]. }
      have local' : wf_local Σ ((Γ ,, vass g_name g_sort A.U) ,, B.arg) by (constructor; [exact w|exact bd]).
      have sort : Σ ⨾ ((Γ ,, vass g_name g_sort A.U) ,, B.arg) ⊢ tSort g_sort : tSort (Sort.super g_sort).
      { apply type_Sort; [exact local'|apply wf_sort_type0]. }
      exact (@conv_beta cf ScopedDescent.policy typing Σ _ g_name B.S A.U (tCoFix B.mf 0)
        (tSort g_sort) g_sort (Sort.super g_sort) g_name B.S (tSort g_sort) g_sort
        (Sort.super g_sort) bd sort (arg_type _ local') (repeat_typed _ w)
        bd sort (arg_type _ local') (repeat_typed _ w)
        (type_Lambda _ _ _ _ _ _ _ _ bd sort (arg_type _ local'))).
Qed.

Lemma typed_body : Σ ⨾ fix_context mf ⊢ f.(dbody) : arrow.
Proof. exact (identity_typed _ ctx eq_refl). Qed.

(** Even the outer kernel judgment holds under this policy. *)
Example outer_typed : Σ ⨾ [] ⊢ f.(dbody) : arrow.
Proof. exact (identity_typed _ localenv_nil eq_refl). Qed.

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
    exact (rewrites_refl _ _ _ typed_body).
  - apply ScopedDescent.certify. vm_compute. reflexivity.
Qed.

Example typed : @typing cf ScopedDescent.policy Σ [] (tFix mf 0) arrow.
Proof.
  apply (type_Fix Σ [] mf 0 f); [constructor|exact accepts|reflexivity| | |reflexivity|constructor|constructor].
  - econstructor 2 with (s:=g_sort); [repeat constructor|apply arrow_type; constructor|constructor].
  - econstructor 2 with (s:=g_sort); [repeat constructor|exact typed_body|exact (arrow_type _ ctx)|constructor].
Qed.

End Kernel.

Module Boundary (Import Z : IZFU) (C : ChoiceOp Z).
Module M := B.Boundary Z C.
Module F := M.F.
Module D := M.D.
Import D D.L BasicAst.
Section Flags.
Context {cf : checker_flags}.
Definition g := M.g.

Example no_axioms : axiom_free Σ.1.
Proof. constructor; [intros _; discriminate|repeat constructor]. Qed.

Example direct_check : direct_okb Σ.1 = true.
Proof. vm_compute. reflexivity. Qed.

(** The unsupported syntax is confined to the constant body. *)
Example outside_fragment : wfm (declared_name B.Σ) 0 redex = false.
Proof. vm_compute. reflexivity. Qed.

Lemma alias_empty u v γ : interp g v γ (subst_instance u redex) ≡ ∅.
Proof.
  apply ZFext; [|apply empty_sub]. intros z hz.
  change (z ∈ app (lam (g.(g_ind) B.i [] v []) (fun _ => interp g v γ (A.U@[u]))) ∅) in hz.
  destruct (M.no_stream (cf:=cf) v ∅ (app_lam_dom _ _ _ _ hz)).
Qed.

Lemma alias_headok u v γ : headok g v γ (subst_instance u redex).
Proof. exact ttS. Qed.

Lemma constants : const_interp Σ g.
Proof.
  have only : forall c cb, declared_constant Σ c cb -> c = alias_key /\ cb = alias.
  { intros c cb [e|[e|[e|[]]]]; inversion e; auto. }
  constructor.
  - intros c cb u v γ h _ _. destruct (only _ _ h) as [-> ->]. exact (empty_in_univ _).
  - intros c cb b u v γ h hb. destruct (only _ _ h) as [-> ->].
    injection hb as <-. exact (sym (alias_empty u v γ)).
  - intros c cb k u v h hk. destruct (only _ _ h) as [-> ->]. discriminate.
  - intros c cb k h hk. destruct (only _ _ h) as [-> ->]. discriminate.
  - intros c cb u v h hk. destruct (only _ _ h) as [-> ->]. discriminate.
Qed.

(** Reuse the model of the two inductive declarations. All constants
    already denote the empty set there. [alias_empty] supplies the delta
    equation required for the new constant. *)
Lemma environment {gc : GuardChecker} : guard_environment (gc:=gc) Σ g.
Proof.
  pose (E := M.environment (cf:=cf)).
  have mind : forall kn md, declared_minductive Σ kn md -> declared_minductive B.Σ kn md.
  { intros kn md [e|rest]; [discriminate|exact rest]. }
  have decl : forall i md b, declared_inductive Σ i md b -> declared_inductive B.Σ i md b.
  { intros i md b [h k]. exact (conj (mind _ _ h) k). }
  have more : forall c, declared_name B.Σ c -> declared_name Σ c.
  { exact (declared_name_cons _ _ alias_key (ConstantDecl alias) _). }
  constructor.
  - exact (ge_ok _ _ E).
  - exact constants.
  - intros i k md b u v args h. exact (ge_ctor _ _ E i k md b u v args (decl _ _ _ h)).
  - intros i md b h. exact (ind_closed_impl _ _ _ _ more (ge_closed _ _ E i md b (decl _ _ _ h))).
  - intros i md b k cd u v pv h. exact (ge_small _ _ E i md b k cd u v pv (decl _ _ _ h)).
  - intros i k md b u v pv iv x h. exact (ge_branch _ _ E i k md b u v pv iv x (decl _ _ _ h)).
  - intros i md b u v a h. exact (ge_ind _ _ E i md b u v a (decl _ _ _ h)).
  - intros i md b u v a x h. exact (ge_ind_sub _ _ E i md b u v a x (decl _ _ _ h)).
  - intros i md b s k cd h. exact (ge_single_ctors _ _ E i md b s k cd (decl _ _ _ h)).
  - intros i md b s cd u v pv iv bs h. exact (ge_single_args _ _ E i md b s cd u v pv iv bs (decl _ _ _ h)).
  - intros i md b s cd v pv bs h. exact (ge_single_args_at _ _ E i md b s cd v pv bs (decl _ _ _ h)).
  - intros kn md md' h h'. exact (ge_uniq _ _ E kn md md' (mind _ _ h) (mind _ _ h')).
  - intros kn md u v P h fin. refine (ge_rec _ _ E kn md u v P (mind _ _ h) _).
    destruct (mind _ _ h) as [e|[e|[]]]; injection e as <- <-; [discriminate|reflexivity].
  - intros i md b k cd q dd Δ i' u a s h.
    exact (ge_recinst _ _ E i md b k cd q dd Δ i' u a s (decl _ _ _ h)).
  - intros i md b u v a x h. exact (ge_idxsem _ _ E i md b u v a x (decl _ _ _ h)).
  - intros i md b h. exact (tclosed_impl _ _ _ _ more (ge_idxcl _ _ E i md b (decl _ _ _ h))).
  - intros i md b k cd v pv bs h. exact (ge_cidx _ _ E i md b k cd v pv bs (decl _ _ _ h)).
  - intros c cb b u v γ [e|[e|[e|[]]]] hb _ _; inversion e; subst.
    injection hb as <-. exact (alias_headok u v γ).
  - intros c cb b u v γ mfix n [e|[e|[e|[]]]] _ hb _ _ fixeq; inversion e; subst.
    injection hb as <-. discriminate fixeq.
Qed.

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

Section Meaning.
Context (bit : Pty B.Σ g [] A.U (tSort g_sort))
        (lo : Pty B.Σ g [] A.u A.U).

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

Lemma lo : Pty B.Σ g [] A.u A.U.
Proof.
  destruct (M.full_model (cf:=cf)) as [_ sem]. apply sem.
  apply (ReplayObligations.check_sound _ 5); [constructor|reflexivity].
Qed.

Lemma premises : @fix_prems cf ScopedDescent.policy Σ g [] mf.
Proof.
  destruct (M.full_model (cf:=cf)) as [_ sem].
  have bit : @typing cf structural_guard_checker B.Σ [] A.U (tSort g_sort).
  { apply (ReplayObligations.check_sound _ 5); [constructor|reflexivity]. }
  exact (scoped_premises g (signature (sem _ _ _ bit) []) (signature (sem _ _ _ bit) _) (body lo)).
Qed.

(** The same body has no semantic typing judgment in the outer
    context. This is precisely where a check outside the block helps. *)
Lemma outer_impossible : Pty Σ g [] f.(dbody) arrow -> False.
Proof.
  intros [_ [mem _]]. destruct A.empty_udecl as [_ [_ [v hv]]].
  destruct (no_value lo v junk hv _ (mem v junk hv ttS)).
Qed.

Lemma recursor_excludes_model : @fix_prems cf RecursorView.checker Σ g [] mf -> False.
Proof.
  have outer_check : @guard_obligations RecursorView.checker Σ mf =
    [mk_fix_obligation [] f.(dbody) arrow g_sort] by (vm_compute; reflexivity).
  intros [_ [_ [_ [_ [_ [obs _]]]]]]. rw outer_check in obs.
  inversion obs as [|? ? [ht _] _].
  exact (outer_impossible (tpx_tp Σ g ht).2).
Qed.

Theorem no_fix_solutions : guard_solutions Σ g ScopedDescent.policy -> False.
Proof.
  intro solve. destruct (solve [] mf premises) as [solution].
  destruct A.empty_udecl as [_ [_ [v hv]]].
  assert (bad : FalseS).
  { destruct (solution v junk hv ttS) as [l [sat _]].
    exact (no_solution lo v junk hv l sat). }
  destruct bad.
Qed.

(** Isolate exactly the fixpoint projection, with no reference to
    [sgs_cofix] and no spine assumption. *)
Theorem no_scoped_fix_soundness :
    F.fixes cf ScopedDescent.policy (@pcuic_positivity_criterion cf ScopedDescent.policy) false -> False.
Proof.
  intro sound. apply no_fix_solutions. apply sound; [exact well|exact (environment (gc:=ScopedDescent.policy))|discriminate].
Qed.

Theorem no_postel_fix_soundness :
    F.fixes cf ScopedDescent.policy postel_positivity_criterion false -> False.
Proof.
  intro sound. apply no_fix_solutions. apply sound; [exact (wf_postel _ well)|exact environment|discriminate].
Qed.

Corollary no_guard_solves_from_fix :
    @GuardSolves cf ScopedDescent.policy postel_positivity_criterion false -> False.
Proof. intro h. exact (no_postel_fix_soundness (F.project_fix _ _ _ _ h)). Qed.

End Flags.
End Boundary.
End ScopedFixBoundary.
