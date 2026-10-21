(* Distributed under the terms of the MIT license. *)
(** * VGFrozen.v — flag-generic copy of ValueFrozen.v; the witness of a neutral weak-head value is frozen (WP-V3, [view_holds] (a))

    [Red1aSpine] decomposes the reductions of a FROZEN term ([whne_s], no
    projected cofixpoint at the bottom).  The witness [r] of a held
    weak-head value is such a term when the value is neutral; it is not
    the held term [t] (a reduct of it) nor the readback, but its code is
    the value's decoding [tdec], which differs from the readback [trbw]
    only off the spine.  The route, through the erased terms:

    - [fne_t]: [whne_t] at the erased level with the projected cofixpoint
      excluded at the spine positions (relevant cases, relevant recursive
      arguments), i.e. the erasure of [frozen];
    - [frozen_erase]: a typed frozen term has an [fne_t] erasure;
    - [frozen_origin]: a typed term with an [fne_t] erasure is frozen
      ([whne_s_origin], and [fne_t] has no [tcredex] redex, so no
      [cofix_head] by [cofix_head_fires]);
    - [tdec_fne] (in [ValueView]'s setting): the image of a forced value's
      decoding is [fne_t] when the image of its readback is. *)

From Stdlib Require Import List Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedSpine PCUICAnnotatedCumulTyping PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalInjectivity
  PCUICNormalCaseComplete.
From MetaRocq.SafeChecker Require Import PCUICFixArgumentRelevance.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require IL ILRed ILMachine ILDecode ILLazyMachine ILLazyDecode ILLazyInv ILStepCalc.
From MetaRocq.Lazy Require EngineSpec LazyFront LazyReadback LazyReadbackFacts LazyReadbackWhnf LazyReadbackTrans.
From MetaRocq.Lazy Require Import TemplateRed OriginSyntactic OriginReady OriginTyped Normalization ValueRep
  Red1aMeta ValueCofix.
From MetaRocq.Lazy Require ValueWhnf VGWhnf Red1aSpine.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** ** 1. Frozen erased terms *)

Section FneT.
Context (decls : Ast.Env.global_declarations) (Γ : Ast.Env.context).

Inductive fne_t : Ast.term -> Type :=
| fn_rel i :
    option_map TemplateBasicAst.decl_body (nth_error Γ i) = Some None -> fne_t (Ast.tRel i)
| fn_const c u cb :
    tred_constant decls c = Some cb -> cb.(Ast.Env.cst_body) = None -> fne_t (Ast.tConst c u)
| fn_app f args :
    fne_t f -> tred_isFix f = false -> args <> [] -> fne_t (Ast.tApp f args)
| fn_case ci p c brs md id :
    tred_inductive decls ci.(ci_ind) = Some (md, id) -> id.(Ast.Env.ind_relevance) = Relevant ->
    fne_t c -> fne_t (Ast.tCase ci p c brs)
| fn_case_irrel ci p c brs md id :
    tred_inductive decls ci.(ci_ind) = Some (md, id) -> id.(Ast.Env.ind_relevance) = Irrelevant ->
    fne_t (Ast.tCase ci p c brs)
| fn_proj p c :
    fne_t c -> fne_t (Ast.tProj p c)
| fn_fix_undef mfix idx :
    tred_unfold false mfix idx = None -> fne_t (Ast.tFix mfix idx)
| fn_fix_short mfix idx args narg fn :
    tred_unfold false mfix idx = Some (narg, fn) -> nth_error args narg = None ->
    fne_t (Ast.mkApps (Ast.tFix mfix idx) args)
| fn_fix_stuck mfix idx args narg fn a :
    tred_unfold false mfix idx = Some (narg, fn) -> nth_error args narg = Some a ->
    tred_fix_relevance mfix idx = Some Relevant -> fne_t a ->
    fne_t (Ast.mkApps (Ast.tFix mfix idx) args)
| fn_fix_irrel mfix idx args narg fn a :
    tred_unfold false mfix idx = Some (narg, fn) -> nth_error args narg = Some a ->
    tred_fix_relevance mfix idx <> Some Relevant ->
    fne_t (Ast.mkApps (Ast.tFix mfix idx) args).

Lemma fne_whne t : fne_t t -> whne_t decls Γ t.
Proof.
  induction 1.
  - exact (wt_rel _ _ _ e).
  - exact (wt_const _ _ _ _ _ e e0).
  - exact (wt_app _ _ _ _ IHX e n).
  - exact (wt_case _ _ _ _ _ _ _ _ e e0 IHX).
  - exact (wt_case_irrel _ _ _ _ _ _ _ _ e e0).
  - exact (wt_proj _ _ _ _ IHX).
  - exact (wt_fix_undef _ _ _ _ e).
  - exact (wt_fix_short _ _ _ _ _ _ _ e e0).
  - exact (wt_fix_stuck _ _ _ _ _ _ _ _ e e0 IHX).
  - exact (wt_fix_irrel _ _ _ _ _ _ _ _ e e0 n).
Qed.

Lemma tgo_none_short l k : nth_error l k = None -> tgo decls l k = None.
Proof.
  induction l as [|a l IH] in k |- *; intros E; [reflexivity|]. destruct k as [|k]; [discriminate|].
  cbn. rewrite (IH k E). reflexivity.
Qed.

Lemma tgo_none_nth l k a : nth_error l k = Some a -> tcredex decls a = None -> tgo decls l k = None.
Proof.
  induction l as [|b l IH] in k |- *; intros E Ha; [destruct k; discriminate|]. destruct k as [|k].
  - cbn in E. injection E as <-. cbn. rewrite Ha. reflexivity.
  - cbn. rewrite (IH k E Ha). reflexivity.
Qed.

Lemma fne_cofix m i : fne_t (Ast.tCoFix m i) -> False.
Proof.
  intros h. remember (Ast.tCoFix m i) as x eqn:Ex. destruct h; try discriminate; destruct args; discriminate.
Qed.

Lemma fne_not_cofix_unf c : fne_t c -> tcofix_unf c = None.
Proof.
  intros H. destruct H; try reflexivity.
  all: try (destruct args; reflexivity).
  destruct f; try reflexivity. exfalso. exact (fne_cofix _ _ H).
Qed.

(** A frozen erased term has no projected cofixpoint at the bottom. *)
Theorem fne_tcredex t : fne_t t -> tcredex decls t = None.
Proof.
  induction 1.
  - reflexivity.
  - reflexivity.
  - cbn. destruct f; try (rewrite IHX; reflexivity). discriminate.
  - cbn. destruct (LazyFront.case_view decls ci p brs); [rewrite IHX; reflexivity|reflexivity].
  - cbn. unfold LazyFront.case_view, LazyFront.lz_inductive. rewrite e, e0. reflexivity.
  - cbn. rewrite (fne_not_cofix_unf _ X), IHX. reflexivity.
  - reflexivity.
  - destruct args as [|a args]; [reflexivity|]. cbn [Ast.mkApps]. rewrite tcredex_app_fix.
    destruct (fix_rel_t mfix idx) eqn:Er; [|reflexivity].
    unfold tred_unfold in e. destruct (nth_error mfix idx) as [d|]; [|reflexivity]. injection e as <- _.
    rewrite (tgo_none_short (a :: args) _ e0). reflexivity.
  - destruct args as [|b args]; [destruct narg; discriminate|]. cbn [Ast.mkApps]. rewrite tcredex_app_fix.
    destruct (fix_rel_t mfix idx) eqn:Er; [|reflexivity].
    unfold tred_unfold in e. destruct (nth_error mfix idx) as [d|]; [|reflexivity]. injection e as <- _.
    rewrite (tgo_none_nth (b :: args) _ a e0 IHX). reflexivity.
  - destruct args as [|b args]; [destruct narg; discriminate|]. cbn [Ast.mkApps]. rewrite tcredex_app_fix.
    unfold fix_rel_t. destruct (tred_fix_relevance mfix idx) as [[]|]; try reflexivity. contradiction.
Qed.

End FneT.

(** ** 2. Frozen typed terms and frozen erasures *)

Section Typed.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  {decls : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some decls).

Lemma fne_t_app_inv {Γt g l} : fne_t decls Γt (Ast.tApp g l) ->
  (fne_t decls Γt g × (tred_isFix g = false) × (l <> [])) + (∑ m i, (g = Ast.tFix m i) × (l <> [])).
Proof.
  intros h. remember (Ast.tApp g l) as x eqn:ex. destruct h; try discriminate ex.
  - injection ex as -> ->. left. split; [exact h|]. split; assumption.
  - destruct args as [|a args]; [discriminate|]. cbn in ex. injection ex as <- <-. right. eexists _, _. split; [reflexivity|discriminate].
  - destruct args as [|b args]; [discriminate|]. cbn in ex. injection ex as <- <-. right. eexists _, _. split; [reflexivity|discriminate].
  - destruct args as [|b args]; [discriminate|]. cbn in ex. injection ex as <- <-. right. eexists _, _. split; [reflexivity|discriminate].
Qed.

Lemma fix_arg_relevance {Γ mfix idx args T narg fn a} :
  typing Σ Γ (mkApps (tFix mfix idx) args) T -> unfold_fix mfix idx = Some (narg, fn) ->
  nth_error args narg = Some a ->
  tred_fix_relevance (map tred_erased_def mfix) idx = Some (relevance_of_sort a.(aa_sdom)).
Proof.
  intros h e e0. pose proof e as unf'. unfold unfold_fix in unf'.
  destruct (nth_error mfix idx) as [d|] eqn:declared; [|discriminate].
  injection unf' as en _. subst narg.
  destruct (spine_argument_typing h e0) as [ha hdom].
  destruct (fix_argument_binder wfΣ hInj h declared e0 ha hdom) as [na [binder rel]].
  rewrite tred_fix_relevance_trans, declared, binder. cbn. rewrite rel. reflexivity.
Qed.

Theorem frozen_erase Γ u A :
  typing Σ Γ u A -> Red1aSpine.frozen (Σ := Σ) Γ u -> fne_t decls (trans_local Γ) (trans u).
Proof.
  intros h [ne co]. induction ne in A, h, co |- *.
  - (* rel *) apply fn_rel. unfold trans_local. rewrite nth_error_map.
    destruct (nth_error Γ i) as [d|]; cbn in e |- *; [|discriminate]. injection e as e. rewrite e. reflexivity.
  - (* const *) eapply fn_const; [exact (constant_tred wfΣ translated d)|]. cbn. rewrite e. reflexivity.
  - (* app *)
    pose proof (IHne _ (annotated_app_head h) (fun c => co (ValueWhnf.vch_app _ _ _ _ _ _ _ _ _ c))) as hf.
    cbn [trans].
    destruct (trans f) eqn:ef; cbn [Ast.mkApps];
      try (apply fn_app; [exact hf|rewrite <- ef; exact (isFixApp_trans_isFix e)|discriminate]).
    destruct (fne_t_app_inv hf) as [(hg & nfx & nl)|(m & i & -> & nl)].
    + apply fn_app; [exact hg|exact nfx|]. destruct args; [contradiction|discriminate].
    + exfalso. exact (isFixApp_trans_fix e nl ef).
  - (* case *)
    destruct (inductive_tred wfΣ translated d) as [md [id [found rel]]].
    cbn [trans]. eapply fn_case; [exact found|congruence|].
    exact (IHne _ (typing_case_scrutinee h) (fun c0 => co (ValueWhnf.vch_case _ _ _ _ _ _ _ _ d e c0))).
  - (* irrelevant case *)
    destruct (inductive_tred wfΣ translated d) as [md [id [found rel]]].
    cbn [trans]. eapply fn_case_irrel; [exact found|congruence].
  - (* projection *)
    destruct (inversion_tProj (wfΣ := wfΣ) h) as [md [id [cd [pd [_ [_ [hc _]]]]]]].
    cbn [trans]. apply fn_proj. exact (IHne _ hc (fun c0 => co (ValueWhnf.vch_proj _ _ _ _ _ _ _ c0))).
  - (* projection of a cofixpoint *)
    exfalso. exact (co (ValueWhnf.vch_proj_cofix _ _ _ _ _ _ _ _ _)).
  - (* undefined fixpoint *)
    rewrite tred_trans_fix. apply fn_fix_undef. rewrite tred_trans_unfold_fix, e. reflexivity.
  - (* short *)
    rewrite trans_fix_app. rewrite nth_error_map in e0.
    destruct (nth_error args narg) as [x|] eqn:sel; cbn in e0; [discriminate|].
    apply (fn_fix_short _ _ _ _ _ narg (trans fn)); [rewrite tred_trans_unfold_fix, e; reflexivity|].
    rewrite nth_error_map, sel. reflexivity.
  - (* stuck *)
    rewrite trans_fix_app. rewrite nth_error_map in e0.
    destruct (nth_error args narg) as [x|] eqn:sel; cbn in e0; [|discriminate]. injection e0 as <-.
    pose proof (fix_arg_relevance h e sel) as Er.
    destruct (Red1aSpine.rel_cases x.(aa_sdom)) as [R|R].
    + apply (fn_fix_stuck _ _ _ _ _ narg (trans fn) (trans (aa_arg x))).
      * rewrite tred_trans_unfold_fix, e. reflexivity.
      * rewrite nth_error_map, sel. reflexivity.
      * rewrite Er, R. reflexivity.
      * exact (IHne _ (spine_argument_typing h sel).1 (fun c0 => co (ValueWhnf.vch_fix _ _ _ _ _ _ _ _ e sel R c0))).
    + apply (fn_fix_irrel _ _ _ _ _ narg (trans fn) (trans (aa_arg x))).
      * rewrite tred_trans_unfold_fix, e. reflexivity.
      * rewrite nth_error_map, sel. reflexivity.
      * rewrite Er, R. discriminate.
  - (* irrelevant fixpoint *)
    rewrite trans_fix_app. apply (fn_fix_irrel _ _ _ _ _ narg (trans fn) (trans (aa_arg a))).
    + rewrite tred_trans_unfold_fix, e. reflexivity.
    + rewrite nth_error_map, e0. reflexivity.
    + rewrite (fix_arg_relevance h e e0). match goal with H : relevance_of_sort _ = Irrelevant |- _ => rewrite H end.
      discriminate.
Qed.

Theorem frozen_origin Γ u A :
  typing Σ Γ u A -> fne_t decls (trans_local Γ) (trans u) -> Red1aSpine.frozen (Σ := Σ) Γ u.
Proof.
  intros h fz. split.
  - exact (whne_s_origin wfΣ hInj translated Γ u A h (fne_whne _ _ _ fz)).
  - intros ch. exact (ValueWhnf.cofix_head_fires wfΣ hInj translated Γ u A h ch (fne_tcredex _ _ _ fz)).
Qed.

End Typed.

(** ** 3. Decoding versus readback of a forced value *)

Section Tdec.
Import IL ILRed ILDecode ILLazyMachine ILLazyDecode ILLazyInv.
Variables (tb : LazyFront.tables) (F : flags) (mr : ILMachine.mreadings) (glob : nat -> il)
  (decls : Ast.Env.global_declarations) (Γt : Ast.Env.context).
Hypotheses (Hb : f_beta F = true) (Hz : f_zeta F = true) (Hfx : f_fix F = true).

Local Notation img := (LazyReadback.il_to_tterm tb 0).
Local Notation fne := (fne_t decls Γt).

Fixpoint thead (t : Ast.term) : Ast.term := match t with Ast.tApp f _ => thead f | _ => t end.

Lemma thead_mkApps h l : thead (Ast.mkApps h l) = thead h.
Proof. destruct l; [reflexivity|]. destruct h; reflexivity. Qed.

Lemma fne_thead x : fne x ->
  match thead x with Ast.tRel _ | Ast.tConst _ _ | Ast.tCase _ _ _ _ | Ast.tProj _ _ | Ast.tFix _ _ => True | _ => False end.
Proof. induction 1; cbn; rewrite ?thead_mkApps; cbn; auto. Qed.

Ltac badhead H := let Hh := fresh in pose proof (fne_thead _ H) as Hh;
  cbn [img LazyReadback.il_to_tterm] in Hh; rewrite ?thead_mkApps in Hh; cbn in Hh; contradiction.

Lemma tmkApps_cons h a l : Ast.isApp h = false -> Ast.mkApps h (a :: l) = Ast.tApp h (a :: l).
Proof. intros H. destruct h; try reflexivity. discriminate. Qed.

Lemma fne_mkApps_inv h l : fne (Ast.mkApps h l) -> Ast.isApp h = false -> tred_isFix h = false -> fne h.
Proof.
  intros H Ha Hf. destruct l as [|a l]; [exact H|]. rewrite tmkApps_cons in H by exact Ha.
  destruct (fne_t_app_inv H) as [(Hh & _ & _)|(m & i & -> & _)]; [exact Hh|discriminate].
Qed.

Lemma fne_mkApps h l : fne h -> Ast.isApp h = false -> tred_isFix h = false -> fne (Ast.mkApps h l).
Proof.
  intros H Ha Hf. destruct l as [|a l]; [exact H|]. rewrite tmkApps_cons by exact Ha.
  apply fn_app; [exact H|exact Hf|discriminate].
Qed.

Lemma tmkApps_fix_inj m i l m' i' l' : Ast.mkApps (Ast.tFix m i) l = Ast.mkApps (Ast.tFix m' i') l' ->
  m = m' /\ i = i' /\ l = l'.
Proof.
  destruct l as [|a l], l' as [|b l']; cbn; intros E; try discriminate.
  - injection E as -> ->. auto.
  - injection E as -> -> <- <-. auto.
Qed.

Lemma fne_fix_inv M i L : L <> [] -> fne (Ast.mkApps (Ast.tFix M i) L) ->
  ∑ narg fn, (tred_unfold false M i = Some (narg, fn)) ×
    ((nth_error L narg = None) +
     (∑ a, (nth_error L narg = Some a) × (tred_fix_relevance M i = Some Relevant) × fne a) +
     (∑ a, (nth_error L narg = Some a) × (tred_fix_relevance M i <> Some Relevant))).
Proof.
  intros HL H. remember (Ast.mkApps (Ast.tFix M i) L) as x eqn:Ex. revert Ex.
  destruct H; intros Ex; try (destruct L; [contradiction|discriminate]).
  - destruct L as [|a L]; [contradiction|]. cbn in Ex. injection Ex as -> ->. discriminate.
  - destruct (tmkApps_fix_inj _ _ _ _ _ _ Ex) as (-> & -> & ->). exists narg, fn. split; [exact e|]. left; left; exact e0.
  - destruct (tmkApps_fix_inj _ _ _ _ _ _ Ex) as (-> & -> & ->). exists narg, fn. split; [exact e|].
    left; right. exists a. auto.
  - destruct (tmkApps_fix_inj _ _ _ _ _ _ Ex) as (-> & -> & ->). exists narg, fn. split; [exact e|].
    right. exists a. auto.
Qed.

Lemma fne_proj_inv p c : fne (Ast.tProj p c) -> fne c.
Proof.
  intros H. remember (Ast.tProj p c) as x eqn:Ex. revert Ex.
  destruct H; intros Ex; try discriminate; try (destruct args; discriminate).
  injection Ex as -> ->. exact H.
Qed.

Lemma fne_case_inv ci p c brs : fne (Ast.tCase ci p c brs) ->
  ∑ md id, (tred_inductive decls ci.(ci_ind) = Some (md, id)) ×
    ((id.(Ast.Env.ind_relevance) = Relevant × fne c) + (id.(Ast.Env.ind_relevance) = Irrelevant)).
Proof.
  intros H. remember (Ast.tCase ci p c brs) as x eqn:Ex. revert Ex.
  destruct H; intros Ex; try discriminate; try (destruct args; discriminate).
  - injection Ex as -> -> -> ->. exists md, id. split; [exact e|left; split; assumption].
  - injection Ex as -> -> -> ->. exists md, id. split; [exact e|right; exact e0].
Qed.

Lemma img_atom_spine g l : (forall meta j, LazyFront.tb_atom_of tb g <> LazyFront.ACofix meta j) ->
  img (mkIApps (Iatom g) l) = Ast.mkApps (LazyReadback.atom_term 0 (LazyFront.tb_atom_of tb g)) (map img l).
Proof.
  intros Hc. rewrite LazyReadbackWhnf.img_spine by (intros ? ? ?; discriminate).
  destruct l as [|a l]; [reflexivity|]. cbn [LazyReadback.atom_head LazyReadback.app_term].
  destruct (LazyFront.tb_atom_of tb g) eqn:E; try reflexivity. exfalso. exact (Hc _ _ eq_refl).
Qed.

Lemma img_cofix_spine g meta j l : LazyFront.tb_atom_of tb g = LazyFront.ACofix meta j ->
  fne (img (mkIApps (Iatom g) l)) -> False.
Proof.
  intros E H. rewrite LazyReadbackWhnf.img_spine in H by (intros ? ? ?; discriminate).
  destruct l as [|a l].
  - cbn in H. rewrite E in H. badhead H.
  - cbn [LazyReadback.atom_head LazyReadback.app_term] in H. rewrite E in H. unfold LazyReadback.cofix_term in H.
    destruct (LazyReadback.cofix_comps _ _ _) as [[m rest]|]; badhead H.
Qed.

Lemma atom_term_nonapp a : Ast.isApp (LazyReadback.atom_term 0 a) = false.
Proof. destruct a; reflexivity. Qed.

Lemma atom_term_nonfix a : tred_isFix (LazyReadback.atom_term 0 a) = false.
Proof. destruct a; reflexivity. Qed.

Lemma img_fix_rel es mfix i d : nth_error mfix i = Some d -> itele_binder (fd_rarg d) (fd_type d) <> None ->
  tred_fix_relevance (LazyReadbackWhnf.img_fix tb 0 (ILStepCalc.fix_dec es mfix)) i =
  option_map binder_relevance (itele_binder (fd_rarg d) (fd_type d)).
Proof.
  intros E Hn. destruct d as [[[na ty] ra] b]. cbn [fd_rarg fd_type] in *. unfold tred_fix_relevance.
  assert (Ed : nth_error (ILStepCalc.fix_dec es mfix) i = Some (na, isubst es 0 (strip ty), ra, isubst es (length mfix) (strip b))).
  { unfold ILStepCalc.fix_dec. rewrite nth_error_map, E. reflexivity. }
  destruct (LazyReadbackWhnf.img_fix_nth tb 0 _ i _ Ed) as (df' & E' & Er & Et). rewrite E'.
  cbn [fd_rarg fd_type] in Er, Et. cbn -[tred_telescope_binder]. rewrite Et.
  destruct (itele_binder ra ty) as [nb|] eqn:Eb; [|contradiction].
  rewrite (itele_binder_dsubst ty ra es 0 nb Eb). reflexivity.
Qed.

Lemma img_fix_unfold es mfix i d : nth_error mfix i = Some d ->
  ∑ fn, tred_unfold false (LazyReadbackWhnf.img_fix tb 0 (ILStepCalc.fix_dec es mfix)) i = Some (fd_rarg d, fn).
Proof.
  intros E. destruct d as [[[na ty] ra] b]. unfold tred_unfold, LazyReadbackWhnf.img_fix, ILStepCalc.fix_dec.
  rewrite !nth_error_map, E. cbn. eexists. reflexivity.
Qed.

Lemma fd_rel_ok_rel d : fd_rel_ok d = true <-> option_map binder_relevance (itele_binder (fd_rarg d) (fd_type d)) = Some Relevant.
Proof.
  unfold fd_rel_ok, rel_ok_binder. destruct (itele_binder _ _) as [na|]; cbn; [|split; discriminate].
  destruct (binder_relevance na); split; congruence.
Qed.

Lemma fix_tele mfix i d : ifix_ok (Ifix mfix i) = true -> nth_error mfix i = Some d ->
  itele_binder (fd_rarg d) (fd_type d) <> None.
Proof.
  intros H E. cbn in H. apply andb_prop in H as [H _]. unfold fix_hdr_ok in H. apply andb_prop in H as [_ H].
  rewrite forallb_forall in H. apply LazyReadbackFacts.itele_ok_binder. exact (H d (nth_error_In _ _ E)).
Qed.

Lemma trbw_clos t rho : LazyReadback.trbw (Tclos t rho) =
  match LazyReadback.trbws rho with Some es => Some (dsubst es 0 t) | None => None end.
Proof. reflexivity. Qed.

(** **The decoding of a forced value is frozen where its readback is.** *)
Theorem tdec_fne : forall w T U, twf F mr glob w -> is_thunk w = false -> tdec w T -> LazyReadback.trbw w = Some U ->
  fne (img U) -> ∥ fne (img T) ∥.
Proof.
  fix IH 1. intros w T U Hw Ht Hd HU Hn.
  destruct w as [t rho|f args skip|mfix rho i|ope th|r np bt prho fs|na vA vB|a args|]; try discriminate Ht.
  - (* closure *) exfalso. inversion Hw as [? ? _ _ _ Hl| | | | | |]; subst.
    destruct t as [| | |na A b| | | | | | | |]; try discriminate Hl.
    rewrite trbw_clos in HU.
    destruct (LazyReadback.trbws rho); [|discriminate]. injection HU as <-. badhead Hn.
  - (* pap *) inversion Hd as [|? ? ? tf ts Hdf Hds| | | | | |]; subst.
    inversion Hw as [|? ? ? Hf Hargs Hpap| | | | |]; subst.
    rewrite LazyReadbackFacts.trbw_pap in HU.
    destruct (LazyReadback.trbws args) as [xs|] eqn:Exs; [|discriminate].
    destruct f as [t rho| |mfix rho i| | | | |]; cbn in Hpap; try contradiction.
    + exfalso. destruct Hpap as (-> & _ & Har).
      destruct (LazyReadback.trbws rho) as [es|]; [|discriminate].
      destruct (Nat.ltb_spec #|args| (tnest_arity t)); [|lia]. injection HU as <-.
      destruct (LazyReadbackFacts.drop_lams_lam #|args| t Har) as (na & A & b & Ed). rewrite Ed in Hn.
      unfold dsubst in Hn. cbn [strip isubst] in Hn. badhead Hn.
    + destruct Hpap as (d & Edf & Hsk). destruct skip.
      * exfalso. destruct Hsk as (_ & _ & _ & (a & Ea & _) & Har).
        destruct (LazyReadback.trbws rho) as [es|] eqn:Ees; [|discriminate]. rewrite Edf in HU.
        assert (Hlt : fd_rarg d < #|args|) by (apply nth_error_Some_length in Ea; exact Ea).
        destruct (Nat.ltb_spec (fd_rarg d) #|args|); [|lia]. destruct (Nat.ltb_spec #|args| (tnest_arity (fd_body d))); [|lia].
        cbn [andb] in HU. injection HU as <-.
        destruct (LazyReadbackFacts.drop_lams_lam #|args| _ Har) as (na & A & b & Ed). rewrite Ed in Hn.
        unfold dsubst in Hn. cbn [strip isubst] in Hn. badhead Hn.
      * inversion Hdf as [| |? ? ? es Hes Hcl Hi| | | | |]; subst.
        rewrite ILStepCalc.dsubst_fix.
        rewrite LazyReadbackWhnf.img_spine_nonatom by first [intros ? ? ?; discriminate | reflexivity].
        destruct (img_fix_unfold es mfix i d Edf) as [fn Hu].
        rewrite LazyReadbackWhnf.img_fix_eq. constructor. apply (fn_fix_short _ _ _ _ _ _ fn Hu).
        apply nth_error_None. rewrite length_map. pose proof (ILLazyDecode.tdecs_length _ _ Hds) as El. lia.
  - (* fixpoint *) inversion Hd as [| |? ? ? es Hes Hcl Hi| | | | |]; subst.
    rewrite ILStepCalc.dsubst_fix, LazyReadbackWhnf.img_fix_eq.
    destruct (nth_error mfix i) as [d|] eqn:Edf; [|apply nth_error_None in Edf; lia].
    destruct (img_fix_unfold es mfix i d Edf) as [fn Hu].
    constructor. exact (fn_fix_short _ _ _ _ [] _ fn Hu ltac:(destruct (fd_rarg d); reflexivity)).
  - (* block *) exfalso. rewrite LazyReadbackFacts.trbw_blk in HU.
    destruct (LazyReadback.trbws prho); [|discriminate]. destruct (LazyReadback.trbws fs); [|discriminate].
    injection HU as <-. rewrite LazyReadbackWhnf.img_spine_nonatom in Hn by first [intros ? ? ?; discriminate | reflexivity].
    cbn [LazyReadback.il_to_tterm] in Hn. destruct (LazyFront.tb_ctor_of tb r) as [[? ?] ?]. badhead Hn.
  - (* product *) exfalso. rewrite LazyReadbackFacts.trbw_prod in HU.
    destruct (LazyReadback.trbw vA); [|discriminate]. destruct (LazyReadback.trbw vB) as [[| | |? ? ?| | | | | | | |]|];
      try discriminate. injection HU as <-. badhead Hn.
  - (* accumulator *) inversion Hd as [| | | | | | |? ? ta ts Hda Hds]; subst.
    inversion Hw as [| | | | | |? ? Ha Hargs]; subst.
    rewrite LazyReadbackFacts.trbw_accu in HU.
    destruct (LazyReadback.trbw_atom a) as [ua|] eqn:Eua; [|discriminate].
    destruct (LazyReadback.trbws args) as [us|] eqn:Eus; [|discriminate]. injection HU as <-.
    pose proof (ILLazyDecode.tdecs_length _ _ Hds) as El1. pose proof (LazyReadbackFacts.trbws_length _ _ Eus) as El2.
    destruct a as [g|r|w|na d0 A b rho|r fp|p w|ci pars pr w brs rho|w].
    + (* atom *) inversion Hda; subst. cbn in Eua. injection Eua as <-.
      destruct (LazyFront.tb_atom_of tb g) eqn:Eg; try (exfalso; exact (img_cofix_spine _ _ _ _ Eg Hn)).
      all: rewrite img_atom_spine by (rewrite Eg; intros ? ? ?; discriminate).
      all: rewrite img_atom_spine in Hn by (rewrite Eg; intros ? ? ?; discriminate).
      all: rewrite Eg in Hn |- *.
      all: constructor; apply fne_mkApps; [exact (fne_mkApps_inv _ _ Hn (atom_term_nonapp _) (atom_term_nonfix _))
                             |apply atom_term_nonapp|apply atom_term_nonfix].
    + (* constructor *) exfalso. inversion Hda; subst. cbn in Eua. injection Eua as <-.
      rewrite LazyReadbackWhnf.img_spine_nonatom in Hn by first [intros ? ? ?; discriminate | reflexivity].
      cbn [LazyReadback.il_to_tterm] in Hn. destruct (LazyFront.tb_ctor_of tb r) as [[? ?] ?]. badhead Hn.
    + (* closure, β off *) exfalso. inversion Ha as [| |? ? Hb' _| | | | |]; subst. congruence.
    + (* let, ζ off *) exfalso. inversion Ha as [| | |? ? ? ? ? Hz' _ _ _| | | |]; subst. congruence.
    + (* blocked fixpoint *)
      inversion Ha as [| | | |r' mfix rho i pre d Hr Hf Hpre Ed Hlpre Hnc| | |]; subst.
      inversion Hda as [| | | |? ? tr tfp Hdr Hdfp| | |]; subst.
      inversion Hdfp as [|? ? ? tf tpre Hdf Hdpre| | | | | |]; subst.
      inversion Hdf as [| |? ? ? es Hes Hcl Hi| | | | |]; subst.
      inversion Hf as [| |? ? ? _ _ Hfx'| | | |]; subst.
      rewrite LazyReadbackFacts.trbw_afix in Eua.
      destruct (LazyReadback.trbw r) as [ur|] eqn:Eur; [|discriminate].
      destruct (LazyReadback.trbw (Tfix mfix rho i)) as [yf|] eqn:Ef; [|discriminate].
      destruct (LazyReadback.trbws pre) as [upre|] eqn:Epre; [|discriminate]. injection Eua as <-.
      rewrite LazyReadbackFacts.trbw_fix in Ef. destruct (LazyReadback.trbws rho) as [es'|] eqn:Ees; [|discriminate].
      injection Ef as <-. rewrite ILStepCalc.dsubst_fix in Hn |- *.
      pose proof (ILLazyDecode.tdecs_length _ _ Hdpre) as El3. pose proof (LazyReadbackFacts.trbws_length _ _ Epre) as El4.
      assert (Hflat : forall Y p0 r0 a0, mkIApps (Iapp (mkIApps Y p0) r0) a0 = mkIApps Y (p0 ++ r0 :: a0)).
      { intros. rewrite <- IL.mkIApps_snoc, <- IL.mkIApps_app, <- app_assoc. reflexivity. }
      rewrite Hflat in Hn |- *.
      rewrite LazyReadbackWhnf.img_spine_nonatom in Hn |- * by first [intros ? ? ?; discriminate | reflexivity].
      rewrite LazyReadbackWhnf.img_fix_eq in Hn |- *.
      assert (Hne : map img (upre ++ ur :: us) <> []) by (destruct upre; discriminate).
      destruct (fne_fix_inv _ _ _ Hne Hn)
        as (narg & fn & Hu & Hc).
      destruct (img_fix_unfold es' mfix i d Ed) as [fn' Hu']. rewrite Hu' in Hu. injection Hu as <- _.
      destruct (img_fix_unfold es mfix i d Ed) as [fnT HuT].
      assert (HnU : nth_error (map img (upre ++ ur :: us)) (fd_rarg d) = Some (img ur)).
      { rewrite map_app, nth_error_app2 by (rewrite length_map; lia). rewrite length_map.
        replace (fd_rarg d - #|upre|) with 0 by lia. reflexivity. }
      assert (HnT : nth_error (map img (tpre ++ tr :: ts)) (fd_rarg d) = Some (img tr)).
      { rewrite map_app, nth_error_app2 by (rewrite length_map; lia). rewrite length_map.
        replace (fd_rarg d - #|tpre|) with 0 by lia. reflexivity. }
      pose proof (fix_tele mfix i d Hfx' Ed) as Htele.
      rewrite (img_fix_rel es' mfix i d Ed Htele) in Hc.
      destruct Hc as [[Hc|(a0 & Ha0 & Hrel & Hfa)]|(a0 & Ha0 & Hrel)].
      * rewrite HnU in Hc. discriminate.
      * rewrite HnU in Ha0. injection Ha0 as <-.
        assert (Hok : fd_rel_ok d = true) by (apply fd_rel_ok_rel; exact Hrel).
        destruct (Hnc Hfx Hok) as [_ Hnt]. destruct (IH r tr ur Hr Hnt Hdr Eur Hfa) as [Hfr]. constructor.
        apply (fn_fix_stuck _ _ _ _ _ _ fnT (img tr) HuT HnT); [rewrite (img_fix_rel es mfix i d Ed Htele); exact Hrel|].
        exact Hfr.
      * constructor. apply (fn_fix_irrel _ _ _ _ _ _ fnT (img tr) HuT HnT). rewrite (img_fix_rel es mfix i d Ed Htele). exact Hrel.
    + (* projection *)
      inversion Ha as [| | | | |? ? Hw0 Ht0 _| |]; subst.
      inversion Hda as [| | | | |? ? tw Hdw| |]; subst.
      cbn in Eua. destruct (LazyReadback.trbw w) as [uw|] eqn:Euw; [|discriminate]. injection Eua as <-.
      rewrite LazyReadbackWhnf.img_spine_nonatom in Hn |- * by first [intros ? ? ?; discriminate | reflexivity].
      cbn [LazyReadback.il_to_tterm] in Hn |- *.
      pose proof (fne_proj_inv _ _ (fne_mkApps_inv _ _ Hn eq_refl eq_refl)) as Hc.
      destruct (IH w tw uw Hw0 Ht0 Hdw Euw Hc) as [Hc']. constructor.
      apply fne_mkApps; [|reflexivity|reflexivity]. apply fn_proj. exact Hc'.
    + (* match *)
      inversion Ha as [| | | | | |? ? ? ? ? ? Hw0 Ht0 _ _ _ _|]; subst.
      inversion Hda as [| | | | | |? ? ? ? ? ? tw es Hdw Hes _|]; subst.
      rewrite LazyReadbackFacts.trbw_aswitch in Eua.
      destruct (LazyReadback.trbw w) as [uw|] eqn:Euw; [|discriminate].
      destruct (LazyReadback.trbws rho) as [es'|]; [|discriminate]. injection Eua as <-.
      unfold switch_term in Hn |- *.
      rewrite LazyReadbackWhnf.img_spine_nonatom in Hn |- * by first [intros ? ? ?; discriminate | reflexivity].
      destruct (LazyReadbackWhnf.img_case_shape tb ci (map (dsubst es' 0) pars) (dsubst es' #|ci_pnames ci| pr) uw
        (dbrs es' brs)) as (ci1 & p1 & brs1 & E1 & Ec1).
      destruct (LazyReadbackWhnf.img_case_shape tb ci (map (dsubst es 0) pars) (dsubst es #|ci_pnames ci| pr) tw
        (dbrs es brs)) as (ci2 & p2 & brs2 & E2 & Ec2).
      rewrite E1 in Hn. rewrite E2.
      pose proof (fne_mkApps_inv _ _ Hn eq_refl eq_refl) as Hp.
      destruct (fne_case_inv _ _ _ _ Hp) as (md & id & Hi & [[Hr Hc]|Hr]).
      * destruct (IH w tw uw Hw0 Ht0 Hdw Euw Hc) as [Hc']. constructor.
        apply fne_mkApps; [|reflexivity|reflexivity].
        apply (fn_case _ _ _ _ _ _ md id); [rewrite Ec2, <- Ec1; exact Hi|exact Hr|exact Hc'].
      * constructor. apply fne_mkApps; [|reflexivity|reflexivity].
        apply (fn_case_irrel _ _ _ _ _ _ md id); [rewrite Ec2, <- Ec1; exact Hi|exact Hr].
    + (* applied product *) exfalso. inversion Ha as [| | | | | | |? ? ? Hp]; subst.
      assert (E : LazyReadback.trbw_atom (TAapp (Tprod na vA vB)) = LazyReadback.trbw (Tprod na vA vB)) by reflexivity.
      rewrite E, LazyReadbackFacts.trbw_prod in Eua.
      destruct (LazyReadback.trbw vA); [|discriminate]. destruct (LazyReadback.trbw vB) as [[| | |? ? ?| | | | | | | |]|];
        try discriminate. injection Eua as <-.
      rewrite LazyReadbackWhnf.img_spine_nonatom in Hn by first [intros ? ? ?; discriminate | reflexivity]. badhead Hn.
  - exfalso. inversion Hw.
Qed.

End Tdec.

(** ** 4. Bridge: [VGWhnf]'s cofixpoint head is [ValueWhnf]'s

    [Red1aSpine.frozen] is stated with [ValueWhnf.vcofix_head]; the generic
    engine's [whnf] excludes [VGWhnf.vcofix_head] (the same inductive,
    copied).  The two are interderivable. *)

Section Bridge.
Context {cf : checker_flags} {Σ : global_env_ext} (Γ : context).

Lemma vcofix_head_to_old t : VGWhnf.vcofix_head Σ Γ t -> ValueWhnf.vcofix_head Σ Γ t.
Proof.
  induction 1; [eapply ValueWhnf.vch_proj_cofix|eapply ValueWhnf.vch_app|eapply ValueWhnf.vch_case
    |eapply ValueWhnf.vch_proj|eapply ValueWhnf.vch_fix]; eauto.
Qed.

Lemma vcofix_head_of_old t : ValueWhnf.vcofix_head Σ Γ t -> VGWhnf.vcofix_head Σ Γ t.
Proof.
  induction 1; [eapply VGWhnf.vch_proj_cofix|eapply VGWhnf.vch_app|eapply VGWhnf.vch_case
    |eapply VGWhnf.vch_proj|eapply VGWhnf.vch_fix]; eauto.
Qed.

Lemma frozen_of_vg t : EngineSpec.whne_s Σ Γ t -> (VGWhnf.vcofix_head Σ Γ t -> False) ->
  Red1aSpine.frozen (Σ := Σ) Γ t.
Proof. intros Hne Hco. split; [exact Hne|]. intros c. exact (Hco (vcofix_head_of_old _ c)). Qed.

Lemma frozen_vg_nco t : Red1aSpine.frozen (Σ := Σ) Γ t -> VGWhnf.vcofix_head Σ Γ t -> False.
Proof. intros [_ Hco] c. exact (Hco (vcofix_head_to_old _ c)). Qed.

End Bridge.
