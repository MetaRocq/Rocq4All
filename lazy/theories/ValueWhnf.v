(* Distributed under the terms of the MIT license. *)
(** * ValueWhnf.v — the instance's [whnf].  It is the forcing: the
    cofixpoint step of G12 (v6.4) is gone with the cofixpoints (W-PLAN
    §14): the front declines a [tCoFix] ([Lbad]), so a held value never
    reads back to a cofixpoint head ([cofix_head_bad], [held_nocofix]).
    [vcofix_head] stays: it is the spec's [cofix_head], constructor for
    constructor, excluded from the answer. *)

From Stdlib Require Import List Arith Lia Relations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedSpine PCUICAnnotatedCumulTyping PCUICAlphaAdmissible PCUICClosedTyp PCUICGlobalEnv.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalInjectivity PCUICNormalCaseComplete.
From MetaRocq.SafeChecker Require Import PCUICFixArgumentRelevance.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require IL ILRed ILMachine ILDecode ILLazyMachine ILLazyDecode ILLazyInv ILLazySound ILLazyMono.
From IL2 Require Thunk.
From MetaRocq.Lazy Require EngineSpec LazyFront LazyFrontOk LazyReflect LazyReadback LazyReadbackFacts LazyReadbackTrans
  LazyFrontFacts LazyFrontEnv LazyFrontTotal LazyEngineProofs LazyEngine ValueDepth.
From MetaRocq.Lazy Require Import TemplateRed OriginSyntactic OriginReady OriginTyped Normalization ValueRep ValueOrigin
  Red1aMeta ValueInstance ValueOps.
From MetaRocq.Lazy Require ValueView.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** ** A. [cofix_head] has a bad leaf *)

(** The spec's [cofix_head] (v6.7: the case rule on a relevant inductive). *)
Inductive vcofix_head {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (Γ : context) : term -> Type :=
| vch_proj_cofix p u pars s mfix idx args :
    vcofix_head Σ Γ (tProj p u pars s (mkApps (tCoFix mfix idx) args))
| vch_app na sA sB A B f a : vcofix_head Σ Γ f -> vcofix_head Σ Γ (tApp na sA sB A B f a)
| vch_case ci p c brs mdecl idecl :
    declared_inductive Σ ci.(ci_ind) mdecl idecl -> idecl.(ind_relevance) = Relevant ->
    vcofix_head Σ Γ c -> vcofix_head Σ Γ (tCase ci p c brs)
| vch_proj p u pars s c : vcofix_head Σ Γ c -> vcofix_head Σ Γ (tProj p u pars s c)
| vch_fix mfix idx args narg fn arg :
    unfold_fix mfix idx = Some (narg, fn) -> nth_error args narg = Some arg ->
    isSortRel arg.(aa_sdom) Relevant ->
    vcofix_head Σ Γ arg.(aa_arg) -> vcofix_head Σ Γ (mkApps (tFix mfix idx) args).

Section Bad.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} (lvl : nat) (decls : Ast.Env.global_declarations).

Lemma lv_proj_at d p c :
  LazyFront.leaves_at lvl decls d (Ast.tProj p c) = LazyFront.Lproj p :: LazyFront.Lind p.(proj_ind) false :: LazyFront.leaves_at lvl decls d c.
Proof. destruct lvl; reflexivity. Qed.

Lemma lv_cofix_at d mfix i : LazyFront.leaves_at lvl decls d (Ast.tCoFix mfix i) = [LazyFront.Lbad].
Proof. destruct lvl; reflexivity. Qed.

(** A cofixpoint head is out of the engines' fragment (W-PLAN §14): the
    front's leaves of its erasure contain [Lbad]. *)
Theorem cofix_head_bad Γ u : vcofix_head Σ Γ u -> forall d, In LazyFront.Lbad (LazyFront.leaves_at lvl decls d (trans u)).
Proof.
  intros ch k. revert k. induction ch; intros k.
  - cbn [trans]. rewrite trans_mkApps, tred_trans_cofix, lv_proj_at, LazyReflect.lv_mkApps, lv_cofix_at.
    right; right; left; reflexivity.
  - cbn [trans]. rewrite LazyReflect.lv_mkApps. apply in_or_app; left. apply IHch.
  - cbn [trans]. rewrite LazyFrontIx.lv_case_eq. right; right.
    do 3 (apply in_or_app; right). apply in_or_app; left. apply IHch.
  - cbn [trans]. rewrite lv_proj_at. right; right. apply IHch.
  - rewrite trans_fix_app, LazyReflect.lv_mkApps. apply in_or_app; right.
    apply in_concat. exists (LazyFront.leaves_at lvl decls k (trans arg.(aa_arg))). split; [|apply IHch].
    apply in_map. apply in_map_iff. exists arg. split; [reflexivity|exact (nth_error_In _ _ e0)].
Qed.

End Bad.

Import ILLazyMachine.

(** ** B. [vwhnfc] is the forcing *)

Definition vwhnfc (n : nat) (P : vprog) (v : tvalue) : option tvalue := vwhnf' n P v.

(** ** C. The forcing holds, with no cofixpoint head *)

Section Holds.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).
Local Abbreviation holds := (vholds Σ declarations).
Local Abbreviation lvl := (LazyFront.front_level declarations).

(** The loaded leaves exclude [Lbad]. *)
Lemma tables_nobad P Γ : vctx_ok declarations P Γ -> wf_local Σ Γ -> forall l, vL P #|Γ| l -> l <> LazyFront.Lbad.
Proof.
  intros Hc wΓ. destruct (inst_at HS P Γ Hc wΓ) as [FO _].
  pose proof (ValueView.L_inv P Γ FO) as Hinv. intros l Hl ->. exact (Hinv _ Hl).
Qed.

Lemma held_nocofix P Γ u : vctx_ok declarations P Γ -> wf_local Σ Γ ->
  Forall (vL P #|Γ|) (LazyFront.leaves_at lvl declarations 0 (trans u)) -> vcofix_head Σ Γ u -> False.
Proof.
  intros Hc wΓ HL ch. exact (tables_nobad P Γ Hc wΓ _ (proj1 (Forall_forall _ _) HL _ (cofix_head_bad lvl declarations Γ u ch 0)) eq_refl).
Qed.


Local Abbreviation canon P Γ t := (canon (decls := declarations) (vtbd P #|Γ|) (trans t)).

(** A held value's readback is the code of the held term itself (W3c-2: the
    held term is the derivation's readback [rb h], [ValueTypedReadback.trbw_rb]). *)
Lemma held_readback P Γ w u A : typing Σ Γ u A -> holds P Γ w u ->
  ∥ ∑ u0 x, (LazyReadback.trbw w = Some x) × (x = canon P Γ u0) × holds P Γ w u0 ×
     cumulSpec0 typing Σ Γ Conv u u0 A × typing Σ Γ u0 A ×
     Forall (vL P #|Γ|) (LazyFront.leaves_at lvl declarations 0 (trans u0)) ∥.
Proof.
  intros hu Hh. pose proof HS as (wfΣ & hInj & translated).
  pose proof Hh as (Hc & Hw & [(r & B & h & Eu)] & _). pose proof Hc as (Ed & _).
  pose proof (ILLazyInv.ktwf_rel _ _ _ _ _ _ (ILRed.ired_nb_ired _ _ _) _ Hw) as Hwp.
  destruct (ValueTypedReadback.trbw_rb wfΣ hInj _ _ _ _ _ h Hwp) as [(Hx & _ & _ & HLu)].
  rewrite Eu in Hx, HLu. rewrite Ed in Hx, HLu. unfold ValueTyped.tsd in Hx.
  constructor. exists u, (canon P Γ u). split; [exact Hx|]. split; [reflexivity|]. split; [exact Hh|].
  split; [exact (cumul_Refl typing Σ _ Conv _ _ hu)|]. split; [exact hu|exact HLu].
Qed.

Lemma env_ok_at P Γ : vctx_ok declarations P Γ -> wf_local Σ Γ -> LazyFrontEnv.env_ok declarations.
Proof.
  intros (Ed & Er & Γ0 & Δ & -> & Ec & _) wΓ. pose proof HS as (wfΣ & _ & translated).
  exact (f_HE wfΣ translated Γ0 (wf_local_app_l _ _ _ wΓ)).
Qed.

Lemma typed_frag P Γ u A : vctx_ok declarations P Γ -> typing Σ Γ u A ->
  LazyReflect.rfrag declarations (trans u) = true /\ LazyFront.fixok_at lvl declarations (trans u) = true.
Proof.
  intros Hc hu. pose proof HS as (wfΣ & _ & translated).
  pose proof (pfrag_of' wfΣ translated hu) as pf. split; [exact (LazyFrontOk.pfrag_rfrag _ _ pf)|].
  exact ((LazyFrontEnv.syn_fixok _ (env_ok_at P Γ Hc (typing_wf_local hu)) lvl (trans u)
    (LazyFrontOk.pfrag_tsyn _ _ pf) (LazyFrontEnv.below_top declarations (trans u)))).
Qed.


(** A held forced value: the held term exposes its head ([whnf_s], no
    projected cofixpoint at the bottom). *)
Lemma held_exit P Γ w u A : typing Σ Γ u A -> holds P Γ w u -> ILLazyInv.is_thunk w = false ->
  ∥ ∑ u0, holds P Γ w u0 × cumulSpec0 typing Σ Γ Conv u u0 A ×
     (EngineSpec.whnf_s Σ Γ u0 × (vcofix_head Σ Γ u0 -> False)) ∥.
Proof.
  intros hu Hh Hnt. pose proof HS as (wfΣ & hInj & translated).
  destruct (held_readback P Γ w u A hu Hh) as [(u0 & x & Hx & -> & Hh0 & c & hu0 & HL0)].
  pose proof (holds_ctx (Σ := Σ) (declarations := declarations) P Γ w u Hh) as Hc. destruct (inst_at HS P Γ Hc (typing_wf_local hu)) as [FO Emr].
  destruct (holds_unpack HS Hh0) as (_ & Hw & _).
  destruct (canon_whnf wfΣ hInj translated Γ _ _ _ _ _ _ _ FO Emr hu0 HL0 Hw Hnt Hx) as [Hnf].
  constructor. exists u0. split; [exact Hh0|]. split; [exact c|]. split; [exact Hnf|].
  exact (held_nocofix P Γ u0 Hc (typing_wf_local hu) HL0).
Qed.

(** The strict code of a typed term is scoped. *)
Lemma canon_scoped P Γ u A : vctx_ok declarations P Γ -> typing Σ Γ u A ->
  Forall (vL P #|Γ|) (LazyFront.leaves_at lvl declarations 0 (trans u)) ->
  IL.iclosed 0 (canon P Γ u) = true /\ IL.ifix_ok (canon P Γ u) = true.
Proof.
  intros Hc hu HL. pose proof (tables_nobad P Γ Hc (typing_wf_local hu)) as HB.
  destruct (typed_frag P Γ u A Hc hu) as [_ Hf].
  refine (let H := LazyFrontTotal.code_ok declarations (vtbd P #|Γ|) (fun _ => True) lvl LazyFront.strict_policy (trans u) 0 _ Hf in
          conj (proj1 H) (proj1 (proj2 H))).
  apply Forall_forall. intros l Hl. pose proof (proj1 (Forall_forall _ _) HL l Hl) as Hl'.
  destruct l; cbn; auto.
Qed.

Lemma held_typed P Γ v t : holds P Γ v t -> ∥ ∑ B, typing Σ Γ t B ∥.
Proof.
  intros Hh. pose proof HS as (wfΣ & hInj & _).
  destruct Hh as [_ [Hw [Hr _]]]. destruct (vwit_typed wfΣ hInj Hw Hr) as [(r & B & _ & ht & _)]. constructor. exists B. exact ht.
Qed.

Lemma held_twf P Γ v t : holds P Γ v t ->
  ILLazyInv.twf (LazyFront.lp_F (vp_P P)) (ILRed.f_delta (LazyFront.lp_F (vp_P P))) (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P)) v.
Proof. intros [_ [Hw _]]. exact (ILLazyInv.ktwf_rel _ _ _ _ _ _ (ILRed.ired_nb_ired _ _ _) _ Hw). Qed.

(** **VL1 for the instance's [whnf].** *)
Theorem whnfc_holds : forall n P Γ t A v v',
  typing Σ Γ t A -> holds P Γ v t -> vwhnfc n P v = Some v' ->
  ILLazyInv.is_thunk v' = false /\
  ∥ ∑ u, holds P Γ v' u × cumulSpec0 typing Σ Γ Conv t u A ×
      (EngineSpec.whnf_s Σ Γ u × (vcofix_head Σ Γ u -> False)) ∥.
Proof.
  intros n P Γ t A v v' ht Hh E. unfold vwhnfc in E. pose proof HS as (wfΣ & hInj & _).
  destruct (whnf_holds HS n P Γ t A v v' ht Hh E) as [(u & Hh1 & c & _)].
  pose proof (ValueView.whnf_fixed_not_thunk (whnf_idem P Γ t n v v' Hh E)) as Hnt.
  split; [exact Hnt|].
  pose proof (snd (cumul_typing wfΣ _ _ _ _ _ c)) as hu.
  pose proof (wf_local_closed_context (typing_wf_local ht)) as cl.
  destruct (held_exit P Γ v' u A hu Hh1 Hnt) as [(u0 & Hh0 & c0 & hx)].
  constructor. exists u0. split; [exact Hh0|]. split; [exact (cumul_Trans typing Σ Γ Conv _ _ _ A cl c c0)|exact hx].
Qed.

Theorem whnfc_idem : forall P Γ t n v v', holds P Γ v t -> vwhnfc n P v = Some v' -> vwhnfc n P v' = Some v'.
Proof. intros P Γ t n v v' Hh E. exact (whnf_idem P Γ t n v v' Hh E). Qed.

End Holds.

(** Fuel: the forcing does not read [n]. *)
Theorem whnfc_mono_eq n n' P v v' : n <= n' -> vwhnfc n P v = Some v' -> vwhnfc n' P v = Some v'.
Proof. intros _ E. exact E. Qed.

(** v6.10's [whnf_fix]: a fixed point at one fuel is the answer at every
    fuel that answers. *)
Theorem whnfc_fix : forall n m P v v', vwhnfc m P v = Some v -> vwhnfc n P v = Some v' -> v' = v.
Proof.
  intros n m P v v' Em En. destruct (Nat.le_ge_cases m n) as [H|H].
  - rewrite (whnfc_mono_eq m n P v v H Em) in En. congruence.
  - rewrite (whnfc_mono_eq n m P v v' H En) in Em. congruence.
Qed.

Theorem whnfc_mono : forall n n' P d v v' u,
  n <= n' -> vwhnfc n P v = Some v' -> vdec P d v' = Some u ->
  exists v'', vwhnfc n' P v = Some v'' /\ vdec P d v'' = Some u.
Proof. intros n n' P d v v' u Hn E Ed. exists v'. split; [exact (whnfc_mono_eq n n' P v v' Hn E)|exact Ed]. Qed.

(** ** D. A [whnf_s] term has no δ-redex at the bottom (v6.7 [flex_head]) *)

(** The spec's [flex_head] (v6.7: relevant cases, relevant recursive
    arguments), constructor for constructor. *)
Inductive vflex7 {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (Γ : context) : term -> Type :=
| vf_const c u decl body :
    declared_constant Σ c decl -> decl.(cst_body) = Some body -> vflex7 Σ Γ (tConst c u)
| vf_rel i decl body :
    nth_error Γ i = Some decl -> decl.(decl_body) = Some body -> vflex7 Σ Γ (tRel i)
| vf_app na sA sB A B f a : vflex7 Σ Γ f -> vflex7 Σ Γ (tApp na sA sB A B f a)
| vf_case ci p c brs mdecl idecl :
    declared_inductive Σ ci.(ci_ind) mdecl idecl -> idecl.(ind_relevance) = Relevant ->
    vflex7 Σ Γ c -> vflex7 Σ Γ (tCase ci p c brs)
| vf_proj p u pars s c : vflex7 Σ Γ c -> vflex7 Σ Γ (tProj p u pars s c)
| vf_fix mfix idx args narg fn arg :
    unfold_fix mfix idx = Some (narg, fn) -> nth_error args narg = Some arg ->
    isSortRel arg.(aa_sdom) Relevant ->
    vflex7 Σ Γ arg.(aa_arg) -> vflex7 Σ Γ (mkApps (tFix mfix idx) args).

Section Flex.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma mkApps_head_neq h l x : isApp h = false -> isApp x = false -> h <> x -> mkApps h l <> x.
Proof.
  intros Hh Hx Hn E. destruct l as [|a l] using rev_ind; [cbn in E; exact (Hn E)|].
  rewrite mkApps_app in E. cbn in E. subst x. discriminate.
Qed.

Ltac mkneq := match goal with
  | H : mkApps ?h ?l = ?x |- _ => exfalso; exact (mkApps_head_neq h l x eq_refl eq_refl ltac:(discriminate) H)
  | H : ?x = mkApps ?h ?l |- _ => exfalso; exact (mkApps_head_neq h l x eq_refl eq_refl ltac:(discriminate) (eq_sym H))
  end.

Lemma mkApps_fix_app m i args na sA sB A B f a :
  mkApps (tFix m i) args = tApp na sA sB A B f a ->
  ∑ args' x, (args = args' ++ [x]) × (f = mkApps (tFix m i) args') × (x.(aa_arg) = a).
Proof.
  intros E. destruct args as [|x args'] using rev_ind; [discriminate|]. clear IHargs'.
  rewrite mkApps_app in E. cbn in E. injection E as _ _ _ _ _ <- <-. exists args', x. auto.
Qed.

Lemma flex_cofix Γ m i : forall l, vflex7 Σ Γ (mkApps (tCoFix m i) l) -> False.
Proof.
  intros l H. remember (mkApps (tCoFix m i) l) as t eqn:Et. induction H in l, Et |- *.
  - mkneq.
  - mkneq.
  - destruct l as [|x l] using rev_ind; [discriminate|]. clear IHl. rewrite mkApps_app in Et. cbn in Et.
    injection Et as _ _ _ _ _ -> _. exact (IHvflex7 l eq_refl).
  - mkneq.
  - mkneq.
  - destruct (mkApps_eq_inj Et eq_refl eq_refl) as [E _]. discriminate.
Qed.

Lemma nth_error_app_lt {X} (l l' : list X) k : k < #|l| -> nth_error (l ++ l') k = nth_error l k.
Proof. intros H. apply nth_error_app1. exact H. Qed.

(** The prefix of a blocked fixpoint application is neutral. *)
Lemma whne_fix_prefix Γ m i args' x narg fn :
  unfold_fix m i = Some (narg, fn) ->
  ((nth_error (map aa_arg (args' ++ [x])) narg = None) +
   (∑ a, (nth_error (map aa_arg (args' ++ [x])) narg = Some a) × EngineSpec.whne_s Σ Γ a) +
   (∑ a, (nth_error (args' ++ [x]) narg = Some a) × isSortRel a.(aa_sdom) Irrelevant)) ->
  EngineSpec.whne_s Σ Γ (mkApps (tFix m i) args').
Proof.
  intros Eu H. destruct (lt_dec narg #|args'|) as [Hl|Hl].
  - destruct H as [[H|(a & Ha & Hw)]|(a & Ha & Hr)].
    + exfalso. rewrite map_app, nth_error_app_lt in H by (rewrite length_map; exact Hl).
      apply nth_error_None in H. rewrite length_map in H. lia.
    + rewrite map_app, nth_error_app_lt in Ha by (rewrite length_map; exact Hl).
      exact (EngineSpec.ws_fix_stuck Σ Γ m i args' narg fn a Eu Ha Hw).
    + rewrite nth_error_app_lt in Ha by exact Hl. exact (EngineSpec.ws_fix_irrel Σ Γ m i args' narg fn a Eu Ha Hr).
  - apply (EngineSpec.ws_fix_short Σ Γ m i args' narg fn Eu). apply nth_error_None. rewrite length_map. lia.
Qed.

Ltac fixeq := match goal with Ex : mkApps (tFix _ _) _ = mkApps (tFix _ _) _ |- _ =>
  destruct (mkApps_eq_inj Ex eq_refl eq_refl) as [Eh Ea]; injection Eh as Em Ei; subst end;
  match goal with U1 : unfold_fix ?m ?i = Some _, U2 : unfold_fix ?m ?i = Some _ |- _ =>
    rewrite U1 in U2; injection U2 as ? ?; subst end.

Theorem flex_whne Γ t : vflex7 Σ Γ t -> EngineSpec.whne_s Σ Γ t -> False.
Proof.
  intros H. induction H; intros ne.
  - (* const *) remember (tConst c u) as x eqn:Ex. destruct ne; try discriminate;
      try mkneq.
    injection Ex as -> ->.     match goal with D1 : declared_constant _ ?c ?d1, D2 : declared_constant _ ?c ?d2 |- _ =>
      assert (d1 = d2) by exact (declared_constant_inj _ _ (declared_constant_to_gen (wfΣ := wfΣ) D1)
                                  (declared_constant_to_gen (wfΣ := wfΣ) D2)); subst; congruence end.
  - (* rel *) remember (tRel i) as x eqn:Ex. destruct ne; try discriminate;
      try mkneq.
    injection Ex as ->. match goal with H1 : nth_error Γ ?i = Some _, H2 : option_map _ (nth_error Γ ?i) = _ |- _ =>
      rewrite H1 in H2; cbn in H2; congruence end.
  - (* app *) remember (tApp na sA sB A B f a) as x eqn:Ex. destruct ne; try discriminate.
    + injection Ex as _ _ _ _ _ -> _. exact (IHvflex7 ne).
    + destruct (mkApps_fix_app _ _ _ _ _ _ _ _ _ _ Ex) as (args' & x & -> & -> & _).
      apply IHvflex7. apply (whne_fix_prefix Γ mfix idx args' x narg fn e). left; left; exact e0.
    + destruct (mkApps_fix_app _ _ _ _ _ _ _ _ _ _ Ex) as (args' & x & -> & -> & _).
      apply IHvflex7. apply (whne_fix_prefix Γ mfix idx args' x narg fn e). left; right; exists a0; split; assumption.
    + destruct (mkApps_fix_app _ _ _ _ _ _ _ _ _ _ Ex) as (args' & x & -> & -> & _).
      apply IHvflex7. apply (whne_fix_prefix Γ mfix idx args' x narg fn e). right; exists a0; split; assumption.
  - (* case *) remember (tCase ci p c brs) as x eqn:Ex. destruct ne; try discriminate;
      try mkneq.
    + injection Ex as -> -> -> ->. exact (IHvflex7 ne).
    + injection Ex as -> -> -> ->.
      match goal with D1 : declared_inductive _ ?i ?m1 ?d1, D2 : declared_inductive _ ?i ?m2 ?d2 |- _ =>
        destruct (declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) D1) (declared_inductive_to_gen (wfΣ := wfΣ) D2))
          as [_ ->]; congruence end.
  - (* proj *) remember (tProj p u pars s c) as x eqn:Ex. destruct ne; try discriminate;
      try mkneq.
    + injection Ex as -> -> -> -> ->. exact (IHvflex7 ne).
    + injection Ex; intros; subst. match goal with Hf : vflex7 _ _ _ |- _ => exact (flex_cofix Γ _ _ _ Hf) end.
  - (* fix *) remember (mkApps (tFix mfix idx) args) as x eqn:Ex. destruct ne.
    all: try mkneq.
    + (* app *) symmetry in Ex. destruct (mkApps_fix_app _ _ _ _ _ _ _ _ _ _ Ex) as (args' & x & -> & -> & _).
      match goal with E : isFixApp _ = false |- _ => unfold isFixApp in E; rewrite head_mkApps in E; discriminate end.
        + (* undef *) destruct args as [|y args] using rev_ind; [cbn in Ex; injection Ex as -> ->; congruence|].
      rewrite mkApps_app in Ex. discriminate.
    + fixeq. match goal with N1 : nth_error ?l ?k = Some _, N2 : nth_error (map aa_arg ?l) ?k = None |- _ =>
        rewrite nth_error_map, N1 in N2; discriminate end.
    + fixeq. match goal with N1 : nth_error ?l ?k = Some _, N2 : nth_error (map aa_arg ?l) ?k = Some _ |- _ =>
        rewrite nth_error_map, N1 in N2; injection N2 as <- end. exact (IHvflex7 ne).
    + fixeq. match goal with N1 : nth_error ?l ?k = Some ?a1, N2 : nth_error ?l ?k = Some ?a2 |- _ =>
        rewrite N1 in N2; injection N2 as <- end. congruence.
Qed.

Lemma flex_shape Γ t : vflex7 Σ Γ t ->
  match t with tConst _ _ | tRel _ | tApp _ _ _ _ _ _ _ | tCase _ _ _ _ | tProj _ _ _ _ _ => True | _ => False end.
Proof.
  intros H. destruct H; try exact I.
  destruct args as [|y args] using rev_ind; [destruct narg; discriminate|]. rewrite mkApps_app. exact I.
Qed.

Theorem flex_whnf Γ t : vflex7 Σ Γ t -> EngineSpec.whnf_s Σ Γ t -> False.
Proof.
  intros H nf. destruct nf.
  - exact (flex_whne Γ t H w).
  - exact (flex_shape Γ _ H).
  - exact (flex_shape Γ _ H).
  - exact (flex_shape Γ _ H).
  - exact (flex_shape Γ _ H).
  - exact (flex_shape Γ _ H).
  - exact (flex_cofix Γ _ _ [] H).
  - exact (flex_cofix Γ _ _ _ H).
Qed.

End Flex.

(** ** E. [unfold1] of the eager instance

    The instance's values are built at δ on (WP-B1's lazy flags: every
    atom with a body is unfolded by the machine), and [vwhnfc] fires the
    cofixpoint steps, so a held weak head has nothing left for [unfold1]:
    it always declines ([EagerValueM]).  Its clauses: [unfold1_holds] and
    [unfold1_mono] are immediate; [unfold1_rigid] is [whnfc_holds] +
    M-e ([whnf_s_erasure]: the held term and the answer's term have one
    erasure) + [flex_whnf]; [unfold1_progress]'s premise is contradictory
    by the same argument. *)

Definition vunfold1c (n : nat) (P : vprog) (v : ILLazyMachine.tvalue) : option (option ILLazyMachine.tvalue) := Some None.

Section Unfold.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).
Local Abbreviation holds := (vholds Σ declarations).

Theorem unfold1c_holds : forall n P Γ t A v v',
  typing Σ Γ t A -> holds P Γ v t -> vunfold1c n P v = Some (Some v') ->
  ∥ ∑ u, holds P Γ v' u × cumulSpec0 typing Σ Γ Conv t u A ×
      ((EngineSpec.whnf_s Σ Γ u + vflex7 Σ Γ u) × (vcofix_head Σ Γ u -> False)) ∥.
Proof. intros n P Γ t A v v' _ _ E. discriminate. Qed.

Lemma held_whnf_s n P Γ t A v : typing Σ Γ t A -> holds P Γ v t -> vwhnfc n P v = Some v ->
  ∥ EngineSpec.whnf_s Σ Γ t ∥.
Proof.
  intros ht Hh E. pose proof HS as (wfΣ & hInj & translated).
  destruct (whnfc_holds HS n P Γ t A v v ht Hh E) as [_ [(u & Hu & c & Hnf & _)]].
  pose proof (snd (cumul_typing wfΣ _ _ _ _ _ c)) as hu.
  assert (Et : trans t = trans u).
  { pose proof (holds_means (Σ := Σ) (declarations := declarations) P Γ v t Hh) as E1.
    pose proof (holds_means (Σ := Σ) (declarations := declarations) P Γ v u Hu) as E2.
    rewrite E1 in E2. congruence. }
  constructor. exact (whnf_s_erasure wfΣ hInj translated ht hu Et Hnf).
Qed.

Theorem unfold1c_rigid : forall n P Γ t A v,
  typing Σ Γ t A -> holds P Γ v t -> vwhnfc n P v = Some v -> vunfold1c n P v = Some None ->
  ∥ EngineSpec.whnf_s Σ Γ t × (vflex7 Σ Γ t -> False) ∥.
Proof.
  intros n P Γ t A v ht Hh E _. pose proof HS as (wfΣ & _ & _).
  destruct (held_whnf_s n P Γ t A v ht Hh E) as [Hnf]. constructor. split; [exact Hnf|].
  intros Hf. exact (flex_whnf wfΣ Γ t Hf Hnf).
Qed.

(** v6.10: the whnf premise at an independent fuel [m]. *)
Theorem unfold1c_rigid_m : forall n m P Γ t A v,
  typing Σ Γ t A -> holds P Γ v t -> vwhnfc m P v = Some v -> vunfold1c n P v = Some None ->
  ∥ EngineSpec.whnf_s Σ Γ t × (vflex7 Σ Γ t -> False) ∥.
Proof. intros n m P Γ t A v ht Hh E _. exact (unfold1c_rigid m P Γ t A v ht Hh E eq_refl). Qed.

Theorem unfold1c_progress : forall P Γ t A v n,
  typing Σ Γ t A -> holds P Γ v t -> vwhnfc n P v = Some v -> vflex7 Σ Γ t ->
  exists n' v', vunfold1c n' P v = Some (Some v').
Proof.
  intros P Γ t A v n ht Hh E Hf. pose proof HS as (wfΣ & _ & _).
  destruct (held_whnf_s n P Γ t A v ht Hh E) as [Hnf]. exfalso. exact (flex_whnf wfΣ Γ t Hf Hnf).
Qed.

End Unfold.

Theorem unfold1c_mono : forall (dec : nat -> ILLazyMachine.tvalue -> option Ast.term) n n' P (d : nat) v r,
  n <= n' -> vunfold1c n P v = Some r ->
  exists r', vunfold1c n' P v = Some r' /\
    match r, r' with
    | None, None => True
    | Some v', Some v'' => forall u, dec d v' = Some u -> dec d v'' = Some u
    | _, _ => False
    end.
Proof. intros dec n n' P d v r _ E. injection E as <-. exists None. split; [reflexivity|exact I]. Qed.

(** ** F. [view_means] at the instance's [whnf] *)

Section ViewMeans.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).

(** A held fixed point of [vwhnfc] is a fixed point of the forcing. *)
Lemma vwhnfc_fixed n P Γ t v : vholds Σ declarations P Γ v t -> vwhnfc n P v = Some v -> vwhnf' n P v = Some v.
Proof.
  intros Hh E. destruct (held_typed HS P Γ v t Hh) as [[B ht]].
  destruct (whnfc_holds HS n P Γ t B v v ht Hh E) as [Hnt _].
  unfold vwhnf', vwhnf. pose proof (held_twf P Γ v t Hh) as Hw.
  destruct v; cbn in Hnt |- *; try discriminate; try reflexivity.
  all: exfalso; exact (ILLazyInv.twf_not_bot _ _ _ _ _ Hw).
Qed.

Theorem view_means_c : forall n P Γ t v h K,
  vholds Σ declarations P Γ v t -> vwhnfc n P v = Some v -> ValueView.vview P v = (h, K) ->
  exists x, ValueView.xdecode_head (vdec P) #|Γ| h = Some x /\ ValueView.xdecode_frames (vdec P) #|Γ| K x = Some (trans t).
Proof.
  intros n P Γ t v h K Hh E Hv. exact (ValueView.view_means_env HS n P Γ t v h K Hh (vwhnfc_fixed n P Γ t v Hh E) Hv).
Qed.

End ViewMeans.
