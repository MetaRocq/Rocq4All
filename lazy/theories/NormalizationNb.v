(* Distributed under the terms of the MIT license. *)
(** * NormalizationNb.v — the SN transport for the non-block fragment (W2 plan §3, F1b)

    The [red1t_cnb] analogue of [Normalization]'s §(i): a [red1t_cnb] step of
    the erasure of a typed term is the erasure of a [red1a_nb] step
    ([origin_syntactic_cnb]) to a term of the same type ([red1a_nb_typing],
    no guard hypothesis); chains of such steps lift to [reds_nb]
    ([reds_origin_cnb]); and typed erasures are accessible for [red1t_cnb]
    under [SN] / [SN_k] ([acc_red1t_cnb]). *)

From Stdlib Require Import Relations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedSpine PCUICAnnotatedCumulTyping PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalInjectivity.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Lazy Require EngineSpec LazyNb.
From MetaRocq.Lazy Require TemplateRedInst.
From MetaRocq.Lazy Require Import TemplateRedNb LazyReflectNb OriginSyntactic OriginReady OriginSyntacticNb
  Red1aNb Red1aK.
From MetaRocq.PCUIC Require Import PCUICCases.
From MetaRocq.PCUIC.Conversion Require Import PCUICComputationalNormalSound.
From MetaRocq.Lazy Require Import LazyAstLemmas LazyReflect LazyFront Red1aRename Red1aOrd Red1aOrdK
  Red1aOrdNb LazyReflectSub.
From IL2 Require Import IL ILRed ILLazyOrd ILDecode.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section TransportNb.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  {decls : Ast.Env.global_declarations}
  (translated : StagedAgree.env_agree Σ.1.(declarations) decls).

(** A [red1t_cnb] step of the erasure of a typed term is the erasure of a
    [red1a_nb] step to a term of the same type. *)
Lemma red1t_origin_cnb {Γ t A raw'} : typing Σ Γ t A ->
  red1t_cnb decls (trans_local Γ) (trans t) raw' ->
  ∑ u, (trans u = raw') × red1a_nb Σ Γ t u × typing Σ Γ u A.
Proof.
  intros h step.
  destruct (origin_syntactic_cnb translated Γ t raw' (origin_ready_of_typing wfΣ hInj Γ t A h) step)
    as [u [e r]].
  exists u. exact (e, (r, red1a_nb_typing wfΣ hInj h r)).
Qed.

(** Chains: a [redt_cnb] chain from the erasure of a typed term is the
    erasure of a [reds_nb] chain to a term of the same type. *)
Theorem reds_origin_cnb {Γ t A raw'} : typing Σ Γ t A ->
  redt_cnb decls (trans_local Γ) (trans t) raw' ->
  ∥ ∑ u, (trans u = raw') × reds_nb Σ Γ t u × typing Σ Γ u A ∥.
Proof.
  intros h rs. unfold redt_cnb in rs. apply clos_rt_rt1n_iff in rs.
  remember (trans t) as x eqn:ex. induction rs as [x|x y z [step] _ IH] in t, h, ex |- *.
  - subst x. constructor. exists t. split; [reflexivity|]. split; [exact (rnb_refl _ _ t)|exact h].
  - subst x. destruct (red1t_origin_cnb h step) as [t1 [e1 [r1 h1]]].
    destruct (IH t1 h1 (eq_sym e1)) as [[u [eu [ru hu]]]].
    constructor. exists u. split; [exact eu|]. split; [exact (rnb_step _ _ t t1 u r1 ru)|exact hu].
Qed.

Theorem acc_red1t_cnb_SN (sn : EngineSpec.SN Σ) Γ t A :
  typing Σ Γ t A ->
  Acc (fun r r' => ∥ red1t_cnb decls (trans_local Γ) r' r ∥) (trans t).
Proof.
  intro h. pose proof (sn Γ t A h) as acc.
  induction acc as [t _ IH] in A, h |- *.
  constructor. intros raw' [step].
  destruct (red1t_origin_cnb h step) as [u [<- [r hu]]].
  exact (IH u (sq (red1a_of_nb Σ r)) A hu).
Qed.

Theorem acc_red1t_cnb (sn : SN_k Σ) Γ t A :
  typing Σ Γ t A ->
  Acc (fun r r' => ∥ red1t_cnb decls (trans_local Γ) r' r ∥) (trans t).
Proof. exact (acc_red1t_cnb_SN (SN_k_SN Σ sn) Γ t A). Qed.

End TransportNb.

(** ** The halting premise without the guard (packet H2, W3 halting plan §4)

    [acc_olt_nb_trans]: the strict erasure of a typed term is accessible for
    the il order without block steps ([ILLazyOrd.olt_nb]: [cred_nb] steps and
    immediate subterms).  The proof is an induction on PCUIC's [Acc] of
    [Red1aOrdNb.olt_nb] ([Acc_olt_nb], from [SN_k]): a [cred_nb] step of the erasure
    reflects to a [red1t_cnb] step ([reflects_nb_all]), which is the erasure
    of a [red1a_nb] step ([red1t_origin_cnb]); an il immediate subterm is the
    erasure of a PCUIC immediate subterm ([isub]), except for the spine
    prefixes of [tInd] / [tConstruct], whose heads are inert
    ([acc_inert_spine]).  Only the [GuardCheckerCorrect] half of [gcc] is
    used (through [red1a_nb_typing]); [lazy_guard_stable] is not. *)

Module T := Ast.

Lemma napp_node_mkApps1 f a : napp_node f = true -> napp_node (T.mkApps f [a]) = true.
Proof.
  destruct f; cbn; try reflexivity. intros H. bsplit.
  match goal with |- context [?l ++ [a]] => destruct l end; cbn; rewrite H; reflexivity.
Qed.

Lemma napp_node_trans u : napp_node (trans u) = true.
Proof.
  induction u; cbn [trans]; try reflexivity.
  - apply napp_node_mkApps1; assumption.
  - destruct args; reflexivity.
  - destruct args; reflexivity.
  - destruct prim as [? []]; reflexivity.
Qed.

Section HaltNb.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  {decls : Ast.Env.global_declarations}
  (translated : StagedAgree.env_agree Σ.1.(declarations) decls).
Variables (Γ0 : context) (lvl : nat) (tb : tables) (rd : ILRed.readings) (glob : GIdx.gidx -> IL.il) (F : ILRed.flags) (L : leaf -> Prop).
Hypothesis FH : front_hyps decls (trans_local Γ0) lvl tb rd glob F L.
Local Abbreviation ts := (trans_at decls tb lvl strict_policy).
Local Abbreviation ACC := (Acc (ILLazyOrd.ostep_nb rd glob F)).

Local Ltac ostep Hred := constructor; intros ?v [Hv|Hv]; [exact (Hred _ Hv)|].
Lemma spine_acc Ξ X args :
  (forall i a, nth_error args i = Some a -> isub Σ (Γ0 ,,, Ξ ,,, [], a) (Γ0 ,,, Ξ, X)) ->
  (forall Ξ' t', isub Σ (Γ0 ,,, Ξ ,,, Ξ', t') (Γ0 ,,, Ξ, X) -> rfrag decls (trans t') = true ->
    Forall L (leaves_at lvl decls (#|Ξ'| + #|Ξ|) (trans t')) -> ACC (ts (#|Ξ'| + #|Ξ|) (trans t'))) ->
  forallb (rfrag decls) (map trans args) = true ->
  Forall (fun x => Forall L (leaves_at lvl decls #|Ξ| x)) (map trans args) ->
  Forall ACC (map (ts #|Ξ|) (map trans args)).
Proof.
  intros c Hch Ha Hl. fall. rewrite List.Forall_map, Forall_forall in Ha, Hl.
  rewrite !List.Forall_map, Forall_forall. intros a Hin. destruct (In_nth_error _ _ Hin) as [i Hi].
  apply (Hch [] _ (c _ _ Hi)); [apply Ha, Hin|apply Hl, Hin].
Qed.

Local Ltac spine Hch Hf HL c :=
  pose proof (rfrag_mkApps_args _ _ _ Hf);
  rewrite lv_mkApps in HL; fsplitL;
  eapply spine_acc; [exact c|exact Hch|assumption..].

(** [spine_acc] for the spine of [t@[ui]] (used by [acc_ostep_trans_si]). *)
Lemma spine_acc_si (ui : Instance.t) Ξ X args :
  (forall i a, nth_error args i = Some a -> isub Σ (Γ0 ,,, Ξ ,,, [], a) (Γ0 ,,, Ξ, X)) ->
  (forall Ξ' t', isub Σ (Γ0 ,,, Ξ ,,, Ξ', t') (Γ0 ,,, Ξ, X) -> rfrag decls (trans t'@[ui]) = true ->
    Forall L (leaves_at lvl decls (#|Ξ'| + #|Ξ|) (trans t'@[ui])) -> ACC (ts (#|Ξ'| + #|Ξ|) (trans t'@[ui]))) ->
  forallb (rfrag decls) (map trans (map (subst_instance ui) args)) = true ->
  Forall (fun x => Forall L (leaves_at lvl decls #|Ξ| x)) (map trans (map (subst_instance ui) args)) ->
  Forall ACC (map (ts #|Ξ|) (map trans (map (subst_instance ui) args))).
Proof.
  intros c Hch Ha Hl. fall. rewrite !List.Forall_map, Forall_forall in Ha, Hl.
  rewrite !List.Forall_map, Forall_forall. intros a Hin. destruct (In_nth_error _ _ Hin) as [i Hi].
  apply (Hch [] _ (c _ _ Hi)); [apply Ha, Hin|apply Hl, Hin].
Qed.

Local Ltac spine_si ui Hch Hf HL c :=
  pose proof (rfrag_mkApps_args _ _ _ Hf);
  rewrite lv_mkApps in HL; fsplitL;
  eapply (spine_acc_si ui); [exact c|exact Hch|assumption..].

Lemma acc_ostep_trans x : Acc (Red1aOrdNb.ostep_nb Σ) x -> forall Ξ t, x = (Γ0 ,,, Ξ, t) -> ctyped (Σ := Σ) x ->
  rfrag decls (trans t) = true -> Forall L (leaves_at lvl decls #|Ξ| (trans t)) ->
  ACC (ts #|Ξ| (trans t)).
Proof.
  induction 1 as [x _ IH]. intros Ξ t -> Hty Hf HL.
  assert (Hred : forall v, cred_nb rd glob F (ts #|Ξ| (trans t)) v -> ACC v).
  { intros v st.
    assert (El : #|trans_local Ξ| = #|Ξ|) by apply length_map.
    destruct (reflects_nb_all decls (trans_local Γ0) lvl tb rd glob F L FH (trans t) #|Ξ| (trans_local Ξ) v El Hf HL st)
      as [u [[r] [-> [Hf' HL']]]].
    assert (E : trans_local Ξ ++ trans_local Γ0 = trans_local (Γ0 ,,, Ξ)) by (unfold trans_local, app_context; now rewrite map_app).
    rewrite E in r. destruct Hty as [[T ht]]. cbn [fst snd] in ht.
    destruct (red1t_origin_cnb wfΣ hInj translated ht r) as [u' [<- [r' ht']]].
    exact (IH (Γ0 ,,, Ξ, u') (or_introl (conj eq_refl (sq r'))) Ξ u' eq_refl (sq (T; ht')) Hf' HL'). }
  assert (Hch : forall Ξ' t', isub Σ (Γ0 ,,, Ξ ,,, Ξ', t') (Γ0 ,,, Ξ, t) -> rfrag decls (trans t') = true ->
    Forall L (leaves_at lvl decls (#|Ξ'| + #|Ξ|) (trans t')) -> ACC (ts (#|Ξ'| + #|Ξ|) (trans t'))).
  { intros Ξ' t' hs Hf' HL'. rewrite <- (app_context_length Ξ Ξ') in HL' |- *.
    apply (IH _ (or_intror hs) (Ξ ,,, Ξ') t'); [now rewrite app_context_assoc|exact (isub_ctyped wfΣ _ _ Hty hs)|exact Hf'|exact HL']. }
  clear IH. unfold rfrag in Hf.
  destruct t; cbn [trans] in Hred, Hf, HL, Hch |- *.
  - (* tRel *) ostep Hred. rewrite tr_rel in Hv. destruct Nat.ltb; inversion Hv.
  - (* tVar *) cbn [htest rnode] in Hf. discriminate.
  - (* tEvar *) cbn [htest rnode] in Hf. discriminate.
  - (* tSort *) ostep Hred. rewrite tr_sort in Hv. inversion Hv.
  - (* tProd *) ostep Hred. rewrite tr_prod in Hv. cbn [htest rnode] in Hf. bsplit. rewrite lv_prod in HL. fsplitL.
    inversion Hv; subst.
    + apply (Hch [] _ (Red1aOrd.is_prod_l _ _ _ _ _ _ _)); assumption.
    + apply (Hch [vass _ _ _] _ (Red1aOrd.is_prod_r _ _ _ _ _ _ _)); assumption.
  - (* tLambda *) ostep Hred. rewrite tr_lam in Hv. cbn [htest rnode] in Hf. bsplit. rewrite lv_lam in HL. fsplitL.
    inversion Hv; subst.
    + apply (Hch [] _ (Red1aOrd.is_lam_l _ _ _ _ _ _ _ _)); assumption.
    + apply (Hch [vass _ _ _] _ (Red1aOrd.is_lam_r _ _ _ _ _ _ _ _)); assumption.
  - (* tLetIn *) ostep Hred. rewrite tr_let in Hv. cbn [delay strict_policy] in Hv. cbn [htest rnode] in Hf. bsplit.
    rewrite lv_let in HL. fsplitL. inversion Hv; subst.
    + apply (Hch [] _ (Red1aOrd.is_let_d _ _ _ _ _ _ _ _)); assumption.
    + apply (Hch [] _ (Red1aOrd.is_let_ty _ _ _ _ _ _ _ _)); assumption.
    + apply (Hch [vdef _ _ _ _] _ (Red1aOrd.is_let_b _ _ _ _ _ _ _ _)); assumption.
  - (* tApp *) ostep Hred. rewrite tr_mkApps in Hv. cbn [map mkIApps] in Hv.
    pose proof (rfrag_mkApps_head _ _ [_] (napp_node_trans _) Hf) as Hh.
    pose proof (rfrag_mkApps_args _ _ _ Hf) as Ha. cbn [forallb] in Ha. bsplit.
    rewrite lv_mkApps in HL. cbn [map concat] in HL. fsplitL. inversion Hv; subst.
    + apply (Hch [] _ (Red1aOrd.is_app_l _ _ _ _ _ _ _ _ _)); assumption.
    + apply (Hch [] _ (Red1aOrd.is_app_r _ _ _ _ _ _ _ _ _)); assumption.
  - (* tConst *) ostep Hred. rewrite tr_const in Hv. inversion Hv.
  - (* tInd *) rewrite tr_mkApps, tr_ind. apply acc_inert_spine.
    + apply (inert_atom decls (trans_local Γ0) lvl tb rd glob F L FH); [|reflexivity].
      rewrite lv_mkApps, lv_ind in HL. fsplitL. assumption.
    + spine Hch Hf HL (Red1aOrd.is_ind_arg Σ (Γ0 ,,, Ξ) ind ui args).
  - (* tConstruct *) rewrite tr_mkApps, tr_ctor. apply acc_inert_spine; [apply inert_ctor|].
    spine Hch Hf HL (Red1aOrd.is_construct_arg Σ (Γ0 ,,, Ξ) ind n ui args).
  - (* tCase *) ostep Hred. rewrite tr_case in Hv.
    destruct Hty as [[T ht]]. cbn [fst snd] in ht.
    destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
    destruct hs as [_ wfp _ _ _ _ _ _ _ _ _ _]. destruct hb as [wfb hbt].
    destruct (Cnb.Inv_case_parts decls lvl L #|Ξ| _ _ _ _ (conj Hf HL)) as [Hpar [Hinv [Hret [Hscr Hbrs]]]].
    cbn [T.pparams T.pinvert T.pcontext T.preturn] in Hpar, Hinv, Hret.
    specialize (Hinv _ eq_refl). rewrite Forall_forall in Hpar, Hinv, Hbrs.
    inversion Hv; subst.
    + match goal with E : _ ++ _ :: _ = case_pars _ _ |- _ => apply app_cons_nth_error in E as Hn end.
      unfold case_pars in Hn. cbn [T.pparams T.pinvert] in Hn.
      destruct (nth_error_app_split _ _ _ _ Hn) as [Hn'|Hn'];
        destruct (nth_error_map_ex _ _ _ _ Hn') as [y [Hy ->]];
        destruct (nth_error_map_ex _ _ _ _ Hy) as [a [Ha ->]];
        apply nth_error_In in Hy.
      * destruct (Hpar _ Hy). apply (Hch [] _ (Red1aOrd.is_case_par _ _ _ _ _ _ _ _ Ha)); assumption.
      * destruct (Hinv _ Hy). apply (Hch [] _ (Red1aOrd.is_case_ind _ _ _ _ _ _ _ _ Ha)); assumption.
    + destruct Hret as [Hf' HL']. rewrite length_map in HL' |- *.
      rewrite <- (case_predicate_context_length (ci := indn) wfp) in HL' |- *.
      apply (Hch _ _ (Red1aOrd.is_case_ret _ _ indn md id p t brs hd)); assumption.
    + destruct Hscr. apply (Hch [] _ (Red1aOrd.is_case_scr _ _ _ _ _ _)); assumption.
    + match goal with E : _ ++ (_, _) :: _ = combine _ _ |- _ => pose proof (combine_eq_app_cons _ _ _ _ _ _ (eq_sym E)) as Hn end.
      destruct (nth_error_map_ex _ _ _ _ Hn) as [y [Hy ->]].
      destruct (nth_error_map_ex _ _ _ _ Hy) as [br [Hbr ->]].
      apply nth_error_In in Hy. destruct (Hbrs _ Hy) as [Hf' HL']. cbn [T.bcontext T.bbody] in Hf', HL' |- *.
      destruct (All2i_nth_error_r _ _ _ _ _ _ hbt Hbr) as [cdecl [Hc _]].
      pose proof (wf_branches_nth wfb Hc Hbr) as wfbr.
      rewrite length_map in HL' |- *.
      rewrite <- (case_branch_context_length (ind := indn) (mdecl := md) (p := p) wfbr) in HL' |- *.
      apply (Hch _ _ (Red1aOrd.is_case_br _ _ indn md id p t brs _ br cdecl hd Hbr Hc)); assumption.
  - (* tProj *) ostep Hred. rewrite tr_proj in Hv. cbn [htest rnode] in Hf. bsplit. rewrite lv_proj in HL. fsplitL.
    inversion Hv; subst. apply (Hch [] _ (Red1aOrd.is_proj_c _ _ _ _ _ _ _)); assumption.
  - (* tFix *) ostep Hred. rewrite tr_fix in Hv. cbn [htest rnode andb] in Hf. apply forallb_Forall_iff in Hf. rewrite lv_fix in HL.
    apply Forall_concat_map_inv in HL.
    inversion Hv; subst;
      match goal with E : _ ++ _ :: _ = map _ _ |- _ => destruct (LazyReflectSub.map_eq_app_cons _ _ _ _ _ (eq_sym E)) as [y [Hy Ey]] end;
      destruct (nth_error_map_ex _ _ _ _ Hy) as [d0 [Hd ->]]; injection Ey as -> -> -> ->;
      apply nth_error_In in Hy; rewrite Forall_forall in Hf, HL;
      pose proof (Hf _ Hy) as Hf0; pose proof (HL _ Hy) as HL0; cbn beta in Hf0, HL0; bsplit; fsplitL; cbn [LazyNb.B.dtype LazyNb.B.dbody] in *.
    + apply (Hch [] _ (Red1aOrd.is_fix_ty _ _ _ _ _ _ Hd)); assumption.
    + rewrite length_map in *. rewrite <- fix_context_length.
      apply (Hch _ _ (Red1aOrd.is_fix_body _ _ _ _ _ _ Hd)); [assumption|]. rewrite fix_context_length. assumption.
  - (* tCoFix *) ostep Hred. rewrite tr_cofix in Hv. inversion Hv.
  - (* tPrim: a leaf, like tCoFix *) destruct prim as [? []]; cbn [trans_prim projT1 projT2] in Hred, Hf, HL, Hch |- *; ostep Hred;
      rewrite ?tr_int, ?tr_float, ?tr_string, ?tr_array in Hv; inversion Hv.
Qed.


(** The same at a universe instance [ui], at the empty outer context: the
    code of [t@[ui]] for a [t] typed at [Σ].  A step of the code reflects
    to [red1t_cnb] at [si_ctx ui (trans_local Ξ)] ([reflects_nb_all]),
    which inverts to a step of [trans t] ([red1t_cnb_subst_instance_inv]);
    the order is the one of [t] (W3-HALT H3a: the table's constants at the
    instance of their occurrence, without [consistent_instance_ext]). *)
Lemma acc_ostep_trans_si (E0 : Γ0 = []) (ui : Instance.t) x : Acc (Red1aOrdNb.ostep_nb Σ) x ->
  forall Ξ t, x = (Γ0 ,,, Ξ, t) -> ctyped (Σ := Σ) x ->
  rfrag decls (trans t@[ui]) = true -> Forall L (leaves_at lvl decls #|Ξ| (trans t@[ui])) ->
  ACC (ts #|Ξ| (trans t@[ui])).
Proof.
  induction 1 as [x _ IH]. intros Ξ t -> Hty Hf HL.
  assert (Hred : forall v, cred_nb rd glob F (ts #|Ξ| (trans t@[ui])) v -> ACC v).
  { intros v st.
    assert (El : #|TemplateRedInst.si_ctx ui (trans_local Ξ)| = #|Ξ|)
      by (rewrite TemplateRedInst.si_length; unfold trans_local; apply length_map).
    destruct (reflects_nb_all decls (trans_local Γ0) lvl tb rd glob F L FH (trans t@[ui]) #|Ξ|
                (TemplateRedInst.si_ctx ui (trans_local Ξ)) v El Hf HL st)
      as [w [[r] [-> [Hf' HL']]]].
    rewrite E0 in r. cbn [trans_local map] in r. rewrite app_nil_r, tred_trans_subst_instance in r.
    destruct (TemplateRedInst.red1t_cnb_subst_instance_inv decls ui (trans_local Ξ) (trans t) w r) as [w0 [-> r0]].
    assert (E : trans_local Ξ = trans_local (Γ0 ,,, Ξ)) by (rewrite E0; unfold app_context; now rewrite app_nil_r).
    rewrite E in r0. destruct Hty as [[T ht]]. cbn [fst snd] in ht.
    destruct (red1t_origin_cnb wfΣ hInj translated ht r0) as [u' [<- [r' ht']]].
    rewrite <- tred_trans_subst_instance in Hf', HL' |- *.
    exact (IH (Γ0 ,,, Ξ, u') (or_introl (conj eq_refl (sq r'))) Ξ u' eq_refl (sq (T; ht')) Hf' HL'). }
  assert (Hch : forall Ξ' t', isub Σ (Γ0 ,,, Ξ ,,, Ξ', t') (Γ0 ,,, Ξ, t) -> rfrag decls (trans t'@[ui]) = true ->
    Forall L (leaves_at lvl decls (#|Ξ'| + #|Ξ|) (trans t'@[ui])) -> ACC (ts (#|Ξ'| + #|Ξ|) (trans t'@[ui]))).
  { intros Ξ' t' hs Hf' HL'. rewrite <- (app_context_length Ξ Ξ') in HL' |- *.
    apply (IH _ (or_intror hs) (Ξ ,,, Ξ') t'); [now rewrite app_context_assoc|exact (isub_ctyped wfΣ _ _ Hty hs)|exact Hf'|exact HL']. }
  clear IH. unfold rfrag in Hf.
  destruct t;
    match goal with |- ACC (ts _ (trans ?x)) => let y := eval hnf in x in change x with y in Hred, Hf, HL |- * end;
    cbn [trans] in Hred, Hf, HL, Hch |- *.
  - (* tRel *) ostep Hred. rewrite tr_rel in Hv. destruct Nat.ltb; inversion Hv.
  - (* tVar *) cbn [htest rnode] in Hf. discriminate.
  - (* tEvar *) cbn [htest rnode] in Hf. discriminate.
  - (* tSort *) ostep Hred. rewrite tr_sort in Hv. inversion Hv.
  - (* tProd *) ostep Hred. rewrite tr_prod in Hv. cbn [htest rnode] in Hf. bsplit. rewrite lv_prod in HL. fsplitL.
    inversion Hv; subst.
    + apply (Hch [] _ (Red1aOrd.is_prod_l _ _ _ _ _ _ _)); assumption.
    + apply (Hch [vass _ _ _] _ (Red1aOrd.is_prod_r _ _ _ _ _ _ _)); assumption.
  - (* tLambda *) ostep Hred. rewrite tr_lam in Hv. cbn [htest rnode] in Hf. bsplit. rewrite lv_lam in HL. fsplitL.
    inversion Hv; subst.
    + apply (Hch [] _ (Red1aOrd.is_lam_l _ _ _ _ _ _ _ _)); assumption.
    + apply (Hch [vass _ _ _] _ (Red1aOrd.is_lam_r _ _ _ _ _ _ _ _)); assumption.
  - (* tLetIn *) ostep Hred. rewrite tr_let in Hv. cbn [delay strict_policy] in Hv. cbn [htest rnode] in Hf. bsplit.
    rewrite lv_let in HL. fsplitL. inversion Hv; subst.
    + apply (Hch [] _ (Red1aOrd.is_let_d _ _ _ _ _ _ _ _)); assumption.
    + apply (Hch [] _ (Red1aOrd.is_let_ty _ _ _ _ _ _ _ _)); assumption.
    + apply (Hch [vdef _ _ _ _] _ (Red1aOrd.is_let_b _ _ _ _ _ _ _ _)); assumption.
  - (* tApp *) ostep Hred. rewrite tr_mkApps in Hv. cbn [map mkIApps] in Hv.
    pose proof (rfrag_mkApps_head _ _ [_] (napp_node_trans _) Hf) as Hh.
    pose proof (rfrag_mkApps_args _ _ _ Hf) as Ha. cbn [forallb] in Ha. bsplit.
    rewrite lv_mkApps in HL. cbn [map concat] in HL. fsplitL. inversion Hv; subst.
    + apply (Hch [] _ (Red1aOrd.is_app_l _ _ _ _ _ _ _ _ _)); assumption.
    + apply (Hch [] _ (Red1aOrd.is_app_r _ _ _ _ _ _ _ _ _)); assumption.
  - (* tConst *) ostep Hred. rewrite tr_const in Hv. inversion Hv.
  - (* tInd *) rewrite tr_mkApps, tr_ind. apply acc_inert_spine.
    + apply (inert_atom decls (trans_local Γ0) lvl tb rd glob F L FH); [|reflexivity].
      rewrite lv_mkApps, lv_ind in HL. fsplitL. assumption.
    + spine_si ui Hch Hf HL (Red1aOrd.is_ind_arg Σ (Γ0 ,,, Ξ) ind ui0 args).
  - (* tConstruct *) rewrite tr_mkApps, tr_ctor. apply acc_inert_spine; [apply inert_ctor|].
    spine_si ui Hch Hf HL (Red1aOrd.is_construct_arg Σ (Γ0 ,,, Ξ) ind n ui0 args).
  - (* tCase *) ostep Hred. rewrite tr_case in Hv.
    destruct Hty as [[T ht]]. cbn [fst snd] in ht.
    destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
    destruct hs as [_ wfp _ _ _ _ _ _ _ _ _ _]. destruct hb as [wfb hbt].
    destruct (Cnb.Inv_case_parts decls lvl L #|Ξ| _ _ _ _ (conj Hf HL)) as [Hpar [Hinv [Hret [Hscr Hbrs]]]].
    cbn [T.pparams T.pinvert T.pcontext T.preturn] in Hpar, Hinv, Hret.
    specialize (Hinv _ eq_refl). rewrite Forall_forall in Hpar, Hinv, Hbrs.
    inversion Hv; subst.
    + match goal with E : _ ++ _ :: _ = case_pars _ _ |- _ => apply app_cons_nth_error in E as Hn end.
      unfold case_pars in Hn. cbn [T.pparams T.pinvert] in Hn.
      destruct (nth_error_app_split _ _ _ _ Hn) as [Hn'|Hn'];
        destruct (nth_error_map_ex _ _ _ _ Hn') as [y [Hy ->]];
        destruct (nth_error_map_ex _ _ _ _ Hy) as [a [Ha ->]];
        destruct (nth_error_map_ex _ _ _ _ Ha) as [a0 [Ha0 ->]];
        apply nth_error_In in Hy.
      * destruct (Hpar _ Hy). apply (Hch [] _ (Red1aOrd.is_case_par _ _ _ _ _ _ _ _ Ha0)); assumption.
      * destruct (Hinv _ Hy). apply (Hch [] _ (Red1aOrd.is_case_ind _ _ _ _ _ _ _ _ Ha0)); assumption.
    + destruct Hret as [Hf' HL']. unfold map_predicate in Hf', HL'. cbn [pcontext preturn] in Hf', HL'.
      rewrite length_map in HL' |- *. unfold Datatypes.id in HL' |- *.
      rewrite <- (case_predicate_context_length (ci := indn) wfp) in HL' |- *.
      apply (Hch _ _ (Red1aOrd.is_case_ret _ _ indn md id p t brs hd)); assumption.
    + destruct Hscr. apply (Hch [] _ (Red1aOrd.is_case_scr _ _ _ _ _ _)); assumption.
    + match goal with E : _ ++ (_, _) :: _ = combine _ _ |- _ => pose proof (combine_eq_app_cons _ _ _ _ _ _ (eq_sym E)) as Hn end.
      destruct (nth_error_map_ex _ _ _ _ Hn) as [y [Hy ->]].
      destruct (nth_error_map_ex _ _ _ _ Hy) as [br0 [Hbr0 ->]].
      destruct (nth_error_map_ex _ _ _ _ Hbr0) as [br [Hbr ->]].
      apply nth_error_In in Hy. destruct (Hbrs _ Hy) as [Hf' HL']. cbn [T.bcontext T.bbody] in Hf', HL' |- *.
      destruct (All2i_nth_error_r _ _ _ _ _ _ hbt Hbr) as [cdecl [Hc _]].
      pose proof (wf_branches_nth wfb Hc Hbr) as wfbr.
      try unfold map_branch in Hf', HL' |- *. cbn [bcontext bbody] in Hf', HL' |- *.
      rewrite length_map in HL' |- *. try unfold Datatypes.id in HL' |- *.
      rewrite <- (case_branch_context_length (ind := indn) (mdecl := md) (p := p) wfbr) in HL' |- *.
      apply (Hch _ _ (Red1aOrd.is_case_br _ _ indn md id p t brs _ br cdecl hd Hbr Hc)); assumption.
  - (* tProj *) ostep Hred. rewrite tr_proj in Hv. cbn [htest rnode] in Hf. bsplit. rewrite lv_proj in HL. fsplitL.
    inversion Hv; subst. apply (Hch [] _ (Red1aOrd.is_proj_c _ _ _ _ _ _ _)); assumption.
  - (* tFix *) ostep Hred. rewrite tr_fix in Hv. cbn [htest rnode andb] in Hf. apply forallb_Forall_iff in Hf. rewrite lv_fix in HL.
    apply Forall_concat_map_inv in HL.
    inversion Hv; subst;
      match goal with E : _ ++ _ :: _ = map _ _ |- _ => destruct (LazyReflectSub.map_eq_app_cons _ _ _ _ _ (eq_sym E)) as [y [Hy Ey]] end;
      destruct (nth_error_map_ex _ _ _ _ Hy) as [d0 [Hd0 ->]]; destruct (nth_error_map_ex _ _ _ _ Hd0) as [d1 [Hd ->]];
      unfold map_def_su in Ey; injection Ey as -> -> -> ->;
      apply nth_error_In in Hy; rewrite Forall_forall in Hf, HL;
      pose proof (Hf _ Hy) as Hf0; pose proof (HL _ Hy) as HL0; cbn beta in Hf0, HL0; bsplit; fsplitL; cbn [LazyNb.B.dtype LazyNb.B.dbody] in *.
    + apply (Hch [] _ (Red1aOrd.is_fix_ty _ _ _ _ _ _ Hd)); assumption.
    + rewrite !length_map in *. rewrite <- fix_context_length.
      apply (Hch _ _ (Red1aOrd.is_fix_body _ _ _ _ _ _ Hd)); [assumption|]. rewrite fix_context_length. assumption.
  - (* tCoFix *) ostep Hred. rewrite tr_cofix in Hv. inversion Hv.
  - (* tPrim: a leaf, like tCoFix *) destruct prim as [? []]; ostep Hred;
      cbn -[ts trans] in Hv;
      rewrite ?tr_int, ?tr_float, ?tr_string, ?tr_array in Hv; inversion Hv.
Qed.

End HaltNb.

Section HaltNbTop.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  {decls : Ast.Env.global_declarations}
  (translated : StagedAgree.env_agree Σ.1.(declarations) decls).

(** Under [EngineSpec.SN] (the hypothesis of the value layer's halting sites). *)
Theorem acc_olt_nb_trans_SN (sn : EngineSpec.SN Σ) Γ0 t A : typing Σ Γ0 t A ->
  forall lvl tb rd glob F L, front_hyps decls (trans_local Γ0) lvl tb rd glob F L ->
  forall π, rfrag decls (trans t) = true -> Forall L (leaves_at lvl decls 0 (trans t)) ->
  Acc (ILLazyOrd.olt_nb rd glob F) (strip (trans_at decls tb lvl π 0 (trans t))).
Proof.
  intros ht lvl tb rd glob F L FH π Hf HL. rewrite strip_tr. apply Acc_olt_nb_of_step.
  pose proof (Red1aOrdNb.Acc_olt_nb Σ sn Γ0 t A ht) as acc.
  assert (acc' : Acc (Red1aOrdNb.ostep_nb Σ) (Γ0, t)).
  { clear -acc. induction acc as [x _ IH]. constructor. intros y h. exact (IH y (t_step _ _ _ _ h)). }
  exact (acc_ostep_trans wfΣ hInj translated Γ0 lvl tb rd glob F L FH _ acc' [] t eq_refl (sq (A; ht)) Hf HL).
Qed.

Theorem acc_olt_nb_trans (sn : SN_k Σ) Γ0 t A : typing Σ Γ0 t A ->
  forall lvl tb rd glob F L, front_hyps decls (trans_local Γ0) lvl tb rd glob F L ->
  forall π, rfrag decls (trans t) = true -> Forall L (leaves_at lvl decls 0 (trans t)) ->
  Acc (ILLazyOrd.olt_nb rd glob F) (strip (trans_at decls tb lvl π 0 (trans t))).
Proof. exact (acc_olt_nb_trans_SN (SN_k_SN Σ sn) Γ0 t A). Qed.

(** At a universe instance [u], for a closed [t] typed at [Σ]: the code of
    [t@[u]] (the table's constants at the instance of their occurrence;
    W3-HALT H3a, replacing [TemplateRedInst.acc_red1t_si]). *)
Theorem acc_olt_nb_trans_si_SN (sn : EngineSpec.SN Σ) u t A : typing Σ [] t A ->
  forall lvl tb rd glob F L, front_hyps decls [] lvl tb rd glob F L ->
  rfrag decls (trans t@[u]) = true -> Forall L (leaves_at lvl decls 0 (trans t@[u])) ->
  Acc (ILLazyOrd.olt_nb rd glob F) (trans_at decls tb lvl strict_policy 0 (trans t@[u])).
Proof.
  intros ht lvl tb rd glob F L FH Hf HL. apply Acc_olt_nb_of_step.
  assert (Hw : forall x, Acc (Red1aOrdNb.olt_nb Σ) x -> Acc (Red1aOrdNb.ostep_nb Σ) x).
  { intros x acc. induction acc as [x _ IH]. constructor. intros y h. exact (IH y (t_step _ _ _ _ h)). }
  pose proof (Hw _ (Red1aOrdNb.Acc_olt_nb Σ sn [] t A ht)) as acc'.
  exact (acc_ostep_trans_si wfΣ hInj translated [] lvl tb rd glob F L FH eq_refl u _ acc' [] t eq_refl (sq (A; ht)) Hf HL).
Qed.

Corollary acc_olt_nb_trans_code_SN (sn : EngineSpec.SN Σ) Γ0 t A : typing Σ Γ0 t A ->
  forall lvl tb rd glob F L, front_hyps decls (trans_local Γ0) lvl tb rd glob F L ->
  forall π, rfrag decls (trans t) = true -> Forall L (leaves_at lvl decls 0 (trans t)) ->
  Acc (ILLazyOrd.olt_nb rd glob F) (ILDecode.dsubst [] 0 (trans_at decls tb lvl π 0 (trans t))).
Proof.
  intros ht lvl tb rd glob F L FH π Hf HL. unfold ILDecode.dsubst. rewrite isubst_nil.
  exact (acc_olt_nb_trans_SN sn Γ0 t A ht lvl tb rd glob F L FH π Hf HL).
Qed.

Corollary acc_olt_nb_trans_code (sn : SN_k Σ) Γ0 t A : typing Σ Γ0 t A ->
  forall lvl tb rd glob F L, front_hyps decls (trans_local Γ0) lvl tb rd glob F L ->
  forall π, rfrag decls (trans t) = true -> Forall L (leaves_at lvl decls 0 (trans t)) ->
  Acc (ILLazyOrd.olt_nb rd glob F) (ILDecode.dsubst [] 0 (trans_at decls tb lvl π 0 (trans t))).
Proof.
  intros ht lvl tb rd glob F L FH π Hf HL. unfold ILDecode.dsubst. rewrite isubst_nil.
  exact (acc_olt_nb_trans sn Γ0 t A ht lvl tb rd glob F L FH π Hf HL).
Qed.

End HaltNbTop.
