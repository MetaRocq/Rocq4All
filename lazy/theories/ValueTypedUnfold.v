(** * W3u-b: the typed unfold ([vt_unf])

    [ValueUnfold.unf] typed: an unfolding step of a typed value is a typed value at the same type,
    its term convertible to the original one.  The rows are those of [ValueTypedMain]: the thunk
    row ([vty_thunk_view]), the δ row ([vt_apply] on the table's body), the fix row (the
    recursive argument unfolded, then [vt_apply] on the fix with the new argument), the
    projection row ([vt_proj_dispatch]) and the switch row ([vt_case_dispatch] on the
    environment extended by the unfolded scrutinee).

    The switch row runs the code [Icase ci pars pr (Irel #|env|) brs] over [env ++ [sc']]: the
    scrutinee is the environment's OUTERMOST slot.  The typing keeps the stored code's own
    scrutinee: the case term is weakened by one outer slot typed at the case's inductive type
    ([vtys_snoc_outer], [code_at_shift_outer]); [case_k] does not mention the scrutinee code, so
    the side conditions are taken at [Irel #|env|] and the row at the stored code
    ([vt_case_dispatch_swap]). *)

From Stdlib Require Import List Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICLiftSubst.
From MetaRocq.PCUIC Require PCUICWeakeningTyp PCUICAnnotatedTypingBoundary PCUICAnnotatedSpine.
From MetaRocq.PCUIC.Conversion Require PCUICComputationalNormalSound.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.Template Require Ast TemplateBasicAst.
From IL2 Require Import GIdx IL ILRed ILDecode ILMachine ILLazyMachine ILLazyDecode ILLazyInv ILLazyTyped Thunk.
From IL2 Require ILLazySound ILStepLemmas.
From MetaRocq.Lazy Require Import LazyGuard Red1aNb ValueTypedSubst ValueTyped ValueTypedReadback
  ValueTypedRowsEval ValueTypedRowsCase ValueTypedRowsIota ValueTypedFam ValueTypedMain ValueUnfold.
From MetaRocq.Lazy Require LazyFront LazyReflect OriginSyntactic OriginTyped StagedAgree LazyEngine.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Lazy Require Import ValueTypedInst.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
Import ListNotations.
Local Open Scope type_scope.
Local Arguments Thunk.force : simpl never.

(** ** One outer slot *)

Lemma subst_lift_outer s a t : subst0 (s ++ [a]) (lift 1 #|s| t) = subst0 s t.
Proof. rewrite subst_app_simpl. cbn [length]. f_equal. apply simpl_subst_k. reflexivity. Qed.

Section Outer.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}.
Context (decls : Ast.Env.global_declarations) (tbd : nat -> LazyFront.tables) (Ld : nat -> LazyFront.leaf -> Prop).

Local Abbreviation vty := (vty Σ decls tbd Ld).
Local Abbreviation vtys := (vtys Σ decls tbd Ld).
Local Abbreviation code_at := (code_at decls tbd Ld).

Lemma vtys_length {Γ vs s Δ} : vtys Γ vs s Δ -> #|s| = #|Δ| /\ #|vs| = #|Δ|.
Proof. induction 1; cbn; lia. Qed.

(** The environment extended by an outer slot: the old slots' types lifted over it. *)
Lemma vtys_snoc_outer {Γ vs s Δ u a na sA A} : vtys Γ vs s Δ -> vty Γ u a A ->
  vtys Γ (vs ++ [u]) (s ++ [a]) (lift_context 1 0 Δ ++ [vass na sA A]).
Proof.
  intros h hu. induction h as [|v vs b s Δ nb sB B h IH hv|v vs b s Δ nb sB d B h IH hv hd].
  - cbn. eapply vtys_ass; [constructor|]. rewrite subst_empty. exact hu.
  - rewrite lift_context_snoc. cbn [app]. eapply vtys_ass; [exact IH|].
    cbn. rewrite Nat.add_0_r, <- (proj1 (vtys_length h)), subst_lift_outer. exact hv.
  - rewrite lift_context_snoc. cbn [app]. eapply vtys_def; [exact IH| |].
    + cbn. rewrite Nat.add_0_r, <- (proj1 (vtys_length h)), subst_lift_outer. exact hv.
    + cbn. rewrite Nat.add_0_r, <- (proj1 (vtys_length h)), !subst_lift_outer. exact hd.
Qed.

(** A code under [d] slots is the code of the term lifted over one more outer slot. *)
Lemma code_at_shift_outer {Γ d c t0} : code_at Γ d c t0 -> code_at Γ (S d) c (lift 1 d t0).
Proof.
  intros [e [L N]]. unfold ValueTyped.code_at, tsd in *. rewrite OriginSyntactic.tred_trans_lift.
  split; [|split; [|exact N]].
  - rewrite e. symmetry. eapply LazyReflect.tr_lift; [apply LazyReflect.iclosed_tr|].
    intros j _. unfold LazyReflect.trv, LazyReflect.lvar.
    destruct (Nat.leb_spec d j), (Nat.ltb_spec j d), (Nat.ltb_spec (1 + j) (S d)), (Nat.ltb_spec j (S d));
      try lia; try reflexivity; do 3 f_equal; lia.
  - rewrite LazyReflect.lv_lift with (d2 := d); [exact L|].
    intros j. unfold LazyReflect.lvv, LazyReflect.lvar.
    destruct (Nat.leb_spec d j), (Nat.ltb_spec j d), (Nat.ltb_spec (1 + j) (S d)), (Nat.ltb_spec j (S d));
      try lia; try reflexivity; do 3 f_equal; lia.
Qed.

End Outer.

(** ** Views of a neutral value *)

Section Views.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}.
Context (decls : Ast.Env.global_declarations) (tbd : nat -> LazyFront.tables) (Ld : nat -> LazyFront.leaf -> Prop).

Local Abbreviation vty := (vty Σ decls tbd Ld).
Local Abbreviation vtys := (vtys Σ decls tbd Ld).
Local Abbreviation vatom := (vatom Σ decls tbd Ld).
Local Abbreviation vspine := (vspine Σ decls tbd Ld).
Local Abbreviation code_at := (code_at decls tbd Ld).

(** [vty_accu_view] keeping the code of an inductive atom. *)
Lemma vty_accu_view_at {Γ a args t A} : vty Γ (Taccu a args) t A ->
  (∑ ta sp, vatom Γ a ta × vspine Γ args sp × (t = mkApps ta sp))
  + (∑ g ind u, (a = TAid g) × code_at Γ 0 (Iatom g) (tInd ind u []))
  + (∑ r, a = TActor r).
Proof.
  intros h. remember (Taccu a args) as v eqn:ev. induction h; try discriminate ev; try exact (IHh ev).
  - injection ev as -> ->. left; left. do 2 eexists. split; [eassumption|split; [eassumption|reflexivity]].
  - injection ev; intros; subst. left; right. do 3 eexists. split; [reflexivity|eassumption].
  - injection ev; intros; subst. right. eexists. reflexivity.
Qed.

Lemma vatom_id_inv {Γ g ta} : vatom Γ (TAid g) ta ->
  ∑ A, (is_atom_term ta = true) × code_at Γ 0 (Iatom g) ta × (Σ ;;; Γ |- ta : A).
Proof. intros h. inversion h; subst. eexists. split; [eassumption|split; eassumption]. Qed.

Lemma vatom_fix_inv {Γ r fp ta} : vatom Γ (TAfix r fp) ta ->
  ∑ Tr tfp Tfp a, vty Γ r a.(aa_arg) Tr × vty Γ fp tfp Tfp × (ta = mkApps tfp [a]).
Proof. intros h. inversion h; subst. do 4 eexists. split; [eassumption|split; [eassumption|reflexivity]]. Qed.

Lemma vatom_proj_inv {Γ p sc ta} : vatom Γ (TAproj p sc) ta ->
  ∑ tsc T pr u pars sp, vty Γ sc tsc T × code_at Γ 1 (Iproj p (Irel 0)) (tProj pr u pars sp (tRel 0))
    × (ta = tProj pr u pars sp tsc).
Proof. intros h. inversion h; subst. do 6 eexists. split; [eassumption|split; [eassumption|reflexivity]]. Qed.

Lemma vatom_switch_inv {Γ ci pars pr sc brs rho ta} : vatom Γ (TAswitch ci pars pr sc brs rho) ta ->
  ∑ c Δ s t0 T tv Tv, vtys Γ rho s Δ × code_at Γ #|Δ| (Icase ci pars pr c brs) t0 × (Σ ;;; Γ ,,, Δ |- t0 : T)
    × vty Γ sc tv Tv × (ta = set_scrut (subst0 s t0) tv).
Proof.
  intros h. inversion h; subst. do 7 eexists.
  split; [eassumption|split; [eassumption|split; [eassumption|split; [eassumption|reflexivity]]]].
Qed.

End Views.

Lemma subst_lift_outer_k s a k t : subst (s ++ [a]) k (lift 1 (k + #|s|) t) = subst s k t.
Proof. rewrite subst_app_simpl. f_equal. apply simpl_subst_k. reflexivity. Qed.

Lemma map_subst_lift_outer_k s a k l : map (subst (s ++ [a]) k) (map (lift 1 (k + #|s|)) l) = map (subst s k) l.
Proof. induction l; cbn; [reflexivity|]. f_equal; [apply subst_lift_outer_k|exact IHl]. Qed.

(** The case's predicate and branches lifted over an outer slot, then substituted. *)
Lemma pred_subst_lift_outer s a p :
  map_predicate_k id (subst (s ++ [a])) 0 (map_predicate_k id (lift 1) #|s| p) = map_predicate_k id (subst s) 0 p.
Proof.
  destruct p; unfold map_predicate_k; cbn. f_equal.
  - exact (map_subst_lift_outer_k s a 0 _).
  - exact (map_subst_lift_outer_k s a 0 _).
  - rewrite Nat.add_0_r. exact (subst_lift_outer_k s a _ _).
Qed.

Lemma brs_subst_lift_outer s a brs :
  map_branches_k (subst (s ++ [a])) id 0 (map_branches_k (lift 1) id #|s| brs) = map_branches_k (subst s) id 0 brs.
Proof.
  induction brs as [|[ctx b] brs IH]; [reflexivity|]. cbn. f_equal; [|exact IH].
  unfold map_branch_k. cbn. f_equal. rewrite Nat.add_0_r. exact (subst_lift_outer_k s a _ _).
Qed.

(** ** The typed unfold *)

Section TypedUnfold.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ).
Context (decls : Ast.Env.global_declarations) (tbd : nat -> LazyFront.tables) (Ld : nat -> LazyFront.leaf -> Prop).
Hypothesis hNoBad : forall n, ~ Ld n LazyFront.Lbad.
Context (F : flags) (mr : mreadings).

Local Abbreviation vty := (vty Σ decls tbd Ld).
Local Abbreviation vtys := (vtys Σ decls tbd Ld).
Local Abbreviation vspine := (vspine Σ decls tbd Ld).
Local Abbreviation code_at := (code_at decls tbd Ld).
Local Abbreviation capply := (capply (Σ := Σ) decls tbd Ld).
Local Abbreviation ccase := (ValueTypedRowsCase.ccase (Σ := Σ) decls tbd Ld).
Local Abbreviation cproj := (ValueTypedRowsCase.cproj (Σ := Σ) decls tbd Ld).
Local Abbreviation conv Γ t u A := (cumulSpec0 typing Σ Γ Conv t u A).
Local Abbreviation rs := (rs (Σ := Σ)).

Hypothesis hshape : forall r, ctor_shape_ok (Σ := Σ) decls tbd Ld r (mr_npars mr r) (mr_arity mr r).
Hypothesis hproj : forall p r, proj_ok decls tbd Ld (mr_rd mr) p r.
Hypothesis hiota : iota_ok (Σ := Σ) decls tbd Ld mr.

Variables (dA : gidx -> bool) (Ft : flags) (glob : gidx -> il).
Hypothesis HFt_r : forall t u, ired_nb (mr_rd mr) glob F t u -> ired_nb (mr_rd mr) glob Ft t u.

Local Abbreviation twf := (ILLazyInv.twf_nb F dA Ft mr glob).
Local Abbreviation gtab_ok := (ILLazyInv.gtab_ok_nb F dA Ft mr glob).
Local Abbreviation eval := (eval F mr gr_none hk_none).
Local Abbreviation apply := (apply F mr gr_none hk_none).
Local Abbreviation unf := (ValueUnfold.unf F F mr).
Local Abbreviation gtyped_at := (ValueTypedMain.gtyped_at (Σ := Σ) decls tbd Ld).
Local Abbreviation fam Γ := (vfam (Σ := Σ) decls tbd Ld Γ).
Local Abbreviation rows Γ := (vrows wfΣ hInj decls tbd Ld hNoBad F mr hshape hproj hiota Γ).

Local Abbreviation vt_apply := (ValueTypedMain.vt_apply wfΣ hInj decls tbd Ld hNoBad F mr hshape hproj hiota dA Ft glob HFt_r).
Local Abbreviation vt_proj_dispatch :=
  (ValueTypedMain.vt_proj_dispatch wfΣ hInj decls tbd Ld hNoBad F mr hshape hproj hiota dA Ft glob HFt_r).
Local Abbreviation vt_force_val := (ValueTypedMain.vt_force_val wfΣ hInj decls tbd Ld hNoBad F mr hshape hproj hiota).
Local Abbreviation vty_typing := (@ValueTyped.vty_typing _ _ gcc Σ wfΣ hInj decls tbd Ld).
Local Abbreviation vty_retype := (@ValueTypedRowsEval.vty_retype _ _ gcc Σ wfΣ hInj decls tbd Ld).

Lemma twf_force_val {v} : twf v -> force_val v <> Tbot -> twf (force_val v).
Proof. intros h hn. exact (proj1 (ILLazySound.force_val_ok F dA Ft mr _ (ired_nb_refl (mr_rd mr) glob Ft) v h hn)). Qed.

Section AtGamma.
Context (Γ : context).
(** NF-PERF D: the deep step keeps well-formedness and the type, at a
    convertible witness ([VGUnfold1.vul_vty] for the lazy instance). *)
Variable (dp : tvalue -> tvalue).
Hypothesis Hdp : forall y t A, twf y -> vty Γ y t A -> dp y <> Tbot ->
  ∥ ∑ t', vty Γ (dp y) t' A × conv Γ t t' A ∥.
(** and, untyped, a well-formed reduct ([ValueUnfold.unf_sound_nb]'s
    deep-step hypothesis; [VGUnfold1.vdeep_sound_nb]). *)
Hypothesis Hdpn : forall y Y, twf y -> tdec y Y -> dp y <> Tbot ->
  twf (dp y) /\ exists U, tdec (dp y) U /\ ired_nb (mr_rd mr) glob Ft Y U.

(** A frame's scrutinee, unfolded then deep-stepped: typed at a
    convertible witness. *)
Lemma dp_compose sc sc' : twf sc' -> dp sc' <> Tbot ->
  (forall tv Tv, vty Γ sc tv Tv -> ∥ ∑ tv', vty Γ sc' tv' Tv × conv Γ tv tv' Tv ∥) ->
  forall tv Tv, vty Γ sc tv Tv -> ∥ ∑ tv', vty Γ (dp sc') tv' Tv × conv Γ tv tv' Tv ∥.
Proof.
  intros hw hne IH tv Tv h. destruct (IH tv Tv h) as [(t1 & h1 & c1)].
  destruct (Hdp sc' t1 Tv hw h1 hne) as [(t2 & h2 & c2)].
  constructor. exists t2. split; [exact h2|exact (conv_trans wfΣ c1 c2)].
Qed.

(** [vt_case_dispatch] with the side conditions at one scrutinee code and the row at another:
    [case_k] does not read the scrutinee code. *)
Lemma vt_case_dispatch_swap n G ci pars pr c1 c2 brs env args sc T R T' : gtab_ok G -> Forall twf env -> Forall twf args ->
  iclosed (length env) (Icase ci pars pr c1 brs) = true -> ifix_ok (Icase ci pars pr c1 brs) = true -> twf sc ->
  gtyped_at Γ G -> Σ ;;; Γ |- T : R -> rs Γ T T' -> ccase Γ ci pars pr c2 brs env sc args T' R -> tblock_ok sc ->
  case_dispatch F mr gr_none hk_none n G ci pars pr brs env args sc <> Tbot ->
  ∑ t', vty Γ (case_dispatch F mr gr_none hk_none n G ci pars pr brs env args sc) t' R × conv Γ T t' R.
Proof.
  intros hG he ha hc hf hsc hGt ht r hcc hb hn.
  exact (case_dispatch_typed_nb F dA Ft mr glob HFt_r (fam Γ) (rows Γ) n G ci pars pr c1 brs env args (T, R) sc hG hGt
           he ha hc hf hsc (vr_case_k wfΣ hInj decls tbd Ld F mr hiota Γ n G ci pars pr c2 brs env args (T, R) sc T' ht r hcc hb) hn).
Qed.

(** The switch row: the stored case code, weakened by the scrutinee's outer slot. *)
Lemma vt_unf_switch n G ci pars pr sc brs env args sc' t A : gtab_ok G -> gtyped_at Γ G ->
  Forall twf env -> Forall twf args -> switch_closed (length env) ci pars pr brs = true ->
  ifix_ok (Icase ci pars pr (Ictor gidx_first) brs) = true -> twf sc' ->
  vty Γ (Taccu (TAswitch ci pars pr sc brs env) args) t A ->
  (forall tv Tv, vty Γ sc tv Tv -> ∥ ∑ tv', vty Γ sc' tv' Tv × conv Γ tv tv' Tv ∥) ->
  force_val (eval n G (Icase ci pars pr (Irel (length env)) brs) (env ++ [sc']) args) <> Tbot ->
  ∥ ∑ t', vty Γ (force_val (eval n G (Icase ci pars pr (Irel (length env)) brs) (env ++ [sc']) args)) t' A
    × conv Γ t t' A ∥.
Proof.
  intros hG hGt he ha hcl hfx hsc' hv IHsc hne.
  pose proof (ht := vty_typing hv).
  destruct (vty_accu_view_at decls tbd Ld hv) as [[(ta & sp & hva & hsp & ->)|(g & ind & u & eg & _)]|(r & er)];
    [|discriminate eg|discriminate er].
  destruct (vatom_switch_inv decls tbd Ld hva) as (c & Δ & s & t0 & T & tv & Tv & hs & hc & ht0 & htv & ->).
  destruct (code_case_sub decls tbd Ld hc) as (ci0 & p0 & c0 & brs0 & -> & _).
  cbn [subst set_scrut] in ht |- *.
  set (P := map_predicate_k id (subst s) 0 p0) in *. set (BR := map_branches_k (subst s) id 0 brs0) in *.
  destruct (PCUICAnnotatedSpine.annotated_mkApps_head ht) as [U hK].
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.annotated_case_parts hK) as (ps & md & idl & _ & _ & hI & _).
  set (I := tInd ci0.(ci_ind) P.(puinst) (P.(pparams) ++ P.(pindices))) in hI.
  destruct (IHsc tv I (vty_retype htv hI)) as [(tv' & hsc1 & cv1)].
  (* the fuel: two steps to read the scrutinee slot *)
  destruct n as [|n]; [exfalso; apply hne; rewrite ILLazyMachine.M.eval_0; reflexivity|].
  rewrite ILLazyTyped.eval_case_S_disp in hne |- *.
  destruct n as [|n]; [exfalso; apply hne; rewrite ILLazyMachine.M.eval_0; reflexivity|].
  assert (ei : inth (length env) (env ++ [sc']) = Some sc').
  { rewrite ILStepLemmas.inth_nth_error, nth_error_app2, Nat.sub_diag by lia. reflexivity. }
  rewrite ILLazyMachine.M.eval_rel_S, ei, ILLazyMachine.M.apply_nil in hne |- *.
  destruct (is_bot (force_val sc')) eqn:Eb; [exfalso; apply hne; reflexivity|].
  pose proof (hne1 := ILLazySound.force_val_bot _ hne).
  destruct (vt_force_val Γ sc' tv' I hsc1 (ILLazySound.is_bot_false _ Eb)) as (tv2 & hsc2 & cv2).
  pose proof (cvt := conv_trans wfΣ cv1 cv2).
  (* the outer slot *)
  destruct (PCUICAnnotatedTypingBoundary.annotated_typing_boundary (wfΣ := wfΣ) hI) as [sI hsI].
  set (na := {| binder_name := nAnon; binder_relevance := relevance_of_sort sI |}).
  pose proof (hs' := vtys_snoc_outer decls tbd Ld (na := na) (sA := sI) hs hsc1).
  assert (hwf : wf_local Σ (Γ ,,, [vass na sI I])).
  { apply All_local_env_snoc; [exact (typing_wf_local hI)|]. exact (tt, (sI; (hsI, conj eq_refl eq_refl))). }
  pose proof (hl := PCUICWeakeningTyp.weakening_typing (wfΣ := wfΣ) (Γ := Γ) (Γ' := Δ) (Γ'' := [vass na sI I]) hwf ht0).
  pose proof (hc' := code_at_shift_outer decls tbd Ld hc).
  cbn [lift length] in hl, hc'.
  assert (eΓ : Γ ,,, [vass na sI I] ,,, lift_context 1 0 Δ = Γ ,,, (lift_context 1 0 Δ ++ [vass na sI I])).
  { unfold app_context. rewrite app_assoc. reflexivity. }
  rewrite eΓ in hl.
  assert (eΔ : #|lift_context 1 0 Δ ++ [vass na sI I]| = S #|Δ|).
  { rewrite length_app, lift_context_length. cbn. lia. }
  rewrite <- eΔ in hc'.
  pose proof (eS := proj1 (vtys_length decls tbd Ld hs)).
  (* the row *)
  set (T' := mkApps (tCase ci0 P tv2 BR) sp).
  assert (r : rs Γ (mkApps (tCase ci0 P tv BR) sp) T').
  { exact (mkApps_rs wfΣ (OriginTyped.case_scr_sound wfΣ Γ ci0 P tv tv2 BR (rs_of_conv wfΣ cvt))
             (ValueTypedRowsEval.spine_rel_refl Γ sp)). }
  assert (hcc : ccase Γ ci pars pr c brs (env ++ [sc']) (force_val sc') args T' A).
  { exists (lift_context 1 0 Δ ++ [vass na sI I]), (s ++ [tv']), ci0,
      (map_predicate_k id (lift 1) #|Δ| p0), (lift 1 #|Δ| c0), (map_branches_k (lift 1) id #|Δ| brs0),
      (lift 1 #|Δ| T), tv2, I, sp.
    split; [exact hs'|split; [exact hc'|split; [exact hl|split; [exact hsc2|split; [exact hsp|split]]]]].
    - unfold T'. rewrite <- eS, pred_subst_lift_outer, brs_subst_lift_outer. reflexivity.
    - exact (snd (ValueTypedRowsEval.rs_typing wfΣ r ht)). }
  assert (hc1 : iclosed (length (env ++ [sc'])) (Icase ci pars pr (Irel (length env)) brs) = true).
  { rewrite length_app, Nat.add_comm. apply iclosed_switch_snoc. exact hcl. }
  assert (hf1 : ifix_ok (Icase ci pars pr (Irel (length env)) brs) = true).
  { rewrite ILLazySound.ifix_ok_case_scr, hfx. reflexivity. }
  assert (he' : Forall twf (env ++ [sc'])) by (apply List.Forall_app; split; [exact he|constructor; [exact hsc'|constructor]]).
  destruct (vt_case_dispatch_swap (S n) G ci pars pr (Irel (length env)) c brs (env ++ [sc']) args (force_val sc')
              _ A T' hG he' ha hc1 hf1 (twf_force_val hsc' (ILLazySound.is_bot_false _ Eb)) hGt ht r hcc
              (ValueTypedFam.tblock_ok_vty decls tbd Ld Γ hsc2) hne1) as (t1 & h1 & c1).
  destruct (vt_force_val Γ _ t1 A h1 hne) as (t2 & h2 & c2).
  constructor. exists t2. split; [exact h2|exact (conv_trans wfΣ c1 c2)].
Qed.

(** The projection row. *)
Lemma vt_unf_proj n G p sc args sc' t A : gtab_ok G -> gtyped_at Γ G -> Forall twf args -> twf sc' ->
  vty Γ (Taccu (TAproj p sc) args) t A ->
  (forall tv Tv, vty Γ sc tv Tv -> ∥ ∑ tv', vty Γ sc' tv' Tv × conv Γ tv tv' Tv ∥) ->
  force_val (eval n G (Iproj p (Irel 0)) [sc'] args) <> Tbot ->
  ∥ ∑ t', vty Γ (force_val (eval n G (Iproj p (Irel 0)) [sc'] args)) t' A × conv Γ t t' A ∥.
Proof.
  intros hG hGt ha hsc' hv IHsc hne.
  pose proof (ht := vty_typing hv).
  destruct (vty_accu_view_at decls tbd Ld hv) as [[(ta & sp & hva & hsp & ->)|(g & ind & u & eg & _)]|(r & er)];
    [|discriminate eg|discriminate er].
  destruct (vatom_proj_inv decls tbd Ld hva) as (tsc & T & pr & u & pars & sr & htsc & hc & ->).
  destruct (IHsc tsc T htsc) as [(tv' & hsc1 & cv1)].
  destruct n as [|n]; [exfalso; apply hne; rewrite ILLazyMachine.M.eval_0; reflexivity|].
  rewrite ILLazyTyped.eval_proj_S_disp in hne |- *.
  destruct n as [|n]; [exfalso; apply hne; rewrite ILLazyMachine.M.eval_0; reflexivity|].
  assert (ei : inth 0 [sc'] = Some sc') by reflexivity.
  rewrite ILLazyMachine.M.eval_rel_S, ei, ILLazyMachine.M.apply_nil in hne |- *.
  destruct (is_bot (force_val sc')) eqn:Eb; [exfalso; apply hne; reflexivity|].
  pose proof (hne1 := ILLazySound.force_val_bot _ hne).
  destruct (vt_force_val Γ sc' tv' T hsc1 (ILLazySound.is_bot_false _ Eb)) as (tv2 & hsc2 & cv2).
  pose proof (cvt := conv_trans wfΣ cv1 cv2).
  set (T' := mkApps (tProj pr u pars sr tv2) sp).
  assert (r : rs Γ (mkApps (tProj pr u pars sr tsc) sp) T').
  { exact (mkApps_rs wfΣ (OriginTyped.proj_c_sound wfΣ Γ pr u pars sr tsc tv2 (rs_of_conv wfΣ cvt))
             (ValueTypedRowsEval.spine_rel_refl Γ sp)). }
  assert (hcp : cproj Γ p (force_val sc') args T' A).
  { exists pr, u, pars, sr, tv2, T, sp.
    split; [exact hsc2|split; [exact hc|split; [exact hsp|split; [reflexivity|]]]].
    exact (snd (ValueTypedRowsEval.rs_typing wfΣ r ht)). }
  destruct (vt_proj_dispatch Γ (S n) G p args (force_val sc') _ A T' hG ha
              (twf_force_val hsc' (ILLazySound.is_bot_false _ Eb)) hGt ht r hcp hne1) as (t1 & h1 & c1).
  destruct (vt_force_val Γ _ t1 A h1 hne) as (t2 & h2 & c2).
  constructor. exists t2. split; [exact h2|exact (conv_trans wfΣ c1 c2)].
Qed.

(** The δ row: the atom's typed table slot, forced, applied. *)
Lemma vt_unf_delta n G g args t A : gtab_ok G -> gtyped_at Γ G -> Forall twf args -> twf (bget G g) ->
  f_delta F g = true -> (forall ind u, code_at Γ 0 (Iatom g) (tInd ind u []) -> f_delta F g = false) ->
  vty Γ (Taccu (TAid g) args) t A ->
  force_val (apply n G (bget G g) args) <> Tbot ->
  ∑ t', vty Γ (force_val (apply n G (bget G g) args)) t' A × conv Γ t t' A.
Proof.
  intros hG hGt ha hbw hd hnind hv hne.
  pose proof (ht := vty_typing hv).
  destruct (vty_accu_view_at decls tbd Ld hv) as [[(ta & sp & hva & hsp & ->)|(g0 & ind & u & eg & hci)]|(r & er)];
    [|injection eg as <-; rewrite (hnind _ _ hci) in hd; discriminate hd|discriminate er].
  destruct (vatom_id_inv decls tbd Ld hva) as (A0 & hat & hc & hta).
  unfold bget in hbw, hne |- *. destruct (gget G g) as [s|] eqn:Es;
    [|exfalso; apply hne; rewrite (ILLazySound.apply_bot F mr); reflexivity].
  pose proof (hs := fst (hGt g s Es) ta A0 hat hc hta).
  assert (hfs : force_val s <> Tbot).
  { intros e. apply hne. rewrite e, (ILLazySound.apply_bot F mr). reflexivity. }
  destruct (vt_force_val Γ s ta A0 hs hfs) as (t1 & h1 & c1).
  destruct (capply_conv wfΣ decls tbd Ld h1 c1 hsp ht) as (T' & hca & r).
  destruct (vt_apply Γ n G (force_val s) args T' A hG hbw ha hGt hca (ILLazySound.force_val_bot _ hne))
    as (t2 & h2 & c2).
  destruct (vt_force_val Γ _ t2 A h2 hne) as (t3 & h3 & c3).
  exists t3. split; [exact h3|exact (conv_trans wfΣ (r A ht) (conv_trans wfΣ c2 c3))].
Qed.

(** The fix row: the fixpoint re-applied to its pre-arguments, the unfolded recursive argument,
    and the stack. *)
Lemma vt_unf_fix n G r fn pre args r' t A : gtab_ok G -> gtyped_at Γ G ->
  twf fn -> Forall twf pre -> Forall twf args -> twf r' ->
  vty Γ (Taccu (TAfix r (Tpap fn pre true)) args) t A ->
  (forall tv Tv, vty Γ r tv Tv -> ∥ ∑ tv', vty Γ r' tv' Tv × conv Γ tv tv' Tv ∥) ->
  force_val (apply n G fn (pre ++ r' :: args)) <> Tbot ->
  ∥ ∑ t', vty Γ (force_val (apply n G fn (pre ++ r' :: args))) t' A × conv Γ t t' A ∥.
Proof.
  intros hG hGt hfn hpre ha hr' hv IHr hne.
  pose proof (ht := vty_typing hv).
  destruct (vty_accu_view_at decls tbd Ld hv) as [[(ta & sp & hva & hsp & ->)|(g & ind & u & eg & _)]|(r0 & er)];
    [|discriminate eg|discriminate er].
  destruct (vatom_fix_inv decls tbd Ld hva) as (Tr & tfp & Tfp & a & hr & hfp & ->).
  destruct (vty_pap_view hfp) as (tf & Tf & spine & hf & hps & ->).
  rewrite <- !mkApps_app in ht |- *. cbn [app] in ht |- *.
  assert (harg : Σ ;;; Γ |- a.(aa_arg) : a.(aa_dom)).
  { assert (e : spine ++ a :: sp = (spine ++ [a]) ++ sp) by (rewrite <- app_assoc; reflexivity).
    pose proof (ht' := ht). rewrite e, mkApps_app in ht'.
    destruct (PCUICAnnotatedSpine.annotated_mkApps_head ht') as [U hU].
    rewrite mkApps_app in hU. cbn [mkApps mkApp] in hU.
    exact (PCUICAnnotatedSpine.annotated_app_argument hU). }
  destruct (IHr _ _ (vty_retype hr harg)) as [(x & hx & cx)].
  set (sp2 := spine ++ set_arg a x :: sp).
  assert (hsp2 : vspine Γ (pre ++ r' :: args) sp2).
  { exact (ValueTypedRowsEval.vspine_app decls tbd Ld hps (ltac:(constructor; [exact hx|exact hsp]) : vspine Γ (r' :: args) (set_arg a x :: sp))). }
  assert (rr : rs Γ (mkApps tf (spine ++ a :: sp)) (mkApps tf sp2)).
  { apply (mkApps_rs wfΣ (rs_refl Γ tf)). apply All2_app; [exact (ValueTypedRowsEval.spine_rel_refl Γ spine)|].
    constructor; [exists x; split; [reflexivity|exact (rs_of_conv wfΣ cx)]|exact (ValueTypedRowsEval.spine_rel_refl Γ sp)]. }
  assert (hca : capply Γ fn (pre ++ r' :: args) (mkApps tf sp2) A).
  { exists tf, Tf, sp2. split; [exact hf|split; [exact hsp2|split; [reflexivity|]]].
    exact (snd (ValueTypedRowsEval.rs_typing wfΣ rr ht)). }
  assert (ha' : Forall twf (pre ++ r' :: args)) by (apply List.Forall_app; split; [exact hpre|constructor; assumption]).
  destruct (vt_apply Γ n G fn _ _ A hG hfn ha' hGt hca (ILLazySound.force_val_bot _ hne)) as (t2 & h2 & c2).
  destruct (vt_force_val Γ _ t2 A h2 hne) as (t3 & h3 & c3).
  constructor. exists t3. split; [exact h3|exact (conv_trans wfΣ (rr A ht) (conv_trans wfΣ c2 c3))].
Qed.

(** The typed unfold: a stepped, non-[Tbot] unfold of a typed value is typed at the same type, its
    term convertible to the original one.  [HδInd]: an atom whose code is an inductive is opaque
    (the δ row needs the atom's slot at its own term). *)
Theorem vt_unf (HδInd : forall g ind u, code_at Γ 0 (Iatom g) (tInd ind u []) -> f_delta F g = false) n G :
  gtab_ok G -> gtyped_at Γ G -> forall v t A w, twf v -> vty Γ v t A -> unf G dp n G v = Some w -> w <> Tbot ->
  ∥ ∑ t', vty Γ w t' A × conv Γ t t' A ∥.
Proof.
  intros hG hGt. pose proof (hbt := ValueUnfold.gtab_bt_ok_nb glob F F dA Ft mr G hG).
  pose proof (Hsnd := fun n0 v0 X0 w0 => ValueUnfold.unf_sound_nb (mr_rd mr) glob F F dA Ft mr G eq_refl HFt_r dp hbt Hdpn n0 G v0 X0 w0 hG).
  fix IH 1. intros v t A w hw hv E hne.
  pose proof (hd := vty_tdec wfΣ hv).
  destruct v as [t0 rho|f args skip|mfix rho i|[[og p] e] th|r np bt0 prho fs|na vA vB|a args|];
    cbn [ValueUnfold.unf] in E; try discriminate.
  - (* a thunk *)
    apply ILLazySound.Some_inj in E. subst w.
    destruct (vty_thunk_view wfΣ hInj decls tbd Ld hv) as [eb|r]; [contradiction|exact (sq r)].
  - assert (hargs : Forall twf args) by (inversion hw; assumption).
    destruct a as [g|r|v0|na d A0 b env|r fp|p sc|ci pars pr sc brs env|v0]; try discriminate.
    + (* δ *)
      destruct (f_delta F g) eqn:Ed; [|discriminate]. injection E as <-.
      assert (hb0 : bget G g <> Tbot).
      { intros E0. apply hne. rewrite E0, (ILLazySound.apply_bot F mr). reflexivity. }
      exact (sq (vt_unf_delta n G g args t A hG hGt hargs (proj1 (hbt g Ed hb0)) Ed (HδInd g) hv hne)).
    + (* a fixpoint blocked on its recursive argument *)
      destruct fp as [| f pre [|] | | | | | |]; try discriminate.
      destruct (ValueUnfold.unf F F mr G dp n G r) as [r'|] eqn:Er; [|discriminate].
      destruct (is_bot r') eqn:Eb; [injection E as <-; contradiction|].
      destruct (is_bot (dp r')) eqn:Eb2; [injection E as <-; contradiction|]. injection E as <-.
      assert (hx : twf r /\ twf f /\ Forall twf pre /\ twf r' /\ twf (dp r')).
      { inversion hw as [| | | | | |a' args' ha _]; subst.
        inversion ha as [| | | |r0 mfix rho i pre0 d0 Hr Hfn Hpre Ed Hlen Hst| | |]; subst.
        inversion hd as [| | | | | | |a' args' ta ts hda hts]; subst.
        inversion hda as [| | | |r0 fp0 tr tfp Hdr Hdfp| | |]; subst.
        refine (conj Hr (conj Hfn (conj Hpre _))).
        destruct (Hsnd n r tr r' Hr Hdr Er (ILLazySound.is_bot_false _ Eb)) as (Hw1 & U & HU & _).
        exact (conj Hw1 (proj1 (Hdpn r' U Hw1 HU (ILLazySound.is_bot_false _ Eb2)))). }
      destruct hx as (Hr & Hfn & Hpre & hr' & hr2).
      exact (vt_unf_fix n G r f pre args (dp r') t A hG hGt Hfn Hpre hargs hr2 hv
               (dp_compose r r' hr' (ILLazySound.is_bot_false _ Eb2)
                  (fun tv Tv h => IH r tv Tv r' Hr h Er (ILLazySound.is_bot_false _ Eb))) hne).
    + (* a projection *)
      destruct (ValueUnfold.unf F F mr G dp n G sc) as [sc'|] eqn:Esc; [|discriminate].
      destruct (is_bot sc') eqn:Eb; [injection E as <-; contradiction|].
      destruct (is_bot (dp sc')) eqn:Eb2; [injection E as <-; contradiction|]. injection E as <-.
      assert (hx : twf sc /\ twf sc' /\ twf (dp sc')).
      { inversion hw as [| | | | | |a' args' ha _]; subst.
        inversion ha as [| | | | |p0 sc0 Hsc Hnt Hpf| |]; subst.
        inversion hd as [| | | | | | |a' args' ta ts hda hts]; subst.
        inversion hda as [| | | | |p0 sc0 tsc Hdsc| |]; subst.
        refine (conj Hsc _).
        destruct (Hsnd n sc tsc sc' Hsc Hdsc Esc (ILLazySound.is_bot_false _ Eb)) as (Hw1 & U & HU & _).
        exact (conj Hw1 (proj1 (Hdpn sc' U Hw1 HU (ILLazySound.is_bot_false _ Eb2)))). }
      destruct hx as (Hsc & hsc' & hsc2).
      exact (vt_unf_proj n G p sc args (dp sc') t A hG hGt hargs hsc2 hv
               (dp_compose sc sc' hsc' (ILLazySound.is_bot_false _ Eb2)
                  (fun tv Tv h => IH sc tv Tv sc' Hsc h Esc (ILLazySound.is_bot_false _ Eb))) hne).
    + (* a match *)
      destruct (ValueUnfold.unf F F mr G dp n G sc) as [sc'|] eqn:Esc; [|discriminate].
      destruct (is_bot sc') eqn:Eb; [injection E as <-; contradiction|].
      destruct (is_bot (dp sc')) eqn:Eb2; [injection E as <-; contradiction|]. injection E as <-.
      assert (hx : twf sc /\ (twf sc' /\ twf (dp sc')) /\ Forall twf env /\ switch_closed (length env) ci pars pr brs = true
                   /\ ifix_ok (Icase ci pars pr (Ictor gidx_first) brs) = true).
      { inversion hw as [| | | | | |a' args' ha _]; subst.
        inversion ha as [| | | | | |ci0 pars0 pr0 sc0 brs0 env0 Hsc Hnt Hio Henv Hcl Hfx|]; subst.
        inversion hd as [| | | | | | |a' args' ta ts hda hts]; subst.
        inversion hda as [| | | | | |ci0 pars0 pr0 sc0 brs0 env0 tsc es Hdsc Hes Hcl'|]; subst.
        refine (conj Hsc (conj _ (conj Henv (conj Hcl Hfx)))).
        destruct (Hsnd n sc tsc sc' Hsc Hdsc Esc (ILLazySound.is_bot_false _ Eb)) as (Hw1 & U & HU & _).
        exact (conj Hw1 (proj1 (Hdpn sc' U Hw1 HU (ILLazySound.is_bot_false _ Eb2)))). }
      destruct hx as (Hsc & (hsc' & hsc2) & Henv & Hcl & Hfx).
      exact (vt_unf_switch n G ci pars pr sc brs env args (dp sc') t A hG hGt Henv hargs Hcl Hfx hsc2 hv
               (dp_compose sc sc' hsc' (ILLazySound.is_bot_false _ Eb2)
                  (fun tv Tv h => IH sc tv Tv sc' Hsc h Esc (ILLazySound.is_bot_false _ Eb))) hne).
Qed.

End AtGamma.
End TypedUnfold.

(** ** The loaded instance

    [vt_unf] at the loaded program's tables, readings and checks ([ValueTypedInst]'s
    [LoadedMain]); [HδInd] from the front's indexing ([loaded_HδInd_F]). *)

Section LoadedUnfold.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) {decls : Ast.Env.global_declarations} (agree : StagedAgree.env_agree Σ.1.(declarations) decls).
Variables (n : nat) (Γ0 : context) (goal : Ast.term) (P0 : LazyFront.lazy_prog).
Hypothesis Er : LazyEngine.reduce_front n decls (trans_local Γ0) goal = Some P0.
Hypothesis wfΓ0 : wf_local Σ Γ0.

Local Abbreviation ltbd := (itbd (trans_local Γ0) P0).
Local Abbreviation lLd := (iLd (trans_local Γ0) P0).
Local Abbreviation mr0 := (LazyFront.lp_mr P0).
Local Abbreviation vty := (ValueTyped.vty Σ decls ltbd lLd).
Local Abbreviation conv Γ t u A := (cumulSpec0 typing Σ Γ Conv t u A).

Variables (F : flags) (dA : gidx -> bool) (Ft : flags) (glob : gidx -> il).
Hypothesis HFle : forall g, f_delta F g = true -> f_delta (LazyFront.lp_F P0) g = true.
Hypothesis HFt_r : forall t u, ired_nb (mr_rd mr0) glob F t u -> ired_nb (mr_rd mr0) glob Ft t u.

Local Abbreviation twf := (ILLazyInv.twf_nb F dA Ft mr0 glob).
Local Abbreviation gtab_ok := (ILLazyInv.gtab_ok_nb F dA Ft mr0 glob).
Local Abbreviation gtyped_at := (ValueTypedMain.gtyped_at (Σ := Σ) decls ltbd lLd).

Let FF := loaded_FF n Γ0 goal P0 Er.
Let lNoBad : forall k, ~ lLd k LazyFront.Lbad := inst_hNoBad (trans_local Γ0) P0.
Let lshape r : ctor_shape_ok (Σ := Σ) decls ltbd lLd r (mr_npars mr0 r) (mr_arity mr0 r) :=
  inst_ctor_shape_ok wfΣ decls agree (trans_local Γ0) goal P0 FF r.
Let lproj p r : proj_ok decls ltbd lLd (mr_rd mr0) p r := inst_proj_ok decls (trans_local Γ0) goal P0 FF p r.
Let liota : iota_ok (Σ := Σ) decls ltbd lLd mr0 := loaded_iota_ok wfΣ agree n Γ0 goal P0 Er wfΓ0.

Theorem loaded_vt_unf Γ dp m G v t A w :
  (forall y t A, twf y -> vty Γ y t A -> dp y <> Tbot -> ∥ ∑ t', vty Γ (dp y) t' A × conv Γ t t' A ∥) ->
  (forall y Y, twf y -> tdec y Y -> dp y <> Tbot -> twf (dp y) /\ exists U, tdec (dp y) U /\ ired_nb (mr_rd mr0) glob Ft Y U) ->
  gtab_ok G -> gtyped_at Γ G -> twf v -> vty Γ v t A ->
  ValueUnfold.unf F F mr0 G dp m G v = Some w -> w <> Tbot ->
  ∥ ∑ t', vty Γ w t' A × conv Γ t t' A ∥.
Proof.
  intros Hdp Hdpn hG hGt. exact (vt_unf wfΣ hInj decls ltbd lLd lNoBad F mr0 lshape lproj liota dA Ft glob HFt_r Γ dp Hdp Hdpn
    (loaded_HδInd_F n Γ0 goal P0 Er F HFle Γ) m G hG hGt v t A w).
Qed.

End LoadedUnfold.
