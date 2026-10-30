(* Distributed under the terms of the MIT license. *)
(** * ValueTypedWeaken.v — [vty] under weakening and context conversion (W-PLAN §3.5, packet W0)

    - [vty_lift]: a value built at [Γ] is a value at [Γ ,,, Ξ] with its structural term lifted
      (the Domain's [H_wit_lift]).  The value is unchanged: the codes name the context's variables by
      atoms ([AHyp] at the depth of [Γ]); the tables at depth [#|Γ ,,, Ξ|] name them by
      [AHyp (j + #|Ξ|)] ([ValueDepth.tb_at_shift], [tr_lift2], [lv_lift_sh]).  Hypotheses: the
      tables family shifts ([tbd_shift]) and the leaf family follows ([Ld_shift]) from the loaded
      depth [k0] on — [vtbd]/[vL] of the instances ([ValueDepth.tb_at], [L_at]): [tb_at_shift_ok].
    - [vty_ctx_conv]: a value at [Γ] is a value at any [Γ'] of the same length with [Γ' ≤ Γ]
      (context cumulativity; [rep_c]'s [Γr]). *)

From Stdlib Require Import List Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICLiftSubst
  PCUICAnnotatedSpine PCUICAlphaAdmissible PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp PCUICWeakeningTyp PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require Import GIdx IL ILDecode ILMachine ILLazyMachine ILLazyDecode ILLazyInv Thunk.
From MetaRocq.Lazy Require Import LazyGuard Red1aNb ValueTypedSubst ValueTyped ValueTypedReadback.
From MetaRocq.Lazy Require LazyFront LazyReflect OriginSyntactic ValueDepth LazyFrontEnv.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
Import ListNotations.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma lift_mkApps n k t l :
  lift n k (mkApps t l) = mkApps (lift n k t) (map (map_annot_k (lift n) k) l).
Proof. revert t; induction l as [|a l IH]; intros t; [reflexivity|]. cbn [mkApps map]. rewrite IH. reflexivity. Qed.

(** ** Readback facts: lengths, casts along index equations, [lift] through [drop_lams_t] and [fix_subst] *)

Lemma drop_lams_t_lift n k m t : k <= lam_arity t -> drop_lams_t k (lift n m t) = lift n (k + m) (drop_lams_t k t).
Proof.
  induction k as [|k IH] in m, t |- *; intros hk; [reflexivity|].
  destruct t; cbn [lam_arity] in hk; try lia. cbn [lift drop_lams_t]. rewrite IH by lia. f_equal. lia.
Qed.

Lemma lift_fix_subst n k mfix0 :
  map (lift n k) (fix_subst mfix0) = fix_subst (map (map_def (lift n k) (lift n (#|mfix0| + k))) mfix0).
Proof.
  rewrite !fix_subst_pre, length_map.
  assert (gen : forall m, map (lift n k) (pre mfix0 m) = pre (map (map_def (lift n k) (lift n (#|mfix0| + k))) mfix0) m).
  { induction m as [|m IH]; [reflexivity|]. cbn [pre map]. rewrite IH. reflexivity. }
  apply gen.
Qed.

(** The λ-nest of a pap head, weakened. *)
Definition lift_fun (n : nat) (o : option (term * list term)) : option (term * list term) :=
  match o with Some (b, env) => Some (lift n #|env| b, map (lift0 n) env) | None => None end.

(** The readback of a constructor, its components folded ([simpl] refolds the mutual block). *)
Ltac rb_simpl := try simpl rb; try simpl rbfun; try simpl rbapp; try simpl rba; try simpl rbs;
  try simpl rbsp; try simpl rbargs; cbn [lift_fun].

Section RbFacts.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}.
Context {decls : Ast.Env.global_declarations} {tbd : nat -> LazyFront.tables} {Ld : nat -> LazyFront.leaf -> Prop}.

Local Abbreviation vty := (vty Σ decls tbd Ld).
Local Abbreviation vtys := (vtys Σ decls tbd Ld).
Local Abbreviation vatom := (vatom Σ decls tbd Ld).
Local Abbreviation vspine := (vspine Σ decls tbd Ld).

Lemma rbs_length {Γ vs s Δ} (h : vtys Γ vs s Δ) : #|rbs h| = #|s|.
Proof. induction h; cbn [rbs length]; congruence. Qed.

Lemma rbsp_length {Γ vs spine} (h : vspine Γ vs spine) : #|rbsp h| = #|vs|.
Proof. induction h; cbn [rbsp length]; congruence. Qed.

(** A β-bound pap head enters at least as many λs as the spine has arguments ([code_drop]). *)
Lemma rbfun_lam_arity {Γ f tf Tf} (h : vty Γ f tf Tf) args skip b env :
  pap_beta f args skip = true -> rbfun h = Some (b, env) -> #|args| <= lam_arity b.
Proof.
  induction h; cbn [rbfun]; intros hp hr; try discriminate hr.
  - injection hr as <- _. destruct skip; [discriminate hp|]. cbn [pap_beta] in hp. apply Nat.ltb_lt in hp.
    exact (snd (code_drop Γ #|args| c t0 #|Δ| (proj1 c0) ltac:(lia))).
  - destruct skip; [|discriminate hp]. cbn [pap_beta] in hp.
    destruct (nth_error mfix i) as [dd|] eqn:hdd; [|discriminate hp]. apply andb_prop in hp as [_ hp]. apply Nat.ltb_lt in hp.
    destruct (code_fix_comp c hdd) as (d0 & hd0 & _ & eb & _). rewrite hd0 in hr. injection hr as <- _.
    exact (snd (code_drop Γ #|args| (fd_body dd) (dbody d0) _ eb ltac:(lia))).
  - exact (IHh hp hr).
Qed.

Definition vty_cast {Γ v t t' A A'} (h : vty Γ v t A) (e1 : t = t') (e2 : A = A') : vty Γ v t' A' :=
  match e1 in _ = x return vty Γ v x A' with
  | eq_refl => match e2 in _ = y return vty Γ v t y with eq_refl => h end
  end.

Definition vatom_cast {Γ a t t'} (h : vatom Γ a t) (e : t = t') : vatom Γ a t' :=
  match e in _ = x return vatom Γ a x with eq_refl => h end.

Definition vtys_cast {Γ vs s Δ Δ'} (h : vtys Γ vs s Δ) (e : Δ = Δ') : vtys Γ vs s Δ' :=
  match e in _ = x return vtys Γ vs s x with eq_refl => h end.

Lemma rb_cast {Γ v t t' A A'} (h : vty Γ v t A) (e1 : t = t') (e2 : A = A') : rb (vty_cast h e1 e2) = rb h.
Proof. destruct e1, e2. reflexivity. Qed.

Lemma rbfun_cast {Γ v t t' A A'} (h : vty Γ v t A) (e1 : t = t') (e2 : A = A') : rbfun (vty_cast h e1 e2) = rbfun h.
Proof. destruct e1, e2. reflexivity. Qed.

Lemma rbapp_cast {Γ v t t' A A'} (h : vty Γ v t A) (e1 : t = t') (e2 : A = A') : rbapp (vty_cast h e1 e2) = rbapp h.
Proof. destruct e1, e2. reflexivity. Qed.

Lemma rba_cast {Γ a t t'} (h : vatom Γ a t) (e : t = t') : rba (vatom_cast h e) = rba h.
Proof. destruct e. reflexivity. Qed.

Lemma rbs_cast {Γ vs s Δ Δ'} (h : vtys Γ vs s Δ) (e : Δ = Δ') : rbs (vtys_cast h e) = rbs h.
Proof. destruct e. reflexivity. Qed.

(** A thunk over the empty environment reads back to its index (a [goal_holds] thunk). *)
Lemma rbs_nil {Γ vs s Δ} (hs : vtys Γ vs s Δ) : vs = [] -> rbs hs = s.
Proof. destruct hs; intros E; [reflexivity|discriminate E|discriminate E]. Qed.

Lemma rb_thunk_nil {Γ v t A} (h : vty Γ v t A) : forall og p th, v = Tthunk (og, p, []) th -> rb h = t.
Proof.
  induction h; intros og0 p0 th0 E; try discriminate E.
  - injection E as _ _ -> _. rb_simpl. rewrite (rbs_nil v eq_refl). reflexivity.
  - reflexivity.
  - exact (IHh _ _ _ E).
Qed.

End RbFacts.

Section Lift.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).
Context {decls : Ast.Env.global_declarations} {tbd : nat -> LazyFront.tables} {Ld : nat -> LazyFront.leaf -> Prop}.
Context (HE : LazyFrontEnv.env_ok decls) (k0 : nat).
Hypothesis tbd_shift : forall k m, k0 <= k ->
  ValueDepth.tb_agree (tbd (m + k)) (tbd k) /\ ValueDepth.lift_all (tbd (m + k)) (tbd k) m 0 0 0.
Hypothesis Ld_shift : forall k m l, k0 <= k -> Ld k l -> Ld (m + k) (ValueDepth.lsh m l).

Local Abbreviation vty := (vty Σ decls tbd Ld).
Local Abbreviation vtys := (vtys Σ decls tbd Ld).
Local Abbreviation vatom := (vatom Σ decls tbd Ld).
Local Abbreviation vspine := (vspine Σ decls tbd Ld).
Local Abbreviation vargs := (vargs Σ decls tbd Ld).
Local Abbreviation code_at := (code_at decls tbd Ld).

Lemma code_lift {Γ Ξ d c t0} : k0 <= #|Γ| -> code_at Γ d c t0 -> code_at (Γ ,,, Ξ) d c (lift #|Ξ| d t0).
Proof.
  intros hk [e [hl hn]]. destruct (tbd_shift #|Γ| #|Ξ| hk) as [ha hl2]. unfold code_at, tsd. rewrite app_context_length.
  rewrite OriginSyntactic.tred_trans_lift. split; [|split; [|exact hn]].
  - rewrite e. unfold tsd. symmetry.
    apply (ValueDepth.tr_lift2 decls HE _ _ ha). rewrite <- (Nat.add_0_r d) at 2 3.
    rewrite <- (Nat.add_0_r d) at 1. apply ValueDepth.lift_all_plus. exact hl2.
  - rewrite ValueDepth.lv_lift_sh by exact HE. apply Forall_map.
    clear e. induction hl as [|x l hx _ IH]; constructor; [exact (Ld_shift _ _ _ hk hx)|exact IH].
Qed.

Lemma is_atom_term_lift n k t : is_atom_term (lift n k t) = is_atom_term t.
Proof. destruct t; cbn; try reflexivity. Qed.

Lemma code_proj_pars {Γ d c pr u pars pars' sp x} :
  code_at Γ d c (tProj pr u pars sp x) -> code_at Γ d c (tProj pr u pars' sp x).
Proof. intros h. exact h. Qed.

Lemma lift_subst0 n s t : lift0 n (subst0 s t) = subst0 (map (lift0 n) s) (lift n #|s| t).
Proof. rewrite distr_lift_subst, Nat.add_0_r. reflexivity. Qed.

Lemma lift_subst1 n s t : lift n 1 (subst s 1 t) = subst (map (lift0 n) s) 1 (lift n (S #|s|) t).
Proof. pose proof (e := distr_lift_subst_rec t s n 1 0). rewrite !Nat.add_0_r in e. exact e. Qed.

Lemma lift_set_scrut n t c : (exists ci p c0 brs, t = tCase ci p c0 brs) ->
  lift0 n (set_scrut t c) = set_scrut (lift0 n t) (lift0 n c).
Proof. intros (ci & p & c0 & brs & ->). reflexivity. Qed.

Section LiftFix.
Context (Γ Ξ : context) (hk : k0 <= #|Γ|) (hwf : wf_local Σ (Γ ,,, Ξ)).

Local Abbreviation n := #|Ξ|.

Lemma hwfΓ : wf_local Σ Γ.
Proof. exact (fst (All_local_env_app_inv hwf)). Qed.

Lemma wk_typing {Δ t T} : Σ ;;; Γ ,,, Δ |- t : T ->
  Σ ;;; Γ ,,, Ξ ,,, lift_context n 0 Δ |- lift n #|Δ| t : lift n #|Δ| T.
Proof. intro h. exact (weakening_typing (wfΣ := wfΣ) hwf h). Qed.

Lemma wk_typing0 {t T} : Σ ;;; Γ |- t : T -> Σ ;;; Γ ,,, Ξ |- lift0 n t : lift0 n T.
Proof. intro h. exact (wk_typing (Δ := []) h). Qed.

Lemma wk_conv0 {t u T} : cumulSpec0 typing Σ Γ Conv t u T ->
  cumulSpec0 typing Σ (Γ ,,, Ξ) Conv (lift0 n t) (lift0 n u) (lift0 n T).
Proof. intro h. exact (weakening_cumulSpec0_0 (wfΣ := wfΣ) hwf (wf_local_closed_context hwfΓ) h). Qed.

(** The weakened derivation, with its readback weakened ([rb], [rbfun], [rbapp] and the companions'):
    the values are unchanged, the readback is the structural one, so it commutes with [lift]
    ([lift_subst0] at the instances, [drop_lams_t_lift] and [lift_fix_subst] at a β-bound pap). *)
Fixpoint vty_lift {v t A} (h : vty Γ v t A) {struct h} :
  ∑ h' : vty (Γ ,,, Ξ) v (lift0 n t) (lift0 n A),
    (rb h' = lift0 n (rb h)) × (rbfun h' = lift_fun n (rbfun h)) × (rbapp h' = lift0 n (rbapp h))
with vatom_lift {a t} (h : vatom Γ a t) {struct h} : ∑ h' : vatom (Γ ,,, Ξ) a (lift0 n t), rba h' = lift0 n (rba h)
with vtys_lift {vs s Δ} (h : vtys Γ vs s Δ) {struct h} :
  ∑ h' : vtys (Γ ,,, Ξ) vs (map (lift0 n) s) (lift_context n 0 Δ), rbs h' = map (lift0 n) (rbs h)
with vspine_lift {vs spine} (h : vspine Γ vs spine) {struct h} :
  ∑ h' : vspine (Γ ,,, Ξ) vs (map (map_annot_k (lift n) 0) spine), rbsp h' = map (map_annot_k (lift n) 0) (rbsp h)
with vargs_lift {vs ts} (h : vargs Γ vs ts) {struct h} :
  ∑ h' : vargs (Γ ,,, Ξ) vs (map (lift0 n) ts), rbargs h' = map (lift0 n) (rbargs h).
Proof.
  - destruct h as [c rho Δ s t0 A hs hc hl ht|mfix rho i Δ s mfix0 A hs hc ht|p e th Δ s t0 A hs hc ht hth
      |g p e th t A ha hc ht hth|f args skip tf Tf spine A hf hsp ht|r np bt prho fs Δ s ps0 fts ind k u A hc hs hps hfs ht hnp
      |na vA cA A B rho Δ s A0 B0 sA sB hA hs hc ht hcA|a args ta spine A ha hsp ht|g args ind u ts A hc hts ht
      |r args ind k u ts A hc hts ht|v t A B s h hB hAB].
    + destruct (vtys_length hs) as [_ l2]. pose proof (lr := rbs_length hs). destruct (vtys_lift _ _ _ hs) as [hs' ehs].
      assert (e1 : subst0 (map (lift0 n) s) (lift n #|Δ| t0) = lift0 n (subst0 s t0)) by (rewrite lift_subst0, l2; reflexivity).
      assert (e2 : subst0 (map (lift0 n) s) (lift n #|Δ| A) = lift0 n (subst0 s A)) by (rewrite lift_subst0, l2; reflexivity).
      assert (hc' : code_at (Γ ,,, Ξ) #|lift_context n 0 Δ| c (lift n #|Δ| t0)) by (rewrite lift_context_length; exact (code_lift hk hc)).
      exists (vty_cast (vty_clos _ _ _ _ _ _ _ _ _ _ _ hs' hc' hl (wk_typing ht)) e1 e2).
      rewrite rb_cast, rbfun_cast, rbapp_cast. rb_simpl.
      rewrite ehs, lift_subst0, lr, l2. split; [reflexivity|split; [reflexivity|exact e1]].
    + destruct (vtys_length hs) as [_ l2]. pose proof (lr := rbs_length hs). destruct (vtys_lift _ _ _ hs) as [hs' ehs].
      set (mf' := map (map_def (lift n #|Δ|) (lift n (#|mfix0| + #|Δ|))) mfix0).
      assert (e1 : subst0 (map (lift0 n) s) (tFix mf' i) = lift0 n (subst0 s (tFix mfix0 i))) by (rewrite lift_subst0, l2; reflexivity).
      assert (e2 : subst0 (map (lift0 n) s) (lift n #|Δ| A) = lift0 n (subst0 s A)) by (rewrite lift_subst0, l2; reflexivity).
      assert (hc' : code_at (Γ ,,, Ξ) #|lift_context n 0 Δ| (Ifix mfix i) (tFix mf' i))
        by (rewrite lift_context_length; exact (code_lift hk hc)).
      assert (eR : subst0 (map (lift0 n) (rbs hs)) (tFix mf' i) = lift0 n (subst0 (rbs hs) (tFix mfix0 i)))
        by (rewrite lift_subst0, lr, l2; reflexivity).
      exists (vty_cast (vty_fix _ _ _ _ _ _ _ _ _ _ mf' _ hs' hc' (wk_typing ht)) e1 e2).
      rewrite rb_cast, rbfun_cast, rbapp_cast. rb_simpl.
      split; [rewrite ehs; exact eR|split; [|exact e1]].
      subst mf'. rewrite nth_error_map. destruct (nth_error mfix0 i) as [d0|]; [|reflexivity]. cbn [option_map lift_fun dbody map_def].
      rewrite length_app, length_map, fix_subst_length, lr, <- l2, ehs, map_app, map_map. f_equal. f_equal. f_equal.
      transitivity (map (fun x => subst0 (map (lift0 n) (rbs hs)) (lift n #|rbs hs| x)) (fix_subst mfix0));
        [|apply map_ext; intros x; symmetry; apply lift_subst0].
      rewrite <- (map_map (lift n #|rbs hs|) (subst0 (map (lift0 n) (rbs hs)))), lift_fix_subst, lr. reflexivity.
    + destruct (vtys_length hs) as [_ l2]. pose proof (lr := rbs_length hs). destruct (vtys_lift _ _ _ hs) as [hs' ehs].
      assert (e1 : subst0 (map (lift0 n) s) (lift n #|Δ| t0) = lift0 n (subst0 s t0)) by (rewrite lift_subst0, l2; reflexivity).
      assert (e2 : subst0 (map (lift0 n) s) (lift n #|Δ| A) = lift0 n (subst0 s A)) by (rewrite lift_subst0, l2; reflexivity).
      assert (hc' : code_at (Γ ,,, Ξ) #|lift_context n 0 Δ| p (lift n #|Δ| t0)) by (rewrite lift_context_length; exact (code_lift hk hc)).
      simple refine (existT _ (vty_cast (vty_thunk _ _ _ _ _ _ _ _ _ _ _ _ hs' hc' (wk_typing ht) ?[hth]) e1 e2) _).
      [hth]: {
        destruct hth as [hb|(t' & hv & hnt & hcv)]; [left; exact hb|right].
        exists (lift0 n t'). split; [|split; [exact hnt|]].
        * exact (vty_cast (projT1 (vty_lift _ _ _ hv)) eq_refl (eq_sym e2)).
        * pose proof (hc'' := wk_conv0 hcv). rewrite <- e1, <- e2 in hc''. exact hc''. }
      cbv beta. rewrite rb_cast, rbfun_cast, rbapp_cast. rb_simpl.
      rewrite ehs, lift_subst0, lr, l2. split; [reflexivity|split; [reflexivity|exact e1]].
    + assert (ha' : is_atom_term (lift0 n t) = true) by (rewrite is_atom_term_lift; exact ha).
      simple refine (existT _ (vty_gthunk _ _ _ _ _ _ _ _ _ _ _ ha' (code_lift (Ξ := Ξ) (d := 0) hk hc) (wk_typing0 ht) ?[hth]) _).
      [hth]: {
        destruct hth as [hb|(t' & hv & hnt & hcv)]; [left; exact hb|right].
        exists (lift0 n t'). split; [exact (projT1 (vty_lift _ _ _ hv))|split; [exact hnt|exact (wk_conv0 hcv)]]. }
      rb_simpl. split; [reflexivity|split; reflexivity].
    + destruct (vty_lift _ _ _ hf) as (hf' & ehf & ehff & _). destruct (vspine_lift _ _ hsp) as [hsp' ehsp].
      pose proof (ht' := wk_typing0 ht). rewrite lift_mkApps in ht'.
      exists (vty_cast (vty_pap _ _ _ _ _ _ _ _ _ _ _ _ hf' hsp' ht') (eq_sym (lift_mkApps n 0 tf spine)) eq_refl).
      rewrite rb_cast, rbfun_cast, rbapp_cast. rb_simpl.
      split; [|split; [reflexivity|rewrite ehf, ehsp, lift_mkApps; reflexivity]].
      rewrite ehff, ehf, ehsp. destruct (pap_beta f args skip) eqn:epb; [|rewrite lift_mkApps; reflexivity].
      destruct (rbfun hf) as [[b env]|] eqn:erf; cbn [lift_fun]; [|rewrite lift_mkApps; reflexivity].
      rewrite lift_subst0, length_app, List.length_rev, length_map, rbsp_length, drop_lams_t_lift, map_app, List.map_rev, !map_map
        by exact (rbfun_lam_arity hf args skip b env epb erf).
      reflexivity.
    + destruct (vtys_length hs) as [_ l2]. pose proof (lr := rbs_length hs). destruct (vtys_lift _ _ _ hs) as [hs' ehs].
      destruct (vargs_lift _ _ hfs) as [hfs' ehfs].
      assert (e1 : tConstruct ind k u (map (subst0 (map (lift0 n) s)) (map (lift n #|Δ|) ps0) ++ map (lift0 n) fts)
                   = lift0 n (tConstruct ind k u (map (subst0 s) ps0 ++ fts))).
      { cbn [lift]. f_equal. rewrite map_app, !map_map. f_equal. apply map_ext. intros x. rewrite lift_subst0, l2. reflexivity. }
      pose proof (ht' := wk_typing0 ht). rewrite <- e1 in ht'.
      assert (hps' : All2 (fun p p0 => code_at (Γ ,,, Ξ) #|lift_context n 0 Δ| p p0 × ∑ T, Σ ;;; Γ ,,, Ξ ,,, lift_context n 0 Δ |- p0 : T)
                       (tblock_pars np bt) (map (lift n #|Δ|) ps0)).
      { rewrite lift_context_length. clear -hps hk hwf tbd_shift Ld_shift HE wfΣ gcc.
        induction hps as [|p p0 ps ps0' [hc0 [T hT]] _ IH]; constructor; [|exact IH].
        split; [exact (code_lift hk hc0)|exists (lift n #|Δ| T); exact (wk_typing hT)]. }
      exists (vty_cast (vty_block _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (code_lift (Ξ := Ξ) (d := 0) hk hc) hs' hps' hfs' ht' hnp) e1 eq_refl).
      rewrite rb_cast, rbfun_cast, rbapp_cast. rb_simpl.
      split; [|split; [reflexivity|exact e1]].
      cbn [lift]. rewrite ehs, ehfs, map_app, !map_map. f_equal. f_equal. apply map_ext. intros x.
      rewrite lift_subst0, lr, l2. reflexivity.
    + destruct (vtys_length hs) as [_ l2]. pose proof (lr := rbs_length hs). destruct (vtys_lift _ _ _ hs) as [hs' ehs].
      destruct (vty_lift _ _ _ hA) as (hA' & ehA & _ & _).
      assert (e1 : tProd na sA sB (lift0 n cA) (subst (map (lift0 n) s) 1 (lift n (S #|Δ|) B0))
                   = lift0 n (tProd na sA sB cA (subst s 1 B0))) by (cbn [lift]; rewrite lift_subst1, l2; reflexivity).
      assert (hc' : code_at (Γ ,,, Ξ) #|lift_context n 0 Δ| (Iprod na A B) (tProd na sA sB (lift n #|Δ| A0) (lift n (S #|Δ|) B0)))
        by (rewrite lift_context_length; exact (code_lift (t0 := tProd na sA sB A0 B0) hk hc)).
      pose proof (hcA' := wk_conv0 hcA). rewrite lift_subst0, l2 in hcA'.
      exists (vty_cast (vty_prod _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA' hs' hc' (wk_typing ht) hcA') e1 eq_refl).
      rewrite rb_cast, rbfun_cast, rbapp_cast. rb_simpl.
      split; [|split; [reflexivity|exact e1]].
      cbn [lift]. f_equal; [exact ehA|]. rewrite ehs, lift_subst1, lr, l2. reflexivity.
    + destruct (vatom_lift _ _ ha) as [ha' eha]. destruct (vspine_lift _ _ hsp) as [hsp' ehsp].
      pose proof (ht' := wk_typing0 ht). rewrite lift_mkApps in ht'.
      exists (vty_cast (vty_accu _ _ _ _ _ _ _ _ _ _ ha' hsp' ht') (eq_sym (lift_mkApps n 0 ta spine)) eq_refl).
      rewrite rb_cast, rbfun_cast, rbapp_cast. rb_simpl.
      split; [|split; [reflexivity|rewrite lift_mkApps; reflexivity]].
      rewrite eha, ehsp, lift_mkApps. reflexivity.
    + destruct (vargs_lift _ _ hts) as [hts' ehts].
      exists (vty_accu_ind _ _ _ _ _ _ _ _ _ _ _ (code_lift (Ξ := Ξ) (d := 0) hk hc) hts' (wk_typing0 ht)).
      rb_simpl. cbn [lift]. rewrite ehts. split; [reflexivity|split; reflexivity].
    + destruct (vargs_lift _ _ hts) as [hts' ehts].
      exists (vty_accu_ctor _ _ _ _ _ _ _ _ _ _ _ _ (code_lift (Ξ := Ξ) (d := 0) hk hc) hts' (wk_typing0 ht)).
      rb_simpl. cbn [lift]. rewrite ehts. split; [reflexivity|split; reflexivity].
    + destruct (vty_lift _ _ _ h) as (h' & e1 & e2 & e3).
      exists (vty_cumul _ _ _ _ _ _ _ _ _ _ h' (wk_typing0 hB) (wk_conv0 hAB)).
      rb_simpl. exact (e1, (e2, e3)).
  - destruct h as [g t A hat hc ht|v t A hv|na d A b rho Δ s t0 T hs hc ht|r fp tr Tr tfp Tfp a hr hfp ea
      |p v t T pr u pars sp hv hc|ci pars pr c v brs rho Δ s t0 T tv Tv hs hc ht hv].
    + assert (hat' : is_atom_term (lift0 n t) = true) by (rewrite is_atom_term_lift; exact hat).
      exists (va_id _ _ _ _ _ _ _ _ hat' (code_lift (Ξ := Ξ) (d := 0) hk hc) (wk_typing0 ht)). reflexivity.
    + destruct (vty_lift _ _ _ hv) as (hv' & ehv & _ & _). exists (va_clos _ _ _ _ _ _ _ _ hv'). exact ehv.
    + destruct (vtys_length hs) as [_ l2]. pose proof (lr := rbs_length hs). destruct (vtys_lift _ _ _ hs) as [hs' ehs].
      assert (e1 : subst0 (map (lift0 n) s) (lift n #|Δ| t0) = lift0 n (subst0 s t0)) by (rewrite lift_subst0, l2; reflexivity).
      assert (hc' : code_at (Γ ,,, Ξ) #|lift_context n 0 Δ| (Ilet na d A b) (lift n #|Δ| t0))
        by (rewrite lift_context_length; exact (code_lift hk hc)).
      exists (vatom_cast (va_let _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs' hc' (wk_typing ht)) e1).
      rewrite rba_cast. rb_simpl. rewrite ehs, lift_subst0, lr, l2. reflexivity.
    + destruct (vty_lift _ _ _ hr) as (hr' & ehr & _ & _). destruct (vty_lift _ _ _ hfp) as (hfp' & _ & _ & ehfp).
      exists (vatom_cast (va_fix _ _ _ _ _ _ _ _ _ _ _ (map_annot_k (lift n) 0 a) hr' hfp' (f_equal (lift n 0) ea))
                (eq_sym (lift_mkApps n 0 tfp [a]))).
      rewrite rba_cast. rb_simpl. rewrite ehfp, ehr. reflexivity.
    + destruct (vty_lift _ _ _ hv) as (hv' & ehv & _ & _).
      exists (va_proj _ _ _ _ _ _ _ _ _ pr u (map (lift n 0) pars) sp hv'
                (code_proj_pars (code_lift (Ξ := Ξ) (t0 := tProj pr u pars sp (tRel 0)) hk hc))).
      rb_simpl. cbn [lift]. rewrite ehv. reflexivity.
    + destruct (vtys_length hs) as [_ l2]. pose proof (lr := rbs_length hs). destruct (vtys_lift _ _ _ hs) as [hs' ehs].
      destruct (vty_lift _ _ _ hv) as (hv' & ehv & _ & _).
      pose proof (ec := proj1 hc). cbn [strip] in ec.
      destruct (tsd_case_shape _ _ _ _ _ _ _ _ (eq_sym ec)) as (ci0 & p0 & c0 & brs0 & ->).
      assert (e1 : set_scrut (subst0 (map (lift0 n) s) (lift n #|Δ| (tCase ci0 p0 c0 brs0))) (lift0 n tv)
                   = lift0 n (set_scrut (subst0 s (tCase ci0 p0 c0 brs0)) tv)).
      { rewrite lift_set_scrut; [|cbn [subst]; do 4 eexists; reflexivity]. rewrite lift_subst0, l2. reflexivity. }
      assert (hc' : code_at (Γ ,,, Ξ) #|lift_context n 0 Δ| (Icase ci pars pr c brs) (lift n #|Δ| (tCase ci0 p0 c0 brs0)))
        by (rewrite lift_context_length; exact (code_lift hk hc)).
      exists (vatom_cast (va_switch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs' hc' (wk_typing ht) hv') e1).
      rewrite rba_cast. rb_simpl.
      change (set_scrut (subst0 (rbs hs') (lift n #|Δ| (tCase ci0 p0 c0 brs0))) (rb hv') = lift0 n (set_scrut (subst0 (rbs hs) (tCase ci0 p0 c0 brs0)) (rb hv))).
      rewrite lift_set_scrut; [|cbn [subst]; do 4 eexists; reflexivity]. rewrite ehs, ehv, lift_subst0, lr, l2. reflexivity.
  - destruct h as [|v vs a s Δ na sA A hs hv|v vs a s Δ na sA d A hs hv hd].
    + exists (vtys_nil _ _ _ _ _). reflexivity.
    + destruct (vtys_length hs) as [_ l2]. destruct (vtys_lift _ _ _ hs) as [hs' ehs].
      destruct (vty_lift _ _ _ hv) as (hv' & ehv & _ & _).
      assert (eA : lift0 n (subst0 s A) = subst0 (map (lift0 n) s) (lift n #|Δ| A)) by (rewrite lift_subst0, l2; reflexivity).
      assert (eD : lift_context n 0 Δ ,, vass na sA (lift n #|Δ| A) = lift_context n 0 (Δ ,, vass na sA A))
        by (rewrite lift_context_snoc, Nat.add_0_r; reflexivity).
      pose (hv'' := vty_cast hv' eq_refl eA).
      assert (ehv'' : rb hv'' = lift0 n (rb hv)) by (unfold hv''; rewrite rb_cast; exact ehv). clearbody hv''.
      exists (vtys_cast (vtys_ass _ _ _ _ _ _ _ _ _ _ _ _ _ hs' hv'') eD).
      rewrite rbs_cast. rb_simpl. rewrite ehv'', ehs. reflexivity.
    + destruct (vtys_length hs) as [_ l2]. destruct (vtys_lift _ _ _ hs) as [hs' ehs].
      destruct (vty_lift _ _ _ hv) as (hv' & ehv & _ & _).
      assert (eA : lift0 n (subst0 s A) = subst0 (map (lift0 n) s) (lift n #|Δ| A)) by (rewrite lift_subst0, l2; reflexivity).
      assert (eD : lift_context n 0 Δ ,, vdef na sA (lift n #|Δ| d) (lift n #|Δ| A) = lift_context n 0 (Δ ,, vdef na sA d A))
        by (rewrite lift_context_snoc, Nat.add_0_r; reflexivity).
      pose proof (hd' := wk_conv0 hd). rewrite !lift_subst0, l2 in hd'.
      pose (hv'' := vty_cast hv' eq_refl eA).
      assert (ehv'' : rb hv'' = lift0 n (rb hv)) by (unfold hv''; rewrite rb_cast; exact ehv). clearbody hv''.
      exists (vtys_cast (vtys_def _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs' hv'' hd') eD).
      rewrite rbs_cast. rb_simpl. rewrite ehv'', ehs. reflexivity.
  - destruct h as [|v vs a spine hv hs].
    + exists (vsp_nil _ _ _ _ _). reflexivity.
    + destruct (vty_lift _ _ _ hv) as (hv' & ehv & _ & _). destruct (vspine_lift _ _ hs) as [hs' ehs].
      exists (vsp_cons _ _ _ _ _ _ _ (map_annot_k (lift n) 0 a) _ hv' hs'). rb_simpl. rewrite ehv, ehs. reflexivity.
  - destruct h as [|v vs t ts T hv hs].
    + exists (vargs_nil _ _ _ _ _). reflexivity.
    + destruct (vty_lift _ _ _ hv) as (hv' & ehv & _ & _). destruct (vargs_lift _ _ hs) as [hs' ehs].
      exists (vargs_cons _ _ _ _ _ _ _ _ _ _ hv' hs'). rb_simpl. rewrite ehv, ehs. reflexivity.
Qed.

End LiftFix.

(** The statement the Domain's [H_wit_lift] uses. *)
Theorem vty_weaken {Γ Ξ v t A} : k0 <= #|Γ| -> wf_local Σ (Γ ,,, Ξ) ->
  vty Γ v t A -> vty (Γ ,,, Ξ) v (lift0 #|Ξ| t) (lift0 #|Ξ| A).
Proof. intros hk hwf h. exact (projT1 (vty_lift Γ Ξ hk hwf h)). Qed.

(** The weakened witness reads back to the weakened readback (W3c-2; [vholds]' transport). *)
Theorem vty_lift_rb {Γ Ξ v t A} (hk : k0 <= #|Γ|) (hwf : wf_local Σ (Γ ,,, Ξ)) (h : vty Γ v t A) :
  ∑ h' : vty (Γ ,,, Ξ) v (lift0 #|Ξ| t) (lift0 #|Ξ| A), rb h' = lift0 #|Ξ| (rb h).
Proof. destruct (vty_lift Γ Ξ hk hwf h) as (h' & e & _). exists h'; exact e. Qed.

End Lift.

(** The instances' tables and leaves ([ValueDepth.tb_at], [L_at], loaded at depth [k0]) satisfy the
    hypotheses of [vty_lift]. *)
Lemma tb_at_shift_ok T ng k0 k m : k0 <= k ->
  ValueDepth.tb_agree (ValueDepth.tb_at T ng (m + k - k0)) (ValueDepth.tb_at T ng (k - k0)) /\
  ValueDepth.lift_all (ValueDepth.tb_at T ng (m + k - k0)) (ValueDepth.tb_at T ng (k - k0)) m 0 0 0.
Proof.
  intros hk. replace (m + k - k0)%nat with (m + (k - k0))%nat by lia.
  split; [apply ValueDepth.tb_at_agree2|apply ValueDepth.tb_at_shift].
Qed.

Lemma L_at_shift_ok L k0 k m l : k0 <= k -> ValueDepth.L_at L (k - k0) l -> ValueDepth.L_at L (m + k - k0) (ValueDepth.lsh m l).
Proof. intros hk h. replace (m + k - k0)%nat with (m + (k - k0))%nat by lia. exact (ValueDepth.L_at_shift L _ m l h). Qed.

(** ** Context cumulativity *)

Section CtxConv.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).
Context {decls : Ast.Env.global_declarations} {tbd : nat -> LazyFront.tables} {Ld : nat -> LazyFront.leaf -> Prop}.

Local Abbreviation vty := (vty Σ decls tbd Ld).
Local Abbreviation vtys := (vtys Σ decls tbd Ld).
Local Abbreviation vatom := (vatom Σ decls tbd Ld).
Local Abbreviation vspine := (vspine Σ decls tbd Ld).
Local Abbreviation vargs := (vargs Σ decls tbd Ld).

(** A cumulative context extended by the same declarations stays cumulative. *)
Lemma cc_app {Γ Γ' Δ} : cumul_ctx Σ Γ' Γ -> wf_local Σ Γ' -> wf_local Σ (Γ ,,, Δ) ->
  wf_local Σ (Γ' ,,, Δ) × cumul_ctx Σ (Γ' ,,, Δ) (Γ ,,, Δ).
Proof.
  intros hc hw. induction Δ as [|d Δ IH]; intros h; [split; assumption|].
  destruct (All_local_env_tip h) as [h' hd]. destruct (IH h') as [w' c'].
  apply (cc_snoc_all c' w').
  eapply lift_typing_impl; [exact hd|]. intros t T ht. exact (context_cumulativity_typing (wfΣ := wfΣ) c' w' ht).
Qed.

Section Fix.
Context (Γ Γ' : context) (hc : cumul_ctx Σ Γ' Γ) (hw : wf_local Σ Γ') (hlen : #|Γ'| = #|Γ|).

Lemma cc_typing {Δ t T} : Σ ;;; Γ ,,, Δ |- t : T -> Σ ;;; Γ' ,,, Δ |- t : T.
Proof.
  intros h. destruct (cc_app (Δ := Δ) hc hw (typing_wf_local h)) as [w c].
  exact (context_cumulativity_typing (wfΣ := wfΣ) c w h).
Qed.

Lemma cc_conv {t u T} : cumulSpec0 typing Σ Γ Conv t u T -> cumulSpec0 typing Σ Γ' Conv t u T.
Proof. intros h. exact (context_cumulativity_cumulSpec0 (wfΣ := wfΣ) hc hw h). Qed.

Lemma cc_code {d c t0} : code_at decls tbd Ld Γ d c t0 -> code_at decls tbd Ld Γ' d c t0.
Proof. unfold code_at, ValueTyped.tsd. rewrite hlen. exact (fun h => h). Qed.

Fixpoint vty_cc {v t A} (h : vty Γ v t A) {struct h} :
  ∑ h' : vty Γ' v t A, (rb h' = rb h) × (rbfun h' = rbfun h) × (rbapp h' = rbapp h)
with vatom_cc {a t} (h : vatom Γ a t) {struct h} : ∑ h' : vatom Γ' a t, rba h' = rba h
with vtys_cc {vs s Δ} (h : vtys Γ vs s Δ) {struct h} : ∑ h' : vtys Γ' vs s Δ, rbs h' = rbs h
with vspine_cc {vs spine} (h : vspine Γ vs spine) {struct h} : ∑ h' : vspine Γ' vs spine, rbsp h' = rbsp h
with vargs_cc {vs ts} (h : vargs Γ vs ts) {struct h} : ∑ h' : vargs Γ' vs ts, rbargs h' = rbargs h.
Proof.
  - destruct h as [c rho Δ s t0 A hs hc' hl ht|mfix rho i Δ s mfix0 A hs hc' ht|p e th Δ s t0 A hs hc' ht hth
      |g p e th t A ha hc' ht hth|f args skip tf Tf spine A hf hsp ht|r np bt prho fs Δ s ps0 fts ind k u A hc' hs hps hfs ht hnp
      |na vA cA A B rho Δ s A0 B0 sA sB hA hs hc' ht hcA|a args ta spine A ha hsp ht|g args ind u ts A hc' hts ht
      |r args ind k u ts A hc' hts ht|v t A B s h hB hAB].
    + destruct (vtys_cc _ _ _ hs) as [hs' ehs].
      unshelve eexists; [eapply vty_clos; [exact hs'|exact (cc_code hc')|exact hl|exact (cc_typing ht)]|].
      rb_simpl. rewrite ehs. repeat split.
    + destruct (vtys_cc _ _ _ hs) as [hs' ehs].
      unshelve eexists; [eapply vty_fix; [exact hs'|exact (cc_code hc')|exact (cc_typing ht)]|].
      rb_simpl. rewrite ehs. repeat split.
    + destruct (vtys_cc _ _ _ hs) as [hs' ehs].
      unshelve eexists; [eapply vty_thunk; [exact hs'|exact (cc_code hc')|exact (cc_typing ht)|]|].
      { destruct hth as [hb|(t' & hv & hnt & hcv)]; [left; exact hb|right].
        exists t'. exact (projT1 (vty_cc _ _ _ hv), (hnt, cc_conv hcv)). }
      rb_simpl. rewrite ehs. repeat split.
    + unshelve eexists; [eapply vty_gthunk; [exact ha|exact (cc_code hc')|exact (cc_typing (Δ := []) ht)|]|].
      { destruct hth as [hb|(t' & hv & hnt & hcv)]; [left; exact hb|right].
        exists t'. exact (projT1 (vty_cc _ _ _ hv), (hnt, cc_conv hcv)). }
      rb_simpl. repeat split.
    + destruct (vty_cc _ _ _ hf) as (hf' & ehf & ehff & _). destruct (vspine_cc _ _ hsp) as [hsp' ehsp].
      unshelve eexists; [eapply vty_pap; [exact hf'|exact hsp'|exact (cc_typing (Δ := []) ht)]|].
      rb_simpl. rewrite ehf, ehff, ehsp. repeat split.
    + destruct (vtys_cc _ _ _ hs) as [hs' ehs]. destruct (vargs_cc _ _ hfs) as [hfs' ehfs].
      unshelve eexists; [eapply vty_block; [exact (cc_code hc')|exact hs'| |exact hfs'|exact (cc_typing (Δ := []) ht)|exact hnp]|].
      { clear -hps hc hw hlen wfΣ gcc. induction hps as [|p p0 ps ps0' [hc0 [T hT]] _ IH]; constructor; [|exact IH].
        split; [exact (cc_code hc0)|exists T; exact (cc_typing hT)]. }
      rb_simpl. rewrite ehs, ehfs. repeat split.
    + destruct (vty_cc _ _ _ hA) as (hA' & ehA & _). destruct (vtys_cc _ _ _ hs) as [hs' ehs].
      unshelve eexists; [eapply vty_prod; [exact hA'|exact hs'|exact (cc_code hc')|exact (cc_typing ht)|exact (cc_conv hcA)]|].
      rb_simpl. rewrite ehA, ehs. repeat split.
    + destruct (vatom_cc _ _ ha) as [ha' eha]. destruct (vspine_cc _ _ hsp) as [hsp' ehsp].
      unshelve eexists; [eapply vty_accu; [exact ha'|exact hsp'|exact (cc_typing (Δ := []) ht)]|].
      rb_simpl. rewrite eha, ehsp. repeat split.
    + destruct (vargs_cc _ _ hts) as [hts' ehts].
      unshelve eexists; [eapply vty_accu_ind; [exact (cc_code hc')|exact hts'|exact (cc_typing (Δ := []) ht)]|].
      rb_simpl. rewrite ehts. repeat split.
    + destruct (vargs_cc _ _ hts) as [hts' ehts].
      unshelve eexists; [eapply vty_accu_ctor; [exact (cc_code hc')|exact hts'|exact (cc_typing (Δ := []) ht)]|].
      rb_simpl. rewrite ehts. repeat split.
    + destruct (vty_cc _ _ _ h) as (h' & e1 & e2 & e3).
      unshelve eexists; [eapply vty_cumul; [exact h'|exact (cc_typing (Δ := []) hB)|exact (cc_conv hAB)]|].
      rb_simpl. exact (e1, (e2, e3)).
  - destruct h as [g t A hat hc' ht|v t A hv|na d A b rho Δ s t0 T hs hc' ht|r fp tr Tr tfp Tfp a hr hfp ea
      |p v t T pr u pars sp hv hc'|ci pars pr c v brs rho Δ s t0 T tv Tv hs hc' ht hv].
    + unshelve eexists; [eapply va_id; [exact hat|exact (cc_code hc')|exact (cc_typing (Δ := []) ht)]|]. reflexivity.
    + destruct (vty_cc _ _ _ hv) as (hv' & ehv & _).
      unshelve eexists; [eapply va_clos; exact hv'|]. exact ehv.
    + destruct (vtys_cc _ _ _ hs) as [hs' ehs].
      unshelve eexists; [eapply va_let; [exact hs'|exact (cc_code hc')|exact (cc_typing ht)]|].
      rb_simpl. rewrite ehs. reflexivity.
    + destruct (vty_cc _ _ _ hr) as (hr' & ehr & _). destruct (vty_cc _ _ _ hfp) as (hfp' & _ & _ & ehfp).
      unshelve eexists; [eapply va_fix; [exact hr'|exact hfp'|exact ea]|].
      rb_simpl. rewrite ehr, ehfp. reflexivity.
    + destruct (vty_cc _ _ _ hv) as (hv' & ehv & _).
      unshelve eexists; [eapply va_proj; [exact hv'|exact (cc_code hc')]|].
      rb_simpl. rewrite ehv. reflexivity.
    + destruct (vtys_cc _ _ _ hs) as [hs' ehs]. destruct (vty_cc _ _ _ hv) as (hv' & ehv & _).
      unshelve eexists; [eapply va_switch; [exact hs'|exact (cc_code hc')|exact (cc_typing ht)|exact hv']|].
      change (set_scrut (subst0 (rbs hs') t0) (rb hv') = set_scrut (subst0 (rbs hs) t0) (rb hv)).
      rewrite ehs, ehv. reflexivity.
  - destruct h as [|v vs a s Δ na sA A hs hv|v vs a s Δ na sA d A hs hv hd].
    + exists (vtys_nil _ _ _ _ _). reflexivity.
    + destruct (vtys_cc _ _ _ hs) as [hs' ehs]. destruct (vty_cc _ _ _ hv) as (hv' & ehv & _).
      unshelve eexists; [apply vtys_ass; [exact hs'|exact hv']|]. rb_simpl. rewrite ehs, ehv. reflexivity.
    + destruct (vtys_cc _ _ _ hs) as [hs' ehs]. destruct (vty_cc _ _ _ hv) as (hv' & ehv & _).
      unshelve eexists; [apply vtys_def; [exact hs'|exact hv'|exact (cc_conv hd)]|]. rb_simpl. rewrite ehs, ehv. reflexivity.
  - destruct h as [|v vs a spine hv hs].
    + exists (vsp_nil _ _ _ _ _). reflexivity.
    + destruct (vty_cc _ _ _ hv) as (hv' & ehv & _). destruct (vspine_cc _ _ hs) as [hs' ehs].
      unshelve eexists; [constructor; [exact hv'|exact hs']|]. rb_simpl. rewrite ehv, ehs. reflexivity.
  - destruct h as [|v vs t ts T hv hs].
    + exists (vargs_nil _ _ _ _ _). reflexivity.
    + destruct (vty_cc _ _ _ hv) as (hv' & ehv & _). destruct (vargs_cc _ _ hs) as [hs' ehs].
      unshelve eexists; [econstructor; [exact hv'|exact hs']|]. rb_simpl. rewrite ehv, ehs. reflexivity.
Qed.

End Fix.

Theorem vty_ctx_conv {Γ Γ' v t A} : cumul_ctx Σ Γ' Γ -> wf_local Σ Γ' -> #|Γ'| = #|Γ| ->
  vty Γ v t A -> vty Γ' v t A.
Proof. intros hc hw hl h. exact (projT1 (vty_cc Γ Γ' hc hw hl h)). Qed.

(** The converted witness reads back to the same term (W3c-2; [vholds]' transport). *)
Theorem vty_cc_rb {Γ Γ' v t A} (hc : cumul_ctx Σ Γ' Γ) (hw : wf_local Σ Γ') (hl : #|Γ'| = #|Γ|) (h : vty Γ v t A) :
  ∑ h' : vty Γ' v t A, rb h' = rb h.
Proof. destruct (vty_cc Γ Γ' hc hw hl h) as (h' & e & _). exists h'; exact e. Qed.

End CtxConv.
