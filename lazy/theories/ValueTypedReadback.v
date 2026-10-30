(* Distributed under the terms of the MIT license. *)
(** * ValueTypedReadback.v — the readback is convertible to the structural term (W-PLAN §4.2, P9; packet W0)

    [vty_readback : vty Γ v r B -> twf v -> trbw v = Some x ->
                    ∥∑ t, x = tsd Γ 0 t × typing Σ Γ t B × r ≡ t : B∥]

    The readback ([LazyReadback.trbw]) differs from the decoding ([tdec], the structural term's
    code, [vty_tdec]) at partial applications: a pap of a λ-nest reads back as the nest's remaining
    binders with the arguments bound, a skip pap of a fixpoint as the unfolded body's.  Those paps
    sit anywhere, in particular inside environments, i.e. inside blocks of the structural term.
    No in-block step is typed: at a closure / fixpoint / thunk / let / switch node the readback is
    the code closed by the environment's readbacks, convertible to the structural instance by
    [ValueTypedSubst.csub_conv] (P2, let slots included); at a pap node the structural term
    [mkApps tf spine] reduces by NON-BLOCK steps (head β under application frames, [rn_beta]; the
    fix unfolding [rn_fix] for a skip pap) to an instance of the nest's body, convertible to the
    readback again by [csub_conv]; the other nodes are congruences.  The pap shapes are [twf]'s
    ([ILLazyInv.pap_ok]): the statement carries [twf], as [rep_of_ired_a] does today. *)

From Stdlib Require Import List Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICLiftSubst
  PCUICAnnotatedSpine PCUICAlphaAdmissible PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICCases.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICAlphaCase.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICComputationalNormalSound PCUICNormalSound.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate.
From MetaRocq.PCUIC Require Import PCUICAnnotatedTypingUnique.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require Import GIdx IL ILDecode ILMachine ILRed ILLazyMachine ILLazyDecode ILLazyInv Thunk.
From MetaRocq.Lazy Require Import LazyGuard Red1aNb ValueTypedSubst ValueTyped.
From MetaRocq.Lazy Require LazyFront LazyReflect LazyReadback LazyReadbackFacts LazyEngineProofs OriginSyntactic OriginTyped OriginReady.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
Import ListNotations ComputationalSoundness.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** ** λ-nests on both sides *)

Fixpoint drop_lams_t (k : nat) (t : term) : term :=
  match k, t with
  | S k, tLambda _ _ _ _ _ b => drop_lams_t k b
  | _, _ => t
  end.

Fixpoint lam_arity (t : term) : nat :=
  match t with tLambda _ _ _ _ _ b => S (lam_arity b) | _ => 0 end.

Lemma strip_drop_lams k c : k <= tnest_arity c -> strip (LazyReadback.drop_lams k c) = LazyReadback.drop_lams k (strip c).
Proof.
  induction k as [|k IH] in c |- *; intros h; [reflexivity|].
  destruct c; cbn in h |- *; try lia. apply IH. lia.
Qed.

Lemma tnest_arity_strip c : tnest_arity c <= tnest_arity (strip c).
Proof. induction c; cbn; lia. Qed.

(** ** One-step conversions in the universal form ([OriginTyped.red1a_sound]) *)

Section Rs.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ).

Local Notation conv Γ t u A := (cumulSpec0 typing Σ Γ Conv t u A).
Definition rs (Γ : context) (t u : term) : Type := forall A, typing Σ Γ t A -> conv Γ t u A.

Lemma rs_of_conv {Γ t u A} : conv Γ t u A -> rs Γ t u.
Proof. intros c B hB. exact (conv_at wfΣ c hB). Qed.

Lemma rs_refl Γ t : rs Γ t t.
Proof. intros A h. exact (conv_refl h). Qed.

Lemma rs_trans {Γ t u w} : rs Γ t u -> rs Γ u w -> rs Γ t w.
Proof. intros h1 h2 A hA. pose proof (c := h1 A hA). exact (conv_trans wfΣ c (h2 A (conv_r wfΣ c))). Qed.

(** The argument of an annotated application node replaced. *)
Definition set_arg (a : app_annot) (x : term) : app_annot :=
  mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod) x.

Definition spine_rel (Γ : context) (spine spine' : list app_annot) : Type :=
  All2 (fun a a' => ∑ x, (a' = set_arg a x) × rs Γ a.(aa_arg) x) spine spine'.

Lemma mkApps_rs {Γ f f' spine spine'} : rs Γ f f' -> spine_rel Γ spine spine' ->
  rs Γ (mkApps f spine) (mkApps f' spine').
Proof.
  intros hf hs. induction hs as [|a a' spine spine' [x [-> hx]] _ IH] in f, f', hf |- *; [exact hf|].
  cbn [mkApps]. apply IH. intros T hT. unfold mkApp in hT |- *. cbn.
  pose proof (c1 := app_head_comparison_sound wfΣ hT (hf _ (fst (snd (snd (inversion_tApp (wfΣ := wfΣ) hT)))))).
  pose proof (c2 := app_argument_comparison_sound wfΣ (conv_r wfΣ c1) (hx _ (snd (snd (snd (inversion_tApp (wfΣ := wfΣ) hT)))))).
  exact (conv_trans wfΣ c1 c2).
Qed.

Lemma red1a_nb_mkApps_head {Γ f f' l} : red1a_nb Σ Γ f f' -> red1a_nb Σ Γ (mkApps f l) (mkApps f' l).
Proof.
  induction l as [|a l IH] in f, f' |- *; intros r; [exact r|].
  cbn [mkApps]. apply IH. unfold mkApp. apply rn_app_l. exact r.
Qed.

(** The head β-redexes of a spine over a λ-nest instance: the structural term reduces by non-block
    steps to the instance of the nest's body under the arguments, and the arguments' readbacks give
    a convertible substitution for the binders (each argument retyped at its binder's domain,
    [beta_arg_retype]). *)
Lemma beta_spine {Γ} : forall spine spine' σ σ' Θ u U T,
  csub (Σ := Σ) Γ σ σ' Θ -> Σ ;;; Γ ,,, Θ |- u : U -> #|spine| <= lam_arity u ->
  Σ ;;; Γ |- mkApps (subst0 σ u) spine : T -> spine_rel Γ spine spine' ->
  ∑ Θ' U', csub (Σ := Σ) Γ (List.rev (map aa_arg spine) ++ σ) (List.rev (map aa_arg spine') ++ σ') (Θ ,,, Θ') ×
    (#|Θ'| = #|spine|) × (Σ ;;; Γ ,,, (Θ ,,, Θ') |- drop_lams_t #|spine| u : U') ×
    reds_nb Σ Γ (mkApps (subst0 σ u) spine) (subst0 (List.rev (map aa_arg spine) ++ σ) (drop_lams_t #|spine| u)).
Proof.
  intros spine spine' σ σ' Θ u U T hc hu hk ht hs.
  induction hs as [|a a' spine spine' [x [-> hx]] _ IH] in σ, σ', Θ, u, U, T, hc, hu, hk, ht |- *.
  - exists [], U. split; [exact hc|]. split; [reflexivity|]. split; [exact hu|]. apply rnb_refl.
  - destruct u as [| | | | |na sA sB A B b| | | | | | | | | |]; cbn in hk; try lia.
    cbn [subst mkApps] in ht |- *. unfold mkApp in ht |- *.
    destruct (annotated_mkApps_head ht) as [Th hh].
    destruct (beta_arg_retype wfΣ hInj _ _ _ _ _ _ _ _ _ _ _ _ _ _ hh) as [_ ha].
    destruct (inversion_tLambda (wfΣ := wfΣ) hu) as (_ & _ & hb).
    assert (hc' : csub (Σ := Σ) Γ (aa_arg a :: σ) (x :: σ') (Θ ,, vass na sA A)).
    { apply csub_ass; [exact hc|exact (hx _ ha)]. }
    assert (r : red1a_nb Σ Γ (mkApps (tApp (aa_name a) (aa_sdom a) (aa_scod a) (aa_dom a) (aa_cod a)
                    (tLambda na sA sB (subst σ 0 A) (subst σ 1 B) (subst σ 1 b)) (aa_arg a)) spine)
                  (mkApps (subst0 (aa_arg a :: σ) b) spine)).
    { apply red1a_nb_mkApps_head. rewrite (subst_cons0 (aa_arg a) σ 0 b). apply rn_beta. }
    pose proof (ht' := red1a_nb_typing wfΣ hInj ht r).
    destruct (IH _ _ _ _ _ _ hc' hb ltac:(lia) ht') as (Θ'' & U'' & hc'' & hl & hd & hr).
    exists (Θ'' ++ [vass na sA A]), U''. cbn [List.rev map].
    rewrite <- !app_assoc. cbn [app]. split; [|split; [|split]].
    + unfold app_context, snoc in hc'' |- *. rewrite <- app_assoc. cbn [app aa_arg set_arg]. exact hc''.
    + rewrite length_app, hl. cbn. lia.
    + cbn [length drop_lams_t]. unfold app_context, snoc in hd |- *. rewrite <- !app_assoc in hd.
      replace (((Θ'' ++ [vass na sA A]) ++ Θ) ++ Γ) with (Θ'' ++ (vass na sA A :: Θ) ++ Γ) by (rewrite <- !app_assoc; reflexivity).
      exact hd.
    + eapply rnb_step; [exact r|exact hr].
Qed.

(** Argument lists, one position at a time. *)
Lemma args_rs {Γ} (F : list term -> term) l l' :
  (forall l1 l2, OnOne2 (fun a a' => unit × rs Γ a a') l1 l2 -> rs Γ (F l1) (F l2)) ->
  All2 (rs Γ) l l' -> rs Γ (F l) (F l').
Proof.
  intros hF a. induction a as [|x x' l l' hx _ IH] in F, hF |- *; [apply rs_refl|].
  eapply rs_trans.
  - apply hF. apply OnOne2_hd. exact (tt, hx).
  - apply (IH (fun l => F (x' :: l))). intros l1 l2 o. apply hF. apply OnOne2_tl. exact o.
Qed.

Lemma construct_rs {Γ ind k u l l'} : All2 (rs Γ) l l' -> rs Γ (tConstruct ind k u l) (tConstruct ind k u l').
Proof.
  apply (args_rs (tConstruct ind k u)). intros l1 l2 o.
  exact (Red1aKTyping.construct_arg_sound_R wfΣ (R := fun _ _ => unit) Γ ind k u l1 l2 o).
Qed.

Lemma ind_rs {Γ ind u l l'} : All2 (rs Γ) l l' -> rs Γ (tInd ind u l) (tInd ind u l').
Proof.
  apply (args_rs (tInd ind u)). intros l1 l2 o.
  exact (Red1aKTyping.ind_arg_sound_R wfΣ (R := fun _ _ => unit) Γ ind u l1 l2 o).
Qed.

Lemma All2_app_rs {Γ l1 l1' l2 l2'} : All2 (rs Γ) l1 l1' -> All2 (rs Γ) l2 l2' -> All2 (rs Γ) (l1 ++ l2) (l1' ++ l2').
Proof. intros a b. induction a; cbn; [exact b|constructor; assumption]. Qed.

End Rs.

Lemma mkIApps_case_lam f l na A b : mkIApps f l = Ilam na A b -> l = [] /\ f = Ilam na A b.
Proof.
  revert f. induction l as [|a l IH]; intros f e; [split; [reflexivity|exact e]|].
  cbn in e. destruct (IH _ e) as [-> e']. discriminate e'.
Qed.

(** ** Codes of λ-nests *)

Section Codes.
Context {decls : Ast.Env.global_declarations} {tbd : nat -> LazyFront.tables}.
Local Abbreviation tsd := (tsd decls tbd).

Lemma tsd_lam_inv Γ d t0 na A b : tsd Γ d t0 = Ilam na A b ->
  ∑ sA sB A0 B0 b0, (t0 = tLambda na sA sB A0 B0 b0) × (b = tsd Γ (S d) b0).
Proof.
  unfold tsd. intros e. destruct t0; cbn [trans] in e; autorewrite with tr in e; try discriminate e.
  all: try first [ (destruct (Nat.ltb _ _); discriminate e)
             | (rewrite LazyReflect.tr_mkApps in e; destruct (mkIApps_case_lam _ _ _ _ _ e) as [e1 e2]; first [discriminate e1|discriminate e2])
             | (destruct (mkIApps_case_lam _ _ _ _ _ e) as [_ e2]; discriminate e2) ].
  - injection e as -> <- <-. do 5 eexists. split; reflexivity.
  - destruct prim as [tg pm]; destruct pm; cbn in e; autorewrite with tr in e; discriminate e.
Qed.

Lemma code_drop Γ : forall k c t0 d, strip c = tsd Γ d t0 -> k <= tnest_arity c ->
  (LazyReadback.drop_lams k (strip c) = tsd Γ (k + d) (drop_lams_t k t0)) × (k <= lam_arity t0).
Proof.
  induction k as [|k IH]; intros c t0 d e hk; [split; [exact e|lia]|].
  destruct c; cbn in hk; try lia. cbn [strip] in e |- *.
  destruct (tsd_lam_inv _ _ _ _ _ _ (eq_sym e)) as (sA & sB & A0 & B0 & b0 & -> & eb).
  destruct (IH c2 b0 (S d) eb ltac:(lia)) as [e' hk'].
  cbn [LazyReadback.drop_lams drop_lams_t lam_arity]. split; [|lia].
  rewrite e'. f_equal. lia.
Qed.

End Codes.

(** ** The readback *)

Section Readback.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ)
  {decls : Ast.Env.global_declarations} {tbd : nat -> LazyFront.tables} {Ld : nat -> LazyFront.leaf -> Prop}.

Local Abbreviation vty := (vty Σ decls tbd Ld).
Local Abbreviation vtys := (vtys Σ decls tbd Ld).
Local Abbreviation vatom := (vatom Σ decls tbd Ld).
Local Abbreviation vspine := (vspine Σ decls tbd Ld).
Local Abbreviation vargs := (vargs Σ decls tbd Ld).
Local Abbreviation tsd := (tsd decls tbd).
Local Abbreviation code_at := (code_at decls tbd Ld).
Local Notation conv Γ t u A := (cumulSpec0 typing Σ Γ Conv t u A).
Local Notation rs := (rs (Σ := Σ)).
Local Notation spine_rel := (spine_rel (Σ := Σ)).
Local Abbreviation lv := (LazyFront.leaves_at (LazyFront.front_level decls) decls).
Local Notation LV Γ t := (Forall (Ld #|Γ|) (lv 0 (trans t))).
Local Notation LVs Γ s := (Forall (fun a => Forall (Ld #|Γ|) (lv 0 (trans a))) s).
Local Notation LVa Γ spine := (Forall (fun a => Forall (Ld #|Γ|) (lv 0 (trans a.(aa_arg)))) spine).

(** ** Leaves of the readback (W3c-1): [canon_back] needs them for the decoding. *)

Lemma code_lv_inst {Γ d c t0 s'} : code_at Γ d c t0 -> #|s'| = d -> LVs Γ s' -> LV Γ (subst0 s' t0).
Proof. intros hc e hs. apply (lv_trans_subst Γ s' 0 t0 hs). rewrite e. exact (proj1 (proj2 hc)). Qed.

Lemma lv_mkApps_ok {Γ : context} {f spine} : LV Γ f -> LVa Γ spine -> LV Γ (mkApps f spine).
Proof. intros hf hs. rewrite lv_trans_mkApps. apply fapp; [exact hf|]. apply Forall_concat, Forall_map. exact hs. Qed.

Lemma lv_drop_lams P : forall k t d, k <= lam_arity t -> Forall P (lv d (trans t)) ->
  Forall P (lv (k + d) (trans (drop_lams_t k t))).
Proof.
  induction k as [|k IH]; intros t d hk h; [exact h|].
  destruct t; cbn [lam_arity] in hk; try lia. cbn [drop_lams_t trans] in h |- *.
  rewrite LazyReflect.lv_lam in h. apply Forall_app_inv in h as [_ h].
  pose proof (h' := fun hk' => IH _ (S d) hk' h). rewrite Nat.add_succ_r in h'. apply h'. lia.
Qed.

Lemma lv_fix_idx P d mfix0 i j : Forall P (lv d (trans (tFix mfix0 i))) -> Forall P (lv d (trans (tFix mfix0 j))).
Proof. cbn [trans]. rewrite !LazyReflect.lv_fix. exact (fun h => h). Qed.

Lemma lv_fix_body P d mfix0 i j d0 : nth_error mfix0 j = Some d0 -> Forall P (lv d (trans (tFix mfix0 i))) ->
  Forall P (lv (#|mfix0| + d) (trans (dbody d0))).
Proof.
  intros hj h. cbn [trans] in h. rewrite LazyReflect.lv_fix, length_map in h.
  rewrite Forall_forall in h |- *. intros l hl. apply h. apply in_concat.
  eexists. split; [apply in_map, in_map; exact (nth_error_In _ _ hj)|].
  apply in_or_app. right. exact hl.
Qed.

Lemma lv_pre {Γ : context} {s' mfix0 i} : LVs Γ s' -> Forall (Ld #|Γ|) (lv #|s'| (trans (tFix mfix0 i))) ->
  forall n, LVs Γ (map (subst0 s') (pre mfix0 n)).
Proof.
  intros hs hf n. induction n as [|n IH]; cbn [pre map]; constructor; [|exact IH].
  apply (lv_trans_subst Γ s' 0 _ hs). exact (lv_fix_idx _ _ _ i n hf).
Qed.

(** The views of a value's derivation, through [vty_cumul]. *)
Lemma vty_clos_view {Γ c rho t A} : vty Γ (Tclos c rho) t A ->
  ∑ Δ s t0 A0, vtys Γ rho s Δ × code_at Γ #|Δ| c t0 × (Σ ;;; Γ ,,, Δ |- t0 : A0) × (t = subst0 s t0).
Proof.
  intros h. remember (Tclos c rho) as v eqn:ev. induction h; try discriminate ev.
  - injection ev as -> ->. do 4 eexists. split; [eassumption|split; [eassumption|split; [eassumption|reflexivity]]].
  - exact (IHh ev).
Qed.

Lemma vty_fix_view {Γ mfix rho i t A} : vty Γ (Tfix mfix rho i) t A ->
  ∑ Δ s mfix0 A0, vtys Γ rho s Δ × code_at Γ #|Δ| (Ifix mfix i) (tFix mfix0 i) ×
    (Σ ;;; Γ ,,, Δ |- tFix mfix0 i : A0) × (t = subst0 s (tFix mfix0 i)).
Proof.
  intros h. remember (Tfix mfix rho i) as v eqn:ev. induction h; try discriminate ev.
  - injection ev as -> -> ->. do 4 eexists. split; [eassumption|split; [eassumption|split; [eassumption|reflexivity]]].
  - exact (IHh ev).
Qed.

Lemma vty_pap_view {Γ f args skip t A} : vty Γ (Tpap f args skip) t A ->
  ∑ tf Tf spine, vty Γ f tf Tf × vspine Γ args spine × (t = mkApps tf spine).
Proof.
  intros h. remember (Tpap f args skip) as v eqn:ev. induction h; try discriminate ev.
  - injection ev as -> -> ->. do 3 eexists. split; [eassumption|split; [eassumption|reflexivity]].
  - exact (IHh ev).
Qed.

Lemma vspine_length {Γ vs spine} : vspine Γ vs spine -> #|vs| = #|spine|.
Proof. induction 1; cbn; congruence. Qed.

(** A pap of a λ-nest: the readback binds the arguments into the nest. *)
Lemma pap_clos_rb {Γ c s s' Δ t0 A0 spine spine' A} :
  csub (Σ := Σ) Γ s s' Δ -> code_at Γ #|Δ| c t0 -> Σ ;;; Γ ,,, Δ |- t0 : A0 ->
  spine_rel Γ spine spine' -> #|spine| < tnest_arity c ->
  Σ ;;; Γ |- mkApps (subst0 s t0) spine : A -> LVs Γ s' -> LVa Γ spine' ->
  ∑ t, (t = subst0 (List.rev (map aa_arg spine') ++ s') (drop_lams_t #|spine| t0)) ×
       (dsubst (List.rev (map (fun a => tsd Γ 0 a.(aa_arg)) spine') ++ map (tsd Γ 0) s') 0
           (LazyReadback.drop_lams #|spine| c) = tsd Γ 0 t) ×
       (Σ ;;; Γ |- t : A) × conv Γ (mkApps (subst0 s t0) spine) t A × LV Γ t.
Proof.
  intros hc [ec [hl0 _]] ht0 hs hk ht hls hlsp.
  destruct (code_drop Γ #|spine| c t0 #|Δ| ec ltac:(lia)) as [ed hl].
  destruct (beta_spine wfΣ hInj spine spine' s s' Δ t0 A0 A hc ht0 hl ht hs) as (Θ' & U' & hc' & hlen & hd & hr).
  set (σ' := List.rev (map aa_arg spine') ++ s').
  exists (subst0 σ' (drop_lams_t #|spine| t0)). split; [reflexivity|].
  assert (hlens : #|spine'| = #|spine|) by exact (eq_sym (All2_length hs)).
  destruct (csub_length hc) as [ls ls'].
  split; [|split; [|split]].
  - unfold dsubst. rewrite strip_drop_lams by lia. rewrite ed, tsd_subst.
    unfold σ'. rewrite map_app, map_rev, map_map, length_app, List.length_rev, length_map, hlens, ls'. reflexivity.
  - pose proof (cv := csub_conv wfΣ hInj hc' _ _ hd).
    destruct (reds_nb_cumul wfΣ hInj ht hr) as [c1 h1].
    exact (conv_r wfΣ (conv_at wfΣ cv h1)).
  - pose proof (cv := csub_conv wfΣ hInj hc' _ _ hd).
    destruct (reds_nb_cumul wfΣ hInj ht hr) as [c1 h1].
    exact (conv_trans wfΣ c1 (conv_at wfΣ cv h1)).
  - apply (lv_trans_subst Γ σ' 0).
    + unfold σ'. apply fapp; [apply Forall_rev, Forall_map; exact hlsp|exact hls].
    + unfold σ'. rewrite length_app, List.length_rev, length_map, hlens, ls'. exact (lv_drop_lams _ _ _ _ hl hl0).
Qed.

Lemma subst_app_lift (X s : list term) T : subst (X ++ s) 0 (lift #|X| 0 T) = subst s 0 T.
Proof.
  rewrite subst_app_simpl. cbn. pose proof (e := commut_lift_subst_rec T s #|X| 0 0 ltac:(lia)).
  cbn in e. rewrite <- e. apply simpl_subst_k. reflexivity.
Qed.

(** The fix row's environment, the two instances: [fix_subst] extends a [csub]. *)
Lemma csub_fix {Γ s s' Δ mfix0 i A0} : csub (Σ := Σ) Γ s s' Δ -> Σ ;;; Γ ,,, Δ |- tFix mfix0 i : A0 ->
  csub (Σ := Σ) Γ (map (subst0 s) (fix_subst mfix0) ++ s) (map (subst0 s') (fix_subst mfix0) ++ s')
    (Δ ,,, fix_context mfix0).
Proof.
  intros hc h. destruct (inversion_tFix (wfΣ := wfΣ) h) as (decl & wfΓ & hg & hnth & htys & hbods & hwf & hob).
  assert (hfix : forall j d, nth_error mfix0 j = Some d -> Σ ;;; Γ ,,, Δ |- tFix mfix0 j : d.(dtype)).
  { intros j d hj. exact (type_Fix Σ _ mfix0 j d wfΓ hg hj htys hbods hwf hob). }
  rewrite fix_subst_pre. unfold fix_context.
  assert (gen : forall n, n <= #|mfix0| ->
    csub (Σ := Σ) Γ (map (subst0 s) (pre mfix0 n) ++ s) (map (subst0 s') (pre mfix0 n) ++ s')
      (Δ ,,, List.rev (mapi (fun i d => vass d.(dname) d.(dsort) (lift i 0 d.(dtype))) (firstn n mfix0)))).
  { induction n as [|n IH]; intros hn; [exact hc|].
    destruct (nth_error mfix0 n) as [d|] eqn:hd; [|apply nth_error_None in hd; lia].
    rewrite (firstn_S_nth _ _ _ hd), mapi_app, rev_app_distr. cbn [mapi mapi_rec List.rev app pre map].
    rewrite firstn_length_le; [|lia]. rewrite Nat.add_0_r.
    apply csub_ass; [apply IH; lia|].
    pose proof (e := subst_app_lift (map (subst0 s) (pre mfix0 n)) s (dtype d)).
    rewrite length_map, pre_length in e. rewrite e.
    exact (csub_conv wfΣ hInj hc _ _ (hfix n d hd)). }
  specialize (gen #|mfix0| (le_n _)). rewrite firstn_all in gen. exact gen.
Qed.

(** ** Codes of fixpoint blocks *)

Lemma code_fix_len {Γ d mfix i mfix0} : code_at Γ d (Ifix mfix i) (tFix mfix0 i) -> #|mfix| = #|mfix0|.
Proof.
  intros [e _]. unfold ValueTyped.tsd in e. cbn [trans strip] in e. rewrite LazyReflect.tr_fix in e.
  injection e as e. apply (f_equal (@length _)) in e. rewrite !length_map in e. exact e.
Qed.

Lemma code_fix_comp {Γ d mfix i mfix0 j dd} : code_at Γ d (Ifix mfix i) (tFix mfix0 i) -> nth_error mfix j = Some dd ->
  ∑ d0, (nth_error mfix0 j = Some d0) × (fd_rarg dd = rarg d0) ×
    (strip (fd_body dd) = tsd Γ (#|mfix0| + d) (dbody d0)) × (strip (fd_type dd) = tsd Γ d (dtype d0)).
Proof.
  intros hc hj. pose proof (hl := code_fix_len hc). destruct hc as [e _].
  unfold ValueTyped.tsd in e |- *. cbn [trans strip] in e. rewrite LazyReflect.tr_fix in e.
  injection e as e. rewrite length_map in e.
  destruct (nth_error mfix0 j) as [d0|] eqn:hd0.
  2:{ apply nth_error_None in hd0. apply nth_error_Some_length in hj. lia. }
  exists d0. apply (f_equal (fun l => nth_error l j)) in e. rewrite !nth_error_map, hj, hd0 in e. cbn in e.
  destruct dd as [[[na ty] ra] b]. cbn in e |- *. injection e as _ e1 e2 e3.
  split; [reflexivity|]. split; [exact e2|]. split; [exact e3|exact e1].
Qed.

Lemma code_fix_idx {Γ d mfix i mfix0 k} : code_at Γ d (Ifix mfix i) (tFix mfix0 i) -> code_at Γ d (Ifix mfix k) (tFix mfix0 k).
Proof.
  intros [e hl]. unfold code_at, ValueTyped.tsd in *. cbn [trans strip] in *. rewrite LazyReflect.tr_fix in *.
  rewrite LazyReflect.lv_fix in *. injection e as e. rewrite e. split; [reflexivity|exact hl].
Qed.

Lemma fix_env_dec_eq {Γ d mfix i mfix0 s'} : code_at Γ d (Ifix mfix i) (tFix mfix0 i) -> #|s'| = d ->
  LazyReadback.fix_env_dec mfix (map (tsd Γ 0) s') = map (tsd Γ 0) (map (subst0 s') (fix_subst mfix0) ++ s').
Proof.
  intros hc hs. unfold LazyReadback.fix_env_dec. rewrite (code_fix_len hc), fix_subst_pre.
  generalize #|mfix0| as n. induction n as [|n IH]; [reflexivity|].
  cbn [pre map app]. rewrite IH. f_equal. exact (code_inst (code_fix_idx (k := n) hc) hs).
Qed.

Lemma itele_mkIApps k h l : itele_binder k h = None -> itele_binder k (mkIApps h l) = None.
Proof. destruct l as [|a l]; [exact (fun e => e)|]. intros _. apply LazyReflect.itele_binder_mkIApps_cons. discriminate. Qed.

(** The binder a code's telescope shows is the term's. *)
Lemma itele_binder_tsd Γ : forall t j d, itele_binder j (tsd Γ d t) = telescope_binder j t.
Proof.
  intros t. unfold ValueTyped.tsd. induction t; intros j d; cbn [trans telescope_binder];
    autorewrite with tr; cbn [itele_binder LazyFront.delay LazyFront.strict_policy]; try reflexivity.
  all: try first [ (destruct (Nat.ltb _ _); reflexivity)
                 | (destruct j; [reflexivity|apply IHt2])
                 | apply IHt3
                 | (rewrite LazyReflect.tr_mkApps; apply LazyReflect.itele_binder_mkIApps_cons; discriminate)
                 | (rewrite LazyReflect.tr_mkApps; apply itele_mkIApps; reflexivity)
                 | (apply itele_mkIApps; reflexivity)
                 | (destruct prim as [tg pm]; destruct pm; cbn; autorewrite with tr; reflexivity) ].
Qed.

Lemma telescope_binder_subst σ : forall t j m b, telescope_binder j t = Some b -> telescope_binder j (subst σ m t) = Some b.
Proof.
  induction t; intros j m b e; cbn in e |- *; try discriminate.
  - destruct j; [exact e|]. eapply IHt2; exact e.
  - eapply IHt3; exact e.
Qed.

(** A skip pap of a fixpoint ([GRABREC] entered, the λ-nest of the body under-applied): the
    readback unfolds the block and binds the arguments; the structural term reaches the same instance
    by the non-block unfolding ([rn_fix]: the recursive argument is a constructor, its binder relevant)
    and head β-steps. *)
Lemma pap_fix_rb {Γ mfix i dd s s' Δ mfix0 A0 spine spine' arg A} :
  csub (Σ := Σ) Γ s s' Δ -> code_at Γ #|Δ| (Ifix mfix i) (tFix mfix0 i) -> Σ ;;; Γ ,,, Δ |- tFix mfix0 i : A0 ->
  nth_error mfix i = Some dd -> fd_rel_ok dd = true -> #|spine| < tnest_arity (fd_body dd) ->
  nth_error spine (fd_rarg dd) = Some arg -> isConstruct_app (aa_arg arg) = true ->
  spine_rel Γ spine spine' -> Σ ;;; Γ |- mkApps (subst0 s (tFix mfix0 i)) spine : A -> LVs Γ s' -> LVa Γ spine' ->
  ∑ d0 t, (nth_error mfix0 i = Some d0) ×
       (t = subst0 (List.rev (map aa_arg spine') ++ (map (subst0 s') (fix_subst mfix0) ++ s')) (drop_lams_t #|spine| (dbody d0))) ×
       (dsubst (List.rev (map (fun a => tsd Γ 0 a.(aa_arg)) spine') ++ LazyReadback.fix_env_dec mfix (map (tsd Γ 0) s')) 0
           (LazyReadback.drop_lams #|spine| (fd_body dd)) = tsd Γ 0 t) ×
       (Σ ;;; Γ |- t : A) × conv Γ (mkApps (subst0 s (tFix mfix0 i)) spine) t A × LV Γ t.
Proof.
  intros hc hcode ht0 hnth hrel hk harg hctor hs ht hls hlsp.
  destruct (code_fix_comp hcode hnth) as (d0 & hd0 & er & eb & ety).
  destruct (csub_length hc) as [ls ls'].
  pose proof (hcsub := csub_fix hc ht0).
  set (σ := map (subst0 s) (fix_subst mfix0) ++ s) in hcsub.
  set (σ' := map (subst0 s') (fix_subst mfix0) ++ s') in hcsub.
  cbn [subst] in ht. rewrite Nat.add_0_r in ht.
  set (mfixs := map (map_def (subst s 0) (subst s #|mfix0|)) mfix0) in ht.
  assert (hnths : nth_error mfixs i = Some (map_def (subst s 0) (subst s #|mfix0|) d0)) by (unfold mfixs; rewrite nth_error_map, hd0; reflexivity).
  (* the recursive argument's binder is relevant *)
  assert (hsdom : isSortRel arg.(aa_sdom) Relevant).
  { unfold fd_rel_ok, rel_ok_binder in hrel. destruct (itele_binder (fd_rarg dd) (fd_type dd)) as [na|] eqn:eb'; [|discriminate].
    rewrite <- itele_binder_strip, ety, itele_binder_tsd in eb'. rewrite er in eb'.
    eapply (OriginReady.fix_spine_ready_typed wfΣ hInj ht mfixs i spine); [reflexivity|exact hnths| |].
    - cbn. rewrite <- er. exact harg.
    - rewrite OriginReady.tred_fix_relevance_trans, hnths. cbn.
      rewrite (telescope_binder_subst s _ _ 0 _ eb'). cbn. destruct (binder_relevance na); [reflexivity|discriminate]. }
  assert (r1 : red1a_nb Σ Γ (mkApps (tFix mfixs i) spine) (mkApps (subst0 σ (dbody d0)) spine)).
  { unfold σ. rewrite <- P7_fix_instance. rewrite er in harg. apply (rn_fix Σ Γ mfixs i spine (rarg d0) _ arg).
    - unfold unfold_fix. rewrite hnths. reflexivity.
    - unfold is_constructor. rewrite nth_error_map, harg. exact hctor.
    - exact harg.
    - exact hsdom. }
  pose proof (ht1 := red1a_nb_typing wfΣ hInj ht r1).
  destruct (inversion_tFix (wfΣ := wfΣ) ht0) as (decl & _ & _ & _ & _ & hbods & _).
  pose proof (hb := unlift_TermTyp (All_nth_error _ _ _ _ _ hbods hd0)). cbn in hb. rewrite <- app_context_assoc in hb.
  destruct (code_drop Γ #|spine| (fd_body dd) (dbody d0) (#|mfix0| + #|Δ|) eb ltac:(lia)) as [ed hl].
  destruct (beta_spine wfΣ hInj spine spine' σ σ' (Δ ,,, fix_context mfix0) (dbody d0) _ A hcsub hb hl ht1 hs)
    as (Θ' & U' & hc' & hlen & hd & hr).
  exists d0, (subst0 (List.rev (map aa_arg spine') ++ σ') (drop_lams_t #|spine| (dbody d0))).
  split; [exact hd0|]. split; [reflexivity|].
  assert (hlens : #|spine'| = #|spine|) by exact (eq_sym (All2_length hs)).
  pose proof (cv := csub_conv wfΣ hInj hc' _ _ hd).
  destruct (reds_nb_cumul wfΣ hInj ht1 hr) as [c2 h2].
  pose proof (c1 := red1a_nb_cumul wfΣ hInj ht r1).
  split; [|split; [|split]].
  4:{ apply (lv_trans_subst Γ _ 0).
      - apply fapp; [apply Forall_rev, Forall_map; exact hlsp|].
        unfold σ'. apply fapp; [|exact hls]. rewrite fix_subst_pre.
        apply (lv_pre (i := i) hls). rewrite ls'. exact (proj1 (proj2 hcode)).
      - unfold σ'. rewrite !length_app, List.length_rev, !length_map, fix_subst_length, hlens, ls'.
        exact (lv_drop_lams _ _ _ _ hl (lv_fix_body _ _ _ i i d0 hd0 (proj1 (proj2 hcode)))). }
  - rewrite (fix_env_dec_eq hcode ls'). unfold dsubst. rewrite strip_drop_lams by lia. rewrite ed, tsd_subst.
    unfold σ'. rewrite !map_app, map_rev, map_map, !length_app, List.length_rev, !length_map, fix_subst_length, hlens, ls'.
    rewrite map_map. reflexivity.
  - exact (conv_r wfΣ (conv_at wfΣ cv h2)).
  - cbn [subst]. rewrite Nat.add_0_r. exact (conv_trans wfΣ c1 (conv_trans wfΣ c2 (conv_at wfΣ cv h2))).
Qed.

Lemma subst_lift1 a s k X : subst (a :: s) k (lift 1 k X) = subst s k X.
Proof.
  change (a :: s) with ([a] ++ s). rewrite subst_app_simpl. cbn [length].
  rewrite <- (commut_lift_subst_rec X s 1 k k) by lia. apply simpl_subst_k. reflexivity.
Qed.

Lemma map_subst_lift1 a s k l : map (subst (a :: s) k) (map (lift 1 k) l) = map (subst s k) l.
Proof. induction l; cbn; [reflexivity|]. f_equal; [apply subst_lift1|exact IHl]. Qed.

Lemma subst_case_lift1 a s ci p brs :
  subst (a :: s) 0 (tCase ci (map_predicate_k id (lift 1) 0 p) (tRel 0) (map_branches_k (lift 1) id 0 brs))
  = tCase ci (map_predicate_k id (subst s) 0 p) a (map_branches_k (subst s) id 0 brs).
Proof.
  cbn [subst]. rewrite ?lift0_p. f_equal.
  all: try (cbn; apply lift0_p).
  - destruct p; unfold map_predicate_k; cbn. f_equal.
    all: first [apply subst_lift1 | apply map_subst_lift1].
  - induction brs as [|[ctx b] brs IH]; [reflexivity|]. cbn. f_equal; [|exact IH]. unfold map_branch_k. cbn. f_equal. apply subst_lift1.
Qed.

(** A stuck match: its parameters, predicate and branches are code over the switch's environment,
    its scrutinee a value.  The two instances are compared through the code with the scrutinee
    abstracted as the LAST environment slot, typed at the node's own inductive type
    ([tInd ci p.(puinst) (pparams ++ pindices)], [case_side_conditions.indices_eq]). *)
Lemma switch_rb {Γ s s' Δ t0 T tv tv'} :
  csub (Σ := Σ) Γ s s' Δ -> (∑ ci p c brs, t0 = tCase ci p c brs) -> Σ ;;; Γ ,,, Δ |- t0 : T ->
  rs Γ tv tv' -> rs Γ (set_scrut (subst0 s t0) tv) (set_scrut (subst0 s' t0) tv').
Proof.
  intros hc (ci & p & c & brs & ->) ht hv U hU.
  destruct (inversion_tCase (wfΣ := wfΣ) ht) as (md & idl & indices & ps & hd & hret & hcs & hside & hbr & hct).
  set (ScrT := tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) in hcs.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hcs) as [sS hS].
  set (na := {| binder_name := nAnon; binder_relevance := relevance_of_sort sS |}).
  assert (hwf : wf_local Σ (Γ ,,, Δ ,, vass na sS ScrT)).
  { apply All_local_env_snoc; [exact (typing_wf_local ht)|]. exact (tt, (sS; (hS, conj eq_refl eq_refl))). }
  pose proof (hl := weakening_typing (wfΣ := wfΣ) (Γ := Γ ,,, Δ) (Γ' := []) (Γ'' := [vass na sS ScrT]) hwf ht).
  cbn [lift lift_context length] in hl. unfold app_context at 1 in hl. cbn [app] in hl.
  destruct (inversion_tCase (wfΣ := wfΣ) hl) as (md' & idl' & ind' & ps' & hd' & hret' & hcs' & hside' & hbr' & hct').
  set (p1 := map_predicate_k id (lift 1) 0 p) in *.
  assert (hrel : Σ ;;; Γ ,,, Δ ,, vass na sS ScrT |- tRel 0 : tInd ci.(ci_ind) p1.(puinst) (p1.(pparams) ++ ind')).
  { pose proof (h0 := type_Rel Σ _ 0 _ hwf eq_refl). cbn in h0.
    destruct hside as [_ _ _ _ _ _ _ _ _ _ ie _]. destruct hside' as [_ _ _ _ _ _ _ _ _ _ ie' _].
    rewrite <- ie'. unfold ScrT in h0. rewrite <- ie in h0. rewrite map_app in h0. unfold p1, ScrT. rewrite <- ie. cbn. exact h0. }
  pose proof (ht1 := type_Case Σ _ ci p1 (tRel 0) _ ind' ps' md' idl' hd' hret' hrel hside' hbr'
                      (case_type_sorting hd' hret' hside' hrel)).
  assert (hcsub : csub (Σ := Σ) Γ (tv :: s) (tv' :: s') (Δ ,, vass na sS ScrT)).
  { apply csub_ass; [exact hc|]. apply hv.
    cbn [subst set_scrut] in hU. destruct (inversion_tCase (wfΣ := wfΣ) hU) as (md2 & idl2 & ind2 & ps2 & _ & _ & hc2 & hside2 & _).
    destruct hside as [_ _ _ _ _ _ _ _ _ _ ie _]. destruct hside2 as [_ _ _ _ _ _ _ _ _ _ ie2 _].
    unfold ScrT. rewrite <- ie. cbn [subst]. rewrite <- ie2 in hc2. cbn in hc2. rewrite map_app. exact hc2. }
  pose proof (cv := csub_conv wfΣ hInj hcsub _ _ ht1).
  unfold p1 in cv. rewrite !subst_case_lift1 in cv. cbn [subst set_scrut] in hU |- *.
  exact (conv_at wfΣ cv hU).
Qed.

(** ** Helpers of the main induction *)

Lemma vty_ctor_term {Γ v t A} : vty Γ v t A -> tis_ctor v = true -> isConstruct_app t = true.
Proof.
  induction 1; cbn; try discriminate; try (intros; reflexivity).
  - destruct a; cbn; try discriminate. intros _. inversion v.
  - exact IHX.
Qed.

Lemma vspine_nth {Γ vs spine n v} : vspine Γ vs spine -> nth_error vs n = Some v ->
  ∑ a, (nth_error spine n = Some a) × vty Γ v a.(aa_arg) a.(aa_dom).
Proof.
  intros h. induction h as [|v' vs a spine hv _ IH] in n |- *; intros e; destruct n; cbn in e; try discriminate.
  - injection e as <-. exists a. split; [reflexivity|exact hv].
  - exact (IH _ e).
Qed.

Lemma switch_code {Γ} {Δ : context} {ci pars pr c brs t0} {s : list term} {tv} : code_at Γ #|Δ| (Icase ci pars pr c brs) t0 -> #|s| = #|Δ| ->
  ∑ ci0 p0 c0 brs0, (t0 = tCase ci0 p0 c0 brs0) ×
    (tsd Γ 0 (set_scrut (subst0 s t0) tv) = switch_term (map (tsd Γ 0) s) ci pars pr (tsd Γ 0 tv) brs).
Proof.
  intros hc l2. pose proof (ei := code_inst (s := s) hc l2).
  destruct hc as [ec _]. cbn [strip] in ec.
  destruct (tsd_case_shape _ _ _ _ _ _ _ _ (eq_sym ec)) as (ci0 & p0 & c0 & brs0 & ->).
  exists ci0, p0, c0, brs0. split; [reflexivity|].
  rewrite tsd_set_scrut; [|cbn [subst]; do 4 eexists; reflexivity].
  rewrite <- ei, dsubst_case. unfold switch_term, dbrs. rewrite Nat.add_0_r. f_equal.
  apply map_ext. intros br. rewrite Nat.add_0_r. reflexivity.
Qed.

(** A pap or accumulator read back as an application: congruence. *)
Lemma app_rb {Γ tf tf' Tf spine spine' A} :
  conv Γ tf tf' Tf -> spine_rel Γ spine spine' -> Σ ;;; Γ |- mkApps tf spine : A ->
  (Σ ;;; Γ |- mkApps tf' spine' : A) × conv Γ (mkApps tf spine) (mkApps tf' spine') A.
Proof.
  intros hcf hs ht. pose proof (c := mkApps_rs wfΣ (rs_of_conv wfΣ hcf) hs A ht). exact (conv_r wfΣ c, c).
Qed.

(** ** The structural readback of a derivation (W3-HOLDS-PLAN, amendment A1)

    [rb h] is the term [trbw] reads back, computed from the derivation [h] instead of from the
    value: the closure, fixpoint, let and switch instances at the readbacks of their environments,
    a thunk at its code, never at its forced value (F3: [trbw] reads a thunk back as its code), a
    global thunk at its atom, and a pap of a λ-nest (a skip-fix) β-bound into the nest exactly when
    [trbw] does ([pap_beta] is [trbw_pap]'s test).  [rbfun] is the λ-nest a pap head enters (its
    body and environment), [rbapp] the application readback of a pap (the [TAfix] head, which
    [trbw_afix] reads back without β).  [rbapp]'s fallback is the structural term: a [Tpap] value
    is typed only by [vty_pap] and [vty_cumul], and calling [rb] on [h] itself is not structural. *)
Definition pap_beta (f : tvalue) (args : list tvalue) (skip : bool) : bool :=
  match f, skip with
  | Tclos c _, false => Nat.ltb #|args| (tnest_arity c)
  | Tfix mfix _ i, true =>
      match nth_error mfix i with
      | Some d => Nat.ltb (fd_rarg d) #|args| && Nat.ltb #|args| (tnest_arity (fd_body d))
      | None => false
      end
  | _, _ => false
  end.

Fixpoint rb {Γ v t A} (h : vty Γ v t A) {struct h} : term :=
  match h with
  | vty_clos _ _ _ _ t0 _ hs _ _ _ => subst0 (rbs hs) t0
  | vty_fix _ _ i _ _ mfix0 _ hs _ _ => subst0 (rbs hs) (tFix mfix0 i)
  | vty_thunk _ _ _ _ _ t0 _ hs _ _ _ => subst0 (rbs hs) t0
  | vty_gthunk _ _ _ _ t _ _ _ _ _ => t
  | vty_pap f args skip _ _ _ _ hf hsp _ =>
      if pap_beta f args skip then
        match rbfun hf with
        | Some (b, env) => subst0 (List.rev (map aa_arg (rbsp hsp)) ++ env) (drop_lams_t #|args| b)
        | None => mkApps (rb hf) (rbsp hsp)
        end
      else mkApps (rb hf) (rbsp hsp)
  | vty_block _ _ _ _ _ _ _ ps0 _ ind k u _ _ hs _ hfs _ _ => tConstruct ind k u (map (subst0 (rbs hs)) ps0 ++ rbargs hfs)
  | vty_prod na _ _ _ _ _ _ _ _ B0 sA sB hA hs _ _ _ => tProd na sA sB (rb hA) (subst (rbs hs) 1 B0)
  | vty_accu _ _ _ _ _ ha hsp _ => mkApps (rba ha) (rbsp hsp)
  | vty_accu_ind _ _ ind u _ _ _ hts _ => tInd ind u (rbargs hts)
  | vty_accu_ctor _ _ ind k u _ _ _ hts _ => tConstruct ind k u (rbargs hts)
  | vty_cumul _ _ _ _ _ h _ _ => rb h
  end
with rbfun {Γ v t A} (h : vty Γ v t A) {struct h} : option (term * list term) :=
  match h with
  | vty_clos _ _ _ _ t0 _ hs _ _ _ => Some (t0, rbs hs)
  | vty_fix _ _ i _ _ mfix0 _ hs _ _ =>
      match nth_error mfix0 i with
      | Some d0 => Some (dbody d0, map (subst0 (rbs hs)) (fix_subst mfix0) ++ rbs hs)
      | None => None
      end
  | vty_cumul _ _ _ _ _ h _ _ => rbfun h
  | _ => None
  end
with rbapp {Γ v t A} (h : vty Γ v t A) {struct h} : term :=
  match h with
  | vty_pap _ _ _ _ _ _ _ hf hsp _ => mkApps (rb hf) (rbsp hsp)
  | vty_cumul _ _ _ _ _ h _ _ => rbapp h
  | _ => t
  end
with rba {Γ a t} (h : vatom Γ a t) {struct h} : term :=
  match h with
  | va_id _ t _ _ _ _ => t
  | va_clos _ _ _ hv => rb hv
  | va_let _ _ _ _ _ _ _ t0 _ hs _ _ => subst0 (rbs hs) t0
  | va_fix _ _ _ _ _ _ a hr hfp _ => mkApps (rbapp hfp) [set_arg a (rb hr)]
  | va_proj _ _ _ _ pr u pars sp hv _ => tProj pr u pars sp (rb hv)
  | va_switch _ _ _ _ _ _ _ _ _ t0 _ _ _ hs _ _ hv => set_scrut (subst0 (rbs hs) t0) (rb hv)
  end
with rbs {Γ vs s Δ} (h : vtys Γ vs s Δ) {struct h} : list term :=
  match h with
  | vtys_nil => []
  | vtys_ass _ _ _ _ _ _ _ _ hs hv => rb hv :: rbs hs
  | vtys_def _ _ _ _ _ _ _ _ _ hs hv _ => rb hv :: rbs hs
  end
with rbsp {Γ vs spine} (h : vspine Γ vs spine) {struct h} : list (app_annot_ term) :=
  match h with
  | vsp_nil => []
  | vsp_cons _ _ a _ hv hs => set_arg a (rb hv) :: rbsp hs
  end
with rbargs {Γ vs ts} (h : vargs Γ vs ts) {struct h} : list term :=
  match h with
  | vargs_nil => []
  | vargs_cons _ _ _ _ _ hv hs => rb hv :: rbargs hs
  end.

Section Main.
Context (F : flags) (dA : gidx -> bool) (Ft : flags) (mr : mreadings) (glob : gidx -> il).
Local Notation twf := (twf F dA Ft mr glob).
Local Notation twf_atom := (twf_atom F dA Ft mr glob).

Lemma twf_clos_inv {t rho} : twf (Tclos t rho) -> Forall twf rho.
Proof. intros h; inversion h; subst; assumption. Qed.
Lemma twf_fix_inv {mfix rho i} : twf (Tfix mfix rho i) -> Forall twf rho.
Proof. intros h; inversion h; subst; assumption. Qed.
Lemma twf_thunk_inv {og p e th} : twf (Tthunk (og, p, e) th) -> Forall twf e.
Proof. intros h; inversion h; subst; assumption. Qed.
Lemma twf_pap_inv {f args skip} : twf (Tpap f args skip) -> twf f /\ Forall twf args /\ pap_ok F f args skip.
Proof. intros h; inversion h; subst; auto. Qed.
Lemma twf_blk_inv {r np bt prho fs} : twf (Tblock r np bt prho fs) -> Forall twf prho /\ Forall twf fs.
Proof. intros h; inversion h; subst; auto. Qed.
Lemma twf_prod_inv {na vA vB} : twf (Tprod na vA vB) -> twf vA /\ twf vB.
Proof. intros h; inversion h; subst; auto. Qed.
Lemma twf_accu_inv {a args} : twf (Taccu a args) -> twf_atom a /\ Forall twf args.
Proof. intros h; inversion h; subst; auto. Qed.
Lemma twfa_clos_inv {v} : twf_atom (TAclos v) -> twf v.
Proof. intros h; inversion h; subst; assumption. Qed.
Lemma twfa_let_inv {na d A b rho} : twf_atom (TAlet na d A b rho) -> Forall twf rho.
Proof. intros h; inversion h; subst; assumption. Qed.
Lemma twfa_fix_inv {r fp} : twf_atom (TAfix r fp) -> twf r /\
  exists mfix rho i args, fp = Tpap (Tfix mfix rho i) args true /\ twf (Tfix mfix rho i) /\ Forall twf args.
Proof. intros h; inversion h; subst. split; [assumption|]. do 4 eexists. split; [reflexivity|]. auto. Qed.
Lemma twfa_proj_inv {p v} : twf_atom (TAproj p v) -> twf v.
Proof. intros h; inversion h; subst; assumption. Qed.
Lemma twfa_switch_inv {ci pars pr v brs rho} : twf_atom (TAswitch ci pars pr v brs rho) -> twf v /\ Forall twf rho.
Proof. intros h; inversion h; subst; auto. Qed.

Fixpoint vty_rb {Γ v t A} (h : vty Γ v t A) {struct h} : twf v -> forall x, LazyReadback.trbw v = Some x ->
  ∥(x = tsd Γ 0 (rb h)) × (Σ ;;; Γ |- rb h : A) × conv Γ t (rb h) A × LV Γ (rb h)∥
with vapp_rb {Γ v t A} (h : vty Γ v t A) {struct h} : forall f args skip, v = Tpap f args skip ->
  twf f -> Forall twf args -> forall tf ts, LazyReadback.trbw f = Some tf -> LazyReadback.trbws args = Some ts ->
  ∥(mkIApps tf ts = tsd Γ 0 (rbapp h)) × (Σ ;;; Γ |- rbapp h : A) × conv Γ t (rbapp h) A × LV Γ (rbapp h)∥
with vclos_rb {Γ v t A} (h : vty Γ v t A) {struct h} : forall c rho, v = Tclos c rho -> Forall twf rho ->
  forall es, LazyReadback.trbws rho = Some es ->
  ∥∑ Δ s s' t0 A0, (t = subst0 s t0) × code_at Γ #|Δ| c t0 × (Σ ;;; Γ ,,, Δ |- t0 : A0) ×
     csub (Σ := Σ) Γ s s' Δ × (es = map (tsd Γ 0) s') × LVs Γ s' × (rbfun h = Some (t0, s'))∥
with vfixv_rb {Γ v t A} (h : vty Γ v t A) {struct h} : forall mfix rho i, v = Tfix mfix rho i -> Forall twf rho ->
  forall es, LazyReadback.trbws rho = Some es ->
  ∥∑ Δ s s' mfix0 A0, (t = subst0 s (tFix mfix0 i)) × code_at Γ #|Δ| (Ifix mfix i) (tFix mfix0 i) ×
     (Σ ;;; Γ ,,, Δ |- tFix mfix0 i : A0) × csub (Σ := Σ) Γ s s' Δ × (es = map (tsd Γ 0) s') × LVs Γ s' ×
     (rbfun h = match nth_error mfix0 i with
                | Some d0 => Some (dbody d0, map (subst0 s') (fix_subst mfix0) ++ s')
                | None => None
                end)∥
with vatom_rb {Γ a t} (h : vatom Γ a t) {struct h} : twf_atom a -> forall x, LazyReadback.trbw_atom a = Some x ->
  ∥(x = tsd Γ 0 (rba h)) × rs Γ t (rba h) × LV Γ (rba h)∥
with vtys_rb {Γ vs s Δ} (h : vtys Γ vs s Δ) {struct h} : Forall twf vs -> forall es, LazyReadback.trbws vs = Some es ->
  ∥(es = map (tsd Γ 0) (rbs h)) × csub (Σ := Σ) Γ s (rbs h) Δ × LVs Γ (rbs h)∥
with vspine_rb {Γ vs spine} (h : vspine Γ vs spine) {struct h} : Forall twf vs -> forall ts, LazyReadback.trbws vs = Some ts ->
  ∥(ts = map (fun a => tsd Γ 0 a.(aa_arg)) (rbsp h)) × spine_rel Γ spine (rbsp h) × LVa Γ (rbsp h)∥
with vargs_rb {Γ vs ts} (h : vargs Γ vs ts) {struct h} : Forall twf vs -> forall es, LazyReadback.trbws vs = Some es ->
  ∥(es = map (tsd Γ 0) (rbargs h)) × All2 (rs Γ) ts (rbargs h) × LVs Γ (rbargs h)∥.
Proof.
  - destruct h as [c rho Δ s t0 A hs hc hl ht|mfix rho i Δ s mfix0 A hs hc ht|p e th Δ s t0 A hs hc ht hth
      |g p e th t A ha hc ht hth|f args skip tf Tf spine A hf hsp ht|r np bt prho fs Δ s ps0 fts ind k u A hc hs hps hfs ht hnp
      |na vA cA A B rho Δ s A0 B0 sA sB hA hs hc ht hcA|a args ta spine A ha hsp ht|g args ind u ts A hc hts ht
      |r args ind k u ts A hc hts ht|v t A B s h hB hAB]; intros hw x ex; cbn [rb].
    + (* closure *)
      rewrite LazyReadbackFacts.trbw_clos in ex. destruct (LazyReadback.trbws rho) as [es|] eqn:ees; [|discriminate].
      injection ex as <-. destruct (vtys_rb _ _ _ _ hs (twf_clos_inv hw) es ees) as [(-> & hcs & hls)]. set (s' := rbs hs) in *.
      destruct (csub_length hcs) as [_ l2]. pose proof (cv := csub_conv wfΣ hInj hcs _ _ ht).
      constructor. split; [exact (code_inst hc l2)|]. exact (conv_r wfΣ cv, (cv, code_lv_inst hc l2 hls)).
    + rewrite LazyReadbackFacts.trbw_fix in ex. destruct (LazyReadback.trbws rho) as [es|] eqn:ees; [|discriminate].
      injection ex as <-. destruct (vtys_rb _ _ _ _ hs (twf_fix_inv hw) es ees) as [(-> & hcs & hls)]. set (s' := rbs hs) in *.
      destruct (csub_length hcs) as [_ l2]. pose proof (cv := csub_conv wfΣ hInj hcs _ _ ht).
      constructor. split; [exact (code_inst hc l2)|]. exact (conv_r wfΣ cv, (cv, code_lv_inst hc l2 hls)).
    + rewrite LazyReadbackFacts.trbw_thunk in ex. destruct (LazyReadback.trbws e) as [es|] eqn:ees; [|discriminate].
      injection ex as <-. destruct (vtys_rb _ _ _ _ hs (twf_thunk_inv hw) es ees) as [(-> & hcs & hls)]. set (s' := rbs hs) in *.
      destruct (csub_length hcs) as [_ l2]. pose proof (cv := csub_conv wfΣ hInj hcs _ _ ht).
      constructor. split; [exact (code_inst hc l2)|]. exact (conv_r wfΣ cv, (cv, code_lv_inst hc l2 hls)).
    + cbn in ex. injection ex as <-. constructor. split; [exact (proj1 hc)|]. exact (ht, (conv_refl ht, proj1 (proj2 hc))).
    + (* pap *)
      destruct (twf_pap_inv hw) as (hwf & hwa & hok). rewrite LazyReadbackFacts.trbw_pap in ex.
      destruct (LazyReadback.trbws args) as [ts|] eqn:ets; [|discriminate].
      destruct (vspine_rb _ _ _ hsp hwa ts ets) as [(-> & hsr & hlsp)]. set (sp' := rbsp hsp) in *.
      assert (hlen : #|args| = #|spine|) by exact (vspine_length hsp).
      destruct f as [c rho|f0 pargs sk|mfix rho i|og th|r np bt prho fs|na vA vB|ata aargs|]; cbn in hok; try contradiction.
      * destruct hok as (-> & _ & hk). destruct (LazyReadback.trbws rho) as [es|] eqn:ees; [|discriminate].
        destruct (vclos_rb _ _ _ _ hf _ _ eq_refl (twf_clos_inv hwf) es ees) as [(Δ & s & s' & t0 & A0 & -> & hc & ht0 & hcs & -> & hls & erf)].
        cbn [pap_beta]. rewrite (proj2 (Nat.ltb_lt _ _) hk) in ex |- *. rewrite erf. cbv beta iota.
        injection ex as <-. rewrite hlen in hk |- *.
        destruct (pap_clos_rb hcs hc ht0 hsr hk ht hls hlsp) as (t' & -> & e' & ht' & c' & hl').
        constructor. split; [|exact (ht', (c', hl'))]. rewrite <- e'. reflexivity.
      * destruct hok as (dd & hdd & hsk). destruct skip.
        { destruct hsk as (_ & hrel & _ & (a & harg & hctor) & hk).
          destruct (LazyReadback.trbws rho) as [es|] eqn:ees; [|discriminate]. cbn [pap_beta]. rewrite hdd in ex |- *.
          rewrite (proj2 (Nat.ltb_lt _ _) (nth_error_Some_length harg)), (proj2 (Nat.ltb_lt _ _) hk) in ex |- *.
          cbn in ex. cbn [andb]. injection ex as <-.
          destruct (vfixv_rb _ _ _ _ hf _ _ _ eq_refl (twf_fix_inv hwf) es ees) as [(Δ & s & s' & mfix0 & A0 & -> & hc & ht0 & hcs & -> & hls & erf)].
          destruct (vspine_nth hsp harg) as (ar & har & hva).
          rewrite hlen in hk |- *.
          destruct (pap_fix_rb hcs hc ht0 hdd hrel hk har (vty_ctor_term hva hctor) hsr ht hls hlsp) as (d0 & t' & hd0 & -> & e' & ht' & c' & hl').
          rewrite erf, hd0. cbv beta iota.
          constructor. split; [|exact (ht', (c', hl'))]. rewrite <- e'. reflexivity. }
        {           destruct (LazyReadback.trbw (Tfix mfix rho i)) as [xf|] eqn:ef; [|discriminate]. injection ex as <-.
          destruct (vty_rb _ _ _ _ hf hwf xf ef) as [(-> & _ & cf' & hlf)]. set (tf' := rb hf) in *. cbn [pap_beta].
          destruct (app_rb cf' hsr ht) as [ht' c]. constructor. split; [|exact (ht', (c, lv_mkApps_ok hlf hlsp))].
          rewrite tsd_mkApps. reflexivity. }
    + (* block *)
      destruct (twf_blk_inv hw) as [hwp hwf]. rewrite LazyReadbackFacts.trbw_blk in ex.
      destruct (LazyReadback.trbws prho) as [es|] eqn:ees; [|discriminate].
      destruct (LazyReadback.trbws fs) as [xs|] eqn:exs; [|discriminate]. injection ex as <-.
      destruct (vtys_rb _ _ _ _ hs hwp es ees) as [(-> & hcs & hls)]. set (s' := rbs hs) in *.
      destruct (vargs_rb _ _ _ hfs hwf xs exs) as [(-> & hfr & hlf)]. set (fts' := rbargs hfs) in *.
      destruct (csub_length hcs) as [_ l2].
      set (t' := tConstruct ind k u (map (subst0 s') ps0 ++ fts')).
      assert (c : conv Γ (tConstruct ind k u (map (subst0 s) ps0 ++ fts)) t' A).
      { apply (construct_rs wfΣ); [|exact ht]. apply All2_app_rs; [|exact hfr].
        clear -hps hcs wfΣ hInj gcc. induction hps as [|p p0 ps ps0' [_ [T hT]] _ IH]; constructor; [|exact IH].
        exact (rs_of_conv wfΣ (csub_conv wfΣ hInj hcs _ _ hT)). }
      assert (hlv : LV Γ t').
      { unfold t'. pose proof (h0 := proj1 (proj2 hc)).
        cbn [trans] in h0 |- *. rewrite LazyReflect.lv_mkApps in h0 |- *. cbn [concat map] in h0. rewrite ?app_nil_r in h0.
        apply fapp; [exact h0|]. apply Forall_concat, Forall_map. rewrite map_app. apply fapp.
        - clear -hps l2 hls. apply Forall_map. induction hps as [|p p0 ps ps0' [hc0 _] _ IH]; constructor; [|exact IH].
          exact (code_lv_inst hc0 l2 hls).
        - apply Forall_map. exact hlf. }
      constructor. split; [|exact (conv_r wfΣ c, (c, hlv))].
      unfold t'. rewrite tsd_construct, <- (proj1 hc), map_app, map_map. f_equal. f_equal. f_equal.
      clear -hps l2. induction hps as [|p p0 ps ps0' [hc0 _] _ IH]; [reflexivity|]. cbn [map]. rewrite IH, (code_inst hc0 l2). reflexivity.
    + (* product *)
      destruct (twf_prod_inv hw) as [hwA hwB]. rewrite LazyReadbackFacts.trbw_prod in ex.
      destruct (LazyReadback.trbw vA) as [xA|] eqn:exA; [|discriminate].
      rewrite LazyReadbackFacts.trbw_clos in ex. destruct (LazyReadback.trbws rho) as [es|] eqn:ees; [|discriminate].
      cbn in ex. injection ex as <-.
      destruct (vty_rb _ _ _ _ hA hwA xA exA) as [(-> & _ & cAc & hlA)]. set (cA' := rb hA) in *.
      destruct (vtys_rb _ _ _ _ hs (twf_clos_inv hwB) es ees) as [(-> & hcs & hls)]. set (s' := rbs hs) in *.
      destruct (csub_length hcs) as [_ l2].
      assert (hlv : LV Γ (tProd na sA sB cA' (subst s' 1 B0))).
      { pose proof (h0 := proj1 (proj2 hc)). cbn [trans] in h0 |- *.
        rewrite LazyReflect.lv_prod in h0 |- *. apply Forall_app_inv in h0 as [_ hB0]. apply fapp; [exact hlA|].
        apply (lv_trans_subst Γ s' 1); [exact hls|]. rewrite l2. exact hB0. }
      pose proof (cP := csub_conv wfΣ hInj hcs _ _ ht). cbn [subst] in cP.
      destruct (inversion_tProd (wfΣ := wfΣ) ht) as [hA0 _].
      pose proof (cA0 := csub_conv wfΣ hInj hcs _ _ (unlift_TypUniv hA0)). cbn [subst] in cA0.
      pose proof (hP := conv_l wfΣ cP). pose proof (hP' := conv_r wfΣ cP).
      assert (c1 : conv Γ (tProd na sA sB cA (subst s 1 B0)) (tProd na sA sB (subst0 s A0) (subst s 1 B0)) (tSort (Sort.sort_of_product sA sB))).
      { apply conv_sym. exact (prod_dom_conv wfΣ hP hcA). }
      assert (c3 : conv Γ (tProd na sA sB (subst0 s' A0) (subst s' 1 B0)) (tProd na sA sB cA' (subst s' 1 B0)) (tSort (Sort.sort_of_product sA sB))).
      { apply (prod_dom_conv wfΣ hP').
        exact (conv_at wfΣ (conv_trans wfΣ (conv_sym cA0) (conv_trans wfΣ hcA cAc)) (conv_r wfΣ cA0)). }
      pose proof (c := conv_trans wfΣ c1 (conv_trans wfΣ cP c3)).
      constructor. split; [|exact (conv_r wfΣ c, (c, hlv))].
      destruct hc as [e _]. unfold ValueTyped.tsd in e. cbn [strip trans] in e. rewrite LazyReflect.tr_prod in e.
      injection e as _ eB. unfold ValueTyped.tsd. cbn [trans]. rewrite LazyReflect.tr_prod.
      change (LazyFront.trans_at decls (tbd #|Γ|) (LazyFront.front_level decls) LazyFront.strict_policy 1 (trans (subst s' 1 B0)))
        with (tsd Γ 1 (subst s' 1 B0)).
      rewrite tsd_subst, eB, l2. reflexivity.
    + (* accumulator *)
      destruct (twf_accu_inv hw) as [hwa hws]. rewrite LazyReadbackFacts.trbw_accu in ex.
      destruct (LazyReadback.trbw_atom a) as [xa|] eqn:exa; [|discriminate].
      destruct (LazyReadback.trbws args) as [xs|] eqn:exs; [|discriminate]. injection ex as <-.
      destruct (vatom_rb _ _ _ ha hwa xa exa) as [(-> & ra & hla)]. set (ta' := rba ha) in *.
      destruct (vspine_rb _ _ _ hsp hws xs exs) as [(-> & hsr & hlsp)]. set (sp' := rbsp hsp) in *.
      pose proof (c := mkApps_rs wfΣ ra hsr A ht).
      constructor. split; [|exact (conv_r wfΣ c, (c, lv_mkApps_ok hla hlsp))]. rewrite tsd_mkApps. reflexivity.
    + destruct (twf_accu_inv hw) as [_ hws]. rewrite LazyReadbackFacts.trbw_accu in ex. cbn in ex.
      destruct (LazyReadback.trbws args) as [xs|] eqn:exs; [|discriminate]. injection ex as <-.
      destruct (vargs_rb _ _ _ hts hws xs exs) as [(-> & hr & hlts)]. set (ts' := rbargs hts) in *.
      pose proof (c := ind_rs wfΣ hr A ht).
      assert (hlv : LV Γ (tInd ind u ts')).
      { pose proof (h0 := proj1 (proj2 hc)). cbn [trans] in h0 |- *. rewrite LazyReflect.lv_mkApps in h0 |- *.
        cbn [concat map] in h0. rewrite ?app_nil_r in h0. apply fapp; [exact h0|].
        apply Forall_concat, Forall_map, Forall_map. exact hlts. }
      constructor. split; [|exact (conv_r wfΣ c, (c, hlv))].
      rewrite tsd_ind, <- (proj1 hc). reflexivity.
    + destruct (twf_accu_inv hw) as [_ hws]. rewrite LazyReadbackFacts.trbw_accu in ex. cbn in ex.
      destruct (LazyReadback.trbws args) as [xs|] eqn:exs; [|discriminate]. injection ex as <-.
      destruct (vargs_rb _ _ _ hts hws xs exs) as [(-> & hr & hlts)]. set (ts' := rbargs hts) in *.
      pose proof (c := construct_rs wfΣ hr A ht).
      assert (hlv : LV Γ (tConstruct ind k u ts')).
      { pose proof (h0 := proj1 (proj2 hc)). cbn [trans] in h0 |- *. rewrite LazyReflect.lv_mkApps in h0 |- *.
        cbn [concat map] in h0. rewrite ?app_nil_r in h0. apply fapp; [exact h0|].
        apply Forall_concat, Forall_map, Forall_map. exact hlts. }
      constructor. split; [|exact (conv_r wfΣ c, (c, hlv))].
      rewrite tsd_construct, <- (proj1 hc). reflexivity.
    + destruct (vty_rb _ _ _ _ h hw x ex) as [(e' & ht' & c & hl')].
      constructor. split; [exact e'|]. split; [exact (type_Cumul Σ Γ _ _ _ _ ht' hB hAB)|].
      exact (conv_at wfΣ c (type_Cumul Σ Γ _ _ _ _ (vty_typing wfΣ hInj h) hB hAB), hl').
  - (* the application readback of a pap *)
    destruct h as [c rho Δ s t0 A hs hc hl ht|mfix rho i Δ s mfix0 A hs hc ht|p e th Δ s t0 A hs hc ht hth
      |g p e th t A ha hc ht hth|f args skip tf Tf spine A hf hsp ht|r np bt prho fs Δ s ps0 fts ind k u A hc hs hps hfs ht hnp
      |na vA cA A B rho Δ s A0 B0 sA sB hA hs hc ht hcA|a args ta spine A ha hsp ht|g args ind u ts A hc hts ht
      |r args ind k u ts A hc hts ht|v t A B s h hB hAB];
      intros f' args' skip' ev hwf hwa tf' ts' ef ea; try discriminate ev; cbn [rbapp].
    + injection ev as -> -> ->.
      destruct (vty_rb _ _ _ _ hf hwf tf' ef) as [(-> & _ & cf' & hlf)]. set (tf'' := rb hf) in *.
      destruct (vspine_rb _ _ _ hsp hwa ts' ea) as [(-> & hsr & hlsp)]. set (sp' := rbsp hsp) in *.
      destruct (app_rb cf' hsr ht) as [ht' c]. constructor. split; [|exact (ht', (c, lv_mkApps_ok hlf hlsp))].
      rewrite tsd_mkApps. reflexivity.
    + destruct (vapp_rb _ _ _ _ h _ _ _ ev hwf hwa _ _ ef ea) as [(e' & ht' & c & hl')].
      constructor. split; [exact e'|]. split; [exact (type_Cumul Σ Γ _ _ _ _ ht' hB hAB)|].
      exact (conv_at wfΣ c (type_Cumul Σ Γ _ _ _ _ (vty_typing wfΣ hInj h) hB hAB), hl').
  - destruct h as [c rho Δ s t0 A hs hc hl ht| | | | | | | | | |v t A B s h hB hAB];
      intros c' rho' ev hw es ees; try discriminate ev; cbn [rbfun].
    + injection ev as <- <-. destruct (vtys_rb _ _ _ _ hs hw es ees) as [(-> & hcs & hls)].
      constructor. exists Δ, s, (rbs hs), t0, A. exact (eq_refl, (hc, (ht, (hcs, (eq_refl, (hls, eq_refl)))))).
    + exact (vclos_rb _ _ _ _ h _ _ ev hw es ees).
  - destruct h as [|mfix rho i Δ s mfix0 A hs hc ht| | | | | | | | |v t A B s h hB hAB];
      intros mfix' rho' i' ev hw es ees; try discriminate ev; cbn [rbfun].
    + injection ev as <- <- <-. destruct (vtys_rb _ _ _ _ hs hw es ees) as [(-> & hcs & hls)].
      constructor. exists Δ, s, (rbs hs), mfix0, A. exact (eq_refl, (hc, (ht, (hcs, (eq_refl, (hls, eq_refl)))))).
    + exact (vfixv_rb _ _ _ _ h _ _ _ ev hw es ees).
  - (* atoms *)
    destruct h as [g t A hat hc ht|v t A hv|na d A b rho Δ s t0 T hs hc ht|r fp tr Tr tfp Tfp a hr hfp ea
      |p v t T pr u pars sp hv hc|ci pars pr c v brs rho Δ s t0 T tv Tv hs hc ht hv]; intros hw x ex; cbn [rba].
    + cbn in ex. injection ex as <-. constructor. exact (proj1 hc, (rs_refl _ _, proj1 (proj2 hc))).
    + destruct (vty_rb _ _ _ _ hv (twfa_clos_inv hw) x ex) as [(-> & _ & c & hl')].
      constructor. exact (eq_refl, (rs_of_conv wfΣ c, hl')).
    + rewrite LazyReadbackFacts.trbw_alet in ex.
      destruct (LazyReadback.trbws rho) as [es|] eqn:ees; [|discriminate]. injection ex as <-.
      destruct (vtys_rb _ _ _ _ hs (twfa_let_inv hw) es ees) as [(-> & hcs & hls)]. set (s' := rbs hs) in *.
      destruct (csub_length hcs) as [_ l2].
      constructor. split; [exact (code_inst hc l2)|].
      exact (rs_of_conv wfΣ (csub_conv wfΣ hInj hcs _ _ ht), code_lv_inst hc l2 hls).
    + destruct (twfa_fix_inv hw) as [hwr (mfix & rho & i & args & -> & hwf & hwa)].
      rewrite LazyReadbackFacts.trbw_afix in ex.
      destruct (LazyReadback.trbw r) as [xr|] eqn:er; [|discriminate].
      destruct (LazyReadback.trbw (Tfix mfix rho i)) as [xf|] eqn:ef; [|discriminate].
      destruct (LazyReadback.trbws args) as [xs|] eqn:exs; [|discriminate]. injection ex as <-.
      destruct (vty_rb _ _ _ _ hr hwr xr er) as [(-> & _ & cr & hlr)]. set (tr' := rb hr) in *.
      destruct (vapp_rb _ _ _ _ hfp _ _ _ eq_refl hwf hwa xf xs ef exs) as [(efp & _ & cfp & hlfp)]. set (tfp' := rbapp hfp) in *.
      constructor. split; [|split].
      * rewrite tsd_mkApps, <- efp. reflexivity.
      * apply (mkApps_rs wfΣ (rs_of_conv wfΣ cfp)). constructor; [|constructor].
        exists tr'. split; [reflexivity|]. rewrite ea. exact (rs_of_conv wfΣ cr).
      * apply (lv_mkApps_ok hlfp). constructor; [exact hlr|constructor].
    + cbn in ex.
      destruct (LazyReadback.trbw v) as [xv|] eqn:ev; [|discriminate]. injection ex as <-.
      destruct (vty_rb _ _ _ _ hv (twfa_proj_inv hw) xv ev) as [(-> & _ & cv & hlv)]. set (tv' := rb hv) in *.
      assert (hlp : LV Γ (tProj pr u pars sp tv')).
      { pose proof (h0 := proj1 (proj2 hc)). cbn [trans] in h0 |- *. rewrite LazyReflect.lv_proj in h0 |- *.
        rewrite Forall_cons_iff in h0 |- *. rewrite Forall_cons_iff in h0 |- *.
        destruct h0 as [h1 [h2 _]]. split; [exact h1|]. split; [exact h2|]. exact hlv. }
      destruct hc as [ec _]. unfold ValueTyped.tsd in ec. cbn [strip trans] in ec.
      rewrite LazyReflect.tr_proj, LazyReflect.tr_rel in ec. cbn in ec. injection ec as ->.
      constructor. split; [|split].
      * unfold ValueTyped.tsd. cbn [trans]. rewrite LazyReflect.tr_proj. reflexivity.
      * intros U hU. apply (projection_scrutinee_comparison_sound wfΣ hU). exact (rs_of_conv wfΣ cv).
      * exact hlp.
    + destruct (twfa_switch_inv hw) as [hwv hwr]. rewrite LazyReadbackFacts.trbw_aswitch in ex.
      destruct (LazyReadback.trbw v) as [xv|] eqn:ev; [|discriminate].
      destruct (LazyReadback.trbws rho) as [es|] eqn:ees; [|discriminate]. injection ex as <-.
      destruct (vty_rb _ _ _ _ hv hwv xv ev) as [(-> & _ & cv & hlv)]. set (tv' := rb hv) in *.
      destruct (vtys_rb _ _ _ _ hs hwr es ees) as [(-> & hcs & hls)]. set (s' := rbs hs) in *.
      destruct (csub_length hcs) as [_ l2].
      pose proof (hl0 := code_lv_inst hc l2 hls).
      destruct (switch_code (tv := tv') hc l2) as (ci0 & p0 & c0 & brs0 & e0 & ecode).
      assert (hlw : LV Γ (set_scrut (subst0 s' t0) tv')).
      { rewrite e0 in hl0 |- *. cbn [subst set_scrut] in hl0 |- *. cbn [trans] in hl0 |- *.
        exact (lv_case_scrut _ _ _ _ _ _ _ hl0 hlv). }
      constructor. split; [exact (eq_sym ecode)|].
      exact (switch_rb hcs (ci0; p0; c0; brs0; e0) ht (rs_of_conv wfΣ cv), hlw).
  - destruct h as [|v vs a s Δ na sA A hs hv|v vs a s Δ na sA d A hs hv hd]; intros hw es e; cbn [rbs].
    + cbn in e. injection e as <-. constructor. exact (eq_refl, (csub_nil _, Forall_nil _)).
    + inversion hw as [|? ? hw1 hw2]; subst. rewrite LazyReadbackFacts.trbws_cons in e.
      destruct (LazyReadback.trbw v) as [x|] eqn:ex; [|discriminate]. destruct (LazyReadback.trbws vs) as [xs|] eqn:exs; [|discriminate].
      injection e as <-.
      destruct (vty_rb _ _ _ _ hv hw1 x ex) as [(-> & _ & ct & hl')]. destruct (vtys_rb _ _ _ _ hs hw2 xs exs) as [(-> & hc & hls)].
      constructor. split; [reflexivity|]. split; [apply csub_ass; [exact hc|exact ct]|constructor; assumption].
    + inversion hw as [|? ? hw1 hw2]; subst. rewrite LazyReadbackFacts.trbws_cons in e.
      destruct (LazyReadback.trbw v) as [x|] eqn:ex; [|discriminate]. destruct (LazyReadback.trbws vs) as [xs|] eqn:exs; [|discriminate].
      injection e as <-.
      destruct (vty_rb _ _ _ _ hv hw1 x ex) as [(-> & _ & ct & hl')]. destruct (vtys_rb _ _ _ _ hs hw2 xs exs) as [(-> & hc & hls)].
      constructor. split; [reflexivity|]. split; [apply csub_def; [exact hc|exact hd|exact ct]|constructor; assumption].
  - destruct h as [|v vs a spine hv hs]; intros hw ts e; cbn [rbsp].
    + cbn in e. injection e as <-. constructor. split; [reflexivity|split; constructor].
    + inversion hw as [|? ? hw1 hw2]; subst. rewrite LazyReadbackFacts.trbws_cons in e.
      destruct (LazyReadback.trbw v) as [x|] eqn:ex; [|discriminate]. destruct (LazyReadback.trbws vs) as [xs|] eqn:exs; [|discriminate].
      injection e as <-.
      destruct (vty_rb _ _ _ _ hv hw1 x ex) as [(-> & _ & ct & hl')]. destruct (vspine_rb _ _ _ hs hw2 xs exs) as [(-> & hsp & hlsp)].
      constructor. split; [reflexivity|]. split; [|constructor; [exact hl'|exact hlsp]].
      constructor; [|exact hsp]. exists (rb hv). split; [reflexivity|exact (rs_of_conv wfΣ ct)].
  - destruct h as [|v vs t ts T hv hs]; intros hw es e; cbn [rbargs].
    + cbn in e. injection e as <-. constructor. split; [reflexivity|split; constructor].
    + inversion hw as [|? ? hw1 hw2]; subst. rewrite LazyReadbackFacts.trbws_cons in e.
      destruct (LazyReadback.trbw v) as [x|] eqn:ex; [|discriminate]. destruct (LazyReadback.trbws vs) as [xs|] eqn:exs; [|discriminate].
      injection e as <-.
      destruct (vty_rb _ _ _ _ hv hw1 x ex) as [(-> & _ & ct & hl')]. destruct (vargs_rb _ _ _ hs hw2 xs exs) as [(-> & ha & hls)].
      constructor. split; [reflexivity|]. split; [constructor; [exact (rs_of_conv wfΣ ct)|exact ha]|constructor; assumption].
Qed.

(** W-PLAN §4.2, the statement [vholds] consumes: the readback of a well-formed value is the code of
    a typed term convertible to its structural term, and its leaves are admissible (W3c-1: [canon_back]
    needs them for [vdec v = Some (trans t)]; [vty_leaves] gives only the structural term's). *)
Theorem vty_readback {Γ v r B x} : vty Γ v r B -> twf v -> LazyReadback.trbw v = Some x ->
  ∥∑ t, (x = tsd Γ 0 t) × (Σ ;;; Γ |- t : B) × conv Γ r t B ×
     Forall (Ld #|Γ|) (LazyFront.leaves_at (LazyFront.front_level decls) decls 0 (trans t))∥.
Proof.
  intros h hw hx. destruct (vty_rb h hw x hx) as [(e & ht & c & hl)].
  constructor. exists (rb h). exact (e, (ht, (c, hl))).
Qed.

(** The readback IS the code of [rb h] (W3-HOLDS-PLAN A1): the pin of [vholds]. *)
Corollary trbw_rb {Γ v r B} (h : vty Γ v r B) : twf v ->
  ∥(LazyReadback.trbw v = Some (tsd Γ 0 (rb h))) × (Σ ;;; Γ |- rb h : B) × conv Γ r (rb h) B × LV Γ (rb h)∥.
Proof.
  intros hw. destruct (LazyEngineProofs.trbw_total _ _ _ _ _ _ hw) as [x hx].
  destruct (vty_rb h hw x hx) as [(-> & ht & c & hl)]. constructor. exact (hx, (ht, (c, hl))).
Qed.

End Main.

End Readback.
