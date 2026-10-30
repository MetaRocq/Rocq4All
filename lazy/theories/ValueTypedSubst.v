(* Distributed under the terms of the MIT license. *)
(** * ValueTypedSubst.v — substitutions of convertible terms, let slots included (W-PLAN §3.1/§4.2, packet W0)

    The kernel's value invariant ([cClosure.ml:512–524]) types a closure by its code in its binding
    context and its environment as a substitution.  il2's environments hold the values of λ-binders
    AND of let binders (the ζ row [eval b (vd :: env)], the ι row's [bind_ctx]), and a let slot's
    value is in general a REDUCT of the let body's instance (the eager engine evaluates every body,
    the lazy one every product's domain), not the instance itself.  Upstream's [subslet] and
    [conv_subslet] ([PCUICSubstCongr.v:968]) require a let slot to be exactly [subst0 s b], so the
    plan's P2 ([typing_subst_congr_list]) does not cover these environments.  Here:

    - [csub Γ s s' Δ]: two substitutions for [Δ], pointwise convertible, an assumption slot typed at
      the instance of its type, a let slot CONVERTIBLE to the instance of its body ([csub_def]);
    - [csub_conv]: [Γ ,,, Δ ⊢ t : T] gives [Γ ⊢ subst0 s t ≡ subst0 s' t : subst0 s T] — the plan's
      P2 for such environments; [csub_typing]: the instance is typed (the substitution lemma);
    - [subslet_fix_subst] (probe P4, now real): [fix_subst] is a typed substitution for
      [fix_context]; [P7_fix_instance] and [P8_iota_instance] (the fix-body and ι-branch instance
      identities the W2 rows use), proved.

    The proof of [csub_conv] is by induction on the environment, innermost slot first, through the
    expanded redexes: an assumption slot is a β-redex [tApp (tLambda Δslot T t)[s] a], a let slot a
    ζ-redex [tLetIn d[s] … t[⇑s]]; the induction hypothesis converts the λ / let instance, the
    application / let congruences ([app_head_comparison_sound], [cumul_LetIn]) the slot's value,
    and β/ζ ([Red1aNb.red1a_nb_cumul], no guard hypothesis) close the square.  Types are sorted by
    [annotated_typing_boundary]; nothing beyond the sections' [wf Σ], [Property1 Σ] is used. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICLiftSubst PCUICWfUniverses
  PCUICSubslet PCUICSubstitution PCUICAlphaAdmissible PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary
  PCUICCases PCUICGuardSpecification PCUICAnnotatedSpine PCUICTelescopeWf.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp PCUICSubstCongr.
From Stdlib Require Import Lia.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICComputationalNormalSound PCUICNormalSound.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate.
From MetaRocq.PCUIC Require Import PCUICAnnotatedTypingUnique PCUICConversionChain.
From MetaRocq.Lazy Require Import LazyGuard Red1aNb.
From Equations.Prop Require Import DepElim.
Import ComputationalSoundness.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section CSub.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ).

Local Notation conv Γ t u A := (cumulSpec0 typing Σ Γ Conv t u A).

(** ** Conversion, the three structural rules with their side conditions discharged *)

Lemma conv_l {Γ t u A} : conv Γ t u A -> typing Σ Γ t A.
Proof. intro c. exact (fst (cumul_typing wfΣ _ _ _ _ _ c)). Qed.

Lemma conv_r {Γ t u A} : conv Γ t u A -> typing Σ Γ u A.
Proof. intro c. exact (snd (cumul_typing wfΣ _ _ _ _ _ c)). Qed.

Lemma conv_refl {Γ t A} : typing Σ Γ t A -> conv Γ t t A.
Proof. intro h. exact (cumul_Refl typing Σ Γ Conv t A h). Qed.

Lemma conv_sym {Γ t u A} : conv Γ t u A -> conv Γ u t A.
Proof. intro c. exact (cumul_Sym typing Σ Γ Conv t u A c). Qed.

Lemma conv_trans {Γ t u w A} : conv Γ t u A -> conv Γ u w A -> conv Γ t w A.
Proof.
  intros c c'. exact (cumul_Trans typing Σ Γ Conv t u w A (wf_local_closed_context (typing_wf_local (conv_l c))) c c').
Qed.

(** A conversion at one type is a conversion at any type of its left side. *)
Lemma conv_at {Γ t u A B} : conv Γ t u A -> typing Σ Γ t B -> conv Γ t u B.
Proof. intros c h. exact (conversion_retype wfΣ c h). Qed.

(** A product's domain replaced by a convertible type ([OriginTyped.prod_l_sound] with a conversion
    for the step). *)
Lemma prod_dom_conv {Γ na sA sB A A' B T} :
  typing Σ Γ (tProd na sA sB A B) T -> conv Γ A A' (tSort sA) ->
  conv Γ (tProd na sA sB A B) (tProd na sA sB A' B) T.
Proof.
  intros ht c.
  pose proof (hj := annotated_prod_decl ht). pose proof (hB := inversion_Prod_codom ht).
  eapply conversion_retype; [exact wfΣ| |exact ht].
  eapply cumul_Prod;
    [reflexivity|apply compare_sort_refl|exact (typing_wf_sort wfΣ (unlift_TypUniv hj))
    |apply compare_sort_refl|exact (typing_wf_sort wfΣ hB)|exact hj
    |exact c|now apply cumul_Refl].
Qed.

(** ** Pairs of convertible substitutions, let slots up to conversion *)

Inductive csub (Γ : context) : list term -> list term -> context -> Type :=
| csub_nil : csub Γ [] [] []
| csub_ass s s' Δ na sA A a a' :
    csub Γ s s' Δ -> conv Γ a a' (subst0 s A) ->
    csub Γ (a :: s) (a' :: s') (Δ ,, vass na sA A)
| csub_def s s' Δ na sA d A a a' :
    csub Γ s s' Δ -> conv Γ (subst0 s d) a (subst0 s A) -> conv Γ a a' (subst0 s A) ->
    csub Γ (a :: s) (a' :: s') (Δ ,, vdef na sA d A).

Lemma csub_length {Γ s s' Δ} : csub Γ s s' Δ -> (#|s| = #|Δ|) * (#|s'| = #|Δ|).
Proof.
  induction 1 as [|s s' Δ na sA A a a' h IH _|s s' Δ na sA d A a a' h IH _ _]; cbn; [split; reflexivity| |];
    destruct IH as [e e']; split; cbn; f_equal; assumption.
Qed.

Lemma subst_cons0 a s k t : subst (a :: s) k t = subst [a] k (subst s (S k) t).
Proof. change (a :: s) with ([a] ++ s). rewrite subst_app_simpl. cbn. now rewrite Nat.add_1_r. Qed.

(** The sorted type of the body of a binder, from the binder's typing. *)
Lemma wf_local_vass_inv {Γ na sA A} : wf_local Σ (Γ ,, vass na sA A) -> lift_typing typing Σ Γ (j_vass_s na A sA).
Proof. intro h. depelim h. assumption. Qed.

Lemma wf_local_vdef_inv {Γ na sA d A} : wf_local Σ (Γ ,, vdef na sA d A) ->
  lift_typing typing Σ Γ (Judge (Some d) A (Some sA) (Some na.(binder_relevance))).
Proof. intro h. depelim h. assumption. Qed.

(** A let's body replaced by a convertible term, then ζ: the let converts to the substituted body. *)
Lemma let_body_conv {Γ na sA dd AA tt TT sT aa} :
  lift_typing typing Σ Γ (Judge (Some dd) AA (Some sA) (Some na.(binder_relevance))) ->
  typing Σ (Γ ,, vdef na sA dd AA) TT (tSort sT) ->
  typing Σ (Γ ,, vdef na sA dd AA) tt TT ->
  conv Γ dd aa AA ->
  conv Γ (tLetIn na sA dd AA tt TT) (subst [aa] 0 tt) (TT {0 := dd}).
Proof.
  intros hj hT0 ht0 c0.
  assert (c1 : conv Γ (tLetIn na sA dd AA tt TT) (tLetIn na sA aa AA tt TT) (TT {0 := dd})).
  { eapply cumul_LetIn.
    - reflexivity.
    - apply compare_sort_refl.
    - exact (typing_wf_sort wfΣ (unlift_TypUniv hj)).
    - exact hj.
    - exact c0.
    - exact (conv_refl (unlift_TypUniv hj)).
    - exact (conv_refl hT0).
    - exact (conv_refl ht0). }
  exact (conv_trans c1 (red1a_nb_cumul wfΣ hInj (conv_r c1) (rn_zeta Σ Γ na sA aa AA tt TT))).
Qed.

Theorem csub_conv {Γ s s' Δ} : csub Γ s s' Δ ->
  forall t T, typing Σ (Γ ,,, Δ) t T -> conv Γ (subst0 s t) (subst0 s' t) (subst0 s T).
Proof.
  induction 1 as [|s s' Δ na sA A a a' h IH ca|s s' Δ na sA d A a a' h IH cd ca]; intros t T ht.
  - rewrite !subst_empty. exact (conv_refl ht).
  - (* the assumption slot: the β-redex of the λ-instance *)
    destruct (annotated_typing_boundary (wfΣ := wfΣ) ht) as [sT hT].
    pose proof (hA := wf_local_vass_inv (typing_wf_local ht)).
    pose proof (hlam := type_Lambda Σ (Γ ,,, Δ) na A t T sA sT hA hT ht).
    pose proof (cl := IH _ _ hlam). cbn [subst] in cl.
    pose proof (hl := conv_l cl).
    destruct (inversion_tLambda (wfΣ := wfΣ) hl) as (hAs & hTs & hts).
    pose proof (ha := conv_l ca).
    pose proof (hL := type_App Σ Γ _ na (subst s 0 A) (subst s 1 T) sA sT a hAs hTs hl ha).
    pose proof (c1 := app_head_comparison_sound wfΣ hL cl).
    pose proof (c2 := app_argument_comparison_sound wfΣ (conv_r c1) ca).
    pose proof (bL := red1a_nb_cumul wfΣ hInj hL (rn_beta Σ Γ na sA sT _ _ na sA sT _ _ _ a)).
    pose proof (bR := red1a_nb_cumul wfΣ hInj (conv_r c2) (rn_beta Σ Γ na sA sT _ _ na sA sT _ _ _ a')).
    rewrite (subst_cons0 a s 0 t), (subst_cons0 a' s' 0 t), (subst_cons0 a s 0 T).
    exact (conv_trans (conv_sym bL) (conv_trans c1 (conv_trans c2 bR))).
  - (* the let slot: the ζ-redex of the let-instance, its body replaced by the slot's value *)
    destruct (annotated_typing_boundary (wfΣ := wfΣ) ht) as [sT hT].
    pose proof (hd := wf_local_vdef_inv (typing_wf_local ht)).
    pose proof (hlet := type_LetIn Σ (Γ ,,, Δ) na d A t T sA sT hd hT ht).
    pose proof (cl := IH _ _ hlet). cbn [subst] in cl.
    pose proof (hl := conv_l cl). pose proof (hr := conv_r cl).
    destruct (inversion_tLetIn (wfΣ := wfΣ) hl) as (sT' & hdl & hTl & htl).
    destruct (inversion_tLetIn (wfΣ := wfΣ) hr) as (sT'' & hdr & hTr & htr).
    pose proof (cd' := IH _ _ (unlift_TermTyp hd)).
    assert (cdr : conv Γ (subst s' 0 d) a' (subst s' 0 A)).
    { eapply conv_at; [exact (conv_trans (conv_sym cd') (conv_trans cd ca))|exact (unlift_TermTyp hdr)]. }
    pose proof (bl := let_body_conv hdl hTl htl cd).
    pose proof (br := let_body_conv hdr hTr htr cdr).
    pose proof (ty := let_body_conv hdl (type_Sort Σ _ _ (typing_wf_local hTl) (typing_wf_sort wfΣ hTl)) hTl cd).
    cbn [subst] in ty.
    pose proof (tyc := conv_trans (conv_sym (red1a_nb_cumul wfΣ hInj (conv_l ty) (rn_zeta Σ Γ _ _ _ _ _ _))) ty).
    pose proof (htA := type_Cumul Σ Γ _ _ _ sT' (conv_r bl) (conv_r tyc) tyc).
    rewrite (subst_cons0 a s 0 t), (subst_cons0 a' s' 0 t), (subst_cons0 a s 0 T).
    eapply conv_at; [|exact htA].
    eapply conv_trans; [exact (conv_sym bl)|].
    eapply conv_trans; [eapply conv_at; [exact cl|exact (conv_l bl)]|].
    eapply conv_at; [exact br|exact (conv_r (conv_at cl (conv_l bl)))].
Qed.

(** The instance is typed (the substitution lemma for [csub]), on both sides. *)
Corollary csub_typing {Γ s s' Δ t T} : csub Γ s s' Δ -> typing Σ (Γ ,,, Δ) t T -> typing Σ Γ (subst0 s t) (subst0 s T).
Proof. intros h ht. exact (conv_l (csub_conv h t T ht)). Qed.

Corollary csub_typing_r {Γ s s' Δ t T} : csub Γ s s' Δ -> typing Σ (Γ ,,, Δ) t T -> typing Σ Γ (subst0 s' t) (subst0 s T).
Proof. intros h ht. exact (conv_r (csub_conv h t T ht)). Qed.

(** An exact typed substitution is a [csub] with itself. *)
Lemma csub_of_subslet {Γ s Δ} : subslet Σ Γ s Δ -> csub Γ s s Δ.
Proof.
  induction 1 as [|Δ s na sT t T h IH ht|Δ s na sT t T h IH ht].
  - constructor.
  - constructor; [exact IH|exact (conv_refl ht)].
  - constructor; [exact IH|exact (conv_refl ht)|exact (conv_refl ht)].
Qed.

(** The plan's P2 ([two_instances_conv], upstream's [typing_subst_congr_list]) is the special case of
    [csub_conv] with exact let slots. *)
Lemma two_instances_conv Γ Δ s s' t0 A :
  wf_local Σ Γ -> conv_subslet (Σ := Σ) Γ s s' Δ ->
  Σ ;;; Γ ,,, Δ |- t0 : A -> conv Γ (subst0 s t0) (subst0 s' t0) (subst0 s A).
Proof. intros wfΓ hs ht. exact (typing_subst_congr_list (wfΣ := wfΣ) wfΓ hs ht). Qed.

(** ** The β row's retyping (probe P3, W-PLAN R1): the argument of a β-redex is typed at the λ's OWN
    domain ([typing_unique], [chain_comparison_at_sort], product injectivity from [Property1]). *)
Lemma beta_arg_retype Γ na sA sB A B na' sA' sB' A' B' t a T :
  Σ ;;; Γ |- tApp na' sA' sB' A' B' (tLambda na sA sB A B t) a : T ->
  (Σ ;;; Γ ,, vass na sA A |- t : B) × (Σ ;;; Γ |- a : A).
Proof.
  intros h.
  destruct (inversion_tApp (wfΣ := wfΣ) h) as (hA' & hB' & hf & ha).
  destruct (inversion_tLambda (wfΣ := wfΣ) hf) as (hA & hB & ht).
  split; [exact ht|].
  pose proof (hf' := type_Lambda Σ Γ na A t B sA sB hA hB ht).
  pose proof (hprod := type_Prod Σ Γ na A B sA sB hA hB).
  pose proof (hprod' := type_Prod Σ Γ na' A' B' sA' sB' hA' hB').
  pose proof (ch := typing_unique wfΣ Γ _ _ _ hf' hf).
  pose proof (c := chain_comparison_at_sort wfΣ ch hprod).
  destruct (property1_product_left hInj Γ Conv na sA sB A B _ _ _ _ ltac:(apply PCUICNormalCertificate.TypingCertificates.dn_whnf_prod)
              ltac:(apply PCUICNormalCertificate.TypingCertificates.dn_whnf_prod) hprod hprod' c)
    as (na2 & sA2 & sB2 & A2 & B2 & e & _ & _ & _ & _ & _ & sc & _).
  destruct sc as (hAs & hA2s & cAA2).
  injection e as <- <- <- <- <-.
  eapply type_Cumul; [exact ha|exact hAs|].
  exact (cumul_Sym typing Σ Γ Conv _ _ _ cAA2).
Qed.

(** ** The fix row's environment (probe P4) *)

Fixpoint pre (mfix : mfixpoint) (n : nat) : list term :=
  match n with 0 => [] | S k => tFix mfix k :: pre mfix k end.

Lemma fix_subst_pre mfix : fix_subst mfix = pre mfix #|mfix|.
Proof. unfold fix_subst. generalize #|mfix| as n. induction n as [|n IH]; cbn; congruence. Qed.

Lemma pre_length mfix n : #|pre mfix n| = n.
Proof. induction n; cbn; congruence. Qed.

Lemma firstn_S_nth {X} (l : list X) n x : nth_error l n = Some x -> firstn (S n) l = firstn n l ++ [x].
Proof.
  induction l as [|y l IH] in n |- *; intros h; destruct n; cbn in *; try discriminate.
  - injection h as <-. reflexivity.
  - rewrite (IH n h). reflexivity.
Qed.

(** [GRABREC] runs the body as a closure over [σ . FFix(j)] (the kernel's [contract_fix_vect],
    [cClosure.ml:989]); the extension is the components, typed at [fix_context]. *)
Lemma subslet_fix_subst Γ mfix T i :
  Σ ;;; Γ |- tFix mfix i : T ->
  subslet Σ Γ (fix_subst mfix) (fix_context mfix).
Proof.
  intros h. destruct (inversion_tFix (wfΣ := wfΣ) h) as (decl & wfΓ & hg & hnth & htys & hbods & hwf & hob).
  assert (hfix : forall j d, nth_error mfix j = Some d -> Σ ;;; Γ |- tFix mfix j : d.(dtype)).
  { intros j d hj. exact (type_Fix Σ Γ mfix j d wfΓ hg hj htys hbods hwf hob). }
  rewrite fix_subst_pre. unfold fix_context.
  assert (gen : forall n, n <= #|mfix| ->
    subslet Σ Γ (pre mfix n)
      (List.rev (mapi (fun i d => vass d.(dname) d.(dsort) (lift i 0 d.(dtype))) (firstn n mfix)))).
  { induction n as [|n IH]; intros hn.
    - constructor.
    - destruct (nth_error mfix n) as [d|] eqn:hd; [|apply nth_error_None in hd; lia].
      rewrite (firstn_S_nth _ _ _ hd), mapi_app, rev_app_distr. cbn [mapi mapi_rec rev app].
      rewrite firstn_length_le; [|lia]. rewrite Nat.add_0_r.
      constructor; [apply IH; lia|].
      rewrite (simpl_subst_k _ _ 0 n); [|symmetry; apply pre_length].
      exact (hfix n d hd). }
  specialize (gen #|mfix| (le_n _)). rewrite firstn_all in gen. exact gen.
Qed.

End CSub.

(** ** The fix-body and ι-branch instance identities (probe P7, P8)

    P7: the closure the machine builds after [GRABREC] has the body under [fix_subst ++ s]; the
    unfolding of the block's instance substitutes the instance's [fix_subst] into the body's
    instance: the two are equal.  P8: [iota_red] substitutes the fields into the [expand_lets] of
    the branch body (upstream's definition); the machine's [bind_ctx] binds the let binders as
    thunks of their bodies, whose instance is [expand_lets]'s (W2 proves that half on the row). *)

Lemma subst_fix_subst s k mfix0 :
  map (subst s k) (fix_subst mfix0) = fix_subst (map (map_def (subst s k) (subst s (#|mfix0| + k))) mfix0).
Proof.
  rewrite !fix_subst_pre, length_map.
  assert (gen : forall n, map (subst s k) (pre mfix0 n) = pre (map (map_def (subst s k) (subst s (#|mfix0| + k))) mfix0) n).
  { induction n as [|n IH]; [reflexivity|]. cbn [pre map]. rewrite IH. reflexivity. }
  apply gen.
Qed.

Lemma P7_fix_instance s mfix0 (d0 : def sort term) :
  subst0 (fix_subst (map (map_def (subst s 0) (subst s #|mfix0|)) mfix0)) (subst s #|mfix0| d0.(dbody))
  = subst0 (map (subst0 s) (fix_subst mfix0) ++ s) d0.(dbody).
Proof.
  rewrite subst_app_simpl, length_map, fix_subst_length, Nat.add_0_l.
  rewrite (subst_fix_subst s 0 mfix0), Nat.add_0_r. reflexivity.
Qed.

Lemma P8_iota_instance npar p args br :
  iota_red npar p args br = subst0 (List.rev (skipn npar args)) (expand_lets (inst_case_branch_context p br) (bbody br)).
Proof. reflexivity. Qed.
