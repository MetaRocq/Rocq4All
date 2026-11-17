(* Distributed under the terms of the MIT license. *)
(** The constructor push of a covariant coercion is typed (TO_REVIEW notes
    167.6 and 175.6). *)

From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICEquality PCUICCumulativitySpec
  PCUICGlobalEnv PCUICWfUniverses PCUICClosedTyp PCUICLiftSubst PCUICUnivSubst
  PCUICConversionBoundary PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingUnique PCUICConversionChain PCUICAnnotatedSpine
  PCUICAnnotatedTypingBoundary PCUICSubstitution PCUICSubslet PCUICTelescopeWf
  PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalForms PCUICNormalFormEquality
  PCUICDeepNormalDeterminism PCUICNormalSyntax PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalSound PCUICChainCollapse PCUICQuotReductRetyping PCUICErasedMovable
  PCUICProductChains PCUICIndCommutation PCUICIndMovable PCUICErasedRaise PCUICErasedArgsChain PCUICErasedEntryChain PCUICTowerNormal PCUICFieldRetyping.
From MetaRocq.PCUIC Require Import PCUICEraseAnnotations PCUICLiftTower.
From MetaRocq.PCUIC Require PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICCtxInst PCUICContextSubst
  PCUICAnnotatedBeta PCUICUnivSubst PCUICLiftSubst.
From Stdlib Require Import Lia.
From MetaRocq.PCUIC Require PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICCaseInstantiation.

From MetaRocq.Common Require Import uGraph.
From MetaRocq.PCUIC.Conversion Require Import PCUICErasedFieldRetyping.
From MetaRocq.PCUIC.Conversion Require PCUICAlphaCase.
From MetaRocq.PCUIC.Conversion Require PCUICComputationalNormalSound.
From MetaRocq.PCUIC.Typing Require PCUICSubstCongr.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonInduction PCUICNormalComparisonSteps
  PCUICNormalSoundVariance PCUICRenameConv.
From MetaRocq.PCUIC Require Import PCUICSigmaCalculus.

Section CovUniv.
Import Universe.NES.
Import Universes.
Import PCUICUnivSubstitutionConv.

Lemma cov_nth_leq {cf : checker_flags} (Σ : global_env_ext) v u1 u2 :
  cmp_universe_instance_cov Σ v u1 u2 ->
  forall n w, nth_error v n = Some w -> w <> Variance.Irrelevant ->
  forall v0, satisfies v0 Σ ->
  val v0 (nth n u1 Universe.zero) <= val v0 (nth n u2 Universe.zero).
Proof.
  induction 1 as [|x y z l l' l'' r h ih]; intros [|n] w hn hw v0 hv; cbn in hn |- *; try discriminate.
  - injection hn as <-. destruct x; cbn in r; [contradiction| |].
    + exact (r v0 hv).
    + rewrite (r v0 hv). lia.
  - exact (ih n w hn hw v0 hv).
Qed.

Lemma leq_universe_subst_instance_cov {cf : checker_flags} (Σ : global_env_ext) v u1 u2 (l : Universe.t) :
  cmp_universe_instance_cov Σ v u1 u2 ->
  irr_free_universe (irrelevant_positions v) l = true ->
  leq_universe Σ (subst_instance u1 l) (subst_instance u2 l).
Proof.
  intros hu hirr.
  unfold irr_free_universe in hirr.
  unfold leq_universe, leq0_universe. intros v0 Hv.
  assert (He : forall e, irr_level (irrelevant_positions v) (LevelExpr.get_level e) = false ->
     val v0 (subst_instance_level_expr u1 e) <= val v0 (subst_instance_level_expr u2 e)). {
    intros [[] b] hn; cbnr.
    cbn in hn. unfold irrelevant_positions in hn.
    destruct (nth_error v n) as [w|] eqn:hw.
    2:{ pose proof (cmp_universe_instance_cov_length _ _ _ _ hu) as [e1 e2].
        apply nth_error_None in hw.
        rw /subst_instance_level_expr //=.
        rewrite (proj2 (nth_error_None u1 n)); [lia|].
        rewrite (proj2 (nth_error_None u2 n)); [lia|]. reflexivity. }
    assert (hni : w <> Variance.Irrelevant) by (intros ->; discriminate hn).
    pose proof (cov_nth_leq Σ v u1 u2 hu n w hw hni v0 Hv) as hle.
    pose proof (cmp_universe_instance_cov_length _ _ _ _ hu) as [e1 e2].
    pose proof (nth_error_Some_length hw) as hlt.
    rw /subst_instance_level_expr //=.
    destruct (nth_error u1 n) eqn:X1; [|apply nth_error_None in X1; lia].
    destruct (nth_error u2 n) eqn:X2; [|apply nth_error_None in X2; lia].
    rewrite (nth_error_nth _ _ _ X1) (nth_error_nth _ _ _ X2) in hle. 
    rw !val_plus; lia. }
  have hall : forall e, LevelExprSet.In e l -> irr_level (irrelevant_positions v) (LevelExpr.get_level e) = false.
  { intros e he. apply LevelExprSet.for_all_spec in hirr; [|proper].
    specialize (hirr e he). cbn in hirr. now apply negbTE in hirr. }
  clear hirr. move: l hall. apply: Universe.NES.elim.
  - intros le hall; cbn. apply He. apply hall. now apply singleton_spec.
  - intros le x hv hnin hall.
    rw -!interp_nes_val !add_subst !interp_nes_val !val_sup.
    have h1 := He le (hall le (proj2 (add_spec _ _ _) (or_introl eq_refl))).
    have h2 := hv (fun e he => hall e (proj2 (add_spec _ _ _) (or_intror he))).
    lia.
Qed.

Lemma leq_sort_subst_instance_cov {cf : checker_flags} (Σ : global_env_ext) v u1 u2 (s : sort) :
  cmp_universe_instance_cov Σ v u1 u2 ->
  irr_free_sort (irrelevant_positions v) s = true ->
  leq_sort Σ (subst_instance_sort u1 s) (subst_instance_sort u2 s).
Proof.
  intros hu hirr. destruct s as [| |l]; cbn; try exact I.
  exact (leq_universe_subst_instance_cov Σ v u1 u2 l hu hirr).
Qed.

End CovUniv.

Set Default Goal Selector "!".

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Import TypingCertificates.
Local Open Scope type_scope.

Section CovariantPush.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
        {Σ : global_env_ext} (wfΣ : wf Σ)
        (hNorm : TypingCertificates.DeepNormalizationIn Σ)
        (hInj : DeepTypeCtorInjStatement Σ).

(** An erased field type that the coercion leaves alone in every case. *)
Definition plain_entry (e : term) : bool :=
  match e with tSort _ | tInd _ _ _ => false | _ => true end.

Lemma cov_coerce_plain i mdecl u u' pars k ty y :
  plain_entry (ea ty) = true -> cov_coerce i mdecl u u' pars k ty y = y.
Proof.
  unfold cov_coerce, own_occurrence. destruct (ea ty); try reflexivity; discriminate.
Qed.

(** A field before and after the coercion of the fields. *)
Definition field_rel Γ i mdecl u u' pars k (ty x x' : term) : Type :=
  (x' = cov_coerce i mdecl u u' pars k ty x) ×
  ((plain_entry (ea ty) = true)
   + (∑ l, (ea ty = tSort l) × typing Σ Γ x (tSort (subst_instance_sort u l))
           × wf_sort Σ (subst_instance_sort u' l)
           × leq_sort Σ (subst_instance_sort u l) (subst_instance_sort u' l))
   + (∑ j v args, typing Σ Γ x (tInd j v args))).

Inductive fields_rel Γ i mdecl u u' pars : list term -> list term -> context -> Type :=
| fr_nil : fields_rel Γ i mdecl u u' pars [] [] []
| fr_cons fs fs' pre d x x' :
    fields_rel Γ i mdecl u u' pars fs fs' pre ->
    field_rel Γ i mdecl u u' pars #|pre| d.(decl_type) x x' ->
    fields_rel Γ i mdecl u u' pars (x :: fs) (x' :: fs') (d :: pre).

Lemma fields_rel_length {Γ i mdecl u u' pars fs fs' pre} :
  fields_rel Γ i mdecl u u' pars fs fs' pre -> (#|fs| = #|pre|) × (#|fs'| = #|pre|).
Proof. induction 1; cbn; [split; reflexivity|destruct IHX; split; congruence]. Qed.

Lemma fields_rel_nth {Γ i mdecl u u' pars fs fs' pre} :
  fields_rel Γ i mdecl u u' pars fs fs' pre -> forall j d, nth_error pre j = Some d ->
  ∑ x x' k, (nth_error fs j = Some x) × (nth_error fs' j = Some x') ×
    field_rel Γ i mdecl u u' pars k d.(decl_type) x x'.
Proof.
  induction 1 as [|fs fs' pre d0 x x' r ih f]; intros [|j] d hj; cbn in hj; try discriminate.
  - injection hj as <-. exists x, x', #|pre|. cbn. split; [reflexivity|split; [reflexivity|exact f]].
  - exact (ih j d hj).
Qed.

(** The arguments of the arity fields are not coerced: a property of the
    declaration, proved in the context of its own variables. *)
Fixpoint arity_args_plain (pre ftel : context) : Prop :=
  match ftel with
  | [] => True
  | d :: ftel =>
    (forall na a b A B f j, up_core d.(decl_type) = tApp na a b A B f (tRel j) -> j < #|pre| ->
       forall dj, nth_error pre j = Some dj -> plain_entry (ea dj.(decl_type)) = true)
    /\ arity_args_plain (d :: pre) ftel
  end.

Fixpoint cov_up_tel i mdecl u u' pars (k : nat) (ftel : context) (fields : list term) : list term :=
  match ftel, fields with
  | d :: ftel, y :: fields =>
    cov_coerce i mdecl u u' pars k d.(decl_type) y :: cov_up_tel i mdecl u u' pars (S k) ftel fields
  | _, _ => fields
  end.

Lemma subst0_app_ge (fs fs' ps : list term) j :
  #|fs| = #|fs'| -> #|fs| <= j -> subst0 (fs ++ ps) (tRel j) = subst0 (fs' ++ ps) (tRel j).
Proof.
  intros e hle. cbn. rewrite !Nat.sub_0_r.
  destruct (Nat.leb_spec 0 j); [|lia].
  rewrite !nth_error_app_ge; [lia|lia|]. rewrite !length_app e. reflexivity.
Qed.

Lemma field_chain_arity_cov {Γ ty} {fs fs' ps ps' : list term} {u u' S S'} na a b A B f x jP :
  typing Σ Γ (subst0 (fs ++ ps) ty@[u]) (tSort S) ->
  typing Σ Γ (subst0 (fs' ++ ps') ty@[u']) (tSort S') ->
  up_core ty = tApp na a b A B f x -> #|fs| = #|fs'| ->
  ea f = tRel jP -> #|fs| <= jP -> jP - #|fs| < #|ps| -> jP - #|fs| < #|ps'| ->
  subst0 (fs ++ ps) x@[u] = subst0 (fs' ++ ps') x@[u'] ->
  (forall x0 n1 a1 b1 A1 B1 S1 n2 a2 b2 A2 B2 S2,
     typing Σ Γ (tApp n1 a1 b1 A1 B1 (nth (jP - #|fs|) ps (tRel 0)) x0) (tSort S1) ->
     typing Σ Γ (tApp n2 a2 b2 A2 B2 (nth (jP - #|fs|) ps' (tRel 0)) x0) (tSort S2) ->
     Chain Σ Γ (tApp n1 a1 b1 A1 B1 (nth (jP - #|fs|) ps (tRel 0)) x0)
       (tApp n2 a2 b2 A2 B2 (nth (jP - #|fs|) ps' (tRel 0)) x0)) ->
  Chain Σ Γ (subst0 (fs ++ ps) ty@[u]) (subst0 (fs' ++ ps') ty@[u']).
Proof.
  intros h h' ec el ef hle hlt hlt' ex har. eapply field_chain_of_core; [exact h|exact h'|].
  destruct (along_typed _ _ _ _ _ _ h) as [S0 hc].
  destruct (along_typed _ _ _ _ _ _ h') as [S0' hc'].
  rewrite ec in hc, hc' |- *. cbn in hc, hc' |- *.
  rewrite -ex in hc' |- *.
  destruct (app_upA_chain wfΣ hNorm hInj f _ _ _ _ _ _ _ _ _ _ _ hc) as (n1 & a1 & b1 & A1 & B1 & S1 & t1 & c1).
  destruct (app_upA_chain wfΣ hNorm hInj f _ _ _ _ _ _ _ _ _ _ _ hc') as (n2 & a2 & b2 & A2 & B2 & S2 & t2 & c2).
  pose proof (app_head_core wfΣ hNorm hInj t1 ef) as ecore. rewrite ecore in t1, t2, c1, c2.
  change ((tRel jP)@[u']) with (tRel jP) in t2, c2.
  change ((tRel jP)@[u]) with (tRel jP) in t1, c1.
  rewrite (subst0_rel_nth (fs' ++ ps') jP (nth (jP - #|fs|) ps' (tRel 0))) in t2, c2.
  { rewrite nth_error_app_ge; [lia|]. rewrite -el. apply nth_error_nth'. exact hlt'. }
  rewrite (subst0_rel_nth (fs ++ ps) jP (nth (jP - #|fs|) ps (tRel 0))) in t1, c1.
  { rewrite nth_error_app_ge; [lia|]. apply nth_error_nth'. exact hlt. }
  exact (chain_trans c1 (chain_trans (har _ _ _ _ _ _ _ _ _ _ _ _ _ t1 t2) (chain_sym c2))).
Qed.

Lemma cov_coerce_nonsort i mdecl u u' pars k ty y :
  match ea ty with tSort _ => true | _ => false end = false ->
  cov_coerce i mdecl u u' pars k ty y =
  if own_occurrence i mdecl k (ea ty) then tUpI i u u' pars y else y.
Proof. unfold cov_coerce. destruct (ea ty); try reflexivity. discriminate. Qed.

Lemma subst_rel_fields {fs ps : list term} {j x} :
  nth_error fs j = Some x -> subst0 (fs ++ ps) (tRel j) = x.
Proof.
  intro h. rewrite (subst0_rel_nth (fs ++ ps) j x); [|reflexivity].
  rewrite nth_error_app_lt; [exact (nth_error_Some_length h)|exact h].
Qed.

Lemma subst_first_order_closed {k e} (σ σ' : list term) u u' :
  first_order k e = true -> (forall j, e <> tRel j) -> subst0 σ e@[u] = subst0 σ' e@[u'].
Proof.
  intros h hn.
  rewrite (first_order_subst_instance u _ _ h) (first_order_subst_instance u' _ _ h).
  destruct e; cbn in h; try discriminate h.
  - exfalso. exact (hn _ eq_refl).
  - destruct args; [reflexivity|discriminate h].
  - destruct args; [reflexivity|discriminate h].
Qed.

Lemma subst_rel_params {fs ps : list term} {j} :
  #|fs| <= j -> j - #|fs| < #|ps| -> subst0 (fs ++ ps) (tRel j) = nth (j - #|fs|) ps (tRel 0).
Proof.
  intros h1 h2. apply subst0_rel_nth. rewrite nth_error_app_ge; [exact h1|].
  apply nth_error_nth'. exact h2.
Qed.

(** The chain between the two readings of an earlier field used as a type. *)
Lemma field_rel_chain {Γ i mdecl u u' pars k ty x x' S0} :
  field_rel Γ i mdecl u u' pars k ty x x' -> typing Σ Γ x (tSort S0) -> Chain Σ Γ x x'.
Proof.
  intros [ex [[hp|(l & E & hx & w & le)]|(j & v & args & hx)]] hs.
  - rewrite ex (cov_coerce_plain _ _ _ _ _ _ _ _ hp). apply chain_nil.
  - rewrite ex. unfold cov_coerce. rewrite E.
    exact (chain_raise hx w le (chain_nil _ _ _)).
  - exfalso. pose proof (typing_unique wfΣ _ _ _ _ hs hx) as ch.
    destruct (annotated_typing_boundary hs) as [r hr].
    exact (chain_former_atom_absurd wfΣ hNorm hInj (W := tSort S0) (X := tInd j v args) I hr eq_refl (dn_whnf_ind _ _ _ _ _) ch).
Qed.

Lemma fields_retype_cov {Γ own i mdecl idecl u u'} {ps ps' : list term} :
  declared_inductive Σ i mdecl idecl ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  consistent_instance_ext Σ mdecl.(ind_universes) u' ->
  #|ps| = #|mdecl.(ind_params)| -> #|ps'| = #|mdecl.(ind_params)| ->
  (forall m l, option_map (fun d => ea d.(decl_type)) (nth_error mdecl.(ind_params) m) = Some (tSort l) ->
     Chain Σ Γ (nth m ps (tRel 0)) (nth m ps' (tRel 0))) ->
  (forall m n0 a0 b0 j l,
     option_map (fun d => ea d.(decl_type)) (nth_error mdecl.(ind_params) m)
       = Some (tProd n0 a0 b0 (tRel j) (tSort l)) ->
     forall x0 n1 a1 b1 A1 B1 S1 n2 a2 b2 A2 B2 S2,
     typing Σ Γ (tApp n1 a1 b1 A1 B1 (nth m ps (tRel 0)) x0) (tSort S1) ->
     typing Σ Γ (tApp n2 a2 b2 A2 B2 (nth m ps' (tRel 0)) x0) (tSort S2) ->
     Chain Σ Γ (tApp n1 a1 b1 A1 B1 (nth m ps (tRel 0)) x0)
       (tApp n2 a2 b2 A2 B2 (nth m ps' (tRel 0)) x0)) ->
  (own = true ->
     (own_params mdecl idecl = true) ×
     ctx_inst (typing Σ) Γ (List.rev ps) (List.rev (subst_instance u mdecl.(ind_params))) ×
     ctx_inst (typing Σ) Γ (List.rev ps') (List.rev (subst_instance u' mdecl.(ind_params)))) ->
  (forall y, typing Σ Γ y (tInd i u (List.rev ps)) ->
     typing Σ Γ (tUpI i u u' (List.rev ps) y) (tInd i u' (List.rev ps'))) ->
  forall ftel fs fs' pre fields,
  fields_rel Γ i mdecl u u' (List.rev ps) fs fs' pre ->
  cov_fields_ok own i mdecl #|fs| ftel = true ->
  All (fun d => field_literal d.(decl_type)) ftel ->
  All (fun d => forall l, ea d.(decl_type) = tSort l ->
     leq_sort Σ (subst_instance_sort u l) (subst_instance_sort u' l)) ftel ->
  arity_args_plain pre ftel ->
  wf_local Σ (Γ ,,, List.rev (subst_telescope (fs' ++ ps') 0 (subst_instance u' ftel))) ->
  ctx_inst (typing Σ) Γ fields (subst_telescope (fs ++ ps) 0 (subst_instance u ftel)) ->
  ctx_inst (typing Σ) Γ (cov_up_tel i mdecl u u' (List.rev ps) #|fs| ftel fields)
    (subst_telescope (fs' ++ ps') 0 (subst_instance u' ftel)).
Proof.
  intros hdecl cu cu' hl hl' hsort harity hown hupI.
  induction ftel as [|d ftel ih]; intros fs fs' pre fields hr hok hlit hleq hpl hwf hc.
  - cbn in hc. depelim hc. constructor.
  - destruct (fields_rel_length hr) as [lf lf'].
    destruct d as [na [b|] ty sd]; cbn in hok; [discriminate|].
    apply andb_true_iff in hok as [hd hok].
    depelim hlit. cbn in f.
    depelim hleq. match goal with H : forall l, ea _ = tSort l -> _ |- _ => rename H into hle0 end.
    cbn in hle0.
    destruct hpl as [hpl0 hpl]. cbn in hpl0.
    rewrite PCUICUnivSubst.subst_instance_cons subst_telescope_cons in hc. cbn in hc.
    rewrite PCUICUnivSubst.subst_instance_cons subst_telescope_cons in hwf. cbn in hwf.
    depelim hc.
    rewrite PCUICUnivSubst.subst_instance_cons subst_telescope_cons. cbn.
    rewrite -(subst_app_telescope [_] (fs ++ ps) 0) in hc.
    match goal with H : typing _ _ i0 _ |- _ => rename H into ht end.
    change (typing Σ Γ i0 (subst0 (fs ++ ps) ty@[u])) in ht.
    apply wf_tel_head in hwf.
    destruct (wf_tel_sorted Γ _ _ (subst0 (fs' ++ ps') ty@[u']) _ hwf) as [S2 hT2].
    destruct (annotated_typing_boundary ht) as [S1 hT1].
    assert (hy : typing Σ Γ (cov_coerce i mdecl u u' (List.rev ps) #|fs| ty i0) (subst0 (fs' ++ ps') ty@[u'])
                 × field_rel Γ i mdecl u u' (List.rev ps) #|fs| ty i0
                     (cov_coerce i mdecl u u' (List.rev ps) #|fs| ty i0)).
    2:{ destruct hy as [ht2 hfr].
        pose proof (wf_tel_step wfΣ _ _ _ _ _ _ hwf ht2) as hwf'.
        rewrite -(subst_app_telescope [_] (fs' ++ ps') 0) in hwf'.
        constructor; [exact ht2|].
        rewrite -(subst_app_telescope [_] (fs' ++ ps') 0).
        assert (hfr' : field_rel Γ i mdecl u u' (List.rev ps) #|pre| ty i0
                  (cov_coerce i mdecl u u' (List.rev ps) #|fs| ty i0)) by (rewrite -lf; exact hfr).
        exact (ih (i0 :: fs) (_ :: fs') (_ :: pre) inst
                 (fr_cons _ _ _ _ _ _ _ _ _ (vass na sd ty) _ _ hr hfr') hok hlit hleq hpl hwf' hc). }
    destruct (match ea ty with tSort _ => true | _ => false end) eqn:hsrt.
    { (* a sort field: raised by [tUp] *)
      assert (hl0 : ∑ l, ea ty = tSort l)
        by (destruct (ea ty); try discriminate hsrt; eexists; reflexivity).
      destruct hl0 as [l E].
      pose proof (shape_sort wfΣ hNorm hInj hT1 l E) as ec.
      pose proof (along_lower ty _ _ _ _ _ _ hT1 ht) as ht1. rewrite ec in ht1.
      change (typing Σ Γ i0 (tSort (subst_instance_sort u l))) in ht1.
      destruct (along_typed ty _ _ _ _ _ hT2) as [R2 hc2]. rewrite ec in hc2.
      change (typing Σ Γ (tSort (subst_instance_sort u' l)) (tSort R2)) in hc2.
      pose proof (sort_typing_wf_sort _ _ _ hc2) as w.
      pose proof (hle0 l E) as le.
      pose proof (type_Up _ _ _ _ _ ht1 w le) as hup.
      assert (ec' : cov_coerce i mdecl u u' (List.rev ps) #|fs| ty i0
                    = tUp (subst_instance_sort u l) (subst_instance_sort u' l) i0)
        by (unfold cov_coerce; rewrite E; reflexivity).
      split.
      - rewrite ec'. apply (along_raise ty _ _ _ _ _ _ hT2). rewrite ec. exact hup.
      - split; [reflexivity|]. left; right. exists l. exact (E, (ht1, (w, le))). }
    destruct (own_occurrence i mdecl #|fs| (ea ty)) eqn:hoc.
    { (* the block's own occurrence: coerced by [tUpI] *)
      assert (ho : ∑ args, (ea ty = tInd i (Instance.of_level_instance (abstract_instance (ind_universes mdecl))) args)
                     × (is_rels #|fs| #|ind_params mdecl| args = true)).
      { unfold own_occurrence in hoc. destruct (ea ty); try discriminate hoc.
        apply andb_true_iff in hoc as [hoc hr0]. apply andb_true_iff in hoc as [hj hu].
        apply eqb_eq in hj. apply eqb_eq in hu. subst. eexists; split; [reflexivity|exact hr0]. }
      destruct ho as [args [E hr0]].
      destruct (shape_ind wfΣ hNorm hInj hT1 _ _ _ E) as [args0 [ec em]]. subst args.
      assert (hcv : forall (fs1 ps1 : list term) v1 S0,
          consistent_instance_ext Σ (ind_universes mdecl) v1 -> #|fs1| = #|fs| ->
          #|ps1| = #|ind_params mdecl| ->
          (own = true -> ctx_inst (typing Σ) Γ (List.rev ps1) (List.rev (subst_instance v1 (ind_params mdecl)))) ->
          typing Σ Γ (subst0 (fs1 ++ ps1) ty@[v1]) (tSort S0) ->
          Chain Σ Γ (subst0 (fs1 ++ ps1) ty@[v1]) (tInd i v1 (List.rev ps1))).
      { intros fs1 ps1 v1 S0 cv1 el1 hl1 hps1 h1.
        refine (chain_trans (along_chain_to ty _ _ _ _ _ h1) _).
        destruct (along_typed ty _ _ _ _ _ h1) as [R1 hc1].
        rewrite ec in hc1 |- *.
        set (X := Instance.of_level_instance (abstract_instance (ind_universes mdecl))) in *.
        change (typing Σ Γ (tInd i (subst_instance v1 X)
          (map (subst0 (fs1 ++ ps1)) (map (subst_instance v1) args0))) (tSort R1)) in hc1.
        change (Chain Σ Γ (tInd i (subst_instance v1 X)
          (map (subst0 (fs1 ++ ps1)) (map (subst_instance v1) args0))) (tInd i v1 (List.rev ps1))).
        unfold X in *. rewrite (PCUICUnivSubstitutionConv.subst_instance_id_mdecl Σ v1 mdecl cv1) in hc1 |- *.
        rewrite !map_map in hc1 |- *.
        destruct own.
        - destruct (hown eq_refl) as [hop _].
          rewrite -el1 in hr0.
          exact (chain_of_conv (own_core_conv wfΣ hNorm hInj hdecl hop hl1 hr0 (hps1 eq_refl) hc1)).
        - destruct args0 as [|a0 args0].
          2:{ exfalso. unfold cov_field_ok, field_ok, arity_field_ok in hd. rewrite E in hd.
              cbn in hd. discriminate hd. }
          destruct #|ind_params mdecl| eqn:hn0 in hr0; [|discriminate hr0].
          rewrite hn0 in hl1. destruct ps1; [|discriminate hl1]. apply chain_nil. }
      pose proof (hcv fs ps u S1 cu eq_refl hl (fun e => let '(_, (a, _)) := hown e in a) hT1) as c1.
      pose proof (hcv fs' ps' u' S2 cu' ltac:(lia) hl' (fun e => let '(_, (_, a)) := hown e in a) hT2) as c2.
      pose proof (chain_retype wfΣ c1 ht) as hti.
      pose proof (hupI _ hti) as hup.
      assert (ec' : cov_coerce i mdecl u u' (List.rev ps) #|fs| ty i0 = tUpI i u u' (List.rev ps) i0)
        by (rewrite (cov_coerce_nonsort _ _ _ _ _ _ _ _ hsrt) hoc; reflexivity).
      split.
      - rewrite ec'. exact (chain_retype wfΣ (chain_sym c2) hup).
      - split; [reflexivity|]. right. exists i, u, (List.rev ps). exact hti. }
    (* every other field is left alone *)
    assert (ch : Chain Σ Γ (subst0 (fs ++ ps) ty@[u]) (subst0 (fs' ++ ps') ty@[u'])).
    2:{ rewrite (cov_coerce_nonsort _ _ _ _ _ _ _ _ hsrt) hoc.
        split; [exact (chain_retype wfΣ ch ht)|]. split; [rewrite (cov_coerce_nonsort _ _ _ _ _ _ _ _ hsrt) hoc; reflexivity|].
        destruct (plain_entry (ea ty)) eqn:hp; [left; left; reflexivity|].
        right. destruct (ea ty) eqn:E; try discriminate hp; try discriminate hsrt.
        destruct (shape_ind wfΣ hNorm hInj hT1 _ _ _ E) as [args0 [ec _]].
        pose proof (along_lower ty _ _ _ _ _ _ hT1 ht) as h'. rewrite ec in h'. cbn in h'.
        eexists _, _, _. exact h'. }
    unfold cov_field_ok in hd. rewrite hsrt orb_false_r in hd. unfold field_ok in hd.
    destruct (first_order #|fs| (ea ty)) eqn:hfo; [|
      destruct (arity_field_ok mdecl #|fs| ty) eqn:har; [|cbn in hd]].
    + destruct (along_typed ty _ _ _ _ _ hT1) as [R1 hc1].
      refine (field_chain_of_core hT1 hT2 _).
      rewrite (core_first_order wfΣ hNorm hInj hT1 hfo) in hc1 |- *.
      destruct (ea ty) eqn:E; try discriminate hfo.
      * cbn in hfo. apply Nat.ltb_lt in hfo.
        change ((tRel n)@[u]) with (tRel n) in hc1 |- *. change ((tRel n)@[u']) with (tRel n).
        destruct (nth_error pre n) as [dn|] eqn:hn; [|apply nth_error_None in hn; lia].
        destruct (fields_rel_nth hr n dn hn) as (x & x' & k0 & e1 & e2 & fr).
        rewrite (subst_rel_fields (ps:=ps) e1) in hc1.
        rewrite (subst_rel_fields e1) (subst_rel_fields e2).
        exact (field_rel_chain fr hc1).
      * erewrite (subst_first_order_closed (k:=#|fs|) _ (fs' ++ ps') u u' hfo); [apply chain_nil|].
        intros ? e0; discriminate e0.
      * erewrite (subst_first_order_closed (k:=#|fs|) _ (fs' ++ ps') u u' hfo); [apply chain_nil|].
        intros ? e0; discriminate e0.
    + destruct (arity_field_ok_inv _ _ _ har)
        as (n & a & b & A & B & jP & x & n0 & a0 & b0 & j & l & E & hfx & hle & hp & hjl).
      destruct (shape_app wfΣ hNorm hInj hT1 _ _ _ _ _ _ _ E)
        as (na1 & sa1 & sb1 & A1 & B1 & f1 & x1 & ec & ef & ex).
      pose proof (f _ _ _ _ _ _ _ ec) as elit.
      rewrite elit in ex. subst x.
      pose proof (option_map_nth_lt _ _ _ _ hp) as hlt.
      refine (field_chain_arity_cov _ _ _ _ _ _ _ jP hT1 hT2 ec ltac:(lia) ef hle ltac:(lia) ltac:(lia)
                _ (harity _ _ _ _ _ _ hp)).
      destruct x1; try discriminate hfx.
      * cbn in hfx. apply Nat.ltb_lt in hfx.
        change ((tRel n1)@[u]) with (tRel n1). change ((tRel n1)@[u']) with (tRel n1).
        destruct (nth_error pre n1) as [dn|] eqn:hn; [|apply nth_error_None in hn; lia].
        pose proof (hpl0 _ _ _ _ _ _ _ ec ltac:(lia) dn hn) as hpd.
        destruct (fields_rel_nth hr n1 dn hn) as (x & x' & k0 & e1 & e2 & [ex' _]).
        rewrite (subst_rel_fields e1) (subst_rel_fields e2) ex'.
        exact (eq_sym (cov_coerce_plain _ _ _ _ _ _ _ _ hpd)).
      * apply (subst_first_order_closed _ _ _ _ hfx). intros ? e0; discriminate e0.
      * apply (subst_first_order_closed _ _ _ _ hfx). intros ? e0; discriminate e0.
    + destruct (ea ty) eqn:E.
      all: try (rewrite hoc in hd).
      all: cbn in hd; rewrite ?andb_false_r in hd; try discriminate hd.
      all: try solve [cbn in hoc; rewrite hoc andb_false_r in hd; discriminate hd].
      apply andb_true_iff in hd as [hle hp]. apply Nat.leb_le in hle.
      destruct (option_map (fun d => ea (decl_type d)) (nth_error (ind_params mdecl) (n - #|fs|)))
        as [e0|] eqn:hp'; [|discriminate hp].
      destruct e0; try discriminate hp.
      pose proof (option_map_nth_lt _ _ _ _ hp') as hlt.
      refine (field_chain_of_core hT1 hT2 _).
      rewrite (shape_rel wfΣ hNorm hInj hT1 n E).
      change ((tRel n)@[u]) with (tRel n). change ((tRel n)@[u']) with (tRel n).
      rewrite (subst_rel_params (fs:=fs) (ps:=ps) hle ltac:(lia)) (subst_rel_params (fs:=fs') (ps:=ps') (j:=n) ltac:(lia) ltac:(lia)).
      rewrite lf' -lf. exact (hsort _ _ hp').
Qed.

(** The coerced fields of the walk are the fields of [ctor_up_fields]. *)
Lemma cov_up_tel_mapi (i : inductive) (mdecl : mutual_inductive_body) (u u' : Instance.t) (pars : list term) (F : nat -> term) : forall (ftel : context) (fields : list term) (k : nat),
  (forall j d, nth_error ftel j = Some d -> F (k + j)%nat = d.(decl_type)) ->
  #|fields| <= #|ftel| ->
  cov_up_tel i mdecl u u' pars k ftel fields
  = mapi_rec (fun k y => cov_coerce i mdecl u u' pars k (F k) y) fields k.
Proof.
  induction ftel as [|d ftel ih]; intros [|y fields] k hF hl; cbn in hl |- *; try reflexivity; try lia.
  f_equal.
  - rewrite -(hF 0 d eq_refl) Nat.add_0_r. reflexivity.
  - apply ih; [|lia]. intros j d' hj. rewrite -(hF (S j) d' hj). f_equal. lia.
Qed.

Lemma ctor_up_fields_walk (i : inductive) (mdecl : mutual_inductive_body) (cdecl : constructor_body) (u u' : Instance.t) (pars fields : list term) :
  #|fields| <= #|cdecl.(cstr_args)| ->
  ctor_up_fields i mdecl cdecl u u' pars fields
  = cov_up_tel i mdecl u u' pars 0 (List.rev cdecl.(cstr_args)) fields.
Proof.
  intro hl. unfold ctor_up_fields, mapi. symmetry. apply cov_up_tel_mapi.
  - intros j d hj. cbn. unfold ctor_field_type. rewrite hj. reflexivity.
  - pose proof (List.length_rev (cstr_args cdecl)). lia.
Qed.

End CovariantPush.

(** ** The constructor walk of a covariant coercion (TO_REVIEW note 177) *)

Section CovariantPushWalk.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
        {Σ : global_env_ext} (wfΣ : wf Σ)
        (hNorm : TypingCertificates.DeepNormalizationIn Σ)
        (hInj : DeepTypeCtorInjStatement Σ).

Lemma app_arg_rel_type {G u na a b A B f x S0 jP dP n0 a0 b0 jD l} :
  typing Σ G (tApp na a b A B f@[u] x) (tSort S0) ->
  ea f = tRel jP ->
  nth_error G jP = Some dP ->
  ea dP.(decl_type) = tProd n0 a0 b0 (tRel jD) (tSort l) ->
  ∑ T, typing Σ G x T × Chain Σ G T (tRel (S (jP + jD))).
Proof.
  intros h ef hn ec.
  rewrite -(subst_empty 0 f@[u]) in h.
  destruct (app_upA_chain wfΣ hNorm hInj f _ _ _ _ _ _ _ _ _ _ _ h) as (na' & a' & b' & A' & B' & S' & h' & _).
  pose proof (app_head_core wfΣ hNorm hInj h' ef) as ecore. rewrite ecore in h'.
  change ((tRel jP)@[u]) with (tRel jP) in h'. rewrite subst_empty in h'.
  destruct (inversion_App_parts h') as [hjA [hB [hf hx]]].
  pose proof (type_Rel _ _ _ _ (typing_wf_local hf) hn) as hr.
  pose proof (typing_unique wfΣ _ _ _ _ hr hf) as ch.
  destruct (annotated_typing_boundary hr) as [sr hsr].
  pose proof (chain_trans (chain_sym (chain_to_core hsr)) ch) as ch2.
  destruct (shape_prod_typed wfΣ hNorm hInj (T := lift0 (S jP) (decl_type dP)) n0 a0 b0 (S (jP + jD)) l hsr
              ltac:(rewrite erase_lift ec; reflexivity))
    as (na1 & sA1 & sB1 & D1 & C1 & ec1 & eD1).
  rewrite ec1 in ch2.
  destruct (up_core_typed hsr) as [sc hsc]. rewrite ec1 in hsc.
  destruct (chain_product_collapse wfΣ hNorm hInj hsc ch2) as [chA _].
  destruct (PCUICAlphaAdmissible.inversion_tProd hsc) as [hjD _].
  destruct hjD as [_ [sD [hD _]]]. cbn in hD.
  pose proof (chain_to_core hD) as chD. rewrite (shape_rel_typed wfΣ hNorm hInj _ hD eD1) in chD.
  exists A'. split; [exact hx|exact (chain_trans (chain_sym chA) chD)].
Qed.

Lemma chain_plain_of_rel {Γ X s r} :
  typing Σ Γ X (tSort s) -> whnf Σ Γ (tRel r) -> Chain Σ Γ X (tRel r) ->
  plain_entry (ea X) = true.
Proof.
  intros h wr ch.
  pose proof (chain_trans (chain_sym (chain_to_core h)) ch) as ch2.
  destruct (up_core_typed h) as [s0 h0].
  rewrite -ea_up_core.
  destruct (up_core X) eqn:E; cbn; try reflexivity.
  all: try solve [exfalso; exact (up_core_not_up _ _ _ _ E)].
  all: try solve [exfalso; exact (upA_not_sorted wfΣ hNorm hInj h0)].
  all: try solve [exfalso; exact (upI_not_sorted wfΣ hNorm hInj h0)].
  - exfalso. exact (chain_former_atom_absurd wfΣ hNorm hInj (W := tSort _) (X := tRel r) I h0 eq_refl wr ch2).
  - exfalso. exact (chain_ind_rel_absurd wfΣ hNorm hInj h0 wr ch2).
Qed.

Lemma plain_entry_lift_inst n k u t :
  plain_entry (lift n k (subst_instance u t)) = plain_entry t.
Proof. destruct t; reflexivity. Qed.


Lemma arity_args_plain_gen {own i mdecl u} (ftel : context) : forall G pre,
  (forall m d, nth_error mdecl.(ind_params) m = Some d ->
     ∑ d', (nth_error G (#|pre| + m) = Some d') × (decl_body d' = None) ×
           (decl_type d' = subst_instance u (decl_type d))) ->
  (forall j dj, nth_error pre j = Some dj ->
     ∑ d', (nth_error G j = Some d') × (decl_type d' = subst_instance u dj.(decl_type))) ->
  wf_local Σ (G ,,, List.rev (subst_instance u ftel)) ->
  cov_fields_ok own i mdecl #|pre| ftel = true ->
  arity_args_plain pre ftel.
Proof.
  induction ftel as [|d ftel ih]; intros G pre HG HP hwf hok; [exact I|].
  destruct d as [na [b|] ty sd]; cbn in hok; [discriminate|].
  apply andb_true_iff in hok as [hd hok].
  rewrite PCUICUnivSubst.subst_instance_cons in hwf.
  apply wf_tel_head in hwf.
  destruct (wf_tel_sorted G _ _ ty@[u] _ hwf) as [S0 hT].
  split.
  2:{ refine (ih _ (vass na sd ty :: pre) _ _ hwf hok).
      - intros m d0 hm. destruct (HG m d0 hm) as [d' [hn hrest]]. exists d'.
        split; [|exact hrest]. cbn. exact hn.
      - intros [|j] dj hj; cbn in hj |- *.
        + injection hj as <-. eexists. split; [reflexivity|reflexivity].
        + exact (HP j dj hj). }
  cbn. intros na1 a1 b1 A1 B1 f j ec hj dj hdj.
  pose proof (ea_up_core ty) as E0. rewrite ec in E0. cbn in E0.
  unfold cov_field_ok, field_ok in hd. rewrite -E0 in hd.
  cbn [first_order orb] in hd.
  destruct (arity_field_ok mdecl #|pre| ty) eqn:har.
  2:{ cbn in hd. rewrite andb_false_r in hd. discriminate hd. }
  destruct (arity_field_ok_inv _ _ _ har)
    as (n & a & b & A & B & jP & x0 & n0 & a0 & b0 & jD & l & E & hfx & hle & hp & hjl).
  rewrite -E0 in E. injection E as _ _ _ _ _ ef ex.
  destruct (nth_error (ind_params mdecl) (jP - #|pre|)) as [dp|] eqn:hdp; [|discriminate hp].
  cbn in hp. injection hp as hp.
  destruct (HG _ _ hdp) as [dp' [hn [_ etp]]].
  assert (ek : (#|pre| + (jP - #|pre|))%nat = jP) by lia. rewrite ek in hn.
  destruct (nth_error (ind_params mdecl) (jP - #|pre| + 1 + jD)) as [d2|] eqn:hd2.
  2:{ apply nth_error_None in hd2. lia. }
  destruct (HG _ _ hd2) as [d2' [hn2 [hb2 _]]].
  assert (ek2 : (#|pre| + (jP - #|pre| + 1 + jD))%nat = S (jP + jD)) by lia. rewrite ek2 in hn2.
  destruct (up_core_typed hT) as [sc hc].
  rewrite up_core_subst_instance ec in hc. cbn in hc.
  destruct (app_arg_rel_type (f := f) (u := u) hc ef hn
    ltac:(rewrite etp erase_subst_instance hp; reflexivity)) as [T [hx chx]].
  assert (wr : whnf Σ G (tRel (S (jP + jD)))).
  { apply dn_whnf_ne. apply dn_whne_rel. rewrite hn2. cbn. rewrite hb2. reflexivity. }
  destruct (HP j dj hdj) as [dj' [hnj etj]].
  pose proof (type_Rel _ _ _ _ (typing_wf_local hx) hnj) as hr.
  pose proof (typing_unique wfΣ _ _ _ _ hr hx) as chr.
  destruct (annotated_typing_boundary hr) as [sr hsr].
  pose proof (chain_plain_of_rel hsr wr (chain_trans chr chx)) as hpl.
  rewrite erase_lift etj erase_subst_instance plain_entry_lift_inst in hpl.
  exact hpl.
Qed.


Lemma irr_free_ea_sort irr own (t : term) l :
  irr_free irr own t = true -> ea t = tSort l -> irr_free_sort irr l = true.
Proof.
  induction t; cbn; intros h e; try discriminate e.
  all: first [injection e as ->; exact h | eauto].
Qed.

Lemma ctor_fields_leq {i k mdecl idecl cdecl v u u'} :
  declared_constructor Σ (i, k) mdecl idecl cdecl ->
  ind_cov i mdecl idecl = Some v ->
  cmp_universe_instance_cov Σ v u u' ->
  All (fun d => forall l, ea d.(decl_type) = tSort l ->
     leq_sort Σ (subst_instance_sort u l) (subst_instance_sort u' l)) (List.rev cdecl.(cstr_args)).
Proof.
  intros [[hm hi] hc] hv hu.
  pose proof (ind_cov_variance _ _ _ _ hv) as hv'.
  pose proof (onVariance (PCUICWeakeningEnvTyp.on_declared_minductive wfΣ hm)) as hok.
  cbn in hok. unfold pcuic_inductive_variance_ok in hok.
  apply andb_true_iff in hok as [_ hok].
  unfold irrelevant_variance_ok in hok. rewrite hv' in hok.
  pose proof (forallb_nth_error _ _ (inductive_ind i) hok) as hb. rewrite hi in hb. cbn in hb.
  unfold irrelevant_variance_ok_body in hb. apply andb_true_iff in hb as [hb _].
  pose proof (forallb_nth_error _ _ k hb) as hcb. cbn in hc. rewrite hc in hcb. cbn in hcb.
  apply andb_true_iff in hcb as [hcb _]. apply andb_true_iff in hcb as [_ hcb].
  unfold irr_free_context in hcb.
  apply All_rev. apply forallb_All in hcb. eapply All_impl; [exact hcb|].
  intros d hd l e. unfold irr_free_decl in hd. apply andb_true_iff in hd as [hd _].
  exact (leq_sort_subst_instance_cov Σ v u u' l hu (irr_free_ea_sort _ _ _ _ hd e)).
Qed.

Lemma fields_literal_cov {own i mdecl u} (ftel : context) : forall G k,
  (forall m d, nth_error mdecl.(ind_params) m = Some d ->
     ∑ d', (nth_error G (k + m) = Some d') × (decl_body d' = None) ×
           (decl_type d' = subst_instance u (decl_type d))) ->
  wf_local Σ (G ,,, List.rev (subst_instance u ftel)) ->
  cov_fields_ok own i mdecl k ftel = true ->
  All (fun d => field_literal d.(decl_type)) ftel.
Proof.
  induction ftel as [|d ftel ih]; intros G k HG hwf hok; [constructor|].
  destruct d as [na [b|] ty sd]; cbn in hok; [discriminate|].
  apply andb_true_iff in hok as [hd hok].
  rewrite PCUICUnivSubst.subst_instance_cons in hwf.
  apply wf_tel_head in hwf.
  destruct (wf_tel_sorted G _ _ ty@[u] _ hwf) as [S0 hT].
  constructor.
  2:{ refine (ih _ (S k) _ hwf hok). intros m d hm.
      destruct (HG m d hm) as [d' [hn hrest]]. exists d'. split; [exact hn|exact hrest]. }
  cbn. intros na1 a1 b1 A1 B1 f x ec.
  pose proof (ea_up_core ty) as E0. rewrite ec in E0. cbn in E0.
  unfold cov_field_ok, field_ok in hd. rewrite -E0 in hd.
  cbn [first_order orb] in hd.
  destruct (arity_field_ok mdecl k ty) eqn:har.
  2:{ cbn in hd. rewrite andb_false_r in hd. discriminate hd. }
  destruct (arity_field_ok_inv _ _ _ har)
    as (n & a & b & A & B & jP & x0 & n0 & a0 & b0 & j & l & E & hfx & hle & hp & hjl).
  rewrite -E0 in E. injection E as _ _ _ _ _ ef ex.
  destruct (nth_error (ind_params mdecl) (jP - k)) as [dp|] eqn:hdp; [|discriminate hp].
  cbn in hp. injection hp as hp.
  destruct (HG _ _ hdp) as [dp' [hn [_ etp]]].
  assert (ek : (k + (jP - k))%nat = jP) by lia. rewrite ek in hn.
  destruct (nth_error (ind_params mdecl) (jP - k + 1 + j)) as [d2|] eqn:hd2.
  2:{ apply nth_error_None in hd2. lia. }
  destruct (HG _ _ hd2) as [d2' [hn2 [hb2 _]]].
  assert (ek2 : (k + (jP - k + 1 + j))%nat = S (jP + j)) by lia. rewrite ek2 in hn2.
  destruct (up_core_typed hT) as [sc hc].
  rewrite up_core_subst_instance ec in hc. cbn in hc.
  assert (el : ea x@[u] = x@[u]).
  { eapply (app_arg_literal_tel wfΣ hNorm hInj (k := k) hc ef hn).
    - rewrite etp erase_subst_instance hp. cbn. reflexivity.
    - rewrite hn2. cbn. rewrite hb2. reflexivity.
    - rewrite erase_subst_instance ex (first_order_subst_instance _ _ _ hfx). exact hfx. }
  refine (ea_instance_fix _ _ k el _). rewrite ex. exact hfx.
Qed.


Lemma ctor_walk_retype_cov {Γ own i k mdecl idecl cdecl u u'} {pars pars' fields : list term} :
  wf_local Σ Γ ->
  declared_constructor Σ (i, k) mdecl idecl cdecl ->
  context_assumptions mdecl.(ind_params) = #|mdecl.(ind_params)| ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  consistent_instance_ext Σ mdecl.(ind_universes) u' ->
  #|pars| = #|mdecl.(ind_params)| -> #|pars'| = #|mdecl.(ind_params)| ->
  (forall m l, option_map (fun d => ea d.(decl_type)) (nth_error mdecl.(ind_params) m) = Some (tSort l) ->
     Chain Σ Γ (nth m (List.rev pars) (tRel 0)) (nth m (List.rev pars') (tRel 0))) ->
  (forall m n0 a0 b0 j l,
     option_map (fun d => ea d.(decl_type)) (nth_error mdecl.(ind_params) m)
       = Some (tProd n0 a0 b0 (tRel j) (tSort l)) ->
     forall x0 n1 a1 b1 A1 B1 S1 n2 a2 b2 A2 B2 S2,
     typing Σ Γ (tApp n1 a1 b1 A1 B1 (nth m (List.rev pars) (tRel 0)) x0) (tSort S1) ->
     typing Σ Γ (tApp n2 a2 b2 A2 B2 (nth m (List.rev pars') (tRel 0)) x0) (tSort S2) ->
     Chain Σ Γ (tApp n1 a1 b1 A1 B1 (nth m (List.rev pars) (tRel 0)) x0)
       (tApp n2 a2 b2 A2 B2 (nth m (List.rev pars') (tRel 0)) x0)) ->
  (own = true -> (own_params mdecl idecl = true) ×
     ctx_inst (typing Σ) Γ pars (List.rev (subst_instance u mdecl.(ind_params)))) ->
  (forall y, typing Σ Γ y (tInd i u pars) ->
     typing Σ Γ (tUpI i u u' pars y) (tInd i u' pars')) ->
  cov_fields_ok own i mdecl 0 (List.rev cdecl.(cstr_args)) = true ->
  All (fun d => forall l, ea d.(decl_type) = tSort l ->
     leq_sort Σ (subst_instance_sort u l) (subst_instance_sort u' l)) (List.rev cdecl.(cstr_args)) ->
  ctx_inst (typing Σ) Γ pars' (List.rev (subst_instance u' mdecl.(ind_params))) ->
  ctx_inst (typing Σ) Γ (pars ++ fields) (List.rev (cstr_telescope i mdecl cdecl u)) ->
  ctx_inst (typing Σ) Γ (pars' ++ ctor_up_fields i mdecl cdecl u u' pars fields)
    (List.rev (cstr_telescope i mdecl cdecl u')).
Proof.
  intros wfΓ hdc hnl cu cu' hl hl' hsort harity hown hupI hok hleq hp hc.
  pose proof (conv_boundary_cstr_telescope wfΓ hdc cu) as wfu.
  pose proof (conv_boundary_cstr_telescope wfΓ hdc cu') as wfu'.
  unfold cstr_telescope in wfu, wfu'. rewrite app_context_assoc in wfu, wfu'.
  unfold cstr_telescope, app_context in hc |- *.
  rewrite rev_app_distr in hc. rewrite rev_app_distr.
  assert (ha : context_assumptions (List.rev (subst_instance u mdecl.(ind_params))) = #|pars|).
  { rewrite context_assumptions_rev context_assumptions_subst_instance hnl hl. reflexivity. }
  destruct (ctx_inst_app_split ha hc) as [s [hs hf]].
  apply make_context_subst_no_let in hs.
  2:{ rewrite context_assumptions_rev context_assumptions_subst_instance hnl. now len. }
  rewrite app_nil_r in hs. subst s.
  rewrite rev_subst_instance in hf.
  assert (HG : forall m d, nth_error mdecl.(ind_params) m = Some d ->
     ∑ d', (nth_error (Γ ,,, subst_instance u mdecl.(ind_params)) (0 + m) = Some d') × (decl_body d' = None) ×
           (decl_type d' = subst_instance u (decl_type d))).
  { intros m d hm. eexists. split; [|split].
    + cbn. unfold app_context. rewrite nth_error_app_lt.
      { len. exact (nth_error_Some_length hm). }
      unfold subst_instance, subst_instance_context, map_context_su.
      rewrite nth_error_map hm. reflexivity.
    + cbn. rewrite (no_let_nth _ hnl _ _ hm). reflexivity.
    + reflexivity. }
  assert (wfr : wf_local Σ ((Γ ,,, subst_instance u mdecl.(ind_params)) ,,,
            List.rev (subst_instance u (List.rev cdecl.(cstr_args))))).
  { rewrite -rev_subst_instance List.rev_involutive. exact wfu. }
  pose proof (fields_literal_cov (own := own) (i := i) _ (Γ ,,, subst_instance u mdecl.(ind_params)) 0 HG wfr hok) as hlit.
  pose proof (arity_args_plain_gen (own := own) (i := i) _ (Γ ,,, subst_instance u mdecl.(ind_params)) [] HG
    ltac:(intros [] ? e; discriminate e) wfr hok) as hpl.
  pose proof (ctx_inst_sub_spec hp) as hs'.
  apply make_context_subst_no_let in hs'.
  2:{ rewrite context_assumptions_rev context_assumptions_subst_instance hnl. now len. }
  rewrite app_nil_r in hs'.
  assert (wft : wf_local Σ (Γ ,,, List.rev (subst_telescope ([] ++ List.rev pars') 0
            (subst_instance u' (List.rev cdecl.(cstr_args)))))).
  { rewrite rev_subst_telescope -rev_subst_instance List.rev_involutive. cbn [app].
    try rewrite app_context_assoc in wfu'.
    assert (wfp : wf_local Σ (Γ ,,, subst_instance u' (ind_params mdecl))).
    { refine (fst (All_local_env_app_inv
        (wfu' : All_local_env _ ((Γ ,,, subst_instance u' (ind_params mdecl)) ,,,
                  subst_instance u' (cstr_args cdecl))))). }
    pose proof (ctx_inst_subslet wfp hp) as sub. rewrite hs' in sub.
    exact (substitution_wf_local sub wfu'). }
  assert (hdi : declared_inductive Σ i mdecl idecl) by exact (proj1 hdc).
  pose proof (fields_retype_cov wfΣ hNorm hInj (own := own) (ps := List.rev pars)
    (ps' := List.rev pars') hdi cu cu'
    ltac:(len; exact hl) ltac:(len; exact hl') hsort harity) as hfr.
  rewrite !List.rev_involutive in hfr.
  eapply (ctx_inst_app hp).
  rewrite hs'. rewrite rev_subst_instance.
  pose proof (ctx_inst_length hf) as hlf.
  rewrite ctor_up_fields_walk.
  2:{ refine (hfr _ hupI (List.rev cdecl.(cstr_args)) [] [] [] fields (fr_nil _ _ _ _ _ _) hok hlit hleq hpl wft hf).
      intro ho. destruct (hown ho) as [h1 h2]. split; [exact h1|split; [exact h2|exact hp]]. }
 rewrite hlf context_assumptions_subst_telescope context_assumptions_subst_instance context_assumptions_rev. apply context_assumptions_length_bound.
Qed.

(** The coercion of a value of the block at the parameters alone: the own
    occurrence case of the walk (TO_REVIEW note 177). *)

Lemma no_body_assumptions (tel : context) :
  All (fun d => decl_body d = None) tel -> context_assumptions tel = #|tel|.
Proof.
  induction 1 as [|[na b ty sd] tel e _ ih]; cbn in *; [reflexivity|]. subst b. cbn. lia.
Qed.

Lemma cov_tel_no_let i mdecl idecl v :
  ind_cov i mdecl idecl = Some v ->
  context_assumptions (List.rev (mdecl.(ind_params) ,,, idecl.(ind_indices)))
  = #|mdecl.(ind_params) ,,, idecl.(ind_indices)|.
Proof.
  unfold ind_cov, ind_cov_movable. intro h.
  destruct (eta_record idecl); [discriminate|].
  destruct (isCoFinite _); [discriminate|].
  destruct (ind_projs idecl); [|discriminate].
  destruct (movable_tel [] _) eqn:hm; [|discriminate].
  rewrite -(List.length_rev (_ ,,, _)).
  exact (no_body_assumptions _ (movable_tel_no_let _ _ hm)).
Qed.

Lemma upI_pars_typed {Γ i mdecl idecl v u u' pars y} :
  declared_inductive Σ i mdecl idecl -> ind_cov i mdecl idecl = Some v ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  consistent_instance_ext Σ mdecl.(ind_universes) u' ->
  cmp_universe_instance_cov Σ v u u' ->
  #|pars| = #|mdecl.(ind_params)| ->
  ctx_inst (typing Σ) Γ (ind_up_pars mdecl idecl u u' pars)
    (List.rev (subst_instance u' mdecl.(ind_params))) ->
  typing Σ Γ y (tInd i u pars) ->
  typing Σ Γ (tUpI i u u' pars y) (tInd i u' (ind_up_pars mdecl idecl u u' pars)).
Proof.
  intros hd hv cu cu' hc hl hp hy.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hy) as [s hs].
  destruct (PCUICAlphaAdmissible.inversion_tInd hs) as (mdecl0 & idecl0 & wfΓ & hd0 & _ & hci).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [-> ->].
  assert (hni : idecl.(ind_indices) = []).
  { pose proof (ctx_inst_length hci) as e. unfold ind_telescope in e.
    rewrite context_assumptions_rev context_assumptions_subst_instance in e.
    pose proof (cov_tel_no_let _ _ _ _ hv) as e2. rewrite context_assumptions_rev in e2.
    rewrite e2 in e. unfold app_context in e. rewrite length_app in e.
    destruct (ind_indices idecl); [reflexivity|cbn in e; lia]. }
  unfold ind_up_pars.
  eapply type_UpI; eauto.
  - eapply type_Ind; eauto. unfold ind_up_pars, ind_up_args, ind_telescope in hp |- *. rewrite hni in hp |- *. unfold app_context in hp |- *. rewrite app_nil_l in hp |- *. exact hp.
Qed.

(** ** The coerced parameters of a pushed constructor

    The parameters of a constructor pushed under [tUpI] are coerced along the
    walk [ind_up_pars]: a sort entry by [tUp], an arity entry by [tUpA].  The
    universe facts of each entry are read off the typed target of the
    [tUpI] node, whose arguments are coerced by the same walk. *)

(** One arity lift leaves a sorted application by [conv_upA_beta]. *)
Lemma upA_app_peel {Γ na a b A B T s' g x S} :
  typing Σ Γ (tApp na a b A B (tUpA T s' g) x) (tSort S) ->
  ∑ na' a' b' A' B' S',
    typing Σ Γ (tApp na' a' b' A' B' g x) (tSort S') ×
    Chain Σ Γ (tApp na a b A B (tUpA T s' g) x) (tApp na' a' b' A' B' g x).
Proof.
  intro h.
  destruct (inversion_App_parts h) as [hjA [hB [hf hx]]].
  destruct (PCUICAlphaAdmissible.inversion_tUpA hf)
    as (na1 & sA1 & sB1 & A1 & B1 & s1 & sT & sU & e & hg & hT & hc & hws & hle & hU).
  rewrite e in h, hf, hg, hT, hU |- *.
  pose proof (type_UpA _ _ _ _ _ _ _ _ _ _ _ _ hg hT hc (PCUICTyping.typing_tUpA_relevant hf) hws hle hU) as h2.
  pose proof (typing_unique wfΣ _ _ _ _ h2 hf) as ch0. cbn [PCUICAst.arity_up] in ch0, hU.
  destruct (chain_product_collapse wfΣ hNorm hInj hU ch0) as [chA chB].
  pose proof (chain_retype wfΣ (chain_sym chA) hx) as hx1.
  pose proof (type_App _ _ _ _ _ _ _ _ _ hjA hB hf hx) as happ.
  pose proof (typing_unique wfΣ _ _ _ _ happ h) as chS.
  pose proof (chB x hx1) as chBx.
  destruct (PCUICAlphaAdmissible.inversion_tProd hT) as [hjA1 hB1].
  destruct B1; cbn in hc; try discriminate hc.
  - injection hc as hc. subst s1. cbn in chBx.
    pose proof (type_App _ _ _ _ _ _ _ _ _ hjA1 hB1 hg hx1) as happ1. cbn in happ1.
    pose proof (type_Up _ _ _ _ _ happ1 hws hle) as hup.
    pose proof (chain_retype wfΣ chBx hup) as hup'.
    match type of hT with context [tProd _ _ _ _ (tSort ?l)] =>
      pose proof (conv_upA_beta typing Σ Γ na a b A B na1 sA1 sB1 A1 (tSort l) l s' g x
        hjA hB hx eq_refl hf hup') as c end.
    cbn [up_at subst1 subst] in c.
    pose proof (conversion_retype wfΣ c h) as c'.
    eexists _, _, _, _, _, _. split; [exact happ1|].
    exact (chain_trans (chain_of_conv c') (chain_lower happ1 hws hle (chain_nil _ _ _))).
  - exfalso.
    destruct (annotated_typing_boundary happ) as [sx hsx].
    destruct (chain_target_sorted wfΣ (chain_sym chBx) _ hsx) as [sp hsp].
    cbn in hsp, chBx.
    exact (chain_prod_sort_absurd wfΣ hNorm hInj hsp (chain_trans chBx chS)).
Qed.

Lemma up_entry_sort ty u u' Tu a l : ea ty = tSort l ->
  up_entry ty@[u] ty@[u'] Tu a = tUp (subst_instance_sort u l) (subst_instance_sort u' l) a.
Proof. intro e. unfold up_entry. rewrite !erase_subst_instance e. reflexivity. Qed.

Lemma up_entry_arity ty u u' Tu a n0 a0 b0 j l : ea ty = tProd n0 a0 b0 (tRel j) (tSort l) ->
  up_entry ty@[u] ty@[u'] Tu a = tUpA Tu (subst_instance_sort u' l) a.
Proof. intro e. unfold up_entry. rewrite !erase_subst_instance e. reflexivity. Qed.

Lemma up_entry_rel ty u u' Tu a j : ea ty = tRel j -> up_entry ty@[u] ty@[u'] Tu a = a.
Proof. intro e. unfold up_entry. rewrite !erase_subst_instance e. reflexivity. Qed.

Lemma up_entry_fo ty u u' Tu a : first_order 0 (ea ty) = true -> up_entry ty@[u] ty@[u'] Tu a = a.
Proof.
  intro h. unfold up_entry. rewrite !erase_subst_instance.
  destruct (ea ty); cbn in h |- *; try discriminate h; reflexivity.
Qed.

(** The annotation of the arity lift of an arity entry: the product under
    the lifts of the entry, into its bare sort (TO_REVIEW note 192). *)
Lemma arity_ann_inst {ty u s na sA sB D C l} :
  up_core ty = tProd na sA sB D C -> ea C = tSort l ->
  subst s 0 (arity_ann ty@[u])
  = tProd na (subst_instance_sort u sA) (Sort.super (subst_instance_sort u l))
      (subst s 0 D@[u]) (tSort (subst_instance_sort u l)).
Proof.
  intros ec eC.
  rewrite -PCUICUnivSubstitutionConv.subst_instance_arity_ann (arity_ann_arity _ _ _ _ _ _ _ ec eC).
  cbn. now rewrite subst_instance_sort_super.
Qed.

(** The universe facts of an entry of a coerced walk. *)
Definition ent_ok (u u' : Instance.t) (ty : term) : Type :=
  (forall l, ea ty = tSort l ->
     wf_sort Σ (subst_instance_sort u' l) ×
     leq_sort Σ (subst_instance_sort u l) (subst_instance_sort u' l)) ×
  (forall n a b j l, ea ty = tProd n a b (tRel j) (tSort l) ->
     wf_sort Σ (subst_instance_sort u' l) ×
     leq_sort Σ (subst_instance_sort u l) (subst_instance_sort u' l)).

Lemma up_tel_ent_ok {Γ u u'} (tel : context) : forall sa saJ args,
  context_assumptions tel = #|tel| ->
  ctx_inst (typing Σ) Γ (up_tel (subst_instance u tel) (subst_instance u' tel) sa args)
    (subst_telescope saJ 0 (subst_instance u' tel)) ->
  All (fun d => ent_ok u u' d.(decl_type)) tel.
Proof.
  induction tel as [|d tel ih]; intros sa saJ args hnl hc; [constructor|].
  destruct d as [na [b|] ty sd].
  { cbn in hnl. pose proof (context_assumptions_length_bound tel). lia. }
  cbn in hnl.
  rewrite !PCUICUnivSubst.subst_instance_cons subst_telescope_cons in hc.
  destruct args as [|a args]; [cbn in hc; depelim hc|].
  cbn in hc. depelim hc.
  match goal with H : typing _ _ (up_entry _ _ _ _) _ |- _ => rename H into hy end.
  rewrite -(subst_app_telescope [_] saJ 0) in hc.
  constructor; [|exact (ih _ _ _ ltac:(lia) hc)].
  cbn [decl_type]. split.
  - intros l e. rewrite (up_entry_sort _ _ _ _ _ _ e) in hy.
    destruct (inversion_tUp hy) as [_ [w le]]. exact (w, le).
  - intros n0 a0 b0 j l e. rewrite (up_entry_arity _ _ _ _ _ _ _ _ _ _ e) in hy.
    pose proof (PCUICTyping.typing_tUpA_relevant hy) as hrel.
    destruct (PCUICAlphaAdmissible.inversion_tUpA hy)
      as (na1 & sA1 & sB1 & A1 & B1 & s1 & sT & sU & eT & hg & hT & hcn & hws & hle & hU).
    rewrite -PCUICUnivSubstitutionConv.subst_instance_arity_ann in eT.
    destruct (arity_ann_ea _ _ _ _ _ _ e) as [(na2 & sA & sB & A & (_ & eann & _ & _))|[eann hnp]].
    2:{ exfalso. rewrite eann in eT. exact (hnp _ _ _ _ _ _ _ _ eT). }
    rewrite eann in eT. cbn in eT.
    injection eT as e1 e2 e3 e4 e5. subst na1 sA1 sB1 A1 B1. cbn in hcn. injection hcn as <-.
    exact (hws, hle).
Qed.

(** The invariant of the coerced walk: each sort entry is raised by [tUp]. *)
Inductive cov_inv (u u' : Instance.t) (Γ : context) : list term -> list term -> list term -> Type :=
| cov_inv_nil : cov_inv u u' Γ [] [] []
| cov_inv_cons e x y pre s sJ :
    cov_inv u u' Γ pre s sJ ->
    (forall l, e = tSort l ->
       (typing Σ Γ x (tSort (subst_instance_sort u l))) ×
       wf_sort Σ (subst_instance_sort u' l) ×
       leq_sort Σ (subst_instance_sort u l) (subst_instance_sort u' l) ×
       (y = tUp (subst_instance_sort u l) (subst_instance_sort u' l) x)) ->
    cov_inv u u' Γ (e :: pre) (x :: s) (y :: sJ).

Lemma cov_inv_nth {u u' Γ pre s sJ j lA} :
  cov_inv u u' Γ pre s sJ -> nth_error pre j = Some (tSort lA) ->
  ∑ x, (nth_error s j = Some x) ×
       (nth_error sJ j = Some (tUp (subst_instance_sort u lA) (subst_instance_sort u' lA) x)) ×
       (typing Σ Γ x (tSort (subst_instance_sort u lA))) ×
       wf_sort Σ (subst_instance_sort u' lA) ×
       leq_sort Σ (subst_instance_sort u lA) (subst_instance_sort u' lA).
Proof.
  intro h. induction h as [|e x y pre s sJ h ih p] in j |- *; destruct j; cbn; try discriminate.
  - intro e0. injection e0 as ->. destruct (p _ eq_refl) as [tx [w [le ->]]].
    exists x. repeat split; assumption.
  - apply ih.
Qed.

(** The coerced walk types the coerced arguments at the target instance, and
    relates each argument to its coercion by a chain. *)
Lemma cov_pars_walk {Γ u u'} (tel : context) : forall pre s sJ args,
  movable_tel pre tel = true ->
  All (fun d => ent_ok u u' d.(decl_type)) tel ->
  wf_local Σ (Γ ,,, List.rev (subst_telescope sJ 0 (subst_instance u' tel))) ->
  cov_inv u u' Γ pre s sJ ->
  ctx_inst (typing Σ) Γ args (subst_telescope s 0 (subst_instance u tel)) ->
  ctx_inst (typing Σ) Γ (up_tel (subst_instance u tel) (subst_instance u' tel) s args)
    (subst_telescope sJ 0 (subst_instance u' tel)) ×
  args_chain Σ Γ u u' s sJ tel args (up_tel (subst_instance u tel) (subst_instance u' tel) s args).
Proof.
  induction tel as [|d tel0 ih]; intros pre s sJ args hm hU hwf hs hc.
  - cbn in hc |- *. depelim hc. split; constructor.
  - cbn [movable_tel] in hm. apply andb_true_iff in hm as [hd hm].
    destruct d as [na [b|] ty sd]; cbn in hd, hm; [discriminate|].
    depelim hU.
    match goal with H : ent_ok _ _ _ |- _ => rename H into hok end.
    match goal with H : All _ tel0 |- _ => rename H into hU' end.
    cbn [decl_type] in hok.
    rewrite PCUICUnivSubst.subst_instance_cons subst_telescope_cons in hc.
    rewrite PCUICUnivSubst.subst_instance_cons subst_telescope_cons in hwf.
    rewrite !PCUICUnivSubst.subst_instance_cons subst_telescope_cons.
    destruct args as [|i args]; [cbn in hc; depelim hc|].
    cbn in hc |- *. depelim hc.
    match goal with h : typing _ _ i _ |- _ =>
      assert (hi : typing Σ Γ i (subst s 0 ty@[u])) by exact h; clear h end.
    rewrite -(subst_app_telescope [i] s 0) in hc.
    apply wf_tel_head in hwf.
    destruct (wf_tel_sorted Γ _ _ (subst sJ 0 ty@[u']) _ hwf) as [SJ hTJ].
    destruct (annotated_typing_boundary hi) as [Su hTu].
    enough (hy : ∑ y, (up_entry ty@[u] ty@[u'] (subst s 0 (arity_ann ty@[u])) i = y) ×
                   typing Σ Γ y (subst sJ 0 ty@[u']) ×
                   cov_inv u u' Γ (ea ty :: pre) (i :: s) (y :: sJ) ×
                   entry_chain Σ Γ u u' s sJ ty i y).
    { destruct hy as [y [ey [hy [hs' hec]]]].
      rewrite ey.
      pose proof (wf_tel_step wfΣ _ _ _ _ _ _ hwf hy) as hwf'.
      rewrite -(subst_app_telescope [y] sJ 0) in hwf'.
      destruct (ih _ (i :: s) (y :: sJ) _ hm hU' hwf' hs' hc) as [hJ hch].
      split.
      - constructor; [exact hy|]. rewrite -(subst_app_telescope [y] sJ 0). exact hJ.
      - constructor; [exact hec|exact hch]. }
    destruct (entry_movable_inv _ _ hd)
      as [[[[l e]|[j [lA [e hj]]]]|[n [a [b [j [l [lA [e hj]]]]]]]]|[hfo hns]].
    + (* a sort *)
      pose proof (shape_sort wfΣ hNorm hInj hTu l e) as ec.
      pose proof (along_lower ty _ _ _ _ _ _ hTu hi) as hi0. rewrite ec subst_inst_sort in hi0.
      destruct (hok.1 l e) as [wl le].
      exists (tUp (subst_instance_sort u l) (subst_instance_sort u' l) i).
      split; [exact (up_entry_sort _ _ _ _ _ _ e)|].
      split.
      { apply (along_raise ty _ _ _ _ _ _ hTJ). rewrite ec subst_inst_sort.
        exact (type_Up _ _ _ _ _ hi0 wl le). }
      split.
      { constructor; [exact hs|]. intros l0 e0. rewrite e in e0. injection e0 as <-.
        exact (hi0, (wl, (le, eq_refl))). }
      unfold entry_chain. rewrite ec. intros S _.
      exact (chain_raise hi0 wl le (chain_nil _ _ _)).
    + (* an earlier sort variable *)
      pose proof (shape_rel wfΣ hNorm hInj hTu j e) as ec.
      destruct (cov_inv_nth hs hj) as [x [hx [hy [tx [wA lA']]]]].
      pose proof (along_lower ty _ _ _ _ _ _ hTu hi) as hi0.
      rewrite ec in hi0. change (typing Σ Γ i (subst0 s (tRel j))) in hi0.
      rewrite (subst0_rel_nth _ _ _ hx) in hi0.
      exists i. split; [exact (up_entry_rel _ _ _ _ _ _ e)|].
      split.
      { apply (along_raise ty _ _ _ _ _ _ hTJ). rewrite ec.
        change (typing Σ Γ i (subst0 sJ (tRel j))).
        rewrite (subst0_rel_nth _ _ _ hy).
        exact (type_Raise _ _ _ _ _ _ hi0 tx wA lA'). }
      split.
      { constructor; [exact hs|]. intros l0 e0. rewrite e in e0. discriminate e0. }
      unfold entry_chain. rewrite ec. intros T hT. exact (conv_Refl typing Σ Γ _ _ hT).
    + (* an arity over an earlier sort variable *)
      destruct (shape_prod wfΣ hNorm hInj hTu _ _ _ _ _ e) as [na0 [sA [sB [D [C [ec [eD eC]]]]]]].
      destruct (hok.2 _ _ _ _ _ e) as [wl le].
      destruct (cov_inv_nth hs hj) as [x [hx [hy [tx [wA lA']]]]].
      pose proof (along_lower ty _ _ _ _ _ _ hTu hi) as hi0.
      rewrite ec subst_inst_prod in hi0.
      destruct (along_typed ty _ _ _ _ _ hTu) as [Pu hPu].
      rewrite ec subst_inst_prod in hPu.
      destruct (PCUICAlphaAdmissible.inversion_tProd hPu) as [hjDu hCu].
      destruct (along_typed ty _ _ _ _ _ hTJ) as [PJ hPJ].
      rewrite ec subst_inst_prod in hPJ.
      destruct (PCUICAlphaAdmissible.inversion_tProd hPJ) as [hjDJ hCJ].
      pose proof (shape_rel wfΣ hNorm hInj (vass_s_sorted hjDu) j eD) as cD.
      pose proof (shape_sort wfΣ hNorm hInj hCu l eC) as cC.
      set (lu := subst_instance_sort u l) in *.
      set (lJ := subst_instance_sort u' l) in *.
      pose proof (vass_s_wf hjDu) as wfu.
      pose proof (vass_s_wf hjDJ) as wfJ.
      destruct (along_typed C _ _ _ _ _ hCu) as [Qu hQu].
      rewrite cC subst_inst_sort in hQu.
      pose proof (sort_typing_wf_sort _ _ _ hQu) as wlu.
      pose proof (along_chain_to C _ _ _ _ _ hCu) as chCu.
      rewrite cC subst_inst_sort in chCu.
      pose proof (prod_cod_chain_of wfΣ hNorm hInj hjDu chCu _ _ hCu (type_Sort Σ _ lu wfu wlu)) as ch1.
      pose proof (chain_retype wfΣ ch1 hi0) as hi1.
      pose proof (type_Prod Σ Γ na0 _ _ _ _ hjDu (type_Sort Σ _ lu wfu wlu)) as hT1.
      assert (c1 : Chain Σ Γ (subst s 0 D@[u]) x).
      { pose proof (along_chain_to D _ _ _ _ _ (vass_s_sorted hjDu)) as c.
        rewrite cD in c. change (subst s 0 (tRel j)@[u]) with (subst0 s (tRel j)) in c.
        rewrite (subst0_rel_nth _ _ _ hx) in c. exact c. }
      assert (c2 : Chain Σ Γ (tUp (subst_instance_sort u lA) (subst_instance_sort u' lA) x)
                     (subst sJ 0 D@[u'])).
      { pose proof (along_chain_from D _ _ _ _ _ (vass_s_sorted hjDJ)) as c.
        rewrite cD in c. change (subst sJ 0 (tRel j)@[u']) with (subst0 sJ (tRel j)) in c.
        rewrite (subst0_rel_nth _ _ _ hy) in c. exact c. }
      pose proof (chain_trans c1 (chain_raise tx wA lA' c2)) as chD.
      set (y := tUpA (tProd na0 (subst_instance_sort u sA) (Sort.super lu)
                        (subst s 0 D@[u]) (tSort lu)) lJ i).
      assert (hy' : typing Σ Γ y
                (tProd na0 (subst_instance_sort u sA) (Sort.super lJ)
                   (subst s 0 D@[u]) (tSort lJ))).
      { refine (type_UpA Σ Γ na0 _ (Sort.super lu) _ (tSort lu) lu lJ _ _ i
          hi1 hT1 eq_refl _ wl le _).
        - cbn. now rewrite is_propositional_super.
        - cbn. exact (type_Prod Σ Γ na0 _ _ _ _ hjDu (type_Sort Σ _ lJ wfu wl)). }
      pose proof (prod_dom_chain_of wfΣ hNorm hInj wl chD _ _ hjDu (vass_s_sorted hjDJ)) as ch2.
      pose proof (chain_retype wfΣ ch2 hy') as hyD.
      pose proof (along_chain_from C _ _ _ _ _ hCJ) as chCJ.
      rewrite cC subst_inst_sort in chCJ.
      pose proof (prod_cod_chain_of wfΣ hNorm hInj hjDJ chCJ _ _ (type_Sort Σ _ lJ wfJ wl) hCJ) as ch3.
      pose proof (chain_retype wfΣ ch3 hyD) as hyJ0.
      exists y. split.
      { rewrite (up_entry_arity _ _ _ _ _ _ _ _ _ _ e) (arity_ann_inst ec eC). reflexivity. }
      split.
      { apply (along_raise ty _ _ _ _ _ _ hTJ). rewrite ec subst_inst_prod. exact hyJ0. }
      split.
      { constructor; [exact hs|]. intros l0 e0. rewrite e in e0. discriminate e0. }
      unfold entry_chain. rewrite ec cD cC.
      intros x0 S hL.
      destruct (inversion_App_parts hL) as [_ [_ [_ hx0]]].
      pose proof (chain_retype wfΣ chD hx0) as hx0'.
      pose proof (type_App Σ Γ _ na0 _ _ _ _ x0 hjDJ (type_Sort Σ _ lJ wfJ wl) hyD hx0') as happJ.
      cbn [subst1 subst] in happJ.
      pose proof (type_App Σ Γ _ na0 _ _ _ _ x0 hjDJ hCJ hyJ0 hx0') as hTgt.
      destruct (annotated_typing_boundary hTgt) as [St hSt].
      unfold subst1 in hTgt, hSt.
      rewrite -(subst_app_simpl [x0] sJ 0) in hTgt, hSt.
      pose proof (along_lower C _ _ _ _ _ _ hSt hTgt) as hTgt0.
      rewrite cC subst_inst_sort in hTgt0.
      destruct (upA_app_peel happJ) as (n2 & a2 & b2 & A2 & B2 & S2 & hP & chP).
      exact (chain_trans
               (chain_trans (app_annotations_chain wfΣ hNorm hInj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hL hP)
                  (chain_sym chP))
               (app_annotations_chain wfΣ hNorm hInj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ happJ hTgt0)).
    + (* a closed first order entry *)
      exists i. split; [exact (up_entry_fo _ _ _ _ _ hfo)|].
      pose proof (shape_atom wfΣ hNorm hInj hTu hfo) as eat.
      pose proof (along_lower ty _ _ _ _ _ _ hTu hi) as hi0. rewrite eat in hi0.
      assert (hnr : forall j0, ea ty <> tRel j0)
        by (intros j0 e0; rewrite e0 in hfo; cbn in hfo; discriminate hfo).
      split.
      { apply (along_raise ty _ _ _ _ _ _ hTJ). first [exact hi0 | rewrite (shape_atom wfΣ hNorm hInj hTJ hfo); exact hi0 | (rewrite -(shape_atom wfΣ hNorm hInj hTu hfo s 0 u) in hi0; exact hi0)]. }
      split.
      { constructor; [exact hs|]. intros l0 e0. destruct (hns _ e0). }
      unfold entry_chain. rewrite -ea_up_core in hfo.
      destruct (up_core ty); cbn in hfo; try discriminate hfo;
        intros T hT; exact (conv_Refl typing Σ Γ _ _ hT).
Qed.

(** The walk [up_tel] stops with its arguments, so it only reads the prefix
    of the telescope they cover. *)
Lemma up_tel_app_prefix (A A' B B' : context) : forall pre P,
  #|A| = #|A'| -> #|P| <= #|A| ->
  up_tel (A ++ B) (A' ++ B') pre P = up_tel A A' pre P.
Proof.
  induction A as [|d A ih] in A' |- *; intros pre P hl hP.
  - destruct A'; [|discriminate hl]. destruct P; [|cbn in hP; lia].
    destruct B, B'; reflexivity.
  - destruct A' as [|d' A']; [discriminate hl|].
    destruct P as [|a P]; [reflexivity|].
    cbn -[up_entry]. f_equal. apply ih; cbn in *; lia.
Qed.

Lemma up_tel_length (tel tel' : context) : forall pre P, #|up_tel tel tel' pre P| = #|P|.
Proof.
  induction tel as [|d tel ih] in tel' |- *; intros pre P;
    destruct tel' as [|d' tel']; destruct P as [|a P]; cbn -[up_entry]; try reflexivity.
  f_equal. apply ih.
Qed.

Lemma movable_tel_app_l pre (A B : context) :
  movable_tel pre (A ++ B) = true -> movable_tel pre A = true.
Proof.
  induction A as [|d A ih] in pre |- *; cbn; [reflexivity|].
  intro h. apply andb_true_iff in h as [h1 h2]. rewrite h1. exact (ih _ h2).
Qed.

Lemma ind_cov_movable_tel {i mdecl idecl v} :
  ind_cov i mdecl idecl = Some v ->
  movable_tel [] (List.rev (mdecl.(ind_params) ,,, idecl.(ind_indices))) = true.
Proof.
  unfold ind_cov, ind_cov_movable. intro h.
  destruct (eta_record idecl); [discriminate|].
  destruct (isCoFinite _); [discriminate|].
  destruct (ind_projs idecl); [|discriminate].
  destruct (movable_tel [] _) eqn:hm; [reflexivity|discriminate].
Qed.

Lemma subst_instance_ctx_app w (L1 L2 : context) :
  subst_instance w (L1 ++ L2) = subst_instance w L1 ++ subst_instance w L2.
Proof.
  first [ apply map_app
        | (rewrite /subst_instance /=; rewrite /subst_instance_context /map_context; apply map_app) ].
Qed.

Lemma rev_ind_telescope mdecl idecl w :
  List.rev (ind_telescope mdecl idecl w)
  = subst_instance w (List.rev mdecl.(ind_params)) ++ subst_instance w (List.rev idecl.(ind_indices)).
Proof.
  unfold ind_telescope. rewrite rev_subst_instance. unfold app_context.
  rewrite List.rev_app_distr. apply subst_instance_ctx_app.
Qed.

Lemma ind_up_pars_params mdecl idecl u u' pars :
  #|pars| = #|mdecl.(ind_params)| ->
  ind_up_pars mdecl idecl u u' pars
  = up_tel (subst_instance u (List.rev mdecl.(ind_params)))
      (subst_instance u' (List.rev mdecl.(ind_params))) [] pars.
Proof.
  intro hl. unfold ind_up_pars, ind_up_args. rewrite !rev_ind_telescope.
  apply up_tel_app_prefix; rewrite ?hl; len.
Qed.

(** The coerced parameters are typed, with their universe facts read off the
    typed target of a [tUpI] node. *)
Lemma cov_pars_typed {Γ i mdecl idecl v u u' args pars s} :
  wf_local Σ Γ -> declared_inductive Σ i mdecl idecl -> ind_cov i mdecl idecl = Some v ->
  consistent_instance_ext Σ mdecl.(ind_universes) u' ->
  #|pars| = #|mdecl.(ind_params)| ->
  typing Σ Γ (tInd i u' (ind_up_args mdecl idecl u u' args)) (tSort s) ->
  ctx_inst (typing Σ) Γ pars (List.rev (subst_instance u mdecl.(ind_params))) ->
  ctx_inst (typing Σ) Γ (ind_up_pars mdecl idecl u u' pars)
    (List.rev (subst_instance u' mdecl.(ind_params))) ×
  args_chain Σ Γ u u' [] [] (List.rev mdecl.(ind_params)) pars (ind_up_pars mdecl idecl u u' pars).
Proof.
  intros wfΓ hd hv cu' hl hs hp.
  destruct (PCUICAlphaAdmissible.inversion_tInd hs) as (mdecl0 & idecl0 & _ & hd0 & _ & hci).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [-> ->].
  set (A := List.rev mdecl.(ind_params)).
  set (B := List.rev idecl.(ind_indices)).
  assert (hnl : context_assumptions (A ++ B) = #|A ++ B|).
  { pose proof (cov_tel_no_let _ _ _ _ hv) as e. unfold app_context in e.
    rewrite List.rev_app_distr length_app in e. subst A B. rewrite e. len. }
  unfold ind_up_args in hci. rewrite !rev_ind_telescope -!subst_instance_ctx_app in hci.
  pose proof (up_tel_ent_ok (u := u) (u' := u') (A ++ B) [] [] args hnl
    (eq_rect _ (fun T => ctx_inst (typing Σ) Γ _ T) hci _
       (eq_sym (subst_telescope_empty 0 _)))) as hok.
  apply All_app in hok as [hokA _].
  pose proof (ind_cov_movable_tel hv) as hm.
  unfold app_context in hm. rewrite List.rev_app_distr in hm.
  apply movable_tel_app_l in hm.
  pose proof (conv_boundary_ind_telescope wfΓ hd cu').1 as hwf.
  assert (hwfP : wf_local Σ (Γ ,,, subst_instance u' mdecl.(ind_params))).
  { apply (wf_local_app_l _ _ (subst_instance u' idecl.(ind_indices))).
    unfold ind_telescope, app_context in hwf |- *.
    rewrite subst_instance_ctx_app -app_assoc in hwf. exact hwf. }
  clear hwf. rename hwfP into hwf.
  assert (hwf' : wf_local Σ (Γ ,,, List.rev (subst_telescope [] 0 (subst_instance u' A)))).
  { rewrite subst_telescope_empty. subst A. rewrite -rev_subst_instance List.rev_involutive. exact hwf. }
  assert (hp' : ctx_inst (typing Σ) Γ pars (subst_telescope [] 0 (subst_instance u A))).
  { rewrite subst_telescope_empty. subst A. rewrite -rev_subst_instance. exact hp. }
  destruct (cov_pars_walk A [] [] [] pars hm hokA hwf' ltac:(constructor) hp') as [hc hch].
  rewrite ind_up_pars_params; [exact hl|].
  rewrite subst_telescope_empty in hc. subst A. rewrite rev_subst_instance.
  exact (hc, hch).
Qed.

Lemma ind_cov_ctor {i k mdecl idecl cdecl v} :
  declared_constructor Σ (i, k) mdecl idecl cdecl -> ind_cov i mdecl idecl = Some v ->
  cov_fields_ok (own_params mdecl idecl) i mdecl 0 (List.rev cdecl.(cstr_args)) = true.
Proof.
  intros [_ hn] hv. unfold ind_cov, ind_cov_movable in hv.
  destruct (eta_record idecl); [discriminate|].
  destruct (isCoFinite _); [discriminate|].
  destruct (ind_projs idecl); [|discriminate].
  destruct (_ && _ && forallb _ _) eqn:hb; [|discriminate].
  apply andb_true_iff in hb as [_ hb].
  pose proof (proj1 (forallb_forall _ _) hb cdecl (nth_error_In _ _ hn)) as hc.
  unfold ctor_cov in hc. apply andb_true_iff in hc as [hc _]. exact hc.
Qed.

(** A parameter position counted from the outside is a telescope position
    of the reversed parameters. *)
Lemma rev_params_nth {A} (params : list A) (pars : list term) m d :
  #|pars| = #|params| -> nth_error params m = Some d ->
  (nth_error (List.rev params) (#|params| - S m) = Some d) ×
  (nth m (List.rev pars) (tRel 0) = nth (#|params| - S m) pars (tRel 0)).
Proof.
  intros hl hn.
  assert (hm : m < #|params|) by (apply nth_error_Some_length in hn; exact hn).
  split.
  - rewrite -(nth_error_rev params m hm). exact hn.
  - rewrite List.rev_nth; [lia|]. rewrite hl. reflexivity.
Qed.

(** ** Typing of a pushed constructor

    The constructor pushed under [tUpI] is typed at [u'], at its own node
    type over the coerced arguments. *)
Lemma construct_push_node_typed {Γ i k mdecl idecl cdecl u u' args pars fields T} :
  declared_constructor Σ (i, k) mdecl idecl cdecl ->
  #|pars| = mdecl.(ind_npars) ->
  typing Σ Γ (tUpI i u u' args (tConstruct i k u (pars ++ fields))) T ->
  typing Σ Γ
    (tConstruct i k u' (ind_up_pars mdecl idecl u u' pars ++ ctor_up_fields i mdecl cdecl u u' pars fields))
    (cstr_node_type i mdecl cdecl u'
       (ind_up_pars mdecl idecl u u' pars ++ ctor_up_fields i mdecl cdecl u u' pars fields)).
Proof.
  intros hdc hl h.
  destruct (PCUICAlphaAdmissible.inversion_tUpI h)
    as (mdecl0 & idecl0 & v & s & hd0 & hv & cu & cu' & hcov & hc & _ & htgt & _).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hdc.p1) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1].
  subst mdecl0 idecl0.
  destruct (PCUICAlphaAdmissible.inversion_tConstruct hc)
    as (mdecl1 & idecl1 & cdecl1 & wfΓ & hdc1 & _ & hp).
  destruct (declared_constructor_inj (declared_constructor_to_gen (wfΣ := wfΣ) hdc) (declared_constructor_to_gen (wfΣ := wfΣ) hdc1)) as [e2 [e3 e4]].
  subst mdecl1 idecl1 cdecl1.
  pose proof hdc.p1 as hd.
  assert (hnlP : context_assumptions mdecl.(ind_params) = #|mdecl.(ind_params)|).
  { pose proof (cov_tel_no_let _ _ _ _ hv) as e. unfold app_context in e.
    rewrite context_assumptions_rev context_assumptions_app length_app in e.
    pose proof (context_assumptions_length_bound mdecl.(ind_params)).
    pose proof (context_assumptions_length_bound idecl.(ind_indices)). lia. }
  assert (hlP : #|pars| = #|mdecl.(ind_params)|).
  { rewrite hl -hnlP. pose proof (on_declared_inductive hd) as [oi _].
    exact (eq_sym (onNpars oi)). }
  set (pars' := ind_up_pars mdecl idecl u u' pars).
  assert (hlP' : #|pars'| = #|mdecl.(ind_params)|).
  { subst pars'. unfold ind_up_pars, ind_up_args. rewrite up_tel_length. exact hlP. }
  (* the parameters at [u] *)
  assert (hpars : ctx_inst (typing Σ) Γ pars (List.rev (subst_instance u mdecl.(ind_params)))).
  { pose proof hp as hp0. unfold cstr_telescope, app_context in hp0.
    rewrite List.rev_app_distr in hp0.
    destruct (ctx_inst_app_inv hp0) as [dom _].
    rewrite context_assumptions_rev context_assumptions_subst_instance hnlP -hlP in dom.
    rewrite List.firstn_app Nat.sub_diag List.firstn_O app_nil_r List.firstn_all in dom.
    exact dom. }
  destruct (cov_pars_typed wfΓ hd hv cu' hlP htgt hpars) as [hp' hch].
  fold pars' in hp', hch.
  assert (hnlr : context_assumptions (List.rev mdecl.(ind_params)) = #|List.rev mdecl.(ind_params)|).
  { rewrite context_assumptions_rev List.length_rev. exact hnlP. }
  assert (hpr : ctx_inst (typing Σ) Γ pars
                  (subst_telescope [] 0 (subst_instance u (List.rev mdecl.(ind_params))))).
  { rewrite subst_telescope_empty -rev_subst_instance. exact hpars. }
  apply (type_Construct _ _ _ _ _ _ _ _ _ wfΓ hdc cu').
  eapply (ctor_walk_retype_cov (own := own_params mdecl idecl) wfΓ hdc hnlP cu cu' hlP hlP').
  - intros m l e.
    destruct (nth_error mdecl.(ind_params) m) as [d|] eqn:hn; cbn in e; [|discriminate e].
    injection e as e.
    destruct (rev_params_nth _ pars m d hlP hn) as [hn' e1].
    destruct (rev_params_nth _ pars' m d hlP' hn) as [_ e2].
    rewrite e1 e2.
    exact (args_chain_sort_nth wfΣ hNorm hInj _ _ _ _ _ _ _ _ hnlr hch hpr hn' e).
  - intros m n0 a0 b0 j l e.
    destruct (nth_error mdecl.(ind_params) m) as [d|] eqn:hn; cbn in e; [|discriminate e].
    injection e as e.
    destruct (rev_params_nth _ pars m d hlP hn) as [hn' e1].
    destruct (rev_params_nth _ pars' m d hlP' hn) as [_ e2].
    rewrite e1 e2.
    exact (args_chain_arity_nth wfΣ hNorm hInj _ _ _ _ _ _ _ _ _ _ _ _ hnlr hch hpr hn' e).
  - intro e. exact (e, hpars).
  - intros y hy. exact (upI_pars_typed hd hv cu cu' hcov hlP hp' hy).
  - exact (ind_cov_ctor hdc hv).
  - exact (ctor_fields_leq hdc hv hcov).
  - exact hp'.
  - exact hp.
Qed.

(** Under the coercions of an index, the variable it erases to is typed
    at a type chain-related to an atom. *)
Lemma upI_base_rel_atom t : forall Γ j T X,
  upI_base t = tRel j -> typing Σ Γ t T -> Chain Σ Γ T X -> atom X = true -> whnf Σ Γ X ->
  ∑ T' X', typing Σ Γ (tRel j) T' × Chain Σ Γ T' X' × (atom X' = true) × whnf Σ Γ X'.
Proof.
  induction t; intros Γ0 j T X e h ch hX wX; cbn in e; try discriminate e.
  - injection e as ->. exists T, X. exact (h, (ch, (hX, wX))).
  - destruct (PCUICAlphaAdmissible.inversion_tUpI h)
      as (md & id & v & s & _ & _ & _ & _ & _ & hb & _).
    exact (IHt _ _ _ _ e hb (chain_nil _ _ _) eq_refl ltac:(apply dn_whnf_ind)).
Qed.

(** A lifted declared type whose erasure is a sort is chain-related to that
    sort. *)
Lemma sort_type_lift ty l : ea ty = tSort l -> forall Γ n u S,
  typing Σ Γ (lift0 n ty@[u]) (tSort S) ->
  ∑ S0, typing Σ Γ (tSort (subst_instance_sort u l)) (tSort S0) ×
        Chain Σ Γ (lift0 n ty@[u]) (tSort (subst_instance_sort u l)).
Proof.
  induction ty; intros e Γ0 n0 u0 S0 h; cbn in e; try discriminate e.
  - injection e as ->. exists S0. cbn in h |- *. exact (h, chain_nil _ _ _).
  - cbn in h |- *. destruct (inversion_tUp h) as [hA [w le]].
    destruct (IHty e _ _ _ _ hA) as [S1 [hs c]].
    exists S1. exact (hs, chain_lower hA w le c).
  - exfalso. cbn in h. exact (upA_not_sorted wfΣ hNorm hInj h).
  - exfalso. cbn in h. exact (upI_not_sorted wfΣ hNorm hInj h).
Qed.

Lemma is_rels_length k n args : is_rels k n args = true -> #|args| = n.
Proof.
  induction args as [|a args ih] in n |- *; destruct n; cbn; intro h;
    try discriminate h; try reflexivity.
  all: destruct a; try discriminate h.
  apply andb_true_iff in h as [_ h]. f_equal. exact (ih _ h).
Qed.

Lemma own_occurrence_shape i mdecl k e : own_occurrence i mdecl k e = true ->
  ∑ c l, (e = tInd i c l) × (#|l| = #|mdecl.(ind_params)|).
Proof.
  destruct e; cbn; try discriminate. intro h.
  apply andb_true_iff in h as [h1 h2]. apply andb_true_iff in h1 as [h0 _].
  apply eqb_eq in h0. subst ind.
  exists ui, args. split; [reflexivity|exact (is_rels_length _ _ _ h2)].
Qed.

(** A type erasing to an inductive node is typed only if some node of that
    inductive with as many arguments is. *)
Lemma ind_type_lift ty J c l : ea ty = tInd J c l -> forall Γ n u S,
  typing Σ Γ (lift0 n ty@[u]) S ->
  ∑ md id w l', declared_inductive Σ J md id ×
    ctx_inst (typing Σ) Γ l' (List.rev (ind_telescope md id w)) × (#|l'| = #|l|).
Proof.
  induction ty; intros e Γ0 n0 u0 S0 h; cbn in e; try discriminate e; cbn in h.
  all: try solve [destruct (inversion_tUp h) as [hA _]; exact (IHty e _ _ _ _ hA)].
  all: try solve [destruct (PCUICAlphaAdmissible.inversion_tUpA h)
      as (na & sA & sB & A & B & s & sT & sU & _ & hf & _); exact (IHty2 e _ _ _ _ hf)].
  all: try solve [destruct (PCUICAlphaAdmissible.inversion_tUpI h)
      as (md & id & v & s & _ & _ & _ & _ & _ & ht & _); exact (IHty e _ _ _ _ ht)].
  injection e as -> -> el. subst l.
  destruct (PCUICAlphaAdmissible.inversion_tInd h) as (md & id & _ & hd & _ & hc).
  do 4 eexists. split; [exact hd|split; [exact hc|]]. now rewrite !length_map.
Qed.

(** The phase 1 shape of the indices of a covariant block, together with
    the fact that an index erasing to a field never points at a sort field. *)
Lemma cstr_indices_shape_cov {Γ i k mdecl idecl cdecl u v} :
  wf_local Σ Γ -> declared_constructor Σ (i, k) mdecl idecl cdecl ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  ind_cov i mdecl idecl = Some v ->
  forall q t, nth_error cdecl.(cstr_indices) q = Some t ->
  ((upI_base t = ea t) ×
  ((is_upI t = false) +
   (∑ d J c, (nth_error (List.rev idecl.(ind_indices)) q = Some d) ×
      (ea d.(decl_type) = tInd J c []) × (closedu_instance 0 c = true)))) ×
  (forall j d, ea t = tRel j -> nth_error cdecl.(cstr_args) j = Some d ->
     (forall l, ea d.(decl_type) = tSort l -> False) ×
     (forall k0, own_occurrence i mdecl k0 (ea d.(decl_type)) = false)).
Proof.
  intros wfΓ hdc cu hm.
  unfold ind_cov, ind_cov_movable in hm. destruct (eta_record idecl); [discriminate hm|].
  destruct (isCoFinite _); [discriminate hm|].
  destruct (ind_projs idecl); [|discriminate hm].
  destruct (movable_tel _ _ && _ && forallb _ _) eqn:hb; [|discriminate hm].
  clear hm. rename hb into hm.
  apply andb_prop in hm as [hm hctors]. apply andb_prop in hm as [htel hoth].
  assert (hnl := er_tel_assumptions _ _ htel).
  rewrite context_assumptions_rev context_assumptions_app List.length_rev length_app in hnl.
  pose proof (context_assumptions_length_bound mdecl.(ind_params)) as bp.
  pose proof (context_assumptions_length_bound idecl.(ind_indices)) as bi.
  assert (hnp : context_assumptions mdecl.(ind_params) = #|mdecl.(ind_params)|) by lia.
  assert (hni : context_assumptions idecl.(ind_indices) = #|idecl.(ind_indices)|) by lia.
  clear hnl bp bi.
  pose proof (forallb_nth_error _ _ k hctors) as hcm.
  destruct hdc as [hdi hnth]. cbn in hnth. rewrite hnth in hcm. cbn in hcm.
  pose proof (conj hdi hnth : declared_constructor Σ (i, k) mdecl idecl cdecl) as hdc.
  apply andb_prop in hcm as [_ hio].
  pose proof (conv_boundary_cstr_conclusion wfΓ hdc cu) as hc.
  set (G := Γ ,,, cstr_telescope i mdecl cdecl u) in *.
  destruct i as [kn n]. unfold cstr_concl in hc.
  cbn -[subst_instance_instance abstract_ind_instance] in hc.
  destruct (PCUICAlphaAdmissible.inversion_tInd hc) as (md' & id' & _ & hd' & cu' & hci).
  destruct (declared_inductive_inj
              (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd')
              (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hdi)) as [e1 e2].
  subst md' id'.
  pose proof (PCUICUnivSubstitutionConv.subst_instance_id_mdecl Σ u mdecl cu) as hui.
  change (subst_instance_instance u (abstract_ind_instance mdecl) = u) in hui.
  rewrite hui in hci.
  pose proof (ctx_inst_length hci) as hlen.
  rewrite context_assumptions_rev in hlen. unfold ind_telescope in hlen.
  rewrite context_assumptions_subst_instance context_assumptions_app length_map length_app
    to_extended_list_k_length in hlen.
  unfold ind_telescope in hci. rewrite rev_subst_instance in hci.
  rewrite -(subst_telescope_empty 0
    (subst_instance u (List.rev (ind_params mdecl ,,, ind_indices idecl)))) in hci.
  assert (etel : List.rev (ind_params mdecl ,,, ind_indices idecl)
                 = List.rev (ind_params mdecl) ++ List.rev (ind_indices idecl)).
  { unfold app_context. now rewrite rev_app_distr. }
  rewrite forallb_rev in hoth || idtac.
  assert (hothr : forallb (fun d => other_entry (decl_type d)) (List.rev (ind_indices idecl)) = true).
  { rewrite forallb_rev. exact hoth. }
  intros q t0 hq.
  pose proof (nth_error_Some_length hq) as hql.
  destruct (nth_error (List.rev (ind_indices idecl)) q) as [d|] eqn:hd.
  2:{ apply nth_error_None in hd. rewrite List.length_rev in hd. lia. }
  pose proof (forallb_nth_error _ _ q hothr) as ho. rewrite hd in ho. cbn in ho.
  assert (hmtel : nth_error (List.rev (ind_params mdecl ,,, ind_indices idecl)) (#|ind_params mdecl| + q)
                  = Some d).
  { rewrite etel nth_error_app_ge; [rewrite List.length_rev; lia|].
    rewrite List.length_rev. replace (#|ind_params mdecl| + q - #|ind_params mdecl|) with q by lia.
    exact hd. }
  assert (hargq : nth_error (map (subst_instance u)
                    (to_extended_list_k (ind_params mdecl) #|cstr_args cdecl| ++ cstr_indices cdecl))
                    (#|ind_params mdecl| + q) = Some t0@[u]).
  { rewrite nth_error_map nth_error_app_ge; [rewrite to_extended_list_k_length; lia|].
    rewrite to_extended_list_k_length.
    replace (#|ind_params mdecl| + q - context_assumptions (ind_params mdecl)) with q by lia.
    rewrite hq. reflexivity. }
  assert (hargs : forall m0 d0 a0 l0,
            nth_error (List.rev (ind_params mdecl ,,, ind_indices idecl)) m0 = Some d0 ->
            nth_error (map (subst_instance u)
              (to_extended_list_k (ind_params mdecl) #|cstr_args cdecl| ++ cstr_indices cdecl)) m0
              = Some a0 ->
            ea (decl_type d0) = tSort l0 -> (∑ n, a0 = tRel n) × whnf Σ G a0).
  { intros m0 d0 a0 l0 hm0 ha0 e0.
      destruct (Nat.ltb m0 #|ind_params mdecl|) eqn:hlt0;
        [apply Nat.ltb_lt in hlt0; rename hlt0 into hlt
        |apply Nat.ltb_ge in hlt0; rename hlt0 into hge].
      2:{ exfalso. rewrite etel nth_error_app_ge in hm0; [rewrite List.length_rev; lia|].
          pose proof (forallb_nth_error _ _ (m0 - #|List.rev (ind_params mdecl)|) hothr) as ho0.
          rewrite hm0 in ho0. cbn in ho0. unfold other_entry in ho0. rewrite e0 in ho0.
          discriminate ho0. }
      rewrite nth_error_map nth_error_app_lt in ha0; [rewrite to_extended_list_k_length; lia|].
      destruct (nth_error (to_extended_list_k (ind_params mdecl) #|cstr_args cdecl|) m0)
        as [x|] eqn:hx; [|discriminate ha0].
      cbn in ha0. noconf ha0.
      pose proof (proj1 (Forall_forall _ _)
                    (to_extended_list_k_spec (ind_params mdecl) #|cstr_args cdecl|)
                    x (nth_error_In _ _ hx)) as hspec.
      destruct x; try solve [exfalso; destruct hspec as [n1 [en _]]; discriminate en].
      assert (hb : #|cstr_args cdecl| <= n0 /\ n0 < #|cstr_args cdecl| + #|ind_params mdecl|).
      { destruct hspec as [n1 [en hb]]. noconf en. exact hb. }
      split; [eexists; reflexivity|].
      change ((tRel n0)@[u]) with (tRel n0).
      apply dn_whnf_ne. apply dn_whne_rel.
      unfold G, cstr_telescope, app_context.
      rewrite nth_error_app_lt; [len; lia|].
      rewrite nth_error_app_ge; [len; lia|].
      unfold subst_instance, subst_instance_context, map_context_su.
      rewrite nth_error_map.
      match goal with |- context [nth_error (ind_params mdecl) ?nn] =>
        destruct (nth_error (ind_params mdecl) nn) as [d2|] eqn:hd2 end.
      - pose proof (no_let_nth _ hnp _ _ hd2) as eb.
        destruct d2 as [? [?|] ? ?]; [discriminate eb|reflexivity].
      - apply nth_error_None in hd2. revert hd2. len. }
  destruct (walk_atoms (G := G) (u := u) wfΣ hNorm hInj _ [] [] _ htel
              ltac:(intros [|j] lA hj; discriminate hj) hargs hci _ _ _ hmtel hargq ho)
    as (T & X & ht & ch & hat & hw & hsh).
  split.
  2:{ intros j d0 hj hd0.
    pose proof ht as ht0. rewrite -(subst_empty 0 t0@[u]) in ht0.
    pose proof (atom_var_literal wfΣ hNorm hInj t0 G [] 0 u j T X hj ht0 ch hat hw) as hb.
    pose proof (upI_base_subst_rel t0 [] 0 u j hb) as hb'.
    rewrite !subst_empty in hb'.
    destruct (upI_base_rel_atom _ _ _ _ _ hb' ht ch hat hw) as (T' & X' & hr & ch' & hat' & hw').
    pose proof (typing_wf_local hr) as wfG.
    assert (hn : ∑ d1, (nth_error G j = Some d1) × (decl_type d1 = (decl_type d0)@[u])).
    { pose proof (nth_error_Some_length hd0) as hlt.
      unfold G, cstr_telescope, app_context.
      rewrite nth_error_app_lt; [len; lia|].
      rewrite nth_error_app_lt; [len; lia|].
      unfold subst_instance, subst_instance_context, map_context_su.
      rewrite nth_error_map hd0. cbn. eexists; split; [reflexivity|reflexivity]. }
    destruct hn as [d1 [hn ed1]].
    pose proof (type_Rel _ _ _ _ wfG hn) as hR. rewrite ed1 in hR.
    destruct (annotated_typing_boundary hR) as [S0 hS].
    split.
    - intros l0 hl0.
      destruct (sort_type_lift _ _ hl0 _ _ _ _ hS) as [S1 [hs c1]].
      exact (chain_former_atom_absurd wfΣ hNorm hInj (W := tSort _) I hs hat' hw'
        (chain_trans (chain_sym c1) (chain_trans (typing_unique wfΣ _ _ _ _ hR hr) ch'))).
    - intro k0.
      destruct (own_occurrence _ mdecl k0 (ea (decl_type d0))) eqn:eo; [exfalso|reflexivity].
      destruct (own_occurrence_shape _ _ _ _ eo) as (c0 & l1 & eT & el1).
      destruct (ind_type_lift _ _ _ _ eT _ _ _ _ hS) as (md2 & id2 & w & l' & hd2 & hc' & el').
      destruct (declared_inductive_inj
                  (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd2)
                  (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hdi)) as [e1 e2].
      subst md2 id2.
      pose proof (ctx_inst_length hc') as hl2.
      rewrite context_assumptions_rev in hl2. unfold ind_telescope in hl2.
      rewrite context_assumptions_subst_instance context_assumptions_app in hl2.
      pose proof (nth_error_Some_length hq) as hql2.
      lia. }
  split.
  { pose proof (forallb_nth_error _ _ q hio) as hok. rewrite hq in hok. cbn in hok.
    unfold index_ok in hok.
    destruct (first_order #|cstr_args cdecl| (ea t0)) eqn:hfo.
    - eapply (upI_base_instance_fix t0 u); [|exact hfo].
      apply (upI_base_at_atom wfΣ hNorm hInj _ _ _ _ #|cstr_args cdecl| ht ch hat hw).
      rewrite erase_subst_instance (first_order_subst_instance u _ _ hfo). exact hfo.
    - cbn in hok. destruct (ea t0) eqn:E; try discriminate hok.
      rewrite -(subst_empty 0 t0@[u]) in ht.
      exact (atom_var_literal wfΣ hNorm hInj t0 G [] 0 u _ T X E ht ch hat hw). }
  destruct hsh as [(J & c & eJ & hcl)|(nX & ->)].
  - right. exists d, J, c. repeat split; assumption.
  - left. destruct t0; try reflexivity. exfalso. cbn in ht.
    destruct (PCUICAlphaAdmissible.inversion_tUpI ht)
      as (md & id & v0 & s & _ & _ & _ & _ & _ & _ & _ & hT & hU).
    exact (chain_ind_rel_absurd wfΣ hNorm hInj hT hw (chain_trans (typing_unique wfΣ _ _ _ _ hU ht) ch)).
Qed.

Lemma first_order_subst_eq_cov e (fs fs' ps ps' : list term) u u' :
  #|fs'| = #|fs| -> (forall j, e = tRel j -> nth_error fs j = nth_error fs' j) ->
  first_order #|fs| e = true -> subst0 (fs ++ ps) e@[u] = subst0 (fs' ++ ps') e@[u'].
Proof.
  intros hl hj h.
  rewrite (first_order_subst_instance u _ _ h) (first_order_subst_instance u' _ _ h).
  destruct e; try discriminate h; cbn in h.
  - apply Nat.ltb_lt in h. specialize (hj n eq_refl).
    rewrite (subst0_rel_nth (fs ++ ps) n (nth n fs (tRel 0))).
    { rewrite nth_error_app_lt; [exact h|]. apply nth_error_nth'. exact h. }
    rewrite (subst0_rel_nth (fs' ++ ps') n (nth n fs (tRel 0))).
    { rewrite nth_error_app_lt; [lia|]. rewrite -hj. apply nth_error_nth'. exact h. }
    reflexivity.
  - destruct args; [reflexivity|discriminate h].
  - destruct args; [reflexivity|discriminate h].
Qed.

(** One index of the constructor's conclusion, read at the two nodes, the
    fields of the second node agreeing with the first at the variable the
    index erases to. *)
Lemma index_agree_cov {Γ mdecl u u'} {ps ps' fs fs' : list term} {t q T} :
  #|ps| = #|mdecl.(ind_params)| -> #|ps'| = #|mdecl.(ind_params)| ->
  #|fs'| = #|fs| -> (forall j, ea t = tRel j -> nth_error fs j = nth_error fs' j) ->
  (forall m d, nth_error mdecl.(ind_params) m = Some d ->
     other_entry d.(decl_type) = true ->
     rconv (Σ := Σ) Γ (nth m ps (tRel 0)) (nth m ps' (tRel 0))) ->
  upI_base t = ea t ->
  ((is_upI t = false) +
   ∑ J c, typing Σ Γ (subst0 (fs ++ ps) t@[u]) (tInd J c []) ×
          typing Σ Γ (subst0 (fs' ++ ps') t@[u']) (tInd J c [])) ->
  index_ok mdecl #|fs| t = true ->
  rconv (Σ := Σ) Γ (subst0 (fs ++ ps) t@[u]) q ->
  typing Σ Γ (subst0 (fs ++ ps) t@[u]) T ->
  rconv (Σ := Σ) Γ q (subst0 (fs' ++ ps') t@[u']).
Proof.
  intros hl hl' hfl hj hpar hbase hsh hok hq hT.
  destruct hsh as [nu|(J & c & h1 & h2)].
  2:{ refine (rconv_trans wfΣ (rconv_sym wfΣ hq hT) (fun A hA => conversion_retype wfΣ _ hA)).
    pose proof (upI_over_subst (upI_over_base t) (fs ++ ps) 0 u) as o1.
    pose proof (upI_over_subst (upI_over_base t) (fs' ++ ps') 0 u') as o2.
    rewrite hbase in o1, o2.
    refine (tower_agree_over wfΣ hNorm hInj o1 o2 h1 h2 _).
    unfold index_ok in hok.
    destruct (first_order #|fs| (ea t)) eqn:hfo; cbn [orb] in hok.
    - rewrite -(first_order_subst_eq_cov (ea t) fs fs' ps ps' u u' hfl hj hfo).
      intros A0 hA0. exact (conv_Refl typing Σ Γ _ _ hA0).
    - destruct (ea t) eqn:E; try discriminate hok.
      apply andb_true_iff in hok as [hle hd]. apply Nat.leb_le in hle.
      destruct (nth_error (ind_params mdecl) (n - #|fs|)) as [d|] eqn:ed; [|discriminate].
      pose proof (hpar _ _ ed hd) as c0.
      pose proof (nth_error_Some_length ed) as hlt.
      change ((tRel n)@[u']) with (tRel n). change ((tRel n)@[u]) with (tRel n).
      rewrite (subst0_rel_nth (fs' ++ ps') n (nth (n - #|fs|) ps' (tRel 0))).
      { rewrite nth_error_app_ge; [lia|]. rewrite hfl. apply nth_error_nth'. lia. }
      rewrite (subst0_rel_nth (fs ++ ps) n (nth (n - #|fs|) ps (tRel 0))).
      { rewrite nth_error_app_ge; [lia|]. apply nth_error_nth'. lia. }
      exact c0. }
  assert (elit : ea t = t) by (rewrite -hbase; exact (upI_base_not_upI t nu)).
  unfold index_ok in hok. rewrite elit in hok. rewrite elit in hj.
  destruct (first_order #|fs| t) eqn:hfo; cbn [orb] in hok.
  - rewrite -(first_order_subst_eq_cov t fs fs' ps ps' u u' hfl hj hfo). exact (rconv_sym wfΣ hq hT).
  - destruct t; try discriminate hok.
    apply andb_true_iff in hok as [hle hd]. apply Nat.leb_le in hle.
    destruct (nth_error (ind_params mdecl) (n - #|fs|)) as [d|] eqn:ed; [|discriminate].
    pose proof (hpar _ _ ed hd) as c.
    pose proof (nth_error_Some_length ed) as hlt.
    change ((tRel n)@[u']) with (tRel n).
    change ((tRel n)@[u]) with (tRel n) in hq, hT.
    rewrite (subst0_rel_nth (fs' ++ ps') n (nth (n - #|fs|) ps' (tRel 0))).
    { rewrite nth_error_app_ge; [lia|]. rewrite hfl. apply nth_error_nth'. lia. }
    rewrite (subst0_rel_nth (fs ++ ps) n (nth (n - #|fs|) ps (tRel 0))) in hq, hT.
    { rewrite nth_error_app_ge; [lia|]. apply nth_error_nth'. lia. }
    exact (rconv_trans wfΣ (rconv_sym wfΣ hq hT) c).
Qed.

Lemma indices_agree_cov {Γ mdecl u u'} {ps ps' fs fs' : list term} :
  #|ps| = #|mdecl.(ind_params)| -> #|ps'| = #|mdecl.(ind_params)| -> #|fs'| = #|fs| ->
  (forall m d, nth_error mdecl.(ind_params) m = Some d ->
     other_entry d.(decl_type) = true ->
     rconv (Σ := Σ) Γ (nth m ps (tRel 0)) (nth m ps' (tRel 0))) ->
  forall cidx pidx,
  All (fun t => (forall j, ea t = tRel j -> nth_error fs j = nth_error fs' j) ×
     (upI_base t = ea t) ×
     ((is_upI t = false) +
      ∑ J c, typing Σ Γ (subst0 (fs ++ ps) t@[u]) (tInd J c []) ×
             typing Σ Γ (subst0 (fs' ++ ps') t@[u']) (tInd J c []))) cidx ->
  forallb (index_ok mdecl #|fs|) cidx = true ->
  All2 (rconv (Σ := Σ) Γ) (map (fun t => subst0 (fs ++ ps) t@[u]) cidx) pidx ->
  All (fun a => ∑ T, typing Σ Γ a T) (map (fun t => subst0 (fs ++ ps) t@[u]) cidx) ->
  All2 (rconv (Σ := Σ) Γ) pidx (map (fun t => subst0 (fs' ++ ps') t@[u']) cidx).
Proof.
  intros hl hl' hfl hpar.
  induction cidx as [|t cidx ih]; intros pidx hlit hok h2 hty; cbn in *.
  - depelim h2. constructor.
  - apply andb_true_iff in hok as [ht hok]. depelim h2. depelim hty. depelim hlit.
    destruct s as [T hT]. destruct p as [hj [hb hs]].
    constructor; [exact (index_agree_cov hl hl' hfl hj hpar hb hs ht r hT)|exact (ih _ hlit hok h2 hty)].
Qed.

Lemma up_entry_other ty u u' Tu a : other_entry ty = true -> up_entry ty@[u] ty@[u'] Tu a = a.
Proof.
  unfold other_entry, up_entry. rewrite !erase_subst_instance. intro h.
  destruct (ea ty); cbn; try reflexivity; try discriminate h.
  all: destruct t1; cbn; try reflexivity; destruct t2; cbn; try reflexivity; discriminate h.
Qed.

Lemma up_tel_other (tel : context) u u' : forall pre args,
  forallb (fun d => other_entry d.(decl_type)) tel = true ->
  up_tel (subst_instance u tel) (subst_instance u' tel) pre args = args.
Proof.
  induction tel as [|d tel ih]; intros pre args h; destruct args as [|a args]; cbn; try reflexivity.
  apply andb_true_iff in h as [h1 h2].
  change (decl_type (map_decl (subst_instance u) d)) with (decl_type d)@[u].
  change (decl_type (map_decl (subst_instance u') d)) with (decl_type d)@[u'].
  rewrite (up_entry_other _ _ _ _ _ h1) ih; [exact h2|reflexivity].
Qed.

Lemma up_tel_app (A A' B B' : context) : forall pre P Q,
  #|A| = #|A'| -> #|P| = #|A| ->
  up_tel (A ++ B) (A' ++ B') pre (P ++ Q) = up_tel A A' pre P ++ up_tel B B' (List.rev P ++ pre) Q.
Proof.
  induction A as [|d A ih] in A' |- *; intros pre P Q hl hP.
  - destruct A'; [|discriminate hl]. destruct P; [|discriminate hP]. reflexivity.
  - destruct A' as [|d' A']; [discriminate hl|]. destruct P as [|a P]; [discriminate hP|].
    cbn -[up_entry]. f_equal. rewrite (ih A' (a :: pre) P Q); [cbn in hl; lia|cbn in hP; lia|].
    cbn. rewrite -app_assoc. reflexivity.
Qed.

Lemma up_args_conv {Γ i mdecl idecl v u u' A B} :
  wf_local Σ Γ -> declared_inductive Σ i mdecl idecl -> ind_cov i mdecl idecl = Some v ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  consistent_instance_ext Σ mdecl.(ind_universes) u' ->
  cmp_universe_instance (eq_universe Σ) u u -> cmp_universe_instance (eq_universe Σ) u' u' ->
  ctx_inst (typing Σ) Γ A (List.rev (ind_telescope mdecl idecl u)) ->
  conv_ctx_inst (fun Γ t u A => convSpec0 typing Σ Γ t u A) Γ A B
    (List.rev (ind_telescope mdecl idecl u)) ->
  ctx_inst (typing Σ) Γ (ind_up_args mdecl idecl u u' A) (List.rev (ind_telescope mdecl idecl u')) ->
  ctx_inst (typing Σ) Γ (ind_up_args mdecl idecl u u' B) (List.rev (ind_telescope mdecl idecl u')) ->
  conv_ctx_inst (fun Γ t u A => convSpec0 typing Σ Γ t u A) Γ
    (ind_up_args mdecl idecl u u' A) (ind_up_args mdecl idecl u u' B)
    (List.rev (ind_telescope mdecl idecl u')).
Proof.
  intros wfΓ hd hv cu cu' eu eu' hcl cargs hA hA'.
  pose proof (look := conv_boundary_ind_lookup hd).
  pose proof (hwΘ := conv_boundary_ind_telescope_decl hd).
  unfold ind_up_args, ind_telescope in *.
  rewrite !rev_subst_instance in hcl, cargs, hA, hA' |- *.
  pose proof (h := PCUICAlphaCase.alpha_up_tel_aux (wfΣ := wfΣ) (c := inductive_mind i)
                (decl := InductiveDecl mdecl) look cu cu cu' cu' eu eu' wfΓ
                (List.rev (ind_params mdecl ,,, ind_indices idecl))
                (PCUICAlphaCase.ind_cov_no_lets hv) [] [] [] [] [] A B).
  rewrite !subst_telescope_empty List.rev_involutive in h.
  cbn in h. rewrite !app_context_nil_l in h.
  exact (h hwΘ (PCUICSubstCongr.conv_subslet2_nil Γ) (PCUICSubstCongr.conv_subslet2_nil Γ) hcl cargs hA hA').
Qed.


(** An arity lift between equal sorts is the identity: by eta, the lifted
    family applied to the bound variable is a lift between equal sorts
    ([conv_upA_beta], then [conv_up_refl]). *)
Lemma upA_refl_conv {Γ na sA sB A k K g X} :
  Σ ;;; Γ |- tUpA (tProd na sA sB A (tSort k)) K g : X ->
  eq_sort Σ k K ->
  convSpec0 typing Σ Γ (tUpA (tProd na sA sB A (tSort k)) K g) g (tProd na sA sB A (tSort k)).
Proof.
  intros hx ek.
  destruct (PCUICAlphaAdmissible.inversion_tUpA hx)
    as (na1 & sA1 & sB1 & A1 & B1 & s1 & sT & sU & e & hg & hT & hc & ws & le & hU).
  injection e as <- <- <- <- <-. cbn in hc. injection hc as <-.
  pose proof (h2 := type_UpA _ _ _ _ _ _ _ _ _ _ _ _ hg hT eq_refl
                      (PCUICTyping.typing_tUpA_relevant hx) ws le hU).
  cbn [PCUICAst.arity_up PCUICAst.arity_up_sort] in h2, hU.
  destruct (PCUICAlphaAdmissible.inversion_tProd hT) as [hjA hB].
  pose proof (wfΓ1 := typing_wf_local hB).
  pose proof (wk := typing_sort_wf wfΣ hB).
  pose proof (hS := type_Sort Σ _ k wfΓ1 wk).
  pose proof (esB := sort_of_type_compare wfΣ hNorm hInj hS hB).
  assert (esB' : eq_sort Σ sB (Sort.super K)).
  { etransitivity; [symmetry; exact esB|exact (compare_sort_super' ek)]. }
  pose proof (wD := typing_wf_sort wfΣ (vass_s_sorted hjA)).
  assert (cK : convSpec0 typing Σ (Γ ,, vass na sA A) (tSort k) (tSort K) (tSort sB)).
  { eapply PCUICAlphaAdmissible.conv_retarget; [|exact hB].
    exact (conv_Sort typing Σ _ _ _ wfΓ1 wk ws ek). }
  pose proof (cP := conv_Prod typing Σ Γ na na A A (tSort k) (tSort K) sA sA sB (Sort.super K)
                eq_refl (eq_sort_refl sA) wD esB' (wf_sort_super' ws) hjA
                (conv_Refl typing Σ Γ _ _ (vass_s_sorted hjA)) cK).
  pose proof (cP' := PCUICAlphaAdmissible.conv_retarget cP hT).
  pose proof (hy := type_Conv _ _ _ _ _ _ h2 hT (conv_Sym typing Σ Γ _ _ _ cP')).
  eapply conv_η_fun; [exact hjA|exact hB|exact hy|exact hg|].
  pose proof (hRel := type_Rel Σ _ 0 (vass na sA A) wfΓ1 eq_refl). cbn in hRel.
  pose proof (hcl1 := typing_closed_context hRel).
  pose proof (wy := weakening Σ Γ [vass na sA A] _ _ wfΣ wfΓ1 hy). cbn in wy.
  pose proof (wg := weakening Σ Γ [vass na sA A] _ _ wfΣ wfΓ1 hg). cbn in wg.
  pose proof (sJ := weakening_typing (wfΣ := wfΣ) (Γ := Γ) (Γ' := [vass na sA A])
                      (Γ'' := [vass na sA A]) wfΓ1 hB). cbn in sJ.
  pose proof (jL := (All_local_env_tip (typing_wf_local sJ)).2).
  pose proof (hY := type_App _ _ _ _ _ _ _ _ _ jL sJ wg hRel). cbn in hY.
  pose proof (hup := type_Up _ _ _ _ _ hY ws le).
  pose proof (hr := type_Conv _ _ _ _ _ _ hup hS
                      (conv_Sort typing Σ _ _ _ wfΓ1 ws wk ltac:(symmetry; exact ek))).
  pose proof (b1 := conv_upA_beta typing Σ _ na sA sB _ (tSort k) na sA sB _ (tSort k) k K
                      _ (tRel 0) jL sJ hRel eq_refl wy hr).
  cbn in b1 |- *.
  pose proof (u1 := PCUICAlphaAdmissible.conv_retarget (conv_up_refl typing Σ _ _ _ _ hY ws ek) hr).
  eapply conv_Trans; [exact hcl1|exact b1|exact u1].
Qed.

(** One entry of the walk between equal instances is convertible to the
    argument it coerces. *)
Lemma up_entry_refl_conv {Γ u u' ty ss a X} :
  cmp_universe_instance (eq_universe Σ) u u' ->
  Σ ;;; Γ |- up_entry ty@[u] ty@[u'] (subst0 ss (arity_ann ty@[u])) a : X ->
  convSpec0 typing Σ Γ (up_entry ty@[u] ty@[u'] (subst0 ss (arity_ann ty@[u])) a) a X.
Proof.
  intros hcmp hx.
  rw !PCUICAlphaCase.up_entry_inst in hx |- *.
  destruct (ea ty) eqn:E.
  all: try solve [exact (conv_Refl typing Σ Γ _ _ hx)].
  - (* a sort entry *)
    destruct (inversion_tUp hx) as (hA & ws' & le).
    eapply PCUICAlphaAdmissible.conv_retarget; [|exact hx].
    exact (conv_up_refl typing Σ Γ _ _ _ hA ws' ltac:(now eapply (PCUICUnivSubstitutionConv.eq_sort_SubstUnivPreserving _))).
  - (* an arity entry *)
    match goal with |- context [match ?D with _ => _ end] => destruct D end.
    all: try solve [exact (conv_Refl typing Σ Γ _ _ hx)].
    match goal with |- context [match ?B with _ => _ end] => destruct B end.
    all: try solve [exact (conv_Refl typing Σ Γ _ _ hx)].
    rewrite -PCUICUnivSubstitutionConv.subst_instance_arity_ann in hx |- *.
    destruct (arity_ann_ea _ _ _ _ _ _ E) as [(zna & zsA & zsB & zA & (_ & eann & _ & _))|[eann hnp]].
    2:{ exfalso. rewrite eann in hx.
        destruct (PCUICAlphaAdmissible.inversion_tUpA hx)
          as (xna & xsA & xsB & xA & xB & xs & xsT & xsU & eT & _).
        exact (hnp _ _ _ _ _ _ _ _ eT). }
    rewrite eann in hx |- *.
    match type of eann with _ = tProd ?n ?a0 ?b0 ?A0 (tSort ?l0) =>
      change (subst0 ss (tProd n a0 b0 A0 (tSort l0))@[u])
        with (tProd n (subst_instance_sort u a0) (subst_instance_sort u b0)
                (subst0 ss A0@[u]) (tSort (subst_instance_sort u l0))) in *
    end.
    eapply PCUICAlphaAdmissible.conv_retarget; [|exact hx].
    exact (upA_refl_conv hx ltac:(now eapply (PCUICUnivSubstitutionConv.eq_sort_SubstUnivPreserving _))).
Qed.

(** The walk between equal instances: each coerced argument is convertible
    to the argument it coerces. *)
Lemma up_tel_refl_conv {Γ u u'} (hcmp : cmp_universe_instance (eq_universe Σ) u u') (tel : context) :
  All (fun d => decl_body d = None) tel ->
  forall (s sA args : list term),
    ctx_inst (typing Σ) Γ args (subst_telescope s 0 tel@[u]) ->
    ctx_inst (typing Σ) Γ (up_tel tel@[u] tel@[u'] s args) (subst_telescope sA 0 tel@[u']) ->
    conv_ctx_inst (fun Γ t u A => convSpec0 typing Σ Γ t u A) Γ
      (up_tel tel@[u] tel@[u'] s args) args (subst_telescope sA 0 tel@[u']).
Proof.
  induction tel as [|d tel0 ih]; intros hnl s sA args hl hA.
  - cbn in hl |- *. depelim hl. cbn. constructor.
  - depelim hnl.
    destruct d as [na [b|] ty sd]; cbn in e; [discriminate|].
    rw !subst_instance_context_cons in hl hA |- *.
    rw !subst_telescope_cons in hl.
    depelim hl.
    cbn [up_tel decl_type subst_instance subst_instance_decl map_decl] in hA |- *.
    rw !subst_telescope_cons in hA |- *.
    depelim hA.
    cbn in t0, t1 |- *.
    set (x := up_entry ty@[u] ty@[u'] (subst0 s (arity_ann ty@[u])) i) in *.
    pose proof (cx := up_entry_refl_conv (ss := s) (a := i) hcmp t1).
    rw -(subst_app_telescope [i] s 0 tel0@[u]) in hl.
    rw -(subst_app_telescope [x] sA 0 tel0@[u']) in hA.
    constructor; [exact cx|].
    rw -(subst_app_telescope [x] sA 0 tel0@[u']).
    exact (ih hnl _ _ _ hl hA).
Qed.

Lemma ind_up_args_refl_conv {Γ i mdecl idecl v u u' A} :
  ind_cov i mdecl idecl = Some v ->
  cmp_universe_instance (eq_universe Σ) u u' ->
  ctx_inst (typing Σ) Γ A (List.rev (ind_telescope mdecl idecl u)) ->
  ctx_inst (typing Σ) Γ (ind_up_args mdecl idecl u u' A) (List.rev (ind_telescope mdecl idecl u')) ->
  conv_ctx_inst (fun Γ t u A => convSpec0 typing Σ Γ t u A) Γ
    (ind_up_args mdecl idecl u u' A) A (List.rev (ind_telescope mdecl idecl u')).
Proof.
  intros hv hcmp hl hA.
  unfold ind_up_args, ind_telescope in *.
  rewrite !rev_subst_instance in hl hA |- *.
  pose proof (h := up_tel_refl_conv (Γ := Γ) hcmp
                (List.rev (ind_params mdecl ,,, ind_indices idecl))
                (PCUICAlphaCase.ind_cov_no_lets hv) [] [] A).
  rewrite !subst_telescope_empty in h.
  exact (h hl hA).
Qed.

(** A coercion between equal instances is the identity on typing. *)
Lemma upI_refl_typed_eq {Γ i u u' args t T} :
  cmp_universe_instance (eq_universe Σ) u u' ->
  typing Σ Γ (tUpI i u u' args t) T -> typing Σ Γ t T.
Proof.
  intros eu h.
  destruct (PCUICAlphaAdmissible.inversion_tUpI h)
    as (md & id & vc & s & hd & hc & cu & cu' & hcov & ht & hargs & htgt & hU).
  pose proof (wfΓ := typing_wf_local ht).
  destruct (PCUICAlphaAdmissible.inversion_tInd htgt) as (md2 & id2 & _ & hd2 & _ & hA').
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd2)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)) as [e0 e1].
  subst md2 id2.
  pose proof (cc := ind_up_args_refl_conv hc eu hargs hA').
  assert (eu' : cmp_universe_instance (eq_universe Σ) u' u) by (symmetry; exact eu).
  pose proof (cI := conv_Ind _ _ _ _ _ _ _ _ _ _ wfΓ hd cu' cu eu' cc).
  exact (chain_retype wfΣ (chain_trans (chain_sym (chain_of_conv cI)) (typing_unique wfΣ _ _ _ _ hU h)) ht).
Qed.


Lemma cov_fields_no_let own i mdecl (tel : context) : forall k,
  cov_fields_ok own i mdecl k tel = true -> context_assumptions tel = #|tel|.
Proof.
  induction tel as [|[na [b|] ty sd] tel ih]; intros k h; cbn in h |- *;
    [reflexivity|discriminate h|].
  apply andb_true_iff in h as [_ h]. now rewrite (ih _ h).
Qed.

Lemma cov_facts {i k mdecl idecl cdecl v} :
  declared_constructor Σ (i, k) mdecl idecl cdecl -> ind_cov i mdecl idecl = Some v ->
  (forallb (fun d => other_entry d.(decl_type)) idecl.(ind_indices) = true) ×
  (forallb (index_ok mdecl #|cdecl.(cstr_args)|) cdecl.(cstr_indices) = true) ×
  (context_assumptions cdecl.(cstr_args) = #|cdecl.(cstr_args)|).
Proof.
  intros [hd hn] hv. unfold ind_cov, ind_cov_movable in hv.
  destruct (eta_record idecl); [discriminate|].
  destruct (isCoFinite _); [discriminate|].
  destruct (ind_projs idecl); [|discriminate].
  destruct (_ && _ && forallb _ _) eqn:hb; [|discriminate].
  apply andb_true_iff in hb as [hb hc]. apply andb_true_iff in hb as [_ ho].
  pose proof (proj1 (forallb_forall _ _) hc cdecl (nth_error_In _ _ hn)) as hc1.
  unfold ctor_cov in hc1. apply andb_true_iff in hc1 as [hf hi].
  split; [exact ho|split; [exact hi|]].
  pose proof (cov_fields_no_let _ _ _ _ _ hf) as e.
  rewrite context_assumptions_rev List.length_rev in e. exact e.
Qed.

Lemma up_tel_nth_other (tel : context) u u' : forall pre P n d,
  nth_error tel n = Some d -> other_entry d.(decl_type) = true ->
  nth n (up_tel (subst_instance u tel) (subst_instance u' tel) pre P) (tRel 0) = nth n P (tRel 0).
Proof.
  induction tel as [|d0 tel ih]; intros pre P n d hn ho; [destruct n; discriminate hn|].
  destruct P as [|a P]; [reflexivity|].
  destruct n as [|n]; cbn -[up_entry].
  - injection hn as ->.
    change (decl_type (map_decl (subst_instance u) d)) with (decl_type d)@[u].
    change (decl_type (map_decl (subst_instance u') d)) with (decl_type d)@[u'].
    exact (up_entry_other _ _ _ _ _ ho).
  - exact (ih _ _ _ _ hn ho).
Qed.

Lemma ctor_up_fields_rev_nth i mdecl cdecl u u' pars fields j d :
  #|fields| = #|cdecl.(cstr_args)| -> nth_error cdecl.(cstr_args) j = Some d ->
  (forall l, ea d.(decl_type) = tSort l -> False) ->
  (forall k0, own_occurrence i mdecl k0 (ea d.(decl_type)) = false) ->
  nth_error (List.rev fields) j = nth_error (List.rev (ctor_up_fields i mdecl cdecl u u' pars fields)) j.
Proof.
  intros hl hd hs ho.
  pose proof (nth_error_Some_length hd) as hj.
  unfold ctor_up_fields.
  rewrite (nth_error_rev (List.rev fields) j); [rewrite List.length_rev; lia|].
  rewrite (nth_error_rev (List.rev (mapi _ fields)) j); [rewrite List.length_rev mapi_length; lia|].
  rewrite !List.rev_involutive !List.length_rev mapi_length nth_error_mapi.
  destruct (nth_error fields (#|fields| - S j)) as [y|] eqn:hy; cbn; [|reflexivity].
  f_equal. unfold cov_coerce, ctor_field_type.
  assert (e : nth_error (List.rev (cstr_args cdecl)) (#|fields| - S j) = Some d).
  { rewrite hl -nth_error_rev; [exact hj|exact hd]. }
  rewrite e. specialize (ho (#|fields| - S j)).
  destruct (ea (decl_type d)) eqn:E; try (exfalso; exact (hs _ eq_refl)).
  all: rewrite ho; reflexivity.
Qed.

Lemma ctx_inst_typed {Γ l Δ} : ctx_inst (typing Σ) Γ l Δ -> All (fun a => ∑ T, typing Σ Γ a T) l.
Proof.
  intro h. induction h; [constructor|constructor; [eexists; eassumption|assumption]|assumption].
Qed.

(** ** The irrelevant-variance branch of the constructor push

    A block that is both movable and covariant ([ind_var = Some v]) compares
    its [tInd] nodes through [ind_args_chain] rather than by conversion of the
    arguments.  The lemmas below port the core of the safechecker's
    [ind_nodes_chain] to pcuic: an [ind_args_chain] (closed under one binder)
    gives equal normal forms of the arguments, and equal normal forms give a
    Chain between the nodes.  They use the comparison injectivity assumption
    [DeclarativeComparisonInjectivity], as [ind_nodes_chain] does. *)

(** ** The image of a coercion is typed without a seed

    The typed node at the source instance, the declaration, the
    consistency of the target instance and the order of the sorts are
    enough: the universe facts of the walk are read from the declared
    telescope at the target instance. Note 191, piece (a). *)

Lemma ent_ok_typed {Δ u u' ty S} :
  (forall l, leq_sort Σ (subst_instance_sort u l) (subst_instance_sort u' l)) ->
  Σ ;;; Δ |- ty@[u'] : tSort S -> ent_ok u u' ty.
Proof.
  intros hle hT.
  assert (hT0 : Σ ;;; Δ |- subst [] 0 ty@[u'] : tSort S) by now rewrite subst_empty.
  split.
  - intros l e. split; [|apply hle].
    pose proof (shape_sort wfΣ hNorm hInj hT0 l e) as ec.
    destruct (along_typed ty _ _ _ _ _ hT0) as [R hc]. rewrite ec in hc. cbn in hc.
    exact (sort_typing_wf_sort _ _ _ hc).
  - intros n a b j l e. split; [|apply hle].
    destruct (shape_prod wfΣ hNorm hInj hT0 _ _ _ _ _ e) as [na0 [sA [sB [D [C [ec [eD eC]]]]]]].
    destruct (along_typed ty _ _ _ _ _ hT0) as [R hc]. rewrite ec in hc. cbn in hc.
    destruct (PCUICAlphaAdmissible.inversion_tProd hc) as [hjD hC].
    pose proof (shape_sort wfΣ hNorm hInj hC l eC) as cC.
    destruct (along_typed C _ _ _ _ _ hC) as [Q hQ]. rewrite cC in hQ. cbn in hQ.
    exact (sort_typing_wf_sort _ _ _ hQ).
Qed.

Lemma tel_ent_ok {u u'} (tel : context) :
  (forall l, leq_sort Σ (subst_instance_sort u l) (subst_instance_sort u' l)) ->
  forall Γ, context_assumptions tel = #|tel| ->
  wf_local Σ (Γ ,,, List.rev (subst_instance u' tel)) ->
  All (fun d => ent_ok u u' d.(decl_type)) tel.
Proof.
  intros hle. induction tel as [|d tel ih]; intros Γ hnl hwf; [constructor|].
  destruct d as [na [b|] ty sd].
  { cbn in hnl. pose proof (context_assumptions_length_bound tel). lia. }
  cbn in hnl. rewrite PCUICUnivSubst.subst_instance_cons in hwf.
  apply wf_tel_head in hwf.
  constructor.
  - destruct (wf_tel_sorted _ _ _ _ _ hwf) as [S0 hT]. exact (ent_ok_typed hle hT).
  - exact (ih _ ltac:(lia) hwf).
Qed.

Lemma ind_up_args_typed_seedless {Γ i mdecl idecl v u u' args s} :
  declared_inductive Σ i mdecl idecl -> ind_cov i mdecl idecl = Some v ->
  consistent_instance_ext Σ mdecl.(ind_universes) u' ->
  (forall l, leq_sort Σ (subst_instance_sort u l) (subst_instance_sort u' l)) ->
  typing Σ Γ (tInd i u args) (tSort s) ->
  ∑ s', typing Σ Γ (tInd i u' (ind_up_args mdecl idecl u u' args)) (tSort s').
Proof.
  intros hd hv cu' hle tA.
  destruct (PCUICAlphaAdmissible.inversion_tInd tA) as (md0 & id0 & wfΓ & hd0 & _ & hp).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1]. subst md0 id0.
  set (A := List.rev mdecl.(ind_params)).
  set (B := List.rev idecl.(ind_indices)).
  assert (eT : List.rev (ind_params mdecl ,,, ind_indices idecl) = A ++ B).
  { subst A B. unfold app_context. now rewrite List.rev_app_distr. }
  assert (hnl : context_assumptions (A ++ B) = #|A ++ B|).
  { pose proof (cov_tel_no_let _ _ _ _ hv) as e. rewrite eT in e. rewrite e -eT List.length_rev. reflexivity. }
  pose proof (ind_cov_movable_tel hv) as hm. rewrite eT in hm.
  pose proof (conv_boundary_ind_telescope wfΓ hd cu').1 as hwf.
  assert (hwf0 : wf_local Σ (Γ ,,, List.rev (subst_instance u' (A ++ B)))).
  { rewrite -eT PCUICUnivSubst.rev_subst_instance List.rev_involutive. exact hwf. }
  pose proof (tel_ent_ok (u := u) (A ++ B) hle Γ hnl hwf0) as hok.
  assert (hwf' : wf_local Σ (Γ ,,, List.rev (subst_telescope [] 0 (subst_instance u' (A ++ B))))).
  { rewrite subst_telescope_empty. exact hwf0. }
  assert (hp' : ctx_inst (typing Σ) Γ args (subst_telescope [] 0 (subst_instance u (A ++ B)))).
  { rewrite subst_telescope_empty -eT -PCUICUnivSubst.rev_subst_instance. exact hp. }
  destruct (cov_pars_walk (u := u) (u' := u') (A ++ B) [] [] [] args hm hok hwf' ltac:(constructor) hp') as [hcC _].
  eexists.
  apply (type_Ind _ _ _ _ _ mdecl idecl wfΓ hd cu').
  unfold ind_up_args. rewrite !rev_ind_telescope -!subst_instance_ctx_app.
  rewrite subst_telescope_empty in hcC. exact hcC.
Qed.

Section IrrPush.
Context (hComp : PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ).

Lemma ind_args_chain_eqb {Γ i u u' args args' md id v n m} :
  wf_local Σ Γ -> ind_var i md id = Some v ->
  ind_args_chain Σ Γ md id u u' args args' ->
  (forall na so X, wf_local Σ (Γ ,, vass na so X) ->
     ind_args_chain Σ (Γ ,, vass na so X) md id u u'
       (map (lift0 1) args) (map (lift0 1) args')) ->
  deep_args Σ Γ args (List.rev (ind_telescope md id u)) n ->
  deep_args Σ Γ args' (List.rev (ind_telescope md id u')) m ->
  normal_form_eqb Σ (el_args u (ind_declared_telescope md id) n)
    (el_args u' (ind_declared_telescope md id) m) = true.
Proof.
  intros wfΓ hv ach hlift hn hm.
  pose proof (normal_ctx_bridge_refl (Σ := Σ) wfΓ) as bridge.
  destruct (PCUICNormalSound.ind_var_some _ _ _ _ hv) as [hmov _].
  destruct (PCUICNormalComparisonInduction.joint_comparison_induction wfΣ hNorm hInj hComp
    (S (PCUICNormalRenaming.nf_size (el_args u (ind_declared_telescope md id) n))))
    as [types [terms _]].
  pose proof (PCUICNormalComparisonInduction.el_comparison_below_of_type wfΣ hNorm hInj _ types terms) as els.
  refine (PCUICNormalComparisonSteps.indV_args_comparison wfΣ hNorm hInj u u'
      (ind_declared_telescope md id) els terms
      [] [] [] Γ Γ args args' n m bridge (ind_movable_tel _ _ _ hmov) _
      ach hlift _ _ _).
  - intros j l e. destruct j; discriminate e.
  - unfold ind_telescope in hn. rewrite PCUICUnivSubst.rev_subst_instance in hn.
    rewrite <- (subst_telescope_empty 0 (subst_instance u _)) in hn. exact hn.
  - unfold ind_telescope in hm. rewrite PCUICUnivSubst.rev_subst_instance in hm.
    rewrite <- (subst_telescope_empty 0 (subst_instance u' _)) in hm. exact hm.
  - lia.
Qed.

Lemma ind_nodes_chain_of_eqb {Γ i u u' args args' md id v s s' n m} :
  declared_inductive Σ i md id -> ind_var i md id = Some v ->
  typing Σ Γ (tInd i u args) (tSort s) -> typing Σ Γ (tInd i u' args') (tSort s') ->
  PCUICEquality.cmp_universe_instance_variance (eq_universe Σ) v u u' ->
  deep_args Σ Γ args (List.rev (ind_telescope md id u)) n ->
  deep_args Σ Γ args' (List.rev (ind_telescope md id u')) m ->
  normal_form_eqb Σ (el_args u (ind_declared_telescope md id) n)
    (el_args u' (ind_declared_telescope md id) m) = true ->
  Chain Σ Γ (tInd i u args) (tInd i u' args').
Proof.
  intros hd hv tL tR cmp hn hm eargs.
  pose proof (PCUICComputationalNormalSound.ComputationalSoundness.annotated_ind_node_sort wfΣ hd tL) as tL0.
  pose proof (PCUICComputationalNormalSound.ComputationalSoundness.annotated_ind_node_sort wfΣ hd tR) as tR0.
  pose proof (normal_ctx_bridge_refl (Σ := Σ) (typing_wf_local tL)) as bridge.
  pose proof (PCUICNormalSoundVariance.normal_derivation_comparison_sound_full wfΣ hNorm hInj _ hn) as full.
  cbn [PCUICNormalSoundVariance.normal_comparison_full_property] in full.
  pose proof (certified_argsV _ hn) as hV. cbn [argsV_of_property] in hV.
  specialize (hV u (ind_declared_telescope md id) full.1 full.2).
  pose proof (PCUICNormalComparisonSteps.masked_instance_cmp_eqb _ _ _ cmp) as masks.
  pose proof (typing_wf_sort wfΣ tL0) as wL. pose proof (typing_wf_sort wfΣ tR0) as wR.
  assert (upper : ∑ U, wf_sort Σ U ×
    leq_sort (global_ext_constraints Σ) (subst_instance_sort u id.(ind_sort)) U ×
    leq_sort (global_ext_constraints Σ) (subst_instance_sort u' id.(ind_sort)) U).
  { change (wf_sort Σ (subst_instance_sort u id.(ind_sort))) in wL.
    change (wf_sort Σ (subst_instance_sort u' id.(ind_sort))) in wR.
    destruct (ind_sort id) as [| |l]; cbn [subst_instance_sort] in *.
    - exists sSProp. split; [exact wL|split; reflexivity].
    - exists sProp. split; [exact wL|split; reflexivity].
    - eexists (Sort.sup (sType _) (sType _)). split; [exact (wf_sort_sup wL wR)|].
      split; [apply leq_sort_sup_l|apply leq_sort_sup_r]. }
  destruct upper as [U [wU [lU lU']]].
  pose proof (PCUICNormalSoundVariance.indV_upper wfΣ hNorm hInj Γ Γ i u u' args args' md id v n m _ _ U bridge hd hv tL tR
    hn hm masks eargs hV wU lU lU') as cv.
  apply (chain_raise tL0 wU lU).
  apply (chain_cons (existT _ U cv)).
  apply (chain_lower tR0 wU lU').
  apply chain_nil.
Qed.


Lemma ind_up_args_walk {Γ i mdecl idecl v u u' args s s'} :
  declared_inductive Σ i mdecl idecl -> ind_cov i mdecl idecl = Some v ->
  typing Σ Γ (tInd i u args) (tSort s) ->
  typing Σ Γ (tInd i u' (ind_up_args mdecl idecl u u' args)) (tSort s') ->
  ind_args_chain Σ Γ mdecl idecl u u' args (ind_up_args mdecl idecl u u' args).
Proof.
  intros hd hv tA tB.
  destruct (PCUICAlphaAdmissible.inversion_tInd tA) as (md0 & id0 & wfΓ & hd0 & _ & hp).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1]. subst md0 id0.
  destruct (PCUICAlphaAdmissible.inversion_tInd tB) as (md1 & id1 & _ & hd1 & cu' & hci).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd1)) as [e0 e1]. subst md1 id1.
  set (A := List.rev mdecl.(ind_params)).
  set (B := List.rev idecl.(ind_indices)).
  assert (eT : List.rev (ind_params mdecl ,,, ind_indices idecl) = A ++ B).
  { subst A B. unfold app_context. now rewrite List.rev_app_distr. }
  assert (hnl : context_assumptions (A ++ B) = #|A ++ B|).
  { pose proof (cov_tel_no_let _ _ _ _ hv) as e. rewrite eT in e. rewrite e -eT List.length_rev. reflexivity. }
  unfold ind_up_args in hci |- *. rewrite !rev_ind_telescope -!subst_instance_ctx_app in hci |- *.
  pose proof (up_tel_ent_ok (u := u) (u' := u') (A ++ B) [] [] args hnl
    (eq_rect _ (fun T => ctx_inst (typing Σ) Γ _ T) hci _
       (eq_sym (subst_telescope_empty 0 _)))) as hok.
  pose proof (ind_cov_movable_tel hv) as hm. rewrite eT in hm.
  pose proof (conv_boundary_ind_telescope wfΓ hd cu').1 as hwf.
  assert (hwf' : wf_local Σ (Γ ,,, List.rev (subst_telescope [] 0 (subst_instance u' (A ++ B))))).
  { rewrite subst_telescope_empty -eT PCUICUnivSubst.rev_subst_instance List.rev_involutive. exact hwf. }
  assert (hp' : ctx_inst (typing Σ) Γ args (subst_telescope [] 0 (subst_instance u (A ++ B)))).
  { rewrite subst_telescope_empty -eT -PCUICUnivSubst.rev_subst_instance. exact hp. }
  destruct (cov_pars_walk (A ++ B) [] [] [] args hm hok hwf' ltac:(constructor) hp') as [_ hch].
  unfold ind_args_chain. rewrite eT. exact hch.
Qed.

Lemma lift_ind_up_args {mdecl idecl u u' args i} :
  declared_inductive Σ i mdecl idecl ->
  map (lift0 1) (ind_up_args mdecl idecl u u' args)
  = ind_up_args mdecl idecl u u' (map (lift0 1) args).
Proof.
  intros hd.
  rewrite (map_ext (lift0 1) (rename (lift_renaming 1 0))); [intros; apply lift_rename|].
  rewrite (map_ext (lift0 1) (rename (lift_renaming 1 0)) args); [intros; apply lift_rename|].
  exact (PCUICRenameConv.rename_ind_up_args _ _ _ _ _ _ (declared_inductive_closed_pars_indices hd)).
Qed.

Lemma ind_args_chain_of_chain {Γ i mdecl idecl v u A P s s'} :
  declared_inductive Σ i mdecl idecl -> ind_var i mdecl idecl = Some v ->
  typing Σ Γ (tInd i u A) (tSort s) -> typing Σ Γ (tInd i u P) (tSort s') ->
  Chain Σ Γ (tInd i u A) (tInd i u P) ->
  ind_args_chain Σ Γ mdecl idecl u u A P.
Proof.
  intros hd hv tA tP ch.
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.chain_ind_agree wfΣ hNorm hInj tA tP ch)
    as [(md & id & hd2 & cu & _ & eu & cc)|(md & id & v2 & hd2 & _ & _ & _ & _ & ach)];
    destruct (declared_inductive_inj
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd2)
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)) as [-> ->].
  - exact (ind_chain_of_ctx_inst wfΣ (typing_wf_local tA) hd hv cu cu eu cc).2.
  - exact ach.
Qed.

Lemma weaken_tInd {Γ na so X i u A s} :
  wf_local Σ (Γ ,, vass na so X) ->
  typing Σ Γ (tInd i u A) (tSort s) ->
  typing Σ (Γ ,, vass na so X) (tInd i u (map (lift0 1) A)) (tSort s).
Proof.
  intros w t. exact (weakening Σ Γ [vass na so X] _ _ wfΣ w t).
Qed.

Lemma ind_up_irr_chain
    {Γ i mdecl idecl v vc u u' A P s1 s2 s3 s4} :
  declared_inductive Σ i mdecl idecl -> ind_var i mdecl idecl = Some v ->
  ind_cov i mdecl idecl = Some vc ->
  typing Σ Γ (tInd i u A) (tSort s1) -> typing Σ Γ (tInd i u P) (tSort s2) ->
  typing Σ Γ (tInd i u' (ind_up_args mdecl idecl u u' A)) (tSort s3) ->
  typing Σ Γ (tInd i u' (ind_up_args mdecl idecl u u' P)) (tSort s4) ->
  Chain Σ Γ (tInd i u A) (tInd i u P) ->
  Chain Σ Γ (tInd i u' (ind_up_args mdecl idecl u u' P)) (tInd i u' (ind_up_args mdecl idecl u u' A)).
Proof.
  intros hd hv hc tA tP tA' tP' ch.
  pose proof (typing_wf_local tA) as wfΓ.
  destruct (PCUICNormalComparisonInduction.comparison_ind_args_normalization wfΣ hNorm hd tA) as [nA dA].
  destruct (PCUICNormalComparisonInduction.comparison_ind_args_normalization wfΣ hNorm hd tP) as [nP dP].
  destruct (PCUICNormalComparisonInduction.comparison_ind_args_normalization wfΣ hNorm hd tA') as [mA dA'].
  destruct (PCUICNormalComparisonInduction.comparison_ind_args_normalization wfΣ hNorm hd tP') as [mP dP'].
  assert (wk : forall B s s' (X Y : normal_form),
      typing Σ Γ (tInd i u B) (tSort s) ->
      typing Σ Γ (tInd i u' (ind_up_args mdecl idecl u u' B)) (tSort s') ->
      deep_args Σ Γ B (List.rev (ind_telescope mdecl idecl u)) X ->
      deep_args Σ Γ (ind_up_args mdecl idecl u u' B) (List.rev (ind_telescope mdecl idecl u')) Y ->
      normal_form_eqb Σ (el_args u (ind_declared_telescope mdecl idecl) X)
        (el_args u' (ind_declared_telescope mdecl idecl) Y) = true).
  { intros B s s' X Y t t' dX dY.
    refine (ind_args_chain_eqb wfΓ hv (ind_up_args_walk hd hc t t') _ dX dY).
    intros na so Z w. rewrite (lift_ind_up_args hd).
    pose proof (weaken_tInd w t') as t1. rewrite (lift_ind_up_args hd) in t1.
    exact (ind_up_args_walk hd hc (weaken_tInd w t) t1). }
  pose proof (wk _ _ _ _ _ tA tA' dA dA') as e3.
  pose proof (wk _ _ _ _ _ tP tP' dP dP') as e1.
  assert (e2 : normal_form_eqb Σ (el_args u (ind_declared_telescope mdecl idecl) nA)
                 (el_args u (ind_declared_telescope mdecl idecl) nP) = true).
  { refine (ind_args_chain_eqb wfΓ hv (ind_args_chain_of_chain hd hv tA tP ch) _ dA dP).
    intros na so Z w.
    pose proof (chain_weakening_0 wfΣ (Γ' := [vass na so Z]) w ch) as ch'. cbn in ch'.
    exact (ind_args_chain_of_chain hd hv (weaken_tInd w tA) (weaken_tInd w tP) ch'). }
  pose proof (normal_form_eqb_trans _ _ _ _ (normal_form_eqb_sym _ _ _ e1)
                (normal_form_eqb_trans _ _ _ _ (normal_form_eqb_sym _ _ _ e2) e3)) as e.
  destruct (PCUICAlphaAdmissible.inversion_tInd tA') as (md1 & id1 & _ & hd1 & cu' & _).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd1)) as [ea eb]. subst md1 id1.
  assert (cmp : PCUICEquality.cmp_universe_instance_variance (eq_universe Σ) v u' u').
  { destruct (ind_var_movable _ _ _ _ hv) as [_ hvar].
    apply cmp_variance_of_eq; [exact (declared_variance_length _ _ _ _ _ hd hvar cu')|reflexivity]. }
  exact (ind_nodes_chain_of_eqb hd hv tP' tA' cmp dP' dA' e).
Qed.
Lemma construct_push_typed {Γ i k mdecl idecl cdecl u u' args pars fields T} :
  declared_constructor Σ (i, k) mdecl idecl cdecl ->
  #|pars| = mdecl.(ind_npars) ->
  typing Σ Γ (tUpI i u u' args (tConstruct i k u (pars ++ fields))) T ->
  typing Σ Γ
    (tConstruct i k u' (ind_up_pars mdecl idecl u u' pars ++ ctor_up_fields i mdecl cdecl u u' pars fields)) T.
Proof.
  intros hdc hl h.
  pose proof (construct_push_node_typed hdc hl h) as hN.
  destruct (PCUICAlphaAdmissible.inversion_tUpI h)
    as (mdecl0 & idecl0 & v & s & hd0 & hv & cu & cu' & hcov & hc & hcl & htgt & hU).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hdc.p1) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1].
  subst mdecl0 idecl0.
  destruct (PCUICAlphaAdmissible.inversion_tConstruct hc)
    as (mdecl1 & idecl1 & cdecl1 & wfΓ & hdc1 & _ & hp).
  destruct (declared_constructor_inj (declared_constructor_to_gen (wfΣ := wfΣ) hdc) (declared_constructor_to_gen (wfΣ := wfΣ) hdc1)) as [e2 [e3 e4]].
  subst mdecl1 idecl1 cdecl1.
  pose proof hdc.p1 as hd.
  destruct (cov_facts hdc hv) as [hoth [hio hna]].
  assert (hnlP : context_assumptions mdecl.(ind_params) = #|mdecl.(ind_params)|).
  { pose proof (cov_tel_no_let _ _ _ _ hv) as e. unfold app_context in e.
    rewrite context_assumptions_rev context_assumptions_app length_app in e.
    pose proof (context_assumptions_length_bound mdecl.(ind_params)).
    pose proof (context_assumptions_length_bound idecl.(ind_indices)). lia. }
  assert (hlP : #|pars| = #|mdecl.(ind_params)|).
  { rewrite hl -hnlP. pose proof (on_declared_inductive hd) as [oi _].
    exact (eq_sym (onNpars oi)). }
  set (pars' := ind_up_pars mdecl idecl u u' pars) in *.
  set (fields' := ctor_up_fields i mdecl cdecl u u' pars fields) in *.
  assert (hlP' : #|pars'| = #|mdecl.(ind_params)|).
  { subst pars'. unfold ind_up_pars, ind_up_args. rewrite up_tel_length. exact hlP. }
  assert (hfl : #|fields| = #|cdecl.(cstr_args)|).
  { pose proof (ctx_inst_length hp) as e.
    rewrite context_assumptions_rev in e. unfold cstr_telescope in e.
    rewrite context_assumptions_app !context_assumptions_subst_instance length_app in e. lia. }
  assert (hfl' : #|fields'| = #|fields|).
  { subst fields'. unfold ctor_up_fields. now rewrite mapi_length. }
  pose proof (type_Construct _ _ _ _ _ _ _ _ _ wfΓ hdc cu hp) as hnat.
  unfold cstr_node_type in hnat, hN.
  rewrite hnlP -hlP firstn_app_left in hnat; [reflexivity|].
  rewrite hnlP -hlP' firstn_app_left in hN; [reflexivity|].
  rewrite (cstr_node_indices_no_let i mdecl cdecl u pars fields hnlP hna) in hnat.
  rewrite (cstr_node_indices_no_let i mdecl cdecl u' pars' fields' hnlP hna) in hN.
  set (cidx := map (fun t => subst0 (List.rev fields ++ List.rev pars) t@[u]) cdecl.(cstr_indices)) in *.
  set (nidx := map (fun t => subst0 (List.rev fields' ++ List.rev pars') t@[u']) cdecl.(cstr_indices)) in *.
  assert (hci : ctx_inst (typing Σ) Γ (pars ++ cidx) (List.rev (ind_telescope mdecl idecl u))).
  { destruct (annotated_typing_boundary hnat) as [S0 hS].
    destruct (PCUICAlphaAdmissible.inversion_tInd hS) as (md' & id' & _ & hd' & _ & hc2).
    destruct (declared_inductive_inj
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd')
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)) as [e5 e6].
    subst md' id'. exact hc2. }
  assert (hcon : ctx_inst (typing Σ) Γ (pars' ++ nidx) (List.rev (ind_telescope mdecl idecl u'))).
  { destruct (annotated_typing_boundary hN) as [S0 hS].
    destruct (PCUICAlphaAdmissible.inversion_tInd hS) as (md' & id' & _ & hd' & _ & hc2).
    destruct (declared_inductive_inj
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd')
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)) as [e5 e6].
    subst md' id'. exact hc2. }
  assert (hupB : ctx_inst (typing Σ) Γ (ind_up_args mdecl idecl u u' args)
                   (List.rev (ind_telescope mdecl idecl u'))).
  { destruct (PCUICAlphaAdmissible.inversion_tInd htgt) as (md' & id' & _ & hd' & _ & hc2).
    destruct (declared_inductive_inj
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd')
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)) as [e5 e6].
    subst md' id'. exact hc2. }
  pose proof (type_Ind _ _ _ _ _ _ _ wfΓ hd cu hci) as hIA.
  pose proof (type_Ind _ _ _ _ _ _ _ wfΓ hd cu hcl) as hIB.
  pose proof (typing_unique wfΣ _ _ _ _ hnat hc) as ch1.
  pose proof (all_ty := ctx_inst_typed hci).
  pose proof (All_app all_ty).2 as htyc.
  assert (hshp : All (fun t => (forall j, ea t = tRel j ->
                   nth_error (List.rev fields) j = nth_error (List.rev fields') j) ×
     (upI_base t = ea t) ×
     ((is_upI t = false) +
      ∑ J c, typing Σ Γ (subst0 (List.rev fields ++ List.rev pars) t@[u]) (tInd J c []) ×
             typing Σ Γ (subst0 (List.rev fields' ++ List.rev pars') t@[u']) (tInd J c [])))
     cdecl.(cstr_indices)).
  { apply all_of_nth. intros q t hq.
    destruct (cstr_indices_shape_cov wfΓ hdc cu hv q t hq) as [[hb hs] hnf].
    split; [|split; [exact hb|]].
    - intros j hj. destruct (nth_error (cstr_args cdecl) j) as [d|] eqn:hdj.
      + destruct (hnf j d hj hdj) as [hs1 ho1].
        exact (ctor_up_fields_rev_nth _ _ _ _ _ _ _ _ _ hfl hdj hs1 ho1).
      + apply nth_error_None in hdj.
        transitivity (@None term).
        * apply nth_error_None. rewrite List.length_rev. lia.
        * symmetry. apply nth_error_None. rewrite List.length_rev. lia.
    - destruct hs as [nu|(d & J & c & hd' & eJ & hcl')]; [left; exact nu|right; exists J, c].
      pose proof (movable_tel_no_let _ _ (ind_cov_movable_tel hv)) as nl.
      assert (etel : List.rev (ind_params mdecl ,,, ind_indices idecl)
                     = List.rev (ind_params mdecl) ++ List.rev (ind_indices idecl)).
      { unfold app_context. now rewrite rev_app_distr. }
      assert (hmtel : nth_error (List.rev (ind_params mdecl ,,, ind_indices idecl))
                        (#|ind_params mdecl| + q) = Some d).
      { rewrite etel nth_error_app_ge; [rewrite List.length_rev; lia|].
        rewrite List.length_rev. replace (#|ind_params mdecl| + q - #|ind_params mdecl|) with q by lia.
        exact hd'. }
      assert (wc : forall w (ps0 xs : list term), #|ps0| = #|ind_params mdecl| ->
          ctx_inst (typing Σ) Γ (ps0 ++ xs) (List.rev (ind_telescope mdecl idecl w)) ->
          forall a, nth_error xs q = Some a -> typing Σ Γ a (tInd J c [])).
      { intros w ps0 xs hl0 hc0 a ha.
        unfold ind_telescope in hc0. rewrite rev_subst_instance in hc0.
        rewrite -(subst_telescope_empty 0
          (subst_instance w (List.rev (ind_params mdecl ,,, ind_indices idecl)))) in hc0.
        refine (walk_closed wfΣ hNorm hInj _ _ _ nl hc0 _ _ _ _ _ hmtel _ eJ hcl').
        rewrite nth_error_app_ge; [lia|].
        replace (#|ind_params mdecl| + q - #|ps0|) with q by lia. exact ha. }
      split.
      + refine (wc u pars _ hlP hci _ _). unfold cidx. rewrite nth_error_map hq. reflexivity.
      + refine (wc u' pars' _ hlP' hcon _ _). unfold nidx. rewrite nth_error_map hq. reflexivity. }
  assert (hpar : forall m d, nth_error mdecl.(ind_params) m = Some d ->
     other_entry d.(decl_type) = true ->
     rconv (Σ := Σ) Γ (nth m (List.rev pars) (tRel 0)) (nth m (List.rev pars') (tRel 0))).
  { intros m d hn ho A hA.
    destruct (rev_params_nth _ pars m d hlP hn) as [hn' e1].
    destruct (rev_params_nth _ pars' m d hlP' hn) as [_ e2].
    assert (e3 : nth (#|mdecl.(ind_params)| - S m) pars' (tRel 0)
                 = nth (#|mdecl.(ind_params)| - S m) pars (tRel 0)).
    { unfold pars'. rewrite (ind_up_pars_params _ _ _ _ _ hlP).
      exact (up_tel_nth_other _ u u' [] pars _ _ hn' ho). }
    rewrite e2 e3 -e1. exact (conv_Refl typing Σ Γ _ _ hA). }
  assert (hio' : forallb (index_ok mdecl #|List.rev fields|) cdecl.(cstr_indices) = true).
  { rewrite List.length_rev hfl. exact hio. }
  assert (hrefl : All2 (rconv (Σ := Σ) Γ) cidx cidx).
  { apply All2_refl. intros a A hA. exact (conv_Refl typing Σ Γ _ _ hA). }
  assert (l1 : #|List.rev pars| = #|mdecl.(ind_params)|) by (rewrite List.length_rev; exact hlP).
  assert (l2 : #|List.rev pars'| = #|mdecl.(ind_params)|) by (rewrite List.length_rev; exact hlP').
  assert (l3 : #|List.rev fields'| = #|List.rev fields|) by (rewrite !List.length_rev; exact hfl').
  pose proof (indices_agree_cov (Γ := Γ) (mdecl := mdecl) (u := u) (u' := u')
                (ps := List.rev pars) (ps' := List.rev pars')
                (fs := List.rev fields) (fs' := List.rev fields')
                l1 l2 l3 hpar _ _ hshp hio' hrefl htyc) as hidx.
  fold nidx in hidx.
  assert (hflip : All2 (rconv (Σ := Σ) Γ) nidx cidx).
  { apply All2_swap. pose proof (All2_All_mix_left htyc hidx) as hm.
    eapply All2_impl; [exact hm|]. intros x y [[T0 hT] r]. exact (rconv_sym wfΣ r hT). }
  assert (hR1 : All2 (rconv (Σ := Σ) Γ) (pars' ++ nidx) (pars' ++ cidx)).
  { apply All2_app; [|exact hflip]. apply All2_refl. intros a A hA. exact (conv_Refl typing Σ Γ _ _ hA). }
  pose proof (PCUICComputationalNormalSound.ComputationalSoundness.conv_ctx_inst_typed_of_All2 wfΣ hcon hR1) as hcc1.
  destruct (conv_ctx_inst_subslet (Δ := ind_telescope mdecl idecl u')
              (conv_boundary_ind_telescope wfΓ hd cu').1 hcc1) as [hA' _].
  assert (eup : ind_up_args mdecl idecl u u' (pars ++ cidx) = pars' ++ cidx).
  { unfold pars', ind_up_args. rewrite (ind_up_pars_params _ _ _ _ _ hlP) !rev_ind_telescope.
    rewrite up_tel_app; [now len|len; exact hlP|].
    f_equal. apply up_tel_other. rewrite forallb_rev. exact hoth. }
  assert (eu' : cmp_universe_instance (eq_universe Σ) u' u') by reflexivity.
  rewrite -eup in hA'.
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.chain_ind_agree wfΣ hNorm hInj hIA hIB ch1)
    as [(md & id & hd2 & _ & _ & eu & cc)|(md & id & v2 & hd2 & hvar & _)];
    destruct (declared_inductive_inj
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd2)
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)) as [e5 e6];
    subst md id.
  2:{ (* irrelevant variance: compare the coerced nodes through normal forms *)
    pose proof (type_Ind _ _ _ _ _ _ _ wfΓ hd cu' hA') as hP'.
    pose proof (ind_up_irr_chain hd hvar hv hIB hIA htgt hP' (typing_unique wfΣ _ _ _ _ hc hnat)) as chI.
    rewrite eup in chI.
    pose proof (conv_Ind _ _ _ _ _ _ _ _ _ _ wfΓ hd cu' cu' eu' (conv_ctx_inst_of_rconv hcon hR1)) as cI.
    exact (chain_retype wfΣ (chain_trans (chain_of_conv cI)
             (chain_trans chI (typing_unique wfΣ _ _ _ _ hU h))) hN). }
  pose proof (up_args_conv wfΓ hd hv cu cu' eu eu' hci cc hA' hupB) as ccu.
  rewrite eup in ccu.
  pose proof (PCUICComputationalNormalSound.ComputationalSoundness.conv_ctx_inst_All2_retypable wfΣ ccu) as hR2.
  assert (hR : All2 (rconv (Σ := Σ) Γ) (pars' ++ nidx) (ind_up_args mdecl idecl u u' args)).
  { refine (All2_trans _ _ _ _ _ hR1 hR2). intros x y z h1 h2. exact (rconv_trans wfΣ h1 h2). }
  pose proof (conv_ctx_inst_of_rconv hcon hR) as ccT.
  pose proof (conv_Ind _ _ _ _ _ _ _ _ _ _ wfΓ hd cu' cu' eu' ccT) as cI.
  exact (chain_retype wfΣ (chain_trans (chain_of_conv cI) (typing_unique wfΣ _ _ _ _ hU h)) hN).
Qed.

(** The identity step of a coercion (note 181, item 1 open part): at a
    movable block, a coercion whose two instances agree at the compared
    positions has the type of its body, so the body has every type of the
    node. *)
Lemma upI_refl_typed {Γ i mdecl idecl v u u' args t T} :
  declared_inductive Σ i mdecl idecl -> ind_var i mdecl idecl = Some v ->
  PCUICEquality.cmp_universe_instance_variance (eq_universe Σ) v u u' ->
  typing Σ Γ (tUpI i u u' args t) T -> typing Σ Γ t T.
Proof.
  intros hd hv cmp h.
  destruct (PCUICAlphaAdmissible.inversion_tUpI h)
    as (md0 & id0 & vc & s & hd0 & hc & cu & cu' & hcov & ht & hargs & htgt & hU).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1].
  subst md0 id0.
  pose proof (typing_wf_local ht) as wfΓ.
  pose proof (type_Ind _ _ _ _ _ _ _ wfΓ hd cu hargs) as tA.
  destruct (PCUICNormalComparisonInduction.comparison_ind_args_normalization wfΣ hNorm hd tA) as [nA dA].
  destruct (PCUICNormalComparisonInduction.comparison_ind_args_normalization wfΣ hNorm hd htgt) as [mA dA'].
  assert (e : normal_form_eqb Σ (el_args u (ind_declared_telescope mdecl idecl) nA)
                (el_args u' (ind_declared_telescope mdecl idecl) mA) = true).
  { refine (ind_args_chain_eqb wfΓ hv (ind_up_args_walk hd hc tA htgt) _ dA dA').
    intros na so Z w. rewrite (lift_ind_up_args hd).
    pose proof (weaken_tInd w htgt) as t1. rewrite (lift_ind_up_args hd) in t1.
    exact (ind_up_args_walk hd hc (weaken_tInd w tA) t1). }
  pose proof (ind_nodes_chain_of_eqb hd hv tA htgt cmp dA dA' e) as ch.
  pose proof (chain_retype wfΣ ch ht) as ht'.
  pose proof (typing_unique wfΣ _ _ _ _ hU h) as chT.
  exact (chain_retype wfΣ chT ht').
Qed.

(** The composition step of two coercions (note 181, item 2): at a movable
    block, the outer coercion over the inner one has every type of the
    composed coercion from the inner source to the outer target.  The
    composed target is typed by the walk from the source instance, whose
    universe facts are those of the two walks put end to end, and its
    arguments agree with the outer target's arguments at the normal forms. *)
Lemma upI_upI_typed {Γ i mdecl idecl v u u' u'' args args' t T} :
  declared_inductive Σ i mdecl idecl -> ind_var i mdecl idecl = Some v ->
  typing Σ Γ (tUpI i u' u'' args' (tUpI i u u' args t)) T ->
  typing Σ Γ (tUpI i u u'' args t) T.
Proof.
  intros hd hv h.
  destruct (PCUICAlphaAdmissible.inversion_tUpI h)
    as (md0 & id0 & vc & s2 & hd0 & hc & cu' & cu'' & hcov2 & hin & hargs' & htgt2 & hU2).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1].
  subst md0 id0.
  destruct (PCUICAlphaAdmissible.inversion_tUpI hin)
    as (md1 & id1 & vc1 & s1 & hd1 & hc1 & cu & _ & hcov1 & ht & hargs & htgt1 & hU1).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd1)) as [e2 e3].
  subst md1 id1.
  rewrite hc in hc1. injection hc1 as <-.
  assert (evc : v = vc).
  { pose proof (ind_cov_variance _ _ _ _ hc) as ev. unfold ind_var in hv.
    destruct (ind_movable i mdecl idecl); [|discriminate]. congruence. }
  subst vc.
  pose proof (typing_wf_local ht) as wfΓ.
  assert (hcov : cmp_universe_instance_cov Σ v u u'').
  { clear -hcov1 hcov2. unfold cmp_universe_instance_cov in *.
    revert u'' hcov2. induction hcov1; intros u'' h2; depelim h2; constructor; [|now apply IHhcov1].
    match goal with |- cmp_universe_variance_cov _ _ ?x _ _ => destruct x end;
      cbn in *; try exact I; etransitivity; eassumption. }
  (* The composed target, typed by the walk from the source instance. *)
  assert (tC : typing Σ Γ (tInd i u'' (ind_up_args mdecl idecl u u'' args)) (tSort (idecl.(ind_sort)@[u'']))).
  { destruct (PCUICAlphaAdmissible.inversion_tInd htgt1) as (mdA & idA & _ & hdA & _ & hci1).
    destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hdA)) as [eA eA'].
    subst mdA idA.
    destruct (PCUICAlphaAdmissible.inversion_tInd htgt2) as (mdB & idB & _ & hdB & _ & hci2).
    destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hdB)) as [eB eB'].
    subst mdB idB.
    set (A := List.rev mdecl.(ind_params)).
    set (B := List.rev idecl.(ind_indices)).
    assert (eT : List.rev (ind_params mdecl ,,, ind_indices idecl) = A ++ B).
    { subst A B. unfold app_context. now rewrite List.rev_app_distr. }
    assert (hnl : context_assumptions (A ++ B) = #|A ++ B|).
    { pose proof (cov_tel_no_let _ _ _ _ hc) as e. rewrite eT in e. rewrite e -eT List.length_rev. reflexivity. }
    unfold ind_up_args in hci1, hci2 |- *. rewrite !rev_ind_telescope -!subst_instance_ctx_app in hci1, hci2 |- *.
    pose proof (up_tel_ent_ok (u := u) (u' := u') (A ++ B) [] [] args hnl
      (eq_rect _ (fun T => ctx_inst (typing Σ) Γ _ T) hci1 _
         (eq_sym (subst_telescope_empty 0 _)))) as ok1.
    pose proof (up_tel_ent_ok (u := u') (u' := u'') (A ++ B) [] [] args' hnl
      (eq_rect _ (fun T => ctx_inst (typing Σ) Γ _ T) hci2 _
         (eq_sym (subst_telescope_empty 0 _)))) as ok2.
    pose proof (ind_cov_movable_tel hc) as hm. rewrite eT in hm.
    pose proof (conv_boundary_ind_telescope wfΓ hd cu'').1 as hwf.
    assert (hwf' : wf_local Σ (Γ ,,, List.rev (subst_telescope [] 0 (subst_instance u'' (A ++ B))))).
    { rewrite subst_telescope_empty -eT PCUICUnivSubst.rev_subst_instance List.rev_involutive. exact hwf. }
    assert (hp' : ctx_inst (typing Σ) Γ args (subst_telescope [] 0 (subst_instance u (A ++ B)))).
    { rewrite subst_telescope_empty -eT -PCUICUnivSubst.rev_subst_instance. exact hargs. }
    unshelve epose proof (cov_pars_walk (u := u) (u' := u'') (A ++ B) [] [] [] args hm _ hwf' ltac:(constructor) hp') as [hcC _].
    { eapply All_impl; [exact (All_mix ok1 ok2)|]. cbn. intros d [o1 o2].
      destruct o1 as [o1s o1a], o2 as [o2s o2a]. split.
      - intros l e. destruct (o1s l e) as [_ l1], (o2s l e) as [w2 l2].
        split; [exact w2|etransitivity; eassumption].
      - intros n a b j l e.
        destruct (o1a n a b j l e) as [_ l1].
        destruct (o2a n a b j l e) as [w2 l2].
        split; [exact w2|etransitivity; eassumption]. }
    apply (type_Ind _ _ _ _ _ mdecl idecl wfΓ hd cu'').
    rewrite rev_ind_telescope -subst_instance_ctx_app.
    rewrite subst_telescope_empty in hcC. exact hcC. }
  assert (hN : typing Σ Γ (tUpI i u u'' args t) (tInd i u'' (ind_up_args mdecl idecl u u'' args))).
  { eapply type_UpI; [exact hd|exact hc|exact cu|exact cu''|exact hcov|exact ht|exact hargs|exact tC]. }
  (* The composed target and the outer target agree at the normal forms. *)
  pose proof (type_Ind _ _ _ _ _ _ _ wfΓ hd cu hargs) as tA.
  pose proof (type_Ind _ _ _ _ _ _ _ wfΓ hd cu' hargs') as tP.
  destruct (PCUICNormalComparisonInduction.comparison_ind_args_normalization wfΣ hNorm hd tA) as [nA dA].
  destruct (PCUICNormalComparisonInduction.comparison_ind_args_normalization wfΣ hNorm hd htgt1) as [nB dB].
  destruct (PCUICNormalComparisonInduction.comparison_ind_args_normalization wfΣ hNorm hd tP) as [nP dP].
  destruct (PCUICNormalComparisonInduction.comparison_ind_args_normalization wfΣ hNorm hd htgt2) as [nD dD].
  destruct (PCUICNormalComparisonInduction.comparison_ind_args_normalization wfΣ hNorm hd tC) as [nC dC].
  assert (eAC : normal_form_eqb Σ (el_args u (ind_declared_telescope mdecl idecl) nA)
                  (el_args u'' (ind_declared_telescope mdecl idecl) nC) = true).
  { refine (ind_args_chain_eqb wfΓ hv (ind_up_args_walk hd hc tA tC) _ dA dC).
    intros na so Z w. rewrite (lift_ind_up_args hd).
    pose proof (weaken_tInd w tC) as t1. rewrite (lift_ind_up_args hd) in t1.
    exact (ind_up_args_walk hd hc (weaken_tInd w tA) t1). }
  assert (eAB : normal_form_eqb Σ (el_args u (ind_declared_telescope mdecl idecl) nA)
                  (el_args u' (ind_declared_telescope mdecl idecl) nB) = true).
  { refine (ind_args_chain_eqb wfΓ hv (ind_up_args_walk hd hc tA htgt1) _ dA dB).
    intros na so Z w. rewrite (lift_ind_up_args hd).
    pose proof (weaken_tInd w htgt1) as t1. rewrite (lift_ind_up_args hd) in t1.
    exact (ind_up_args_walk hd hc (weaken_tInd w tA) t1). }
  assert (ePD : normal_form_eqb Σ (el_args u' (ind_declared_telescope mdecl idecl) nP)
                  (el_args u'' (ind_declared_telescope mdecl idecl) nD) = true).
  { refine (ind_args_chain_eqb wfΓ hv (ind_up_args_walk hd hc tP htgt2) _ dP dD).
    intros na so Z w. rewrite (lift_ind_up_args hd).
    pose proof (weaken_tInd w htgt2) as t1. rewrite (lift_ind_up_args hd) in t1.
    exact (ind_up_args_walk hd hc (weaken_tInd w tP) t1). }
  pose proof (typing_unique wfΣ _ _ _ _ hU1 hin) as chB.
  assert (eBP : normal_form_eqb Σ (el_args u' (ind_declared_telescope mdecl idecl) nB)
                  (el_args u' (ind_declared_telescope mdecl idecl) nP) = true).
  { refine (ind_args_chain_eqb wfΓ hv (ind_args_chain_of_chain hd hv htgt1 tP chB) _ dB dP).
    intros na so Z w.
    pose proof (PCUICNormalSound.chain_weakening_0 wfΣ (Γ' := [vass na so Z]) w chB) as c'.
    exact (ind_args_chain_of_chain hd hv (weaken_tInd w htgt1) (weaken_tInd w tP) c'). }
  assert (e : normal_form_eqb Σ (el_args u'' (ind_declared_telescope mdecl idecl) nC)
                (el_args u'' (ind_declared_telescope mdecl idecl) nD) = true).
  { refine (normal_form_eqb_trans _ _ _ _ (normal_form_eqb_sym _ _ _ eAC) _).
    refine (normal_form_eqb_trans _ _ _ _ eAB _).
    exact (normal_form_eqb_trans _ _ _ _ eBP ePD). }
  assert (cmp : PCUICEquality.cmp_universe_instance_variance (eq_universe Σ) v u'' u'').
  { apply (cov_instance_variance_r Σ v u' u'' u'' hcov2).
    unfold cmp_universe_instance. apply Forall2_same. intros x. reflexivity. }
  pose proof (ind_nodes_chain_of_eqb hd hv tC htgt2 cmp dC dD e) as ch.
  pose proof (chain_retype wfΣ ch hN) as hN'.
  exact (chain_retype wfΣ (typing_unique wfΣ _ _ _ _ hU2 h) hN').
Qed.


(** The identity coercion of [dn_upI_refl], at any covariant block: with a
    movable variance by [upI_refl_typed], otherwise the instances are equal
    and [upI_refl_typed_eq] applies (TO_REVIEW note 184). *)
Lemma upI_refl_typed_iota {Γ i mdecl idecl u u' args t T} :
  declared_inductive Σ i mdecl idecl ->
  iota_instance_eqb Σ i mdecl idecl u u' = true ->
  typing Σ Γ (tUpI i u u' args t) T -> typing Σ Γ t T.
Proof.
  intros hd e h.
  destruct (PCUICAlphaAdmissible.inversion_tUpI h)
    as (md0 & id0 & vc & s & hd0 & hc & _ & _ & hcov & _).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1].
  subst md0 id0.
  destruct (ind_var i mdecl idecl) as [v|] eqn:hv.
  - assert (evc : v = vc).
    { pose proof (ind_cov_variance _ _ _ _ hc) as ev. unfold ind_var in hv.
      destruct (ind_movable i mdecl idecl); [|discriminate]. congruence. }
    subst vc.
    pose proof (hl := proj1 (cmp_universe_instance_cov_length _ _ _ _ hcov)).
    exact (upI_refl_typed hd hv
      (PCUICComputationalNormalSound.ComputationalSoundness.iota_instance_eqb_variance hc hl e) h).
  - unfold iota_instance_eqb in e. rewrite hv in e.
    exact (upI_refl_typed_eq (proj1 (normal_instance_eqb_spec _ _ _) e) h).
Qed.


End IrrPush.

End CovariantPushWalk.
End AbstractPositivity.
