(* Distributed under the terms of the MIT license. *)
(** * LazyReadbackWhnf.v — the readback's answer is in [whnf_t] (WP-D3)

    [ihnf_whnf_t]: the Template image ([il_to_tterm tb 0]) of an IL weak-head
    normal form ([LazyReadbackFacts.ihnf], what [trbw] produces from a
    forced value: [trbw_hnf]) is in C3's [whnf_t], under explicit
    hypotheses on the positions the head-normal form's spine visits
    ([inpos]: the term itself, and transitively the scrutinee of a match,
    the argument of a projection, the recursive argument of a fixpoint):

    - [Hatoms] (tables, WP-D2): a δ-off atom at the head of a visited spine
      is a hypothesis without a body, an opaque declared constant, a sort
      (unapplied), an inductive, or an applied cofixpoint head whose
      encoding decodes; never the encoding's hole;
    - [Hprod] (typing, WP-D4): a visited product is not applied;
    - [Hcase] (tables, WP-D2): a visited match's inductive is declared,
      relevant exactly when the entry is not the frozen alias;
    - [Hneu] (typing, WP-D4: canonical forms): a head-normal scrutinee of
      a relevant match, recursive argument of a relevant fixpoint, or
      argument of a projection is neutral (for a projection: or an
      applied cofixpoint, the driver's head).

    The conclusion is squashed ([whnf_t] is a [Type]; [ihnf] a [Prop]);
    [reduce_origin]'s is too. *)

From Stdlib Require Import List Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Template Require Import Ast TemplateBasicAst.
From IL2 Require Import IL ILRed ILMachine.
From MetaRocq.Lazy Require Import TemplateRed LazyFront LazyReadback LazyReadbackFacts LazyReadbackTrans Normalization.
Import ListNotations.

Module T := Ast.
Module B := TemplateBasicAst.

Set Default Goal Selector "!".
Open Scope bool_scope.

(** ** 1. The visited positions *)

Inductive nkind : Type := NKcase | NKproj | NKfix.

Section Pos.
Variables (tb : tables) (rd : readings) (F : flags).

(** [nchild k c x]: [x] is the position of kind [k] of the spine [c]
    that [whnf_t] asks to be neutral: the scrutinee of a non-frozen match,
    the argument of a projection, the recursive argument of a fixpoint
    whose binder is relevant.  Each carries the IL's head-normality fact at
    that node (the rule did not fire), which D4 needs to exclude a
    constructor there. *)
Inductive nchild : nkind -> il -> il -> Prop :=
| nc_case ci pars pr x brs args :
    snd (tb_ind_of tb (ci_ind_i ci)) = false ->
    redex_head rd F (Icase ci pars pr x brs) = false ->
    nchild NKcase (mkIApps (Icase ci pars pr x brs) args) x
| nc_proj p x args : redex_head rd F (Iproj p x) = false -> nchild NKproj (mkIApps (Iproj p x) args) x
| nc_fix mfix i d args x :
    nth_error mfix i = Some d -> fd_rel_ok d = true -> nth_error args (fd_rarg d) = Some x ->
    iis_ctor_app x = false ->
    nchild NKfix (mkIApps (Ifix mfix i) args) x.

(** Every scrutinee-like position the head-normal spine visits: frozen or
    not for a match, but only the recursive argument of a fixpoint whose
    binder is relevant (an irrelevant one is unevaluated code). *)
Inductive inpos (u : il) : il -> Prop :=
| ip_refl : inpos u u
| ip_case ci pars pr x brs args : inpos u (mkIApps (Icase ci pars pr x brs) args) -> inpos u x
| ip_proj p x args : inpos u (mkIApps (Iproj p x) args) -> inpos u x
| ip_fix mfix i d args x : inpos u (mkIApps (Ifix mfix i) args) ->
    nth_error mfix i = Some d -> fd_rel_ok d = true -> nth_error args (fd_rarg d) = Some x -> inpos u x.

End Pos.

(** ** 2. Images *)

Section Img.
Variable tb : tables.
Local Notation img := (il_to_tterm tb 0).

Lemma tele_mkApps_ne : forall k f l, l <> [] -> tred_telescope_binder k (T.mkApps f l) = None.
Proof. intros k f l H. destruct l; [contradiction|]. destruct f; reflexivity. Qed.

Lemma tele_app_term : forall k d h th acc, acc <> [] -> tred_telescope_binder k (app_term tb d h th acc) = None.
Proof.
  intros k d h th acc H. unfold app_term. destruct h as [g|]; [|apply tele_mkApps_ne; exact H].
  destruct (tb_atom_of tb g); try (apply tele_mkApps_ne; exact H).
  unfold cofix_term. destruct (cofix_comps _ _ _) as [[mfix rest]|]; [|apply tele_mkApps_ne; exact H].
  destruct rest; [reflexivity|apply tele_mkApps_ne; discriminate].
Qed.

Lemma tele_tspine : forall k d t acc, acc <> [] -> tred_telescope_binder k (tspine tb d t acc) = None.
Proof.
  intros k d t. unfold tspine. induction t; intros acc H; cbn [tspine_]; try (apply tele_app_term; exact H).
  apply IHt1. discriminate.
Qed.

(** The fixpoint relevance reading commutes with the image. *)
Lemma tele_img : forall t k d, tred_telescope_binder k (il_to_tterm tb d t) = itele_binder k t.
Proof.
  induction t; intros k d; cbn [il_to_tterm itele_binder].
  - reflexivity.
  - unfold atom_term. destruct (tb_atom_of tb _); reflexivity.
  - cbn. destruct k; [reflexivity|apply IHt2].
  - reflexivity.
  - cbn. apply IHt3.
  - change (tred_telescope_binder k (tspine tb d t1 [il_to_tterm tb d t2]) = None). apply tele_tspine. discriminate.
  - destruct (tb_ctor_of tb _) as [[]]; reflexivity.
  - unfold case_term. destruct (tb_inst_of tb _) as [u o]. destruct o; reflexivity.
  - reflexivity.
  - reflexivity.
  - apply IHt.
  - apply IHt.
Qed.

Definition img_fix (d : nat) (mfix : list (aname * il * nat * il)) : B.mfixpoint T.term :=
  map (fun df => let '(na, ty, ra, b) := df in
                 {| B.dname := na; B.dtype := il_to_tterm tb d ty;
                    B.dbody := il_to_tterm tb (#|mfix| + d) b; B.rarg := ra |}) mfix.

Lemma img_fix_eq : forall d mfix i, il_to_tterm tb d (Ifix mfix i) = T.tFix (img_fix d mfix) i.
Proof. reflexivity. Qed.

Lemma img_fix_nth : forall d mfix i df, nth_error mfix i = Some df ->
  exists df', nth_error (img_fix d mfix) i = Some df' /\ df'.(B.rarg) = fd_rarg df /\
    tred_telescope_binder df'.(B.rarg) df'.(B.dtype) = itele_binder (fd_rarg df) (fd_type df).
Proof.
  intros d mfix i df E. unfold img_fix. rewrite nth_error_map, E. destruct df as [[[na ty] ra] b].
  eexists; split; [reflexivity|]. split; [reflexivity|]. cbn. apply tele_img.
Qed.

Lemma img_spine : forall h args, (forall f a, h <> Iapp f a) ->
  img (mkIApps h args) = match args with [] => img h | _ => app_term tb 0 (atom_head h) (img h) (map img args) end.
Proof. intros h args Hh. destruct args as [|a args]; [reflexivity|]. apply img_mkIApps; [exact Hh|discriminate]. Qed.

(** For a head that is not an atom, the image of the spine is [mkApps]. *)
Lemma img_spine_nonatom : forall h args, (forall f a, h <> Iapp f a) -> atom_head h = None ->
  img (mkIApps h args) = T.mkApps (img h) (map img args).
Proof.
  intros h args Hh Ha. rewrite img_spine by exact Hh. destruct args; [reflexivity|]. rewrite Ha. reflexivity.
Qed.

End Img.

(** ** 3. The transfer *)

Definition atom_ok (decls : E.global_declarations) (Γ : E.context) (tb : tables) (a : latom) (args : list il) : Prop :=
  match a with
  | AHyp j => option_map B.decl_body (nth_error Γ j) = Some None
  | AConst c _ => exists cb, tred_constant decls c = Some cb /\ cb.(E.cst_body) = None
  | ASort _ => args = []
  | AInd _ _ => True
  | ACofix meta _ => args <> [] /\ exists mfix rest, cofix_comps #|meta| meta (map (il_to_tterm tb 0) args) = Some (mfix, rest)
  | AHole => False
  end.

Lemma mkApps_tApp : forall f l, l <> [] -> is_tApp f = false -> T.mkApps f l = T.tApp f l.
Proof. intros f l H Hf. destruct l; [contradiction|]. destruct f; try reflexivity; discriminate. Qed.

Section Transfer.
Variables (decls : E.global_declarations) (Γ : E.context) (tb : tables) (rd : readings) (F : flags).
Local Notation img := (il_to_tterm tb 0).
Variable u : il.

Hypothesis Hatoms : forall c g args, inpos u c -> c = mkIApps (Iatom g) args -> f_delta F g = false ->
  atom_ok decls Γ tb (tb_atom_of tb g) args.
Hypothesis Hprod : forall c na A B args, inpos u c -> c = mkIApps (Iprod na A B) args -> args = [].
Hypothesis Hcase : forall c ci pars pr x brs args, inpos u c -> c = mkIApps (Icase ci pars pr x brs) args ->
  exists md id, tred_inductive decls (fst (tb_ind_of tb (ci_ind_i ci))) = Some (md, id) /\
    id.(E.ind_relevance) = (if snd (tb_ind_of tb (ci_ind_i ci)) then Irrelevant else Relevant).
Hypothesis Hneu : forall c k x, inpos u c -> nchild tb rd F k c x -> whnf_t decls Γ (img x) ->
  whne_t decls Γ (img x) +
  (k = NKproj × ∑ mfix idx args, img x = T.mkApps (T.tCoFix mfix idx) args).

(** A neutral head, applied. *)
Lemma whne_app_gen : forall t args, whne_t decls Γ t -> is_tApp t = false -> tred_isFix t = false ->
  whne_t decls Γ (T.mkApps t args).
Proof.
  intros t args H Ha Hf. destruct args as [|a args]; [exact H|].
  rewrite mkApps_tApp by (discriminate || exact Ha). apply wt_app; [exact H|exact Hf|discriminate].
Qed.

Lemma img_case_shape : forall ci pars pr x brs, exists ci' p' brs',
  img (Icase ci pars pr x brs) = T.tCase ci' p' (img x) brs' /\ ci'.(ci_ind) = fst (tb_ind_of tb (ci_ind_i ci)).
Proof.
  intros. cbn [il_to_tterm]. unfold case_term. destruct (tb_inst_of tb _) as [uu o]. destruct o; cbn; eauto.
Qed.

Theorem ihnf_whnf_t_gen : forall c, inpos u c -> ihnf rd F c -> ∥ whnf_t decls Γ (img c) ∥.
Proof.
  intros c Hp H. induction H as [na A b|na A B args|r args|g args Hg|mfix i d args Ed Hl|mfix i d args Ed Hr Hl
    |mfix i d args a Ed Ea Ha IHa Hnc|p x args Hx IHx Hrh|ci pars pr x brs args Hx IHx Hrh].
  - constructor. apply wft_lambda.
  - rewrite (Hprod _ _ _ _ _ Hp eq_refl). constructor. apply wft_prod.
  - constructor. rewrite img_spine_nonatom by (discriminate || reflexivity). cbn [il_to_tterm].
    destruct (tb_ctor_of tb r) as [[i k] uu]. apply wft_construct.
  - pose proof (Hatoms _ _ _ Hp eq_refl Hg) as Hok. rewrite img_spine by discriminate.
    destruct args as [|a0 args0] eqn:Eargs; cbn [il_to_tterm atom_head app_term].
    + unfold atom_term. destruct (tb_atom_of tb g) as [j|s|kn uu|ind uu|meta idx|]; cbn in Hok.
      * constructor. apply wft_ne. apply wt_rel. rewrite Nat.add_0_r. exact Hok.
      * constructor. apply wft_sort.
      * destruct Hok as (cb & E1 & E2). constructor. apply wft_ne. eapply wt_const; eassumption.
      * constructor. apply (wft_ind _ _ _ _ []).
      * destruct Hok as [Hne _]. contradiction.
      * contradiction.
    + rewrite <- Eargs in *. assert (Hne : args <> []) by (rewrite Eargs; discriminate).
      destruct (tb_atom_of tb g) as [j|s|kn uu|ind uu|meta idx|]; cbn in Hok.
      * constructor. apply wft_ne. apply whne_app_gen; [|reflexivity|reflexivity].
        apply wt_rel. rewrite Nat.add_0_r. exact Hok.
      * congruence.
      * destruct Hok as (cb & E1 & E2). constructor. apply wft_ne. apply whne_app_gen; [|reflexivity|reflexivity].
        eapply wt_const; eassumption.
      * constructor. apply wft_ind.
      * destruct Hok as [_ (mfix' & rest & E)]. unfold cofix_term. rewrite E. constructor. apply wft_cofix.
      * contradiction.
  - (* fix short *) destruct (img_fix_nth tb 0 mfix i d Ed) as (df' & Ed' & Er & _).
    constructor. rewrite img_spine_nonatom by (discriminate || reflexivity). rewrite img_fix_eq.
    apply wft_ne. eapply (wt_fix_short _ _ _ _ _ (df'.(B.rarg))).
    + unfold tred_unfold. rewrite Ed'. reflexivity.
    + rewrite Er. apply nth_error_None. rewrite length_map. exact Hl.
  - (* fix irrelevant *) destruct (img_fix_nth tb 0 mfix i d Ed) as (df' & Ed' & Er & Et).
    constructor. rewrite img_spine_nonatom by (discriminate || reflexivity). rewrite img_fix_eq.
    destruct (nth_error args (fd_rarg d)) as [a|] eqn:Ea; [|apply nth_error_None in Ea; lia].
    apply wft_ne. eapply (wt_fix_irrel _ _ _ _ _ (df'.(B.rarg)) _ (img a)).
    + unfold tred_unfold. rewrite Ed'. reflexivity.
    + rewrite Er, nth_error_map, Ea. reflexivity.
    + unfold tred_fix_relevance. rewrite Ed'. cbn. rewrite Et. unfold fd_rel_ok in Hr.
      destruct (itele_binder _ _) as [nb|]; cbn; [|discriminate].
      cbn in Hr. destruct (binder_relevance nb); [discriminate|]. discriminate.
  - (* fix stuck *)
    destruct (img_fix_nth tb 0 mfix i d Ed) as (df' & Ed' & Er & Et). destruct (fd_rel_ok d) eqn:Hr.
    + destruct (IHa (ip_fix u _ _ _ _ _ Hp Ed Hr Ea)) as [IH]. constructor.
      rewrite img_spine_nonatom by (discriminate || reflexivity). rewrite img_fix_eq. apply wft_ne.
      destruct (Hneu _ _ _ Hp (nc_fix tb rd F _ _ _ _ _ Ed Hr Ea Hnc) IH) as [Hn|[Hk _]]; [|discriminate].
      eapply (wt_fix_stuck _ _ _ _ _ (df'.(B.rarg)) _ (img a)).
      * unfold tred_unfold. rewrite Ed'. reflexivity.
      * rewrite Er, nth_error_map, Ea. reflexivity.
      * exact Hn.
    + constructor. rewrite img_spine_nonatom by (discriminate || reflexivity). rewrite img_fix_eq. apply wft_ne.
      eapply (wt_fix_irrel _ _ _ _ _ (df'.(B.rarg)) _ (img a)).
      * unfold tred_unfold. rewrite Ed'. reflexivity.
      * rewrite Er, nth_error_map, Ea. reflexivity.
      * unfold tred_fix_relevance. rewrite Ed'. cbn. rewrite Et. unfold fd_rel_ok in Hr.
        destruct (itele_binder _ _) as [nb|]; cbn; [|discriminate].
        cbn in Hr. destruct (binder_relevance nb); discriminate.
  - (* proj *) destruct (IHx (ip_proj u _ _ _ Hp)) as [IH]. constructor.
    rewrite img_spine_nonatom by (discriminate || reflexivity). apply wft_ne. cbn [il_to_tterm].
    apply whne_app_gen; [|reflexivity|reflexivity].
    destruct (Hneu _ _ _ Hp (nc_proj tb rd F _ _ _ Hrh) IH) as [Hn|[_ (mfix' & idx & args' & E)]].
    + apply wt_proj. exact Hn.
    + rewrite E. apply wt_proj_cofix.
  - (* case *) destruct (IHx (ip_case u _ _ _ _ _ _ Hp)) as [IH].
    destruct (img_case_shape ci pars pr x brs) as (ci' & p' & brs' & E & Ei).
    destruct (Hcase _ _ _ _ _ _ _ Hp eq_refl) as (md & id & Hind & Hrel). rewrite <- Ei in Hind. constructor.
    rewrite img_spine_nonatom by (discriminate || reflexivity). apply wft_ne. rewrite E.
    apply whne_app_gen; [|reflexivity|reflexivity].
    destruct (snd (tb_ind_of tb (ci_ind_i ci))) eqn:Hfz.
    + eapply wt_case_irrel; eassumption.
    + destruct (Hneu _ _ _ Hp (nc_case tb rd F _ _ _ _ _ _ Hfz Hrh) IH) as [Hn|[Hk _]]; [|discriminate].
      eapply wt_case; eassumption.
Qed.

(** WP-D3: the readback's answer, back in Template syntax, is in
    [whnf_t] (with [trbw_hnf]: for [u = trbw v], [v] forced). *)
Theorem ihnf_whnf_t : ihnf rd F u -> ∥ whnf_t decls Γ (img u) ∥.
Proof. intros H. exact (ihnf_whnf_t_gen u (ip_refl u) H). Qed.

End Transfer.

(** The readback of a forced well-formed value (the run's result,
    [ILLazySound.whnf_sound]), in [whnf_t]. *)
Corollary trbw_whnf_t : forall decls Γ tb F mr glob v u,
  f_beta F = true -> f_zeta F = true -> f_fix F = true ->
  ILLazyInv.twf F (f_delta F) F mr glob v -> ILLazyInv.is_thunk v = false -> trbw v = Some u ->
  (forall c g args, inpos u c -> c = mkIApps (Iatom g) args -> f_delta F g = false ->
     atom_ok decls Γ tb (tb_atom_of tb g) args) ->
  (forall c na A B args, inpos u c -> c = mkIApps (Iprod na A B) args -> args = []) ->
  (forall c ci pars pr x brs args, inpos u c -> c = mkIApps (Icase ci pars pr x brs) args ->
     exists md id, tred_inductive decls (fst (tb_ind_of tb (ci_ind_i ci))) = Some (md, id) /\
       id.(E.ind_relevance) = (if snd (tb_ind_of tb (ci_ind_i ci)) then Irrelevant else Relevant)) ->
  (forall c k x, inpos u c -> nchild tb (mr_rd mr) F k c x -> whnf_t decls Γ (il_to_tterm tb 0 x) ->
     whne_t decls Γ (il_to_tterm tb 0 x) +
     (k = NKproj × ∑ mfix idx args, il_to_tterm tb 0 x = T.mkApps (T.tCoFix mfix idx) args)) ->
  ∥ whnf_t decls Γ (il_to_tterm tb 0 u) ∥.
Proof.
  intros decls Γ tb F mr glob v u Hb Hz Hf Hw Ht Hu H1 H2 H3 H4.
  apply (ihnf_whnf_t decls Γ tb (mr_rd mr) F u H1 H2 H3 H4). exact (trbw_hnf F F (f_delta F) F mr glob Hb Hz Hf (fun g H => H) eq_refl (fun p => eq_refl) v u Hw Ht Hu).
Qed.
