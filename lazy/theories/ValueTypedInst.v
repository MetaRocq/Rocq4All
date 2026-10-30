(** * W3i: the typed instance's row hypotheses, discharged from the front end

    The typed rows ([ValueTypedRowsEval], [ValueTypedRowsCase], [ValueTypedRowsIota]) and the
    typed values ([ValueTyped]) take as section hypotheses facts about the machine's code and
    readings.  This file proves them for the lazy front end's instance: the tables
    [ValueDepth.tb_at] of the program [reduce_front] produced, its leaf predicate
    [ValueDepth.L_at], readings and grules.

    1. [nmh_trans_at]: the front end's code has no marker heads, at any policy.
    2. ... *)

From Stdlib Require Import List Arith Lia Bool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Template Require Import Ast TemplateBasicAst AstUtils.
From IL2 Require Import IL.
From MetaRocq.Lazy Require Import LazyIndex LazyFront LazyAstLemmas LazyReflect.
Import ListNotations.

Set Default Goal Selector "!".
Open Scope bool_scope.

(** ** 1. No marker heads *)

Lemma nmh_mkIApps_intro f l : nmh f = true -> is_marker f = false -> forallb nmh l = true ->
  nmh (mkIApps f l) = true.
Proof.
  revert f; induction l as [|a l IH]; intros f hf hm hl; cbn in *; [exact hf|].
  apply andb_prop in hl as [ha hl]. apply IH; [cbn; rewrite hf, ha, hm; reflexivity|reflexivity|exact hl].
Qed.

Lemma nmh_delay π a p : nmh (delay π a p) = nmh p.
Proof. unfold delay. destruct (π a); reflexivity. Qed.

Lemma is_marker_mkIApps f l : is_marker f = false -> is_marker (mkIApps f l) = false.
Proof. revert f; induction l as [|a l IH]; intros f h; cbn; [exact h|apply IH; reflexivity]. Qed.

(** The top of a translation is never a marker: the front delays arguments, let definitions only. *)
Lemma is_marker_tr Σ tb lvl π : forall t d, is_marker (trans_at Σ tb lvl π d t) = false.
Proof.
  induction t; intros d; autorewrite with tr; try reflexivity; auto.
  - destruct (Nat.ltb _ _); reflexivity.
  - apply is_marker_mkIApps, IHt.
Qed.

Lemma forallb_combine {A B} (P : A * B -> bool) l1 l2 (Q1 : A -> Prop) (Q2 : B -> Prop) :
  Forall Q1 l1 -> Forall Q2 l2 -> (forall a b, Q1 a -> Q2 b -> P (a, b) = true) ->
  forallb P (combine l1 l2) = true.
Proof.
  intros h1; revert l2; induction h1 as [|a l1 ha h1 IH]; intros [|b l2] h2 hP; cbn; try reflexivity.
  inversion h2; subst. rewrite hP by assumption. cbn. now apply IH.
Qed.

Lemma nmh_ctx_trans (f : nat -> T.term -> il) np ctx : (forall d t, nmh (f d t) = true) ->
  forallb (fun d => match snd d with Some b => nmh b | None => true end) (ctx_trans f np ctx) = true.
Proof.
  intros H. induction ctx as [|[na [b|]] ctx IH]; [reflexivity| |]; unfold ctx_trans in *; cbn; rewrite ?H; exact IH.
Qed.

Lemma nmh_case_ctxs Σ tb lvl ci p brs :
  (forall l, lvl = S l -> forall d t, nmh (trans_at Σ tb l strict_policy d t) = true) ->
  Forall (forallb (fun d => match snd d with Some b => nmh b | None => true end)) (case_ctxs Σ tb lvl ci p brs).
Proof.
  intros H. unfold case_ctxs. destruct (case_view Σ ci p brs) as [ctxs|].
  - destruct lvl as [|l].
    + unfold names_ctxs. apply Forall_map_intro, Forall_forall. intros br _. apply forallb_forall.
      intros x hx. apply in_map_iff in hx as (na & <- & _). reflexivity.
    + apply Forall_map_intro, Forall_forall. intros ctx _. apply nmh_ctx_trans, (H l eq_refl).
  - unfold names_ctxs. apply Forall_map_intro, Forall_forall. intros br _. apply forallb_forall.
    intros x hx. apply in_map_iff in hx as (na & <- & _). reflexivity.
Qed.

Lemma nmh_case_pars (f : T.term -> il) p :
  Forall (fun x => nmh (f x) = true) (T.pparams p) ->
  (forall l, T.pinvert p = Some l -> Forall (fun x => nmh (f x) = true) l) ->
  forallb nmh (case_pars f p) = true.
Proof.
  intros hp hi. unfold case_pars. rewrite forallb_app, andb_true_iff. split.
  - apply forallb_forall. intros x hx. apply in_map_iff in hx as (a & <- & ha). eapply Forall_forall in hp; eauto.
  - destruct (T.pinvert p) as [l|] eqn:E; [|reflexivity]. specialize (hi l eq_refl).
    apply forallb_forall. intros x hx. apply in_map_iff in hx as (a & <- & ha). eapply Forall_forall in hi; eauto.
Qed.

Lemma fimp {A} (P Q : A -> Prop) l : Forall P l -> (forall x, P x -> Q x) -> Forall Q l.
Proof. intros h H. induction h; constructor; auto. Qed.

(** [nmh_trans_at]: the front end's code, at any policy, has no marker heads. *)
Lemma nmh_trans_at : forall lvl Σ tb π t d, nmh (trans_at Σ tb lvl π d t) = true.
Proof.
  induction lvl as [|l IHl]; intros Σ tb π t; induction t using ast_ind; intros d;
    autorewrite with tr; cbn [nmh]; rewrite ?nmh_delay, ?andb_true_r.
  all: try reflexivity.
  all: try solve [destruct (Nat.ltb _ _); reflexivity].
  all: try solve [rewrite ?andb_true_iff; repeat split; auto].
  all: lazymatch goal with
  | |- nmh (mkIApps _ _) = true =>
       apply nmh_mkIApps_intro; [auto|apply is_marker_tr|];
       apply forallb_forall; intros x hx; apply in_map_iff in hx as (a & <- & ha);
       rewrite nmh_delay; eapply Forall_forall in ha; [|eassumption]; auto
  | |- forallb _ (map _ _) = true =>
       apply forallb_forall; intros x hx; apply in_map_iff in hx as (df & <- & hdf);
       eapply Forall_forall in hdf; [|eassumption]; destruct hdf as [h1 h2]; cbn; rewrite h1, h2; reflexivity
  | |- _ => idtac
  end.
  all: rewrite !andb_true_iff; split; [split; [split|]|].
  all: try solve [auto].
  all: try solve [apply nmh_case_pars; [|intros li E];
         [eapply fimp; [eassumption|intros ? h; apply h]
         |match goal with Hi : forall l, T.pinvert _ = Some l -> _ |- _ => specialize (Hi li E) end;
          eapply fimp; [eassumption|intros ? h; apply h]]].
  all: eapply forallb_combine with
         (Q1 := fun ctx => forallb (fun d => match snd d with Some b => nmh b | None => true end) ctx = true)
         (Q2 := fun b => nmh b = true);
       [apply nmh_case_ctxs; intros l' E; try discriminate E; injection E as <-; intros; apply IHl
       |apply Forall_map_intro; eapply fimp; [eassumption|intros ? h; apply h]
       |intros ctx b h1 h2; cbn; rewrite h1, h2; reflexivity].
Qed.

(** ** 2. The instance's row hypotheses *)

From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICLiftSubst
  PCUICAlphaAdmissible PCUICGuard.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningEnvTyp.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require Import GIdx ILRed ILMachine ILLazyMachine.
From MetaRocq.Lazy Require Import LazyGuard Red1aNb ValueTyped ValueTypedRowsEval ValueTypedRowsCase ValueTypedRowsIota.
From MetaRocq.Lazy Require LazyFrontGrules LazyFrontFacts LazyFrontOk LazyFrontEnv ValueDepth StagedAgree LazyEngineTyped
  LazyFrontGrulesFacts LazyReadbackTrans LazyFrontLevel OriginSyntactic OriginTyped LazyFrontIx.
From MetaRocq.PCUIC Require Import PCUICSigmaCalculus PCUICClosed PCUICInstDef PCUICRenameDef PCUICUnivSubst
  PCUICEquality PCUICCases.
From MetaRocq.PCUIC.Conversion Require Import PCUICInstConv.
From MetaRocq.PCUIC.Conversion Require PCUICComputationalNormalSound.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations.
From MetaRocq.PCUIC.Conversion Require PCUICNormalSound.
Local Open Scope type_scope.

(** The parameter slots [case_view] substitutes, [lz_param_rels], lift over the indices. *)
Lemma subst_rels_lift ni np m t : closedn (m + np) t ->
  subst (map (fun k => tRel (ni + k)) (seq 0 np)) m t = lift ni m t.
Proof.
  intros hc. rewrite subst_inst, lift_rename, rename_inst.
  apply (PCUICInstConv.inst_ext_closed _ _ (m + np)); [|exact hc].
  intros x hx. unfold ren, lift_renaming. rewrite Upn_eq. unfold subst_consn, subst_compose.
  destruct (Nat.leb_spec m x) as [hl|hl].
  - rewrite nth_error_idsn_None by lia. rewrite idsn_length.
    rewrite nth_error_map, nth_error_seq.
    destruct (Nat.ltb_spec (x - m) np); [|lia].
    cbn. unfold shiftk. f_equal. lia.
  - rewrite idsn_lt by exact hl. reflexivity.
Qed.

Lemma lz_param_rels_trans np ni :
  LazyFront.lz_param_rels np ni = map trans (List.rev (map (fun k => tRel (ni + k)) (seq 0 np))).
Proof. unfold LazyFront.lz_param_rels. rewrite map_rev, map_map. reflexivity. Qed.

Lemma combine_nth_fst {A B} (l1 : list A) (l2 : list B) n a b :
  nth_error (combine l1 l2) n = Some (a, b) -> nth_error l1 n = Some a.
Proof.
  revert l2 n. induction l1 as [|x l1 IH]; intros [|y l2] [|n] e; cbn in e |- *; try discriminate.
  - injection e as -> _. reflexivity.
  - exact (IH _ _ e).
Qed.

(** [view_go]'s [n]-th context is its [n]-th branch's fields. *)
Lemma view_go_nth2 ind u md id pars : forall brs k ctxs n br ctx,
  LazyFrontOk.view_go ind u md id pars k brs = Some ctxs -> nth_error brs n = Some br ->
  nth_error ctxs n = Some ctx ->
  exists cd F, nth_error id.(Ast.Env.ind_ctors) (k + n) = Some cd /\
    LazyFront.lz_fields_context ind u md cd pars br.(Ast.bcontext) = Some F /\
    ctx = map (fun d => (d.(TemplateBasicAst.decl_name), d.(TemplateBasicAst.decl_body))) F.
Proof.
  induction brs as [|b brs IH]; intros k ctxs n br ctx E En Ec; [destruct n; discriminate|].
  cbn in E. destruct (nth_error _ k) as [cd|] eqn:Ecd; [|discriminate].
  destruct (LazyFront.lz_fields_context _ _ _ _ _ _) as [F|] eqn:EF; [|discriminate].
  destruct (LazyFrontOk.view_go _ _ _ _ _ _ brs) as [rest|] eqn:Er; [|discriminate].
  injection E as <-.
  destruct n as [|n]; cbn in En, Ec.
  - injection En as <-. injection Ec as <-. exists cd, F. rewrite Nat.add_0_r. auto.
  - destruct (IH (S k) rest n br ctx Er En Ec) as (cd' & F' & H1 & H2 & H3). exists cd', F'.
    rewrite <- Nat.add_succ_comm. auto.
Qed.

Lemma has_let_names (ctx : list (aname * option il)) names :
  map (fun d => (fst d, option_map strip (snd d))) ctx = map (fun na => (na, None)) names ->
  has_let ctx = false.
Proof.
  revert names. induction ctx as [|[na [b|]] ctx IH]; intros [|nm names] e; cbn in e |- *; try discriminate.
  - reflexivity.
  - injection e as _ e. exact (IH _ e).
Qed.

Lemma ctx_leaves_none f np na ctx : LazyFront.ctx_leaves f np ((na, None) :: ctx) = LazyFront.ctx_leaves f np ctx.
Proof. reflexivity. Qed.
Lemma ctx_leaves_some f np na b ctx :
  LazyFront.ctx_leaves f np ((na, Some b) :: ctx) = (f (#|ctx| + np)%nat b ++ LazyFront.ctx_leaves f np ctx)%list.
Proof. reflexivity. Qed.
Lemma ctx_trans_cons f np na b ctx :
  LazyFront.ctx_trans f np ((na, b) :: ctx) = (na, option_map (f (#|ctx| + np)%nat) b) :: LazyFront.ctx_trans f np ctx.
Proof. reflexivity. Qed.
Lemma length_ctx_trans f np ctx : #|LazyFront.ctx_trans f np ctx| = #|ctx|.
Proof. induction ctx as [|[na b] ctx IH]; [reflexivity|]. cbn. f_equal. exact IH. Qed.

Section Inst.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (decls : Ast.Env.global_declarations) (agree : StagedAgree.env_agree Σ.1.(declarations) decls).
Context (Γc : Ast.Env.context) (goal : Ast.term) (P0 : LazyFront.lazy_prog).
Hypothesis FF : LazyFrontFacts.front_facts decls Γc goal P0.

(** The instance's tables and leaves at a depth: [ValueInstance.vtbd]/[vL] (and VGInstance's) at a
    program [P] with [vp_P P = P0] and [vp_ctx P = Γc] are these, definitionally. *)
Definition itbd (d : nat) : LazyFront.tables := ValueDepth.tb_at (LazyFront.lp_tb P0) (LazyFront.lp_ngi P0) (d - #|Γc|).
Definition iLd (d : nat) : LazyFront.leaf -> Prop :=
  ValueDepth.L_at (LazyFrontFacts.tbl_mem (LazyFront.lp_lists P0)) (d - #|Γc|).

Local Abbreviation L0 := (LazyFrontFacts.tbl_mem (LazyFront.lp_lists P0)).
Local Abbreviation T0 := (LazyFront.lp_tb P0).
Local Abbreviation rd0 := (LazyFront.lp_rd P0).
Local Abbreviation mr0 := (LazyFront.lp_mr P0).
Local Abbreviation code_at := (ValueTyped.code_at decls itbd iLd).

Lemma iLd_nohyp n l : (forall j, l <> LazyFront.Latom (LazyFront.AHyp j)) -> iLd n l -> L0 l.
Proof. intros hn h. destruct l as [[j| | |]| | | | |]; try exact h. exfalso. exact (hn j eq_refl). Qed.

Lemma code_ctor_facts {Γ d r ind k u} : code_at Γ d (Ictor r) (tConstruct ind k u []) ->
  (r = LazyFront.tb_ctor T0 ind k u) /\ L0 (LazyFront.Lctor ind k u) /\ L0 (LazyFront.Lind ind false).
Proof.
  intros [e [hl _]]. unfold tsd in e. cbn [strip trans map Ast.mkApps] in e, hl. autorewrite with tr in e.
  injection e as ->. rewrite LazyReadbackTrans.lv_construct in hl.
  apply Forall_inv in hl as h1. apply Forall_inv_tail, Forall_inv in hl as h2.
  split; [reflexivity|]. split; eapply iLd_nohyp; try eassumption; intros j ej; discriminate.
Qed.

Lemma trans_minductive_npars kn md rmd : trans_minductive_body kn md = Some rmd ->
  Ast.Env.ind_npars rmd = ind_npars md.
Proof.
  unfold trans_minductive_body. destruct (map_option_out _); cbn; [|discriminate].
  intros e. injection e as <-. reflexivity.
Qed.

(** [ctor_shape_ok]: a typed constructor node is saturated at the machine's reading of its shape. *)
Theorem inst_ctor_shape_ok r : @ctor_shape_ok cf gc Σ decls itbd iLd r (mr_npars mr0 r) (mr_arity mr0 r).
Proof.
  intros Γ ind k u ts B hc ht.
  destruct (code_ctor_facts hc) as (-> & hmem & _).
  destruct (LazyFrontFacts.fo_mr_shape _ _ _ _ FF ind k u hmem) as [-> ->].
  destruct (inversion_tConstruct ht) as (md & id & cd & _ & decl & _ & _).
  rewrite (LazyEngineTyped.constructor_args_length wfΣ decl ht).
  destruct (StagedAgree.agree_declared_constructor wfΣ agree decl) as [rmd [hmd hlk]].
  unfold LazyFront.ctor_shape, LazyFront.lz_constructor.
  rewrite LazyFrontGrulesFacts.lz_inductive_template.
  unfold TemplateConversion.template_constructor in hlk.
  destruct (TemplateConversion.template_inductive decls ind) as [[md' id']|]; cbn in hlk |- *; [|discriminate].
  destruct (nth_error (Ast.Env.ind_ctors id') k); cbn in hlk |- *; [|discriminate].
  injection hlk as -> ->. cbn. rewrite (trans_minductive_npars _ _ _ hmd).
  destruct (on_declared_constructor decl) as [_ [cs onc]].
  rewrite (cstr_args_length (snd onc)). reflexivity.
Qed.

Lemma combine_nth_F2 {A B C} (R : A -> C -> Prop) (l1 : list A) (l2 : list B) (l3 : list C) n a b c :
  Forall2 R l1 l3 -> nth_error (combine l1 l2) n = Some (a, b) -> nth_error l3 n = Some c -> R a c.
Proof.
  intros h. revert l2 n. induction h as [|x z l1 l3 hxz h IH]; intros l2 n e1 e3.
  - destruct n; discriminate.
  - destruct l2 as [|y l2]; [destruct n; discriminate|]. destruct n as [|n]; cbn in e1, e3.
    + injection e1 as -> ->. injection e3 as ->. exact hxz.
    + exact (IH _ _ e1 e3).
Qed.

(** A case node's code: its [cinfo] is [cinfo_of] the term's, its inductive's leaf is in the
    tables, its branch contexts have the term's lengths. *)
Lemma code_case_facts {Γ d ci pars pr c brs ci0 p0 c0 brs0} :
  code_at Γ d (Icase ci pars pr c brs) (tCase ci0 p0 c0 brs0) ->
  ∑ fr, (ci_ind_i ci = LazyFront.tb_ind T0 ci0.(ci_ind) fr) × (ci_npar_i ci = ci0.(ci_npar))
    × L0 (LazyFront.Lind ci0.(ci_ind) fr)
    × (fr = false -> exists md id, LazyFront.lz_inductive decls ci0.(ci_ind) = Some (md, id)
                                   /\ Ast.Env.ind_relevance id = Relevant)
    × (forall n ctx b br0, nth_error brs n = Some (ctx, b) -> nth_error brs0 n = Some br0 ->
         #|ctx| = #|br0.(bcontext)|).
Proof.
  intros [e [hl _]]. unfold tsd in e. cbn [trans] in e, hl. rewrite LazyReflect.tr_case in e.
  cbn [strip] in e. injection e as eci _ _ _ ebrs.
  rewrite LazyFrontIx.lv_case_eq in hl.
  apply Forall_inv in hl.
  eexists. split; [|split; [|split; [|split]]].
  - rewrite eci. reflexivity.
  - rewrite eci. reflexivity.
  - eapply iLd_nohyp; [|exact hl]. intros j ej; discriminate.
  - unfold LazyFront.is_frozen. intros hf.
    destruct (LazyFront.case_view _ _ _ _) as [ctxs|] eqn:hv; [|discriminate].
    rewrite LazyReflect.case_view_go in hv.
    destruct (LazyFront.lz_inductive decls (ci_ind ci0)) as [[md id]|]; [|discriminate].
    exists md, id. split; [reflexivity|]. destruct (Ast.Env.ind_relevance id); [reflexivity|discriminate].
  - intros n ctx b br0 hn hn0.
    assert (h1 := f_equal (fun l => nth_error l n) ebrs). cbn beta in h1.
    rewrite nth_error_map, hn in h1. cbn in h1.
    assert (hn1 := f_equal (option_map (fun b : branch term => {| Ast.bcontext := map decl_name b.(bcontext);
      Ast.bbody := trans b.(bbody) |})) hn0). rewrite <- nth_error_map in hn1. cbn in hn1.
    pose proof (combine_nth_F2 _ _ _ _ n _ _ _ (LazyReflect.case_ctxs_lengths _ _ _ _ _ _) (eq_sym h1) hn1) as h2.
    cbn in h2. rewrite length_map, length_map in h2. exact h2.
Qed.

Lemma code_proj_facts {Γ d p c pr u pars sp c0} : code_at Γ d (Iproj p c) (tProj pr u pars sp c0) ->
  (p = LazyFront.tb_proj T0 pr) /\ L0 (LazyFront.Lproj pr) /\ L0 (LazyFront.Lind (proj_ind pr) false).
Proof.
  intros [e [hl _]]. unfold tsd in e. cbn [strip trans] in e, hl. rewrite LazyReflect.tr_proj in e.
  cbn [strip] in e. injection e as -> _. rewrite LazyReadbackTrans.lv_proj in hl.
  apply Forall_inv in hl as h1. apply Forall_inv_tail, Forall_inv in hl as h2.
  split; [reflexivity|]. split; eapply iLd_nohyp; try eassumption; intros j ej; discriminate.
Qed.

Lemma ind_eqb_inj {i b j c} : L0 (LazyFront.Lind i b) -> L0 (LazyFront.Lind j c) ->
  gidx_eqb (LazyFront.tb_ind T0 i b) (LazyFront.tb_ind T0 j c) = true -> i = j /\ b = c.
Proof. intros hi hj e. apply gidx_eqb_eq in e. exact (LazyFrontFacts.fo_ind_inj _ _ _ _ FF _ _ _ _ hi hj e). Qed.

(** [proj_ok], at the instance's readings. *)
Lemma inst_proj_ok p r : proj_ok decls itbd iLd (mr_rd mr0) p r.
Proof.
  intros Γ pr u pars sp ind k u' hp hc heq hk.
  destruct (code_proj_facts hp) as (-> & hlp & hli).
  destruct (code_ctor_facts hc) as (-> & hlc & hlci).
  rewrite (LazyFrontFacts.fo_mr _ _ _ _ FF) in heq, hk |- *.
  destruct (LazyFrontFacts.fo_ctor _ _ _ _ FF _ _ _ hlc) as [ec ek].
  destruct (LazyFrontFacts.fo_proj _ _ _ _ FF _ hlp) as (ep & en & ea).
  rewrite ec, ep in heq. destruct (ind_eqb_inj hlci hli heq) as [-> _].
  rewrite ek in hk. subst k. rewrite en, ea. repeat split.
Qed.

(** [iota_ok], at the instance's readings. *)
Section IotaLet.
Hypothesis HE : LazyFrontEnv.env_ok decls.

(** The fields [case_view] reads for a branch with names [Bc] of a constructor with branch context
    [C], the parameters the [np] slots above the [ni] indices. *)
Definition fields_of (np ni : nat) (u : Instance.t) (Bc C : context) : list (aname * option Ast.term) :=
  map (fun d : Ast.Env.context_decl => (d.(TemplateBasicAst.decl_name), d.(TemplateBasicAst.decl_body)))
    (trans_local (map2 set_binder_name (map decl_name Bc)
      (subst_context (map (fun k => tRel (ni + k)) (seq 0 np)) 0 (subst_instance u C)))).

Lemma fields_of_cons np ni u b Bc c C :
  fields_of np ni u (b :: Bc) (c :: C) =
  (decl_name b, option_map trans (option_map (subst (map (fun k => tRel (ni + k)) (seq 0 np)) #|C|)
     (option_map (subst_instance u) (decl_body c)))) :: fields_of np ni u Bc C.
Proof.
  unfold fields_of.
  change (subst_instance u (c :: C)) with (subst_instance u c :: subst_instance u C).
  rewrite subst_context_snoc. cbn [snoc map2 map trans_local]. f_equal.
  destruct c. cbn. rewrite Nat.add_0_r. now len.
Qed.

Lemma length_fields_of np ni u Bc C : #|Bc| = #|C| -> #|fields_of np ni u Bc C| = #|Bc|.
Proof. intros e. unfold fields_of, trans_local. rewrite !length_map, map2_length, length_map. all: len; lia. Qed.

Lemma ctx_rd_build Γ l np ni u : LazyFront.front_level decls = S l ->
  forall Bc C ctx, All2 eq_decl_upto_names Bc C -> closedn_ctx np Bc ->
  map (fun d => (fst d, option_map strip (snd d))) ctx =
    LazyFront.ctx_trans (LazyFront.trans_at decls (itbd #|Γ|) l LazyFront.strict_policy) (np + ni)
      (fields_of np ni u Bc C) ->
  forallb (fun d => match snd d with Some b => nmh b | None => true end) ctx = true ->
  Forall (iLd #|Γ|) (LazyFront.ctx_leaves (LazyFront.leaves_at l decls) (np + ni) (fields_of np ni u Bc C)) ->
  (forall pre na b post, fields_of np ni u Bc C = pre ++ (na, Some b) :: post -> LazyFrontEnv.below decls l b = true) ->
  ctx_rd decls itbd iLd Γ (np + ni) ni ctx (subst_instance u Bc).
Proof.
  intros hl Bc C ctx hal. revert ctx.
  induction hal as [|b c Bc C hbc hal IH]; intros ctx hcl hst hn hlv hbl.
  - destruct ctx as [|x ctx]; [exact I|]. cbn in hst. discriminate.
  - rewrite closedn_ctx_cons in hcl. apply andb_prop in hcl as [hcl hcd].
    rewrite fields_of_cons in hst, hlv, hbl.
    change ((b :: Bc)@[u]) with (b@[u] :: Bc@[u]).
    destruct ctx as [|[na0 o] ctx]; [discriminate|].
    rewrite ctx_trans_cons in hst. cbn [map fst snd] in hst. injection hst as e1 e2 e3.
    cbn [forallb fst snd] in hn. apply andb_prop in hn as [hn1 hn].
    destruct hbc as [na na' s T _|na na' s X T _]; cbn in e2.
    + destruct o; [discriminate|]. cbn [ctx_rd]. split; [reflexivity|].
      apply IH; auto.
      * intros pre na1 b1 post e. exact (hbl ((_, None) :: pre) na1 b1 post ltac:(rewrite e; reflexivity)).
    + destruct o as [bd|]; [|discriminate]. injection e2 as e2.
      cbn -[LazyFront.ctx_leaves LazyFront.leaves_at trans subst subst_instance iLd fields_of length] in hlv, hbl.
      pose proof (All2_length hal) as elen.
      rewrite length_fields_of in e2 by exact elen. rewrite <- elen in e2.
      rewrite ctx_leaves_some in hlv. apply Forall_app in hlv as [hlv1 hlv].
      rewrite length_fields_of, <- elen in hlv1 by exact elen.
      pose proof (hbl [] _ _ _ eq_refl) as hb0. cbn in hb0. rewrite <- elen in hb0.
      cbn in hcd. apply andb_prop in hcd as [hcX _].
      assert (ex : subst (map (fun k => tRel (ni + k)) (seq 0 np)) #|Bc| X@[u] = lift ni #|Bc| X@[u]).
      { apply subst_rels_lift. rewrite closedn_subst_instance, Nat.add_comm. exact hcX. }
      rewrite ex in e2, hlv1, hb0.
      cbn [ctx_rd]. change (decl_body (vdef na s X T)@[u]) with (Some X@[u]). cbn iota beta.
      replace #|Bc@[u]| with #|Bc| by now len.
      split; [split; [|split]|].
      * unfold ValueTyped.tsd. rewrite hl.
        rewrite (LazyFrontLevel.trans_level_stable decls HE _ l (S l) (le_S _ _ (le_n _)) _ _ _ hb0). exact e2.
      * rewrite hl. rewrite (LazyFrontLevel.leaves_level_stable decls HE l (S l) (le_S _ _ (le_n _)) _ _ hb0).
        exact hlv1.
      * exact hn1.
      * apply IH; auto.
        intros pre na1 b1 post e. exact (hbl ((_, Some _) :: pre) na1 b1 post ltac:(rewrite e; reflexivity)).
Qed.

Lemma code_case_ctx_rd {Γ d ci pars pr c brs ci0 p0 c0 brs0 k ctx b Γ' U br0} :
  code_at Γ d (Icase ci pars pr c brs) (tCase ci0 p0 c0 brs0) ->
  nth_error brs k = Some (ctx, b) -> Σ ;;; Γ' |- tCase ci0 p0 c0 brs0 : U -> has_let ctx = true ->
  nth_error brs0 k = Some br0 ->
  ctx_rd decls itbd iLd Γ (#|p0.(pparams)| + #|p0.(pindices)|) #|p0.(pindices)| ctx (br0.(bcontext))@[p0.(puinst)].
Proof.
  intros [e [hlv hnm]] hbr ht hhl hb0.
  unfold ValueTyped.tsd in e. cbn [trans] in e, hlv.
  rewrite LazyReflect.tr_case in e. cbn [strip] in e. injection e as _ _ _ _ ebrs.
  assert (h1 := f_equal (fun l => nth_error l k) ebrs). cbn beta in h1.
  rewrite nth_error_map, hbr in h1. cbn [option_map] in h1.
  apply eq_sym, combine_nth_fst in h1.
  unfold LazyReflect.case_ctxs in h1.
  destruct (LazyFront.case_view _ _ _ _) as [ctxs|] eqn:hv.
  2:{ unfold LazyReflect.names_ctxs in h1. rewrite nth_error_map in h1.
      match type of h1 with option_map _ ?o = Some _ => destruct o end; cbn in h1; [|discriminate]. injection h1 as h1.
      rewrite (has_let_names _ _ (eq_sym h1)) in hhl. discriminate. }
  destruct (LazyFront.front_level decls) as [|l] eqn:hl.
  { unfold LazyFront.front_level in hl. discriminate. }
  rewrite nth_error_map in h1. destruct (nth_error ctxs k) as [ctxk|] eqn:hck; cbn in h1; [|discriminate].
  injection h1 as ectx. cbn [fst] in ectx.
  (* the leaves and the level of the read fields *)
  assert (hbt := LazyFrontEnv.below_top decls (trans (tCase ci0 p0 c0 brs0))).
  change (S #|decls|) with (LazyFront.front_level decls) in hbt. rewrite hl in hbt.
  rewrite LazyFrontIx.lv_case_eq, hv in hlv. try rewrite hl in hlv.
  assert (hcond : (if LazyFrontEnv.is_declared_ind decls (ci_ind ci0)
     then Nat.ltb (LazyFrontEnv.ilev decls (inductive_mind (ci_ind ci0))) (S l) else true) = true).
  { cbn [trans] in hbt. unfold LazyFrontEnv.below in hbt. cbn [LazyFrontEnv.hered LazyFrontEnv.below_node andb] in hbt.
    apply andb_prop in hbt as [h _]; exact h. }
  destruct (LazyFrontLevel.view_below decls HE _ _ _ _ _ hcond hv) as [k0 [ek0 hbel]].
  injection ek0 as <-.
  rewrite LazyFrontOk.case_view_go in hv.
  destruct (TemplateRed.tred_inductive decls (ci_ind ci0)) as [[md' id']|] eqn:hti; [|discriminate].
  destruct (Ast.Env.ind_relevance id'); [|discriminate].
  assert (hb1 := f_equal (option_map (fun b : branch term => {| Ast.bcontext := map decl_name b.(bcontext);
      Ast.bbody := trans b.(bbody) |})) hb0). rewrite <- nth_error_map in hb1. cbn in hb1.
  destruct (view_go_nth2 _ _ _ _ _ _ _ _ _ _ _ hv hb1 hck) as [cd [F [hcd [hF ->]]]].
  destruct (OriginSyntactic.tred_inductive_trans agree hti) as [md [id [hd [block hid]]]].
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.annotated_case_parts ht) as [ps [md2 [id2 [hd2 [hp [hc [hs [_ hb]]]]]]]].
  destruct (OriginTyped.declared_inductive_unique wfΣ hd hd2) as [<- <-].
  destruct (All2i_nth_error_r _ _ _ _ _ _ hb hb0) as [cd0 [hcd0 [alpha _]]].
  destruct (OriginSyntactic.tred_translated_body _ _ _ _ _ _ hid) as [ectors _].
  cbn [Nat.add] in hcd. rewrite ectors, nth_error_map, hcd0 in hcd. cbn in hcd. injection hcd as <-.
  rewrite LazyFront.lz_fields_context_eq in hF. cbn [LazyFrontLevel.T.pparams LazyFront.T.pparams] in hF.
  rewrite lz_param_rels_trans in hF.
  apply (OriginSyntactic.tred_branch_context_trans block) in hF.
  assert (hlk : Forall (iLd #|Γ|) (LazyFront.ctx_leaves (LazyFront.leaves_at l decls)
     (#|map trans (pparams p0)| + #|map trans (pindices p0)|)
     (map (fun d : Ast.Env.context_decl => (d.(TemplateBasicAst.decl_name), d.(TemplateBasicAst.decl_body))) F))).
  { rewrite Forall_forall in hlv |- *. intros x hx. apply hlv. right; right.
    rewrite !in_app_iff. do 5 right. apply in_concat. eexists. split; [apply in_map, (nth_error_In _ _ hck)|exact hx]. }
  assert (hnc : forallb (fun d => match snd d with Some b => nmh b | None => true end) ctx = true).
  { cbn [nmh] in hnm. apply andb_prop in hnm as [_ hbrs]. eapply forallb_forall in hbrs; [|eapply nth_error_In, hbr].
    cbn in hbrs. apply andb_prop in hbrs as [h _]; exact h. }
  assert (efl : map (fun d : Ast.Env.context_decl => (d.(TemplateBasicAst.decl_name), d.(TemplateBasicAst.decl_body))) F =
     fields_of #|pparams p0| #|pindices p0| (puinst p0) (bcontext br0) (cstr_branch_context ci0 md cd0)).
  { rewrite hF. unfold fields_of, case_branch_context_gen, pre_case_branch_context_gen, inst_case_context.
    rewrite List.rev_involutive. unfold LazyFront.case_indices. cbn [Ast.bcontext Ast.pinvert Ast.puinst]. rewrite !length_map. reflexivity. }
  rewrite !length_map in ectx, hlk.
  match type of ectx with LazyFront.ctx_trans _ _ ?X = _ => replace X with
    (fields_of #|pparams p0| #|pindices p0| (puinst p0) (bcontext br0) (cstr_branch_context ci0 md cd0)) in ectx by exact (eq_sym efl) end.
  match type of hlk with Forall _ (LazyFront.ctx_leaves _ _ ?X) => replace X with
    (fields_of #|pparams p0| #|pindices p0| (puinst p0) (bcontext br0) (cstr_branch_context ci0 md cd0)) in hlk by exact (eq_sym efl) end.
  apply (ctx_rd_build Γ l _ _ _ hl _ _ ctx alpha).
  - exact (ValueTypedRowsIota.case_branch_facts wfΣ ht hb0).2.
  - symmetry. exact ectx.
  - exact hnc.
  - exact hlk.
  - intros pre na b' post e. eapply hbel; [eapply nth_error_In, hck|]. etransitivity; [exact efl|exact e].
Qed.

Lemma inst_iota_ok : iota_ok (Σ := Σ) decls itbd iLd mr0.
Proof.
  intros Γ d ci pars pr c brs ci0 p0 c0 brs0 r ind k u ctx b hcase hc heq hbr.
  destruct (code_case_facts hcase) as (fr & eci & enp & hli & hrel & hlen).
  destruct (code_ctor_facts hc) as (-> & hlc & hlci).
  rewrite (LazyFrontFacts.fo_mr _ _ _ _ FF) in heq, hbr |- *.
  destruct (LazyFrontFacts.fo_ctor _ _ _ _ FF _ _ _ hlc) as [ec ek].
  rewrite ec, eci in heq. destruct (ind_eqb_inj hlci hli heq) as [-> <-].
  rewrite ek in hbr |- *.
  split; [reflexivity|]. split; [reflexivity|]. split; [exact enp|]. split.
  - intros md id hd. destruct (hrel eq_refl) as (md' & id' & elz & erel).
    rewrite LazyFrontGrulesFacts.lz_inductive_template in elz.
    destruct (StagedAgree.agree_declared_inductive_sum wfΣ agree hd) as [(rmd & rid & (_ & et) & ei)|pend].
    + rewrite ei in elz. injection elz as _ <-. unfold trans_one_ind_body in et.
      destruct (ind_kelim id); [|discriminate]. injection et as <-. exact erel.
    + rewrite (StagedAgree.pending_inductive_none pend) in elz. discriminate.
  - split.
    + intros br0 hb0. exact (hlen _ _ _ _ hbr hb0).
    + intros Γ' U ht hhl br0 hb0. exact (code_case_ctx_rd hcase hbr ht hhl hb0).
Qed.

End IotaLet.

(** [hNoBad]: no table holds [Lbad]. *)
Lemma inst_hNoBad n : ~ iLd n LazyFront.Lbad.
Proof. intros h. exact h. Qed.

(** [HδInd]: an inductive's atom has no δ. *)
Lemma inst_HδInd {Γ g ind u} : code_at Γ 0 (Iatom g) (tInd ind u []) -> f_delta (LazyFront.lp_F P0) g = false.
Proof.
  intros [e [hl _]]. unfold tsd in e. cbn [strip trans map Ast.mkApps] in e, hl. autorewrite with tr in e.
  injection e as ->. rewrite LazyReadbackTrans.lv_ind in hl. apply Forall_inv in hl.
  eapply iLd_nohyp in hl; [|intros j ej; discriminate].
  cbn [itbd ValueDepth.tb_at LazyFront.tb_atom].
  rewrite (LazyFrontFacts.fo_delta _ _ _ _ FF _ hl). reflexivity.
Qed.

(** [tblock_ok]: a typed block's ghost parameters are [np] codes. *)
Lemma inst_tblock_ok {Γ v t A} : vty Σ decls itbd iLd Γ v t A -> tblock_ok v.
Proof. intros hv. destruct v; cbn; trivial. exact (vty_block_np decls itbd iLd hv). Qed.

(** [sing_ok], at the front end's grules (and vacuously at [gr_none]). *)
Lemma inst_sing_ok F : @sing_ok Σ decls itbd iLd F (LazyFrontGrules.front_grules decls (LazyFront.lp_lists P0)).
Proof.
  intros Γ d ci pars pr c brs ci0 p0 c0 brs0 nidx b md id hcase hs hd.
  destruct (code_case_facts hcase) as (fr & eci & _ & hli & _ & _).
  assert (hd' : declared_inductive Σ (fst (LazyFront.tb_ind_of (LazyFront.lazy_tables (LazyFront.lp_lists P0)) (ci_ind_i ci))) md id).
  { rewrite <- (LazyFrontFacts.fo_tb _ _ _ _ FF), eci, (LazyFrontFacts.fo_inv _ _ _ _ FF _ hli). exact hd. }
  pose proof (LazyFrontGrulesFacts.front_sing_fires_declared wfΣ agree _ F ci brs nidx b md id hs hd')
    as (_ & _ & _ & hirr & hcd & hel & _ & _ & hn).
  split; [exact hirr|]. split; [|split; [exact hel|exact hn]].
  destruct (ind_ctors id) as [|cd [|]] eqn:ec.
  - exfalso. destruct hcd as [? [e _]]. discriminate e.
  - exists cd. split; [reflexivity|]. destruct hcd as [? [e ha]]. injection e as <-. exact ha.
  - exfalso. destruct hcd as [? [e _]]. discriminate e.
Qed.

Lemma inst_sing_ok_none F : @sing_ok Σ decls itbd iLd F gr_none.
Proof.
  intros Γ d ci pars pr c brs ci0 p0 c0 brs0 nidx b md id _ hs. exfalso. unfold sing_fires in hs.
  destruct (f_iota F); [|discriminate]. destruct (ci_rel_i ci); discriminate.
Qed.

(** *** The global slots ([Hgcode], [HδInd]'s δ-on twin)

    A global's slot code strips to its strict code. *)
Lemma strip_gcode g : strip (LazyFront.lp_gcode P0 g) = LazyFront.lp_glob P0 g.
Proof.
  rewrite (LazyFrontFacts.fo_gcode _ _ _ _ FF), (LazyFrontFacts.fo_glob _ _ _ _ FF).
  destruct (LazyFront.lp_body P0 g); [apply LazyReflect.strip_tr|reflexivity].
Qed.

Lemma nmh_gcode g : nmh (LazyFront.lp_gcode P0 g) = true.
Proof.
  rewrite (LazyFrontFacts.fo_gcode _ _ _ _ FF). destruct (LazyFront.lp_body P0 g); [apply nmh_trans_at|reflexivity].
Qed.

(** The front end's invariant at the loaded context ([ValueInstance.f_HE]/[f_FO]) and a PCUIC
    context [Γ0] it translates. *)
Section Gcode.
Hypothesis HE : LazyFrontEnv.env_ok decls.
Hypothesis FO0 : LazyFrontOk.front_ok decls Γc (LazyFront.front_level decls) T0 rd0 (LazyFront.lp_glob P0)
  (LazyFront.lp_F P0) (LazyFront.lp_body P0) L0.
Variable Γ0 : context.
Hypothesis Ec : trans_local Γ0 = Γc.

(** The invariant at every assumption extension, read with the depth tables. *)
Lemma front_ok_ext Δ : Forall (fun d => decl_body d = None) Δ ->
  LazyFrontOk.front_ok decls (trans_local (Γ0 ,,, Δ)) (LazyFront.front_level decls) (itbd #|Γ0 ,,, Δ|) rd0
    (LazyFront.lp_glob P0) (LazyFront.lp_F P0) (LazyFront.lp_body P0) (iLd #|Γ0 ,,, Δ|).
Proof.
  intros HΔ. unfold itbd, iLd.
  replace (#|Γ0 ,,, Δ| - #|Γc|) with #|trans_local Δ|
    by (rewrite <- Ec; unfold trans_local; rewrite app_context_length, !length_map; lia).
  rewrite (LazyFront.lp_ngi_eq P0).
  replace (trans_local (Γ0 ,,, Δ)) with (trans_local Δ ++ Γc) by (rewrite <- Ec; unfold trans_local, app_context; symmetry; apply map_app).
  apply (ValueDepth.front_ok_at decls Γc _ _ _ _ _ _ L0 (LazyFront.lp_ng P0) HE FO0
    (LazyFrontFacts.fo_atom_lt _ _ _ _ FF)).
  - intros g hg. rewrite (LazyFrontFacts.fo_body _ _ _ _ FF).
    destruct (Nat.ltb_spec (gidx_to_nat g) (LazyFront.lp_ng P0)); [lia|reflexivity].
  - reflexivity.
  - unfold trans_local. induction HΔ as [|d Δ hd _ IH]; cbn; constructor; [|exact IH]. cbn. rewrite hd. reflexivity.
Qed.

(** [Hgcode], corrected: [Γ] an assumption extension of the loaded context (the planned
    statement, over every [Γ], is false at a [tRel]: [Γ]'s let need not be the loaded one). *)
Lemma inst_Hgcode Δ (HΔ : Forall (fun d => decl_body d = None) Δ) {g t A} :
  f_delta (LazyFront.lp_F P0) g = true -> is_atom_term t = true -> code_at (Γ0 ,,, Δ) 0 (Iatom g) t ->
  Σ ;;; Γ0 ,,, Δ |- t : A ->
  ∑ t1, reds_nb Σ (Γ0 ,,, Δ) t t1 × code_at (Γ0 ,,, Δ) 0 (LazyFront.lp_gcode P0 g) t1.
Proof.
  intros hδ hat [e [hl _]] ht.
  pose proof (LazyFrontOk.fo_leaf _ _ _ _ _ _ _ _ _ (front_ok_ext Δ HΔ)) as hok.
  set (Γ := Γ0 ,,, Δ) in *.
  assert (hgo : forall a t1, g = LazyFront.tb_atom (itbd #|Γ|) a -> iLd #|Γ| (LazyFront.Latom a) ->
            Some (trans t1) = LazyFront.atom_body decls (trans_local Γ) a ->
            code_at Γ 0 (LazyFront.lp_gcode P0 g) t1).
  { intros a t1 -> ha hb. destruct (hok _ ha) as [_ [_ hv]]. destruct (hv _ (eq_sym hb)) as (hg & _ & hlv & _).
    split; [|split; [exact hlv|apply nmh_gcode]].
    rewrite strip_gcode, hg. reflexivity. }
  assert (hdl : forall a, g = LazyFront.tb_atom (itbd #|Γ|) a -> iLd #|Γ| (LazyFront.Latom a) ->
            LazyFront.atom_body decls (trans_local Γ) a <> None).
  { intros a -> ha hb. destruct (hok _ ha) as [_ [hd _]]. rewrite hd, hb in hδ. discriminate. }
  destruct t as [n| | | | | | | |c u| | | | | | |]; try discriminate hat;
    unfold tsd in e; cbn [strip trans] in e, hl; autorewrite with tr in e; injection e as ->.
  - rewrite LazyReadbackTrans.lv_rel in hl. apply Forall_inv in hl. rewrite Nat.sub_0_r in hl.
    assert (ea : (if n - 0 <? #|Γ| - #|Γc| then gidx_add_nat (LazyFront.lp_ngi P0) (#|Γ| - #|Γc| - 1 - (n - 0))
                  else LazyFront.tb_atom T0 (LazyFront.AHyp (n - 0 - (#|Γ| - #|Γc|))))
                 = LazyFront.tb_atom (itbd #|Γ|) (LazyFront.AHyp n)) by (rewrite Nat.sub_0_r; reflexivity).
    specialize (hdl _ ea hl). specialize (fun t1 => hgo _ t1 ea hl).
    cbn [LazyFront.atom_body] in hdl, hgo. unfold trans_local in hdl, hgo. rewrite nth_error_map in hdl, hgo.
    destruct (nth_error Γ n) as [decl|] eqn:hn; [|contradiction].
    cbn in hdl, hgo. destruct (decl_body decl) as [b|] eqn:hb; [|contradiction].
    exists (lift0 (S n) b). split; [exact (rel_reds hn hb)|]. apply hgo. cbn.
    rewrite TemplateConversionFoundations.TemplateConversionTranslation.trans_lift. reflexivity.
  - rewrite LazyReadbackTrans.lv_sort in hl. apply Forall_inv in hl. exfalso. exact (hdl (LazyFront.ASort _) eq_refl hl eq_refl).
  - rewrite LazyReadbackTrans.lv_const in hl. apply Forall_inv in hl.
    specialize (hdl (LazyFront.AConst _ _) eq_refl hl). specialize (fun t1 => hgo (LazyFront.AConst _ _) t1 eq_refl hl). cbn [LazyFront.atom_body] in hdl, hgo.
    destruct (PCUICNormalSound.inversion_Const_parts ht) as [decl [hd _]].
    rewrite LazyFrontGrulesFacts.lz_lookup_template, (StagedAgree.agree_declared_constant wfΣ agree _ _ hd) in hdl, hgo.
    cbn in hdl, hgo. destruct (cst_body decl) as [b|] eqn:hb; [|contradiction].
    exists b@[u]. split; [exact (delta_reds hd hb)|]. apply hgo.
    rewrite TemplateConversionFoundations.TemplateConversionTranslation.trans_subst_instance. reflexivity.
Qed.

End Gcode.

End Inst.

(** ** 3. The loaded instance: [front_facts], [front_ok] and [env_ok] from the engine's front end *)

Section Loaded.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  {decls : Ast.Env.global_declarations} (agree : StagedAgree.env_agree Σ.1.(declarations) decls).
Variables (n : nat) (Γ0 : context) (goal : Ast.term) (P0 : LazyFront.lazy_prog).
Hypothesis Er : LazyEngine.reduce_front n decls (trans_local Γ0) goal = Some P0.
Hypothesis wfΓ0 : wf_local Σ Γ0.

Lemma loaded_FF : LazyFrontFacts.front_facts decls (trans_local Γ0) goal P0.
Proof. exact (LazyEngineProofs.reduce_front_facts _ _ _ _ _ Er). Qed.

Lemma loaded_EF : LazyFrontOk.env_front decls (trans_local Γ0).
Proof. exact (LazyEngineImpl.front_env wfΣ agree (LazyEngineImpl.EnvRawWf.env_raw_of wfΣ agree) Γ0 wfΓ0). Qed.

(** [env_ok]. *)
Lemma inst_env_ok : LazyFrontEnv.env_ok decls.
Proof. exact (LazyFrontOk.env_front_env_ok _ _ loaded_EF). Qed.

Lemma loaded_FO : LazyFrontOk.front_ok decls (trans_local Γ0) (LazyFront.front_level decls) (LazyFront.lp_tb P0)
  (LazyFront.lp_rd P0) (LazyFront.lp_glob P0) (LazyFront.lp_F P0) (LazyFront.lp_body P0)
  (LazyFrontFacts.tbl_mem (LazyFront.lp_lists P0)).
Proof. exact (LazyEngineProofs.reduce_front_ok _ _ _ _ _ loaded_EF Er). Qed.

(** [Hgcode] at the loaded instance, over assumption extensions [Γ0 ,,, Δ]. *)
Lemma loaded_Hgcode Δ (HΔ : Forall (fun d => decl_body d = None) Δ) {g t A} :
  f_delta (LazyFront.lp_F P0) g = true -> is_atom_term t = true ->
  ValueTyped.code_at decls (itbd (trans_local Γ0) P0) (iLd (trans_local Γ0) P0) (Γ0 ,,, Δ) 0 (Iatom g) t ->
  Σ ;;; Γ0 ,,, Δ |- t : A ->
  ∑ t1, reds_nb Σ (Γ0 ,,, Δ) t t1 ×
    ValueTyped.code_at decls (itbd (trans_local Γ0) P0) (iLd (trans_local Γ0) P0) (Γ0 ,,, Δ) 0 (LazyFront.lp_gcode P0 g) t1.
Proof. exact (inst_Hgcode wfΣ decls agree (trans_local Γ0) goal P0 loaded_FF inst_env_ok loaded_FO Γ0 eq_refl Δ HΔ). Qed.

(** [iota_ok] at the loaded instance ([env_ok] discharged). *)
Lemma loaded_iota_ok : iota_ok (Σ := Σ) decls (itbd (trans_local Γ0) P0) (iLd (trans_local Γ0) P0) (LazyFront.lp_mr P0).
Proof. exact (inst_iota_ok wfΣ decls agree (trans_local Γ0) goal P0 loaded_FF inst_env_ok). Qed.

End Loaded.

(** ** 4. [ValueTypedMain] at the loaded instance

    [ValueTypedMain]'s theorems with every row hypothesis ([hNoBad], [hshape], [hproj], [hiota],
    [Hgcode], [HδInd]) discharged from [reduce_front … = Some P0] and [wf_local Σ Γ0], at the
    instance's tables [itbd (trans_local Γ0) P0], leaves [iLd (trans_local Γ0) P0], readings
    [lp_mr P0] and gcode [lp_gcode P0].  The machine flags [F] are any flags whose δ is below the
    program's ([HFle]); W1's [HFt_d]/[HFt_r]/[HdA] remain (section [LoadedMain]) and are discharged
    for the engine's two runs in section [LoadedRuns]. *)

From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From IL2 Require Import IL ILRed ILLazyInv ILLazyTyped.
From Stdlib Require Import Relations.
From MetaRocq.Lazy Require ValueTypedMain ValueOrigin LazyEngine.

Section LoadedMain.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) {decls : Ast.Env.global_declarations} (agree : StagedAgree.env_agree Σ.1.(declarations) decls).
Variables (n : nat) (Γ0 : context) (goal : Ast.term) (P0 : LazyFront.lazy_prog).
Hypothesis Er : LazyEngine.reduce_front n decls (trans_local Γ0) goal = Some P0.
Hypothesis wfΓ0 : wf_local Σ Γ0.

Local Abbreviation ltbd := (itbd (trans_local Γ0) P0).
Local Abbreviation lLd := (iLd (trans_local Γ0) P0).
Local Abbreviation mr0 := (LazyFront.lp_mr P0).
Local Abbreviation vty := (ValueTyped.vty Σ decls ltbd lLd).
Local Abbreviation vtys := (ValueTyped.vtys Σ decls ltbd lLd).
Local Abbreviation code_at := (ValueTyped.code_at decls ltbd lLd).
Local Abbreviation ceval := (ValueTypedRowsEval.ceval (Σ := Σ) decls ltbd lLd).
Local Abbreviation capply := (ValueTypedRowsEval.capply (Σ := Σ) decls ltbd lLd).
Local Abbreviation conv Γ t u A := (cumulSpec0 typing Σ Γ Conv t u A).

Variables (F : flags) (dA : gidx -> bool) (Ft : flags) (glob : gidx -> il).
Hypothesis HFle : forall g, f_delta F g = true -> f_delta (LazyFront.lp_F P0) g = true.
Hypothesis HFt_d : forall g, f_delta F g = true -> f_delta Ft g = true.
Hypothesis HFt_r : forall t u, ired_nb (mr_rd mr0) glob F t u -> ired_nb (mr_rd mr0) glob Ft t u.
Hypothesis HdA : forall g, f_delta F g = false -> dA g = false.

Local Abbreviation twf := (ILLazyInv.twf_nb F dA Ft mr0 glob).
Local Abbreviation gtab_ok := (ILLazyInv.gtab_ok_nb F dA Ft mr0 glob).
Local Abbreviation eval := (ILLazyMachine.eval F mr0 gr_none hk_none).
Local Abbreviation apply := (ILLazyMachine.apply F mr0 gr_none hk_none).
Local Abbreviation whnf := (ILLazyMachine.whnf F mr0 gr_none hk_none).
Local Abbreviation gtyped_at := (ValueTypedMain.gtyped_at (Σ := Σ) decls ltbd lLd).

Let FF := loaded_FF n Γ0 goal P0 Er.
Let lNoBad : forall k, ~ lLd k LazyFront.Lbad := inst_hNoBad (trans_local Γ0) P0.
Let lshape r : ctor_shape_ok (Σ := Σ) decls ltbd lLd r (mr_npars mr0 r) (mr_arity mr0 r) :=
  inst_ctor_shape_ok wfΣ decls agree (trans_local Γ0) goal P0 FF r.
Let lproj p r : proj_ok decls ltbd lLd (mr_rd mr0) p r := inst_proj_ok decls (trans_local Γ0) goal P0 FF p r.
Let liota : iota_ok (Σ := Σ) decls ltbd lLd mr0 := loaded_iota_ok wfΣ agree n Γ0 goal P0 Er wfΓ0.

Lemma loaded_Hgcode_F Δ : Forall (fun d => decl_body d = None) Δ ->
  forall g t A, f_delta F g = true -> is_atom_term t = true ->
  code_at (Γ0 ,,, Δ) 0 (Iatom g) t -> Σ ;;; Γ0 ,,, Δ |- t : A ->
  ∑ t1, reds_nb Σ (Γ0 ,,, Δ) t t1 × code_at (Γ0 ,,, Δ) 0 (LazyFront.lp_gcode P0 g) t1.
Proof.
  intros hΔ g t A hd. exact (loaded_Hgcode wfΣ agree n Γ0 goal P0 Er wfΓ0 Δ hΔ (HFle g hd)).
Qed.

Lemma loaded_HδInd_F Γ g ind u : code_at Γ 0 (Iatom g) (tInd ind u []) -> f_delta F g = false.
Proof.
  intros hc. destruct (f_delta F g) eqn:hd; [|reflexivity].
  pose proof (h := HFle g hd). rewrite (inst_HδInd decls (trans_local Γ0) goal P0 FF hc) in h. discriminate.
Qed.

Section AtGamma.
Context (Γ : context).

Theorem loaded_vt_eval m G t env args T R : gtab_ok G -> Forall twf env -> Forall twf args ->
  iclosed (length env) t = true -> ifix_ok t = true -> gtyped_at Γ G ->
  ceval Γ t env args T R -> eval m G t env args <> Tbot ->
  ∑ t', vty Γ (eval m G t env args) t' R × conv Γ T t' R.
Proof. exact (ValueTypedMain.vt_eval wfΣ hInj decls ltbd lLd lNoBad F mr0 lshape lproj liota dA Ft glob HFt_r Γ m G t env args T R). Qed.

Theorem loaded_vt_apply m G v args T R : gtab_ok G -> twf v -> Forall twf args -> gtyped_at Γ G ->
  capply Γ v args T R -> apply m G v args <> Tbot ->
  ∑ t', vty Γ (apply m G v args) t' R × conv Γ T t' R.
Proof. exact (ValueTypedMain.vt_apply wfΣ hInj decls ltbd lLd lNoBad F mr0 lshape lproj liota dA Ft glob HFt_r Γ m G v args T R). Qed.

Theorem loaded_vt_whnf m G t env T R : gtab_ok G -> Forall twf env ->
  iclosed (length env) t = true -> ifix_ok t = true -> gtyped_at Γ G ->
  ceval Γ t env [] T R -> whnf m G t env <> Tbot ->
  ∑ t', vty Γ (whnf m G t env) t' R × conv Γ T t' R.
Proof. exact (ValueTypedMain.vt_whnf wfΣ hInj decls ltbd lLd lNoBad F mr0 lshape lproj liota dA Ft glob HFt_r Γ m G t env T R). Qed.

Theorem loaded_vt_force_val v t A : vty Γ v t A -> force_val v <> Tbot ->
  ∑ t', vty Γ (force_val v) t' A × conv Γ t t' A.
Proof. exact (ValueTypedMain.vt_force_val wfΣ hInj decls ltbd lLd lNoBad F mr0 lshape lproj liota Γ v t A). Qed.

Theorem loaded_vsusp_force_typed m G c env T0 R0 : gtab_ok G -> Forall twf env ->
  iclosed (length env) c = true -> ifix_ok c = true -> gtyped_at Γ G -> ceval Γ c env [] T0 R0 ->
  (whnf m G c env = Tbot) +
  ∑ t', vty Γ (whnf m G c env) t' R0 × (is_thunk (whnf m G c env) = false) × conv Γ T0 t' R0.
Proof. exact (ValueTypedMain.vsusp_force_typed wfΣ hInj decls ltbd lLd lNoBad F mr0 lshape lproj liota dA Ft glob HFt_r Γ m G c env T0 R0). Qed.

Theorem loaded_vclos_force_typed m G k c b env Δ s t0 A : gtab_ok G -> Forall twf env ->
  iclosed (length env) c = true -> ifix_ok c = true -> gtyped_at Γ G ->
  (k = 0 -> b = Iforce c) -> (k <> 0 -> is_lam b = true) ->
  vtys Γ env s Δ -> code_at Γ #|Δ| b t0 -> Σ ;;; Γ ,,, Δ |- t0 : A ->
  vty Γ (match k with 0 => ValueTypedMain.susp F mr0 m G c env | S _ => Tclos b env end) (subst0 s t0) (subst0 s A).
Proof. exact (ValueTypedMain.vclos_force_typed wfΣ hInj decls ltbd lLd lNoBad F mr0 lshape lproj liota dA Ft glob HFt_r Γ m G k c b env Δ s t0 A). Qed.

Theorem loaded_vsusp_vty m G c env Δ s t0 A : gtab_ok G -> Forall twf env ->
  iclosed (length env) c = true -> ifix_ok c = true -> gtyped_at Γ G ->
  vtys Γ env s Δ -> code_at Γ #|Δ| c t0 -> Σ ;;; Γ ,,, Δ |- t0 : A ->
  vty Γ (ValueTypedMain.susp F mr0 m G c env) (subst0 s t0) (subst0 s A).
Proof. exact (ValueTypedMain.vsusp_vty wfΣ hInj decls ltbd lLd lNoBad F mr0 lshape lproj liota dA Ft glob HFt_r Γ m G c env Δ s t0 A). Defined.

Theorem loaded_vthunk_vty m G c env th Δ s t0 A : gtab_ok G -> Forall twf env ->
  iclosed (length env) c = true -> ifix_ok c = true -> gtyped_at Γ G -> Thunk.Thunk.force th = whnf m G c env ->
  vtys Γ env s Δ -> code_at Γ #|Δ| c t0 -> Σ ;;; Γ ,,, Δ |- t0 : A ->
  vty Γ (Tthunk (None, c, env) th) (subst0 s t0) (subst0 s A).
Proof. exact (ValueTypedMain.vthunk_vty wfΣ hInj decls ltbd lLd lNoBad F mr0 lshape lproj liota dA Ft glob HFt_r Γ m G c env th Δ s t0 A). Defined.

End AtGamma.

(** The linked table [tlink … (lp_gcode P0) ng mfuel] is typed at every assumption extension of [Γ0]. *)
Theorem loaded_vt_tlink Δ ng mfuel : Forall (fun d => decl_body d = None) Δ ->
  (forall g, gidx_to_nat g < ng -> f_delta F g = true ->
     strip (LazyFront.lp_gcode P0 g) = glob g /\ iscoped (gidx_of_nat ng) 0 (LazyFront.lp_gcode P0 g) = true) ->
  gtyped_at (Γ0 ,,, Δ) (tlink F mr0 gr_none hk_none (LazyFront.lp_gcode P0) ng mfuel).
Proof.
  exact (ValueTypedMain.vt_tlink wfΣ hInj decls ltbd lLd lNoBad F mr0 lshape lproj liota dA Ft glob
           HFt_d HFt_r HdA (LazyFront.lp_gcode P0) Γ0 loaded_Hgcode_F loaded_HδInd_F Δ ng mfuel).
Qed.

End LoadedMain.

(** [vctx_ok]'s side condition [assumptions Δ] (ValueOrigin) is the one spelled
    [Forall (fun d => decl_body d = None) Δ] here ([loaded_vt_tlink], [run_vt_tlink]). *)
Lemma assumptions_Forall_nobody Δ : ValueOrigin.assumptions Δ <-> Forall (fun d => decl_body d = None) Δ.
Proof. reflexivity. Qed.

(** ** 5. W1's machine-side hypotheses at the engine's runs

    The lazy engine runs the machine at the program's flags [lp_F P0] (δ on) and at flags below
    them (δ off, [nodelta]); a thunk is forced at [lp_F P0].  At [F ≤ lp_F P0] ([flags_le]),
    [dA := fun _ => false] (every atom may stand blocked) and [Ft := lp_F P0], [HFt_d]/[HdA] are
    immediate and [HFt_r] is the flag monotonicity of [ired_nb]; with [HFle] from [flags_le] the
    section [LoadedMain] is closed. *)

Section NbMono.
Variables (rd : readings) (glob : gidx -> il).

Lemma cred_nb_mono_flags F F' : ValueOrigin.flags_le F F' -> forall t u, cred_nb rd glob F t u -> cred_nb rd glob F' t u.
Proof.
  intros Hle t u H. induction H; try (econstructor; eassumption).
  apply crn_head; [|assumption]. eapply ValueOrigin.ihead_mono_flags; eassumption.
Qed.

Lemma ired_nb_mono_flags F F' : ValueOrigin.flags_le F F' -> forall t u, ired_nb rd glob F t u -> ired_nb rd glob F' t u.
Proof.
  intros Hle t u H. induction H as [x y Hs|x|x y z _ IH1 _ IH2].
  - apply rt_step. eapply cred_nb_mono_flags; eassumption.
  - apply rt_refl.
  - eapply rt_trans; eassumption.
Qed.
End NbMono.

Section LoadedRuns.
Context {P0 : LazyFront.lazy_prog} {F : flags} (HF : ValueOrigin.flags_le F (LazyFront.lp_F P0)).
Variable glob : gidx -> il.

Lemma run_HFle : forall g, f_delta F g = true -> f_delta (LazyFront.lp_F P0) g = true.
Proof. destruct HF as (_ & _ & _ & _ & H & _). exact H. Qed.

Lemma run_HFt_d : forall g, f_delta F g = true -> f_delta (LazyFront.lp_F P0) g = true.
Proof. exact run_HFle. Qed.

Lemma run_HFt_r : forall t u, ired_nb (mr_rd (LazyFront.lp_mr P0)) glob F t u ->
  ired_nb (mr_rd (LazyFront.lp_mr P0)) glob (LazyFront.lp_F P0) t u.
Proof. exact (ired_nb_mono_flags _ glob F _ HF). Qed.

Lemma run_HdA : forall g, f_delta F g = false -> (fun _ : gidx => false) g = false.
Proof. reflexivity. Qed.

End LoadedRuns.

(** The closed instances (every hypothesis discharged except the driver's premises [wf Σ],
    [Property1 Σ], [env_agree], [reduce_front … = Some P0], [wf_local Σ Γ0] and [F ≤ lp_F P0]):
    the machine at [F], [dA := fun _ => false], [Ft := lp_F P0]. *)
Section Runs.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) {decls : Ast.Env.global_declarations} (agree : StagedAgree.env_agree Σ.1.(declarations) decls).
Variables (n : nat) (Γ0 : context) (goal : Ast.term) (P0 : LazyFront.lazy_prog).
Hypothesis Er : LazyEngine.reduce_front n decls (trans_local Γ0) goal = Some P0.
Hypothesis wfΓ0 : wf_local Σ Γ0.
Context {F : flags} (HF : ValueOrigin.flags_le F (LazyFront.lp_F P0)) (glob : gidx -> il).

Local Abbreviation ltbd := (itbd (trans_local Γ0) P0).
Local Abbreviation lLd := (iLd (trans_local Γ0) P0).
Local Abbreviation mr0 := (LazyFront.lp_mr P0).
Local Abbreviation F0 := (LazyFront.lp_F P0).
Local Abbreviation dA0 := (fun _ : gidx => false).

Theorem run_vt_whnf Γ m G t env T R : ILLazyInv.gtab_ok_nb F dA0 F0 mr0 glob G ->
  Forall (ILLazyInv.twf_nb F dA0 F0 mr0 glob) env ->
  iclosed (length env) t = true -> ifix_ok t = true -> ValueTypedMain.gtyped_at (Σ := Σ) decls ltbd lLd Γ G ->
  ValueTypedRowsEval.ceval (Σ := Σ) decls ltbd lLd Γ t env [] T R ->
  ILLazyMachine.whnf F mr0 gr_none hk_none m G t env <> Tbot ->
  ∑ t', ValueTyped.vty Σ decls ltbd lLd Γ (ILLazyMachine.whnf F mr0 gr_none hk_none m G t env) t' R ×
        cumulSpec0 typing Σ Γ Conv T t' R.
Proof.
  exact (loaded_vt_whnf wfΣ hInj agree n Γ0 goal P0 Er wfΓ0 F dA0 F0 glob (run_HFt_r HF glob) Γ m G t env T R).
Qed.

Theorem run_vt_tlink Δ ng mfuel : Forall (fun d => decl_body d = None) Δ ->
  (forall g, gidx_to_nat g < ng -> f_delta F g = true ->
     strip (LazyFront.lp_gcode P0 g) = glob g /\ iscoped (gidx_of_nat ng) 0 (LazyFront.lp_gcode P0 g) = true) ->
  ValueTypedMain.gtyped_at (Σ := Σ) decls ltbd lLd (Γ0 ,,, Δ) (tlink F mr0 gr_none hk_none (LazyFront.lp_gcode P0) ng mfuel).
Proof.
  exact (loaded_vt_tlink wfΣ hInj agree n Γ0 goal P0 Er wfΓ0 F dA0 F0 glob (run_HFle HF) (run_HFt_d HF)
           (run_HFt_r HF glob) (run_HdA (F := F)) Δ ng mfuel).
Qed.

(** W3c-1: a suspended code ([ValueInstance.vthunk], [susp]) is closure-typed at its source. *)
Theorem run_vsusp_vty Γ m G c env Δ s t0 A : ILLazyInv.gtab_ok_nb F dA0 F0 mr0 glob G ->
  Forall (ILLazyInv.twf_nb F dA0 F0 mr0 glob) env ->
  iclosed (length env) c = true -> ifix_ok c = true -> ValueTypedMain.gtyped_at (Σ := Σ) decls ltbd lLd Γ G ->
  ValueTyped.vtys Σ decls ltbd lLd Γ env s Δ -> ValueTyped.code_at decls ltbd lLd Γ #|Δ| c t0 ->
  Σ ;;; Γ ,,, Δ |- t0 : A ->
  ValueTyped.vty Σ decls ltbd lLd Γ (ValueTypedMain.susp F mr0 m G c env) (subst0 s t0) (subst0 s A).
Proof.
  exact (loaded_vsusp_vty wfΣ hInj agree n Γ0 goal P0 Er wfΓ0 F dA0 F0 glob (run_HFt_r HF glob) Γ m G c env Δ s t0 A).
Qed.
End Runs.
