(* Distributed under the terms of the MIT license. *)
(** * LazyFrontOk.v — the front end's interface for D1, D3, D4 (WP-D2)

    The packaging the WP-D1 review fixed (LAZY_PORT_PLAN.md, "WP-D1 review
    outcome", Changes 3-4):

    - ONE source fragment, [pfrag Σ := htest (pnode Σ)]: D1's [rnode]
      (no cast, [tVar], [tEvar], primitive, array; [mkApps]-normal
      spines; every case [case_ready]), no empty cofixpoint, and every
      fixpoint with its index in range and every component's recursive
      binder on its type's syntactic telescope.  [pfrag] implies D1's
      [rfrag], D3's [tfront_clean], and this WP's [tsyn].
    - ONE record, [front_ok]: every leaf of the program-leaf predicate
      [L] is [leaf_ok] (the tables invert it, plus its per-kind facts),
      and the flags are [lazy_flags body].  [front_ok] implies D1's
      [front_hyps] ([front_ok_hyps]) and D3's [LIs] on every list of
      leaves in [L] ([front_ok_LIs]), and gives the table halves of D3's
      [Hatoms] and [Hcase] ([front_ok_atom_hyp], [front_ok_atom_const],
      [front_ok_case]).
    - The front end: [lazy_front_ok] ([front_ok] whenever [lazy_front]
      answers, in an environment satisfying [env_front]) and
      [lazy_front_total] (it answers on a [pfrag] goal, under the size
      condition [front_small]).  The program-leaf predicate is the table
      membership [tbl_mem (lp_lists P)]. *)

From Stdlib Require Import List Arith Lia PArith Bool Btauto.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Lazy Require Import EnvMap.
From MetaRocq.Template Require Import Ast TemplateBasicAst.
From MetaRocq.SafeChecker Require TemplateSyntaxEquality.
From IL2 Require Import IL ILRed ILMachine.
From MetaRocq.Lazy Require Import LazyIndex LazyFront TemplateRed LazyAstLemmas LazyReflect.
From MetaRocq.Lazy Require Import LazyReadbackTrans LazyReadbackWhnf LazyFrontFacts LazyFrontTotal LazyFrontEnv LazyEngine.
Import ListNotations.

Module T := Ast.
Module E := Ast.Env.
Module B := TemplateBasicAst.

Set Default Goal Selector "!".
Open Scope bool_scope.

(** ** 1. The source fragment *)

Definition pnode (Σ : E.global_declarations) (t : T.term) : bool :=
  rnode Σ t &&
  match t with
  | T.tCoFix [] _ => false
  | T.tFix mfix i => Nat.ltb i #|mfix| && forallb (fun d => is_some (tred_telescope_binder d.(B.rarg) d.(B.dtype))) mfix
  | _ => true
  end.

Definition pfrag (Σ : E.global_declarations) : T.term -> bool := htest (pnode Σ).

Lemma pfrag_rfrag Σ t : pfrag Σ t = true -> rfrag Σ t = true.
Proof. apply htest_impl. intros u H. apply andb_true_iff in H as [H _]. exact H. Qed.

Lemma forallb_ext_All {X} (f g : X -> bool) l : All (fun x => f x = g x) l -> forallb f l = forallb g l.
Proof. induction 1 as [|x l h _ IH]; cbn; [reflexivity|]. rewrite h, IH. reflexivity. Qed.

Lemma hered_htest P : forall t, hered P t = htest P t.
Proof.
  induction t using TemplateSyntaxEquality.term_forall_list_rect; cbn; rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3; try reflexivity.
  - rewrite (forallb_ext_All _ _ _ X). reflexivity.
  - rewrite (forallb_ext_All _ _ _ X). reflexivity.
  - destruct X as (Xp & Xr & Xi). rewrite (forallb_ext_All _ _ _ Xp), Xr, (forallb_ext_All _ _ _ X0).
    destruct (T.pinvert p0) as [inds|]; cbn in *; [rewrite (forallb_ext_All _ _ _ Xi)|]; btauto.
  - f_equal. apply forallb_ext_All. eapply All_impl; [exact X|]. intros d [h1 h2]. rewrite h1, h2. reflexivity.
  - f_equal. apply forallb_ext_All. eapply All_impl; [exact X|]. intros d [h1 h2]. rewrite h1, h2. reflexivity.
  - rewrite (forallb_ext_All _ _ _ X). reflexivity.
Qed.

Lemma pfrag_tsyn Σ t : pfrag Σ t = true -> tsyn t = true.
Proof.
  intros H. unfold tsyn. rewrite hered_htest. revert H. apply htest_impl. intros u H.
  apply andb_true_iff in H as [Hr Hp]. destruct u; cbn in Hr, Hp |- *; try discriminate; try reflexivity.
  exact Hp.
Qed.

Lemma pfrag_tfront_clean Σ t : pfrag Σ t = true -> tfront_clean t = true.
Proof.
  induction t using TemplateSyntaxEquality.term_forall_list_rect; unfold pfrag; cbn [htest pnode rnode]; intros H;
    try discriminate; cbn [tfront_clean]; try reflexivity.
  all: repeat match goal with h : _ && _ = true |- _ => apply andb_true_iff in h as [? ?] end.
  all: fold (pfrag Σ) in *.
  all: rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3 by assumption; cbn [andb]; auto.
  - unfold pnode, rnode, napp_node in H. apply andb_true_iff in H as [H _]. apply andb_true_iff in H as [Hf Hl].
    replace (is_tApp t) with (isApp t) by (destruct t; reflexivity). rewrite Hf. destruct l; [discriminate|]. cbn [negb andb]. change (forallb tfront_clean (t0 :: l) = true).
    rewrite forallb_forall in H1. apply forallb_forall. intros a Ha. destruct (All_In _ _ _ Ha X) as [Xa]. apply Xa, H1, Ha.
  - destruct X as (Xp & Xr & Xi). rewrite Xr by assumption. rewrite forallb_forall in *.
    rewrite (proj2 (forallb_forall _ _)); [|intros a Ha; destruct (All_In _ _ _ Ha Xp) as [Xa]; apply Xa; auto]. cbn.
    rewrite (proj2 (forallb_forall _ l)); [|intros br Hbr; destruct (All_In _ _ _ Hbr X0) as [Xb]; apply Xb; auto].
    rewrite andb_true_r. destruct (T.pinvert p0) as [inds|]; cbn in *; [|reflexivity].
    repeat match goal with h : forallb _ inds = true |- _ => rewrite forallb_forall in h end.
    rewrite !andb_true_r. apply forallb_forall. intros a Ha. destruct (All_In _ _ _ Ha Xi) as [Xa]. apply Xa; auto.
  - rewrite forallb_forall in *. intros d Hd. destruct (All_In _ _ _ Hd X) as [[Xt Xb]].
    match goal with h : forall x, In x m -> pfrag Σ _ && pfrag Σ _ = true |- _ => specialize (h d Hd); apply andb_true_iff in h as [h1 h2] end.
    rewrite Xt, Xb; auto.
  - unfold pnode in H. destruct m as [|d m]; [apply andb_true_iff in H as [_ H]; discriminate|]. cbn [negb andb]. change (forallb (fun d => tfront_clean d.(B.dtype) && tfront_clean d.(B.dbody)) (d :: m) = true).
    rewrite forallb_forall in *. intros d' Hd. destruct (All_In _ _ _ Hd X) as [[Xt Xb]].
    match goal with h : forall x, In x (d :: m) -> pfrag Σ _ && pfrag Σ _ = true |- _ => specialize (h d' Hd); apply andb_true_iff in h as [h1 h2] end.
    rewrite Xt, Xb; auto.
Qed.

(** ** 2. The record *)

(** D1's [fh_decl] body: a declared inductive's parameter and field let
    bodies are closed and in the fragment. *)
Definition decl_ok (Σ : E.global_declarations) (md : E.mutual_inductive_body) (id : E.one_inductive_body) : Prop :=
  bclosed 0 (bodies md.(E.ind_params)) = true /\ brfrag Σ (bodies md.(E.ind_params)) = true /\
  forall cd, In cd id.(E.ind_ctors) ->
    bclosed (#|md.(E.ind_params)| + #|md.(E.ind_bodies)|) (bodies cd.(E.cstr_args)) = true /\
    brfrag Σ (bodies cd.(E.cstr_args)) = true.

Section Record.
Variables (Σ : E.global_declarations) (Γ : E.context) (lvl : nat) (tb : tables) (rd : readings)
  (glob : gidx -> il) (F : flags) (body : gidx -> option T.term) (L : leaf -> Prop).
Local Abbreviation ts := (trans_at Σ tb lvl strict_policy).

Definition leaf_ok (l : leaf) : Prop :=
  leaf_inv tb l /\
  match l with
  | Lbad => False
  | Latom a => f_delta F (tb_atom tb a) = is_some (atom_body Σ Γ a) /\
      forall v, atom_body Σ Γ a = Some v -> glob (tb_atom tb a) = ts 0 v /\ pfrag Σ v = true /\
        Forall L (leaves_at lvl Σ 0 v) /\ (forall c u, a = AConst c u -> T.closedn 0 v = true)
  | Lind i false => forall md id, tred_inductive Σ i = Some (md, id) -> decl_ok Σ md id
  | Lind _ true => True
  | Lctor i k u => cr_ind rd (tb_ctor tb i k u) = tb_ind tb i false /\ cr_c rd (tb_ctor tb i k u) = k
  | Lproj p => pr_ind rd (tb_proj tb p) = tb_ind tb (proj_ind p) false /\
      pr_npars rd (tb_proj tb p) = proj_npars p /\ pr_arg rd (tb_proj tb p) = proj_arg p
  | Linst _ _ => True
  end.

Record front_ok : Prop := {
  fo_leaf : forall l, L l -> leaf_ok l;
  fo_flags : F = lazy_flags body
}.

Hypothesis HF : front_ok.

(** D1's hypotheses. *)
Theorem front_ok_hyps : front_hyps Σ Γ lvl tb rd glob F L.
Proof.
  split.
  - intros H. exact (proj2 (fo_leaf HF _ H)).
  - intros a H. apply (fo_leaf HF _ H).
  - intros i b j c Hi Hj E. pose proof (proj1 (fo_leaf HF _ Hi)) as Ii. pose proof (proj1 (fo_leaf HF _ Hj)) as Ij.
    cbn [leaf_inv] in Ii, Ij. rewrite E, Ij in Ii. injection Ii. auto.
  - intros i k u H. apply (fo_leaf HF _ H).
  - intros p H. apply (fo_leaf HF _ H).
  - intros a v H Hv. apply (proj2 (proj2 (fo_leaf HF _ H)) v Hv).
  - intros c u v H Hv. destruct (proj2 (proj2 (fo_leaf HF _ H)) v Hv) as (_ & _ & _ & Hc). exact (Hc c u eq_refl).
  - intros a v H Hv. destruct (proj2 (proj2 (fo_leaf HF _ H)) v Hv) as (_ & P1 & P2 & _).
    split; [apply pfrag_rfrag, P1|exact P2].
  - intros ind md id H Hd. apply (proj2 (fo_leaf HF _ H) md id Hd).
Qed.

(** D3's table inversion. *)
Theorem front_ok_LIs ls : (forall l, In l ls -> L l) -> LIs tb ls.
Proof. intros H l Hl. apply (fo_leaf HF _ (H l Hl)). Qed.

(** The table halves of D3's [Hatoms]: a δ-off member atom has no body;
    a hypothesis in range is then an assumption, a declared constant
    opaque. *)
Lemma front_ok_nobody a : L (Latom a) -> f_delta F (tb_atom tb a) = false -> atom_body Σ Γ a = None.
Proof.
  intros H Hd. rewrite (proj1 (proj2 (fo_leaf HF _ H))) in Hd. destruct (atom_body Σ Γ a); [discriminate|reflexivity].
Qed.

Theorem front_ok_atom_hyp j : L (Latom (AHyp j)) -> f_delta F (tb_atom tb (AHyp j)) = false -> j < #|Γ| ->
  option_map B.decl_body (nth_error Γ j) = Some None.
Proof.
  intros H Hd Hj. pose proof (front_ok_nobody _ H Hd) as E. cbn in E.
  destruct (nth_error Γ j) as [d|] eqn:Ej; [|apply nth_error_None in Ej; lia].
  destruct (B.decl_body d) eqn:Eb; [discriminate|]. cbn. rewrite Eb. reflexivity.
Qed.

Theorem front_ok_atom_const c u cb : L (Latom (AConst c u)) -> f_delta F (tb_atom tb (AConst c u)) = false ->
  tred_constant Σ c = Some cb -> cb.(E.cst_body) = None.
Proof.
  intros H Hd Hc. pose proof (front_ok_nobody _ H Hd) as E. cbn in E. unfold lz_lookup in E.
  unfold tred_constant in Hc. destruct (tred_lookup Σ c) as [[cb'|]|]; try discriminate. injection Hc as Hc. subst cb'.
  destruct (E.cst_body cb); [discriminate|reflexivity].
Qed.

End Record.

(** ** 3. Frozen exactly when irrelevant (the table half of D3's [Hcase]) *)

Lemma tcvo_len : forall ctx vals vals' args args', #|args| = #|args'| ->
  (tred_context_values_outer ctx vals args = None <-> tred_context_values_outer ctx vals' args' = None) /\
  (forall x y, tred_context_values_outer ctx vals args = Some x -> tred_context_values_outer ctx vals' args' = Some y ->
     #|snd x| = #|snd y|).
Proof.
  induction ctx as [|d ctx IH]; intros vals vals' args args' E; cbn.
  - split; [split; discriminate|]. intros x y [= <-] [= <-]. exact E.
  - destruct (B.decl_body d); [apply IH, E|].
    destruct args as [|a args], args' as [|a' args']; cbn in E; try discriminate.
    + split; [tauto|]. intros x y [=].
    + apply IH. lia.
Qed.

Lemma tcv_some ctx args args' : #|args| = #|args'| ->
  is_some (tred_context_values ctx args) = is_some (tred_context_values ctx args').
Proof.
  intros E. unfold tred_context_values. destruct (tcvo_len (List.rev ctx) [] [] args args' E) as [H1 H2].
  destruct (tred_context_values_outer (List.rev ctx) [] args) as [[v r]|] eqn:E1,
           (tred_context_values_outer (List.rev ctx) [] args') as [[v' r']|] eqn:E2; cbn.
  - specialize (H2 _ _ eq_refl eq_refl). cbn in H2. destruct r, r'; cbn in H2; try discriminate; reflexivity.
  - exfalso. assert (Hx : Some (v, r) = None) by (apply H1; reflexivity). discriminate.
  - exfalso. assert (Hx : Some (v', r') = None) by (apply H1; reflexivity). discriminate.
  - reflexivity.
Qed.

Lemma length_tred_subst_context s k ctx : #|tred_subst_context s k ctx| = #|ctx|.
Proof. induction ctx; cbn; congruence. Qed.

Lemma tred_context_names_some names ctx : is_some (tred_context_names names ctx) = Nat.eqb #|names| #|ctx|.
Proof.
  revert ctx. induction names as [|n names IH]; intros [|d ctx]; cbn; try reflexivity.
  rewrite <- IH. destruct (tred_context_names names ctx); reflexivity.
Qed.

Lemma tred_branch_context_some ind md cd inst params params' names : #|params| = #|params'| ->
  is_some (tred_branch_context ind md cd inst params names) = is_some (tred_branch_context ind md cd inst params' names).
Proof.
  intros E. unfold tred_branch_context, tred_parameter_values.
  pose proof (tcv_some (B.map_context (subst_instance inst) (E.ind_params md)) params params' E) as H.
  destruct (tred_context_values _ params) as [v|], (tred_context_values _ params') as [v'|]; cbn in H |- *; try discriminate; [|reflexivity].
  rewrite !tred_context_names_some, !length_tred_subst_context. reflexivity.
Qed.

Lemma length_lz_param_rels n m : #|lz_param_rels n m| = n.
Proof. unfold lz_param_rels. rewrite List.length_rev, length_map, length_seq. reflexivity. Qed.

Fixpoint view_go (ind : inductive) (u : Instance.t) md (id : E.one_inductive_body) pars (k : nat) (brs : list (T.branch T.term))
  : option (list (list (aname * option T.term))) :=
  match brs with
  | [] => Some []
  | br :: brs' =>
      match nth_error id.(E.ind_ctors) k with
      | Some cd =>
          match lz_fields_context ind u md cd pars br.(T.bcontext) with
          | Some fields =>
              match view_go ind u md id pars (S k) brs' with
              | Some rest => Some (map (fun d => (d.(B.decl_name), d.(B.decl_body))) fields :: rest)
              | None => None
              end
          | None => None
          end
      | None => None
      end
  end.

Lemma case_view_go Σ ci p brs : case_view Σ ci p brs =
  match tred_inductive Σ ci.(ci_ind) with
  | Some (md, id) => match id.(E.ind_relevance) with
      | Relevant => view_go ci.(ci_ind) p.(T.puinst) md id (lz_param_rels #|p.(T.pparams)| #|case_indices p|) 0 brs
      | Irrelevant => None end
  | None => None end.
Proof.
  unfold case_view, lz_inductive. destruct (tred_inductive Σ (ci_ind ci)) as [[md id]|]; [|reflexivity].
  destruct (E.ind_relevance id); [|reflexivity]. generalize 0. induction brs as [|br brs IH]; intros k; [reflexivity|].
  cbn. destruct (nth_error _ k); [|reflexivity]. destruct (lz_fields_context _ _ _ _ _ _); [|reflexivity]. rewrite IH. reflexivity.
Qed.

Theorem case_view_relevance Σ ci p brs : case_ready Σ ci p brs = true ->
  exists md id, tred_inductive Σ ci.(ci_ind) = Some (md, id) /\
    id.(E.ind_relevance) = if is_frozen (case_view Σ ci p brs) then Irrelevant else Relevant.
Proof.
  rewrite case_view_go. unfold case_ready. destruct (tred_inductive Σ (ci_ind ci)) as [[md id]|]; [|discriminate].
  intros H. apply andb_true_iff in H as [_ Hb]. exists md, id. split; [reflexivity|].
  destruct (E.ind_relevance id) eqn:Er; [|reflexivity].
  enough (exists ctxs, view_go (ci_ind ci) (T.puinst p) md id (lz_param_rels #|T.pparams p| #|case_indices p|) 0 brs = Some ctxs)
    as [ctxs ->] by reflexivity.
  revert Hb. generalize 0. induction brs as [|br brs IH]; intros k Hb; cbn in Hb |- *; [eauto|].
  destruct (nth_error (E.ind_ctors id) k) as [cd|]; [|discriminate]. apply andb_true_iff in Hb as [H1 H2].
  rewrite lz_fields_context_eq.
  pose proof (tred_branch_context_some (ci_ind ci) md cd (T.puinst p) (lz_param_rels #|T.pparams p| #|case_indices p|)
      (T.pparams p) (T.bcontext br) (length_lz_param_rels _ _)) as Hs.
  destruct (tred_branch_context (ci_ind ci) md cd (T.puinst p) (lz_param_rels #|T.pparams p| #|case_indices p|) (T.bcontext br)).
  - destruct (IH (S k) H2) as [rest ->]. eauto.
  - exfalso. cbn in Hs. rewrite <- Hs in H1. discriminate.
Qed.

Theorem front_ok_case Σ Γ lvl tb rd glob F body L ci p brs :
  front_ok Σ Γ lvl tb rd glob F body L ->
  L (Lind ci.(ci_ind) (is_frozen (case_view Σ ci p brs))) -> case_ready Σ ci p brs = true ->
  let e := tb_ind_of tb (tb_ind tb ci.(ci_ind) (is_frozen (case_view Σ ci p brs))) in
  exists md id, tred_inductive Σ (fst e) = Some (md, id) /\ id.(E.ind_relevance) = if snd e then Irrelevant else Relevant.
Proof.
  intros HF HL Hr e. pose proof (proj1 (fo_leaf _ _ _ _ _ _ _ _ _ HF _ HL)) as Hi. cbn [leaf_inv] in Hi.
  unfold e. rewrite Hi. cbn [fst snd]. apply case_view_relevance, Hr.
Qed.

(** ** 4. The front end *)

(** What the environment and the context must satisfy (true of a typed
    goal's environment, WP-D4 / remaining: see the packet). *)
Record env_front (Σ : E.global_declarations) (Γ : E.context) : Prop := {
  ef_const : forall c cb b u, lz_lookup Σ c = Some (E.ConstantDecl cb) -> cb.(E.cst_body) = Some b ->
    pfrag Σ (subst_instance u b) = true /\ T.closedn 0 (subst_instance u b) = true /\
    below Σ (ilev Σ c) (subst_instance u b) = true;
  ef_hyp : forall j d b, nth_error Γ j = Some d -> d.(B.decl_body) = Some b -> pfrag Σ (T.lift (S j) 0 b) = true;
  ef_view : forall ci p brs ctxs, case_view Σ ci p brs = Some ctxs -> forall ctx, In ctx ctxs ->
    forall pre na b post, ctx = pre ++ (na, Some b) :: post ->
    tsyn b = true /\ T.closedn (#|post| + (#|p.(T.pparams)| + #|case_indices p|)) b = true /\
    below Σ (ilev Σ (inductive_mind ci.(ci_ind))) b = true;
  ef_decl : forall ind md id, tred_inductive Σ ind = Some (md, id) -> decl_ok Σ md id;
  (** the references of the declared terms (WP-FFix, [env_ok]'s) *)
  ef_crefs : forall c cb u, lz_lookup Σ c = Some (E.ConstantDecl cb) ->
    refs Σ (ilev Σ c) (ilev Σ c) (subst_instance u cb.(E.cst_type)) = true /\
    forall b, cb.(E.cst_body) = Some b -> refs Σ (ilev Σ c) (ilev Σ c) (subst_instance u b) = true;
  ef_irefs : forall i md id u, lz_inductive Σ i = Some (md, id) -> forall d t, In (d, t) (ind_dterms md id) ->
    refs Σ (ilev Σ (inductive_mind i)) (S (ilev Σ (inductive_mind i))) (subst_instance u t) = true;
  ef_vrefs : forall ci p brs ctxs, case_view Σ ci p brs = Some ctxs -> forall ctx, In ctx ctxs ->
    forall pre na b post, ctx = pre ++ (na, Some b) :: post ->
    refs Σ (ilev Σ (inductive_mind ci.(ci_ind))) (S (ilev Σ (inductive_mind ci.(ci_ind)))) b = true
}.

Lemma env_front_env_ok Σ Γ : env_front Σ Γ -> env_ok Σ.
Proof.
  intros H. split.
  - intros c cb b u Hc Hb. destruct (ef_const _ _ H c cb b u Hc Hb) as (A & B & C). split; [apply (pfrag_tsyn Σ), A|split; assumption].
  - apply (ef_view _ _ H).
  - apply (ef_crefs _ _ H).
  - apply (ef_irefs _ _ H).
  - apply (ef_vrefs _ _ H).
Qed.

Lemma env_front_body Σ Γ a v : env_front Σ Γ -> atom_body Σ Γ a = Some v ->
  pfrag Σ v = true /\ (forall c u, a = AConst c u -> T.closedn 0 v = true).
Proof.
  intros H. destruct a as [j|s|c0 u|i u|meta idx|]; cbn; try discriminate.
  - destruct (nth_error Γ j) as [d|] eqn:Ej; [|discriminate]. destruct (B.decl_body d) as [b|] eqn:Eb; cbn; [|discriminate].
    intros [= <-]. split; [apply (ef_hyp _ _ H j d b Ej Eb)|intros ? ? [=]].
  - destruct (lz_lookup Σ c0) as [[cb|]|] eqn:El; cbn; try discriminate.
    destruct (E.cst_body cb) as [b|] eqn:Eb; cbn; [|discriminate]. intros [= <-].
    destruct (ef_const _ _ H c0 cb b u El Eb) as (A & B & _). split; [exact A|intros; exact B].
Qed.

Section Front.
Variables (Σ : E.global_declarations) (Γ : E.context).
Hypothesis HE : env_front Σ Γ.

(** The front end's output satisfies [front_ok], the program leaves being
    the table members. *)
Theorem lazy_front_ok bnd t P : lazy_front bnd Σ Γ t = Some P ->
  front_ok Σ Γ (front_level Σ) (lp_tb P) (lp_rd P) (lp_glob P) (lp_F P) (lp_body P) (tbl_mem (lp_lists P)).
Proof.
  intros H. pose proof (lazy_front_facts bnd Σ Γ t P H) as FF. split; [|apply (fo_F _ _ _ _ FF)].
  intros l Hl. split; [apply (fo_inv _ _ _ _ FF l Hl)|].
  destruct l as [a|i k u|i [|]|u o|p|]; cbn [tbl_mem] in Hl |- *; auto.
  - split; [exact (fo_delta _ _ _ _ FF a Hl)|]. intros v Hv.
    destruct (env_front_body Σ Γ a v HE Hv) as [P1 P2].
    split; [apply (fo_glob_atom _ _ _ _ FF a v Hl Hv)|]. split; [exact P1|]. split; [|exact P2].
    apply Forall_forall. intros l' Hl'. apply (fo_mem_body _ _ _ _ FF a v l' Hl Hv Hl').
  - apply (fo_ctor _ _ _ _ FF i k u Hl).
  - intros md id Hd. apply (ef_decl _ _ HE i md id Hd).
  - apply (LazyFrontFacts.fo_proj _ _ _ _ FF p Hl).
Qed.

(** The front end answers on a [pfrag] goal (under the size condition),
    with both interfaces. *)
Theorem lazy_front_total bnd t : pfrag Σ t = true -> front_small Σ Γ bnd t ->
  exists P, lazy_front bnd Σ Γ t = Some P /\ front_facts Σ Γ t P /\
    front_ok Σ Γ (front_level Σ) (lp_tb P) (lp_rd P) (lp_glob P) (lp_F P) (lp_body P) (tbl_mem (lp_lists P)).
Proof.
  intros Ht Hs.
  assert (HG : forall j d b, nth_error Γ j = Some d -> B.decl_body d = Some b -> tsyn (T.lift (S j) 0 b) = true)
    by (intros j d b Ej Eb; apply (pfrag_tsyn Σ), (ef_hyp _ _ HE j d b Ej Eb)).
  destruct (lazy_front_total_syn Σ Γ (env_front_env_ok Σ Γ HE) HG bnd t (pfrag_tsyn Σ t Ht) Hs) as (P & HP & FF).
  exists P. split; [exact HP|]. split; [exact FF|]. apply lazy_front_ok with bnd t, HP.
Qed.

End Front.

(** ** 5. The bound from the fuel: monotonicity and totality ([reduce_front]; the
    fuel drives the search by matching, [closure_iter], WP-V7 step 1b) *)

Lemma iter_until_le {X} (done : X -> bool) (f : X -> X) p : forall s,
  exists k, k <= Pos.to_nat p /\ iter_until done f p s = Nat.iter k f s.
Proof.
  induction p as [q IH|q IH|]; intros s; cbn [iter_until].
  - rewrite Pos2Nat.inj_xI. destruct (done (f s)); [exists 1; split; [lia|reflexivity]|].
    destruct (IH (f s)) as (n1 & L1 & E1). rewrite E1.
    destruct (done (Nat.iter n1 f (f s))).
    { exists (n1 + 1). split; [lia|]. rewrite Nat.iter_add. reflexivity. }
    destruct (IH (Nat.iter n1 f (f s))) as (n2 & L2 & E2). rewrite E2. exists (n2 + (n1 + 1)).
    split; [lia|]. rewrite !Nat.iter_add. reflexivity.
  - rewrite Pos2Nat.inj_xO. destruct (IH s) as (n1 & L1 & E1). rewrite E1.
    destruct (done (Nat.iter n1 f s)); [exists n1; split; [lia|reflexivity]|].
    destruct (IH (Nat.iter n1 f s)) as (n2 & L2 & E2). rewrite E2. exists (n2 + n1). split; [lia|]. rewrite Nat.iter_add. reflexivity.
  - exists 1. split; [cbn; lia|reflexivity].
Qed.

Lemma iter_done_eq {X} (done : X -> bool) (f : X -> X) (Hst : forall s, done s = true -> f s = s) a b s :
  done (Nat.iter a f s) = true -> done (Nat.iter b f s) = true -> Nat.iter a f s = Nat.iter b f s.
Proof.
  intros Ha Hb. destruct (Nat.le_ge_cases a b) as [H|H].
  - replace b with ((b - a) + a) by lia. rewrite Nat.iter_add, (iter_stable done f Hst _ _ Ha). reflexivity.
  - replace a with ((a - b) + b) by lia. rewrite Nat.iter_add, (iter_stable done f Hst _ _ Hb). reflexivity.
Qed.

Lemma closure_step_done Σ Γ lvl s : cs_done s = true -> closure_step Σ Γ lvl s = s.
Proof. unfold cs_done, closure_step. destruct (cs_stack s); [reflexivity|discriminate]. Qed.

(** The fuel-driven search runs at most [n + 1] chunks. *)
Lemma closure_iter_le {X} (done : X -> bool) (f : X -> X) n : forall s,
  exists k, k <= Pos.to_nat closure_bound * S n /\ closure_iter done f n s = Nat.iter k f s.
Proof.
  induction n as [|n IH]; intros s; cbn [closure_iter];
    destruct (iter_until_le done f closure_bound s) as (k1 & L1 & E1); rewrite E1;
    destruct (done (Nat.iter k1 f s)); try (exists k1; split; [lia|reflexivity]).
  destruct (IH (Nat.iter k1 f s)) as (k2 & L2 & E2). rewrite E2. exists (k2 + k1).
  split; [lia|]. rewrite Nat.iter_add. reflexivity.
Qed.

(** A finished search gives the same state at every larger fuel. *)
Theorem closure_mono n n' Σ Γ lvl t : n <= n' ->
  cs_done (closure n Σ Γ lvl t) = true -> closure n' Σ Γ lvl t = closure n Σ Γ lvl t.
Proof.
  intros Hn. unfold closure. rewrite leaves_acc_nil, st_fold_eq. fold (cs0 Σ lvl t). destruct (cs_done (cs0 Σ lvl t)) eqn:E0; [reflexivity|].
  intros Hd. destruct (closure_iter_le cs_done (closure_step Σ Γ lvl) n (cs0 Σ lvl t)) as (k & Lk & Ek).
  rewrite Ek in Hd |- *.
  assert (Hd' : cs_done (closure_iter cs_done (closure_step Σ Γ lvl) n' (cs0 Σ lvl t)) = true).
  { apply closure_iter_done.
    assert (Hle : k <= Pos.to_nat closure_bound * S n') by (pose proof (Nat.mul_le_mono_l (S n) (S n') (Pos.to_nat closure_bound)); lia).
    replace (Pos.to_nat closure_bound * S n')%nat with ((Pos.to_nat closure_bound * S n' - k) + k)%nat by lia.
    rewrite Nat.iter_add, (iter_stable cs_done _ (closure_step_done Σ Γ lvl) _ _ Hd). exact Hd. }
  destruct (closure_iter_le cs_done (closure_step Σ Γ lvl) n' (cs0 Σ lvl t)) as (k' & _ & Ek').
  rewrite Ek' in Hd' |- *. apply (iter_done_eq cs_done _ (closure_step_done Σ Γ lvl)); assumption.
Qed.

Lemma lp_ok_done Σ Γ π t C : lp_ok (prog_of Σ Γ π t C) = true -> cs_done C = true.
Proof.
  cbn [prog_of lp_ok]. rewrite lazy_checks_eq. intros H.
  apply andb_true_iff in H as [[[_ H]%andb_true_iff _]%andb_true_iff _]. exact H.
Qed.

(** Fuel monotonicity: the same program at every larger fuel. *)
Theorem lazy_front_mono p p' Σ Γ t P : p <= p' ->
  lazy_front p Σ Γ t = Some P -> lazy_front p' Σ Γ t = Some P.
Proof.
  intros Hp. rewrite !lazy_front_eq.
  pose proof (closure_mono p p' Σ Γ (front_level Σ) t Hp) as Hm. revert Hm.
  generalize (closure p' Σ Γ (front_level Σ) t). generalize (closure p Σ Γ (front_level Σ) t). intros C C' Hm.
  destruct (lp_ok (prog_of Σ Γ lazy_policy t C)) eqn:Hok; [|discriminate].
  rewrite (Hm (lp_ok_done _ _ _ _ _ Hok)), Hok. exact (fun h => h).
Qed.

(** Fuel monotonicity of the front end (for L2): the same program at
    every larger fuel. *)
Theorem reduce_front_mono n n' Σ Γ raw P : n <= n' ->
  reduce_front n Σ Γ raw = Some P -> reduce_front n' Σ Γ raw = Some P.
Proof. intros H. unfold reduce_front. apply lazy_front_mono, H. Qed.

(** Totality of the front end (for L3): from some fuel on, the same
    program, with both interfaces. *)
Theorem reduce_front_total Σ Γ t : env_front Σ Γ -> pfrag Σ t = true ->
  exists n0 P, forall n, n0 <= n -> reduce_front n Σ Γ t = Some P /\ front_facts Σ Γ t P /\
    front_ok Σ Γ (front_level Σ) (lp_tb P) (lp_rd P) (lp_glob P) (lp_F P) (lp_body P) (tbl_mem (lp_lists P)).
Proof.
  intros HE Ht. set (n0 := closure_cost Σ Γ (front_level Σ) t (front_reach Σ Γ t)).
  assert (Hs : front_small Σ Γ n0 t)
    by (unfold front_small; assert (Hpos : (0 < Pos.to_nat closure_bound)%nat) by apply Pos2Nat.is_pos; fold n0; nia).
  destruct (lazy_front_total Σ Γ HE n0 t Ht Hs) as (P & HP & FF & FO).
  exists n0, P. intros n Hn. split; [|split; assumption].
  apply (reduce_front_mono n0 n Σ Γ t P Hn), HP.
Qed.
