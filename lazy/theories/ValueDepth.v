(* Distributed under the terms of the MIT license. *)
(** * ValueDepth.v — the tables-at-depth device [tb_at] (WP-V2, Part 3)

    The value engine enters binders with fresh LEVEL atoms ([fresh P d] =
    [Taccu (TAid (lp_ng P + k)) []], plan §2.2, probe P3) and never
    re-translates a value: a value built at the loaded context [Γ] (depth
    [d0 = #|Γ|]) is read at every deeper context [Γ ,,, Δ] (depth [d]).
    The front end ([LazyFront.trans_at]) names a free variable by its de
    Bruijn INDEX from the top ([AHyp j], a free [tRel k] at depth [d']
    is [AHyp (k - d')]): the same atom is [AHyp j] at depth [d0] and
    [AHyp (j + #|Δ|)] at depth [d].  [tb_at T ng d0 d] is the tables
    record that names the atoms at depth [d]:

    - [AHyp j], [j < d - d0]: the [j]-th binder of [Δ] from the top, the
      level [d - 1 - j], the atom [ng + (d - d0 - 1 - j)] (no body);
    - [AHyp j], [j >= d - d0]: [T]'s [AHyp (j - (d - d0))] (a hypothesis
      of [Γ], its atom and δ body unchanged);
    - every other leaf: [T]'s.

    So D1 ([ired_trans]), D3 ([il_to_tterm_strip_trans], [trbw_whnf_t])
    and C3 apply VERBATIM at depth [d], with the tables [tb_at T ng d0 d]
    and the context [Γ ,,, Δ]; the level clause of the plan's
    [il_to_tterm'] is D3's [AHyp] clause read through [tb_at]
    ([tb_at_level]).  The one non-trivial fact is that a hypothesis's δ
    body, translated at depth [d0] with [T], is ALSO its lifted body
    translated at depth [d] with [tb_at] ([tr_lift2] below, the two-table
    form of D1's [tr_lift]): a δ body's code [lp_glob P g] is fixed once
    by [load] and must serve at every depth.  Its cases' branch contexts
    come from the declarations and are closed ([LazyFrontEnv.eo_view],
    WP-D2's [env_ok]), hence read the same with both tables
    ([tr_closed_agree]). *)

From Stdlib Require Import List Arith Lia Bool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Template Require Import Ast TemplateBasicAst AstUtils.
From IL2 Require Import IL ILRed.
From MetaRocq.Lazy Require Import LazyFront LazyAstLemmas LazyReflect.
From MetaRocq.Lazy Require LazyFrontRaw LazyFrontEnv LazyFrontOk LazyReadbackTrans.
Import ListNotations.

Module T := Ast.
Module E := Ast.Env.
Module B := TemplateBasicAst.

Set Default Goal Selector "!".
Open Scope bool_scope.

(** ** 1. Tables that agree off the hypotheses *)

Definition tb_agree (tb1 tb2 : tables) : Prop :=
  (forall a, (forall j, a <> AHyp j) -> tb_atom tb1 a = tb_atom tb2 a) /\
  (forall i k u, tb_ctor tb1 i k u = tb_ctor tb2 i k u) /\
  (forall i b, tb_ind tb1 i b = tb_ind tb2 i b) /\
  (forall u o, tb_inst tb1 u o = tb_inst tb2 u o) /\
  (forall p, tb_proj tb1 p = tb_proj tb2 p).

Lemma ctx_trans_agree (f g : nat -> T.term -> il) np ctx :
  (forall pre na b post, ctx = pre ++ (na, Some b) :: post -> f (#|post| + np) b = g (#|post| + np) b) ->
  ctx_trans f np ctx = ctx_trans g np ctx.
Proof.
  induction ctx as [|[na [b|]] ctx IH]; intros H; cbn; [reflexivity| |].
  - rewrite (H [] na b ctx eq_refl). f_equal. apply IH. intros pre na' b' post E.
    exact (H ((na, Some b) :: pre) na' b' post ltac:(rewrite E; reflexivity)).
  - f_equal. apply IH. intros pre na' b' post E.
    exact (H ((na, None) :: pre) na' b' post ltac:(rewrite E; reflexivity)).
Qed.

Section Agree.
Variable Σ : E.global_declarations.
Hypothesis HE : LazyFrontEnv.env_ok Σ.
Variables tb1 tb2 : tables.
Hypothesis HA : tb_agree tb1 tb2.

Lemma atom_agree a : (forall j, a <> AHyp j) -> tb_atom tb1 a = tb_atom tb2 a.
Proof. apply (proj1 HA). Qed.

Lemma cinfo_agree ci p fr : cinfo_of tb1 ci p fr = cinfo_of tb2 ci p fr.
Proof. destruct HA as (_ & _ & Hi & Hu & _). unfold cinfo_of. rewrite Hi, Hu. reflexivity. Qed.

Lemma proj_agree p : tb_proj tb1 p = tb_proj tb2 p.
Proof. apply HA. Qed.

Lemma ctor_agree i k u : tb_ctor tb1 i k u = tb_ctor tb2 i k u.
Proof. apply HA. Qed.

Local Ltac atoms := rewrite ?atom_agree, ?proj_agree, ?ctor_agree by discriminate.

(** A closed term (at its depth) reads the same with both tables: no
    free variable is translated, and the branch contexts are closed. *)
Theorem tr_closed_agree : forall lvl π t X, T.closedn X t = true ->
  trans_at Σ tb1 lvl π X t = trans_at Σ tb2 lvl π X t.
Proof.
  intros lvl. induction lvl as [lvl IHl] using lt_wf_ind. intros π t.
  induction t using ast_ind; intros X Hc; cbn [T.closedn] in Hc; autorewrite with tr; bsplit'; bsplit; fall; atoms.
  all: try reflexivity.
  - apply Nat.ltb_lt in Hc. destruct (Nat.ltb_spec n X); [reflexivity|lia].
  - auto.
  - f_equal; auto.
  - f_equal; auto.
  - unfold delay. rewrite IHt1, IHt2, IHt3 by assumption. reflexivity.
  - rewrite IHt by assumption. f_equal. apply map_ext_Forall. fmp2. unfold delay. rewrite Hx by assumption. reflexivity.
  - rewrite cinfo_agree. f_equal.
    + unfold case_pars. f_equal; [apply map_ext_Forall; fmp2; auto|].
      destruct (T.pinvert p) eqn:E; [|reflexivity]. cbn in *. fall. specialize (H0 _ eq_refl).
      apply map_ext_Forall. fmp2. auto.
    + auto.
    + auto.
    + f_equal.
      * unfold case_ctxs. destruct (case_view Σ ci p brs) as [ctxs|] eqn:Ecv; [|reflexivity].
        destruct lvl as [|l]; [reflexivity|]. apply map_ext_in. intros ctx Hctx. apply ctx_trans_agree.
        intros pre na b post E. destruct (LazyFrontEnv.eo_view _ HE _ _ _ _ Ecv ctx Hctx pre na b post E) as (_ & Hcl & _).
        apply IHl; [lia|exact Hcl].
      * apply map_ext_Forall. fmp2. unfold test_branch in Hx'. auto.
  - f_equal. auto.
  - f_equal. apply map_ext_Forall. fmp2. unfold test_def in Hx'. bsplit. destruct Hx as [Hxt Hxb].
    rewrite Hxt, Hxb by assumption. reflexivity.
  - f_equal. f_equal. apply map_ext_Forall. fmp2. unfold test_def in Hx'. bsplit. destruct Hx as [Hxt Hxb].
    unfold delay. rewrite Hxt, Hxb by assumption. atoms. reflexivity.
Qed.

Lemma case_ctxs_agree lvl ci p brs : case_ctxs Σ tb1 lvl ci p brs = case_ctxs Σ tb2 lvl ci p brs.
Proof.
  unfold case_ctxs. destruct (case_view Σ ci p brs) as [ctxs|] eqn:Ecv; [|reflexivity].
  destruct lvl as [|l]; [reflexivity|]. apply map_ext_in. intros ctx Hctx. apply ctx_trans_agree.
  intros pre na b post E. destruct (LazyFrontEnv.eo_view _ HE _ _ _ _ Ecv ctx Hctx pre na b post E) as (_ & Hcl & _).
  apply tr_closed_agree, Hcl.
Qed.

(** ** 2. Lifting across tables

    [lift_all n k d1 d2]: every variable reads the same, lifted by [n]
    above [k] at depth [d1] with [tb1], and unlifted at depth [d2] with
    [tb2] (D1's [lift_ok] with two tables and no closedness side). *)
Definition lift_all (n k d1 d2 : nat) : Prop := forall j, trv tb1 d1 (lvar n k j) = trv tb2 d2 j.

Lemma lift_all_S n k d1 d2 : lift_all n k d1 d2 -> lift_all n (S k) (S d1) (S d2).
Proof. intros H [|j]; [reflexivity|]. rewrite lvar_S, !trv_S. f_equal. apply H. Qed.

Lemma lift_all_plus m n k d1 d2 : lift_all n k d1 d2 -> lift_all n (m + k) (m + d1) (m + d2).
Proof. induction m; cbn; auto. intros H. apply lift_all_S. auto. Qed.

Theorem tr_lift2 : forall lvl t n k d1 d2, lift_all n k d1 d2 ->
  trans_at Σ tb1 lvl strict_policy d1 (T.lift n k t) = trans_at Σ tb2 lvl strict_policy d2 t.
Proof.
  intros lvl t. induction t using ast_ind; intros n0 k0 d1 d2 Hok; cbn [T.lift]; autorewrite with tr; atoms;
    cbn [delay strict_policy].
  all: try reflexivity.
  - specialize (Hok n). unfold trv, lvar in Hok. destruct (Nat.leb k0 n); exact Hok.
  - auto.
  - f_equal; eauto using lift_all_S.
  - f_equal; eauto using lift_all_S.
  - f_equal; eauto using lift_all_S.
  - f_equal; [eauto|]. rewrite map_map. apply map_ext_Forall. fmp. eauto.
  - rewrite case_view_map, cinfo_of_map, case_ctxs_map, cinfo_agree, case_ctxs_agree. cbn [T.pcontext map_predicate]. f_equal.
    + unfold case_pars. cbn. rewrite !map_map. f_equal; [apply map_ext_Forall; fmp; eauto|].
      destruct (T.pinvert p) eqn:E; cbn in *; [|reflexivity]. rewrite map_map.
      specialize (H0 _ eq_refl). apply map_ext_Forall. fmp. eauto.
    + apply IHt. apply lift_all_plus. exact Hok.
    + eauto.
    + f_equal. rewrite map_map. apply map_ext_Forall. fmp. destruct x; cbn. apply Hx. apply lift_all_plus. exact Hok.
  - f_equal. eauto.
  - f_equal. rewrite map_map. apply map_ext_Forall. fmp. destruct Hx as [H1 H2]. cbn. rewrite length_map.
    rewrite (H1 n0 k0 d1 d2 Hok), (H2 n0 (#|mfix| + k0) (#|mfix| + d1) (#|mfix| + d2) (lift_all_plus _ _ _ _ _ Hok)).
    reflexivity.
  - rewrite cofix_meta_map. f_equal. rewrite map_map, length_map. f_equal. apply map_ext_Forall. fmp.
    destruct Hx as [H1 H2]. cbn. atoms.
    rewrite (H1 n0 k0 d1 d2 Hok), (H2 n0 (#|mfix| + k0) (#|mfix| + d1) (#|mfix| + d2) (lift_all_plus _ _ _ _ _ Hok)).
    reflexivity.
Qed.

End Agree.

(** ** 3. The leaves of a lifted term *)

Definition lsh (n : nat) (l : leaf) : leaf :=
  match l with Latom (AHyp j) => Latom (AHyp (j + n)) | l => l end.

Lemma map_concat {X Y} (f : X -> Y) (l : list (list X)) : map f (concat l) = concat (map (map f) l).
Proof. induction l; cbn; [reflexivity|]. rewrite map_app. f_equal. auto. Qed.

Section LeavesLift.
Variable Σ : E.global_declarations.
Hypothesis HE : LazyFrontEnv.env_ok Σ.

Lemma case_leaves_sh lvl ci p brs n : map (lsh n) (case_leaves Σ lvl ci p brs) = case_leaves Σ lvl ci p brs.
Proof.
  apply map_id_Forall. apply Forall_forall. intros l Hl. unfold case_leaves in Hl.
  destruct (case_view Σ ci p brs) as [ctxs|] eqn:Ecv; [|destruct Hl].
  destruct lvl as [|k]; [destruct Hl as [<-|[]]; reflexivity|].
  apply LazyFrontEnv.in_concat_map in Hl as (ctx & Hctx & Hl).
  apply LazyFrontEnv.in_ctx_leaves in Hl as (pre & na & b & post & E & Hl).
  destruct (LazyFrontEnv.eo_view _ HE _ _ _ _ Ecv ctx Hctx pre na b post E) as (_ & Cb & _).
  destruct l as [[j| | | | |]| | | | |]; try reflexivity.
  exfalso. exact (LazyFrontEnv.leaves_closed Σ HE k b _ Cb j Hl).
Qed.

Theorem lv_lift_sh : forall lvl t d n, leaves_at lvl Σ d (T.lift n d t) = map (lsh n) (leaves_at lvl Σ d t).
Proof.
  intros lvl t. induction t using ast_ind; intros d n0; cbn [T.lift]; autorewrite with lv; rewrite ?map_app; cbn [map lsh].
  all: try reflexivity.
  - destruct (Nat.leb_spec d n) as [E|E].
    + destruct (Nat.ltb_spec (n0 + n) d), (Nat.ltb_spec n d); try lia. cbn. do 3 f_equal. lia.
    + destruct (Nat.ltb_spec n d); [reflexivity|lia].
  - auto.
  - f_equal; auto.
  - f_equal; auto.
  - f_equal; [auto|f_equal; auto].
  - f_equal; [auto|]. rewrite map_concat, !map_map. f_equal. apply map_ext_Forall. fmp. auto.
  - rewrite case_view_map, ninv_map_predicate, case_leaves_map. cbn [T.pparams T.pinvert T.preturn T.pcontext map_predicate T.puinst id].
    rewrite !List.map_app, case_leaves_sh, IHt, IHt0.
    assert (Ep : concat (map (leaves_at lvl Σ d) (map (T.lift n0 d) (T.pparams p))) =
                 map (lsh n0) (concat (map (leaves_at lvl Σ d) (T.pparams p)))).
    { rewrite map_concat, !map_map. f_equal. apply map_ext_Forall. fmp. auto. }
    assert (Ei : match option_map (map (T.lift n0 d)) (T.pinvert p) with Some l => concat (map (leaves_at lvl Σ d) l) | None => [] end =
                 map (lsh n0) match T.pinvert p with Some l => concat (map (leaves_at lvl Σ d) l) | None => [] end).
    { destruct (T.pinvert p) eqn:E; cbn; [|reflexivity]. rewrite map_concat, !map_map. f_equal. apply map_ext_Forall.
      specialize (H0 _ eq_refl). fmp. auto. }
    assert (Eb : concat (map (fun br => leaves_at lvl Σ (#|T.bcontext br| + d) (T.bbody br)) (map_branches_k (T.lift n0) d brs)) =
                 map (lsh n0) (concat (map (fun br => leaves_at lvl Σ (#|T.bcontext br| + d) (T.bbody br)) brs))).
    { rewrite map_concat, !map_map. f_equal. apply map_ext_Forall. fmp. destruct x; cbn. auto. }
    rewrite Ep, Ei, Eb. reflexivity.
  - rewrite IHt. reflexivity.
  - rewrite map_concat, !map_map, length_map. f_equal. apply map_ext_Forall. fmp. destruct x, Hx; cbn in *.
    rewrite map_app. f_equal; auto.
  - rewrite cofix_meta_map, map_app, map_concat, !map_map, length_map. do 2 f_equal.
    f_equal; try (apply map_ext; reflexivity). f_equal. apply map_ext_Forall. fmp. destruct x, Hx; cbn in *.
    rewrite map_app. f_equal; auto.
Qed.

End LeavesLift.

(** ** 4. The tables at depth *)

(** [k] binders entered below the loaded context; [ng] the program's
    atom count (binder [i], counted from the loaded context outwards, is
    the atom [ng + i]). *)
Definition tb_at (T : tables) (ng : gidx) (k : nat) : tables :=
  mktables
    (fun a => match a with
              | AHyp j => if Nat.ltb j k then gidx_add_nat ng (k - 1 - j) else tb_atom T (AHyp (j - k))
              | a => tb_atom T a
              end)
    (tb_ctor T) (tb_ind T) (tb_inst T) (tb_proj T)
    (fun g => if gidx_ltb g ng then match tb_atom_of T g with AHyp j => AHyp (j + k) | a => a end
              else AHyp (k - 1 - gidx_diff g ng))
    (tb_ctor_of T) (tb_ind_of T) (tb_inst_of T) (tb_proj_of T).

Lemma tb_at_agree T ng k : tb_agree (tb_at T ng k) T.
Proof.
  unfold tb_agree. repeat split; try reflexivity.
  intros a Ha. destruct a; cbn; try reflexivity. exfalso. exact (Ha j eq_refl).
Qed.

Lemma tb_at_lift T ng k : lift_all (tb_at T ng k) T k 0 0 0.
Proof.
  intros j. unfold trv, lvar. cbn [Nat.leb]. rewrite !Nat.sub_0_r.
  destruct (Nat.ltb_spec (k + j) 0); [lia|]. destruct (Nat.ltb_spec j 0); [lia|].
  cbn [tb_atom tb_at]. destruct (Nat.ltb_spec (k + j) k); [lia|]. do 3 f_equal. lia.
Qed.

(** The level clause: the [i]-th binder's atom reads back as [AHyp] of
    its index at depth [k], i.e. [tRel (k - 1 - i)] at depth [0]
    ([ValueSpec.fresh_means]: [tRel (d' - 1 - d)]). *)
Lemma tb_at_level T ng k i : i < k -> tb_atom_of (tb_at T ng k) (gidx_add_nat ng i) = AHyp (k - 1 - i).
Proof.
  intros Hi. cbn. rewrite gidx_ltb_spec, gidx_to_nat_add.
  destruct (Nat.ltb_spec (gidx_to_nat ng + i) (gidx_to_nat ng)); [lia|].
  rewrite gidx_diff_spec, gidx_to_nat_add. do 2 f_equal. lia.
Qed.

Lemma tb_at_binder T ng k j : j < k -> tb_atom (tb_at T ng k) (AHyp j) = gidx_add_nat ng (k - 1 - j).
Proof. intros Hj. cbn. destruct (Nat.ltb_spec j k); [reflexivity|lia]. Qed.

Lemma tb_at_hyp T ng k j : k <= j -> tb_atom (tb_at T ng k) (AHyp j) = tb_atom T (AHyp (j - k)).
Proof. intros Hj. cbn. destruct (Nat.ltb_spec j k); [lia|reflexivity]. Qed.

(** The program-leaf predicate at depth: the binders, and the loaded
    leaves with the hypotheses renamed. *)
Definition L_at (L : leaf -> Prop) (k : nat) (l : leaf) : Prop :=
  match l with
  | Latom (AHyp j) => j < k \/ (k <= j /\ L (Latom (AHyp (j - k))))
  | l => L l
  end.

Lemma L_at_lsh L k l : L l -> L_at L k (lsh k l).
Proof.
  intros H. destruct l as [[j| | | | |]| | | | |]; cbn; auto.
  right. split; [lia|]. replace (j + k - k) with j by lia. exact H.
Qed.

Lemma L_at_nohyp L k l : L l -> (forall j, l <> Latom (AHyp j)) -> L_at L k l.
Proof. intros H Hn. destruct l as [[j| | | | |]| | | | |]; cbn; auto. exfalso. exact (Hn j eq_refl). Qed.

Lemma hyp_dec a : {j | a = AHyp j} + (forall j, a <> AHyp j).
Proof. destruct a; try (right; intros j' E; discriminate E). left. exists j. reflexivity. Qed.

Section FrontAt.
Variables (Σ : E.global_declarations) (Γ : E.context) (lvl : nat) (T : tables) (rd : readings)
  (glob : gidx -> il) (F : flags) (body : gidx -> option T.term) (L : leaf -> Prop) (ng : nat).
Hypothesis HE : LazyFrontEnv.env_ok Σ.
Hypothesis FO : LazyFrontOk.front_ok Σ Γ lvl T rd glob F body L.
(** the loaded atoms are below [ng] (the table membership, [iscoped]) *)
Hypothesis Hng : forall a, L (Latom a) -> gidx_to_nat (tb_atom T a) < ng.
(** atoms at or above [ng] have no δ body *)
Hypothesis Hbody : forall g, ng <= gidx_to_nat g -> body g = None.

Lemma atom_body_nohyp Δ a : (forall j, a <> AHyp j) -> atom_body Σ (Δ ++ Γ) a = atom_body Σ Γ a.
Proof. intros H. destruct a; try reflexivity. exfalso. exact (H j eq_refl). Qed.

(** **The device**: WP-D2's [front_ok] at the loaded context gives it at
    every assumption extension [Δ ++ Γ], with the tables [tb_at] and the
    leaves [L_at]: D1/D3/C3 then apply verbatim at depth [#|Δ| + #|Γ|]. *)
Theorem front_ok_at Δ k : #|Δ| = k -> Forall (fun d => B.decl_body d = None) Δ ->
  LazyFrontOk.front_ok Σ (Δ ++ Γ) lvl (tb_at T (gidx_of_nat ng) k) rd glob F body (L_at L k).
Proof.
  intros Ek HΔ.
  pose proof (LazyFrontOk.fo_flags _ _ _ _ _ _ _ _ _ FO) as EF.
  constructor; [|exact EF].
  intros l Hl. pose proof (LazyFrontOk.fo_leaf _ _ _ _ _ _ _ _ _ FO) as FL.
  destruct l as [a|i k' u|i b|u o|p|].
  2-6: exact (FL _ Hl).
  unfold LazyFrontOk.leaf_ok.
  destruct (hyp_dec a) as [[j ->]|Hn].
  - cbn in Hl. destruct Hl as [Hj|[Hj HL]].
    + (* a binder of Δ: no body *)
      split.
      * cbn [LazyReadbackTrans.leaf_inv]. rewrite tb_at_binder by exact Hj. rewrite tb_at_level by lia. f_equal. lia.
      * rewrite tb_at_binder by exact Hj.
        assert (Eb : atom_body Σ (Δ ++ Γ) (AHyp j) = None).
        { cbn. rewrite nth_error_app1 by lia. destruct (nth_error Δ j) as [d|] eqn:Ed.
          - rewrite (proj1 (Forall_forall _ _) HΔ d (nth_error_In _ _ Ed)). reflexivity.
          - apply nth_error_None in Ed. lia. }
        rewrite Eb, EF. cbn. rewrite Hbody by (rewrite gidx_to_nat_add, gidx_to_of; lia). split; [reflexivity|]. discriminate.
    + (* a hypothesis of Γ, renamed *)
      destruct (FL _ HL) as [Hi [Hd Hb]]. cbn [LazyReadbackTrans.leaf_inv] in Hi.
      pose proof (Hng _ HL) as Hg.
      assert (Eab : atom_body Σ (Δ ++ Γ) (AHyp j) =
                    option_map (T.lift k 0) (atom_body Σ Γ (AHyp (j - k)))).
      { cbn. rewrite nth_error_app2 by lia. rewrite Ek.
        change (@nth_error (B.context_decl term) Γ (j - k)) with (@nth_error E.context_decl Γ (j - k)). destruct (nth_error Γ (j - k)) as [d|]; [|reflexivity].
        destruct (B.decl_body d) as [b|]; [|reflexivity]. cbn. f_equal.
        rewrite simpl_lift by lia. f_equal. lia. }
      split; [|split].
      * cbn [LazyReadbackTrans.leaf_inv]. rewrite tb_at_hyp by exact Hj. cbn. rewrite gidx_ltb_of_nat. destruct (Nat.ltb_spec (gidx_to_nat (tb_atom T (AHyp (j - k)))) ng); [|lia].
        rewrite Hi. f_equal. lia.
      * rewrite tb_at_hyp by exact Hj. rewrite Hd, Eab. destruct (atom_body Σ Γ (AHyp (j - k))); reflexivity.
      * intros v Hv. rewrite Eab in Hv. destruct (atom_body Σ Γ (AHyp (j - k))) as [v0|] eqn:E0; [|discriminate].
        injection Hv as <-. destruct (Hb v0 eq_refl) as (Hg0 & Hp0 & HL0 & _).
        rewrite tb_at_hyp by exact Hj. split; [|split; [|split]].
        -- rewrite Hg0. symmetry. apply (tr_lift2 Σ HE _ _ (tb_at_agree T (gidx_of_nat ng) k)). apply tb_at_lift.
        -- rewrite LazyFrontRaw.pfrag_lift. exact Hp0.
        -- rewrite (lv_lift_sh Σ HE lvl v0 0 k). apply Forall_map_intro. apply Forall_forall.
           intros l' Hl'. apply L_at_lsh. exact (proj1 (Forall_forall _ _) HL0 l' Hl').
        -- intros c u' E. discriminate.
  - (* any other atom: the tables and the bodies are [T]'s and [Γ]'s *)
    assert (HL : L (Latom a)) by (destruct a; try exact Hl; exfalso; exact (Hn j eq_refl)).
    destruct (FL _ HL) as [Hi [Hd Hb]]. cbn [LazyReadbackTrans.leaf_inv] in Hi.
    pose proof (Hng _ HL) as Hg.
    assert (Ea : tb_atom (tb_at T (gidx_of_nat ng) k) a = tb_atom T a) by (apply (tb_at_agree T (gidx_of_nat ng) k), Hn).
    split; [|split].
    + cbn [LazyReadbackTrans.leaf_inv]. rewrite Ea. cbn. rewrite gidx_ltb_of_nat. destruct (Nat.ltb_spec (gidx_to_nat (tb_atom T a)) ng); [|lia]. rewrite Hi.
      destruct a; try reflexivity. exfalso. exact (Hn j eq_refl).
    + rewrite Ea, atom_body_nohyp by exact Hn. exact Hd.
    + intros v Hv. rewrite atom_body_nohyp in Hv by exact Hn. destruct (Hb v Hv) as (Hg0 & Hp0 & HL0 & Hc0).
      assert (Hcl : T.closedn 0 v = true).
      { destruct a as [j| |c u| | |]; try (cbn in Hv; discriminate).
        - exfalso. exact (Hn j eq_refl).
        - exact (Hc0 c u eq_refl). }
      rewrite Ea. split; [|split; [exact Hp0|split; [|exact Hc0]]].
      * rewrite Hg0. symmetry. apply (tr_closed_agree Σ HE _ _ (tb_at_agree T (gidx_of_nat ng) k)). exact Hcl.
      * apply Forall_forall. intros l' Hl'. apply L_at_nohyp; [exact (proj1 (Forall_forall _ _) HL0 l' Hl')|].
        intros j E. subst l'. exact (LazyFrontEnv.leaves_closed Σ HE lvl v 0 Hcl j Hl').
Qed.
End FrontAt.

(** ** 5. Depth to depth: entering more binders *)

Lemma tb_agree_sym tb1 tb2 : tb_agree tb1 tb2 -> tb_agree tb2 tb1.
Proof.
  intros (H1 & H2 & H3 & H4 & H5). repeat split; intros; symmetry; auto.
Qed.

Lemma tb_agree_trans tb1 tb2 tb3 : tb_agree tb1 tb2 -> tb_agree tb2 tb3 -> tb_agree tb1 tb3.
Proof.
  intros (H1 & H2 & H3 & H4 & H5) (G1 & G2 & G3 & G4 & G5). repeat split; intros; [rewrite H1, G1|rewrite H2, G2|rewrite H3, G3|rewrite H4, G4|rewrite H5, G5]; auto.
Qed.

Lemma tb_at_agree2 T ng k k' : tb_agree (tb_at T ng k') (tb_at T ng k).
Proof. eapply tb_agree_trans; [apply tb_at_agree|apply tb_agree_sym, tb_at_agree]. Qed.

(** [m] more binders: an atom named [AHyp j] at depth [k] is [AHyp (m + j)]
    at depth [m + k]. *)
Lemma tb_at_shift T ng k m : lift_all (tb_at T ng (m + k)) (tb_at T ng k) m 0 0 0.
Proof.
  intros j. unfold trv, lvar. cbn [Nat.leb]. rewrite !Nat.sub_0_r.
  destruct (Nat.ltb_spec (m + j) 0); [lia|]. destruct (Nat.ltb_spec j 0); [lia|].
  cbn [tb_atom tb_at]. destruct (Nat.ltb_spec (m + j) (m + k)), (Nat.ltb_spec j k); try lia.
  - do 2 f_equal. lia.
  - do 3 f_equal. lia.
Qed.

Lemma L_at_shift L k m l : L_at L k l -> L_at L (m + k) (lsh m l).
Proof.
  destruct l as [[j| | | | |]| | | | |]; cbn; auto. intros [H|[H1 H2]]; [left; lia|right; split; [lia|]].
  replace (j + m - (m + k)) with (j - k) by lia. exact H2.
Qed.
