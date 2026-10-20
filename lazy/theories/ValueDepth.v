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
  - rewrite cofix_meta_map, map_concat, !map_map, length_map. do 3 f_equal. apply map_ext_Forall. fmp. destruct x, Hx; cbn in *.
    rewrite map_app. f_equal; auto.
Qed.

End LeavesLift.
