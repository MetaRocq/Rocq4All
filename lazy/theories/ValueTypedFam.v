(* Distributed under the terms of the MIT license. *)
(** * W2w-A: the instance of W1's typed family ([ILLazyTyped.tfam]) at the closure typing

    The index of a configuration is [x = (T, R)]: the PCUIC term the configuration stands for and
    its type, at a fixed context [Γ] (every value of a run is typed at the run's [Γ]).
    - [tf_eval t env args x]: [ceval Γ t env args T R] (lane 1).
    - [tf_apply v args x]: [capply Γ v args T' R] at some [T'] convertible to [T] at [R].  The
      slack [T'] is needed by the rows whose W1 statement gives the applied value at the outer
      index itself ([H_ctor_block], [pk_par]/[pk_field]/[pk_accu]): their lane rows reach a term
      [T'] with [rs Γ T T'] (the fields, typed up to conversion), not [T].
    - [tf_val x v]: [∑ t', vty Γ v t' R × conv Γ T t' R] (lane 1's [post] without [Tbot]).
    - [tf_nest fn t env rest all skip x]: the register [fn] applied to [all] is a [capply] at
      [T0] (convertible to [T]), which the β/fix steps taken so far reduce ([reds_nb]) to the
      term [T1] at which the code [t] in [env] applied to [rest] is a [ceval].
    - [tf_slot g v]: lane 1's [slot_ok Γ g v].

    [vrows] discharges every field of W1's [trows] at [gr_none]/[hk_none] from the lane lemmas
    ([ValueTypedRowsEval], [ValueTypedRowsCase], [ValueTypedRowsIota]).  Section hypotheses
    (discharged by W3i from the front end's tables):
    - [hNoBad]: no [Lbad] leaf (lane 1's section hypothesis);
    - [hshape r]: [ctor_shape_ok r (mr_npars mr r) (mr_arity mr r)];
    - [hproj p r]: [proj_ok (mr_rd mr) p r];
    - [hiota]: [iota_ok mr] (also feeds lane 2's [ck_iota_let]). *)

From Stdlib Require Import List Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICLiftSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.Template Require Ast TemplateBasicAst.
From IL2 Require Import GIdx IL ILRed ILDecode ILMachine ILLazyMachine ILLazyDecode ILLazyInv ILLazyTyped Thunk.
From IL2 Require ILLazySound.
From MetaRocq.Lazy Require Import LazyGuard Red1aNb ValueTypedSubst ValueTyped ValueTypedReadback
  ValueTypedRowsEval ValueTypedRowsCase ValueTypedRowsIota.
From MetaRocq.Lazy Require LazyFront.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
Import ListNotations.
Local Open Scope type_scope.
Local Arguments Thunk.force : simpl never.

Section Fam.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ).
Context (decls : Ast.Env.global_declarations) (tbd : nat -> LazyFront.tables) (Ld : nat -> LazyFront.leaf -> Prop).
Hypothesis hNoBad : forall n, ~ Ld n LazyFront.Lbad.
Context (F : flags) (mr : mreadings).

Local Abbreviation vty := (vty Σ decls tbd Ld).
Local Abbreviation ceval := (ceval (Σ := Σ) decls tbd Ld).
Local Abbreviation capply := (capply (Σ := Σ) decls tbd Ld).
Local Abbreviation ccase := (ValueTypedRowsCase.ccase (Σ := Σ) decls tbd Ld).
Local Abbreviation conv Γ t u A := (cumulSpec0 typing Σ Γ Conv t u A).
Local Abbreviation rs := (rs (Σ := Σ)).
Local Abbreviation ltf := (ltf (Σ := Σ) decls tbd Ld).

(** Row hypotheses on the readings (W3i). *)
Hypothesis hshape : forall r, ctor_shape_ok (Σ := Σ) decls tbd Ld r (mr_npars mr r) (mr_arity mr r).
Hypothesis hproj : forall p r, proj_ok decls tbd Ld (mr_rd mr) p r.
Hypothesis hiota : iota_ok (Σ := Σ) decls tbd Ld mr.


Context (Γ : context).

(** ** The family *)

Definition vf_val (x : term × term) (v : tvalue) : Type := ∑ t', vty Γ v t' x.2 × conv Γ x.1 t' x.2.
Definition vf_apply (v : tvalue) (args : list tvalue) (x : term × term) : Type :=
  ∑ T', capply Γ v args T' x.2 × conv Γ x.1 T' x.2.
Definition vf_nest (fn : tvalue) (t : il) (env rest all : list tvalue) (skip : bool) (x : term × term) : Type :=
  ∑ T0 T1, capply Γ fn all T0 x.2 × conv Γ x.1 T0 x.2 × reds_nb Σ Γ T0 T1 × ceval Γ t env rest T1 x.2.

Definition vfam : tfam (term × term) :=
  {| tf_eval := fun t env args x => ceval Γ t env args x.1 x.2;
     tf_apply := vf_apply; tf_val := vf_val; tf_nest := vf_nest;
     tf_slot := slot_ok (Σ := Σ) decls tbd Ld Γ |}.

(** ** Glue *)

Lemma ceval_typing {c env args T R} : ceval Γ c env args T R -> Σ ;;; Γ |- T : R.
Proof. intros h. destruct h; assumption. Qed.

Lemma capply_typing {v args T R} : capply Γ v args T R -> Σ ;;; Γ |- T : R.
Proof. intros (tv & Tv & sp & _ & _ & _ & h). exact h. Qed.

Lemma ceval_nmh {c env args T R} : ceval Γ c env args T R -> nmh c = true.
Proof. intros h. destruct h as [? ? ? ? ? ? _ (_ & _ & hn) | ? ? ? ? ? ? ? _ (_ & _ & hn)]; exact hn. Qed.

Lemma vty_not_bot {v t A} : vty Γ v t A -> v <> Tbot.
Proof. intros h. induction h; try discriminate. exact IHh. Qed.

Lemma ap_of_capply {v args x} : capply Γ v args x.1 x.2 -> vf_apply v args x.
Proof. intros h. exists x.1. split; [exact h|exact (conv_refl (capply_typing h))]. Qed.

Lemma ap_of_rs {v args x T'} : Σ ;;; Γ |- x.1 : x.2 -> rs Γ x.1 T' -> capply Γ v args T' x.2 -> vf_apply v args x.
Proof. intros ht r h. exists T'. split; [exact h|exact (r _ ht)]. Qed.

Lemma val_of_vty {v T' x} : conv Γ x.1 T' x.2 -> vty Γ v T' x.2 -> vf_val x v.
Proof. intros c h. exists T'. split; [exact h|exact c]. Qed.

Lemma val_of_vty_refl {v x} : vty Γ v x.1 x.2 -> vf_val x v.
Proof. intros h. exact (val_of_vty (conv_refl (vty_typing wfΣ hInj h)) h). Qed.

Lemma to_conv {T' x} : conv Γ x.1 T' x.2 -> ILLazyTyped.to vfam (T', x.2) x.
Proof. intros c v (t' & hv & c'). exists t'. split; [exact hv|exact (conv_trans wfΣ c c')]. Qed.

Lemma to_rs {T' x} : Σ ;;; Γ |- x.1 : x.2 -> rs Γ x.1 T' -> ILLazyTyped.to vfam (T', x.2) x.
Proof. intros ht r. exact (to_conv (r _ ht)). Qed.

Lemma to_refl x : ILLazyTyped.to vfam x x.
Proof. intros v h. exact h. Qed.

Lemma tblock_ok_vty {sc t A} : vty Γ sc t A -> tblock_ok sc.
Proof. intros h. destruct sc; cbn; try exact I. exact (vty_block_np decls tbd Ld h). Qed.

(** The thunk clause of [tk_ok] in the lanes' shape. *)
Lemma tk_clause {p e th T0 R0} : ILLazyTyped.tk_ok vfam p e th -> ceval Γ p e [] T0 R0 ->
  (Thunk.force th = Tbot) + ∑ t', vty Γ (Thunk.force th) t' R0 × (is_thunk (Thunk.force th) = false) × conv Γ T0 t' R0.
Proof.
  intros htk hc. destruct (htk (T0, R0) hc) as [e0|[(t' & hv & c) hn]]; [left; exact e0|right].
  exists t'. split; [exact hv|split; [exact hn|exact c]].
Qed.

(** W1's shapes at [vfam] are those at lane 2's [ltf Γ] (same eval/val fields). *)
Lemma tk_ok_ltf {p e th} : ILLazyTyped.tk_ok vfam p e th -> ILLazyTyped.tk_ok (ltf Γ) p e th.
Proof. intros h. exact h. Qed.

Lemma mk_ok_ltf {ps e vs} : ILLazyTyped.mk_ok vfam ps e vs -> ILLazyTyped.mk_ok (ltf Γ) ps e vs.
Proof. intros h. exact h. Qed.

Lemma ctx_ok_ltf {parv cx rf s} : ILLazyTyped.ctx_ok vfam parv cx rf s -> ILLazyTyped.ctx_ok (ltf Γ) parv cx rf s.
Proof. intros h. induction h; constructor; assumption. Qed.

Lemma case_ok_ltf {npar sc fields} : ILLazyTyped.case_ok vfam mr npar sc fields -> ILLazyTyped.case_ok (ltf Γ) mr npar sc fields.
Proof. intros h. exact h. Qed.

(** ** The rows *)

Local Abbreviation E := (tf_eval vfam).
Local Abbreviation Ap := (tf_apply vfam).
Local Abbreviation V := (tf_val vfam).
Local Abbreviation N := (tf_nest vfam).

Lemma vr_rel i env args x v : E (Irel i) env args x -> inth i env = Some v -> Ap v args x.
Proof. intros h e. exact (ap_of_capply (row_rel decls tbd Ld h e)). Qed.

Lemma vr_atom_glob g env args x v : E (Iatom g) env args x -> tf_slot vfam g v ->
  Ap v args x + ((v = Taccu (TAid g) []) * (quot_pos gr_none (TAid g) = None) * V x (Taccu (TAid g) args)).
Proof.
  intros h hs. destruct (row_atom_glob wfΣ hInj decls tbd Ld hNoBad h hs) as [hc|[e hv]].
  - left. exact (ap_of_capply hc).
  - right. split; [split; [exact e|apply quot_pos_none]|exact (val_of_vty_refl hv)].
Qed.

Lemma vr_atom_free g env args x : E (Iatom g) env args x -> f_delta F g = false ->
  Ap (Taccu (TAid g) []) args x + ((quot_pos gr_none (TAid g) = None) * V x (Taccu (TAid g) args)).
Proof.
  intros h _. right. split; [apply quot_pos_none|].
  exact (val_of_vty_refl (row_atom_free wfΣ hInj decls tbd Ld hNoBad h)).
Qed.

Lemma vr_prod na A B env args x : E (Iprod na A B) env args x ->
  (args = []) * ∑ x0, E A env [] x0 *
    (forall vA, vA <> Tbot -> V x0 vA -> V x (Tprod na vA (Tclos (Ilam na A B) env))).
Proof.
  intros h. destruct (row_prod wfΣ hInj decls tbd Ld h) as [ea (T0 & sA & hA & k)].
  split; [exact ea|]. exists (T0, tSort sA). split; [exact hA|].
  intros vA _ (cA & hv & c). exact (k vA cA hv c).
Qed.

Lemma vr_lam na A b env args x : E (Ilam na A b) env args x -> Ap (Tclos (Ilam na A b) env) args x.
Proof. intros h. exact (ap_of_capply (row_lam decls tbd Ld h)). Qed.

Lemma vr_let_zeta na d A b env args x : E (Ilet na d A b) env args x -> f_zeta F = true ->
  ∑ x0, E d env [] x0 * (forall vd, vd <> Tbot -> V x0 vd -> ∑ x', E b (vd :: env) args x' * ILLazyTyped.to vfam x' x).
Proof.
  intros h _. destruct (row_let_zeta wfΣ hInj decls tbd Ld h) as (T0 & R0 & hd & k).
  exists (T0, R0). split; [exact hd|]. intros vd _ (td & hv & c).
  destruct (k vd td hv c) as (T' & hb & r). exists (T', x.2). split; [exact hb|exact (to_rs (ceval_typing h) r)].
Qed.

Lemma vr_let_accu na d A b env args x : E (Ilet na d A b) env args x -> f_zeta F = false ->
  V x (Taccu (TAlet na d A b env) args).
Proof. intros h _. exact (val_of_vty_refl (row_let_accu decls tbd Ld h)). Qed.

Lemma vr_app f a env args x : E (Iapp f a) env args x -> ctor_head f = None ->
  ∑ x0, E a env [] x0 * (forall va, va <> Tbot -> V x0 va -> ∑ x', E f env (va :: args) x' * ILLazyTyped.to vfam x' x).
Proof.
  intros h hf. pose proof (hs := ctor_head_strip_app f a (ceval_nmh h) hf).
  destruct (row_app wfΣ hInj decls tbd Ld hNoBad hs h) as (T0 & R0 & ha & k).
  exists (T0, R0). split; [exact ha|]. intros va _ (ta & hv & c).
  destruct (k va ta hv c) as (T' & hb & r). exists (T', x.2). split; [exact hb|exact (to_rs (ceval_typing h) r)].
Qed.

Lemma All2_flip_V {xs : list (term × term)} {fs} : All2 V xs fs ->
  All2 (fun v p => post (Σ := Σ) decls tbd Ld Γ p.1 p.2 v × (v <> Tbot)) fs xs.
Proof.
  intros h. induction h as [|x0 v xs fs (t' & hv & c) _ IH]; constructor; [|exact IH].
  split; [right; exists t'; split; [exact hv|exact c]|exact (vty_not_bot hv)].
Qed.

Lemma vr_ctor_block f a r env args x : E (Iapp f a) env args x -> ctor_head f = Some r ->
  spine_len (Iapp f a) = (mr_npars mr r + mr_arity mr r)%nat ->
  ∑ xs, All2 (fun t x0 => E t env [] x0) (ILLazySound.lastn (mr_arity mr r) (ILLazySound.spine_args (Iapp f a))) xs *
    (forall fs, All2 V xs fs ->
       Ap (Tblock r (mr_npars mr r) (Iapp f a) (tblock_env (Iapp f a) (mr_arity mr r) env) fs) args x).
Proof.
  intros h hr hl. pose proof (ha := ILLazySound.ctor_head_some f r hr).
  destruct (row_ctor_block wfΣ hInj decls tbd Ld (c := Iapp f a) (r := r) h ha hl) as (pr & hpr & k).
  exists pr. split.
  - unfold ILLazySound.lastn. rewrite <- ILLazySound.spine_len_args, hl.
    replace (mr_npars mr r + mr_arity mr r - mr_arity mr r) with (mr_npars mr r) by lia. exact hpr.
  - intros fs hfs. destruct (k fs (All2_flip_V hfs)) as (T' & hc & rr).
    exact (ap_of_rs (ceval_typing h) rr hc).
Qed.

Lemma vr_ctor_spine f a r env args x : E (Iapp f a) env args x -> ctor_head f = Some r ->
  spine_len (Iapp f a) <> (mr_npars mr r + mr_arity mr r)%nat ->
  ∑ xs, All2 (fun t x0 => E t env [] x0) (ILLazySound.spine_args (Iapp f a)) xs *
    (forall vs, All2 V xs vs -> ∑ x', E (Ictor r) env (vs ++ args) x' * ILLazyTyped.to vfam x' x).
Proof.
  intros h hr hl. exfalso.
  exact (row_ctor_spine wfΣ hInj decls tbd Ld (hshape r) h (ILLazySound.ctor_head_some f r hr) hl).
Qed.

Lemma vr_ctor0 r env args x : E (Ictor r) env args x -> (mr_npars mr r + mr_arity mr r)%nat = 0 ->
  Ap (Tblock r 0 (Ictor r) [] []) args x.
Proof. intros h _. exact (ap_of_capply (row_ctor0 decls tbd Ld h)). Qed.

Lemma vr_ctor_accu r env args x : E (Ictor r) env args x -> (mr_npars mr r + mr_arity mr r)%nat <> 0 ->
  V x (Taccu (TActor r) args).
Proof.
  intros h _. pose proof (hc := row_ctor_accu decls tbd Ld h). destruct args as [|a args].
  - exact (val_of_vty_refl (capply_nil wfΣ hInj decls tbd Ld hc)).
  - exfalso. exact (row_ctor_applied wfΣ hInj decls tbd Ld (v := Taccu (TActor r) []) eq_refl hc).
Qed.

(** *** Matches *)

Lemma vr_case_k n G ci pars pr c brs env args x sc T' :
  Σ ;;; Γ |- x.1 : x.2 -> rs Γ x.1 T' -> ccase Γ ci pars pr c brs env sc args T' x.2 -> tblock_ok sc ->
  ILLazyTyped.case_k F mr gr_none hk_none vfam n G ci pars pr brs env args x sc.
Proof.
  intros ht r hc hb. constructor.
  - intros ctx b fields ei hl hco.
    destruct (ck_iota wfΣ hInj decls tbd Ld F mr hiota hc hb ei hl (case_ok_ltf hco)) as (T'' & hb' & r').
    exists (T'', x.2). split; [exact hb'|exact (to_rs ht (rs_trans wfΣ r r'))].
  - intros ctx b fields parv bound ei hl hco hmk hctx.
    destruct (ck_iota_let wfΣ hInj decls tbd Ld F mr hiota hc hb ei hl (case_ok_ltf hco) (mk_ok_ltf hmk) (ctx_ok_ltf hctx)) as (T'' & hb' & r').
    exists (T'', x.2). split; [exact hb'|exact (to_rs ht (rs_trans wfΣ r r'))].
  - intros b _ e. rewrite sing_fires_none in e. discriminate.
  - intros k b _ _ _ e. discriminate e.
  - intros _. pose proof (hs := row_case_stuck decls tbd Ld hc).
    refine (val_of_vty (r _ ht) (row_accu wfΣ hInj decls tbd Ld _ hs)). intros r0; discriminate.
Qed.

Lemma vr_case n G ci pars pr c brs env args x : E (Icase ci pars pr c brs) env args x ->
  ∑ x0, E c env [] x0 *
    (forall sc, sc <> Tbot -> is_thunk sc = false -> V x0 sc -> ILLazyTyped.case_k F mr gr_none hk_none vfam n G ci pars pr brs env args x sc).
Proof.
  intros h. destruct (row_case_scr wfΣ hInj decls tbd Ld h) as (T0 & R0 & hc & k).
  exists (T0, R0). split; [exact hc|]. intros sc _ _ (t' & hv & cv).
  destruct (k sc t' hv cv) as (T' & hcc & r).
  exact (vr_case_k n G ci pars pr c brs env args x sc T' (ceval_typing h) r hcc (tblock_ok_vty hv)).
Qed.

(** *** Projections *)

Lemma proj_fires_ctor {p sc} : proj_fires F mr p sc = true ->
  (tis_ctor sc = true) * (gidx_eqb (cr_ind (mr_rd mr) (tctor_r sc)) (pr_ind (mr_rd mr) p) = true) *
  (cr_c (mr_rd mr) (tctor_r sc) = 0).
Proof.
  unfold proj_fires. intros e. apply andb_prop in e as [e e3]. apply andb_prop in e as [e e2].
  apply andb_prop in e as [_ e1]. apply Nat.eqb_eq in e3. split; [split|]; assumption.
Qed.

Lemma vr_proj_k p args x sc T' :
  Σ ;;; Γ |- x.1 : x.2 -> rs Γ x.1 T' -> cproj (Σ := Σ) decls tbd Ld Γ p sc args T' x.2 ->
  ILLazyTyped.proj_k F mr vfam p args x sc.
Proof.
  intros ht r hc. constructor.
  - intros r0 np bt prho fs q th hf -> _ hq htk.
    destruct (proj_fires_ctor hf) as [[_ e1] e2]. cbn in e1, e2.
    destruct (row_proj_par wfΣ hInj decls tbd Ld (hproj p r0) hc e1 e2 hq) as (T0 & R0 & hq' & k).
    destruct (k th (tk_clause htk hq')) as (T'' & ha & r').
    exact (ap_of_rs ht (rs_trans wfΣ r r') ha).
  - intros r0 np bt prho fs a hf -> hle ha.
    destruct (proj_fires_ctor hf) as [[_ e1] e2]. cbn in e1, e2.
    destruct (row_proj_field wfΣ hInj decls tbd Ld (hproj p r0) hc e1 e2 hle ha) as (T'' & ha' & r').
    exact (ap_of_rs ht (rs_trans wfΣ r r') ha').
  - intros a0 cargs a hf -> ha.
    destruct (proj_fires_ctor hf) as [[hct e1] e2].
    destruct a0; try discriminate hct. cbn in e1, e2.
    destruct (row_proj_accu wfΣ hInj decls tbd Ld (hproj p g) hc e1 e2 ha) as (T'' & ha' & r').
    exact (ap_of_rs ht (rs_trans wfΣ r r') ha').
  - pose proof (hs := row_proj_stuck decls tbd Ld hc).
    refine (val_of_vty (r _ ht) (row_accu wfΣ hInj decls tbd Ld _ hs)). intros r0; discriminate.
Qed.

Lemma vr_proj p c env args x : E (Iproj p c) env args x ->
  ∑ x0, E c env [] x0 * (forall sc, sc <> Tbot -> is_thunk sc = false -> V x0 sc -> ILLazyTyped.proj_k F mr vfam p args x sc).
Proof.
  intros h. destruct (row_proj_scr wfΣ hInj decls tbd Ld h) as (T0 & R0 & hc & k).
  exists (T0, R0). split; [exact hc|]. intros sc _ _ (t' & hv & cv).
  destruct (k sc t' hv cv) as (T' & hcc & r).
  exact (vr_proj_k p args x sc T' (ceval_typing h) r hcc).
Qed.

(** *** Fixpoints, thunks, forcing *)

Lemma ap_step {x T' T'' v args} : conv Γ x.1 T' x.2 -> rs Γ T' T'' -> capply Γ v args T'' x.2 -> Ap v args x.
Proof. intros c r h. exists T''. split; [exact h|exact (conv_trans wfΣ c (r _ (conv_r wfΣ c)))]. Qed.

Lemma val_reds {x T' T'' v} : conv Γ x.1 T' x.2 -> reds_nb Σ Γ T' T'' -> vty Γ v T'' x.2 -> V x v.
Proof.
  intros c r h. exact (val_of_vty (conv_trans wfΣ c (fst (reds_nb_cumul wfΣ hInj (conv_r wfΣ c) r))) h).
Qed.

Lemma vr_fix mfix i env args x : E (Ifix mfix i) env args x -> Ap (Tfix mfix env i) args x.
Proof. intros h. exact (ap_of_capply (row_fix decls tbd Ld h)). Qed.

Lemma vr_ithunk p env args x : E (Ithunk p) env args x ->
  forall th, ILLazyTyped.tk_ok vfam p env th -> Ap (Tthunk (None, p, env) th) args x.
Proof.
  intros h th htk. destruct (row_mkthunk wfΣ hInj decls tbd Ld h) as (T0 & R0 & hp & k).
  exact (ap_of_capply (k th (tk_clause htk hp))).
Qed.

Lemma vr_iforce p env args x : E (Iforce p) env args x ->
  ∑ x0, E p env [] x0 * (forall v, v <> Tbot -> V x0 v ->
    (force_val v = Tbot) + ∑ x', Ap (force_val v) args x' * ILLazyTyped.to vfam x' x).
Proof.
  intros h. destruct (row_force wfΣ hInj decls tbd Ld h) as (T0 & R0 & hp & k).
  exists (T0, R0). split; [exact hp|]. intros v _ (t' & hv & c).
  destruct (k v t' hv c) as [e|(T' & ha & r)]; [left; exact e|right].
  exists x. split; [exact (ap_of_rs (ceval_typing h) r ha)|exact (to_refl x)].
Qed.

Lemma vr_force x h th : V x (Tthunk h th) -> Thunk.force th <> Tbot -> V x (Thunk.force th).
Proof.
  intros (t' & hv & c) hn. destruct (vty_thunk_view wfΣ hInj decls tbd Ld hv) as [e|(t'' & hv' & c')];
    [contradiction|]. exact (val_of_vty (conv_trans wfΣ c c') hv').
Qed.

Lemma vr_apply_nil v x : Ap v [] x -> V x v.
Proof. intros (T' & h & c). exact (val_of_vty c (capply_nil wfΣ hInj decls tbd Ld h)). Qed.

Lemma vr_apply_thunk h th a args x : Ap (Tthunk h th) (a :: args) x ->
  (Thunk.force th = Tbot) + ∑ x', Ap (Thunk.force th) (a :: args) x' * ILLazyTyped.to vfam x' x.
Proof.
  intros (T' & ha & c). destruct (row_thunk_force wfΣ hInj decls tbd Ld ha) as [e|(T'' & ha' & r)]; [left; exact e|right].
  exists x. split; [exact (ap_step c r ha')|exact (to_refl x)].
Qed.

Lemma vr_clos t rho all x : Ap (Tclos t rho) all x -> N (Tclos t rho) t rho all all false x.
Proof.
  intros (T' & ha & c). exists T', T'. split; [exact ha|split; [exact c|split; [apply rnb_refl|]]].
  exact (row_grab decls tbd Ld ha).
Qed.

Lemma vr_pap f pargs skip a args x : Ap (Tpap f pargs skip) (a :: args) x -> Ap f (pargs ++ a :: args) x.
Proof. intros (T' & ha & c). exists T'. split; [exact (row_pap_restart decls tbd Ld ha)|exact c]. Qed.

Lemma vr_apply_block r np bt prho fs a args x ths : Ap (Tblock r np bt prho fs) (a :: args) x ->
  ILLazyTyped.mk_ok vfam (tblock_pars np bt) prho ths -> V x (Taccu (TActor r) (ths ++ fs ++ a :: args)).
Proof.
  intros (T' & ha & c) _. exfalso.
  exact (row_ctor_applied wfΣ hInj decls tbd Ld (v := Tblock r np bt prho fs) eq_refl ha).
Qed.

Lemma vr_apply_prod na vA vB a args x : Ap (Tprod na vA vB) (a :: args) x ->
  V x (Taccu (TAapp (Tprod na vA vB)) (a :: args)).
Proof. intros (T' & ha & c). exfalso. exact (row_prod_applied wfΣ hInj decls tbd Ld ha). Qed.

Lemma is_actor_dec a0 : (∑ r, a0 = TActor r) + (forall r, a0 <> TActor r).
Proof. destruct a0; try (right; intros r0; discriminate). left. eexists; reflexivity. Qed.

Lemma vr_accumulate a0 old a args x : Ap (Taccu a0 old) (a :: args) x -> V x (Taccu a0 (old ++ a :: args)).
Proof.
  intros (T' & ha & c). destruct (is_actor_dec a0) as [[r ->]|hn].
  - exfalso. exact (row_ctor_applied wfΣ hInj decls tbd Ld (v := Taccu (TActor r) old) eq_refl ha).
  - exact (val_of_vty c (row_accu wfΣ hInj decls tbd Ld hn ha)).
Qed.

Lemma vr_quot n G a0 old a args x p node fn w m3 : ILLazyTyped.gtyped vfam G -> Ap (Taccu a0 old) (a :: args) x ->
  quot_pos gr_none a0 = Some p -> nth_error (old ++ a :: args) p = Some node ->
  nth_error (old ++ a :: args) 3 = Some fn -> hk_whnf hk_none n G node = Some w -> quot_mk_arg gr_none w = Some m3 ->
  ∑ x', Ap fn (m3 :: skipn (S p) (old ++ a :: args)) x' * ILLazyTyped.to vfam x' x.
Proof. intros _ _ e. rewrite quot_pos_none in e. discriminate. Qed.

(** *** The β-nest *)

Lemma vr_nest_beta fn na A b env a rest all skip x : f_beta F = true ->
  N fn (Ilam na A b) env (a :: rest) all skip x -> ∑ x', N fn b (a :: env) rest all skip x' * ILLazyTyped.to vfam x' x.
Proof.
  intros _ (T0 & T1 & ha & c & r & hl). destruct (row_beta wfΣ hInj decls tbd Ld hl) as (T2 & hb & r').
  exists x. split; [|exact (to_refl x)].
  exists T0, T2. split; [exact ha|split; [exact c|split; [exact (reds_nb_trans Σ r r')|exact hb]]].
Qed.

Lemma vr_nest_pap fn na A b env all skip x : f_beta F = true ->
  N fn (Ilam na A b) env [] all skip x -> V x (Tpap fn all skip).
Proof. intros _ (T0 & T1 & ha & c & _ & _). exact (val_of_vty c (row_pap decls tbd Ld ha)). Qed.

Lemma vr_nest_body fn t env rest all skip x : is_lam t = false ->
  N fn t env rest all skip x -> ∑ x', E t env rest x' * ILLazyTyped.to vfam x' x.
Proof.
  intros _ (T0 & T1 & ha & c & r & ht). exists (T1, x.2). split; [exact ht|].
  exact (to_conv (conv_trans wfΣ c (fst (reds_nb_cumul wfΣ hInj (conv_r wfΣ c) r)))).
Qed.

Lemma vr_nest_accu fn na A b env all skip x : f_beta F = false ->
  N fn (Ilam na A b) env all all skip x -> V x (Taccu (TAclos fn) all).
Proof. intros _ (T0 & T1 & ha & c & _ & _). exact (val_of_vty c (row_beta_off decls tbd Ld ha)). Qed.

(** *** Fixpoints *)

Lemma vr_fix_force mfix rho i d all h th x : Ap (Tfix mfix rho i) all x -> nth_error mfix i = Some d ->
  nth_error all (fd_rarg d) = Some (Tthunk h th) -> Thunk.force th <> Tbot ->
  ∑ x', Ap (Tfix mfix rho i) (treplace (fd_rarg d) (Thunk.force th) all) x' * ILLazyTyped.to vfam x' x.
Proof.
  intros (T' & ha & c) _ e hn. destruct (row_fix_force wfΣ hInj decls tbd Ld ha e hn) as (T'' & ha' & r).
  exists x. split; [exact (ap_step c r ha')|exact (to_refl x)].
Qed.

Lemma vr_fix_unfold mfix rho i d all a x : Ap (Tfix mfix rho i) all x -> nth_error mfix i = Some d ->
  f_fix F = true -> fd_rel_ok d = true -> nth_error all (fd_rarg d) = Some a -> tis_ctor a = true ->
  ∑ x', N (Tfix mfix rho i) (fd_body d) (tfix_env_from mfix rho (length mfix)) all all true x' * ILLazyTyped.to vfam x' x.
Proof.
  intros (T' & ha & c) ed _ er ea hc.
  destruct (row_fix_unfold wfΣ hInj decls tbd Ld ha ed er ea hc) as (T'' & hb & r).
  exists x. split; [|exact (to_refl x)].
  exists T', T''. split; [exact ha|split; [exact c|split; [exact r|exact hb]]].
Qed.

Lemma vr_fix_accu_clos mfix rho i d all a x : Ap (Tfix mfix rho i) all x -> nth_error mfix i = Some d ->
  f_fix F = true -> fd_rel_ok d = true -> nth_error all (fd_rarg d) = Some a -> tis_ctor a = true ->
  f_beta F = false -> tnest_arity (fd_body d) <> 0 ->
  V x (Taccu (TAclos (Tclos (fd_body d) (tfix_env_from mfix rho (length mfix)))) all).
Proof.
  intros (T' & ha & c) ed _ er ea hc _ hn.
  destruct (row_fix_accu_clos wfΣ hInj decls tbd Ld ha ed er ea hc hn) as (T'' & hv & r).
  exact (val_reds c r hv).
Qed.

Lemma vr_fix_pap mfix rho i d all x : Ap (Tfix mfix rho i) all x -> nth_error mfix i = Some d ->
  length all <= fd_rarg d -> V x (Tpap (Tfix mfix rho i) all false).
Proof. intros (T' & ha & c) _ _. exact (val_of_vty c (row_fix_pap decls tbd Ld ha)). Qed.

Lemma vr_fix_stuck mfix rho i d all recarg x : Ap (Tfix mfix rho i) all x -> nth_error mfix i = Some d ->
  nth_error all (fd_rarg d) = Some recarg -> (f_fix F && fd_rel_ok d && tis_ctor recarg) = false ->
  V x (Taccu (TAfix recarg (Tpap (Tfix mfix rho i) (firstn (fd_rarg d) all) true)) (skipn (S (fd_rarg d)) all)).
Proof. intros (T' & ha & c) _ e _. exact (val_of_vty c (row_fix_stuck decls tbd Ld ha e)). Qed.

(** ** The instance *)

Definition vrows : trows F mr gr_none hk_none vfam :=
  {| H_rel := vr_rel; H_atom_glob := vr_atom_glob; H_atom_free := vr_atom_free; H_prod := vr_prod;
     H_lam := vr_lam; H_let_zeta := vr_let_zeta; H_let_accu := vr_let_accu; H_app := vr_app;
     H_ctor_block := vr_ctor_block; H_ctor_spine := vr_ctor_spine; H_ctor0 := vr_ctor0;
     H_ctor_accu := vr_ctor_accu; H_case := vr_case; H_proj := vr_proj; H_fix := vr_fix;
     H_ithunk := vr_ithunk; H_iforce := vr_iforce; H_force := vr_force; H_apply_nil := vr_apply_nil;
     H_apply_thunk := vr_apply_thunk; H_clos := vr_clos; H_pap := vr_pap; H_apply_block := vr_apply_block;
     H_apply_prod := vr_apply_prod; H_accumulate := vr_accumulate; H_quot := vr_quot;
     H_nest_beta := vr_nest_beta; H_nest_pap := vr_nest_pap; H_nest_body := vr_nest_body;
     H_nest_accu := vr_nest_accu; H_fix_force := vr_fix_force; H_fix_unfold := vr_fix_unfold;
     H_fix_accu_clos := vr_fix_accu_clos; H_fix_pap := vr_fix_pap; H_fix_stuck := vr_fix_stuck |}.

End Fam.
