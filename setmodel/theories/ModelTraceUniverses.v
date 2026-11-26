(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import NArith ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping PCUICSigmaCalculus.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ZFLibrary ModelSets ModelTraceProductSound.

(** Universe substitution and global/context invariance for the uniform
    trace interpretation. These are structural laws for ALL raw terms,
    not a global typing or inductive soundness theorem. *)
Module ModelTraceUniverses (Import Z : IZFU).
Include ModelTraceProductSound.ModelTraceProductSound Z.
Import L.
Set Default Goal Selector "!".

Lemma subst_instance_sort_val' u l v :
  Sort.to_csort v (subst_instance_sort u l) =
  Sort.to_csort (subst_instance_valuation u v) l.
Proof. now apply subst_instance_sort_val. Qed.

Definition inst_agree (u1 u2 : Instance.t) (v1 v2 : valuation) : Prop :=
  (forall s, valuation_mono v1 s = valuation_mono v2 s) /\
  (forall i, val v1 (nth i u1 Universe.zero) = val v2 (nth i u2 Universe.zero)).

(** A global interpretation depends on the instance only through the values
    of its universes. *)
Definition genv_ok (g : genv) : SProp :=
  (forall c u1 u2 v1 v2, inst_agree u1 u2 v1 v2 -> g.(g_const) c u1 v1 ≡ g.(g_const) c u2 v2) ∧
  (forall ind u1 u2 v1 v2 args, inst_agree u1 u2 v1 v2 ->
     g.(g_ind) ind u1 v1 args ≡ g.(g_ind) ind u2 v2 args) ∧
  (forall ind k u1 u2 v1 v2 args, inst_agree u1 u2 v1 v2 ->
     g.(g_ctor) ind k u1 v1 args ≡ g.(g_ctor) ind k u2 v2 args) ∧
  (forall ind k u1 u2 v1 v2 pv cv, inst_agree u1 u2 v1 v2 ->
     g.(g_branch) ind k u1 v1 pv cv ≡ g.(g_branch) ind k u2 v2 pv cv).

Lemma inst_agree_vagree v v' u : vagree v v' -> inst_agree u u v v'.
Proof. intros [h1 h2]. split; [exact h1|]. intros i. now apply val_agree. Qed.

Lemma interp_agree_box g v v' t :
  genv_ok g -> vagree v v' -> Box (forall γ, interp g v γ t ≡ interp g v' γ t).
Proof.
  intros hg hv.
  induction t using term_forall_list_ind; constructor; intros γ;
    destruct hg as [hc [hi [hk hb]]]; cbn; try reflexivity.
  - unfold interp_sort. now rw (to_csort_agree v v' _ hv).
  - destruct IHt1 as [IHt1], IHt2 as [IHt2].
    unfold lvl. rw (to_csort_agree v v' _ hv).
    apply trace_pi_ext; [apply IHt1|intros a _; apply IHt2].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    apply trace_lam_ext_domain; [apply IHt1|intros a _; apply IHt3].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    refine (trans (IHt3 _) _). apply interp_ext.
    intros [|j0]; [apply IHt1|reflexivity].
  - destruct IHt3 as [IHt3], IHt4 as [IHt4].
    exact (fequal2 trace_app (IHt3 γ) (IHt4 γ)).
  - apply hc, inst_agree_vagree, hv.
  - refine (trans (hi _ _ _ _ _ _ (inst_agree_vagree _ _ _ hv)) _).
    apply fequal, map_eqS. eapply All_impl; [exact X|]. intros a [h]. constructor. apply h.
  - refine (trans (hk _ _ _ _ _ _ _ (inst_agree_vagree _ _ _ hv)) _).
    apply fequal, map_eqS. eapply All_impl; [exact X|]. intros a [h]. constructor. apply h.
  - destruct X as [hpars _]. destruct IHt as [IHt].
    destruct Sort.is_propositional; [reflexivity|].
    change (case_val g v γ ind p l (map (interp g v γ) (pparams p)) (interp g v γ t) ≡
            case_val g v' γ ind p l (map (interp g v' γ) (pparams p)) (interp g v' γ t)).
    refine (trans (case_val_args _ _ _ _ _ _ _ _ _ _ _ _) _).
    + apply map_eqS. eapply All_impl; [exact hpars|]. intros a [h]. constructor. apply h.
    + apply IHt.
    + unfold case_val. apply fequal. apply mapi_eqS.
      eapply All_impl; [exact X0|]. intros br [_ [h]]. constructor. intros k.
      refine (trans (h _) _). apply interp_ext. intros i. unfold ctx_env.
      destruct (i <? _); [|reflexivity].
      exact (fequal (fun l => nth i l ∅) (hb _ _ _ _ _ _ _ _ (inst_agree_vagree _ _ _ hv))).
  - destruct IHt as [IHt].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal (fun x => dnth (proj_arg s) (psnd x)) (IHt γ)).
  - apply fix_val_ext.
    + apply map_eqS. eapply All_impl; [exact X|]. intros d [[h] _]. constructor. apply h.
    + apply nth_map_fun_ext. eapply All_impl; [exact X|]. intros d [_ [h]]. constructor. intros vals. apply h.
  - destruct IHt as [IHt]. exact (IHt γ).
  - destruct IHt2 as [IHt2]. exact (IHt2 γ).
  - apply interp_native_ext. intros ctor arguments.
    apply hk, inst_agree_vagree, hv.

Qed.

Lemma interp_agree g v v' t γ :
  genv_ok g -> vagree v v' -> interp g v γ t ≡ interp g v' γ t.
Proof. intros hg hv. destruct (interp_agree_box g v v' t hg hv) as [h]. apply h. Qed.

Lemma nth_subst_instance_val u u' i v :
  val v (nth i u'@[u] Universe.zero) =
  val (subst_instance_valuation u v) (nth i u' Universe.zero).
Proof.
  rw /subst_instance /subst_instance_instance.
  destruct (Nat.ltb_spec i #|u'|) as [h|h].
  - rw (nth_indep _ _ (subst_instance_universe u Universe.zero)); [now len|].
    rw map_nth. apply subst_instance_universe_val'.
  - rw !nth_overflow; [now len|lia|]. reflexivity.
Qed.

Lemma is_propositional_subst_instance u s :
  Sort.is_propositional (subst_instance_sort u s) = Sort.is_propositional s.
Proof. now destruct s. Qed.

Lemma inst_agree_subst_instance u u' v :
  inst_agree u'@[u] u' v (subst_instance_valuation u v).
Proof. split; [reflexivity|]. intros i. apply nth_subst_instance_val. Qed.

Lemma interp_subst_instance_box g v u t :
  genv_ok g ->
  Box (forall γ, interp g v γ t@[u] ≡ interp g (subst_instance_valuation u v) γ t).
Proof.
  intros hg.
  induction t using term_forall_list_ind; constructor; intros γ;
    destruct hg as [hc [hi [hk hb]]]; cbn; try reflexivity.
  - unfold interp_sort. now rw subst_instance_sort_val'.
  - destruct IHt1 as [IHt1], IHt2 as [IHt2].
    unfold lvl. rw !to_csort_sort_of_product !subst_instance_sort_val'.
    apply trace_pi_ext; [apply IHt1|intros a _; apply IHt2].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    apply trace_lam_ext_domain; [apply IHt1|intros a _; apply IHt3].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    refine (trans (IHt3 _) _). apply interp_ext.
    intros [|j0]; [apply IHt1|reflexivity].
  - destruct IHt3 as [IHt3], IHt4 as [IHt4].
    exact (fequal2 trace_app (IHt3 γ) (IHt4 γ)).
  - apply hc, inst_agree_subst_instance.
  - refine (trans (hi _ _ _ _ _ _ (inst_agree_subst_instance _ _ _)) _).
    apply fequal. rw map_map. apply map_eqS. eapply All_impl; [exact X|].
    intros a [h]. constructor. apply h.
  - refine (trans (hk _ _ _ _ _ _ _ (inst_agree_subst_instance _ _ _)) _).
    apply fequal. rw map_map. apply map_eqS. eapply All_impl; [exact X|].
    intros a [h]. constructor. apply h.
  - destruct X as [hpars _]. destruct IHt as [IHt].
    rw is_propositional_subst_instance.
    destruct Sort.is_propositional; [reflexivity|].
    change (case_val g v γ ind (map_predicate (subst_instance_instance u) (subst_instance_sort u)
              (subst_instance u) (subst_instance u) id p)
              (map (map_branch (subst_instance u) id) l)
              (map (interp g v γ) (map (subst_instance u) (pparams p)))
              (interp g v γ (subst_instance u t)) ≡
            case_val g (subst_instance_valuation u v) γ ind p l
              (map (interp g (subst_instance_valuation u v) γ) (pparams p))
              (interp g (subst_instance_valuation u v) γ t)).
    refine (trans (case_val_args _ _ _ _ _ _ _ _ _ _ _ _) _).
    + rw map_map. apply map_eqS. eapply All_impl; [exact hpars|].
      intros a [h]. constructor. apply h.
    + apply IHt.
    + unfold case_val. apply fequal. rw mapi_map. apply mapi_eqS.
      eapply All_impl; [exact X0|]. intros br [_ [h]]. constructor. intros k. cbn.
      refine (trans (h _) _). apply interp_ext. intros i. unfold ctx_env.
      destruct (i <? _); [|reflexivity].
      exact (fequal (fun l => nth i l ∅) (hb _ _ _ _ _ _ _ _ (inst_agree_subst_instance _ _ _))).
  - destruct IHt as [IHt].
    rw is_propositional_subst_instance.
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal (fun x => dnth (proj_arg s) (psnd x)) (IHt γ)).
  - rw !length_map !map_map. apply fix_val_ext.
    + apply map_eqS. eapply All_impl; [exact X|]. intros d [[h] _]. constructor. cbn. apply h.
    + apply nth_map_fun_ext. eapply All_impl; [exact X|]. intros d [_ [h]]. constructor. intros vals. cbn. apply h.
  - destruct IHt as [IHt]. exact (IHt γ).
  - destruct IHt2 as [IHt2]. exact (IHt2 γ).
  - apply interp_native_ext. intros ctor arguments.
    apply hk. exact (inst_agree_subst_instance u [] v).

Qed.

Lemma interp_subst_instance g v u t γ :
  genv_ok g ->
  interp g v γ t@[u] ≡ interp g (subst_instance_valuation u v) γ t.
Proof. intros hg. destruct (interp_subst_instance_box g v u t hg) as [h]. apply h. Qed.

(** A universe-closed instance reads the same under every outer instance. *)
Lemma vagree_closedu_instance ui u v : closedu_instance 0 ui ->
  vagree (subst_instance_valuation ui (subst_instance_valuation u v)) (subst_instance_valuation ui v).
Proof.
  intros hc. split; [reflexivity|]. intros n. cbn.
  rewrite -subst_instance_universe_val'. f_equal.
  destruct (nth_in_or_default n ui Universe.zero) as [hin| ->].
  - apply closedu_subst_instance_universe. move/forallb_forall: hc. now apply.
  - apply closedu_subst_instance_universe. reflexivity.
Qed.

Lemma interp_closedu_instance g ui u v γ t : genv_ok g -> closedu_instance 0 ui ->
  interp g (subst_instance_valuation u v) γ t@[ui] ≡ interp g (subst_instance_valuation ui v) γ t.
Proof.
  intros hg hc. refine (trans (interp_subst_instance g _ ui t γ hg) _).
  exact (interp_agree g _ _ t γ hg (vagree_closedu_instance ui u v hc)).
Qed.

(** ** Terms of the fragment

    [wfm P k t]: [t] is built from the nodes the interpretation covers, its
    free variables are below [k], and the global names it uses satisfy [P].
    Typing establishes it, see [ModelSound.v]; it is what makes the
    interpretation of a term independent of the variables above [k] and of
    the declarations outside [P].  Only what the interpretation reads is
    checked: a match's parameters, scrutinee and branches, a projection's
    record. *)
Fixpoint wfm (P : kername -> bool) (k : nat) (t : term) : bool :=
  match t with
  | tRel n => n <? k
  | tSort _ => true
  | tProd _ _ _ A B => wfm P k A && wfm P (S k) B
  | tLambda _ _ _ A B t => wfm P k A && wfm P (S k) B && wfm P (S k) t
  | tLetIn _ _ b B t T => wfm P k b && wfm P k B && wfm P (S k) t && wfm P (S k) T
  | tApp _ _ _ A B u w => wfm P k A && wfm P (S k) B && wfm P k u && wfm P k w
  | tConst c _ => P c
  | tNat ind _ => P ind.(inductive_mind)
  | tInd ind _ args => P ind.(inductive_mind) && forallb (wfm P k) args
  | tConstruct ind _ _ args => P ind.(inductive_mind) && forallb (wfm P k) args
  | tCase ci p c brs =>
    P ci.(ci_ind).(inductive_mind) && forallb (wfm P k) p.(pparams) && wfm P k c &&
    forallb (fun br => wfm P (#|br.(bcontext)| + k) br.(bbody)) brs
  | tProj p _ _ _ c => P p.(proj_ind).(inductive_mind) && wfm P k c
  | tFix mfix _ =>
    forallb (fun d => wfm P k d.(dtype) && wfm P (#|mfix| + k) d.(dbody)) mfix
  | tUp _ _ A => wfm P k A
  | tUpA T _ f => wfm P k T && wfm P k f
  | _ => false
  end.

Lemma wfm_impl (P Q : kername -> bool) k t :
  (forall c, P c -> Q c) -> wfm P k t -> wfm Q k t.
Proof.
  intros hPQ. induction t using term_forall_list_ind in k |- *; cbn; rtoProp; intuition eauto.
  all: try solve_all.
Qed.

Lemma wfm_subst_instance P k u t : wfm P k t -> wfm P k t@[u].
Proof.
  induction t using term_forall_list_ind in k |- *; cbn; rtoProp; intuition eauto.
  all: try (rw forallb_map; solve_all).
Qed.

Lemma interp_closed_box g v t (P : kername -> bool) :
  Box (forall k γ γ', wfm P k t -> (forall n, n < k -> γ n ≡ γ' n) ->
    interp g v γ t ≡ interp g v γ' t).
Proof.
  induction t using term_forall_list_ind; constructor; intros k γ γ' ht e; cbn in *;
    rtoProp; try reflexivity; try discriminate.
  - apply e. now apply Nat.ltb_lt.
  - destruct IHt1 as [IHt1], IHt2 as [IHt2].
    assert (hB' : forall a, interp g v (scons a γ) t2 ≡ interp g v (scons a γ') t2).
    { intros a. apply (IHt2 (S k)); [assumption|].
      intros [|j0] hn; [reflexivity|apply e; lia]. }
    apply trace_pi_ext; [now apply (IHt1 k)|intros a _; apply hB'].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    apply trace_lam_ext_domain; [now apply (IHt1 k)|].
    intros a _. apply (IHt3 (S k)); [assumption|].
    intros [|j0] hn; [reflexivity|apply e; lia].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    apply (IHt3 (S k)); [assumption|].
    intros [|j0] hn; [now apply (IHt1 k)|apply e; lia].
  - destruct IHt3 as [IHt3], IHt4 as [IHt4].
    exact (fequal2 trace_app (IHt3 k γ γ' ltac:(assumption) e) (IHt4 k γ γ' ltac:(assumption) e)).
  - apply fequal, map_eqS. solve_all. destruct a as [h]. constructor. exact (h k γ γ' ltac:(assumption) e).
  - apply fequal, map_eqS. solve_all. destruct a as [h]. constructor. exact (h k γ γ' ltac:(assumption) e).
  - destruct X as [hpars _]. destruct IHt as [IHt].
    destruct Sort.is_propositional; [reflexivity|].
    change (case_val g v γ ind p l (map (interp g v γ) (pparams p)) (interp g v γ t) ≡
            case_val g v γ' ind p l (map (interp g v γ') (pparams p)) (interp g v γ' t)).
    refine (trans (case_val_args _ _ _ _ _ _ _ _ _ _ _ _) _).
    + apply map_eqS. solve_all. destruct a as [h]. constructor. exact (h k γ γ' ltac:(assumption) e).
    + exact (IHt k γ γ' ltac:(assumption) e).
    + unfold case_val. apply fequal. apply mapi_eqS. solve_all.
      match goal with hb : Box _ |- _ => destruct hb as [h] end.
      constructor. intros j. apply (h (#|bcontext x| + k)); [assumption|].
      intros j0 hn. unfold ctx_env. destruct (Nat.ltb_spec j0 #|bcontext x|); [reflexivity|].
      apply e. lia.
  - destruct IHt as [IHt].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal (fun x => dnth (proj_arg s) (psnd x)) (IHt k γ γ' ltac:(assumption) e)).
  - have ha := forallb_All _ _ ht. apply fix_val_ext.
    + apply map_eqS. eapply All_impl; [exact (All_mix X ha)|]. intros d [[[h] _] hd]. constructor.
      rtoProp. exact (h k γ γ' ltac:(assumption) e).
    + apply nth_map_fun_ext. eapply All_impl; [exact (All_mix X ha)|]. intros d [[_ [h]] hd]. constructor.
      intros vals. rtoProp. apply (h (#|m| + k)); [assumption|].
      intros j hj. unfold ctx_env. destruct (Nat.ltb_spec j #|m|); [reflexivity|]. apply e. lia.
  - destruct IHt as [IHt]. exact (IHt k γ γ' ht e).
  - destruct IHt2 as [IHt2]. apply (IHt2 k); assumption.
Qed.

Lemma interp_closed g v k t γ γ' (P : kername -> bool) :
  wfm P k t -> (forall n, n < k -> γ n ≡ γ' n) -> interp g v γ t ≡ interp g v γ' t.
Proof. destruct (interp_closed_box g v t P) as [h]. apply h. Qed.

(** Two global interpretations that agree on the names [P] holds of. *)
Definition genv_agree (P : kername -> bool) (g g' : genv) : SProp :=
  (forall c u v, P c -> g.(g_const) c u v ≡ g'.(g_const) c u v) ∧
  (forall ind u v args, P ind.(inductive_mind) -> g.(g_ind) ind u v args ≡ g'.(g_ind) ind u v args) ∧
  (forall ind k u v args, P ind.(inductive_mind) -> g.(g_ctor) ind k u v args ≡ g'.(g_ctor) ind k u v args) ∧
  (forall ind k u v pv cv, P ind.(inductive_mind) ->
     g.(g_branch) ind k u v pv cv ≡ g'.(g_branch) ind k u v pv cv).

Lemma interp_genv_box g g' v t (P : kername -> bool) :
  genv_agree P g g' ->
  Box (forall k γ, wfm P k t -> interp g v γ t ≡ interp g' v γ t).
Proof.
  intros hg.
  induction t using term_forall_list_ind; constructor; intros k γ ht;
    destruct hg as [hc [hi [hk hb]]]; cbn in *;
    rtoProp; try reflexivity; try discriminate.
  - destruct IHt1 as [IHt1], IHt2 as [IHt2].
    apply trace_pi_ext; [now apply (IHt1 k)|intros a _; now apply (IHt2 (S k))].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    apply trace_lam_ext_domain; [now apply (IHt1 k)|intros a _; now apply (IHt3 (S k))].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    refine (trans (IHt3 (S k) _ ltac:(assumption)) _). apply interp_ext.
    intros [|j0]; [now apply (IHt1 k)|reflexivity].
  - destruct IHt3 as [IHt3], IHt4 as [IHt4].
    exact (fequal2 trace_app (IHt3 k γ ltac:(assumption)) (IHt4 k γ ltac:(assumption))).
  - now apply hc.
  - refine (trans (fequal (g_ind g i u v) _) (hi i u v _ ltac:(assumption))).
    apply map_eqS. solve_all. destruct a as [h]. constructor. now apply (h k).
  - refine (trans (fequal (g_ctor g i n u v) _) (hk i n u v _ ltac:(assumption))).
    apply map_eqS. solve_all. destruct a as [h]. constructor. now apply (h k).
  - destruct X as [hpars _]. destruct IHt as [IHt].
    destruct Sort.is_propositional; [reflexivity|].
    change (case_val g v γ ind p l (map (interp g v γ) (pparams p)) (interp g v γ t) ≡
            case_val g' v γ ind p l (map (interp g' v γ) (pparams p)) (interp g' v γ t)).
    refine (trans (case_val_args _ _ _ _ _ _ _ _ _ _ _ _) _).
    + apply map_eqS. solve_all. destruct a as [h]. constructor. now apply (h k).
    + now apply (IHt k).
    + unfold case_val. apply fequal. apply mapi_eqS. solve_all.
      match goal with hb : Box _ |- _ => destruct hb as [h] end.
      constructor. intros j.
      refine (trans (h (#|bcontext x| + k) _ ltac:(assumption)) _). apply interp_ext.
      intros j0. unfold ctx_env. destruct (j0 <? _); [|reflexivity].
      exact (fequal (fun l => nth j0 l ∅) (hb (ci_ind ind) _ _ _ _ _ ltac:(assumption))).
  - destruct IHt as [IHt].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal (fun x => dnth (proj_arg s) (psnd x)) (IHt k γ ltac:(assumption))).
  - have ha := forallb_All _ _ ht. apply fix_val_ext.
    + apply map_eqS. eapply All_impl; [exact (All_mix X ha)|]. intros d [[[h] _] hd]. constructor.
      rtoProp. exact (h k γ ltac:(assumption)).
    + apply nth_map_fun_ext. eapply All_impl; [exact (All_mix X ha)|]. intros d [[_ [h]] hd]. constructor.
      intros vals. rtoProp. exact (h (#|m| + k) _ ltac:(assumption)).
  - destruct IHt as [IHt]. exact (IHt k γ ht).
  - destruct IHt2 as [IHt2]. exact (IHt2 k γ ltac:(assumption)).
  - apply interp_native_ext. intros ctor arguments. now apply hk.

Qed.

Lemma interp_genv g g' v k t γ (P : kername -> bool) :
  wfm P k t -> genv_agree P g g' -> interp g v γ t ≡ interp g' v γ t.
Proof. intros ht hg. destruct (interp_genv_box g g' v t P hg) as [h]. exact (h k γ ht). Qed.

(** Two global interpretations that agree everywhere but on the inductives of
    one block interpret the terms that do not mention that block alike. *)
Lemma interp_genv_noocc_box g g' v t kn :
  (forall c u v, g.(g_const) c u v ≡ g'.(g_const) c u v) ->
  genv_agree (fun c => negb (kn == c)) g g' ->
  Box (forall γ, no_ind_occ kn t -> interp g v γ t ≡ interp g' v γ t).
Proof.
  intros hc hg.
  induction t using term_forall_list_ind; constructor; intros γ ht;
    destruct hg as [_ [hi [hk hb]]]; cbn in *;
    rtoProp; try reflexivity; try discriminate.
  - destruct IHt1 as [IHt1], IHt2 as [IHt2].
    apply trace_pi_ext; [now apply IHt1|intros a _; now apply IHt2].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    apply trace_lam_ext_domain; [now apply IHt1|intros a _; now apply IHt3].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    refine (trans (IHt3 _ ltac:(assumption)) _). apply interp_ext.
    intros [|j0]; [now apply IHt1|reflexivity].
  - destruct IHt3 as [IHt3], IHt4 as [IHt4].
    exact (fequal2 trace_app (IHt3 γ ltac:(assumption)) (IHt4 γ ltac:(assumption))).
  - apply hc.
  - refine (trans (fequal (g_ind g i u v) _) (hi i u v _ ltac:(assumption))).
    apply map_eqS. solve_all. destruct a as [h]. constructor. now apply h.
  - refine (trans (fequal (g_ctor g i n u v) _) (hk i n u v _ ltac:(assumption))).
    apply map_eqS. solve_all. destruct a as [h]. constructor. now apply h.
  - destruct X as [hpars _]. destruct IHt as [IHt].
    destruct Sort.is_propositional; [reflexivity|].
    change (case_val g v γ ind p l (map (interp g v γ) (pparams p)) (interp g v γ t) ≡
            case_val g' v γ ind p l (map (interp g' v γ) (pparams p)) (interp g' v γ t)).
    refine (trans (case_val_args _ _ _ _ _ _ _ _ _ _ _ _) _).
    + apply map_eqS. solve_all. destruct a as [h]. constructor. now apply h.
    + now apply IHt.
    + unfold case_val. apply fequal. apply mapi_eqS. solve_all.
      match goal with hb : Box _ |- _ => destruct hb as [h] end.
      constructor. intros j.
      refine (trans (h _ ltac:(assumption)) _). apply interp_ext.
      intros j0. unfold ctx_env. destruct (j0 <? _); [|reflexivity].
      exact (fequal (fun l => nth j0 l ∅) (hb (ci_ind ind) _ _ _ _ _ ltac:(assumption))).
  - destruct IHt as [IHt].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal (fun x => dnth (proj_arg s) (psnd x)) (IHt γ ltac:(assumption))).
  - have ha := forallb_All _ _ ht. apply fix_val_ext.
    + apply map_eqS. eapply All_impl; [exact (All_mix X ha)|]. intros d [[[h] _] hd]. constructor.
      unfold test_def in hd. rtoProp. now apply h.
    + apply nth_map_fun_ext. eapply All_impl; [exact (All_mix X ha)|]. intros d [[_ [h]] hd]. constructor.
      intros vals. unfold test_def in hd. rtoProp. now apply h.
  - destruct IHt as [IHt]. exact (IHt γ ht).
  - destruct IHt2 as [IHt2]. exact (IHt2 γ ht).
  - apply interp_native_ext. intros ctor arguments. now apply hk.

Qed.

Lemma interp_genv_noocc g g' v t γ kn :
  (forall c u v, g.(g_const) c u v ≡ g'.(g_const) c u v) ->
  genv_agree (fun c => negb (kn == c)) g g' ->
  no_ind_occ kn t -> interp g v γ t ≡ interp g' v γ t.
Proof. intros hc hg ht. destruct (interp_genv_noocc_box g g' v t kn hc hg) as [h]. exact (h γ ht). Qed.

End ModelTraceUniverses.
