(* Distributed under the terms of the MIT license. *)
(** * ValueTreeOpsDomain.v — the domains of the op calls the driver issues (WP-U7f3c phase 2, item (c))

    The structural half: every op call ([Capply], [Cplug], [Cwhnf],
    [Cunfold1]/[Cul]) and every deferred suspension of the driver body
    ([psusp_t], [pinject_t], [mkplugs]'s prefix plugs) is in the domain of
    [ValueTreeEngine.ebody] as soon as the EVALUATOR calls it issues are
    ([Cev _ _ (Eeval …)] / [Cev _ _ (Eapply …)]) and its loops are
    well-founded ([ul_dom]: an accessibility predicate along
    the loop's own calls).  No hypothesis on [Σ]: these are facts about the
    trees.

    What is NOT here (see [lazy/gates/WP-U7f3c.md], "Phase 2, op-call
    domains"): the evaluator calls' domains on the driver's values.  They
    do not follow from [ILLazyTermOk.eval_domain]/[eval_env_domain]. *)
From Stdlib Require Import List Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Template Require Ast.
From IL2 Require Thunk IL ILRed ILMachine ILLazyMachine ILLazyTree GIdx.
From MetaRocq.Lazy Require LazyFront LazyReadback ValueSpec ValueWhnf VGUnfold1.
From MetaRocq.Lazy Require Import PartialLazy ValueCall VGTree ValueDriverTree ValueTreeEngine.
Import ListNotations.

Set Default Goal Selector "!".

(** ** 1. Generic: [comp_domain] and the monad *)

Section Gen.
Context {A : Type} {B : A -> Type} (f : forall x, lorec A B (B x)).

Lemma returns_comp_domain {C} (t : lorec A B C) v : orec_returns f t v -> comp_domain f t.
Proof.
  induction 1 as [x|a k value result Hg Hr IH|m a k value result Hg Hr IH|a e value result Hg Hr]; cbn; [exact I| | |].
  - split; [exists value; exact Hg|]. intros v' Hv'. rewrite (graph_functional f a v' value Hv' Hg). exact IH.
  - split; [exists value; exact Hg|]. intros v' Hv'. rewrite (graph_functional f a v' value Hv' Hg). exact IH.
  - split; [exists value; exact Hg|]. intros; exact I.
Qed.

Lemma domain_comp x : domain f x <-> comp_domain f (f x).
Proof.
  split; [|apply compute_domain]. intros [v Hv]. exact (returns_comp_domain _ _ (orec_graph_returns f _ _ _ Hv)).
Qed.

Lemma comp_domain_bind {C D} (t : lorec A B C) (k : C -> lorec A B D) :
  comp_domain f t -> (forall x, orec_returns f t x -> comp_domain f (k x)) -> comp_domain f (orec_bind t k).
Proof.
  induction t as [x|a k' IH|m a k' IH|a e]; cbn; intros Ht Hk.
  - apply Hk. constructor.
  - destruct Ht as [Ha Hk']. split; [exact Ha|]. intros v Hv. apply IH; [exact (Hk' v Hv)|].
    intros y Hy. apply Hk. econstructor; eassumption.
  - destruct Ht as [Ha Hk']. split; [exact Ha|]. intros v Hv. apply IH; [exact (Hk' v Hv)|].
    intros y Hy. apply Hk. eapply returns_lazy; eassumption.
  - destruct Ht as [Ha _]. split; [exact Ha|]. intros v Hv. apply Hk.
    eapply returns_tail; [exact Hv|constructor].
Qed.

Lemma comp_domain_bind_inv {C D} (t : lorec A B C) (k : C -> lorec A B D) :
  comp_domain f (orec_bind t k) -> comp_domain f t /\ (forall x, orec_returns f t x -> comp_domain f (k x)).
Proof.
  induction t as [x|a k' IH|m a k' IH|a e]; cbn; intros H.
  - split; [exact I|]. intros y Hy. inversion Hy; subst. exact H.
  - destruct H as [Ha Hk']. split; [split; [exact Ha|intros v Hv; exact (proj1 (IH v (Hk' v Hv)))]|].
    intros y Hy. destruct (orec_returns_call_inv f _ _ _ Hy) as (v & Hv & Hy'). exact (proj2 (IH v (Hk' v Hv)) y Hy').
  - destruct H as [Ha Hk']. split; [split; [exact Ha|intros v Hv; exact (proj1 (IH _ (Hk' v Hv)))]|].
    intros y Hy. destruct (orec_returns_lazy_inv f _ _ _ _ Hy) as (v & Hv & Hy'). exact (proj2 (IH _ (Hk' v Hv)) y Hy').
  - destruct H as [Ha Hk']. split; [split; [exact Ha|intros; exact I]|].
    intros y Hy. destruct (orec_returns_tail_inv f _ _ _ Hy) as (v & Hv & Hy').
    rewrite <- (orec_returns_ret_inv f _ _ Hy'). exact (Hk' v Hv).
Qed.

Lemma comp_domain_bind_ret {C D} (t : lorec A B C) (g : C -> D) :
  comp_domain f (orec_bind t (fun x => o_ret (g x))) <-> comp_domain f t.
Proof.
  split; [intros H; exact (proj1 (comp_domain_bind_inv _ _ H))|].
  intros H. apply comp_domain_bind; [exact H|]. intros; exact I.
Qed.

(** Every call a tree makes satisfies [Q] (deferred ones included). *)
Fixpoint calls_ok (Q : A -> Prop) {C} (t : lorec A B C) : Prop :=
  match t with
  | o_ret _ => True
  | o_rec x k => Q x /\ forall v, calls_ok Q (k v)
  | o_lazy _ x k => Q x /\ forall th, calls_ok Q (k th)
  | o_tail x _ => Q x /\ forall v : B x, True
  end.

Lemma calls_ok_domain (Q : A -> Prop) {C} (t : lorec A B C) :
  (forall x, Q x -> domain f x) -> calls_ok Q t -> comp_domain f t.
Proof.
  intros HQ. induction t as [x|a k IH|m a k IH|a e]; cbn; [intros; exact I| | |];
    intros [Ha Hk]; (split; [exact (HQ a Ha)|intros v _; first [apply IH, Hk|exact I]]).
Qed.

Lemma calls_ok_bind (Q : A -> Prop) {C D} (t : lorec A B C) (k : C -> lorec A B D) :
  calls_ok Q t -> (forall x, calls_ok Q (k x)) -> calls_ok Q (orec_bind t k).
Proof.
  induction t as [x|a k' IH|m a k' IH|a e]; cbn; intros Ht Hk; [apply Hk| | |];
    destruct Ht as [Ha Hk']; (split; [exact Ha|intros v; first [apply IH; [apply Hk'|exact Hk]|apply Hk]]).
Qed.

End Gen.

(** ** 2. The evaluator calls and the plain op calls *)

Section Ops.
Import ILLazyMachine.
Local Abbreviation D := (domain ebody).
Local Abbreviation CD := (comp_domain ebody).
Local Abbreviation R := (orec_returns ebody).
Local Abbreviation ev := ILLazyTree.ev_body.

Lemma ev_domain F mr e : D (Cev F mr e) <-> CD (ev F mr e).
Proof. exact (domain_comp ebody (Cev F mr e)). Qed.

(** [Capply]: exactly its evaluator call. *)
Theorem apply_domain P v vs : D (Capply P v vs) <-> D (Cev (pF P) (pmr P) (Eapply (pp_G P) v vs)).
Proof.
  rewrite (domain_comp ebody (Capply P v vs)), ev_domain.
  exact (comp_domain_bind_ret ebody (ev (pF P) (pmr P) (Eapply (pp_G P) v vs)) pdef).
Qed.

(** A suspension of the view/inject ([psusp_t]): exactly its deferred evaluator call. *)
Theorem susp_domain P c env : CD (psusp_t P c env) <-> D (Cev (pF P) (pmr P) (Eeval (pp_G P) c env [])).
Proof. cbn. split; [intros [H _]; exact H|intros H; split; [exact H|intros; exact I]]. Qed.

(** [pinject_t]: the suspension of the translated code, when the guard passes. *)
Definition inject_code (P : pprog) (d : nat) (env : list tvalue) (t : Ast.term) : option IL.il :=
  let P0 := pp_P P in let T := LazyFront.lp_tb P0 in let ngi := LazyFront.lp_ngi P0 in let nctx := #|pp_ctx P| in
  let c := LazyFront.trans_at (pp_decls P) (ValueDepth.tb_at T ngi (d - nctx))
             (LazyFront.front_level (pp_decls P)) LazyFront.strict_policy #|env| t in
  if forallb (VGInject.memb_at P0 (d - nctx))
       (LazyFront.leaves_at (LazyFront.front_level (pp_decls P)) (pp_decls P) #|env| t)
     && IL.iclosed #|env| c && IL.ifix_ok c
  then Some c else None.

Theorem inject_domain P d env t :
  (forall c, inject_code P d env t = Some c -> D (Cev (pF P) (pmr P) (Eeval (pp_G P) c env []))) ->
  CD (pinject_t P d env t).
Proof.
  unfold pinject_t, inject_code. intros H. destruct (_ && _ && _).
  - apply comp_domain_bind; [apply susp_domain, H; reflexivity|intros; exact I].
  - exact I.
Qed.

(** [Cplug]: frame by frame, each frame one evaluator call. *)
Definition frame_call (P : pprog) (Fr : ValueSpec.vframe tvalue) (h : tvalue) : option evcall :=
  let G := pp_G P in
  match Fr with
  | ValueSpec.FApp args => Some (Eapply G h args)
  | ValueSpec.FProj p => Some (Eeval G (IL.Iproj (LazyFront.tb_proj (LazyFront.lp_tb (pp_P P)) p) (IL.Irel 0)) [h] [])
  | ValueSpec.FFix fp => Some (Eapply G fp [h])
  | ValueSpec.FCase _ _ _ _ _ pred _ =>
      match VGSteps.case_code pred with
      | Some (ci, pars, pr, brs, rho) =>
          match LazyReadback.trbws rho with
          | Some es => Some (Eeval G (ILDecode.dsubst es 0 (IL.Icase ci pars pr (IL.Irel #|rho|) brs)) [h] [])
          | None => None
          end
      | None => None
      end
  end.

Lemma frame_domain P Fr h :
  (forall e, frame_call P Fr h = Some e -> D (Cev (pF P) (pmr P) e)) -> CD (plug_frame_t ev P Fr h).
Proof.
  intros H. destruct Fr; cbn [plug_frame_t frame_call] in *;
    first [ exact (proj1 (ev_domain _ _ _) (H _ eq_refl))
          | (apply comp_domain_bind; [exact (proj1 (ev_domain _ _ _) (H _ eq_refl))|intros; exact I])
          | (destruct (VGSteps.case_code _) as [[[[[? ?] ?] ?] ?]|]; [|exact I];
             destruct (LazyReadback.trbws _); [|exact I];
             apply comp_domain_bind; [exact (proj1 (ev_domain _ _ _) (H _ eq_refl))|intros; exact I]) ].
Qed.

(** The plug's accessibility: every frame's call, along the values the previous frames return. *)
Fixpoint plug_dom (P : pprog) (K : list (ValueSpec.vframe tvalue)) (h : tvalue) : Prop :=
  match K with
  | [] => True
  | Fr :: K => CD (plug_frame_t ev P Fr h) /\
      forall w, R (plug_frame_t ev P Fr h) w -> is_bot w = false -> plug_dom P K w
  end.

Theorem plug_domain P K h : D (Cplug P K h) <-> plug_dom P K h.
Proof.
  rewrite (domain_comp ebody (Cplug P K h)). change (CD (plug_body ev P K h) <-> plug_dom P K h).
  induction K as [|Fr K IH] in h |- *; cbn [plug_body plug_dom]; [split; intros; exact I|].
  split.
  - intros Hc. destruct (comp_domain_bind_inv ebody _ _ Hc) as [H1 H2]. split; [exact H1|].
    intros w Hw Hb. apply IH. specialize (H2 w Hw). rewrite Hb in H2. exact H2.
  - intros [H1 H2]. apply comp_domain_bind; [exact H1|]. intros w Hw.
    destruct (is_bot w) eqn:Hb; [exact I|]. apply IH, H2; assumption.
Qed.

(** [mkplugs] (the [Dframes] prefix plugs, [o_lazy LDepth (Cplug …)]). *)
Theorem mkplugs_domain P h K : forall k j,
  (forall i, j <= i -> i < j + k -> D (Cplug P (firstn i K) h)) -> CD (mkplugs P h K j k).
Proof.
  induction k as [|k IH]; intros j H; cbn [mkplugs]; [exact I|].
  split; [apply H; lia|]. intros v _. apply comp_domain_bind; [|intros; exact I].
  apply IH. intros i Hi Hi'. apply H; lia.
Qed.

(** [Cwhnf]: the forcing (C0: no cofixpoint chain after it). *)
Theorem whnf_domain P v : D (Cwhnf P v).
Proof. apply (domain_comp ebody (Cwhnf P v)). change (CD (whnf_body P v)). exact I. Qed.

(** [Cul]/[Cunfold1]: the δ loop.  [unf_p]'s calls are evaluator calls (inlined); the loop's
    accessibility is along its own answers. *)
Local Abbreviation U P v := (unf_p ev P v).

Inductive ul_dom (P : pprog) : tvalue -> Prop :=
| ul_dom_intro v :
    CD (U P v) ->
    (forall w, R (U P v) (Some w) -> is_bot w = false -> ul_dom P w) ->
    (R (U P v) None -> D (Cwhnf P v)) ->
    (R (U P v) None -> forall w', graph ebody (Cwhnf P v) (Some w') -> CD (U P w')) ->
    (R (U P v) None -> forall w', graph ebody (Cwhnf P v) (Some w') ->
       forall w2, R (U P w') (Some w2) -> is_bot w2 = false -> ul_dom P w2) ->
    ul_dom P v.

Theorem ul_domain P v : ul_dom P v -> D (Cul P v).
Proof.
  induction 1 as [v Hu _ IH Hw Hu' _ IH']. apply (domain_comp ebody (Cul P v)). change (CD (ul_body ev P v)).
  unfold ul_body. apply comp_domain_bind; [exact Hu|]. intros [w|] Hr.
  - destruct (is_bot w) eqn:Hb; [exact I|]. split; [exact (IH w Hr Hb)|intros; exact I].
  - split; [exact (Hw Hr)|]. intros [w'|] Hg; [|exact I].
    apply comp_domain_bind; [exact (Hu' Hr w' Hg)|]. intros [w2|] Hr2; [|exact I].
    destruct (is_bot w2) eqn:Hb2; [exact I|]. split; [exact (IH' Hr w' Hg w2 Hr2 Hb2)|intros; exact I].
Qed.

Theorem unfold1_domain P v :
  (pp_delta P = false -> CD (U P v) /\ forall w, R (U P v) (Some w) -> is_bot w = false -> D (Cul P w)) ->
  D (Cunfold1 P v).
Proof.
  intros H. apply (domain_comp ebody (Cunfold1 P v)). change (CD (unfold1_body ev P v)). unfold unfold1_body.
  destruct (pp_delta P) eqn:Ed; [exact I|]. destruct (H eq_refl) as [Hu Hk].
  apply comp_domain_bind; [exact Hu|]. intros [w|] Hr; [|exact I].
  destruct (is_bot w) eqn:Hb; [exact I|]. split; [exact (Hk w Hr Hb)|intros; exact I].
Qed.

End Ops.

(** ** 3. The view's and the unfolding's calls are evaluator calls *)

Section Shapes.
Import ILLazyMachine.

(** An [LTop] suspension of the program: the evaluator on a code in an environment, at [pp_G P]. *)
Definition susp_call (P : pprog) (x : ecall) : Prop :=
  exists c rho, x = Cev (pF P) (pmr P) (Eeval (pp_G P) c rho []).

Lemma map_calls (Q : ecall -> Prop) {X Y} (h : X -> tree Y) l :
  (forall x, In x l -> calls_ok Q (h x)) -> calls_ok Q (map_t h l).
Proof.
  induction l as [|x l IH]; intros H; cbn [map_t]; [exact I|].
  apply calls_ok_bind; [apply H; left; reflexivity|]. intros y.
  apply calls_ok_bind; [apply IH; intros; apply H; right; assumption|]. intros; exact I.
Qed.

Ltac shape :=
  repeat first
    [ exact I
    | progress (cbn [calls_ok psusp_t]); split; [do 2 eexists; reflexivity|intros]
    | apply calls_ok_bind; intros
    | apply map_calls; intros
    | match goal with
      | |- calls_ok _ (match ?x with _ => _ end) => destruct x
      | |- calls_ok _ (let '(_, _) := ?x in _) => destruct x
      end ].

Lemma psusp_calls P c env : calls_ok (susp_call P) (psusp_t P c env).
Proof. unfold psusp_t. shape. Qed.

Lemma pclos_calls P k c env : calls_ok (susp_call P) (pclos_t P k c env).
Proof. unfold pclos_t. destruct k; [apply psusp_calls|exact I]. Qed.

Lemma pfix_vals_calls P mfix rho : calls_ok (susp_call P) (pfix_vals_t P mfix rho).
Proof.
  unfold pfix_vals_t. apply map_calls. intros [[[na ty] ra] b] _.
  apply calls_ok_bind; [apply psusp_calls|intros]. apply calls_ok_bind; [apply pclos_calls|intros; exact I].
Qed.

Lemma pcase_frame_calls P ci pars pr brs rho : calls_ok (susp_call P) (pcase_frame_t P ci pars pr brs rho).
Proof.
  unfold pcase_frame_t. destruct (LazyFront.tb_inst_of _ _) as [u o].
  apply calls_ok_bind; [apply map_calls; intros; apply psusp_calls|intros vals].
  destruct (VGView.split_pars o vals) as [pv pinv].
  apply calls_ok_bind; [unfold pcase_pred_t; destruct #|IL.ci_pnames ci|; [apply psusp_calls|exact I]|intros].
  apply calls_ok_bind; [|intros; exact I]. apply map_calls. intros br _.
  apply calls_ok_bind; [apply pclos_calls|intros; exact I].
Qed.

Lemma patom_view_calls P g args acc : calls_ok (susp_call P) (patom_view_t P g args acc).
Proof.
  unfold patom_view_t. destruct (GIdx.gidx_leb _ g); [exact I|].
  destruct (LazyFront.tb_atom_of _ g); exact I.
Qed.

Lemma ppap_dom_calls P v : calls_ok (susp_call P) (ppap_dom_t P v).
Proof.
  unfold ppap_dom_t. destruct v as [| [] args [] | | | | | |]; try exact I.
  - destruct (LazyReadback.drop_lams _ _); try exact I. apply psusp_calls.
  - destruct (nth_error _ _); [|exact I]. destruct (LazyReadback.drop_lams _ _); try exact I. apply psusp_calls.
Qed.

Theorem pspine_calls P : forall v acc, calls_ok (susp_call P) (pspine_t P v acc).
Proof.
  fix IH 1. intros v acc. destruct v as [t rho|f args skip|mfix rho i|o th|r np bt prho fs|na vA vB|a args|];
    cbn [pspine_t].
  - destruct t; try exact I. apply calls_ok_bind; [apply psusp_calls|intros; exact I].
  - destruct f, skip; try exact I.
    + destruct (LazyReadback.drop_lams _ _); try exact I. apply calls_ok_bind; [apply ppap_dom_calls|intros; exact I].
    + destruct (nth_error _ _); [|exact I]. destruct (LazyReadback.drop_lams _ _); try exact I.
      apply calls_ok_bind; [apply ppap_dom_calls|intros; exact I].
    + apply calls_ok_bind; [apply pfix_vals_calls|intros; exact I].
  - apply calls_ok_bind; [apply pfix_vals_calls|intros; exact I].
  - exact I.
  - destruct (LazyFront.tb_ctor_of _ r) as [[? ?] ?].
    apply calls_ok_bind; [apply map_calls; intros; apply psusp_calls|intros; exact I].
  - exact I.
  - destruct a as [g|r|w|? ? ? ? ?|w fp|p w|ci pars pr w brs rho|w].
    + apply patom_view_calls.
    + destruct (LazyFront.tb_ctor_of _ r) as [[? ?] ?]. exact I.
    + apply IH.
    + exact I.
    + destruct fp as [? ?|f0 pre b|? ? ?|? ?|? ? ? ? ?|? ? ?|? ?|]; try apply IH.
      destruct f0 as [? ?|? ? ?|mfix0 rho0 i0|? ?|? ? ? ? ?|? ? ?|? ?|]; try apply IH. destruct b; try apply IH.
      destruct (ILRed.fix_rel_ok _ _); [apply IH|]. apply calls_ok_bind; [apply pfix_vals_calls|intros; exact I].
    + apply IH.
    + destruct (pfrozen P ci).
      * apply calls_ok_bind; [|intros; exact I]. unfold pcase_head_t.
        apply calls_ok_bind; [apply pcase_frame_calls|intros; exact I].
      * apply calls_ok_bind; [apply pcase_frame_calls|intros; apply IH].
    + apply IH.
  - exact I.
Qed.

Corollary pview_calls P v : calls_ok (susp_call P) (pview_t P v).
Proof. apply pspine_calls. Qed.


Lemma calls_ok_mono (Q Q' : ecall -> Prop) {C} (t : tree C) : (forall x, Q x -> Q' x) -> calls_ok Q t -> calls_ok Q' t.
Proof.
  intros HQ. induction t as [x|a k IH|m a k IH|a e]; cbn; [intros; exact I| | |];
    intros [Ha Hk]; (split; [exact (HQ a Ha)|intros v; first [apply IH, Hk|exact I]]).
Qed.

Lemma pinject_calls P d env t : calls_ok (susp_call P) (pinject_t P d env t).
Proof.
  unfold pinject_t. destruct (_ && _ && _); [|exact I].
  apply calls_ok_bind; [apply psusp_calls|intros; exact I].
Qed.

(** The declaration cache's reads: suspensions, or the fallback entry ([Cdc … (DQentry h)], [LTop]). *)
Definition dc_call (P : pprog) (x : ecall) : Prop :=
  susp_call P x \/ exists h, x = Cdc (pp_decls P) (pp_P P) (pF P) (pmr P) (pp_G P) (DQentry h).

Lemma pentry_calls P h : calls_ok (dc_call P) (pentry_t P h).
Proof.
  assert (Hf : calls_ok (dc_call P) (o_lazy LTop (Cdc (pp_decls P) (pp_P P) (pF P) (pmr P) (pp_G P) (DQentry h))
                 (fun th => o_ret (Thunk.Thunk.force th)) : tree ValueDeclCache.dentry)).
  { cbn. split; [right; exists h; reflexivity|intros; exact I]. }
  unfold pentry_t. destruct h as [r|g].
  - destruct (LazyIndex.arr_get _ r); [exact I|exact Hf].
  - destruct (LazyIndex.arr_get _ g); [exact I|exact Hf].
Qed.

Lemma pdinject_calls P r j d env : calls_ok (dc_call P) (pdinject_t P r j d env).
Proof.
  assert (He : forall h Y (k : ValueDeclCache.dentry -> tree Y), (forall e, calls_ok (dc_call P) (k e)) ->
             calls_ok (dc_call P) (orec_bind (pentry_t P h) k)).
  { intros h Y k Hk. apply calls_ok_bind; [apply pentry_calls|exact Hk]. }
  unfold pdinject_t. apply calls_ok_bind.
  - unfold pdcode_t. destruct r as [w|w|w|w|w p]; destruct (phandle P w) as [[]|]; try exact I;
      try destruct j; try exact I; apply He; intros; exact I.
  - intros [[t oc]|]; [|exact I]. unfold pdc_use_t.
    assert (Hi : calls_ok (dc_call P) (pinject_t P d env t)) by (eapply calls_ok_mono; [intros x Hx; left; exact Hx|apply pinject_calls]).
    destruct oc as [[[k c] s0]|]; [|exact Hi]. destruct (Nat.eqb _ k); [|exact Hi].
    assert (Hs : forall env', calls_ok (dc_call P) (orec_bind (psusp_t P c env') (fun v => o_ret (Some v)))).
    { intros env'. apply calls_ok_bind; [|intros; exact I].
      eapply calls_ok_mono; [intros x Hx; left; exact Hx|apply psusp_calls]. }
    destruct env; [destruct s0; [exact I|apply Hs]|apply Hs].
Qed.


End Shapes.
