(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuard
  PCUICLiftSubst PCUICFixObligation PCUICReflect PCUICUnivSubst PCUICWfUniverses PCUICSize PCUICCumulativitySpec.

From MetaRocq.SafeChecker Require Import TemplateDirectCheck.

(** Check the two closed judgments required by the annotated fixpoint
    rule. This is a sufficient test, with no recursive calls
    to the guard. Universe instances use the Template checker’s verified validator. *)
Module ReplayObligations.
Set Default Goal Selector "!".

Fixpoint actuals (check : term -> term -> bool) (xs : list term) (tel : context) :=
  match xs,tel with
  | [],[] => true
  | x :: xs, d :: ds =>
    match d.(decl_body) with
    | None => check x d.(decl_type) && actuals check xs (subst_telescope [x] 0 ds)
    | _ => false end
  | _,_ => false end.

Section Test.
Context {cf : checker_flags} (Σ : global_env_ext).
Local Definition valid := direct_instanceb (global_ext_levels Σ) (global_ext_constraints Σ).
Lemma instances ud u : valid ud u = true -> consistent_instance_ext Σ ud u.
Proof. exact (proj1 (direct_instanceb_spec _ _ _ _)). Qed.

Definition node i u (f : mutual_inductive_body -> one_inductive_body -> bool) :=
  match lookup_env Σ.1 i.(inductive_mind) with
  | Some (InductiveDecl md) =>
    match nth_error md.(ind_bodies) i.(inductive_ind) with
    | Some id => valid md.(ind_universes) u && f md id
    | None => false end
  | _ => false end.

(** A let stores the sort of the binding but not the sort of the
    result type. Recover the latter for products and sorts. Otherwise
    try the binding sort. In every case the recursive check verifies it. *)
Definition result_sort fallback (A : term) :=
  match A with
  | tProd _ s r _ _ => Sort.sort_of_product s r
  | tSort u => Sort.super u
  | _ => fallback
  end.

(** A constructor field may carry a chain of reflexive universe
    lifts that disappeared on erasure. Check the sort at each layer.
    The terminal inductive must be saturated with no arguments. *)
Fixpoint field_sort (A : term) (s : sort) :=
  match A with
  | tInd i u [] => node i u (fun md id =>
      match ind_telescope md id u with
      | [] => subst_instance u id.(ind_sort) == s
      | _ => false end)
  | tUp r q B => (r == q) && (q == s) && wf_sortb Σ q && field_sort B r
  | _ => false end.

Fixpoint field_type (A T : term) :=
  match A with
  | tUp r q B => (A == T) ||
    ((r == q) && wf_sortb Σ q && field_sort B r && field_type B T)
  | _ => A == T
  end.

Fixpoint check (fuel : nat) (Γ : context) (t T : term) : bool :=
  match fuel with
  | 0 => false
  | S k =>
    let rec := check k in
    let binder := fun (na : aname) s A =>
      (relevance_of_sort s == na.(binder_relevance)) && rec Γ A (tSort s) in
    match t with
    | tRel i =>
      match nth_error Γ i with
      | Some d => field_type (lift0 (S i) d.(decl_type)) T
      | None => false end
    | tSort s => wf_sortb Σ s && (tSort (Sort.super s) == T)
    | tUp s r A => (s == r) && wf_sortb Σ r && rec Γ A (tSort s) && (tSort r == T)
    | tProd na s r A B =>
      binder na s A && rec (vass na s A :: Γ) B (tSort r) &&
      (tSort (Sort.sort_of_product s r) == T)
    | tLambda na s r A B b =>
      binder na s A && rec (vass na s A :: Γ) B (tSort r) &&
      rec (vass na s A :: Γ) b B && (tProd na s r A B == T)
    | tLetIn na s x A b B =>
      let Δ := vdef na s x A :: Γ in
      binder na s A && rec Γ x A && rec Δ B (tSort (result_sort s B)) &&
      rec Δ b B && (B{0 := x} == T)
    | tApp na s r A B f x =>
      binder na s A && rec (vass na s A :: Γ) B (tSort r) &&
      rec Γ f (tProd na s r A B) && rec Γ x A && (B{0 := x} == T)
    | tConst kn u =>
      match lookup_env Σ.1 kn with
      | Some (ConstantDecl cb) =>
        valid cb.(cst_universes) u && (subst_instance u cb.(cst_type) == T)
      | _ => false end
    | tInd i u xs => node i u (fun md id =>
        actuals (rec Γ) xs (List.rev (ind_telescope md id u)) &&
        (tSort (subst_instance u id.(ind_sort)) == T))
    | tConstruct i j u xs => node i u (fun md id =>
        match nth_error id.(ind_ctors) j with
        | Some cd =>
          actuals (rec Γ) xs (List.rev (cstr_telescope i md cd u)) &&
          (cstr_node_type i md cd u xs == T)
        | None => false end)
    | _ => false end
  end.

(** Structural branch obligations can have a type of the form
    [(fun x : I => P) (c args)]. Check one typed beta conversion at
    the target, underneath the lambdas that close the obligation. *)
Definition exactb Γ t T := check (size t) Γ t T.

Definition beta_result Γ T :=
  match T with
  | tApp na s r A (tSort u) (tLambda na' s' r' A' B' b as f) x =>
    let Δ := vass na s A :: Γ in
    if (relevance_of_sort s == na.(binder_relevance)) &&
    exactb Γ A (tSort s) && exactb Δ (tSort u) (tSort r) &&
    exactb Δ b (tSort u) && exactb Γ x A &&
    exactb Γ f (tProd na s r A (tSort u))
    then Some (b{0 := x},u) else None
  | _ => None end.

Definition beta_target Γ t T :=
  match beta_result Γ T with
  | Some (B,_) => exactb Γ t B
  | None => false end.

Fixpoint under_lambdas Γ t T :=
  match t with
  | tLambda na s r A B b =>
    let Δ := vass na s A :: Γ in
    (tProd na s r A B == T) &&
    (relevance_of_sort s == na.(binder_relevance)) &&
    exactb Γ A (tSort s) && exactb Δ B (tSort r) &&
    under_lambdas Δ b B
  | _ => beta_target Γ t T end.

Definition obligations fuel Γ obs :=
  forallb (fun ob =>
    (check fuel Γ (ob_lambda ob) (ob_pi ob) ||
     under_lambdas Γ (ob_lambda ob) (ob_pi ob)) &&
    check fuel Γ (ob_pi ob) (tSort (ob_pi_sort ob))) obs.

(** No fuel search is needed. A recursive call in [check] always inspects
    a strict subterm of the subject, even when the expected type grows
    by dependent substitution. *)
Lemma actuals_transfer f g xs tel :
  (forall x T, size x < list_size size xs -> f x T = true -> g x T = true) ->
  actuals f xs tel = true -> actuals g xs tel = true.
Proof.
  induction xs as [|x xs rec] in tel |- *; destruct tel as [|[na body A s] ds];
    cbn [actuals list_size decl_body decl_type]; try discriminate; try reflexivity.
  destruct body; [discriminate|]. intros ih h.
  apply andb_true_iff in h as [head tail]. apply andb_true_iff. split.
  - apply ih; [lia|exact head].
  - apply rec; [intros y T le; apply ih; lia|exact tail].
Qed.

Lemma check_bound fuel n Γ t T :
  size t <= n -> check fuel Γ t T = true -> check n Γ t T = true.
Proof.
  induction fuel as [|k ih] in n, Γ, t, T |- *; [discriminate|].
  destruct t as [i| | |s|s r A|na s r A B|na s r A B b|na s x A b B|na s r A B f x|kn u|i u xs|i j u xs| | | | | | | | ];
    destruct n as [|n]; cbn [size check]; try lia; try discriminate; try tauto.
  - intros le h. apply andb_true_iff in h as [h eq].
    apply andb_true_iff in h as [ok ty]. now rw ok (ih n _ A _ ltac:(lia) ty) eq.
  - intros le h. apply andb_true_iff in h as [h eq].
    apply andb_true_iff in h as [h cod]. apply andb_true_iff in h as [rel dom].
    now rw rel (ih n _ A _ ltac:(lia) dom) (ih n _ B _ ltac:(lia) cod) eq.
  - intros le h. apply andb_true_iff in h as [h eq].
    apply andb_true_iff in h as [h body]. apply andb_true_iff in h as [h cod].
    apply andb_true_iff in h as [rel dom].
    now rw rel (ih n _ A _ ltac:(lia) dom) (ih n _ B _ ltac:(lia) cod)
      (ih n _ b _ ltac:(lia) body) eq.
  - intros le h. apply andb_true_iff in h as [h eq].
    apply andb_true_iff in h as [h body]. apply andb_true_iff in h as [h cod].
    apply andb_true_iff in h as [h val]. apply andb_true_iff in h as [rel dom].
    now rw rel (ih n _ A _ ltac:(lia) dom) (ih n _ x _ ltac:(lia) val)
      (ih n _ B _ ltac:(lia) cod) (ih n _ b _ ltac:(lia) body) eq.
  - intros le h. apply andb_true_iff in h as [h eq].
    apply andb_true_iff in h as [h arg]. apply andb_true_iff in h as [h fn].
    apply andb_true_iff in h as [h cod]. apply andb_true_iff in h as [rel dom].
    now rw rel (ih n _ A _ ltac:(lia) dom) (ih n _ B _ ltac:(lia) cod)
      (ih n _ f _ ltac:(lia) fn) (ih n _ x _ ltac:(lia) arg) eq.
  - unfold node. destruct (lookup_env _ _) as [[|md]|]; try discriminate.
    destruct (nth_error _ _) as [id|]; [|discriminate].
    intros le h. apply andb_true_iff in h as [inst ok].
    apply andb_true_iff in ok as [args eq].
    rw inst eq andb_true_l andb_true_r. eapply actuals_transfer; [|exact args].
    intros a U lt. apply ih. lia.
  - unfold node. destruct (lookup_env _ _) as [[|md]|]; try discriminate.
    destruct (nth_error _ _) as [id|]; [|discriminate].
    destruct (nth_error _ _) as [cd|]; [|cbn; now rw andb_false_r].
    intros le h. apply andb_true_iff in h as [inst ok].
    apply andb_true_iff in ok as [args eq].
    rw inst eq andb_true_l andb_true_r. eapply actuals_transfer; [|exact args].
    intros a U lt. apply ih. lia.
Qed.

Definition budget (obs : list fix_obligation) :=
  fold_right (fun ob n => Nat.max (size (ob_lambda ob)) (Nat.max (size (ob_pi ob)) n)) 0 obs.

Lemma obligations_bound Γ obs n fuel :
  budget obs <= n -> obligations fuel Γ obs = true -> obligations n Γ obs = true.
Proof.
  induction obs as [|ob obs ih]; [reflexivity|].
  cbn [budget fold_right obligations forallb] in *.
  intros le ok. apply andb_true_iff in ok as [hd tl]. apply andb_true_iff in hd as [tm ty].
  apply andb_true_iff. split; [apply andb_true_iff; split|].
  - apply orb_true_iff in tm as [tm|tm]; apply orb_true_iff.
    + left. eapply check_bound; [|exact tm]. lia.
    + now right.
  - eapply check_bound; [|exact ty]. lia.
  - apply ih; [unfold budget in *; lia|exact tl].
Qed.

Theorem budget_spec Γ obs :
  obligations (budget obs) Γ obs = true <-> exists fuel, obligations fuel Γ obs = true.
Proof.
  split; [intro h; now exists (budget obs)|].
  intros [fuel ok]. exact (obligations_bound Γ obs _ fuel (Nat.le_refl _) ok).
Qed.

Context {gc : GuardChecker}.

Lemma actuals_sound Γ test xs tel :
  (forall x T, test x T = true -> Σ ⨾ Γ ⊢ x : T) ->
  actuals test xs tel = true -> ctx_inst (typing Σ) Γ xs tel.
Proof.
  intro ih. induction xs as [|x xs rec] in tel |- *;
    destruct tel as [|[na body A s] ds]; try discriminate.
  - intros _. constructor.
  - destruct body; [discriminate|]. cbn. intros h. apply andb_true_iff in h as [arg tail].
    constructor; [exact (ih _ _ arg)|exact (rec _ tail)].
Qed.

Lemma node_sound i u f :
  node i u f = true ->
  ∑ md id, declared_inductive Σ.1 i md id ×
    consistent_instance_ext Σ md.(ind_universes) u × (f md id = true).
Proof.
  unfold node. destruct (lookup_env _ _) as [[|md]|] eqn:decl; try discriminate.
  destruct (nth_error _ _) as [id|] eqn:mem; [|discriminate].
  intro h. apply andb_true_iff in h as [hi yes]. exists md,id.
  split; [split; [now apply lookup_global_Some_if_In|exact mem]|].
  exact (instances _ _ hi, yes).
Qed.

Lemma checked_binder Γ (na : aname) A s :
  relevance_of_sort s = na.(binder_relevance) ->
  Σ ⨾ Γ ⊢ A : tSort s ->
  lift_typing typing Σ Γ (j_vass_s na A s).
Proof.
  intros rel ty. split; [exact tt|]. exists s. split; [exact ty|].
  constructor. split; [reflexivity|exact rel].
Qed.

Lemma field_sort_sound Γ A s :
  wf_local Σ Γ -> field_sort A s = true -> Σ ⨾ Γ ⊢ A : tSort s.
Proof.
  intro w. induction A in s |- *; cbn [field_sort]; try discriminate.
  - intros [[[e f]%andb_prop ok]%andb_prop ty]%andb_prop.
    apply eqb_eq in e,f. subst. apply type_Up; [now apply IHA| |apply leq_sort_refl].
    destruct (wf_sort_reflect Σ (s:=s)); congruence.
  - match goal with |- context [match ?args with [] => _ | _ => _ end] =>
      destruct args; [|discriminate] end.
    intro h. destruct (node_sound _ _ _ h) as [md [id [decl [hu hty]]]].
    destruct (ind_telescope _ _ _) eqn:tel in hty; [|discriminate].
    apply eqb_eq in hty. subst.
    eapply type_Ind; [exact w|exact decl|exact hu|rw tel; constructor].
Qed.

Lemma field_type_sound Γ A t T :
  wf_local Σ Γ -> Σ ⨾ Γ ⊢ t : A -> field_type A T = true -> Σ ⨾ Γ ⊢ t : T.
Proof.
  intro w. induction A; cbn [field_type]; intros ty;
    try solve [intro eq; apply eqb_eq in eq; now subst].
  match goal with |- ?test || _ = true -> _ => destruct test eqn:hit end.
  - intro. apply eqb_eq in hit. now subst.
  - intros [[[e ok]%andb_prop sorted]%andb_prop rest]%andb_prop.
    apply eqb_eq in e. subst. apply IHA; [|exact rest].
    eapply type_Lower; [exact ty|exact (field_sort_sound _ _ _ w sorted)| |apply leq_sort_refl].
    match goal with |- wf_sort _ ?s => destruct (wf_sort_reflect Σ (s:=s)); congruence end.
Qed.

Theorem check_sound fuel Γ t T :
  wf_local Σ Γ -> check fuel Γ t T = true -> Σ ⨾ Γ ⊢ t : T.
Proof.
  induction fuel as [|k ih] in Γ, t, T |- *; [discriminate|].
  intro wfΓ.
  destruct t as [i| | |s|s r A|na s r A B|na s r A B b|na s x A b B|na s r A B f x|kn u|i u xs|i j u xs| | | | | | | | ];
    cbn [check]; try discriminate.
  - destruct (nth_error Γ i) as [d|] eqn:idx; [|discriminate].
    exact (field_type_sound _ _ _ _ wfΓ (type_Rel _ _ i d wfΓ idx)).
  - intros h. apply andb_true_iff in h as [valids eq]. apply eqb_eq in eq. subst T.
    apply type_Sort; [exact wfΓ|]. destruct (wf_sort_reflect Σ (s:=s)); congruence.
  - intros [[[e ok]%andb_prop ty]%andb_prop eq]%andb_prop.
    apply eqb_eq in e,eq. subst.
    apply type_Up; [exact (ih _ _ _ wfΓ ty)| |apply leq_sort_refl].
    destruct (wf_sort_reflect Σ (s:=r)); congruence.
  - intros h. apply andb_true_iff in h as [h eq].
    apply andb_true_iff in h as [h cod].
    apply andb_true_iff in h as [rel dom].
    apply eqb_eq in eq, rel. subst T.
    pose proof (checked_binder _ _ _ _ rel (ih _ _ _ wfΓ dom)) as bind.
    apply type_Prod; [exact bind|]. eapply ih; [now constructor|exact cod].
  - intros h. apply andb_true_iff in h as [h eq].
    apply andb_true_iff in h as [h body].
    apply andb_true_iff in h as [h cod].
    apply andb_true_iff in h as [rel dom].
    apply eqb_eq in eq, rel. subst T.
    pose proof (checked_binder _ _ _ _ rel (ih _ _ _ wfΓ dom)) as bind.
    have ext : wf_local Σ (vass na s A :: Γ) by now constructor.
    exact (type_Lambda _ _ _ _ _ _ _ _ bind (ih _ _ _ ext cod) (ih _ _ _ ext body)).
  - intros h. apply andb_true_iff in h as [h eq].
    apply andb_true_iff in h as [h body]. apply andb_true_iff in h as [h cod].
    apply andb_true_iff in h as [h val]. apply andb_true_iff in h as [rel dom].
    apply eqb_eq in eq, rel. subst T.
    have bind : lift_typing typing Σ Γ
      (Judge (Some x) A (Some s) (Some na.(binder_relevance))).
    { split; [exact (ih _ _ _ wfΓ val)|]. exists s. split; [exact (ih _ _ _ wfΓ dom)|].
      constructor. split; [reflexivity|exact rel]. }
    have ext : wf_local Σ (vdef na s x A :: Γ) by now constructor.
    exact (type_LetIn _ _ _ _ _ _ _ _ _ bind (ih _ _ _ ext cod) (ih _ _ _ ext body)).
  - intros h. apply andb_true_iff in h as [h eq].
    apply andb_true_iff in h as [h arg].
    apply andb_true_iff in h as [h fn].
    apply andb_true_iff in h as [h cod].
    apply andb_true_iff in h as [rel dom].
    apply eqb_eq in eq, rel. subst T.
    pose proof (checked_binder _ _ _ _ rel (ih _ _ _ wfΓ dom)) as bind.
    have ext : wf_local Σ (vass na s A :: Γ) by now constructor.
    exact (type_App _ _ _ _ _ _ _ _ _ bind (ih _ _ _ ext cod)
      (ih _ _ _ wfΓ fn) (ih _ _ _ wfΓ arg)).
  - destruct (lookup_env _ _) as [[cb|]|] eqn:decl; try discriminate.
    intro h. apply andb_true_iff in h as [hu eq]. apply eqb_eq in eq. subst T.
    eapply type_Const; [exact wfΓ|now apply lookup_global_Some_if_In|exact (instances _ _ hu)].
  - intro h. destruct (node_sound _ _ _ h) as [md [id [decl [hu hty]]]].
    apply andb_true_iff in hty as [args eq]. apply eqb_eq in eq. subst T.
    eapply type_Ind; [exact wfΓ|exact decl|exact hu|].
    exact (actuals_sound Γ _ _ _ (fun x A => ih _ x A wfΓ) args).
  - intro h. destruct (node_sound _ _ _ h) as [md [id [decl [hu hty]]]].
    destruct (nth_error id.(ind_ctors) j) as [cd|] eqn:hc; [|discriminate].
    apply andb_true_iff in hty as [args eq]. apply eqb_eq in eq. subst T.
    eapply type_Construct; [exact wfΓ|exact (conj decl hc)|exact hu|].
    exact (actuals_sound Γ _ _ _ (fun x A => ih _ x A wfΓ) args).
Qed.

Lemma exactb_sound Γ t T :
  wf_local Σ Γ -> exactb Γ t T = true -> Σ ⨾ Γ ⊢ t : T.
Proof. exact (check_sound _ _ _ _). Qed.

Lemma check_lambda_type fuel Γ na s r A B b T :
  check fuel Γ (tLambda na s r A B b) T = true -> T = tProd na s r A B.
Proof.
  destruct fuel; [discriminate|]. cbn [check]. intros h.
  apply andb_true_iff in h as [_ h]. apply eqb_eq in h. now symmetry.
Qed.

Lemma beta_result_sound Γ T R u :
  wf_local Σ Γ -> beta_result Γ T = Some (R,u) ->
  (Σ ⨾ Γ ⊢ T : tSort u) × convSpec0 typing Σ Γ T R (tSort u).
Proof.
  intros wfΓ.
  destruct T as [| | | | | | | |na s r A B f x| | | | | | | | | | | ]; try discriminate.
  destruct B as [| | |v| | | | | | | | | | | | | | | | ]; try discriminate.
  destruct f as [| | | | | |na' s' r' A' B' b| | | | | | | | | | | | | ]; try discriminate.
  cbn [beta_result]. destruct (_ && _) eqn:h; [|discriminate].
  injection 1 as <- <-.
  apply andb_true_iff in h as [h fn].
  apply andb_true_iff in h as [h arg].
  apply andb_true_iff in h as [h mot].
  apply andb_true_iff in h as [h cod].
  apply andb_true_iff in h as [rel dom]. apply eqb_eq in rel.
  pose proof (checked_binder _ _ _ _ rel (exactb_sound _ _ _ wfΓ dom)) as bind.
  have ext : wf_local Σ (vass na s A :: Γ) by now constructor.
  pose proof (exactb_sound _ _ _ ext cod) as sortB.
  pose proof (exactb_sound _ _ _ wfΓ fn) as head.
  pose proof (exactb_sound _ _ _ wfΓ arg) as actual.
  have same := check_lambda_type _ _ _ _ _ _ _ _ _ fn.
  injection same as e1 e2 e3 e4 e5. subst na' s' r' A' B'.
  pose proof (exactb_sound _ _ _ ext mot) as body.
  split.
  - exact (type_App _ _ _ na A (tSort v) s r x bind sortB head actual).
  - exact (conv_beta _ _ _ na A b x (tSort v) s r
      na A (tSort v) s r bind sortB body actual bind sortB body actual head).
Qed.

Lemma beta_target_sound Γ t T :
  wf_local Σ Γ -> beta_target Γ t T = true -> Σ ⨾ Γ ⊢ t : T.
Proof.
  intros wfΓ. unfold beta_target.
  destruct (beta_result Γ T) as [[B u]|] eqn:h; [|discriminate].
  intro body. destruct (beta_result_sound _ _ _ _ wfΓ h) as [sortT conv].
  eapply type_Conv; [exact (exactb_sound _ _ _ wfΓ body)|exact sortT|now apply conv_Sym].
Qed.

Lemma under_lambdas_sound Γ t T :
  wf_local Σ Γ -> under_lambdas Γ t T = true -> Σ ⨾ Γ ⊢ t : T.
Proof.
  revert Γ t T. fix ih 2. intros Γ t T wfΓ.
  destruct t as [| | | | | |na s r A B b| | | | | | | | | | | | | ];
    try exact (beta_target_sound _ _ _ wfΓ).
  cbn [under_lambdas]. intro h.
  apply andb_true_iff in h as [h body].
  apply andb_true_iff in h as [h cod].
  apply andb_true_iff in h as [h dom].
  apply andb_true_iff in h as [eq rel]. apply eqb_eq in eq, rel. subst T.
  pose proof (checked_binder _ _ _ _ rel (exactb_sound _ _ _ wfΓ dom)) as bind.
  have ext : wf_local Σ (vass na s A :: Γ) by now constructor.
  exact (type_Lambda _ _ _ _ _ _ _ _ bind (exactb_sound _ _ _ ext cod) (ih _ _ _ ext body)).
Qed.

Theorem obligations_sound fuel Γ obs :
  wf_local Σ Γ -> obligations fuel Γ obs = true ->
  All (on_obligation (typing Σ) Γ) obs.
Proof.
  intros wfΓ. induction obs as [|ob obs ih]; [constructor|].
  cbn [obligations forallb]. intro ok. apply andb_true_iff in ok as [head tail].
  apply andb_true_iff in head as [body ty].
  constructor; [|exact (ih tail)]. split; [|exact (check_sound _ _ _ _ wfΓ ty)].
  destruct (check fuel Γ (ob_lambda ob) (ob_pi ob)) eqn:h.
  - exact (check_sound _ _ _ _ wfΓ h).
  - exact (under_lambdas_sound _ _ _ wfΓ body).
Qed.

(** Keep only the obligations outside the exact decision's fragment.
    A proof of those entries suffices, even when the decision is incomplete. *)
Definition pending Γ obs :=
  let fuel := budget obs in
  filter (fun ob => negb (obligations fuel Γ [ob])) obs.

Lemma pending_of_all Γ obs :
  All (on_obligation (typing Σ) Γ) obs ->
  All (on_obligation (typing Σ) Γ) (pending Γ obs).
Proof.
  unfold pending. generalize (budget obs) as n. intros n all.
  induction all; [constructor|]. cbn [filter].
  destruct (negb _); [now constructor|assumption].
Qed.

Lemma complete_pending Γ obs :
  wf_local Σ Γ -> All (on_obligation (typing Σ) Γ) (pending Γ obs) ->
  All (on_obligation (typing Σ) Γ) obs.
Proof.
  intros wfΓ. unfold pending. generalize (budget obs) as n. intro n.
  induction obs as [|ob obs ih]; [constructor|]. cbn [filter].
  destruct (obligations n Γ [ob]) eqn:ok; cbn [negb].
  - intro tail. constructor; [|exact (ih tail)].
    pose proof (obligations_sound _ _ _ wfΓ ok) as head. now inversion head.
  - intro h. inversion h; subst. constructor; [assumption|now apply ih].
Qed.

Theorem checked_fix fuel Γ mf i d :
  wf_local Σ Γ -> fix_guard Σ Γ mf -> nth_error mf i = Some d ->
  All_def_type_c (typing Σ) Γ mf ->
  All_def_body_c (typing Σ) (fix_context mf) Γ mf -> wf_fixpoint Σ mf ->
  obligations fuel Γ (guard_obligations Σ mf) = true ->
  All (fun ob => Σ ⨾ Γ ,,, fix_context mf ,,, ob_ctx ob ⊢ ob_term ob : ob_type ob)
    (domain_obligations Σ mf) ->
  Σ ⨾ Γ ⊢ tFix mf i : d.(dtype).
Proof.
  intros wfΓ guarded idx types bodies shape obs doms.
  exact (type_Fix _ _ _ _ _ wfΓ guarded idx types bodies shape (obligations_sound _ _ _ wfΓ obs) doms).
Qed.
End Test.
End ReplayObligations.
