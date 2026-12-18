(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuard
  PCUICLiftSubst PCUICFixObligation PCUICReflect PCUICUnivSubst PCUICWfUniverses.

From MetaRocq.SafeChecker Require Import TemplateDirectCheck.

(** Check the two closed judgments required by the annotated fixpoint
    rule. This is a sufficient test, with no conversion or recursive calls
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
      | Some d => lift0 (S i) d.(decl_type) == T
      | None => false end
    | tSort s => wf_sortb Σ s && (tSort (Sort.super s) == T)
    | tProd na s r A B =>
      binder na s A && rec (vass na s A :: Γ) B (tSort r) &&
      (tSort (Sort.sort_of_product s r) == T)
    | tLambda na s r A B b =>
      binder na s A && rec (vass na s A :: Γ) B (tSort r) &&
      rec (vass na s A :: Γ) b B && (tProd na s r A B == T)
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

Definition obligations fuel Γ obs :=
  forallb (fun ob =>
    check fuel Γ (ob_lambda ob) (ob_pi ob) &&
    check fuel Γ (ob_pi ob) (tSort (ob_pi_sort ob))) obs.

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

Theorem check_sound fuel Γ t T :
  wf_local Σ Γ -> check fuel Γ t T = true -> Σ ⨾ Γ ⊢ t : T.
Proof.
  induction fuel as [|k ih] in Γ, t, T |- *; [discriminate|].
  intro wfΓ.
  destruct t as [i| | |s| |na s r A B|na s r A B b| |na s r A B f x|kn u|i u xs|i j u xs| | | | | | | | ];
    cbn [check]; try discriminate.
  - destruct (nth_error Γ i) as [d|] eqn:idx; [|discriminate].
    intros h. apply eqb_eq in h. subst T. exact (type_Rel _ _ i d wfΓ idx).
  - intros h. apply andb_true_iff in h as [valids eq]. apply eqb_eq in eq. subst T.
    apply type_Sort; [exact wfΓ|]. destruct (wf_sort_reflect Σ (s:=s)); congruence.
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

Theorem obligations_sound fuel Γ obs :
  wf_local Σ Γ -> obligations fuel Γ obs = true ->
  All (on_obligation (typing Σ) Γ) obs.
Proof.
  intros wfΓ. induction obs as [|ob obs ih]; [constructor|].
  cbn [obligations forallb]. intro ok. apply andb_true_iff in ok as [head tail].
  apply andb_true_iff in head as [body ty].
  constructor; [exact (check_sound _ _ _ _ wfΓ body, check_sound _ _ _ _ wfΓ ty)|exact (ih tail)].
Qed.

Theorem checked_fix fuel Γ mf i d :
  wf_local Σ Γ -> fix_guard Σ Γ mf -> nth_error mf i = Some d ->
  All_def_type_c (typing Σ) Γ mf ->
  All_def_body_c (typing Σ) (fix_context mf) Γ mf -> wf_fixpoint Σ mf ->
  obligations fuel Γ (guard_obligations Σ mf) = true ->
  Σ ⨾ Γ ⊢ tFix mf i : d.(dtype).
Proof.
  intros wfΓ guarded idx types bodies shape obs.
  exact (type_Fix _ _ _ _ _ wfΓ guarded idx types bodies shape (obligations_sound _ _ _ wfΓ obs)).
Qed.
End Test.
End ReplayObligations.
