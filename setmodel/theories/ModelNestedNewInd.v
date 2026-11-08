(* Distributed under the terms of the MIT license. *)
(** * M6 (B3c): the new-block facts of a nested block

    Two further documented decidable restrictions on a nested block, and
    their semantic consequences:
    - [closedu_mindb md]: the parameters, the sorts and indices of the
      bodies, and the arguments and indices of the constructors are
      universe-closed ([closedu 0]).  It is checked on the source block and
      on its compiled target [mvp_compile rest kn tg md] (computable).
      Universe-closed terms are interpreted alike at every valuation
      [subst_instance_valuation u v] and at [v] ([closedu_interp]), which
      bridges the arbitrary valuations of [rm_small], [rm_cidx], ... and the
      valuation [subst_instance_valuation [] v] the transfer works at.
      For a monomorphic block the restriction is derivable from typing
      (Task 4).
    - [no_projsb md]: the source bodies have no primitive projections (the
      compiled target never has any). *)

From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubst PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape PCUICStructuralGuard.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive.
From MetaRocq.SetModel Require Import SupportedNestedSpec ModelNestedEnvCons.

(** ** The restrictions *)

Definition closedu_declb (d : context_decl) : bool :=
  closedu 0 d.(decl_type) && option_default (closedu 0) d.(decl_body) true.

Definition closedu_ctxb (Γ : context) : bool := forallb closedu_declb Γ.

Definition closedu_ctorb (c : constructor_body) : bool :=
  closedu_ctxb c.(cstr_args) && forallb (closedu 0) c.(cstr_indices).

Definition closedu_bodyb (b : one_inductive_body) : bool :=
  closedu_sort 0 b.(ind_sort) && closedu_ctxb b.(ind_indices) && forallb closedu_ctorb b.(ind_ctors).

Definition closedu_mindb (md : mutual_inductive_body) : bool :=
  closedu_ctxb md.(ind_params) && forallb closedu_bodyb md.(ind_bodies).

Definition no_projsb (md : mutual_inductive_body) : bool :=
  forallb (fun b => is_nil b.(ind_projs)) md.(ind_bodies).

(** ** Their specifications *)

Lemma closedu_ctxb_rev Γ : closedu_ctxb (List.rev Γ) = closedu_ctxb Γ.
Proof. rw /closedu_ctxb forallb_rev. reflexivity. Qed.

Lemma closedu_mindb_params md : closedu_mindb md -> closedu_ctxb md.(ind_params).
Proof. by move/andP=> []. Qed.

Lemma closedu_mindb_body md i b : closedu_mindb md -> nth_error md.(ind_bodies) i = Some b ->
  closedu_bodyb b.
Proof.
  move/andP=> [_ /forallb_forall h] hb. apply h. eapply nth_error_In; eassumption.
Qed.

Lemma closedu_bodyb_sort b : closedu_bodyb b -> closedu_sort 0 b.(ind_sort).
Proof. by move/andP=> [/andP [h _] _]. Qed.

Lemma closedu_bodyb_indices b : closedu_bodyb b -> closedu_ctxb b.(ind_indices).
Proof. by move/andP=> [/andP [_ h] _]. Qed.

Lemma closedu_bodyb_ctor b k c : closedu_bodyb b -> nth_error b.(ind_ctors) k = Some c ->
  closedu_ctorb c.
Proof.
  move/andP=> [_ /forallb_forall h] hc. apply h. eapply nth_error_In; eassumption.
Qed.

Lemma closedu_ctorb_args c : closedu_ctorb c -> closedu_ctxb c.(cstr_args).
Proof. by move/andP=> []. Qed.

Lemma closedu_ctorb_indices c : closedu_ctorb c -> forallb (closedu 0) c.(cstr_indices).
Proof. by move/andP=> []. Qed.

Lemma no_projsb_spec md i b : no_projsb md -> nth_error md.(ind_bodies) i = Some b ->
  b.(ind_projs) = [].
Proof.
  move/forallb_forall=> h hb. move: (h b (nth_error_In _ _ hb)).
  by destruct (ind_projs b).
Qed.

Module ModelNestedNewInd (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedEnvCons.ModelNestedEnvCons Z C.
Import L.
Set Default Goal Selector "!".

(** ** Universe-closed terms do not see the instance *)

Lemma closedu_interp g v u γ t : genv_ok g -> closedu 0 t ->
  interp g (subst_instance_valuation u v) γ t ≡ interp g v γ t.
Proof.
  intros hg hc. pose proof (interp_subst_instance g v u t γ hg) as e.
  rw (closedu_subst_instance u t hc) in e. symmetry. exact e.
Qed.

Lemma closedu_lvl v u s : closedu_sort 0 s -> lvl (subst_instance_valuation u v) s = lvl v s.
Proof. intros hc. rw -lvl_subst_instance closedu_subst_instance_univ //. Qed.

Lemma closedu_tagree g v u T : genv_ok g -> closedu_ctxb T ->
  tagree g (subst_instance_valuation u v) g v T.
Proof.
  intros hg. induction T as [|d T IH]; cbn; [intros; exact ttS|].
  intros h. destruct (andb_prop _ _ h) as [h1 hT]. destruct (andb_prop _ _ h1) as [ht hb]. split.
  - intros γ. exact (closedu_interp g v u γ _ hg ht).
  - destruct (decl_body d) as [b|]; cbn in hb.
    + split; [intros γ; exact (closedu_interp g v u γ _ hg hb)|exact (IH hT)].
    + exact (IH hT).
Qed.

Lemma closedu_map_interp g v u γ l : genv_ok g -> forallb (closedu 0) l ->
  map (interp g (subst_instance_valuation u v) γ) l ≡ map (interp g v γ) l.
Proof.
  intros hg hl. apply ST.map_eqS. intros a ha.
  apply closedu_interp; [exact hg|]. move/forallb_forall: hl. now apply.
Qed.

(** The constructions of a universe-closed block do not see the instance. *)
Lemma closedu_ind_agree g v u md b : genv_ok g -> closedu_ctxb md.(ind_params) -> closedu_bodyb b ->
  ind_agree g (subst_instance_valuation u v) g v md b.
Proof.
  intros hg hp hb. split.
  - apply closedu_tagree; [exact hg|]. rw /ptel closedu_ctxb_rev. exact hp.
  - intros k c hc. pose proof (closedu_bodyb_ctor b k c hb hc) as hcc. split.
    + apply closedu_tagree; [exact hg|]. rw /ctel closedu_ctxb_rev. exact (closedu_ctorb_args c hcc).
    + intros γ. exact (closedu_map_interp g v u γ _ hg (closedu_ctorb_indices c hcc)).
Qed.

End ModelNestedNewInd.
