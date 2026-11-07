(* Distributed under the terms of the MIT license. *)
(** * A decidable sufficient condition for R2 (faithful annotations)

    R2 ([capture_annotations_faithful], [NestedCaptureCertificates]) asks
    that the annotations of the opening context and roots read no local
    the skeleton ([plain_view]) does not read.  It is not decidable as
    stated (it quantifies over the selections [P]).  [faithful_syntax k t]
    is a decidable, purely syntactic sufficient condition: every annotation
    (the domain/codomain caches of an application, the body-type cache of
    an abstraction) reads only locals bound inside [t] (it is [closedn] at
    its own depth), or the whole subterm is [closedn k], and [t] uses no
    other annotated former (no [tLetIn], [tCase], [tProj], [tFix],
    [tCoFix], [tEvar], [tPrim] outside closed subterms).

    This is the restriction the supported fragment adds
    ([SupportedNestedSpec.nested_annotations_faithful]). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICOnFreeVars PCUICClosed.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivityPlainOccurrence.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedCaptureCertificates.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Definition faithful_syntax_context (Γ : context) : bool :=
  forallb (fun d => (d.(decl_body) == None) && faithful_syntax 0 d.(decl_type)) Γ.

Lemma on_free_vars_shift1 P k t : on_free_vars (shiftnP (S k) P) t = on_free_vars (shiftnP 1 (shiftnP k P)) t.
Proof. apply on_free_vars_ext, shiftnP_S. Qed.

Lemma faithful_syntax_sound t : forall k P, faithful_syntax k t ->
  on_free_vars (shiftnP k P) (plain_view t) -> on_free_vars (shiftnP k P) t.
Proof.
  induction t using term_forall_list_ind; intros k P; cbn [faithful_syntax];
    move=> /orP [cl|h]; try (intros _; exact (closedn_on_free_vars cl)); try discriminate h; cbn; try (intros e; exact e).
  - move/andP: h=> [hA hB]. rewrite -!on_free_vars_shift1.
    move=> /andP [fA fB]. apply/andP; split; [exact (IHt1 _ _ hA fA)|exact (IHt2 _ _ hB fB)].
  - move/andP: h=> [hA /andP [hC hb]]. rewrite -!on_free_vars_shift1.
    move=> /andP [fA fb]. apply/andP; split; [exact (IHt1 _ _ hA fA)|].
    apply/andP; split; [exact (closedn_on_free_vars hC)|exact (IHt3 _ _ hb fb)].
  - move/andP: h=> [hA /andP [hB /andP [hf ha]]]. move=> /andP [ff fa].
    apply/andP; split; [exact (closedn_on_free_vars hA)|].
    apply/andP; split; [rewrite -on_free_vars_shift1; exact (closedn_on_free_vars hB)|].
    apply/andP; split; [exact (IHt3 _ _ hf ff)|exact (IHt4 _ _ ha fa)].
  - rewrite forallb_map. induction X; cbn; [reflexivity|].
    move/andP: h=> [hx hl]. move=> /andP [fx fl]. apply/andP; split; [exact (p _ _ hx fx)|exact (IHX hl fl)].
  - rewrite forallb_map. induction X; cbn; [reflexivity|].
    move/andP: h=> [hx hl]. move=> /andP [fx fl]. apply/andP; split; [exact (p _ _ hx fx)|exact (IHX hl fl)].
Qed.

Lemma faithful_syntax_faithful P t : faithful_syntax 0 t -> capture_annotation_faithful P t.
Proof.
  intros h f. rewrite -(on_free_vars_ext _ _ _ (shiftnP0 P)).
  apply (faithful_syntax_sound t 0 P h). now rewrite (on_free_vars_ext _ _ _ (shiftnP0 P)).
Qed.

Lemma faithful_syntax_context_faithful mask Γ :
  forallb (fun d => faithful_syntax 0 d.(decl_type)) Γ -> capture_annotations_faithful_context mask Γ.
Proof.
  induction Γ in mask |- *; destruct mask; cbn; try easy.
  move=> /andP [hd hΓ]. split; [exact (IHΓ _ hΓ)|]. intros _. now apply faithful_syntax_faithful.
Qed.

(** R2 from the decidable condition. *)
Theorem capture_annotations_faithful_of_syntax (Σ : global_env) Γ roots :
  forallb (fun d => faithful_syntax 0 d.(decl_type)) Γ -> forallb (faithful_syntax 0) roots ->
  capture_annotations_faithful Σ Γ roots.
Proof.
  intros hΓ hr. split; [now apply faithful_syntax_context_faithful|].
  apply Forall_forall. intros t ht. apply faithful_syntax_faithful.
  exact (proj1 (forallb_forall _ _) hr t ht).
Qed.

(** ** From the supported fragment *)

Lemma faithful_syntax_closed k t : closedn k t -> faithful_syntax k t.
Proof. intros h. destruct t; cbn -[closedn]; rewrite h; reflexivity. Qed.

(** The roots of a nested occurrence inherit the condition. *)
Lemma faithful_syntax_ind_args k ind u args :
  faithful_syntax k (tInd ind u args) -> forallb (faithful_syntax k) args.
Proof.
  cbn. move=> /orP [cl|h]; [|exact h].
  apply forallb_forall. intros a ha. apply faithful_syntax_closed.
  exact (proj1 (forallb_forall _ _) cl a ha).
Qed.

Lemma nested_annotations_faithful_params mdecl : nested_annotations_faithful mdecl ->
  forallb (fun d => faithful_syntax 0 d.(decl_type)) mdecl.(ind_params).
Proof. now move=> /andP []. Qed.

Lemma nested_annotations_faithful_args mdecl idecl cdecl : nested_annotations_faithful mdecl ->
  In idecl mdecl.(ind_bodies) -> In cdecl idecl.(ind_ctors) ->
  forallb (fun d => faithful_syntax 0 d.(decl_type)) cdecl.(cstr_args).
Proof.
  move=> /andP [_ h] hi hc.
  exact (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) h idecl hi) cdecl hc).
Qed.

(** R2 for an opening context made of parameters and constructor
    arguments of a supported block, and the roots of a nested occurrence
    among them. *)
Theorem nested_supported_annotations_faithful (Σ : global_env) Γ ind u args :
  forallb (fun d => faithful_syntax 0 d.(decl_type)) Γ ->
  faithful_syntax 0 (tInd ind u args) ->
  capture_annotations_faithful Σ Γ args.
Proof.
  intros hΓ hocc. apply capture_annotations_faithful_of_syntax; [exact hΓ|].
  exact (faithful_syntax_ind_args _ _ _ _ hocc).
Qed.

Lemma faithful_syntax_context_app (Γ Δ : context) :
  forallb (fun d => faithful_syntax 0 d.(decl_type)) Γ ->
  forallb (fun d => faithful_syntax 0 d.(decl_type)) Δ ->
  forallb (fun d => faithful_syntax 0 d.(decl_type)) (Δ ++ Γ).
Proof. intros h1 h2. rewrite forallb_app h2 h1. reflexivity. Qed.
