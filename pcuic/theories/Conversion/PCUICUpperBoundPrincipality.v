(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICSigmaCalculus
  PCUICUpperBoundTyping PCUICUpperBoundSubtyping PCUICUpperBoundEquality PCUICUpperBoundInjectivity PCUICUpperBoundReduction PCUICUpperBoundNarrowing.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope sigma_scope.
Set Default Goal Selector "!".

(** An annotation reader, not a type checker. In particular, a successful
    answer does not validate a binder, an argument, or a universe bound.
    Definitions and constructors outside the current fragment are rejected. *)
Fixpoint upper_read_variable (Γ : context) (i : nat) : option term :=
  match Γ with
  | [] => None
  | d :: Γ =>
    match d.(decl_body) with
    | Some _ => None
    | None => match i with
      | 0 => Some d.(decl_type).[↑]
      | S j => option_map (inst shift) (upper_read_variable Γ j)
      end
    end
  end.

Definition upper_read_type (Γ : context) (t : term) : option term :=
  match t with
  | tRel i => upper_read_variable Γ i
  | tSort s => Some (tSort (Sort.super s))
  | tProd na sa sb A B => Some (tSort (Sort.sort_of_product sa sb))
  | tLambda na sa sb A B t => Some (tProd na sa sb A B)
  | tApp na sa sb A B f u => Some (subst10 u B)
  | _ => None
  end.

Lemma upper_lookup_read {Γ i A} : upper_lookup Γ i A -> upper_read_variable Γ i = Some A.
Proof. intro look. induction look; [reflexivity|].
  change (option_map (inst shift) (upper_read_variable Γ i) = Some A.[↑]).
  rw IHlook. reflexivity. Qed.

Lemma upper_read_lookup Γ i A : upper_read_variable Γ i = Some A -> upper_lookup Γ i A.
Proof.
  revert i A. induction Γ as [|[na body T s] Γ IH]; intros i A read; [discriminate|].
  destruct body; [discriminate|]. destruct i; cbn [upper_read_variable] in read.
  - inversion read; subst. constructor.
  - destruct (upper_read_variable Γ i) eqn:entry; inversion read; subst.
    constructor. apply IH. exact entry.
Qed.

Section Principality.
Context {cf : checker_flags} {Σ : global_env_ext}.

(** Every derivation strips to the same annotation-determined least type.
    This remains true after conversion, universe promotion, and product
    subsumption; it does not assert uniqueness of all assigned types. *)
Theorem upper_typing_principal {Γ t A} : upper_typing Σ Γ t A ->
  exists P, upper_read_type Γ t = Some P /\ upper_typing Σ Γ t P /\ upper_subtype Σ P A.
Proof.
  intro typed. induction typed.
  - exists A. split; [apply upper_lookup_read; assumption|]. split; [constructor; assumption|apply upper_subtype_refl].
  - eexists. split; [reflexivity|]. split; [apply ut_sort; assumption|apply upper_subtype_refl].
  - eexists. split; [reflexivity|]. split; [apply ut_prod; assumption|apply upper_subtype_refl].
  - eexists. split; [reflexivity|]. split; [apply ut_lambda; assumption|apply upper_subtype_refl].
  - eexists. split; [reflexivity|]. split; [eapply ut_app; eassumption|apply upper_subtype_refl].
  - destruct IHtyped as [P [read [principal sub]]]. exists P. repeat split; try assumption.
    eapply upper_subtype_trans; [exact sub|apply upper_subtype_sort; assumption].
  - destruct IHtyped1 as [P [read [principal sub]]]. exists P. repeat split; try assumption.
    eapply upper_subtype_trans; [exact sub|apply upper_subtype_conversion; assumption].
  - destruct IHtyped1 as [P [read [principal sub]]]. exists P. repeat split; try assumption.
    eapply upper_subtype_trans; eassumption.
Qed.

Corollary upper_read_none_untypable {Γ t} : upper_read_type Γ t = None ->
  forall A, upper_typing Σ Γ t A -> False.
Proof. intros none A typed. destruct (upper_typing_principal typed) as [P [read _]]. congruence. Qed.

Theorem upper_read_principal {Γ t A P} : upper_typing Σ Γ t A ->
  upper_read_type Γ t = Some P -> upper_typing Σ Γ t P /\ upper_subtype Σ P A.
Proof.
  intros typed read. destruct (upper_typing_principal typed) as [Q [same facts]].
  assert (Q = P) by congruence. subst. exact facts.
Qed.

(** Checking a known typable subject at an independently sorted target is
    exactly comparison with its principal type. No normalization algorithm or
    executable decision for the comparison is assumed here. *)
Theorem upper_principal_check {Γ t A P B s} : upper_typing Σ Γ t A ->
  upper_read_type Γ t = Some P -> upper_typing Σ Γ B (tSort s) ->
  (upper_typing Σ Γ t B <-> upper_subtype Σ P B).
Proof.
  intros typed read sorted. split.
  - intro checked. exact (proj2 (upper_read_principal checked read)).
  - intro sub. eapply ut_subsume; [exact (proj1 (upper_read_principal typed read))|exact sorted|exact sub].
Qed.

Corollary upper_principal_reject {Γ t P B} : upper_read_type Γ t = Some P ->
  ~ upper_subtype Σ P B -> ~ upper_typing Σ Γ t B.
Proof. intros read rejected typed. apply rejected. exact (proj2 (upper_read_principal typed read)). Qed.

Theorem upper_typings_common_lower_bound {Γ t A B} : upper_typing Σ Γ t A ->
  upper_typing Σ Γ t B -> exists P, upper_typing Σ Γ t P /\ upper_subtype Σ P A /\ upper_subtype Σ P B.
Proof.
  intros left right. destruct (upper_typing_principal left) as [P [read [typed sub]]].
  exists P. repeat split; try assumption. exact (proj2 (upper_read_principal right read)).
Qed.

Theorem upper_least_type_unique {Γ t A P} : upper_wf_context Σ Γ ->
  upper_typing Σ Γ t A -> upper_read_type Γ t = Some P ->
  (forall B, upper_typing Σ Γ t B -> upper_subtype Σ A B) -> upper_conversion Σ A P.
Proof.
  intros valid typed read least. destruct (upper_read_principal typed read) as [principal sub].
  destruct (upper_typing_validity typed valid) as [s sorted].
  destruct (upper_typing_validity principal valid) as [r psorted].
  apply upper_subtype_antisym; [exact (upper_typing_fragment sorted)|exact (upper_typing_fragment psorted)|apply least; exact principal|exact sub].
Qed.

(** Reduction can lower the principal type; it preserves checking at the
    source principal type, rather than literal equality of reader outputs. *)
Theorem upper_principal_reduction {Γ t A u P Q} : upper_typing Σ Γ t A ->
  upper_wf_context Σ Γ -> upper_steps t u -> upper_read_type Γ t = Some P ->
  upper_read_type Γ u = Some Q -> upper_subtype Σ Q P.
Proof.
  intros typed valid steps read result.
  pose proof (proj1 (upper_read_principal typed read)) as principal.
  exact (proj2 (upper_read_principal (upper_typing_steps principal _ steps valid) result)).
Qed.
Theorem upper_principal_substitution {Γ t A P Δ σ Q} : upper_typing Σ Γ t A ->
  upper_read_type Γ t = Some P -> upper_substitution (Σ := Σ) Γ Δ σ ->
  upper_read_type Δ t.[σ] = Some Q -> upper_subtype Σ Q P.[σ].
Proof.
  intros typed read mapping result.
  pose proof (proj1 (upper_read_principal typed read)) as principal.
  exact (proj2 (upper_read_principal (upper_typing_substitution principal _ _ mapping) result)).
Qed.

Theorem upper_principal_narrowing {Γ Δ t A P Q} : upper_context_narrowing (Σ := Σ) Γ Δ ->
  upper_typing Σ Γ t A -> upper_read_type Γ t = Some P -> upper_read_type Δ t = Some Q ->
  upper_subtype Σ Q P.
Proof.
  intros narrower typed read result.
  pose proof (proj1 (upper_read_principal typed read)) as principal.
  exact (proj2 (upper_read_principal (upper_typing_narrowing narrower principal) result)).
Qed.

Lemma upper_application_inputs {Γ na sa sb A B f u T} :
  upper_typing Σ Γ (tApp na sa sb A B f u) T ->
  upper_typing Σ Γ f (tProd na sa sb A B) /\ upper_typing Σ Γ u A.
Proof.
  intro typed. remember (tApp na sa sb A B f u) as subject eqn:shape in typed.
  induction typed; inversion shape; subst; auto.
Qed.
End Principality.
