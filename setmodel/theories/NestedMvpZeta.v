(* Distributed under the terms of the MIT license. *)
(** * Eliminating block-free let-in constructor fields (run 20, Z1)

    [mvp_zeta_block kn md] removes every let-in among the constructor
    fields of [md], substituting its body into the fields and indices that
    follow ([smash_context] for the fields, [mvp_zeta_term] for the indices,
    which walks the fields the same way), and rebuilds the stored
    constructor types by the formula of [cstr_eq].  Parameters, sorts,
    eliminations, relevance, universes and variance are kept.

    The pass is decidable and partial: it refuses a body with projections
    and a block whose parameters are not all assumptions or whose variance
    check fails once rebuilt (as the normalizing pass does).  The gate asks
    besides that every let-in field's body and type be block-free
    ([mvp_zeta_freeb]). *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping PCUICPositivityDefault.
From MetaRocq.SetModel Require SupportedNestedSpec.
From MetaRocq.SetModel Require Import NestedMvpNormPass.
Set Default Goal Selector "!".

(** [mvp_zeta_term acc Γ t]: [t] lives under [acc ,,, Γ] ([acc] innermost);
    the result lives under [smash_context acc Γ]. *)
Fixpoint mvp_zeta_term (acc Γ : context) (t : term) : term :=
  match Γ with
  | [] => t
  | d :: Γ =>
    match d.(decl_body) with
    | Some b => mvp_zeta_term (subst_context [b] 0 acc) Γ (subst [b] #|acc| t)
    | None => mvp_zeta_term (acc ++ [d]) Γ t
    end
  end.

Section Zeta.
Context (kn : kername).

Definition mvp_zeta_ctor (md : mutual_inductive_body) (i : nat) (b : one_inductive_body)
  (c : constructor_body) : constructor_body :=
  let args' := smash_context [] c.(cstr_args) in
  let idx' := map (mvp_zeta_term [] c.(cstr_args)) c.(cstr_indices) in
  {| cstr_name := c.(cstr_name); cstr_args := args'; cstr_indices := idx';
     cstr_type := mvp_ctor_type kn md i b args' idx'; cstr_arity := c.(cstr_arity) |}.

Definition mvp_zeta_body (md : mutual_inductive_body) (i : nat) (b : one_inductive_body) :
  option one_inductive_body :=
  if Sort.is_sprop b.(ind_sort) then None else
  match b.(ind_projs) with
  | [] =>
    Some {| ind_name := b.(ind_name); ind_indices := b.(ind_indices); ind_sort := b.(ind_sort);
            ind_type := b.(ind_type); ind_type_sort := b.(ind_type_sort); ind_kelim := b.(ind_kelim);
            ind_ctors := map (mvp_zeta_ctor md i b) b.(ind_ctors); ind_projs := [];
            ind_relevance := b.(ind_relevance) |}
  | _ => None
  end.

Definition mvp_zeta_block (md : mutual_inductive_body) : option mutual_inductive_body :=
  match mvp_omapi (mvp_zeta_body md) 0 md.(ind_bodies) with
  | Some bs' =>
    let md' := {| ind_finite := md.(ind_finite); ind_npars := md.(ind_npars);
                  ind_npars_rec := md.(ind_npars_rec); ind_params := md.(ind_params);
                  ind_bodies := bs'; ind_universes := md.(ind_universes);
                  ind_variance := md.(ind_variance) |} in
    if forallb SupportedNestedSpec.is_assumption md.(ind_params) && pcuic_inductive_variance_ok kn md'
    then Some md' else None
  | None => None
  end.

(** The decidable side conditions of the arm: some let-in field exists (so the
    arm never duplicates an existing one), and every let-in field is
    block-free. *)
Definition mvp_decl_letb (d : context_decl) : bool :=
  match d.(decl_body) with Some _ => true | None => false end.

Definition mvp_has_letb (md : mutual_inductive_body) : bool :=
  existsb (fun b => existsb (fun c => existsb mvp_decl_letb c.(cstr_args)) b.(ind_ctors)) md.(ind_bodies).

Definition mvp_zeta_free_declb (d : context_decl) : bool :=
  match d.(decl_body) with
  | Some t => no_ind_occ kn t && no_ind_occ kn d.(decl_type)
  | None => true
  end.

Definition mvp_zeta_freeb (md : mutual_inductive_body) : bool :=
  forallb (fun b => forallb (fun c => forallb mvp_zeta_free_declb c.(cstr_args)) b.(ind_ctors)) md.(ind_bodies).

End Zeta.

(** ** Basic facts *)

Lemma mvp_zeta_smash_assumptions (acc Γ : context) :
  context_assumptions (smash_context acc Γ) = context_assumptions acc + context_assumptions Γ.
Proof.
  induction Γ as [|[na [b|] ty s] Γ IH] in acc |- *; cbn; [lia| |].
  - rw IH context_assumptions_subst. reflexivity.
  - rw IH context_assumptions_app /=. lia.
Qed.

Lemma mvp_zeta_block_inv kn md md' : mvp_zeta_block kn md = Some md' ->
  md'.(ind_finite) = md.(ind_finite) /\ md'.(ind_npars) = md.(ind_npars) /\
  md'.(ind_npars_rec) = md.(ind_npars_rec) /\ md'.(ind_params) = md.(ind_params) /\
  md'.(ind_universes) = md.(ind_universes) /\ md'.(ind_variance) = md.(ind_variance) /\
  forallb SupportedNestedSpec.is_assumption md.(ind_params) /\ pcuic_inductive_variance_ok kn md' /\
  mvp_omapi (mvp_zeta_body kn md) 0 md.(ind_bodies) = Some md'.(ind_bodies).
Proof.
  rw /mvp_zeta_block. destruct mvp_omapi as [bs'|]; [|discriminate].
  destruct (forallb _ _ && _) eqn:h; [|discriminate]. intros [= <-]. move/andP: h => [h1 h2].
  cbn. repeat split; assumption.
Qed.

Lemma mvp_zeta_body_inv kn md i b b' : mvp_zeta_body kn md i b = Some b' ->
  Sort.is_sprop b.(ind_sort) = false /\ b.(ind_projs) = [] /\
  b' = {| ind_name := b.(ind_name); ind_indices := b.(ind_indices); ind_sort := b.(ind_sort);
          ind_type := b.(ind_type); ind_type_sort := b.(ind_type_sort); ind_kelim := b.(ind_kelim);
          ind_ctors := map (mvp_zeta_ctor kn md i b) b.(ind_ctors); ind_projs := [];
          ind_relevance := b.(ind_relevance) |}.
Proof.
  rw /mvp_zeta_body. destruct (Sort.is_sprop _) eqn:hs; [discriminate|].
  destruct (ind_projs b) eqn:hp; [|discriminate]. intros [= <-]. now repeat split.
Qed.

Lemma mvp_zeta_arities kn md md' : mvp_zeta_block kn md = Some md' ->
  arities_decl md' = arities_decl md.
Proof.
  intros h. destruct (mvp_zeta_block_inv _ _ _ h) as [e1 [e2 [e3 [e4 [e5 [e6 [_ [_ e7]]]]]]]].
  unfold arities_decl. rw e1 e2 e3 e4 e5 e6. f_equal.
  refine (mvp_omapi_map _ arities_body arities_body _ _ _ _ e7).
  intros i x y hy. destruct (mvp_zeta_body_inv _ _ _ _ _ hy) as [_ [_ ->]]. reflexivity.
Qed.
