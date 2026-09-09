(* Distributed under the terms of the MIT license. *)

(** * Validity at [type_Proj].

    [PCUICValidity.v] parks five of the sixteen typing rules behind
    [validity_global], the rules whose conclusion type is read off a global
    declaration.  This file closes one of them, [type_Proj]:

      [isType Σ Γ (subst0 (c :: List.rev args) pdecl.(proj_type)@[u])]

    from the premises of the rule.  Upstream gets it from [PCUICInductives.v]
    ([declared_projection_type], [isType_mkApps_Ind_inv],
    [projection_subslet]), a file this branch does not have and whose
    dependencies ([PCUICArities.v], [PCUICSpine.v]) do not compile here.

    ** What is proved and what is assumed

    The argument has three layers, and only the innermost one needs the
    machinery this branch lost.

    1. The stored [pdecl.(proj_type)] is a type in the ABSTRACT instance, in
       the context [projection_context_gen] of the smashed parameters extended
       by the record value.  This is exactly the content of the [on_projections]
       / [on_proj_type] invariant of a record declaration, and reaching it from
       that invariant is the long induction [PCUICInductives.declared_projections],
       which rests on the spine machinery.  It is assumed here, verbatim in
       upstream's shape, as [hProjType].

    2. The scrutinee and the parameters form a substitution for that context at
       the instance [u].  Upstream splits this into [isType_mkApps_Ind_inv]
       (inversion of a typing at an inductive application, which gives the
       consistency of [u] and a spine substitution for the parameters) and
       [projection_subslet].  Both are spine facts; they are assumed here,
       bundled, as [hProjSubslet].  Note that upstream's versions take
       [isType Σ Γ (mkApps (tInd p.(proj_ind) u) args)] as a premise, which at
       the [type_Proj] case of validity is supplied by validity's own induction
       hypothesis on [c]; since the statement below takes only the typing of
       [c], the assumption is phrased over that typing instead.

    3. Everything that turns 1 and 2 into the conclusion: instantiating the
       universes of the declaration, transporting the context along that
       instantiation, weakening to [Γ], and substituting.  That layer is
       PROVED here, from [typing_subst_instance_decl], [weaken_ctx] and
       [isType_subst].

    Nothing is admitted and no axiom is declared. *)

From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
     PCUICUnivSubst PCUICTyping PCUICSubslet PCUICSubstitution
     PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICWeakeningTyp
     PCUICUnivSubstitutionConv PCUICUnivSubstitutionTyp.

From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags) (Σ : global_env_ext).

(** ** The context in which a projection type is stored.

    Both definitions are upstream's ([PCUICInductives.v]), repeated here
    because that file is not in the build.  [projection_context_gen] is the
    context at the abstract instance of the declaration, which is where the
    [on_proj_type] invariant places [pdecl.(proj_type)];
    [projection_context] is its instantiation at a concrete [u]. *)

Definition projection_context_gen (ind : inductive) (mdecl : mutual_inductive_body)
    (idecl : one_inductive_body) : context :=
  let u := Instance.of_level_instance (abstract_instance mdecl.(ind_universes)) in
  smash_context [] mdecl.(ind_params) ,,
  vass {| binder_name := nNamed idecl.(ind_name);
          binder_relevance := idecl.(ind_relevance) |}
       (mkApps (tInd ind u) (to_extended_list (smash_context [] mdecl.(ind_params)))).

Definition projection_context (ind : inductive) (mdecl : mutual_inductive_body)
    (idecl : one_inductive_body) (u : Instance.t) : context :=
  smash_context [] mdecl.(ind_params)@[u] ,,
  vass {| binder_name := nNamed idecl.(ind_name);
          binder_relevance := idecl.(ind_relevance) |}
       (mkApps (tInd ind u) (to_extended_list (smash_context [] mdecl.(ind_params)@[u]))).

(** [subst_instance] on a context is a plain map, so it commutes with [,,]. *)
Lemma subst_instance_snoc_vass u (G : context) na T :
  (G ,, vass na T)@[u] = G@[u] ,, vass na T@[u].
Proof. reflexivity. Qed.

Section ValidityProj.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** ** The two assumed ingredients.

    Both are statements of [PCUICInductives.v], which is not in this build. *)

(** [PCUICInductives.declared_projection_type].  The stored projection type is
    a type in the abstract instance, in the context of the smashed parameters
    extended by the record value.  Upstream proves it by
    [declared_projections], an [Alli] induction over [ind_projs] that rebuilds
    the argument context of the single constructor one projection at a time;
    every step there goes through [PCUICSpine.v]. *)
Context (hProjType :
  forall (p : projection) mdecl idecl cdecl pdecl,
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    isType (Σ.1, ind_universes mdecl)
      (projection_context_gen p.(proj_ind) mdecl idecl) pdecl.(proj_type)).

(** [PCUICInductives.isType_mkApps_Ind_inv] composed with
    [PCUICInductives.projection_subslet].  A term at an applied record type
    whose argument list has exactly the parameters supplies, together with
    those arguments, a substitution for [projection_context], and the instance
    it is typed at is consistent.  Upstream's route is the arity spine of the
    inductive's type, hence [PCUICArities.v] and [PCUICSpine.v]. *)
Context (hProjSubslet :
  forall Γ (p : projection) mdecl idecl cdecl pdecl u c args,
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    Σ ;;; Γ |- c : mkApps (tInd p.(proj_ind) u) args ->
    #|args| = ind_npars mdecl ->
    consistent_instance_ext Σ (ind_universes mdecl) u
    × subslet Σ Γ (c :: List.rev args) (projection_context p.(proj_ind) mdecl idecl u)).

(** ** Layer 3, proved. *)

(** Instantiating the abstract instance of the declaration turns
    [projection_context_gen] into [projection_context]: the only occurrence of
    the abstract instance is the head of the record type, and
    [subst_instance_id_mdecl] says a consistent [u] sends it to [u]. *)
Lemma subst_instance_projection_context_gen {ind mdecl idecl u} :
  consistent_instance_ext Σ (ind_universes mdecl) u ->
  (projection_context_gen ind mdecl idecl)@[u] = projection_context ind mdecl idecl u.
Proof.
  intros cu.
  rewrite /projection_context_gen /projection_context.
  rewrite subst_instance_snoc_vass.
  f_equal.
  - now rewrite (subst_instance_smash u mdecl.(ind_params) []).
  - f_equal.
    rewrite subst_instance_mkApps.
    cbn [subst_instance subst_instance_constr].
    (* [subst_instance_id_mdecl] is stated with the class projection, which the
       [cbn] above has already unfolded, so it is folded back by hand. *)
    assert (huid : subst_instance_instance u
              (Instance.of_level_instance (abstract_instance (ind_universes mdecl))) = u)
      by exact (subst_instance_id_mdecl Σ u mdecl cu).
    rewrite huid.
    f_equal.
    rewrite subst_instance_to_extended_list.
    now rewrite (subst_instance_smash u mdecl.(ind_params) []).
Qed.

(** The declaration a projection is read off is in the environment, in the form
    [typing_subst_instance_decl] wants. *)
Lemma declared_projection_lookup {p mdecl idecl cdecl pdecl} :
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  lookup_env Σ.1 (inductive_mind p.(proj_ind)) = Some (InductiveDecl mdecl).
Proof.
  intros isdecl.
  pose proof (declared_projection_to_gen (wfΣ := wfΣ) isdecl) as isdecl'.
  exact (proj1 (proj1 (proj1 isdecl'))).
Qed.

Lemma validity_Proj {Γ p c u mdecl idecl cdecl pdecl args} :
  wf_local Σ Γ ->
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  Σ ;;; Γ |- c : mkApps (tInd p.(proj_ind) u) args ->
  #|args| = ind_npars mdecl ->
  isType Σ Γ (subst0 (c :: List.rev args) pdecl.(proj_type)@[u]).
Proof.
  intros wfΓ isdecl hc hlen.
  destruct (hProjSubslet Γ p mdecl idecl cdecl pdecl u c args isdecl hc hlen)
    as [cu subs].
  (* 1: the stored type is a type at the abstract instance *)
  destruct (hProjType p mdecl idecl cdecl pdecl isdecl) as (_ & s & hs & _).
  cbn in hs.
  (* 3a: instantiate the universes of the declaration *)
  eapply (typing_subst_instance_decl Σ _ _ _ (inductive_mind p.(proj_ind))
            (InductiveDecl mdecl) u) in hs; tea.
  2: exact (declared_projection_lookup isdecl).
  rewrite (subst_instance_projection_context_gen cu) in hs.
  (* 3b: weaken to Γ *)
  eapply (weaken_ctx Γ) in hs; tea.
  (* 3c: substitute the scrutinee and the parameters *)
  eapply isType_subst; [exact subs|].
  now eapply has_sort_isType.
Qed.

End ValidityProj.
