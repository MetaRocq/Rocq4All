(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.SetModel Require Import SupportedSpec.
Import PCUICEnvironment.

(** * Positivity for the set model

    A well-formed inductive declaration in the model's plain fragment
    must provide a positivity certificate for each constructor telescope.
    The model uses these certificates to prove monotonicity of the
    constructor interpretation. *)

(** A positive constructor argument is block-free or has a supported
    recursive form. *)
Inductive mpos_arg (kn : kername) (mdecl : mutual_inductive_body) (Γ : context) : term -> Type :=
| mpos_closed ty : no_ind_occ kn ty -> mpos_arg kn mdecl Γ ty
| mpos_concl l ind idecl :
    #|l| = ind_realargs idecl -> All (fun t => is_true (no_ind_occ kn t)) l ->
    mdecl_at_i kn mdecl idecl ind ->
    mpos_arg kn mdecl Γ (tInd ind (abstract_ind_instance mdecl) l)
| mpos_let na s b ty ty' T :
    mpos_arg kn mdecl Γ (subst [b] 0 ty') ->
    mpos_arg kn mdecl Γ (tLetIn na s b ty ty' T)
| mpos_ass na sA sB ty ty' :
    no_ind_occ kn ty ->
    mpos_arg kn mdecl (vass na sA ty :: Γ) ty' ->
    mpos_arg kn mdecl Γ (tProd na sA sB ty ty')
(** The interpretation of a positive argument ignores an explicit universe lift. *)
| mpos_up s s' ty :
    mpos_arg kn mdecl Γ ty ->
    mpos_arg kn mdecl Γ (tUp s s' ty).

(** ** Positivity of a telescope

    The positivity of a constructor's type, read off as a telescope: every
    assumption's type is strictly positive once the [let]s before it are
    substituted, and so is the conclusion. *)

Inductive postel (kn : kername) (mdecl : mutual_inductive_body) (i : nat) :
    list context_decl -> term -> Type :=
| pt_nil (Σ : global_env_ext) Γ t :
    (forall ind u args, t = tInd ind u args -> All (fun occurrence_term => MRSquash.Box (no_block_occ kn Γ occurrence_term)) args) ->
    postel kn mdecl i [] t
| pt_ass Γ d T t : d.(decl_body) = None -> mpos_arg kn mdecl Γ d.(decl_type) ->
    postel kn mdecl i T t -> postel kn mdecl i (d :: T) t
| pt_def d b T t : d.(decl_body) = Some b -> no_ind_occ kn b ->
    postel kn mdecl i (subst_telescope [b] 0 T) (subst [b] #|T| t) -> postel kn mdecl i (d :: T) t.

(** Constructor telescope evidence used by the plain inductive model.
    The positivity checker chooses how to supply this evidence. *)
Class ModelPositivityShape {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} : Type := {
  mpsh_postel : forall (Σ : global_env) kn md i body j cd,
    wf Σ ->
    fresh_global kn Σ.(declarations) ->
    on_udecl Σ.(universes) md.(ind_universes) ->
    on_inductive (lift_typing typing) (Σ, md.(ind_universes)) kn md ->
    nth_error md.(ind_bodies) i = Some body ->
    nth_error body.(ind_ctors) j = Some cd ->
    plain_positivity kn md ->
    postel kn md i (List.rev md.(ind_params) ++ List.rev cd.(cstr_args)) (cstr_concl kn md i cd);
}.
