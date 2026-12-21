(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.SyntacticPositivity Require Import PCUICEliminatorsSpecification.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
Import PCUICEnvironment.

(** Generate a Template eliminator type or body for a mutual component, universe instance and target sort. *)
Definition template_eliminator_generator :=
  Ast.Env.mutual_inductive_body -> inductive -> Instance.t -> sort -> option Ast.term.

(** For a well-formed declared block, Template generation returns the erased PCUIC result, including failure on an unavailable component. *)
Definition TemplateEliminatorCoincideSpecification {cf : checker_flags} {gc : GuardChecker}
    (pc : PositivityCriterion) (generate : pcuic_eliminator_generator)
    (generate_template : template_eliminator_generator) : Type :=
  let _ : PositivityCriterion := pc in
    forall (Σ : global_env_ext) mib ind u s,
    (* environment *)
    wf Σ ->
    declared_minductive Σ ind.(inductive_mind) mib ->
    (* inductive *)
    All (fun component => component.(ind_kelim) <> None) mib.(ind_bodies) ->
    (* universe instance *)
    subst_instance u (abstract_ind_instance mib) = u ->
    ∑ template_mib,
        (PCUICToTemplate.trans_minductive_body ind.(inductive_mind) mib = Some template_mib)
      × (generate_template template_mib ind u s =
          option_map PCUICToTemplate.trans (generate mib ind u s)).
