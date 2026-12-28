(* Distributed under the terms of the MIT license. *)

(** Check a Template inductive declaration with a supplied positivity check. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.Common Require Import BasicAst Universes UniversesDec.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateDirectInductive TemplateStaged
  TemplateDirectConstructorCheck TemplateDirectDeclarationCheck TemplateDirectConversionModel
  TemplateDirectCheck TemplateDirectArityCheck TemplateDirectEnvCheck
  TemplateRecursiveInstances TemplateConversion TemplatePositivitySpecification.
From Partial Require Import Util Partial.

(** Check one component’s constructors and compute its constructor and projection
    metadata in the environment containing the block’s arities. *)
Definition check_inductive_body ds prefix_constraints levels constraints
    valid_sort guard kn signature i body raw :=
  direct_bind (staged_block_constructors_with_cumulativity prefix_constraints.(positivity_use_cumulativity) ds levels constraints
      prefix_constraints.(positivity_retroknowledge) valid_sort guard kn
      #|signature.(signature_bodies)| i
      (Instance.of_level_instance (abstract_instance signature.(signature_universes)))
      signature.(signature_params) body.(signature_indices) raw.(Ast.Env.ind_ctors))
    (fun datas => direct_finish_constructor_metadata constraints kn signature i body
      (direct_staged_projection_metadata ds (direct_instanceb levels constraints)
        kn signature i body raw datas) datas true).

(** Check each component against its arity signature in declaration order. *)
Fixpoint check_inductive_bodies ds prefix_constraints levels constraints
    valid_sort guard kn signature i bodies raws :=
  match bodies, raws with
  | [], [] => p_ret (Some [])
  | body :: bodies, raw :: raws =>
    direct_bind (check_inductive_body ds prefix_constraints levels constraints
      valid_sort guard kn signature i body raw)
      (fun checked =>
        direct_bind (check_inductive_bodies ds prefix_constraints levels constraints
          valid_sort guard kn signature (S i) bodies raws)
          (fun tail => p_ret (Some (checked :: tail))))
  | _, _ => p_ret None
  end.

(** Share the prepared universe model across all bodies. *)
Definition check_prepared_inductive_body ds prefix_constraints levels prepared
    valid_sort guard kn signature i body raw :=
  direct_bind (staged_prepared_block_constructors_with_cumulativity prefix_constraints.(positivity_use_cumulativity) ds levels prepared
      prefix_constraints.(positivity_retroknowledge) valid_sort guard kn
      #|signature.(signature_bodies)| i
      (Instance.of_level_instance (abstract_instance signature.(signature_universes)))
      signature.(signature_params) body.(signature_indices) raw.(Ast.Env.ind_ctors))
    (fun datas => direct_prepared_finish_constructor_metadata kn signature prepared i body
      (direct_staged_projection_metadata ds (direct_prepared_instanceb levels prepared)
        kn signature i body raw datas) datas true).

(** Check the components using the same prepared universe constraints. *)
Fixpoint check_prepared_inductive_bodies ds prefix_constraints levels prepared
    valid_sort guard kn signature i bodies raws :=
  match bodies, raws with
  | [], [] => p_ret (Some [])
  | body :: bodies, raw :: raws =>
    direct_bind (check_prepared_inductive_body ds prefix_constraints levels prepared
      valid_sort guard kn signature i body raw)
      (fun checked =>
        direct_bind (check_prepared_inductive_bodies ds prefix_constraints levels prepared
          valid_sort guard kn signature (S i) bodies raws)
          (fun tail => p_ret (Some (checked :: tail))))
  | _, _ => p_ret None
  end.

(** Preparing the universe constraints once gives the same computation. *)
Lemma check_prepared_inductive_bodies_prepare ds prefix_constraints levels
    constraints valid_sort guard kn signature i bodies raws :
  check_prepared_inductive_bodies ds prefix_constraints levels
    (prepare_universes constraints) valid_sort guard kn signature i bodies raws =
  check_inductive_bodies ds prefix_constraints levels constraints
    valid_sort guard kn signature i bodies raws.
Proof.
  induction bodies as [|body bodies ih] in i, raws |- *;
    destruct raws as [|raw raws];
    cbn [check_prepared_inductive_bodies check_inductive_bodies]; try reflexivity.
  rewrite ih. reflexivity.
Qed.

(** Check the arities, then the constructors in the extended environment.
    Run positivity on the completed block once the formation checks pass. *)
Definition check_inductive_with_arities_and_flags check_arities (flags : checker_flags)
    (guard : direct_staged_guard) (positivity : template_positivity_check)
    (env : Ast.Env.global_env_ext) kn (raw : Ast.Env.mutual_inductive_body) :
    partial (option Ast.Env.mutual_inductive_body) :=
  let declarations := env.1.(Ast.Env.declarations) in
  let univs := env.1.(Ast.Env.universes) in
  let udecl := raw.(Ast.Env.ind_universes) in
  let levels := direct_ext_levels univs udecl in
  let constraints := direct_ext_constraints univs udecl in
  let valid_sort := direct_sortb (@use_sprop flags) levels in
  let prepared := prepare_universes constraints in
  let prefix := stage_completed declarations in
  let guarded := guard univs udecl env.1.(Ast.Env.retroknowledge) in
  let positivity_env :=
    {| positivity_use_cumulativity := @use_cumulativity flags;
       positivity_global_constraints := univs.2;
       positivity_retroknowledge := env.1.(Ast.Env.retroknowledge) |} in
  direct_bind (check_arities declarations univs prepared env.1.(Ast.Env.retroknowledge)
    valid_sort (guarded prefix) kn raw)
    (fun signature =>
      let pending := stage_arities declarations kn signature in
      direct_bind (check_prepared_inductive_bodies pending positivity_env
        levels prepared valid_sort (guarded pending)
        kn signature 0 signature.(signature_bodies) raw.(Ast.Env.ind_bodies))
        (fun bodies =>
          let completed := direct_finished_block signature bodies in
          if template_inductive_formation_okb kn completed then
            p_bind (positivity declarations positivity_env kn completed)
              (fun positive => p_ret (if positive then Some completed else None))
          else p_ret None)).

Definition check_inductive_with_arities check_arities sprop :=
  check_inductive_with_arities_and_flags check_arities (cumulative_checker_flags sprop).

Definition check_inductive_with_flags (flags : checker_flags) :=
  check_inductive_with_arities_and_flags
    (direct_prepared_arities_worker_with_cumulativity (@use_cumulativity flags)) flags.

(** Check the block with the standard prepared arity checker. *)
Definition check_inductive := check_inductive_with_arities direct_prepared_arities_worker.
