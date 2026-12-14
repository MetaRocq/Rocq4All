(* Distributed under the terms of the MIT license. *)
(** Mutual-inductive checking with container-nested positivity. Type, sort,
    universe and projection checks are shared with the direct checker. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes UniversesDec.
From MetaRocq.SafeChecker Require Import TemplateDirectInductiveCheck TemplateStagedEnvironment
 TemplateStagedBlockConstructors TemplateDirectConstructorCheck TemplateNestedPositivity
 TemplateDirectDeclarationCheck TemplateDirectConversionModel TemplateDirectCheck
 TemplateDirectArityCheck TemplateDirectEnvCheck TemplateNestedPositivityTypedExhaustive.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplateVariance.
From Partial Require Import Util Partial PFix.

(** A positivity policy receives the completed block, including its final
    constructors and metadata, and the already checked environment prefix. *)
Definition nested_positivity_check :=
  Ast.Env.global_declarations -> nested_positivity_environment -> kername ->
  Ast.Env.mutual_inductive_body -> partial bool.

Definition template_nested_positivity_check : nested_positivity_check :=
  template_nested_typed_positive_block.

Definition nested_inductive_body ds prefix_constraints levels constraints valid_sort guard kn signature i body raw :=
 direct_bind (staged_block_constructors ds levels constraints prefix_constraints.(nested_retroknowledge) valid_sort guard kn
   #|signature.(signature_bodies)| i (Instance.of_level_instance (abstract_instance signature.(signature_universes)))
   signature.(signature_params) body.(signature_indices) raw.(Ast.Env.ind_ctors))
   (fun datas => direct_finish_constructor_metadata constraints kn signature i body
     raw datas true).

Fixpoint nested_inductive_bodies ds prefix_constraints levels constraints valid_sort guard kn signature i bodies raws :=
 match bodies,raws with
 | [],[] => p_ret (Some [])
 | body::bodies,raw::raws =>
   direct_bind (nested_inductive_body ds prefix_constraints levels constraints valid_sort guard kn signature i body raw)
     (fun checked => direct_bind (nested_inductive_bodies ds prefix_constraints levels constraints valid_sort guard kn signature (S i) bodies raws)
       (fun tail=>p_ret(Some(checked::tail))))
 | _,_ => p_ret None
 end.

(** Share the prepared universe model across all bodies. *)
Definition nested_prepared_inductive_body ds prefix_constraints levels prepared valid_sort guard kn signature i body raw :=
 direct_bind (staged_prepared_block_constructors ds levels prepared prefix_constraints.(nested_retroknowledge) valid_sort guard kn
   #|signature.(signature_bodies)| i (Instance.of_level_instance (abstract_instance signature.(signature_universes)))
   signature.(signature_params) body.(signature_indices) raw.(Ast.Env.ind_ctors))
   (fun datas => direct_prepared_finish_constructor_metadata kn signature prepared i body
     raw datas true).

Fixpoint nested_prepared_inductive_bodies ds prefix_constraints levels prepared valid_sort guard kn signature i bodies raws :=
 match bodies,raws with
 | [],[] => p_ret (Some [])
 | body::bodies,raw::raws =>
   direct_bind (nested_prepared_inductive_body ds prefix_constraints levels prepared valid_sort guard kn signature i body raw)
     (fun checked => direct_bind (nested_prepared_inductive_bodies ds prefix_constraints levels prepared valid_sort guard kn signature (S i) bodies raws)
       (fun tail=>p_ret(Some(checked::tail))))
 | _,_ => p_ret None
 end.

Lemma nested_prepared_inductive_bodies_prepare ds prefix_constraints levels constraints valid_sort guard kn signature i bodies raws :
 nested_prepared_inductive_bodies ds prefix_constraints levels (prepare_universes constraints) valid_sort guard kn signature i bodies raws =
 nested_inductive_bodies ds prefix_constraints levels constraints valid_sort guard kn signature i bodies raws.
Proof.
 induction bodies as [|body bodies ih] in i, raws |- *; destruct raws as [|raw raws];
   cbn [nested_prepared_inductive_bodies nested_inductive_bodies]; try reflexivity.
 rewrite ih. reflexivity.
Qed.

Definition nested_inductive (sprop : bool) (guard : direct_staged_guard) (positivity : nested_positivity_check)
    (env : Ast.Env.global_env_ext) kn (raw : Ast.Env.mutual_inductive_body) :
    partial (option Ast.Env.mutual_inductive_body) :=
  let declarations := env.1.(Ast.Env.declarations) in
  let univs := env.1.(Ast.Env.universes) in
  let udecl := raw.(Ast.Env.ind_universes) in
  let levels := direct_ext_levels univs udecl in
  let constraints := direct_ext_constraints univs udecl in
  let valid_sort := direct_sortb sprop levels in
  let prepared := prepare_universes constraints in
  let prefix := stage_completed declarations in
  let guarded := guard univs udecl env.1.(Ast.Env.retroknowledge) in
  direct_bind (direct_prepared_arities_worker declarations univs prepared env.1.(Ast.Env.retroknowledge) valid_sort (guarded prefix) kn raw)
    (fun signature =>
      let pending := stage_arities declarations kn signature in
      direct_bind (nested_prepared_inductive_bodies pending {| nested_global_constraints := univs.2; nested_retroknowledge := env.1.(Ast.Env.retroknowledge) |} levels prepared valid_sort (guarded pending)
        kn signature 0 signature.(signature_bodies) raw.(Ast.Env.ind_bodies))
        (fun bodies =>
          let completed := direct_finished_block signature bodies in
          if template_variance_okb completed then
            p_bind (positivity declarations
              {| nested_global_constraints := univs.2;
                 nested_retroknowledge := env.1.(Ast.Env.retroknowledge) |}
              kn completed)
              (fun positive => p_ret (if positive then Some completed else None))
          else p_ret None)).
