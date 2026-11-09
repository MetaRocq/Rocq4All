(* Distributed under the terms of the MIT license. *)
(** Mutual-inductive checking with container-nested positivity. Type, sort,
    universe and projection checks are shared with the direct checker. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.SafeChecker Require Import TemplateDirectInductiveCheck TemplateStagedEnvironment
 TemplateStagedBlockConstructors TemplateDirectConstructorCheck TemplateNestedPositivity
 TemplateDirectDeclarationCheck TemplateDirectConversionModel TemplateDirectCheck
 TemplateDirectArityCheck TemplateDirectEnvCheck TemplateNestedPositivityTypedExhaustive
 TemplateFenv TemplateStagedFenv.
From Partial Require Import Util Partial PFix.

Definition nested_finish_constructor_checks ds prefix_constraints constraints kn signature rawmd i body raw datas :=
 p_bind (nested_typed_exhaustive_check_constructors (staged_completed_view ds) prefix_constraints kn rawmd
   (map (direct_signature_realargs signature.(signature_params)) signature.(signature_bodies)) i
   (map direct_constructor_checked datas))
   (direct_finish_constructor_metadata ds constraints kn signature i body raw datas).

(** The constructor types are checked through the signature backend
    [signatures] and conversions run on the staged model [smodel] (the checker
    passes the indexed ones, [se_direct_signatures] and [se_split_model]). *)
Definition nested_inductive_body ds (smodel : staged_conversion_model ds) (signatures : direct_signature_backend (staged_completed_view ds)) prefix_constraints levels constraints valid_sort guard kn signature rawmd i body raw :=
 direct_bind (staged_prepared_block_constructors_with ds smodel signatures levels (UniversesDec.prepare_universes constraints) prefix_constraints.(nested_retroknowledge) valid_sort guard kn
   #|signature.(signature_bodies)| i (Instance.of_level_instance (abstract_instance signature.(signature_universes)))
   signature.(signature_params) body.(signature_indices) raw.(Ast.Env.ind_ctors))
   (nested_finish_constructor_checks ds prefix_constraints constraints kn signature rawmd i body raw).
Fixpoint nested_inductive_bodies ds (smodel : staged_conversion_model ds) (signatures : direct_signature_backend (staged_completed_view ds)) prefix_constraints levels constraints valid_sort guard kn signature rawmd i bodies raws :=
 match bodies,raws with
 | [],[] => p_ret (Some [])
 | body::bodies,raw::raws =>
   direct_bind (nested_inductive_body ds smodel signatures prefix_constraints levels constraints valid_sort guard kn signature rawmd i body raw)
     (fun checked => direct_bind (nested_inductive_bodies ds smodel signatures prefix_constraints levels constraints valid_sort guard kn signature rawmd (S i) bodies raws)
       (fun tail=>p_ret(Some(checked::tail))))
 | _,_ => p_ret None
 end.

Definition nested_inductive (sprop : bool) (guard : direct_sfenv_guard)
    (fe : fenv) (env : Ast.Env.global_env_ext) kn (raw : Ast.Env.mutual_inductive_body) :
    partial (option Ast.Env.mutual_inductive_body) :=
  let declarations := env.1.(Ast.Env.declarations) in
  let univs := env.1.(Ast.Env.universes) in
  let udecl := raw.(Ast.Env.ind_universes) in
  let levels := direct_ext_levels univs udecl in
  let constraints := direct_ext_constraints univs udecl in
  let valid_sort := direct_sortb sprop levels in
  let prefix := se_of fe in
  let guarded := guard univs udecl env.1.(Ast.Env.retroknowledge) in
  direct_bind (direct_arities_worker declarations univs env.1.(Ast.Env.retroknowledge) valid_sort (guarded prefix) kn raw)
    (fun signature =>
      let pending := se_push fe kn signature in
      direct_bind (nested_inductive_bodies (se_list pending) (se_split_model pending) (se_direct_signatures pending) {| nested_global_constraints := univs.2; nested_retroknowledge := env.1.(Ast.Env.retroknowledge) |} levels constraints valid_sort (guarded pending)
        kn signature raw 0 signature.(signature_bodies) raw.(Ast.Env.ind_bodies))
        (fun bodies => p_ret (Some (direct_finished_block signature bodies)))).
