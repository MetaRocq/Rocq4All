open BasicAst
open Byte
open Datatypes
open Kernames
open PCUICAst
open PCUICToTemplate
open Universes0
open Bytestring

val component_name : aname

val component_bool : inductive

val component_indexed : inductive

val component_B : term

val component_false : term

val component_true : term

val component_bool_ctor : ident -> PCUICEnvironment.constructor_body

val component_block :
  PE.one_inductive_body -> PCUICEnvironment.mutual_inductive_body

val component_param : inductive

val component_P : term -> term

val component_param_ctor : ident -> PCUICEnvironment.constructor_body

val component_param_block : PCUICEnvironment.mutual_inductive_body

val component_env : PCUICEnvironment.global_env_ext

val component_branch : term -> term branch

val component_function_type : term

val component_recursive_def : term -> term -> (Sort.t, term) def

val component_fix_def : term -> (Sort.t, term) def

val component_fix_block : term -> (Sort.t, term) def list

val component_fix_apply : (Sort.t, term) mfixpoint -> term -> term

val component_observed : inductive

val component_O : term

val component_observed_block : PCUICEnvironment.mutual_inductive_body

val component_observed_env : PCUICEnvironment.global_env_ext

val component_observed_cofix : term -> (Sort.t, term) def list

val component_observe : term -> term

val component_irrelevant_name : aname

val component_sunit : inductive

val component_U : term

val component_byproof : inductive

val component_singleton_env : PCUICEnvironment.global_env_ext

val component_singleton_case : term -> term -> term

val component_singleton_context : (Sort.t, term) context_decl list
