open BasicAst
open Byte
open Kernames
open PCUICAst
open PCUICAstUtils
open PCUICToTemplate
open Universes0
open Bytestring

val norm_name : aname

val norm_bool : inductive

val norm_pair : inductive

val norm_stream : inductive

val norm_B : term

val norm_P : term

val norm_S : term

val norm_true : term

val norm_bool_constructor : ident -> PCUICEnvironment.constructor_body

val norm_pair_constructor : PCUICEnvironment.constructor_body

val norm_stream_constructor : PCUICEnvironment.constructor_body

val norm_projection_body : PCUICEnvironment.projection_body

val norm_ind_body :
  ident -> PE.constructor_body list -> PE.projection_body list ->
  PCUICEnvironment.one_inductive_body

val norm_block :
  recursivity_kind -> PE.one_inductive_body ->
  PCUICEnvironment.mutual_inductive_body

val norm_environment : PCUICEnvironment.global_env_ext

val norm_identity : term
