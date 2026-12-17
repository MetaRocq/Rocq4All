open BasicAst
open BenchProblems
open Byte
open Datatypes
open Kernames
open PCUICAst
open PCUICComponentRefutationTests
open PCUICNormalizationTests
open PCUICToTemplate
open Universes0
open Bytestring

val benchmark_other_name : aname

val benchmark_function_type : int -> term

val benchmark_applications : int -> aname -> term -> term

val benchmark_products : int -> term -> term

val benchmark_guarded_fix : int -> term

val benchmark_tail : int -> term -> term

val benchmark_beta : int -> term

val decls : PCUICEnvironment.global_env_ext -> E.global_declarations

val family_problem :
  PCUICEnvironment.global_env_ext -> PE.context -> P.term -> Sort.t -> P.term
  -> P.term -> bool -> problem

val applications : int -> problem

val product_refutation : int -> problem

val guarded_fix : int -> problem

val cofix_observations : int -> problem

val beta_chain : int -> problem

val family_rows : (String.t * problem) list
