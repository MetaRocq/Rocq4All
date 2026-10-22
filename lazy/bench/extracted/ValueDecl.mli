open Ast0
open Datatypes
open GIdx
open IL
open ILLazyMachine
open ILRed
open Kernames
open LazyFront
open List0
open ValueDeclCache
open ValueInject
open ValueInstance
open ValueSpec
open ValueView

val hnum : hdl -> int

val vhandle : vprog -> tvalue -> hdl option

val dsusp : vprog -> il -> tvalue

val dentry_of : vprog -> hdl -> dentry

val dc_use : vprog -> dcode -> int -> tvalue list -> tvalue option

val vlookup : vprog -> kername -> Env.global_decl option

val vdecl_of : vprog -> tvalue -> (int * Env.global_decl) option

val vtele : vprog -> tvalue dref -> Env.context option

val dcodes_at : (Env.context * dcode list) option -> int -> dcode option

val vdcode : vprog -> tvalue dref -> int -> dcode option

val vdinject :
  vprog -> tvalue dref -> int -> int -> tvalue list -> tvalue option
