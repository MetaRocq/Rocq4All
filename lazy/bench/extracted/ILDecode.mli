open BasicAst
open Datatypes
open IL
open ListDef

val dsubst : il list -> int -> il -> il

val dctx : (aname * il option) list -> (aname * il option) list

val dbrs :
  il list -> ((aname * il option) list * il) list -> ((aname * il option)
  list * il) list

val switch_term :
  il list -> cinfo -> il list -> il -> il -> ((aname * il option) list * il)
  list -> il
