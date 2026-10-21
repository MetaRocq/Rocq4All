open BasicAst
open Datatypes
open IL
open ListDef

(** val dsubst : il list -> int -> il -> il **)

let dsubst es k t =
  isubst es k (strip t)

(** val dctx : (aname * il option) list -> (aname * il option) list **)

let dctx ctx =
  map (fun d -> ((fst d), (option_map strip (snd d)))) ctx

(** val dbrs :
    il list -> ((aname * il option) list * il) list -> ((aname * il option)
    list * il) list **)

let dbrs es brs =
  map (fun br -> ((dctx (fst br)), (dsubst es (length (fst br)) (snd br))))
    brs

(** val switch_term :
    il list -> cinfo -> il list -> il -> il -> ((aname * il option)
    list * il) list -> il **)

let switch_term es ci pars pr tv brs =
  Icase (ci, (map (dsubst es 0) pars), (dsubst es (length ci.ci_pnames) pr),
    tv, (dbrs es brs))
