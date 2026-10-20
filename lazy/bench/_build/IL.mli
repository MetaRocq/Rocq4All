open BasicAst
open Datatypes
open List0
open ListDef
open Nat0

type cinfo = { ci_ind_i : int; ci_npar_i : int; ci_rel_i : relevance;
               ci_inst_i : int; ci_pnames : aname list }

type il =
| Irel of int
| Iatom of int
| Iprod of aname * il * il
| Ilam of aname * il * il
| Ilet of aname * il * il * il
| Iapp of il * il
| Ictor of int
| Icase of cinfo * il list * il * il * ((aname * il option) list * il) list
| Iproj of int * il
| Ifix of (((aname * il) * int) * il) list * int
| Ithunk of il
| Iforce of il

val fd_name : (((aname * il) * int) * il) -> aname

val fd_type : (((aname * il) * int) * il) -> il

val fd_rarg : (((aname * il) * int) * il) -> int

val fd_body : (((aname * il) * int) * il) -> il

val isubst : il list -> int -> il -> il

val iclosed : int -> il -> bool

val strip : il -> il

val mkIApps : il -> il list -> il

val spine_acc : il -> il list -> il * il list

val spine : il -> il * il list

val fvs : int -> il -> int list

val atoms_of : il -> int list

val itele_ok : int -> il -> bool

val fd_tele_ok : (((aname * il) * int) * il) -> bool

val fix_hdr_ok : (((aname * il) * int) * il) list -> int -> bool

val ifix_ok : il -> bool

val iscoped : int -> int -> il -> bool
