open BasicAst
open Kernames
open Universes0

type 'value vhead =
| HSort of Sort.t
| HProd of aname * 'value * 'value
| HLambda of aname * 'value * 'value
| HInd of inductive * Instance.t
| HConstruct of inductive * int * Instance.t
| HLevel of int
| HConst of kername * Instance.t
| HFix of (((aname * 'value) * int) * 'value) list * int
| HCoFix of (((aname * 'value) * int) * 'value) list * int
| HCase of case_info * Instance.t * 'value list * 'value list option * 
   'value * 'value * (aname list * 'value) list
| HProjCoFix of projection * 'value

type 'value vframe =
| FApp of 'value list
| FCase of case_info * Instance.t * 'value list * 'value list option * 
   'value * (aname list * 'value) list
| FProj of projection
| FFix of 'value
