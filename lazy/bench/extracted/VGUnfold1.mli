open IL
open ILLazyMachine
open ILMachine
open LazyFront
open LazyReadback
open List0
open VGInstance
open VGWhnf
open ValueUnfold
open ValueWhnf

val vunf : int -> vprog -> tvalue -> tvalue option

val tlam : tvalue -> bool

val vdef : tvalue -> bool

val vdef_atom : tatom -> bool

val vspine_ok : tvalue -> bool

val vexit_ok : vprog -> tvalue -> bool

val vul : int -> int -> vprog -> tvalue -> tvalue option

val vunfold1 : int -> vprog -> tvalue -> tvalue option option
