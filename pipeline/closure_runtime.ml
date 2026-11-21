(* Distributed under the terms of the MIT license. *)
(* Selected once by the CLI before any declaration is checked. *)
let requested = ref false
let enable () = requested := true
let enabled () = !requested
