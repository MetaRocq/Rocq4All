(* Distributed under the terms of the MIT license. *)
(* The enclosing declaration owns a strong table, as in fast_constant.ml.
   Drop all references on both success and failure. Outside replay the
   existing weak interner still shares nodes across translation roots. *)
let enabled = Sys.getenv_opt "ROCQ4ALL_LOCAL_INTERN" <> Some "0"
let active = ref false
let resets = ref []
let with_scope run =
  if not enabled || !active then run () else (
    active := true;
    Fun.protect ~finally:(fun () ->
      active := false;
      Stdlib.List.iter (fun clear -> clear ()) !resets) run)

let multiplier = Int64.to_int 0x1e3779b97f4a7c15L
let first hash mask =
  let mixed = hash * multiplier in
  (mixed lxor (mixed lsr 31)) land mask

let create ~hash ~same ~outside =
  let initial = Array.make 1024 None in
  let slots = ref initial and used = ref 0 in
  let clear () =
    if !used > 0 then (
      Array.fill initial 0 (Array.length initial) None;
      slots := initial;
      used := 0)
  in
  resets := clear :: !resets;
  let grow () =
    let capacity = 2 * Array.length !slots in
    (* Bound retention even for exceptionally large declarations. *)
    if capacity > 2097152 then clear () else (
      let table = Array.make capacity None and mask = capacity - 1 in
      let rec put entry i =
        if table.(i) == None then table.(i) <- entry
        else put entry ((i+1) land mask)
      in
      Array.iter (function None -> () | Some x as entry ->
        put entry (first (hash x) mask)) !slots;
      slots := table)
  in
  let get i = (!slots).(i) in
  let insert i x () =
    (!slots).(i) <- Some x;
    incr used;
    x
  in
  let next i = (i+1) land (Array.length !slots - 1) in
  let search = Recent_intern.local_search same get insert next in
  fun node ->
    if not !active then outside node else (
      if 3 * !used >= 2 * Array.length !slots then grow ();
      let capacity = Array.length !slots in
      search node (first (hash node) (capacity-1)) (capacity-1) ())
