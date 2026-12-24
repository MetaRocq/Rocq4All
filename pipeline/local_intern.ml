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

let create_probed ~hash ~same ~outside =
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
  let intern node =
    if not !active then outside node else (
      if 3 * !used >= 2 * Array.length !slots then grow ();
      let capacity = Array.length !slots in
      search node (first (hash node) (capacity-1)) (capacity-1) ())

  in
  (* The builder allocates only the completed application. It must not
     call the interner or run a transformation while a slot is reserved. *)
  let probe h matches build =
    if not !active then outside (build ()) else (
      if 3 * !used >= 2 * Array.length !slots then grow ();
      let mask = Array.length !slots - 1 in
      Ln_replay_policy.AppSpine.probe get next matches build
        (fun i x -> insert i x ()) (first h mask) mask)
  in intern, probe

let create ~hash ~same ~outside = fst (create_probed ~hash ~same ~outside)

(* Give each new representative a number in the insertion path itself.
   The numbers live beside the slots: the serialized term representation,
   structural equality and all syntax summaries are independent of them.
   A number is meaningful only in the interner that issued it. *)
(* Inline IDs need 23 summary bits plus a positive counter. Never use
   serialized IDs as evidence of equality. On 64-bit platforms, prefer inline IDs
   over the separate numbering table when both are enabled. *)
let inline_ids = enabled && Sys.word_size = 64 &&
  Sys.getenv_opt "ROCQ4ALL_INLINE_IDS" <> Some "0"
let numbered = enabled && not inline_ids && Sys.getenv_opt "ROCQ4ALL_INTERN_IDS" <> Some "0"

let numbered_table ~limit ~hash ~same ~outside =
  let initial = Array.make 1024 None and original = Array.make 1024 0 in
  let slots = ref initial and numbers = ref original in
  let used = ref 0 and fresh = ref 0 in
  (* Do not recycle IDs, even on eviction or exceptional scope exit.
     Once the counter is exhausted, callers use their physical keys. *)
  let clear () =
    if !used > 0 then (
      Array.fill initial 0 (Array.length initial) None;
      slots := initial; numbers := original; used := 0)
  in
  resets := clear :: !resets;
  let grow () =
    let size = 2 * Array.length !slots in
    if size > limit then clear () else (
      let table = Array.make size None and ids = Array.make size 0 in
      let mask = size - 1 in
      let rec put entry id i =
        if table.(i) == None then (table.(i) <- entry; ids.(i) <- id)
        else put entry id ((i + 1) land mask)
      in
      Array.iteri (fun i -> function
        | None -> ()
        | Some x as entry -> put entry (!numbers).(i) (first (hash x) mask)) !slots;
      slots := table; numbers := ids)
  in
  let get i = (!slots).(i) in
  let next i = (i + 1) land (Array.length !slots - 1) in
  let locate = Recent_intern.Numbered.locate same get next in
  let rec position x =
    let mask = Array.length !slots - 1 in
    match locate x (first (hash x) mask) mask with
    | None -> -1
    | Some i when get i == None && 3 * !used >= 2 * Array.length !slots ->
        (* Evict only for an insertion, never while reading a live ID. *)
        grow (); position x
    | Some i ->
        if get i == None then (
          let id = !fresh in
          if id = max_int then (!numbers).(i) <- -1
          else (incr fresh; (!numbers).(i) <- id);
          (!slots).(i) <- Some x;
          incr used);
        i
  in
  let intern x =
    if not !active then outside x else
    let i = position x in
    if i < 0 then x else match get i with Some node -> node | None -> x
  in
  let id x =
    if not !active then -1 else
    (* A deserialized root can enter the arena here without any rewrite
       of the imported DAG. Its children still require exact matches. *)
    let i = position x in if i < 0 then -1 else (!numbers).(i)
  in
  intern, id

let create_with_ids ~hash ~same ~outside =
  if numbered then numbered_table ~limit:2097152 ~hash ~same ~outside
  else create ~hash ~same ~outside, (fun _ -> -1)


let create_for_syntax ~hash ~same ~outside =
  if numbered then
    let intern, id = numbered_table ~limit:2097152 ~hash ~same ~outside in
    intern, id, (fun _ _ build -> intern (build ()))
  else
    let intern, probe = create_probed ~hash ~same ~outside in
    intern, (fun _ -> -1), probe
