(* RESULTS-load: stage timers for the instrumented harness
   (build_instr_harness.sh).  Measurement only.  Timers nest: an inner stage's
   time is also inside its outer stage's.  Printed at exit, per load, when
   the harness ran `profload ROW SIDE N` (N from argv). *)
let now () = Unix.gettimeofday ()
let tbl : (string, float ref * int ref) Hashtbl.t = Hashtbl.create 16
let order = ref []
let slot k = match Hashtbl.find_opt tbl k with
  | Some s -> s
  | None -> let s = (ref 0., ref 0) in Hashtbl.add tbl k s; order := k :: !order; s
let on = Array.length Sys.argv > 1 && Sys.argv.(1) = "profload"
let t k f = if not on then f () else let (a, n) = slot k in let t0 = now () in let r = f () in a := !a +. (now () -. t0); incr n; r
let cnt k = if on then let (_, n) = slot k in incr n
let words = ref 0.
let () = at_exit (fun () -> if on then
  let n = match Sys.argv with [| _; "profload"; _; _; n |] -> float_of_string n | _ -> 1. in
  List.iter (fun k -> let (a, c) = Hashtbl.find tbl k in
    Printf.printf "LPH\t%s\t%.4f ms/load\t%.1f calls/load\n" k (!a *. 1e3 /. n) (float !c /. n)) (List.rev !order))

(* E-sizing (mode eslot): per-slot translation cost in closure order (slot i
   = gidx i+1), the set of slots forced during the run, the atoms referenced
   by each slot's code. *)
let on_e = Array.length Sys.argv > 1 && Sys.argv.(1) = "eslot"
let slot_cost : float array ref = ref [||]
let slot_refs : int array ref = ref [||]
let nslots = ref 0
let forced : (int, unit) Hashtbl.t = Hashtbl.create 64
let reset_slots () = slot_cost := Array.make 16 0.; slot_refs := Array.make 16 0; nslots := 0; Hashtbl.reset forced
let push a x = if !nslots >= Array.length !a then begin let b = Array.make (2 * Array.length !a + 1) x in Array.blit !a 0 b 0 (Array.length !a); a := b end; (!a).(!nslots) <- x
let slot_time f = if not on_e then f () else begin
  let t0 = now () in let r = f () in let dt = now () -. t0 in
  push slot_cost dt; let refs = (match Obj.magic r with None -> 0 | Some c -> Stdlib.List.length (IL.atoms_of c)) in
  push slot_refs refs; incr nslots; r end
let rec pos_to_int (x : Obj.t) = if Obj.is_int x then (let v : int = Obj.obj x in if v = 0 then 1 else v)
  else if Obj.tag x = 0 then 2 * pos_to_int (Obj.field x 0) + 1 else 2 * pos_to_int (Obj.field x 0)
let mark g = if on_e then Hashtbl.replace forced (pos_to_int (Obj.repr g)) ()
