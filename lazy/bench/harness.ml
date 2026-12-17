(* PROTOTYPE (lazy port, WP-B2; WP-V1): the timing harness.  Not verified,
   not part of any proof.

   One process runs one row on one side:

     harness list                       the rows, one per line
     harness run ROW SIDE [REPS]        prints one result line (TSV)

   SIDE is
     old        BenchAll.run_old: the current driver, TemplateConversion.template_compare
     eold       the engine-parameterised block (TemplateConversionEngine.engine_compare)
                with the old reducer (old_engine = template_whnf), timed per call
     elazy      the same block with the lazy engine, its three stages timed apart
                (LazyEngine.reduce_front / reduce_run / reduce_readback)
     elazy0     the same block with BenchAll.lazy_engine, no instrumentation
                (the cost of the timers)
     elazysplit elazy, and after each call the front end's parts recomputed
                and timed apart: the goal's leaves, the delta closure, the
                goal's translation (columns 17-19; the rest of the front end
                is the tables, the environment's codes and the checks)
     elazyskip  elazy behind BenchAll.skip_engine (a term of weak-head normal
                shape is answered without calling the engine; a prototype knob)
     evalue     WP-V1: lv-V4's verified value driver block (the functor
                ValueDriverSound applied, BenchV4Inst) on WP-V1's engine (ValueEngine), lazy delta (the
                kernel's), its two stages timed apart: the load (column
                "front": environment + goals translated once) and the
                comparison (column "run"); calls = 1 if loaded
     evalue-eager  the same block, engine in eager-delta mode
     evalue-on  the same block, lazy engine whose unfold1 is the delta-on full
                weak head (prototype extension LazyOnValueOps)
     evalue0 / evalue-eager0  BenchAll.run_v4 itself, no instrumentation
     vlazy / veager  WP-V7: the verified block as extracted for the checker
                (ValueDriverLazy.BL / ValueDriverEager.BE on the proved engines'
                operations), split timing as evalue; vlazy0 / veager0 uninstrumented
     evproto / evproto-eager  WP-V1's own prototype driver
                (ValueDriver.value_compare): V4's block plus the prototype
                extensions (fast test, case/proj/fix frames, driver heads)

   All four call the same extracted code for the driver; eold/elazy/elazy0
   differ only in the engine closure passed to engine_compare.

   Per run: Gc.full_major before, wall time (Unix.gettimeofday), the bytes
   allocated (Gc.allocated_bytes).  One untimed warm-up run, then REPS
   (default 7) timed runs; the median is reported.  A warm-up longer than
   5 s (30 s) reduces REPS to 3 (to 1, the warm-up itself is then the
   measurement; n is printed).  The peak RSS (VmHWM) is the process's.
   GC: Rocq's policy by default, ROCQGC=0 for OCaml's defaults (below). *)

let now () = Unix.gettimeofday ()

let string_of_bs (s : Bytestring.String.t) : string =
  let b = Buffer.create 32 in
  let rec go = function
    | Bytestring.String.EmptyString -> ()
    | Bytestring.String.String (c, s) ->
        Buffer.add_char b (Char.chr (Obj.magic c : int)); go s in
  go s; Buffer.contents b

let rows : (string * BenchProblems.problem) list =
  List.map (fun (n, p) -> (string_of_bs n, p)) BenchAll.all_rows

(* the fuel: Fuel.default (fuel.ml, written by build_harness.sh): 2^30 on
   the int build, the cyclic [let rec f = S f in f] of pipeline/Driver.v on
   the unary build (WP-V7 step 6b) *)
let default_fuel = Fuel.default

type stats = {
  mutable calls : int;
  mutable front : float;
  mutable run : float;
  mutable readback : float;
  mutable declined : int;   (* front end said None *)
  mutable bot : int;        (* reduce answered None after the run *)
  (* elazysplit only: the front end's parts, recomputed outside the timed call *)
  mutable leaves : float;   (* leaves_at of the goal *)
  mutable closure : float;  (* the delta closure (includes the goal's leaves) *)
  mutable goal : float;     (* trans_at of the goal, given the tables *)
}

let fresh () = { calls = 0; front = 0.; run = 0.; readback = 0.; declined = 0; bot = 0;
                 leaves = 0.; closure = 0.; goal = 0. }

let lazy_engine_timed st =
  fun n sigma g t ->
    st.calls <- st.calls + 1;
    let t0 = now () in
    let p = LazyEngine.reduce_front n sigma g t in
    let t1 = now () in
    st.front <- st.front +. (t1 -. t0);
    match p with
    | None -> st.declined <- st.declined + 1; None
    | Some p ->
        let v = LazyEngine.reduce_run n p in
        let t2 = now () in
        st.run <- st.run +. (t2 -. t1);
        let r = LazyEngine.reduce_readback p v in
        let t3 = now () in
        st.readback <- st.readback +. (t3 -. t2);
        (match r with None -> st.bot <- st.bot + 1 | Some _ -> ());
        r

(* the attribution of the front end (elazysplit): the measured call is
   lazy_engine_timed's; the parts are then recomputed and timed apart
   (their sum is not added to the row's total) *)
let lazy_engine_split st =
  let timed = lazy_engine_timed st in
  fun n sigma g t ->
    let r = timed n sigma g t in
    let lvl = LazyFront.front_level sigma in
    let t0 = now () in
    ignore (Sys.opaque_identity (LazyFront.leaves_at lvl sigma (Fuel.nat 0) t));
    let t1 = now () in
    ignore (Sys.opaque_identity (LazyFront.closure n sigma g lvl t));
    let t2 = now () in
    st.leaves <- st.leaves +. (t1 -. t0);
    st.closure <- st.closure +. (t2 -. t1);
    (match LazyEngine.reduce_front n sigma g t with
     | Some p ->
         let t3 = now () in
         ignore (Sys.opaque_identity (LazyFront.trans_at sigma p.LazyFront.lp_tb lvl LazyFront.lazy_policy (Fuel.nat 0) t));
         st.goal <- st.goal +. (now () -. t3)
     | None -> ());
    r

let old_engine_timed st =
  fun n sigma g t ->
    st.calls <- st.calls + 1;
    let t0 = now () in
    let r = BenchAll.old_engine n sigma g t in
    st.run <- st.run +. (now () -. t0);
    r

(* the value driver's two stages, timed apart: exactly value_compare's
   body (value_pre; value_load; value_run), the same extracted functions *)
let value_timed_with load run mode st p fuel =
  match BenchAll.value_pre p fuel with
  | Some b -> Some b
  | None ->
      let t0 = now () in
      let l = load mode p fuel in
      let t1 = now () in
      st.front <- st.front +. (t1 -. t0);
      (match l with
       | None -> st.declined <- st.declined + 1; None
       | Some l ->
           st.calls <- st.calls + 1;
           let r = run mode p fuel l in
           st.run <- st.run +. (now () -. t1);
           (match r with None -> st.bot <- st.bot + 1 | Some _ -> ());
           r)

let value_timed = value_timed_with BenchAll.value_load_p (fun _ -> BenchAll.value_run_p)
let v4_timed = value_timed_with BenchAll.v4_load_p BenchAll.v4_run_p
let vb_lazy_timed = value_timed_with (fun _ -> BenchAll.vb_load_lazy) (fun _ -> BenchAll.vb_run_lazy)
let vb_eager_timed = value_timed_with (fun _ -> BenchAll.vb_load_eager) (fun _ -> BenchAll.vb_run_eager)

let run_side side (p : BenchProblems.problem) fuel st =
  match side with
  | "old" -> BenchAll.run_old p fuel
  | "eold" -> BenchAll.run_engine (old_engine_timed st) p fuel
  | "elazy" -> BenchAll.run_engine (lazy_engine_timed st) p fuel
  | "elazy0" -> BenchAll.run_engine BenchAll.lazy_engine p fuel
  | "elazysplit" -> BenchAll.run_engine (lazy_engine_split st) p fuel
  | "elazyskip" -> BenchAll.run_engine (BenchAll.skip_engine (lazy_engine_timed st)) p fuel
  | "evalue" -> v4_timed (Fuel.nat 0) st p fuel
  | "evalue-eager" -> v4_timed (Fuel.nat 1) st p fuel
  | "evalue-on" -> v4_timed (Fuel.nat 2) st p fuel
  | "evalue-offloop" -> v4_timed (Fuel.nat 3) st p fuel
  | "evalue-offz" -> v4_timed (Fuel.nat 4) st p fuel
  | "evalue-onloop" -> v4_timed (Fuel.nat 5) st p fuel
  | "evalue0" -> BenchAll.run_v4 (Fuel.nat 0) p fuel
  | "evalue-eager0" -> BenchAll.run_v4 (Fuel.nat 1) p fuel
  | "evproto" -> value_timed false st p fuel
  | "evproto-eager" -> value_timed true st p fuel
  | "vlazy" -> vb_lazy_timed 0 st p fuel
  | "veager" -> vb_eager_timed 1 st p fuel
  | "vlazy0" -> BenchAll.run_vb (Fuel.nat 0) p fuel
  | "veager0" -> BenchAll.run_vb (Fuel.nat 1) p fuel
  | s -> failwith ("unknown side " ^ s)

let verdict = function
  | Some true -> "true" | Some false -> "false" | None -> "none"

let vmhwm_mb () =
  try
    let ic = open_in "/proc/self/status" in
    let rec go () =
      match input_line ic with
      | l when String.length l > 6 && String.sub l 0 6 = "VmHWM:" ->
          close_in ic;
          Scanf.sscanf (String.sub l 6 (String.length l - 6)) " %d kB" (fun k -> float k /. 1024.)
      | _ -> go ()
      | exception End_of_file -> close_in ic; nan in
    go ()
  with _ -> nan

let median l =
  let a = Array.of_list l in
  Array.sort compare a;
  let n = Array.length a in
  if n = 0 then nan else if n mod 2 = 1 then a.(n / 2) else (a.(n / 2 - 1) +. a.(n / 2)) /. 2.

let one side p fuel =
  Gc.full_major ();
  let st = fresh () in
  let a0 = Gc.allocated_bytes () in
  let t0 = now () in
  let v = run_side side p fuel st in
  let t1 = now () in
  let a1 = Gc.allocated_bytes () in
  (v, t1 -. t0, a1 -. a0, st)

(* GC policy.  Default (WP-KP item 0): Rocq's own policy (sysinit/coqinit.ml
   [set_gc_policy]: a 32 Mword minor heap, space_overhead 120), the setting
   the kernel's conversion and the pipeline's checker.exe (pipeline/main.ml)
   run in.  ROCQGC=0: OCaml's defaults (256 KB minor heap), the setting of
   every bench number before WP-KP (WP-V1's ROCQGC=1 opted in; it is now
   the default and ROCQGC=1 is accepted as a no-op). *)
let () =
  match Sys.getenv_opt "ROCQGC" with
  | Some "0" -> ()
  | _ -> Gc.set { (Gc.get ()) with Gc.minor_heap_size = 32*1024*1024; Gc.space_overhead = 120 }

let () =
  match Array.to_list Sys.argv with
  | [_; "list"] -> List.iter (fun (n, _) -> print_endline n) rows
  | _ :: "run" :: row :: side :: rest ->
      let reps = match rest with r :: _ -> int_of_string r | [] -> 7 in
      let p = try List.assoc row rows with Not_found -> failwith ("unknown row " ^ row) in
      let fuel = match p.BenchProblems.pb_fuel with Some f -> f | None -> default_fuel in
      let (v0, w0, a0, s0) = one side p fuel in
      let reps = if w0 > 30. then 0 else if w0 > 5. then min reps 3 else reps in
      let runs = List.init reps (fun _ -> one side p fuel) in
      let runs = if runs = [] then [(v0, w0, a0, s0)] else runs in
      List.iter (fun (v, _, _, _) -> if v <> v0 then failwith "verdict changed between runs") runs;
      let med f = median (List.map f runs) in
      let ms x = x *. 1000. in
      let (_, _, _, s) = List.hd runs in
      Printf.printf "%s\t%s\t%s\t%d\t%.3f\t%.3f\t%.3f\t%d\t%.3f\t%.3f\t%.3f\t%d\t%d\t%.1f\t%.1f\t%s\t%.3f\t%.3f\t%.3f\n"
        row side (verdict v0) (List.length runs)
        (ms (med (fun (_, w, _, _) -> w)))
        (ms (List.fold_left (fun m (_, w, _, _) -> min m w) infinity runs))
        (ms (List.fold_left (fun m (_, w, _, _) -> max m w) 0. runs))
        s.calls
        (ms (med (fun (_, _, _, s) -> s.front)))
        (ms (med (fun (_, _, _, s) -> s.run)))
        (ms (med (fun (_, _, _, s) -> s.readback)))
        s.declined s.bot
        (med (fun (_, _, a, _) -> a) /. 1048576.)
        (vmhwm_mb ())
        (match p.BenchProblems.pb_expect with Some b -> string_of_bool b | None -> "none")
        (ms (med (fun (_, _, _, s) -> s.leaves)))
        (ms (med (fun (_, _, _, s) -> s.closure)))
        (ms (med (fun (_, _, _, s) -> s.goal)))
  | [_; "prof"; row; side; n] ->
      (* for perf: N runs, no Gc.full_major in between, no output but the verdict *)
      let p = try List.assoc row rows with Not_found -> failwith ("unknown row " ^ row) in
      let fuel = match p.BenchProblems.pb_fuel with Some f -> f | None -> default_fuel in
      let st = fresh () in
      let v = ref None in
      for _ = 1 to int_of_string n do v := run_side side p fuel st done;
      print_endline (verdict !v)
  | [_; "profload"; row; side; n] ->
      (* for perf (WP-KP): N loads only (vlazy / veager's load), no run *)
      let p = try List.assoc row rows with Not_found -> failwith ("unknown row " ^ row) in
      let fuel = match p.BenchProblems.pb_fuel with Some f -> f | None -> default_fuel in
      let load () = match side with
        | "vlazy" -> BenchAll.vb_load_lazy p fuel <> None
        | "veager" -> BenchAll.vb_load_eager p fuel <> None
        | _ -> failwith "profload: vlazy or veager" in
      let ok = ref 0 in
      for _ = 1 to int_of_string n do
        match BenchAll.value_pre p fuel with
        | Some _ -> ()
        | None -> if load () then incr ok
      done;
      Printf.printf "loaded %d\n" !ok
  | _ -> prerr_endline "usage: harness list | harness run ROW SIDE [REPS] | harness prof ROW SIDE N | harness profload ROW SIDE N"; exit 2
