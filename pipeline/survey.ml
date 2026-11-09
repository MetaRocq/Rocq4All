(* The per-declaration survey (diagnostics, no theorem, not a verdict):
     checker.exe --survey [--sprop | --prop] [--timeout SECS] INPUT
   INPUT is a Lean export.  The survey resolves it as the checker does
   ([Driver.survey_prepare]), then
   - imports the top-level declarations one at a time, in file order
     ([Driver.survey_import_one], which translates the dependencies a
     declaration needs on demand), keeping the import state of those that
     import;
   - checks the kernel declarations of the imported environment one at a
     time, oldest first ([Driver.survey_check_one], the step of the direct
     kernel checker), keeping the checked declarations of those accepted.
   A declaration that mentions a declaration refused earlier in the same
   phase ([Driver.xdecl_refs], [Driver.global_decl_refs]) is not run: it is
   [dep-missing], with the name of the first refused declaration of the
   chain as its reason ("dep NAME").  Each run is bounded by a wall-clock
   timeout (default 30 s) and by a growth of the major heap of 8 GiB
   (a decline "survey: heap cap"), checked by an interval timer.  The kept
   declarations are hash-consed (see [share]); this changes sharing only.

   On stdout, one TSV line per declaration (after a header line):
     name kind phase verdict reason ms lits ops caps
   phase: import | check; verdict: ok | reject | decline | timeout |
   dep-missing; reason: the message (tabs and newlines as spaces, at most
   120 bytes; for the check phase, the coarse class of
   [Driver.survey_check_reason], since the checker gives no message);
   ms: wall milliseconds; lits: the literal kinds the top-level
   declaration mentions (nat, str, nat,str or -; for the check phase,
   those of the top-level declaration whose import produced it); ops,
   caps: how much the Nat literal counters ([Natlit_glue.op_hits],
   [Natlit_glue.cap_hits]) grew during the run of the declaration (0 for
   a dep-missing line; a timed-out run carries the count it reached).  A
   check-phase rejection with caps > 0 is reported as "decline" with the
   reason "natlit cap", as the plain checker does (main.ml): the cap is
   seen by the checker as a failed conversion, so the rejection may be the
   cap's.
   Everything but ms is a function of INPUT and the timeout.  The summary
   (counts by phase and verdict, top reasons, the counter totals, the
   trust line of the registered Nat ops, times, peak RSS) goes to stderr
   between "== survey summary ==" and "== end ==". *)

exception Timeout
exception Heap_cap

(* Sharing.  The importer translates every occurrence of a subterm
   separately (a natural literal k <= 100000 is a chain of k [Nat.succ]
   applications, one per occurrence), and the kept environment outgrew
   24 GiB on CSLib.  The survey therefore hash-conses the kernel
   declarations it keeps, in place: a field of an immutable block is
   replaced by a structurally equal canonical block.  No value changes,
   only sharing, so no verdict depends on it.  Blocks are compared
   shallowly (tag, size, physical equality of the canonical fields; strings,
   floats and custom blocks structurally) and hashed bottom-up; closures,
   lazy and abstract blocks are left alone.  A walk visits at most
   [share_budget] blocks (a partial walk is as sound as a full one). *)
let shallow_equal a b =
  a == b ||
  (not (Obj.is_int a) && not (Obj.is_int b) &&
   let ta = Obj.tag a in
   ta = Obj.tag b &&
   let n = Obj.size a in
   n = Obj.size b &&
   if ta < Obj.lazy_tag then
     let rec go i = i >= n || (Obj.field a i == Obj.field b i && go (i + 1)) in go 0
   else (try Stdlib.compare a b = 0 with _ -> false))

(* The tables (D2).  Two open-addressing tables with linear probing,
   neither of which allocates per entry, so the major GC has no per-entry
   blocks to mark and sweep (the [Hashtbl] buckets were 22-31 % of the
   import in GC):
   - the canonical blocks by structural hash: [c_keys] (an [Obj.t array],
     which keeps them alive) and their hashes in [c_hash] (a Bigarray, not
     scanned by the GC);
   - the canonical blocks by address, with their hash ([a_keys], [a_hash]):
     a walk stops there instead of walking them again (a new declaration
     reaches the shared terms of older ones, and a walk reaches a block it
     made canonical).
   There is no table of the blocks met in the current walk.  A block met
   again that is not canonical (a duplicate already replaced by its
   canonical block in its first parent) has canonical fields by then, as
   the walk replaced them in place; so walking it again costs its size and
   one lookup, and the walk stays linear in the edges of the value.  A
   per-walk table (the old [seen]) held up to [share_budget] entries,
   several GiB on the largest CSLib declarations.
   Addresses are stable: [share_value] empties the minor heap before
   walking, so every block it meets is in the major heap; compaction is
   off (see [run]); a canonical block is kept alive by [c_keys].  The walk
   allocates nothing but the tables when they grow (large blocks, which go
   to the major heap and do not move the blocks met).  A hash is a
   non-negative int; [share] returns the canonical block and leaves its
   hash in [last_h]. *)
module BA = Stdlib.Bigarray
type ints = (int, BA.int_elt, BA.c_layout) BA.Array1.t
let ints n : ints = let a = BA.Array1.create BA.int BA.c_layout n in BA.Array1.fill a 0; a
let empty_obj : Obj.t = Obj.repr 0
(* Slot of a key in a table of 2^bits slots: Fibonacci hashing (the top
   bits of the product), so the low bits of the key need not be mixed. *)
let slot bits k = ((k * 0x1E3779B97F4A7C15) lsr (Stdlib.Sys.int_size - bits))
let mix h x = let h = (h lxor x) * 0x100000001B3 in h lxor (h lsr 29)

let share_budget = 50_000_000
let max_walk = ref 0   (* the most blocks one walk visited, for the progress line *)
let budget = ref 0
exception Budget
let last_h = ref 0

let c_bits = ref 23
let c_keys = ref (Stdlib.Array.make (1 lsl 23) empty_obj)
let c_hash = ref (ints (1 lsl 23))
let c_count = ref 0
let a_bits = ref 23
let a_keys = ref (ints (1 lsl 23))   (* 0 = empty; an address is > 0 *)
let a_hash = ref (ints (1 lsl 23))
let a_count = ref 0

let addr (o : Obj.t) : int = (Obj.magic o : int) lsr 1

(* The hash of the canonical block at address [a], or -1. *)
let a_find a =
  let keys = !a_keys and mask = (1 lsl !a_bits) - 1 in
  let rec go i =
    let k = BA.Array1.unsafe_get keys i in
    if k = a then BA.Array1.unsafe_get !a_hash i
    else if k = 0 then -1
    else go ((i + 1) land mask) in
  go (slot !a_bits a)

let a_put_raw (keys : ints) (hashes : ints) bits a h =
  let mask = (1 lsl bits) - 1 in
  let rec go i =
    if BA.Array1.unsafe_get keys i = 0 then begin
      BA.Array1.unsafe_set keys i a; BA.Array1.unsafe_set hashes i h end
    else go ((i + 1) land mask) in
  go (slot bits a)

let a_add a h =
  if 2 * (!a_count + 1) > 1 lsl !a_bits then begin
    let bits = !a_bits + 1 in
    let keys = ints (1 lsl bits) and hashes = ints (1 lsl bits) in
    let ok = !a_keys and oh = !a_hash in
    for i = 0 to (1 lsl !a_bits) - 1 do
      let k = BA.Array1.unsafe_get ok i in
      if k <> 0 then a_put_raw keys hashes bits k (BA.Array1.unsafe_get oh i)
    done;
    a_keys := keys; a_hash := hashes; a_bits := bits end;
  a_put_raw !a_keys !a_hash !a_bits a h;
  incr a_count

let c_grow () =
  let bits = !c_bits + 1 in
  let mask = (1 lsl bits) - 1 in
  let keys = Stdlib.Array.make (1 lsl bits) empty_obj and hashes = ints (1 lsl bits) in
  let ok = !c_keys and oh = !c_hash in
  for i = 0 to (1 lsl !c_bits) - 1 do
    let k = Stdlib.Array.unsafe_get ok i in
    if k != empty_obj then begin
      let h = BA.Array1.unsafe_get oh i in
      let rec go j =
        if Stdlib.Array.unsafe_get keys j == empty_obj then begin
          Stdlib.Array.unsafe_set keys j k; BA.Array1.unsafe_set hashes j h end
        else go ((j + 1) land mask) in
      go (slot bits h) end
  done;
  c_keys := keys; c_hash := hashes; c_bits := bits

(* The canonical block structurally equal to [o] (whose fields are
   canonical), adding [o] if there is none. *)
let canonical o h =
  last_h := h;
  if 2 * (!c_count + 1) > 1 lsl !c_bits then c_grow ();
  let keys = !c_keys and hashes = !c_hash and mask = (1 lsl !c_bits) - 1 in
  let rec go i =
    let k = Stdlib.Array.unsafe_get keys i in
    if k == empty_obj then begin
      Stdlib.Array.unsafe_set keys i o; BA.Array1.unsafe_set hashes i h;
      incr c_count; a_add (addr o) h; o end
    else if BA.Array1.unsafe_get hashes i = h && shallow_equal k o then k
    else go ((i + 1) land mask) in
  go (slot !c_bits h)

let rec share o =
  if Obj.is_int o then begin last_h := (Obj.obj o : int) land Stdlib.max_int; o end
  else
    let h = a_find (addr o) in
    if h >= 0 then begin last_h := h; o end
    else
      let t = Obj.tag o in
      if t < Obj.lazy_tag then begin
        decr budget;
        if !budget < 0 then raise Budget;
        let n = Obj.size o in
        let h = ref (mix t n) in
        for i = 0 to n - 1 do
          let f = Obj.field o i in
          let f' = share f in
          if f' != f then Obj.set_field o i f';
          h := mix !h !last_h
        done;
        canonical o (!h land Stdlib.max_int)
      end
      else if t = Obj.string_tag || t = Obj.double_tag || t = Obj.custom_tag || t = Obj.double_array_tag then
        canonical o (Stdlib.Hashtbl.hash o)
      else begin last_h := t; o end

let no_share = Stdlib.Sys.getenv_opt "NATLIT_NOSHARE" <> None
let share_value v =
  if no_share then () else begin
  budget := share_budget;
  Stdlib.Gc.minor ();
  (try ignore (share (Obj.repr v)) with Budget -> ());
  let walked = share_budget - !budget in
  if walked > !max_walk then max_walk := walked end

let str = Shell.of_bytestring

let heap_cap_words = 1 lsl 30 (* 8 GiB *)

(* The name column: tabs and newlines as spaces.  The reason column: the
   same, at most 120 bytes, not cutting a UTF-8 character. *)
let one_line = Stdlib.String.map (function '\t' | '\n' | '\r' -> ' ' | c -> c)

let clean_reason m =
  let m = one_line m in
  if Stdlib.String.length m <= 120 then m
  else begin
    let k = ref 120 in
    while !k > 0 && Stdlib.Char.code m.[!k] land 0xC0 = 0x80 do decr k done;
    Stdlib.String.sub m 0 !k
  end

(* [timed timeout f]: [Ok (f ())] or [Error e] if [f] raised [e] (Timeout
   when [timeout] seconds have passed, Heap_cap when the major heap grew by
   more than [heap_cap_words]), with the wall time in ms. *)
let timed timeout f =
  let t0 = Unix.gettimeofday () in
  let deadline = t0 +. timeout in
  let heap0 = (Stdlib.Gc.quick_stat ()).Gc.heap_words in
  let armed = ref true in
  Stdlib.Sys.set_signal Stdlib.Sys.sigalrm (Stdlib.Sys.Signal_handle (fun _ ->
      if !armed then begin
        if Unix.gettimeofday () >= deadline then raise Timeout;
        if (Stdlib.Gc.quick_stat ()).Gc.heap_words - heap0 > heap_cap_words then raise Heap_cap
      end));
  let set v = ignore (Unix.setitimer Unix.ITIMER_REAL { Unix.it_interval = v; it_value = v }) in
  set 0.25;
  let r = try let v = f () in armed := false; Ok v with e -> armed := false; Error e in
  set 0.;
  r, int_of_float ((Unix.gettimeofday () -. t0) *. 1000.)

(* The verdict and reason of a run that raised. *)
let of_exn = function
  | Timeout -> "timeout", "survey: timeout"
  | Heap_cap -> "decline", "survey: heap cap"
  | Stack_overflow -> "decline", "stack overflow"
  | Out_of_memory -> "decline", "out of memory"
  | e -> "decline", "exception " ^ Stdlib.Printexc.to_string e

let counts : (string * string, int) Stdlib.Hashtbl.t = Stdlib.Hashtbl.create 16
let reasons : (string * string * string, int) Stdlib.Hashtbl.t = Stdlib.Hashtbl.create 1024

let bump tbl k = Stdlib.Hashtbl.replace tbl k (1 + Stdlib.Option.value ~default:0 (Stdlib.Hashtbl.find_opt tbl k))

(* The Nat literal counters: totals of the per-line deltas, and the
   number of lines with a positive delta. *)
let ops_total = ref 0 and caps_total = ref 0
let ops_lines = ref 0 and caps_lines = ref 0

let hits () = Natlit_glue.op_hits (), Natlit_glue.cap_hits ()

(* The growth of the counters since [h0 = hits ()], read right after the
   timed run of a declaration. *)
let since (o0, c0) = let o, c = hits () in o - o0, c - c0

(* [--verify-ops]: the import and check phases print no table. *)
let quiet = ref false

let emit ?(delta = (0, 0)) name kind phase verdict reason ms lits =
  let ops, caps = delta in
  let reason = clean_reason reason in
  bump counts (phase, verdict);
  if verdict <> "ok" then bump reasons (phase, verdict, reason);
  ops_total := !ops_total + ops; caps_total := !caps_total + caps;
  if ops > 0 then incr ops_lines;
  if caps > 0 then incr caps_lines;
  if not !quiet then
  Stdlib.Printf.printf "%s\t%s\t%s\t%s\t%s\t%d\t%s\t%d\t%d\n%!" (one_line name) kind phase verdict reason ms lits ops caps

(* The first reference of [refs] refused earlier, as the root of its chain. *)
let first_failed failed refs =
  Stdlib.List.fold_left (fun r n -> match r with Some _ -> r | None -> Stdlib.Hashtbl.find_opt failed n) None refs

(* A field of /proc/self/status (VmRSS, VmHWM), or "?". *)
let proc_status field =
  let key = field ^ ":" in
  let k = Stdlib.String.length key in
  try
    Stdlib.In_channel.with_open_text "/proc/self/status" (fun ic ->
        let rec go () = match Stdlib.In_channel.input_line ic with
          | Some l when Stdlib.String.length l > k && Stdlib.String.sub l 0 k = key ->
            Stdlib.String.trim (Stdlib.String.sub l k (Stdlib.String.length l - k))
          | Some _ -> go ()
          | None -> "?" in
        go ())
  with _ -> "?"

let peak_rss () = proc_status "VmHWM"

(* Every 5000 declarations: the position, the time, the major heap and the
   resident set (stderr only). *)
let progress phase i n t0 =
  if i mod 5000 = 0 then
    Stdlib.Printf.eprintf "survey: %s %d/%d (%.0f s, heap %.1f GiB, rss %s, shared %d, max walk %d)\n%!" phase i n
      (Unix.gettimeofday () -. t0)
      (float_of_int ((Stdlib.Gc.quick_stat ()).Stdlib.Gc.heap_words * (Stdlib.Sys.word_size / 8)) /. 1073741824.)
      (proc_status "VmRSS") !c_count !max_walk

(* P7, the trust line: the kernel declarations with a Nat role
   ([cst_nat_op]), which the checker computes natively on literals without
   comparing their bodies with the operation; and how many of them the
   check phase accepted. *)
let trust_line oc kdecls checked =
  let flagged = Stdlib.List.filter_map (fun (kn, d) -> match d with
      | Ast.Env.ConstantDecl c when c.Ast.Env.cst_nat_op <> None -> Some kn
      | _ -> None) kdecls in
  let n = Stdlib.List.length flagged in
  if n > 0 then begin
    let ok = Stdlib.List.length (Stdlib.List.filter (fun kn -> Stdlib.List.mem_assoc kn checked) flagged) in
    Stdlib.Printf.fprintf oc "trust: %d Nat-op constant(s) registered (%d accepted by the check phase); \
                              on literals the checker computes the 14 Lean kernel Nat ops (and Nat.pred) \
                              natively: their bodies are trusted, not verified: %s\n" n ok
      (Stdlib.String.concat " " (Stdlib.List.map (fun kn -> str (Kernames.string_of_kername kn)) flagged))
  end

let summary oc ~n_import ~n_check ~t_parse ~t_import ~t_check ~trust =
  Stdlib.Printf.fprintf oc "== survey summary ==\n";
  Stdlib.Printf.fprintf oc "declarations: %d top-level, %d kernel\n" n_import n_check;
  Stdlib.Printf.fprintf oc "phase\tverdict\tcount\n";
  Stdlib.List.iter (fun phase ->
      Stdlib.List.iter (fun verdict ->
          match Stdlib.Hashtbl.find_opt counts (phase, verdict) with
          | Some c -> Stdlib.Printf.fprintf oc "%s\t%s\t%d\n" phase verdict c
          | None -> ())
        ["ok"; "reject"; "decline"; "timeout"; "dep-missing"])
    ["import"; "check"];
  let rs = Stdlib.Hashtbl.fold (fun k c acc -> (c, k) :: acc) reasons [] in
  let rs = Stdlib.List.sort (fun (c, k) (c', k') -> if c <> c' then compare c' c else compare k k') rs in
  Stdlib.Printf.fprintf oc "top reasons (count phase verdict reason):\n";
  Stdlib.List.iteri (fun i (c, (p, v, r)) -> if i < 25 then Stdlib.Printf.fprintf oc "%d\t%s\t%s\t%s\n" c p v r) rs;
  Stdlib.Printf.fprintf oc "distinct reasons: %d\n" (Stdlib.List.length rs);
  Stdlib.Printf.fprintf oc "natlit: op_hits %d on %d line(s), cap_hits %d on %d line(s) \
                            (a timed-out line carries a partial count)\n"
    !ops_total !ops_lines !caps_total !caps_lines;
  trust oc;
  Stdlib.Printf.fprintf oc "time: parse %.1f s, import %.1f s, check %.1f s\n" t_parse t_import t_check;
  Stdlib.Printf.fprintf oc "peak RSS (VmHWM): %s\n" (peak_rss ());
  Stdlib.Printf.fprintf oc "== end ==\n%!"

(* The import phase: the TSV lines of the top-level declarations; returns
   their number, the literal kinds of the owner of each kernel declaration,
   and what the check phase needs of the import state (so that the parsed
   declarations, the symbol table and the import state are garbage there).

   The export is parsed and resolved one record at a time
   ([Driver.survey_record], one unfolding of [LeanStream.parse_resolve_items],
   and [Driver.survey_resolve]).  A declaration record whose resolution fails
   is a reject or decline row and is left out (Driver.v, [survey_resolve]);
   any other parse or resolution error ends the survey (PARSE ERROR, REJECT,
   DECLINED).  By default the whole export is resolved before the import.
   With SURVEY_STREAM=1 (N1) the declarations a record resolves are imported
   at once, with the symbol table of the declarations so far, and an error
   found late ends the survey after the rows imported before; measured on
   CSLib (coord-notes/natlit-speed/N/RESULTS-N.txt) it is not faster and
   keeps the resolver tables live during the import (more heap). *)
let import_phase timeout s =
  let t0 = Unix.gettimeofday () in
  let t_parse = ref 0. in
  if not !quiet then print_string "name\tkind\tphase\tverdict\treason\tms\tlits\tops\tcaps\n";
  let n_import = ref 0 in
  let failed : (string, string) Stdlib.Hashtbl.t = Stdlib.Hashtbl.create 4096 in
  let owner_lits : (string, string) Stdlib.Hashtbl.t = Stdlib.Hashtbl.create 200_000 in
  let st = ref Driver.survey_init in
  let syms = ref Driver.survey_no_symbols in
  let import_one d =
      progress "import" !n_import 0 t0;
      incr n_import;
      let names = Stdlib.List.map str (Driver.xdecl_names d) in
      let name = Stdlib.List.hd names in
      let kind = str (Driver.xdecl_kind d) in
      let fail root = Stdlib.List.iter (fun n -> Stdlib.Hashtbl.replace failed n root) names in
      match timed timeout (fun () ->
          let lits = str (Driver.xdecl_lits d) in
          (if lits = "" then "-" else lits), first_failed failed (Stdlib.List.map str (Driver.xdecl_refs d))) with
      | Error e, ms -> let v, r = of_exn e in emit name kind "import" v (r ^ " (reference scan)") ms "?"; fail name
      | Ok (lits, Some root), ms -> emit name kind "import" "dep-missing" ("dep " ^ root) ms lits; fail root
      | Ok (lits, None), _ ->
        let before = Driver.survey_decls !st in
        let h0 = hits () in
        let syms = !syms in
        let r = timed timeout (fun () -> Driver.survey_import_one syms !st d) in
        let emit = emit ~delta:(since h0) in
        match r with
        | Ok (LeanQuotient.IOk st'), ms ->
          (* The kernel declarations the import added: a prefix of the new
             list, whose tail is the old one. *)
          let rec added l = if l == before then () else match l with
              | (kn, d) :: l ->
                share_value d;
                Stdlib.Hashtbl.replace owner_lits (str (Kernames.string_of_kername kn)) lits; added l
              | [] -> () in
          added (Driver.survey_decls st');
          st := st';
          emit name kind "import" "ok" "" ms lits
        | Ok (LeanQuotient.IReject m), ms -> emit name kind "import" "reject" (str m) ms lits; fail name
        | Ok (LeanQuotient.IDecline m), ms -> emit name kind "import" "decline" (str m) ms lits; fail name
        | Error e, ms -> let v, r = of_exn e in emit name kind "import" v r ms lits; fail name in
  let parse_error () = print_endline "PARSE ERROR"; exit 2 in
  (* The declarations resolved since [seen], oldest first: [rs_decls] is
     newest first and only grows, so they are a prefix ending at [seen]. *)
  let rec fresh l seen acc = if l == seen then acc else match l with
      | d :: l -> fresh l seen (d :: acc)
      | [] -> acc in
  (* A declaration record whose resolution fails: its row, its names
     failed (Driver.v, [survey_resolve]). *)
  let skipped names kind reject m =
    progress "import" !n_import 0 t0;
    incr n_import;
    let names = Stdlib.List.map str names in
    let name = match names with n :: _ -> n | [] -> "?" in
    emit name (str kind) "import" (if reject then "reject" else "decline") (str m) 0 "?";
    Stdlib.List.iter (fun n -> Stdlib.Hashtbl.replace failed n name) names in
  (* The default: resolve the whole export first, then import (the
     resolver tables are garbage during the import, as with
     [survey_prepare]; the symbol table is that of all declarations, as
     [survey_symbols]).  The rows of skipped records come in file order:
     [skips] holds them with the number of declarations resolved before. *)
  let stream = Sys.getenv_opt "SURVEY_STREAM" = Some "1" in
  let skips = ref [] in
  let import_all ds =
    let t1 = Unix.gettimeofday () in
    t_parse := t1 -. t0;
    syms := Stdlib.List.fold_left Driver.survey_symbol_add !syms ds;
    let skips = ref (Stdlib.List.rev !skips) in
    let rec flush i = match !skips with
      | (k, (names, kind, reject, m)) :: rest when k <= i ->
        skips := rest; skipped names kind reject m; flush i
      | _ -> () in
    Stdlib.List.iteri (fun i d -> flush i; import_one d) ds;
    flush max_int in
  let rec loop ticks rest ws pending seen =
    let tp = Unix.gettimeofday () in
    let r = Driver.survey_record ticks rest ws in
    match r with
    | LeanStream.PRDone false -> parse_error ()
    | LeanStream.PRDone true ->
      if stream then t_parse := !t_parse +. (Unix.gettimeofday () -. tp);
      (match pending with
       | LeanQuotient.IReject m -> prerr_endline ("rejected: " ^ str m); print_endline "REJECT"; exit 1
       | LeanQuotient.IDecline m -> prerr_endline ("declined: " ^ str m); print_endline "DECLINED"; exit 2
       | LeanQuotient.IOk _ -> ());
      if not stream then import_all (Stdlib.List.rev (Driver.survey_resolved pending))
    | LeanStream.PRNext (ticks, rest, ws, l) ->
      let before = pending in
      let pending, skip = Driver.survey_resolve pending l in
      if stream then t_parse := !t_parse +. (Unix.gettimeofday () -. tp);
      (match skip with
       | Driver.SurveySkip (names, kind, reject, m) ->
         if stream then skipped names kind reject m
         else skips := (Stdlib.List.length (Driver.survey_resolved before), (names, kind, reject, m)) :: !skips
       | Driver.SurveyKeep -> ());
      if not stream then loop ticks rest ws pending seen else begin
      let ds = Driver.survey_resolved pending in
      let news = fresh ds seen [] in
      if news <> [] then begin
        Stdlib.List.iter (fun d -> syms := Driver.survey_symbol_add !syms d) news;
        Stdlib.List.iter import_one news
      end;
      loop ticks rest ws pending ds end in
  (match Driver.survey_start s with
   | None -> parse_error ()
   | Some (ticks, rest) -> loop ticks rest Driver.survey_init_ws Driver.survey_init_pending []);
  let st = !st in
  let t1 = Unix.gettimeofday () in
  (!n_import, owner_lits, Driver.survey_univs st, Driver.survey_retro st,
   Stdlib.List.rev (Driver.survey_decls st), !t_parse, t1 -. t0 -. !t_parse)

(* S8, the diagnostic verification of the Nat-tagged bodies
   ([Driver.survey_verify_op], TemplateDirectNatOps.v): each tagged
   constant the check phase accepted, its own hook disabled, against its
   equation set, in the dependency order of the equations.  A line per
   constant: verified | unverified(reason) | no-equations | declined(...).
   Reported only, never part of a verdict. *)
let role_rank r = match r with
  | "pred" -> 0 | "add" -> 1 | "sub" -> 2 | "mul" -> 3 | "pow" -> 4
  | "shiftLeft" -> 5 | "beq" -> 6 | "ble" -> 7
  | "div" -> 8 | "mod" -> 9 | "shiftRight" -> 10 | "gcd" -> 11 | "land" -> 12 | "lor" -> 13
  | "xor" -> 14 | _ -> 15

let verdict_string = function
  | TemplateDirectNatOps.NOVerified -> "verified"
  | TemplateDirectNatOps.NOUnverified m -> "unverified(" ^ clean_reason (str m) ^ ")"
  | TemplateDirectNatOps.NONoEquations -> "no-equations"
  | TemplateDirectNatOps.NODeclined m -> "declined(" ^ clean_reason (str m) ^ ")"

let timed_verdict timeout f =
  match timed timeout f with
  | Ok v, ms -> verdict_string v, ms
  | Error Timeout, ms -> "declined(timeout)", ms
  | Error Heap_cap, ms -> "declined(heap cap)", ms
  | Error Stack_overflow, ms -> "declined(stack overflow)", ms
  | Error e, ms -> "declined(" ^ snd (of_exn e) ^ ")", ms

(* The tagged ops (S8 roles first, then the S8b ones), with one line per
   E-role (S8b, found by Lean name) the tagged ops need, between the two. *)
let verify_ops timeout univs retro kdecls checked =
  let tagged = Stdlib.List.filter_map (fun (kn, d) -> match d with
      | Ast.Env.ConstantDecl c -> (match c.Ast.Env.cst_nat_op with Some r -> Some (kn, r) | None -> None)
      | _ -> None) kdecls in
  let tagged = Stdlib.List.map (fun (kn, r) -> (kn, r, str (TemplateDirectNatOps.nat_role_name r))) tagged in
  let tagged = Stdlib.List.stable_sort (fun (_, _, a) (_, _, b) -> compare (role_rank a) (role_rank b)) tagged in
  let op_line (kn, r, role) =
    let name = str (Kernames.string_of_kername kn) in
    let verdict, ms =
      if not (Stdlib.List.mem_assoc kn checked) then "unverified(not accepted by the check phase)", 0
      else timed_verdict timeout (fun () -> Driver.survey_verify_op univs retro checked kn r) in
    (role, name, verdict, ms) in
  let s8, s8b = Stdlib.List.partition (fun (_, _, role) -> role_rank role < 8) tagged in
  let eroles = TemplateDirectNatOps.nat_eroles_for (Stdlib.List.map (fun (_, r, _) -> r) tagged) in
  let erole_line e =
    let role = str (TemplateDirectNatOps.nat_erole_name e) in
    let name = str (TemplateDirectNatOps.nat_erole_display checked e) in
    let verdict, ms = timed_verdict timeout (fun () -> Driver.survey_verify_erole univs retro checked e) in
    (role, name, verdict, ms) in
  let first = Stdlib.List.map op_line s8 in
  let mid = Stdlib.List.map erole_line eroles in
  let last = Stdlib.List.map op_line s8b in
  first @ mid @ last

let verify_summary_line oc results =
  if results <> [] then begin
    let n p = Stdlib.List.length (Stdlib.List.filter (fun (_, _, v, _) -> p v) results) in
    let pre a v = Stdlib.String.length v >= Stdlib.String.length a
                  && Stdlib.String.sub v 0 (Stdlib.String.length a) = a in
    Stdlib.Printf.fprintf oc "verify-ops: %d verified, %d unverified, %d no-equations, %d declined \
                              (diagnostic, no verdict): %s\n"
      (n (( = ) "verified")) (n (pre "unverified")) (n (( = ) "no-equations")) (n (pre "declined"))
      (Stdlib.String.concat " " (Stdlib.List.map (fun (role, name, v, _) ->
           role ^ "=" ^ name ^ ":" ^ (match Stdlib.String.index_opt v '(' with
             | Some i -> Stdlib.String.sub v 0 i | None -> v)) results))
  end


(* ** Sharding the check phase (natlit S7)

   [--check-range A:B] checks the kernel declarations of index A <= i < B
   only.  The others are replayed, not checked: a declaration that
   [--check-prefix FILE] (an earlier survey TSV) reports refused is refused
   again with the same root, one whose references hit a refused one is
   skipped as in the full run, and every other is assumed checked.  Its
   checked form is [direct_global_declaration]'s without the typing of a
   constant (inductive types and registered primitives are checked as in
   the full run: they are cheap), which is the form the full run keeps when
   the check succeeds.  The rows of the range are the full run's as long as
   no declaration assumed checked was in fact refused; [--check-refs FILE]
   writes "index TAB name TAB refs" per row, from which the merge
   (coord-notes/natlit-s7/tools/shard-merge.py) relabels as dep-missing the
   rows that the full run skips.  [--check-claim DIR:K] cuts the range into
   chunks of K declarations claimed in increasing order (mkdir DIR/j), so
   that several processes share one range.  Without these flags the check
   phase is unchanged. *)
let check_range : (int * int) option ref = ref None
let check_prefix : string option ref = ref None
let check_refs : string option ref = ref None
let check_claim : (string * int) option ref = ref None

exception Shard_done

(* natlit-prof: [--check-only FILE] (one kernel name per line, as in the
   TSV) checks exactly these declarations, replaying all others as the
   shard mode does, and stops after the last one. *)
let check_only : (string, unit) Stdlib.Hashtbl.t option ref = ref None
let read_names path =
  let t = Stdlib.Hashtbl.create 64 in
  Stdlib.List.iter (fun l -> if l <> "" then Stdlib.Hashtbl.replace t l ())
    (Stdlib.String.split_on_char '\n' (Stdlib.In_channel.with_open_bin path Stdlib.In_channel.input_all));
  t
(* natlit-prof: with NATLIT_PERF_CTL=FIFO (a [perf record --control]
   fifo) perf is enabled only while a taken declaration is checked, and
   after each one SIGUSR2 goes to the parent perf ([--switch-output=signal])
   so that every declaration gets its own perf.data file.  Diagnostics only. *)
let perf_ctl = lazy (match Stdlib.Sys.getenv_opt "NATLIT_PERF_CTL" with
  | Some p -> Some (Stdlib.open_out_gen [Stdlib.Open_wronly] 0 p) | None -> None)
let perf_cmd c = match Stdlib.Lazy.force perf_ctl with
  | Some oc -> Stdlib.output_string oc (c ^ "\n"); Stdlib.flush oc
  | None -> ()
let perf_switch () = match Stdlib.Lazy.force perf_ctl with
  | Some _ -> Unix.kill (Unix.getppid ()) Stdlib.Sys.sigusr2; Unix.sleepf 0.3
  | None -> ()

let only_take kn =
  match !check_only with
  | None -> true
  | Some t ->
    if Stdlib.Hashtbl.length t = 0 then raise Shard_done;
    let name = str (Kernames.string_of_kername kn) in
    if Stdlib.Hashtbl.mem t name then (Stdlib.Hashtbl.remove t name; true) else false

(* name -> None (ok) or Some root (refused, or skipped below root), from the
   check lines of a survey TSV; a truncated last line is dropped. *)
let read_prefix path : (string, string option) Stdlib.Hashtbl.t =
  let t = Stdlib.Hashtbl.create 65536 in
  let data = Stdlib.In_channel.with_open_bin path Stdlib.In_channel.input_all in
  let rec go = function
    | [] | [_] -> ()
    | l :: rest ->
      (match Stdlib.String.split_on_char '\t' l with
       | name :: _ :: "check" :: verdict :: reason :: _ ->
         let n = Stdlib.String.length reason in
         let root =
           if verdict = "ok" then None
           else if verdict = "dep-missing" && n > 4 && Stdlib.String.sub reason 0 4 = "dep " then
             Some (Stdlib.String.sub reason 4 (n - 4))
           else Some name in
         Stdlib.Hashtbl.replace t name root
       | _ -> ());
      go rest in
  go (Stdlib.String.split_on_char '\n' data); t

(* Whether index i (increasing over the calls) is checked here; raises
   [Shard_done] past the last index this process may check. *)
let shard_take =
  let cur = ref (-1, -1) and next = ref 0 in
  fun i ->
    let a, b = Stdlib.Option.value ~default:(0, max_int) !check_range in
    if i >= b then raise Shard_done
    else if i < a then false
    else match !check_claim with
      | None -> true
      | Some (dir, k) ->
        if i >= fst !cur && i < snd !cur then true
        else if i < fst !cur then false
        else begin
          let rec claim j =
            let s = a + j * k in
            if s >= b then raise Shard_done
            else if (try Unix.mkdir (Stdlib.Filename.concat dir (Stdlib.string_of_int j)) 0o755; true
                     with Unix.Unix_error (Unix.EEXIST, _, _) -> false)
            then begin
              next := j + 1; cur := (s, Stdlib.min b (s + k));
              Stdlib.Printf.eprintf "survey: claimed chunk %d [%d, %d)\n%!" j s (Stdlib.min b (s + k))
            end else claim (j + 1) in
          claim !next;
          i >= fst !cur && i < snd !cur
        end

let refs_oc = lazy (Stdlib.Option.map Stdlib.open_out !check_refs)

(* Record the references of a checked row (or "?" when the scan failed). *)
let shard_note i name refs r =
  (match Stdlib.Lazy.force refs_oc with
   | Some oc ->
     Stdlib.Printf.fprintf oc "%d\t%s\t%s\n%!" i name
       (match !refs with Some l -> Stdlib.String.concat " " l | None -> "?")
   | None -> ());
  r

(* [direct_global_declaration] without the typing of a constant. *)
let assume_one tgc sprop univs retro decls fe kn raw =
  match raw with
  | Ast.Env.ConstantDecl c when TemplateDirectEnvCheck.direct_registered_tags retro kn = [] ->
    let udecl = TemplateEnvWalk.raw_universes_decl raw in
    (* Indexed, as [direct_global_declaration]: [fe] is [decls]' fenv. *)
    if TemplateFenv.fe_freshb fe kn
    && Ssrbool.is_left (TemplateEnvUniverses.on_udecl_dec univs udecl) then
      let levels = TemplateDirectEnvCheck.direct_ext_levels univs udecl in
      let prepared = UniversesDec.prepare_universes (TemplateDirectEnvCheck.direct_ext_constraints univs udecl) in
      let valid_instance = TemplateDirectCheck.direct_prepared_instanceb levels prepared in
      Some (Ast.Env.ConstantDecl (TemplateDirectDeclarationCheck.direct_constant_view decls
              (TemplateDirectConversionModel.fenv_direct_signatures decls fe) valid_instance c))
    else None
  | _ -> Driver.survey_check_one tgc sprop univs retro fe kn raw

let shard_replay prefix tgc sprop timeout univs retro cfailed checked checked_fe kn raw =
  let name = str (Kernames.string_of_kername kn) in
  match first_failed cfailed (Stdlib.List.map (fun k -> str (Kernames.string_of_kername k)) (Driver.global_decl_refs raw)) with
  | Some root -> Stdlib.Hashtbl.replace cfailed name root
  | None ->
    match Stdlib.Hashtbl.find_opt prefix name with
    | Some (Some root) -> Stdlib.Hashtbl.replace cfailed name root
    | _ ->
      match timed timeout (fun () -> assume_one tgc sprop univs retro !checked !checked_fe kn raw) with
      | Ok (Some d), _ -> share_value d; checked := (kn, d) :: !checked;
        checked_fe := TemplateFenv.fe_step (kn, d) !checked_fe
      | _ -> Stdlib.Hashtbl.replace cfailed name name

let run ?(verify_only = false) ?(probe_conv = false) tgc sprop timeout s =
  quiet := verify_only;
  (* No compaction: [share] keys canonical blocks by address. *)
  Stdlib.Gc.set { (Stdlib.Gc.get ()) with Stdlib.Gc.max_overhead = 1_000_000 };
  let n_import, owner_lits, univs, retro, kdecls, t_parse, t_import = import_phase timeout s in
  (* Check phase. *)
  let t2 = Unix.gettimeofday () in
  let n_check = Stdlib.List.length kdecls in
  let cfailed : (string, string) Stdlib.Hashtbl.t = Stdlib.Hashtbl.create 4096 in
  let checked = ref [] in
  (* The same declarations as an fenv (newest first), the check's input. *)
  let checked_fe = ref TemplateFenv.fe_empty in
  let prefix = match !check_prefix with Some p -> read_prefix p | None -> Stdlib.Hashtbl.create 1 in
  (try Stdlib.List.iteri (fun i (kn, raw) ->
      progress "check" i n_check t2;
      if not (shard_take i && only_take kn) then shard_replay prefix tgc sprop timeout univs retro cfailed checked checked_fe kn raw else begin
      let name = str (Kernames.string_of_kername kn) in
      let kind = str (Driver.global_decl_kind raw) in
      let lits = Stdlib.Option.value ~default:"-" (Stdlib.Hashtbl.find_opt owner_lits name) in
      let refs = ref None in
      match shard_note i name refs (timed timeout (fun () ->
          let l = Stdlib.List.map (fun k -> str (Kernames.string_of_kername k)) (Driver.global_decl_refs raw) in
          refs := Some l; first_failed cfailed l)) with
      | Error e, ms -> let v, r = of_exn e in emit name kind "check" v (r ^ " (reference scan)") ms lits;
        Stdlib.Hashtbl.replace cfailed name name
      | Ok (Some root), ms -> emit name kind "check" "dep-missing" ("dep " ^ root) ms lits;
        Stdlib.Hashtbl.replace cfailed name root
      | Ok None, _ ->
        let h0 = hits () in
        perf_cmd "enable";
        let r = timed timeout (fun () -> Driver.survey_check_one tgc sprop univs retro !checked_fe kn raw) in
        perf_cmd "disable"; perf_switch ();
        let (_, caps) as delta = since h0 in
        let emit = emit ~delta in
        match r with
        | Ok (Some d), ms -> share_value d; checked := (kn, d) :: !checked;
          checked_fe := TemplateFenv.fe_step (kn, d) !checked_fe; emit name kind "check" "ok" "" ms lits
        | Ok None, ms when caps > 0 ->
          (* As main.ml: the cap is a failed conversion to the checker, so
             the rejection may be the cap's; withheld, never an ok. *)
          emit name kind "check" "decline"
            "natlit cap: the rejection is withheld (a Nat operation over the cap, see caps)" ms lits;
          Stdlib.Hashtbl.replace cfailed name name
        | Ok None, ms ->
          let reason = str (Driver.survey_check_reason univs retro !checked kn raw) in
          emit name kind "check" "reject" reason ms lits;
          Stdlib.Hashtbl.replace cfailed name name
        | Error e, ms -> let v, r = of_exn e in emit name kind "check" v r ms lits;
          Stdlib.Hashtbl.replace cfailed name name end)
    kdecls with Shard_done -> ());
  let t3 = Unix.gettimeofday () in
  if probe_conv then begin
    (* [--probe-conv]: the S8b probes over the checked declarations. *)
    let rec go i =
      match timed timeout (fun () -> Driver.survey_probe_line univs retro !checked (Shell.nat_of_int i)) with
      | Ok None, _ -> ()
      | Ok (Some l), ms -> Stdlib.Printf.printf "%s\t%d ms\n%!" (str l) ms; go (i + 1)
      | Error e, ms -> let v, r = of_exn e in
        Stdlib.Printf.printf "probe %d\t%s\t%s\t%d ms\n%!" i v r ms; go (i + 1) in
    go 0;
    exit 0
  end;
  let results = verify_ops timeout univs retro kdecls !checked in
  if verify_only then begin
    Stdlib.List.iter (fun (role, name, v, ms) ->
        Stdlib.Printf.printf "%s\t%s\t%s\t%d\n" role name v ms) results;
    if results = [] then Stdlib.Printf.printf "no Nat-tagged constant\n";
    verify_summary_line stderr results;
    exit 0
  end;
  summary stderr ~n_import ~n_check ~t_parse ~t_import ~t_check:(t3 -. t2)
    ~trust:(fun oc -> trust_line oc kdecls !checked; verify_summary_line oc results);
  exit 0
