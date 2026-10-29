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
   (a decline "survey: heap cap"), checked by an interval timer.

   On stdout, one TSV line per declaration (after a header line):
     name kind phase verdict reason ms lits
   phase: import | check; verdict: ok | reject | decline | timeout |
   dep-missing; reason: the message (tabs and newlines as spaces, at most
   120 bytes; for the check phase, the coarse class of
   [Driver.survey_check_reason], since the checker gives no message);
   ms: wall milliseconds; lits: the literal kinds the top-level
   declaration mentions (nat, str, nat,str or -; for the check phase,
   those of the top-level declaration whose import produced it).
   Everything but ms is a function of INPUT and the timeout.  The summary
   (counts by phase and verdict, top reasons, times, peak RSS) goes to
   stderr between "== survey summary ==" and "== end ==". *)

exception Timeout
exception Heap_cap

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

let emit name kind phase verdict reason ms lits =
  let reason = clean_reason reason in
  bump counts (phase, verdict);
  if verdict <> "ok" then bump reasons (phase, verdict, reason);
  Stdlib.Printf.printf "%s\t%s\t%s\t%s\t%s\t%d\t%s\n%!" (one_line name) kind phase verdict reason ms lits

(* The first reference of [refs] refused earlier, as the root of its chain. *)
let first_failed failed refs =
  Stdlib.List.fold_left (fun r n -> match r with Some _ -> r | None -> Stdlib.Hashtbl.find_opt failed n) None refs

let progress phase i n t0 =
  if i mod 5000 = 0 then
    Stdlib.Printf.eprintf "survey: %s %d/%d (%.0f s)\n%!" phase i n (Unix.gettimeofday () -. t0)

let peak_rss () =
  try
    Stdlib.In_channel.with_open_text "/proc/self/status" (fun ic ->
        let rec go () = match Stdlib.In_channel.input_line ic with
          | Some l when Stdlib.String.length l > 6 && Stdlib.String.sub l 0 6 = "VmHWM:" ->
            Stdlib.String.trim (Stdlib.String.sub l 6 (Stdlib.String.length l - 6))
          | Some _ -> go ()
          | None -> "?" in
        go ())
  with _ -> "?"

let summary oc ~n_import ~n_check ~t_parse ~t_import ~t_check =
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
  Stdlib.Printf.fprintf oc "time: parse %.1f s, import %.1f s, check %.1f s\n" t_parse t_import t_check;
  Stdlib.Printf.fprintf oc "peak RSS (VmHWM): %s\n" (peak_rss ());
  Stdlib.Printf.fprintf oc "== end ==\n%!"

let run tgc sprop timeout s =
  let t0 = Unix.gettimeofday () in
  let ds = match Driver.survey_prepare s with
    | None -> print_endline "PARSE ERROR"; exit 2
    | Some (LeanQuotient.IReject m) -> prerr_endline ("rejected: " ^ str m); print_endline "REJECT"; exit 1
    | Some (LeanQuotient.IDecline m) -> prerr_endline ("declined: " ^ str m); print_endline "DECLINED"; exit 2
    | Some (LeanQuotient.IOk ds) -> ds in
  let syms = Driver.survey_symbols ds in
  let t1 = Unix.gettimeofday () in
  print_string "name\tkind\tphase\tverdict\treason\tms\tlits\n";
  (* Import phase. *)
  let n_import = Stdlib.List.length ds in
  let failed : (string, string) Stdlib.Hashtbl.t = Stdlib.Hashtbl.create 4096 in
  let owner_lits : (string, string) Stdlib.Hashtbl.t = Stdlib.Hashtbl.create 200_000 in
  let st = ref Driver.survey_init in
  Stdlib.List.iteri (fun i d ->
      progress "import" i n_import t1;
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
        match timed timeout (fun () -> Driver.survey_import_one syms !st d) with
        | Ok (LeanQuotient.IOk st'), ms ->
          (* The kernel declarations the import added: a prefix of the new
             list, whose tail is the old one. *)
          let rec added l = if l == before then () else match l with
              | (kn, _) :: l -> Stdlib.Hashtbl.replace owner_lits (str (Kernames.string_of_kername kn)) lits; added l
              | [] -> () in
          added (Driver.survey_decls st');
          st := st';
          emit name kind "import" "ok" "" ms lits
        | Ok (LeanQuotient.IReject m), ms -> emit name kind "import" "reject" (str m) ms lits; fail name
        | Ok (LeanQuotient.IDecline m), ms -> emit name kind "import" "decline" (str m) ms lits; fail name
        | Error e, ms -> let v, r = of_exn e in emit name kind "import" v r ms lits; fail name)
    ds;
  (* Check phase. *)
  let t2 = Unix.gettimeofday () in
  let univs = Driver.survey_univs !st and retro = Driver.survey_retro !st in
  let kdecls = Stdlib.List.rev (Driver.survey_decls !st) in
  let n_check = Stdlib.List.length kdecls in
  let cfailed : (string, string) Stdlib.Hashtbl.t = Stdlib.Hashtbl.create 4096 in
  let checked = ref [] in
  Stdlib.List.iteri (fun i (kn, raw) ->
      progress "check" i n_check t2;
      let name = str (Kernames.string_of_kername kn) in
      let kind = str (Driver.global_decl_kind raw) in
      let lits = Stdlib.Option.value ~default:"-" (Stdlib.Hashtbl.find_opt owner_lits name) in
      match timed timeout (fun () ->
          first_failed cfailed (Stdlib.List.map (fun k -> str (Kernames.string_of_kername k)) (Driver.global_decl_refs raw))) with
      | Error e, ms -> let v, r = of_exn e in emit name kind "check" v (r ^ " (reference scan)") ms lits;
        Stdlib.Hashtbl.replace cfailed name name
      | Ok (Some root), ms -> emit name kind "check" "dep-missing" ("dep " ^ root) ms lits;
        Stdlib.Hashtbl.replace cfailed name root
      | Ok None, _ ->
        match timed timeout (fun () -> Driver.survey_check_one tgc sprop univs retro !checked kn raw) with
        | Ok (Some d), ms -> checked := (kn, d) :: !checked; emit name kind "check" "ok" "" ms lits
        | Ok None, ms ->
          emit name kind "check" "reject" (str (Driver.survey_check_reason univs retro !checked kn raw)) ms lits;
          Stdlib.Hashtbl.replace cfailed name name
        | Error e, ms -> let v, r = of_exn e in emit name kind "check" v r ms lits;
          Stdlib.Hashtbl.replace cfailed name name)
    kdecls;
  let t3 = Unix.gettimeofday () in
  summary stderr ~n_import ~n_check ~t_parse:(t1 -. t0) ~t_import:(t2 -. t1) ~t_check:(t3 -. t2);
  exit 0
