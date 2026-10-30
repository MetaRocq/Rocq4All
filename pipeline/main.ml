(* The trusted shell around the extracted pipeline:
     checker.exe [--sprop | --prop] [--rocq | --lean] [--bisect] [--explain]
                 [--back FILE] [--reprint] INPUT [OUTPUT]
   reads INPUT, an environment file of the rocq4all dialect of the
   lean4export NDJSON format (export/FORMAT.md) or a Lean export of
   lean4export 3.1 (the dialect is detected from the meta line; --rocq or
   --lean insists on one: a file of the other dialect is DECLINED), runs
   [Driver.streamed_main], proved equal to [TemplateNestedExportPipeline.run_unified_main],
   with the partial nested kernel checker
   ([run_template_nested_kernel_environment]) at sprop = true (--sprop, the
   default: SProp and no Prop) or false (--prop: Prop and no SProp), and the
   Template guard [Driver.executable_template_guard]
   (recursive-block shape is checked, termination and productivity are not), and,
   on acceptance, writes the printed environment to OUTPUT if given, in the
   rocq4all dialect.  The verdict is the checker's, in
   both dialects; the round trip of an admissible input is proved
   ([TemplateRocqRoundtrip], [TemplateLeanRoundtrip]).  On ACCEPT the
   shell reports on stderr whether a rocq4all INPUT is plain (the checked
   environment has its declarations with their types) or admissible (it
   is INPUT up to the erasure) ([Driver.plain_report]), and whether a Lean
   INPUT is admissible ([Driver.lean_report], [LeanAdmissible]); this is a
   remark, not a verdict.
   [run_unified_main_sound] specifies it; what is trusted besides is this
   file, [shell.ml] and what [Driver.v] lists. The shell forces the extracted
   partial computation; a run that does not terminate gives no verdict.
   Verdicts on stdout and exit codes:
     ACCEPT       0
     REJECT       1  the checker rejects, or the translation of a Lean
                     export finds it ill-formed (message on stderr)
     DECLINED     2  the translation refuses the input (unsupported, message
                     on stderr), the file is not of the dialect asked for, the
                     input cannot be read, or the stack or the memory is
                     exhausted
     PARSE ERROR  2  the file parses in neither dialect
     usage        3
   --reprint prints INPUT back in its own dialect (to OUTPUT, or stdout),
   exit 0, or PARSE ERROR (2).  --bisect, on REJECT by the checker, reports
   the first declaration whose prefix the checker rejects.  --explain, on
   ACCEPT of a Lean export, compares the read-back of the checked
   environment with the normal form of INPUT ([Driver.explain]) and
   reports on stderr that they agree, or the first declaration that
   differs (the two declarations in normal form, or the declaration of the
   checked environment that does not read back); this is diagnostics, a
   test of the proof on an admissible input, and does not change the
   verdict.  --back FILE, on ACCEPT, writes the back-translation of the
   checked environment ([Driver.back_of]) to FILE, in the dialect of INPUT
   (for a Lean export, a lean4export 3.1 file); it is diagnostics, not
   covered by the theorem. *)
open TemplateExportPipeline

(* Force an extracted partial computation. This erased proof-position dummy
   does not assert Rocq definedness; if execution diverges there is no verdict. *)
let execute computation = computation.Partial.value (Obj.repr ())

let usage () =
  prerr_endline "usage: checker.exe [--sprop | --prop] [--rocq | --lean] [--bisect] [--explain] [--back FILE] [--reprint] [--natlit-stats] INPUT [OUTPUT]\n\
    \       checker.exe --survey [--sprop | --prop] [--timeout SECS] INPUT\n\
    \       checker.exe --verify-ops [--sprop | --prop] [--timeout SECS] INPUT\n\
    \  INPUT is a rocq4all NDJSON file (export/FORMAT.md) or a Lean export\n\
    \  of lean4export 3.1; the dialect is detected from the meta line\n\
    \  --sprop    check with SProp and no Prop (the default)\n\
    \  --prop     check with Prop and no SProp\n\
    \  --rocq     require the rocq4all dialect (otherwise DECLINED)\n\
    \  --lean     require a Lean export (otherwise DECLINED)\n\
    \  --bisect   on REJECT, report the first rejected declaration\n\
    \  --explain  on ACCEPT of a Lean export, compare it with its read-back\n\
    \  --back FILE  on ACCEPT, write the back-translation (in INPUT's dialect)\n\
    \  --reprint  print INPUT back in its dialect, without checking\n\
    \  --natlit-stats  on exit, print the Nat literal counters on stderr\n\
    \             (natlit-stats: op_hits=N cap_hits=M)\n\
    \  OUTPUT     where the checked environment (rocq4all) is written\n\
    \  --survey   per-declaration diagnostics of a Lean export, no verdict:\n\
    \             a TSV line per declaration on stdout, a summary on stderr\n\
    \             (pipeline/survey.ml); --timeout SECS per run (default 30);\n\
    \             the last columns count Nat literal op/cap hits per line\n\
    \  --verify-ops  diagnostic, no verdict (exit 0): import and check a Lean\n\
    \             export as --survey does, then check the body of each\n\
    \             Nat-tagged constant against its equation set, its own hook\n\
    \             disabled (TemplateDirectNatOps.v): a line per constant on\n\
    \             stdout (role, name, verified | unverified(reason) |\n\
    \             no-equations | declined(reason), ms), a count on stderr\n\
    \  --probe-conv  diagnostic, no verdict (exit 0): as --verify-ops, then the\n\
    \             natlit S8b conversion probes (TemplateDirectNatProbes.v)\n\
    exit codes: 0 ACCEPT, 1 REJECT, 2 DECLINED or PARSE ERROR, 3 usage";
  exit 3

type options = {
  mutable prop : bool option;
  mutable dialect : ImportUnified.dialect option;
  mutable bisect : bool;
  mutable explain : bool;
  mutable reprint : bool;
  mutable back : string option;
  mutable survey : bool;
  mutable verify_ops : bool;
  mutable probe_conv : bool;
  mutable timeout : float option;
  mutable natlit_stats : bool;
  mutable files : string list;
}

let parse_args () =
  let o = { prop = None; dialect = None; bisect = false; explain = false; reprint = false;
            back = None; survey = false; verify_ops = false; probe_conv = false; timeout = None; natlit_stats = false; files = [] } in
  let expect_back = ref false and expect_timeout = ref false in
  let expect_shard = ref None in
  let shard_arg flag v =
    let split v = match Stdlib.String.rindex_opt v ':' with
      | Some k -> Stdlib.String.sub v 0 k, Stdlib.String.sub v (k + 1) (Stdlib.String.length v - k - 1)
      | None -> usage () in
    match flag with
    | "--check-range" ->
      (match split v with
       | a, b -> (match int_of_string_opt a, int_of_string_opt b with
           | Some a, Some b when 0 <= a && a < b -> Survey.check_range := Some (a, b)
           | _ -> usage ()))
    | "--check-prefix" -> Survey.check_prefix := Some v
    | "--check-refs" -> Survey.check_refs := Some v
    | "--check-only" -> Survey.check_only := Some (Survey.read_names v)
    | _ -> (match split v with
        | dir, k -> (match int_of_string_opt k with
            | Some k when k > 0 -> Survey.check_claim := Some (dir, k)
            | _ -> usage ())) in
  let set_prop b = if o.prop = None then o.prop <- Some b else usage () in
  let set_dialect d = if o.dialect = None then o.dialect <- Some d else usage () in
  Array.iteri (fun i a ->
      if i > 0 && !expect_back then begin
        expect_back := false; o.back <- Some a
      end else if i > 0 && !expect_timeout then begin
        expect_timeout := false;
        match float_of_string_opt a with
        | Some t when t > 0. -> o.timeout <- Some t
        | _ -> usage ()
      end else if i > 0 && !expect_shard <> None then begin
        shard_arg (Stdlib.Option.get !expect_shard) a; expect_shard := None
      end else if i > 0 then
        match a with
        | "--check-range" | "--check-prefix" | "--check-refs" | "--check-claim" | "--check-only" -> expect_shard := Some a
        | "--back" -> if o.back = None then expect_back := true else usage ()
        | "--sprop" -> set_prop false
        | "--prop" -> set_prop true
        | "--rocq" -> set_dialect ImportUnified.DRocq
        | "--lean" -> set_dialect ImportUnified.DLean
        | "--bisect" -> o.bisect <- true
        | "--explain" -> o.explain <- true
        | "--reprint" -> o.reprint <- true
        | "--survey" -> o.survey <- true
        | "--verify-ops" -> o.survey <- true; o.verify_ops <- true
        | "--probe-conv" -> o.survey <- true; o.verify_ops <- true; o.probe_conv <- true
        | "--natlit-stats" -> o.natlit_stats <- true
        | "--timeout" -> if o.timeout = None then expect_timeout := true else usage ()
        | _ when Stdlib.String.length a > 1 && a.[0] = '-' -> usage ()
        | _ -> o.files <- o.files @ [a])
    Sys.argv;
  if !expect_back || !expect_timeout || !expect_shard <> None then usage ();
  if o.timeout <> None && not o.survey then usage ();
  match o.files with
  | [input] when o.survey -> o, input, None
  | _ when o.survey -> usage ()
  | [input] -> o, input, None
  | [input; output] -> o, input, Some output
  | _ -> usage ()

let dialect_name = function
  | ImportUnified.DRocq -> "the rocq4all dialect"
  | ImportUnified.DLean -> "a Lean export"

let verdict word code = print_endline word; exit code

let declined msg = prerr_endline ("declined: " ^ msg); verdict "DECLINED" 2

let write output text =
  match output with
  | Some path -> Out_channel.with_open_bin path (fun oc -> Byte_string.output oc text)
  | None -> ()

let run o input output =
  if o.natlit_stats then
    at_exit (fun () ->
        Printf.eprintf "natlit-stats: op_hits=%d cap_hits=%d\n%!"
          (Natlit_glue.op_hits ()) (Natlit_glue.cap_hits ()));
  let s = Byte_string.read_snapshot input in
  (* --rocq/--lean: refuse a file detected as the other dialect; a file
     with no meta line goes on to its PARSE ERROR. *)
  (match o.dialect, ImportUnified.detect_dialect s with
   | Some d, Some d' when d <> d' ->
     declined ("INPUT is " ^ dialect_name d' ^ ", not " ^ dialect_name d)
   | _ -> ());
  if o.reprint then begin
    match ImportUnified.reprint s with
    | Some out ->
      (match output with Some _ -> write output out | None -> Byte_string.output stdout out);
      exit 0
    | None -> verdict "PARSE ERROR" 2
  end;
  let sprop = o.prop <> Some true in
  (* P7, the trust gap: a constant with a Nat role is computed natively on
     literals, its body is never compared with the operation.  Survey mode
     imports declaration by declaration and prints its own trust line in
     the survey summary (survey.ml). *)
  if not o.survey then
    (match Driver.nat_ops_registered s with
     | Some n when Shell.int_of_nat n > 0 ->
       Printf.eprintf "trust: %d Nat-op constant(s) registered; on literals the checker computes \
                       the 14 Lean kernel Nat ops (and Nat.pred) natively: their bodies are trusted, \
                       not verified\n%!" (Shell.int_of_nat n)
     | _ -> ());
  if o.survey then
    Survey.run ~verify_only:o.verify_ops ~probe_conv:o.probe_conv Driver.executable_template_guard sprop
      (Stdlib.Option.value ~default:30. o.timeout) s;
  let tgc = Driver.executable_template_guard in
  match execute (Driver.streamed_main tgc sprop s) with
  | CheckAccepted out ->
    write output out;
    (match Driver.plain_report s with
     | Some (true, _) ->
       prerr_endline "plain: the checked environment has the input's declarations with the input's types"
     | Some (false, true) ->
       prerr_endline "not plain, admissible: the checked environment is the input up to the erasure; \
                      some types are changed by the checker's view (casts, eta-expanded heads)"
     | Some (false, false) ->
       prerr_endline "not plain, not admissible: a constructor is changed by the checker's view; \
                      the checked environment is the input up to the erasure once constructors name their block"
     | None ->
       let lean = Driver.lean_report s in
       (match lean with
        | Some true -> prerr_endline "admissible: the round trip is proved (lean_roundtrip_proved)"
        | Some false ->
          prerr_endline "not admissible: the round trip is not proved for this input \
                         (lean_admissible, export/FORMAT.md section 15)"
        | None -> ());
       if o.explain && lean <> None then
         (match execute (Driver.explain tgc sprop s) with
          | None -> prerr_endline "agrees: the checked environment is the input up to the normal form"
          | Some ((name, input), checked) ->
            Printf.eprintf "First differing declaration: %s\n  input:\n%s  checked:\n%s%!"
              (Shell.of_bytestring name) (Shell.of_bytestring input) (Shell.of_bytestring checked)));
    (match o.back with
     | Some path ->
       (match Driver.back_of s out with
        | Some b -> write (Some path) b
        | None -> prerr_endline "back: no back-translation (possible only for a Lean export that is not admissible)")
     | None -> ());
    verdict "ACCEPT" 0
  | CheckRejected when Natlit_glue.cap_hits () > 0 ->
    (* Over the cap the Nat hook gives up ([nat_cap_declined]), which the
       checker sees as a failed conversion: a REJECT after a cap hit may be
       caused by the cap, so the verdict is withheld.  Conservative: only a
       REJECT becomes DECLINED, never an ACCEPT.  A decline channel through
       the checker is WP3 work. *)
    declined (Printf.sprintf "natlit cap: the checker rejected after %d Nat operation(s) over the cap; \
                              the REJECT is withheld (DECLINED, never ACCEPT)" (Natlit_glue.cap_hits ()))
  | CheckRejected ->
    if o.bisect then begin
      match execute (Driver.bisect tgc sprop s) with
      | Some (k, name) ->
        Printf.eprintf "First failing declaration #%d: %s\n%!"
          (Shell.int_of_nat k) (Shell.of_bytestring name)
      | None -> prerr_endline "bisect: no failing prefix found"
    end;
    verdict "REJECT" 1
  | CheckImportRejected msg ->
    prerr_endline ("rejected: " ^ Shell.of_bytestring msg); verdict "REJECT" 1
  | CheckDeclined msg -> declined (Shell.of_bytestring msg)
  | CheckParseError -> verdict "PARSE ERROR" 2

(* Rocq's [Coqinit.set_gc_policy] / [init_gc] (sysinit/coqinit.ml), as on
   speed-base: a 32 Mword minor heap, space_overhead 120, unless
   OCAMLRUNPARAM is set.  A runtime setting only. *)
let set_gc_policy () =
  if Sys.getenv_opt "OCAMLRUNPARAM" = None then
    Gc.set { (Gc.get ()) with
             Gc.minor_heap_size = 32*1024*1024 (* 32 Mwords = 256 MB *)
           ; Gc.space_overhead = 120 }

let () =
  set_gc_policy ();
  let o, input, output = parse_args () in
  try run o input output with
  | Stack_overflow -> declined "recursion stack exhausted (raise it with ulimit -s)"
  | Out_of_memory -> declined "out of memory"
  | Sys_error msg -> declined msg
  | Unix.Unix_error (error, call, path) ->
      declined (call ^ " " ^ path ^ ": " ^ Unix.error_message error)
