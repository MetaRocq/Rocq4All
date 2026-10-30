(* The trusted shell around the extracted pipeline:
     checker.exe [--sprop | --prop] [--rocq | --lean] [--engine=old|lazy|eager]
                 [--bisect] [--explain] [--back FILE] [--reprint] INPUT [OUTPUT]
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
   --engine=lazy|eager runs [Driver.streamed_main_lazy] / [_eager] instead:
   [run_unified_main_with] at the verified value engine (lazy or eager),
   whose conversion falls back to the split step only where the engine
   answers nothing; --engine=old, the default, is [run_unified_main] (the
   split step).  [run_unified_main_sound] specifies the default,
   [run_unified_main_with_sound] (the same statement under [forall engine];
   [Driver.streamed_main_lazy_sound], [_eager_sound]) all three.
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
   covered by the theorem.  --bisect and --explain re-run the checker with
   the engine of the run.
   GC policy: before anything else the shell sets Rocq's own GC policy
   (rocq's sysinit/coqinit.ml [set_gc_policy]: a 32 Mword minor heap,
   space_overhead 120), unless OCAMLRUNPARAM is set (then the runtime's
   values are kept, as in coqinit.ml [init_gc]).  It is the same for all
   engines and only a runtime setting: it changes no value the extracted
   code computes, so it adds nothing to what is trusted. *)
open TemplateExportPipeline

(* Rocq's [Coqinit.set_gc_policy] / [init_gc] (sysinit/coqinit.ml). *)
let set_gc_policy () =
  if Sys.getenv_opt "OCAMLRUNPARAM" = None then
    Gc.set { (Gc.get ()) with
             Gc.minor_heap_size = 32*1024*1024 (* 32 Mwords = 256 MB *)
           ; Gc.space_overhead = 120 }

(* Force an extracted partial computation. This erased proof-position dummy
   does not assert Rocq definedness; if execution diverges there is no verdict. *)
let execute computation = computation.Partial.value (Obj.repr ())

let usage () =
  prerr_endline "usage: checker.exe [--sprop | --prop] [--rocq | --lean] [--engine=old|lazy|eager] [--bisect] [--explain] [--back FILE] [--reprint] INPUT [OUTPUT]\n\
    \  INPUT is a rocq4all NDJSON file (export/FORMAT.md) or a Lean export\n\
    \  of lean4export 3.1; the dialect is detected from the meta line\n\
    \  --sprop    check with SProp and no Prop (the default)\n\
    \  --prop     check with Prop and no SProp\n\
    \  --rocq     require the rocq4all dialect (otherwise DECLINED)\n\
    \  --lean     require a Lean export (otherwise DECLINED)\n\
    \  --engine=E conversion by E: old (the split step, the default),\n\
    \             lazy or eager (the verified value engine)\n\
    \  --bisect   on REJECT, report the first rejected declaration\n\
    \  --explain  on ACCEPT of a Lean export, compare it with its read-back\n\
    \  --back FILE  on ACCEPT, write the back-translation (in INPUT's dialect)\n\
    \  --reprint  print INPUT back in its dialect, without checking\n\
    \  OUTPUT     where the checked environment (rocq4all) is written\n\
    exit codes: 0 ACCEPT, 1 REJECT, 2 DECLINED or PARSE ERROR, 3 usage";
  exit 3

type engine = Old | Lazy_engine | Eager_engine

type options = {
  mutable prop : bool option;
  mutable engine : engine option;
  mutable dialect : ImportUnified.dialect option;
  mutable bisect : bool;
  mutable explain : bool;
  mutable reprint : bool;
  mutable back : string option;
  mutable files : string list;
}

let parse_args () =
  let o = { prop = None; engine = None; dialect = None; bisect = false; explain = false; reprint = false;
            back = None; files = [] } in
  let expect_back = ref false in
  let set_prop b = if o.prop = None then o.prop <- Some b else usage () in
  let set_dialect d = if o.dialect = None then o.dialect <- Some d else usage () in
  let set_engine e = if o.engine = None then o.engine <- Some e else usage () in
  Array.iteri (fun i a ->
      if i > 0 && !expect_back then begin
        expect_back := false; o.back <- Some a
      end else if i > 0 then
        match a with
        | "--back" -> if o.back = None then expect_back := true else usage ()
        | "--sprop" -> set_prop false
        | "--prop" -> set_prop true
        | "--rocq" -> set_dialect ImportUnified.DRocq
        | "--lean" -> set_dialect ImportUnified.DLean
        | "--engine=old" -> set_engine Old
        | "--engine=lazy" -> set_engine Lazy_engine
        | "--engine=eager" -> set_engine Eager_engine
        | "--bisect" -> o.bisect <- true
        | "--explain" -> o.explain <- true
        | "--reprint" -> o.reprint <- true
        | _ when Stdlib.String.length a > 1 && a.[0] = '-' -> usage ()
        | _ -> o.files <- o.files @ [a])
    Sys.argv;
  if !expect_back then usage ();
  match o.files with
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
  let tgc = Driver.executable_template_guard in
  let main, engine = match o.engine with
    | None | Some Old -> Driver.streamed_main, TemplateDirectConversionModel.old_engine
    | Some Lazy_engine -> Driver.streamed_main_lazy, Driver.engine_lazy
    | Some Eager_engine -> Driver.streamed_main_eager, Driver.engine_eager in
  match execute (main tgc sprop s) with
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
         (match execute (Driver.explain tgc engine sprop s) with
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
  | CheckRejected ->
    if o.bisect then begin
      match execute (Driver.bisect tgc engine sprop s) with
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

let () =
  set_gc_policy ();
  let o, input, output = parse_args () in
  try run o input output with
  | Stack_overflow -> declined "recursion stack exhausted (raise it with ulimit -s)"
  | Out_of_memory -> declined "out of memory"
  | Sys_error msg -> declined msg
  | Unix.Unix_error (error, call, path) ->
      declined (call ^ " " ^ path ^ ": " ^ Unix.error_message error)
