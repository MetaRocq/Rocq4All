(* The trusted shell around the extracted pipeline:
     checker.exe [--sprop | --prop] [--rocq | --lean] [--engine=old|lazy|eager]
                 [--bisect] [--reprint] INPUT [OUTPUT]
   reads INPUT, an environment file of the rocq4all dialect of the
   lean4export NDJSON format (export/FORMAT.md) or a Lean export of
   lean4export 3.1 (the dialect is detected from the meta line; --rocq or
   --lean insists on one: a file of the other dialect is DECLINED), runs
   [Driver.run_checker_sprop] (with --sprop, the default: checker flags
   [sprop_checker_flags], SProp and no Prop) or [Driver.run_checker_prop]
   (with --prop: [prop_checker_flags], Prop and no SProp) and, on
   acceptance, writes the printed environment to OUTPUT if given, in the
   rocq4all dialect.  --engine=lazy|eager runs [Driver.run_checker_*_lazy]
   / [_eager] instead: the same [unified_main_bounded] at resources whose
   conversion is the verified value engine (lazy or eager), falling back to
   the default comparator only where the engine answers nothing (WP-V7);
   --engine=old, the default, is the certified comparator.
   [unified_main_bounded_sound] specifies all of them; what is trusted besides is
   this file, [shell.ml] and what [Driver.v] lists.  The definedness
   argument of the entry points is a proof, erased by extraction, which
   evaluates [(import_env s).value __] (a run that does not terminate
   gives no verdict).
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
   the first declaration whose prefix the checker rejects.
   GC policy (WP-KP item 0): before anything else the shell sets Rocq's
   own GC policy (rocq's sysinit/coqinit.ml [set_gc_policy]: a 32 Mword
   minor heap, space_overhead 120), unless OCAMLRUNPARAM is set (then the
   runtime's values are kept, as in coqinit.ml [init_gc]).  It is the same
   for all engines and only a runtime setting: it changes no value the
   extracted code computes, so it adds nothing to what is trusted. *)
open TemplateExportPipeline

(* Rocq's [Coqinit.set_gc_policy] / [init_gc] (sysinit/coqinit.ml). *)
let set_gc_policy () =
  if Sys.getenv_opt "OCAMLRUNPARAM" = None then
    Gc.set { (Gc.get ()) with
             Gc.minor_heap_size = 32*1024*1024 (* 32 Mwords = 256 MB *)
           ; Gc.space_overhead = 120 }

let usage () =
  prerr_endline "usage: checker.exe [--sprop | --prop] [--rocq | --lean] [--engine=old|lazy|eager] [--bisect] [--reprint] INPUT [OUTPUT]\n\
    \  INPUT is a rocq4all NDJSON file (export/FORMAT.md) or a Lean export\n\
    \  of lean4export 3.1; the dialect is detected from the meta line\n\
    \  --sprop    check with sprop_checker_flags (SProp, no Prop; the default)\n\
    \  --prop     check with prop_checker_flags (Prop, no SProp)\n\
    \  --rocq     require the rocq4all dialect (otherwise DECLINED)\n\
    \  --lean     require a Lean export (otherwise DECLINED)\n\
    \  --engine=E conversion by E: old (the certified comparator, the default),\n\
    \             lazy or eager (the verified value engine)\n\
    \  --bisect   on REJECT, report the first rejected declaration\n\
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
  mutable reprint : bool;
  mutable files : string list;
}

let parse_args () =
  let o = { prop = None; engine = None; dialect = None; bisect = false; reprint = false; files = [] } in
  let set_prop b = if o.prop = None then o.prop <- Some b else usage () in
  let set_dialect d = if o.dialect = None then o.dialect <- Some d else usage () in
  let set_engine e = if o.engine = None then o.engine <- Some e else usage () in
  Array.iteri (fun i a ->
      if i > 0 then
        match a with
        | "--sprop" -> set_prop false
        | "--prop" -> set_prop true
        | "--rocq" -> set_dialect ImportUnified.DRocq
        | "--lean" -> set_dialect ImportUnified.DLean
        | "--engine=old" -> set_engine Old
        | "--engine=lazy" -> set_engine Lazy_engine
        | "--engine=eager" -> set_engine Eager_engine
        | "--bisect" -> o.bisect <- true
        | "--reprint" -> o.reprint <- true
        | _ when Stdlib.String.length a > 1 && a.[0] = '-' -> usage ()
        | _ -> o.files <- o.files @ [a])
    Sys.argv;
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
  | Some path -> Out_channel.with_open_bin path (fun oc -> Out_channel.output_string oc text)
  | None -> ()

let run o input output =
  let text = In_channel.with_open_bin input In_channel.input_all in
  let s = Shell.to_bytestring text in
  (* --rocq/--lean: refuse a file detected as the other dialect; a file
     with no meta line goes on to its PARSE ERROR. *)
  (match o.dialect, ImportUnified.detect_dialect s with
   | Some d, Some d' when d <> d' ->
     declined ("INPUT is " ^ dialect_name d' ^ ", not " ^ dialect_name d)
   | _ -> ());
  if o.reprint then begin
    match ImportUnified.reprint s with
    | Some out ->
      let out = Shell.of_bytestring out in
      (match output with Some _ -> write output out | None -> print_string out);
      exit 0
    | None -> verdict "PARSE ERROR" 2
  end;
  let prop = o.prop = Some true in
  let engine = match o.engine with Some e -> e | None -> Old in
  let run = match prop, engine with
    | false, Old -> Driver.run_checker_sprop
    | true, Old -> Driver.run_checker_prop
    | false, Lazy_engine -> Driver.run_checker_sprop_lazy
    | true, Lazy_engine -> Driver.run_checker_prop_lazy
    | false, Eager_engine -> Driver.run_checker_sprop_eager
    | true, Eager_engine -> Driver.run_checker_prop_eager in
  match run s with
  | CheckAccepted out -> write output (Shell.of_bytestring out); verdict "ACCEPT" 0
  | CheckRejected ->
    if o.bisect then begin
      let bisect = match prop, engine with
        | false, Old -> Driver.bisect_sprop
        | true, Old -> Driver.bisect_prop
        | false, Lazy_engine -> Driver.bisect_sprop_lazy
        | true, Lazy_engine -> Driver.bisect_prop_lazy
        | false, Eager_engine -> Driver.bisect_sprop_eager
        | true, Eager_engine -> Driver.bisect_prop_eager in
      match bisect s with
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
  Stdlib.List.iter (fun v ->
      if Sys.getenv_opt v <> None then
        Printf.eprintf "warning: %s is ignored (there is no fuel; the conversion is chosen by --engine)\n%!" v)
    ["METALEAN_FUEL"; "METALEAN_CONVERSION"];
  try run o input output with
  | Stack_overflow -> declined "recursion stack exhausted (raise it with ulimit -s)"
  | Out_of_memory -> declined "out of memory"
  | Sys_error msg -> declined msg
