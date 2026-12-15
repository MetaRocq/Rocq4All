"""Install the extracted structural guard in the private Template-first build."""
from pathlib import Path
import sys


def replace_once(path, old, new):
    source = path.read_text()
    if source.count(old) != 1:
        raise ValueError(f"Review structural guard hook {old!r} in {path}")
    path.write_text(source.replace(old, new))


def install_lists(guard):
    # The ordinary builders need no symbol table. Pass the enclosing one to
    # the list variant so it can resolve and ensure List.rec at its own mask.
    for module, builder in (("LeanTranslate", "build_nested_recursors"),
                            ("LeanMutualTranslate", "build_mutual_recursors")):
        ml = Path(module + ".ml")
        replace_once(ml, "let " + builder + " st env uctx mask i",
                     "let " + builder + " syms st env uctx mask i")
        replace_once(ml, builder + " st env uctx mask",
                     builder + " syms st env uctx mask")
        replace_once(Path(module + ".mli"), "val " + builder + " :",
                     "val " + builder + " : symbols ->")
        replace_once(ml, "smap2 (nested_rec_body i env)",
                     "smap2 (nested_list_rec_body syms mask i env)")
    # Report actual translations and recovered provenance separately. An
    # accepted fixture alone would not reveal a missed lowering opportunity.
    anchor = "let nested_list_rec_body "
    replace_once(Path("LeanTranslate.ml"), anchor, r"""let list_plans = ref 0
let list_rec_plan self own ds result branches element ty =
  let plan = list_rec_plan self own ds result branches element ty in
  (match plan with Some _ -> incr list_plans | None -> ());
  plan
let () = at_exit (fun () -> Printf.eprintf "list-elimination plans=%d\n%!" !list_plans)
""" + anchor)
    anchor = "let rec check_nested_using "
    replace_once(guard, anchor, r"""let list_steps_checked = ref 0
let list_fold_head ds ctx f xs =
  let slot = list_fold_head ds ctx f xs in
  (match slot with Subterm (_, _ :: _) -> incr list_steps_checked | _ -> ());
  slot
let () = at_exit (fun () ->
  Printf.eprintf "list-elimination steps=%d\n%!" !list_steps_checked)
""" + anchor)
    direct = Path("TemplateDirectListGuard.ml")
    entry = "let list_template_guard "
    replace_once(direct, entry, r"""let direct_count = ref 0
let case_count = ref 0
let list_count = ref 0
let rejected = ref 0
let list_guard_route outer ds cofix defs =
  let route = list_guard_route outer ds cofix defs in
  incr (match route with
    | Structural -> direct_count | CasePath -> case_count | Eliminator -> list_count
    | Rejected -> rejected);
  route
let () = at_exit (fun () ->
  Printf.eprintf "structural-guard calls=%d direct=%d case=%d list=%d rejected=%d\n%!"
    (!direct_count + !case_count + !list_count + !rejected)
    !direct_count !case_count !list_count !rejected)
""" + entry)
    replace_once(Path("template_first.ml"), "Driver.executable_template_guard",
                 "TemplateDirectListGuard.list_template_guard")


def install_default(guard):
    # Count successes without re-running either check or changing the extracted
    # short circuit. Include early failures (cofixpoints or mixed relevance).
    entry = "let nested_structural_template_guard "
    replace_once(guard, entry, """let direct_count = ref 0
let nested_count = ref 0
let rejected = ref 0
let count_success counter check ds defs =
  let ok = check ds defs in
  if ok then incr counter;
  ok
let template_structural_fix_guard =
  count_success direct_count template_structural_fix_guard
let nested_structural_fix_guard =
  count_success nested_count nested_structural_fix_guard

""" + entry)
    with guard.open("a") as out:
        out.write("""
let nested_structural_template_guard un decl retro ds cofix ctx defs =
  let ok = nested_structural_template_guard un decl retro ds cofix ctx defs in
  if not ok then incr rejected;
  ok
let () = at_exit (fun () ->
  Printf.eprintf "structural-guard calls=%d direct=%d nested=%d rejected=%d\\n%!"
    (!direct_count + !nested_count + !rejected) !direct_count !nested_count !rejected)
""")
    replace_once(Path("template_first.ml"), "Driver.executable_template_guard",
                 "TemplateNestedStructuralGuard.nested_structural_template_guard")


def install_mixed(mode):
    # Count the actual decision, without rerunning the fold or structural scan.
    path = Path("TemplateMixedGuard.ml")
    if not path.exists():
        raise SystemExit("Re-extract pipeline/Inputs.v for the mixed guard")
    anchor = "let mixed_template_guard "
    replace_once(path, anchor, r"""let ordinary = ref 0
let cases = ref 0
let lists = ref 0
let pending = ref 0
let unsupported = ref 0
let checked_dispatch outer ds defs =
  let r = checked_dispatch outer ds defs in
  incr (match r with Ordinary -> ordinary | ConstructorPath -> cases
       | ListCallback -> lists | Pending -> pending | Unsupported -> unsupported);
  r
let () = at_exit (fun () ->
  Printf.eprintf "mixed-guard mode=MODE calls=%d direct=%d case=%d list=%d rejected=%d pending=%d unsupported=%d\n%!"
    (!ordinary + !cases + !lists + !pending + !unsupported)
    !ordinary !cases !lists (!pending + !unsupported) !pending !unsupported)
""".replace("MODE", mode) + anchor)
    driver = Path("template_first.ml")
    if mode == "enforce":
        replace_once(driver, "TemplateDirectListGuard.list_template_guard",
                     "TemplateMixedGuard.mixed_template_guard")
    else:
        # Keep the existing strict verdict for a full coverage measurement.
        replace_once(driver, "TemplateDirectListGuard.list_template_guard",
                     """(fun un decl retro ds cofix ctx defs ->
          let _ = TemplateMixedGuard.mixed_template_guard un decl retro ds cofix ctx defs in
          TemplateDirectListGuard.list_template_guard un decl retro ds cofix ctx defs)""")


def install(contract, lists, mixed):
    guard = Path("TemplateNestedStructuralGuard.ml")
    if not guard.exists():
        raise SystemExit("Rebuild pipeline/checker.exe to extract the structural guard")

    # Other driver entry points keep their own guard. Never silently route a
    # guarded invocation through one of those entry points.
    replace_once(Path("main.ml"), "= parse_args () in",
                 """= parse_args () in
  if not o.template_first then declined "structural guard requires --template-first";""")

    replace_once(Path("template_first.ml"), "Driver.template_first_check sprop",
                 "Driver.template_first_check_with_guard Driver.executable_template_guard sprop")
    if lists:
        install_lists(guard)
        if mixed != "off":
            install_mixed(mixed)
    else:
        install_default(guard)

    if contract:
        path = Path("LeanTranslate.ml")
        src = path.read_text()
        # One branch builder for ordinary recursors and one shared by
        # nested and mutual recursors. Leave other applications alone.
        old = "(app rhs\n"
        if src.count(old) != 2:
            raise ValueError("Review ordinary and nested recursor rule applications")
        path.write_text(src.replace(old,
            "(TemplateConversionDeltaHeights.TemplateDeltaHeights.beta_apply rhs\n"))


if __name__ == "__main__":
    install(sys.argv[1] == "1", sys.argv[2] == "1", sys.argv[3] if len(sys.argv) > 3 else "off")
