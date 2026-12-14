"""Install the extracted structural guard in the private Template-first build."""
from pathlib import Path
import sys


def replace_once(path, old, new):
    source = path.read_text()
    if source.count(old) != 1:
        raise ValueError(f"Review structural guard hook {old!r} in {path}")
    path.write_text(source.replace(old, new))


def install(contract):
    guard = Path("TemplateNestedStructuralGuard.ml")
    if not guard.exists():
        raise SystemExit("Rebuild pipeline/checker.exe to extract the structural guard")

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
    # Other driver entry points keep their own guard. Never silently route a
    # guarded invocation through one of those entry points.
    replace_once(Path("main.ml"), "= parse_args () in",
                 """= parse_args () in
  if not o.template_first then declined "structural guard requires --template-first";""")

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
    install(sys.argv[1] == "1")
