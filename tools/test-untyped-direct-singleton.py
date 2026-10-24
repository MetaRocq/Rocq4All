#!/usr/bin/env python3
"""Extract and test the experimental singleton runner without the split evaluator."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--switch", default="rocq-dev")
args = parser.parse_args()
root = Path(__file__).resolve().parent.parent
prefix = ["opam", "exec", f"--switch={args.switch}", "--"]
env = os.environ.copy()
env["OCAMLPATH"] = str(root / "template-rocq") + (":" + env["OCAMLPATH"] if env.get("OCAMLPATH") else "")

with tempfile.TemporaryDirectory(prefix="rocq4all-direct-singleton-") as scratch:
    work = Path(scratch)
    source = work / "DirectSingletonExtraction.v"
    source.write_text('''From Stdlib Require Import Extraction ExtrOCamlInt63 ExtrOCamlFloats ExtrOCamlPString.
From MetaRocq.UntypedSafeChecker Require Import UntypedDirectConversion UntypedDirectConversionTests.
From MetaRocq.SafeChecker Require Import PCUICComponentRefutationTests TemplateConversion.
Definition nested := direct_singleton_compare component_singleton_context direct_nested_case component_identity.
Definition nested_right := direct_singleton_compare component_singleton_context component_identity direct_nested_case.
Definition failed := direct_singleton_compare component_failed_guard_two_values component_failed_guard_case
  (component_stuck_case (PCUICAst.tRel 2)).
Extraction Language OCaml.
Separate Extraction nested nested_right failed.
''')
    mappings = []
    for folder, namespace in [("utils", "Utils"), ("common", "Common"), ("pcuic", "PCUIC"),
                              ("template-rocq", "Template"), ("template-pcuic", "TemplatePCUIC"),
                              ("export", "Export"), ("safechecker", "SafeChecker"),
                              ("UntypedSafeChecker", "UntypedSafeChecker")]:
        mappings += ["-R", str(root / folder / "theories"), f"MetaRocq.{namespace}"]
    subprocess.run([*prefix, "rocq", "compile", *mappings, str(source)], cwd=work, env=env, check=True)
    # Importing request descriptors is harmless. No split evaluator may be
    # reachable in the extraction dependency closure of the new entry point.
    for path in work.glob("*.ml"):
        if "TemplateSplit" in path.read_text():
            raise SystemExit(f"Unexpected split evaluator dependency: {path.name}")
    (work / "Smoke.ml").write_text('''open DirectSingletonExtraction
let check name expected p =
  if p.Partial.value (Obj.repr ()) <> Datatypes.Some expected then failwith name;
  Printf.printf "PASS %s\\n%!" name
let () =
  check "nested singleton guard on the left" true nested;
  check "nested singleton guard on the right" true nested_right;
  check "failed guard and distinct stuck branches" false failed
''')
    sources = sorted(p.name for p in work.iterdir() if p.suffix in (".ml", ".mli"))
    ordered = subprocess.check_output([*prefix, "ocamldep", "-sort", *sources], cwd=work, env=env, text=True).split()
    compiler = [*prefix, "ocamlfind", "ocamlc", "-package", "rocq-runtime.kernel", "-rectypes"]
    for item in ordered:
        subprocess.run([*compiler, "-w", "-a", "-c", item], cwd=work, env=env, check=True)
    objects = [str(Path(item).with_suffix(".cmo")) for item in ordered if item.endswith(".ml")]
    subprocess.run([*compiler, "-linkpkg", "-o", "singleton-smoke", *objects], cwd=work, env=env, check=True)
    subprocess.run([str(work / "singleton-smoke")], cwd=work, env=env, check=True)
    print(f"Compiled {len(ordered)} OCaml files; no split evaluator dependency.")
