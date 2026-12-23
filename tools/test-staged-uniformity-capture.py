#!/usr/bin/env python3
"""Check the model's primitive-capture fixture against a built uniformity checkout.

Only temporary files are written. Validation acceptance is asserted; core/public
results are reported separately, since this probe does not authorize a checker
merge or assert end-to-end compatibility. Extracted execution is not a Rocq
termination proof.
"""
from pathlib import Path
from checker_layout import project_flags, template_dir
import argparse
import os
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--uniform-worktree", type=Path, required=True)
args = parser.parse_args()
root = args.uniform_worktree.resolve()
model = Path(__file__).resolve().parent.parent
capture_file = model / "setmodel/tests/Legacy/NestedSourceCaptureKernelTests.v"
capture = capture_file.read_text().split("Module PrimitiveCaptureKernelTests.", 1)[1].split("End PrimitiveCaptureKernelTests.", 1)[0]
scratch = tempfile.TemporaryDirectory(prefix="rocq-staged-projection-")
work = Path(scratch.name)
env=os.environ.copy(); env['PATH']='/opt/opam/rocq-dev/bin:'+env['PATH']; env['OCAMLPATH']=str(template_dir(root))
# The comparison checkout can predate the relocation of the runners.
runs = ("TemplateGuardTestRuns" if (root / "guard/Tests/Checker/TemplateGuardTestRuns.v").is_file()
        else "TemplateUniformityPublicTests")
source='''From Stdlib Require Import Extraction ExtrOCamlInt63 ExtrOCamlFloats ExtrOCamlPString.
From MetaRocq.Template Require Import Loader Ast.
From MetaRocq.Utils Require Import utils.
From Partial Require Import Util Partial.
From MetaRocq.SafeChecker Require Import __RUN_MODULE__
  TemplateDeclarationUniformity TemplateDirectKernelEnvironment.
Module PrimitiveCapture.
__CAPTURE_SOURCE__
MetaRocq Quote Recursively Definition quoted := Tree.
Definition environment := fst quoted.
End PrimitiveCapture.

(* The public checker now validates uniformity during positivity checking.
   Exercise the same block check independently on each completed prefix. *)
Fixpoint validate_prefix environment (ds : Ast.Env.global_declarations) : partial bool :=
  match ds with
  | [] => p_ret true
  | (kn, decl) :: prefix =>
    p_bind (validate_prefix environment prefix) (fun ok =>
      if ok then match decl with
      | Ast.Env.ConstantDecl _ => p_ret true
      | Ast.Env.InductiveDecl md => declaration_uniform_block prefix environment kn md
      end else p_ret false)
  end.
Definition validate_declaration_uniformity (env : Ast.Env.global_env) :=
  p_bind (validate_prefix (direct_uniform_environment env) env.(Ast.Env.declarations))
    (fun ok => p_ret (if ok then Some env else None)).
Extraction Language OCaml.
Separate Extraction PrimitiveCapture.environment uniform_nested_core_run uniform_nested_run validate_declaration_uniformity.
'''
(work/'ProjectionExtraction.v').write_text(source.replace('__RUN_MODULE__', runs).replace('__CAPTURE_SOURCE__', capture))
mappings=[]
for folder,ns in [('utils','Utils'),('common','Common'),('pcuic','PCUIC'),('template','Template'),('template','TemplatePCUIC'),('safechecker','SafeChecker')]: mappings+=project_flags(root, folder, ns)
def run(cmd,timeout=60): return subprocess.run(cmd,cwd=work,env=env,check=True,timeout=timeout)
print(work,flush=True)
# Compile the adapter against the actual Common certificate in the other
# checkout, using the exact model-side certificate definition from this tree.
model_source = (model / "setmodel/theories/Legacy/Pipeline/ModelNestedStagedUniformity.v").read_text()
certificate = "Section Certificate.\n" + model_source.split("Section Certificate.", 1)[1].split("Lemma staged_abstraction_certificate", 1)[0] + "End Certificate.\n"
bridge = (model / "tools/fixtures/StagedUniformityBridge.v.in").read_text()
(work / "StagedCertificateBridge.v").write_text(bridge.replace("__CERTIFICATE_DEFINITION__", certificate))
run(["rocq", "compile", "-w", "-register-all", *mappings, str(work / "StagedCertificateBridge.v")])
run(['rocq','compile',*mappings,str(work/'ProjectionExtraction.v')])
(work/'ProjectionSmoke.ml').write_text('''let execute p = p.Partial.value (Obj.repr ())
let report name p = let ok = match execute p with Datatypes.Some _ -> true | Datatypes.None -> false in Printf.printf "%s: %b\\n%!" name ok; ok
let () =
 let raw = ProjectionExtraction.PrimitiveCapture.environment in
 if not (report "staged declaration validation" (ProjectionExtraction.validate_declaration_uniformity raw)) then failwith "primitive capture failed staged validation";
 ignore (report "nested core" (__RUN_MODULE__.uniform_nested_core_run raw));
 ignore (report "nested public" (__RUN_MODULE__.uniform_nested_run raw));
 let next = ref 0 in
 let rec prefixes ds = match ds with
 | Datatypes.Rocq_nil -> ()
 | Datatypes.Rocq_cons (_, tail) -> prefixes tail; incr next;
   ignore (report (Printf.sprintf "nested core prefix %d" !next)
     (__RUN_MODULE__.uniform_nested_core_run { raw with Ast.Env.declarations = ds }))
 in prefixes raw.Ast.Env.declarations
'''.replace('__RUN_MODULE__', runs))
sources=sorted(p.name for p in work.iterdir() if p.suffix in ('.ml','.mli'))
ordered=subprocess.check_output(['ocamldep','-sort',*sources],cwd=work,env=env,text=True).split()
compiler=['ocamlfind','ocamlc','-package','rocq-runtime.kernel','-rectypes']
for item in ordered: run([*compiler,'-w','-a','-c',item])
run([*compiler,'-linkpkg','-o','projection-smoke',*[str(Path(p).with_suffix('.cmo')) for p in ordered if p.endswith('.ml')]])
run([str(work/'projection-smoke')])

scratch.cleanup()
