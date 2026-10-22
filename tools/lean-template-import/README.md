# Direct Lean export to Template import

This executable reads Lean 4's NDJSON export (format 3.1.0), builds a Template
environment, and runs the extracted Rocq4All environment checker. Proof bodies
reach the checker as exported; an `rfl` proof using unit eta is checked as is.

```text
Lean NDJSON → Template environment → extracted Rocq4All environment checker
```

## Build and run

The importer is part of the extracted pipeline, `pipeline/checker.exe`: the
Lean reader (`export/theories/LeanFormat.v`) and the translation
(`export/theories/LeanQuotient.v`, `LeanTranslate.v`) are Rocq code,
extracted together with the checker.  It replaces the OCaml importer that
used to live here (`lean_export.ml`, `direct_template.ml`, `template_util.ml`,
`quotient_template.ml`, `main.ml`, with `yojson`; see "The old OCaml
importer" below).  Build the theories first (`make` at the top level), then:

```sh
bash tools/lean-template-import/build.sh          # make -C pipeline checker.exe
bash tools/lean-template-import/run.sh export.ndjson
METALEAN_BISECT=1 bash tools/lean-template-import/run.sh export.ndjson
pipeline/checker.exe [--sprop|--prop] [--rocq|--lean] [--bisect] [--reprint] INPUT [OUTPUT]
```

`ROCQ4ALL_SWITCH` selects an opam switch for the build, `ROCQ4ALL_CHECKER`
another executable for `run.sh`.  The checker reads both dialects of the
lean4export 3.1 NDJSON format and detects which one from the meta line: a
Lean export, or the `rocq4all` dialect that the checker itself prints
(`export/FORMAT.md`).  `--lean` or `--rocq` insists on one; a file of the
other dialect is then `DECLINED`.  `--sprop` (the default) checks with
SProp and no Prop, which is what Lean exports need (Lean `Prop` is SProp);
`--prop` checks with Prop and no SProp.  On acceptance the checked
environment is written to OUTPUT, if given, in the `rocq4all` dialect; it
can be checked again (`--rocq`) and prints to the same bytes.
`--reprint` prints INPUT back in its own dialect without checking it
(lean4export's files come back byte for byte).  `--bisect` reports, after
a rejection by the checker, the first declaration whose prefix is rejected.

Verdicts (stdout) and exit codes:

| exit | verdict | meaning |
|---|---|---|
| 0 | `ACCEPT` | the checker accepts the translated environment |
| 1 | `REJECT` | the checker rejects it, or the translation finds the export ill-formed (`rejected: ...` on stderr) |
| 2 | `DECLINED` | unsupported input (`declined: ...` on stderr: mutual or nested inductives, string literals, ...), a file of the other dialect under `--rocq`/`--lean`, an unreadable file, an exhausted stack or memory |
| 2 | `PARSE ERROR` | the file parses in neither dialect |
| 3 | usage | a bad command line (including the old `--fuel`) |

Only the word `ACCEPT` on stdout means that the file was accepted; scripts
must test for it rather than for exit code 0 alone.  `--reprint` exits 0
without checking anything.

There is no fuel and no step budget: the checker runs the bounded checker
at an unbounded fuel (`pipeline/Driver.v`), and the translation runs until
it finishes.  `--fuel` is gone, `METALEAN_FUEL` and `METALEAN_CONVERSION`
are ignored with a warning (there is one conversion).  A run that does not
terminate gives no verdict; the test drivers wrap every run in a timeout
(`R4A_TIMEOUT` seconds, 300 by default) and count a timeout as a failure.
The translation recurses deeply (a `natVal` of 100000 is a chain of 100000
successors): `run.sh` and the test drivers raise the stack limit
(`ulimit -s unlimited`); at the default 8 MB such an input is `DECLINED`
("recursion stack exhausted").

The arena runner's `METALEAN_IMPORT=direct` path called the old executable;
point it at `run.sh` (same arguments, same exit codes).

## What is constructed

* Definitions and axioms retain their exported types; definitions retain their
  bodies, with binder relevance reconstructed from their types.
* Names preserve component boundaries and distinguish numeric components from
  strings. Sparse DAG identifiers are supported.
* Lean `Prop` maps to SProp. Universe-polymorphic declarations are checked at
  abstract positive universes; referenced SProp specializations are generated
  and checked separately. This is specialization of the imported environment,
  not a representation of Lean's sort polymorphism inside Rocq4All.
* A single inductive's parameters, indices, constructor fields, sorts,
  elimination permissions, and record projections are reconstructed. Constructor
  parameters take the shared parameter context's names and types; where Lean's
  types differ (convertibly, e.g. `id Type` for `Type`), a certificate in
  `LeanDirectCtorParams` makes the checker verify the conversion. Record
  projection types follow Rocq's convention: they live under the parameters
  and the record, with earlier fields as its projections.
* Recursors become Template eliminations, with a fixpoint for recursive
  families. Their exported computation rules supply branch bodies. The complete
  constructed definition must check at the exported recursor type. Recursors
  are definitions, never imported as axioms. Every match the importer builds
  (for recursors, projection fallbacks and quotients) carries its scrutinee's
  indices.
* Eta records use projections when interpreting their recursors; empty records
  need no projection. Indexed singleton propositions whose constructor indices
  permute their data fields can instantiate a branch directly from the indices.
  The checker verifies this definition at the original recursor type.
* Projections from ordinary proof structures become eliminations when primitive
  projections are unavailable. Lean's restriction on proof projections after a
  dependent data field is checked before that translation.
* Quotients use the existing importer's one-constructor wrapper and its `mk`,
  `lift`, and proof-valued `ind` interface. All four Type/SProp lift combinations
  are supported, including the nonuniform SProp translation that first obtains
  a proof-valued representative. Each primitive's exported type is checked
  against the canonical interface. Quotient representative projections are
  rejected in source terms.
  `Quot.sound` remains an axiom when the export declares it as an axiom; the
  wrapper does not prove it or generate an additional axiom for it.

Only the environment checker can produce acceptance. Translation and relevance
discovery are unverified (Rocq code ported from the old OCaml importer, with no
theorem) and can refuse inputs; this is not a proved translation from Lean
typing. The kernel's ban on unfolding fixpoints over proofs is unchanged.

## What is proven

The format theorems (`export/theories`) are closed up to the axioms of Rocq's
primitive integers, floats and strings; the pipeline theorems depend in
addition on the checker's assumptions `proof_irrelevance`, `guard_checking`
and `guard_checking_correct`. `export/FORMAT.md` (section 13) lists the
format theorems in full.

* JSON (`ExportJson`): `parse_print_json j rest`,
  `parse_json (print_json j rest) = Some (j, rest)` when `rest` is empty or
  starts with whitespace, and `parse_print_lines js`,
  `parse_lines (print_lines js) = Some js`.
* Terms (`ExportJsonTerm`): `parse_print_term_file t`,
  `exportable t = true -> parse_term_file (print_term_file t) = Some t`.
* Environments of the `rocq4all` dialect (`ExportJsonEnv`):
  `parse_print_env_canon Σ`,
  `exportable_env Σ = true -> parse_env (print_env Σ) = Some (canon_env Σ)`,
  where `canon_env` rebuilds the universe sets from their elements; hence
  `parse_print_env Σ`, the same up to `env_equiv` (equal declarations and
  retroknowledge, universe sets and constraint sets equal as sets). Conversely
  `parse_env_exportable s Σ`, `parse_env s = Some Σ -> exportable_env Σ = true`.
* Lean exports (`LeanFormat`): `parse_print_lean f`,
  `lean_wf f = true -> parse_lean (print_lean f) = Some f`, and
  `parse_lean_wf s f`, `parse_lean s = Some f -> lean_wf f = true`.
* The unified entry (`ImportUnified`): `import_env s` detects the dialect from
  the meta line and no file parses in both (`dialects_disjoint`).
  `import_env_rocq`: `parse_env s = Some Σ -> import_env s ↦ ImportOk Σ`;
  `import_env_lean`: `parse_lean s = Some f -> import_env s ≈ import_lean f`;
  `import_env_parse_error`: a file neither parser accepts imports to
  `ImportParseError`; `import_env_print`:
  `exportable_env Σ = true -> import_env (print_env Σ) ↦ ImportOk (canon_env Σ)`.
* The pipeline (`safechecker/theories/TemplateExportPipeline.v`):
  `unified_main_bounded_sound`, about the extracted program: if
  `unified_main_bounded res fuel s h = CheckAccepted out`, then
  `import_env s ↦ ImportOk raw`, the bounded checker returns a certificate
  `result` for `raw`, and `exported_check raw result Σt out` holds for some
  `Σt`: the certified PCUIC environment is well-formed, keeps the universes
  and retroknowledge of `raw` and reads back to its declarations; `Σt` is its
  Template translation, exportable and related to `raw` declaration by
  declaration; `out = print_env Σt`, and `out` is of the `rocq4all` dialect and
  imports back to `canon_env Σt`, which is `env_equiv` to `Σt`.
  `unified_main_sound` states the same for the unbounded run `unified_main`
  (which searches for fuel), and `unified_main_run` and
  `unified_main_defined_bounded` relate the two runs.

Nothing is proved about the Lean translation: `LeanTranslate` and
`LeanQuotient` are unverified, so the theorems speak about the environment the
translation produced, not about the Lean export it came from. Rejections and
refusals carry no theorem either.

What the executable trusts beyond these theorems is listed in the header of
`pipeline/Driver.v`: among others, it realizes `Parameter infinite_fuel` by
the cyclic natural `let rec f = S f in f`, and it runs the pipeline's
temporary guard checker that always answers guarded.

## Current coverage

This first implementation supports single inductives, ordinary and dependent
recursors, recursive data, records, unit eta, SProp elimination, quotients, and natural
literals up to 100000. Mutually defined inductives, nested inductive encodings,
and string literals are explicitly declined. Legacy text exports are not read.

Kernel restrictions still apply: reduction of recursive `Acc` over proofs is not
changed here, and the Rule K policy differs from Lean's.

## Differences from the old OCaml importer

The port follows the old importer function by function, including OCaml's
evaluation order where it decides which failure is reported first; on every
input of the differential runs below both give the same exit code and,
when both import, the same Template environment, except for:

1. An unknown `quot.kind` is a parse error (2) here, a rejection (1) there.
2. A parse error anywhere in the file is reported (2) before any semantic
   check; the old importer stopped at the first failing line, so a semantic
   rejection (1) on an earlier line won there.
3. The reader checks every field lean4export writes, with its type and its
   known enumeration values (`binderInfo`, `hints`, `safety`, `k`, `isUnsafe`
   as a boolean, ...); the old importer read only the fields it used (so an
   integer `isUnsafe` is a parse error, 2, here and was ignored, 0, there).
   Conversely the old importer also looked for `isUnsafe`/`safety` on records
   that do not have them (`thm`, `safety` on an `axiom`), which is ignored here.
4. `natVal` strings are decimal digits only (OCaml's `int_of_string` also took
   `_`, `0x..` and a sign); numbers beyond OCaml's `int` (ids, `num` name
   components) were errors there and are plain naturals here.
5. No budget: the old importer declined after 10^7 translation steps and ran
   the checker at `--fuel 1000000` (fuel exhaustion was a rejection); here the
   translation and the checker run until they finish.  A stack overflow is
   `DECLINED` (2) in both.

The translation follows the old importer's last version (commit `acd934f5b`),
including its constructor parameters, projection types, match indices and
applied projections; the differential runs below were made against an earlier
version (`72a514d9e`).
The old importer's last version checked with the direct kernel checker
(`check_template_kernel_environment`) by default and with the bounded checker
under `METALEAN_CHECKER=bounded`. Here the bounded checker, at an unbounded
fuel, is the only one: it is the checker of `unified_main_bounded_sound`,
whose certificate relates the checked environment to the imported one
declaration by declaration; the direct checker's soundness theorem
(`check_template_kernel_environment_sound`) has no such relation. The
translation's match indices are what the direct checker needs; the bounded
checker reconstructs them, as it does record projection types.

## Tests

`tests/DirectImport.lean` is the source of the checked-in NDJSON fixture. It
covers an opaque unit inhabitant, empty unit eta, record eta, recursive data
reduction, proof elimination, and indexed SProp elimination with computation.
The test driver also mutates proof bodies, recursor types/rules, declaration
names, and universe parameters to check rejection.
`tests/QuotImport.lean` covers the four quotient lift specializations, their
computation rules, induction, and the exported soundness axiom. Its mutations
check primitive signatures, metadata, and the source elimination interface.
The driver also checks a `natVal` of 100000, the dialect options, that the
output is of the `rocq4all` dialect and re-checks, and the byte-identical
`--reprint` of both fixtures.  A crash, an exit code other than 0, 1, 2, or a
timeout is a failure.

```sh
python3 -I tools/lean-template-import/tests/test_import.py [pipeline/checker.exe]
python3 -I tools/lean-template-import/tests/fuzz.py [pipeline/checker.exe] [--count N] [--seed S]
make -C pipeline test
```

`fuzz.py` runs random well-referenced mutations of the two fixtures (300 each
by default, fixed seed) through the checker and requires exit code 0, 1 or 2
within the timeout. `make -C pipeline test` (`pipeline/run_tests.sh`) runs,
besides the Rocq tests, the Lean fixtures (`pipeline/fixtures/lean`, the two
lean4export files copied from `tests/` and the hand-written `Features.ndjson`)
and the crafted Lean exports of `pipeline/fixtures/lean/crafted` against the
exit codes of their `manifest`, and compares the `--reprint` of the
lean4export files with the files byte for byte (the copies of the fixtures in
`export/theories/LeanTests.v` thus cannot drift).

Add `--tutorial PATH/TO/_build/tests/tutorial` to report the full arena tutorial
comparison, including the unit eta tests `075_typeSingletonRecReduction`,
`108_unitEta1`, and `109_unitEta2`.

With the old OCaml importer, the full run agreed with Lean on **136/141**
tutorial verdicts, with zero disagreements between the two Rocq4All
conversion backends. The differences were the three existing positivity
rejections, the intentional `Acc` reduction rejection, and the existing Rule K
policy difference. All six quotient tests passed; `094_projProp6` was
rejected by the direct importer. (The arena was not available when the port
replaced the old importer; this comparison has not been rerun with
`pipeline/checker.exe`.)

## The old OCaml importer and the differential evidence

The port was compared with the old importer (as of commit `72a514d9e`) run on
the same extracted checker, side by side on every input:

* both fixtures, all mutations of `tests/test_import.py`, and the 30 crafted
  exports now in `pipeline/fixtures/lean/crafted` (natural literals, string
  literals, `mdata`, `imax`/`max`, unbound universes, odd names, `letE`,
  unexported and cyclic references, universe arity, 12/13 universes, axioms,
  unsafe/partial declarations, opaque, a theorem of a type, mutual, nested,
  constructor metadata, the reserved `rec` name): the same exit codes (the
  manifest records them), and the same environment whenever both imported,
  except difference 1 above;
* random mutations of the two fixtures (`fuzz.py`'s generator): several
  thousand during the port (seeds 2, 3, 5 and 6) and, with
  `pipeline/checker.exe` against the rebuilt old importer, 3600 more (seeds
  2026 and 7, 300 and 1500 per fixture): the same exit codes, except
  two inputs that set `isUnsafe` to an integer (difference 3; kept as
  `pipeline/fixtures/lean/crafted/diff_2_{446,547}.ndjson`, expected
  `PARSE ERROR`).

To rebuild the old importer for another comparison (a scratch directory; the
`yojson` 3.0.0 sources, e.g. from `opam source yojson.3.0.0`, at `$Y`; the
theories built in the repository at `$W`), extract the checker without
`ExtrOcamlChar` (the old importer builds bytes as `Byte` constructors):

```coq
(* OldImporter.v, compiled with the -R options of pipeline/Makefile *)
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import config Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateIndCheck TemplateEnvWalk
  TemplateEnvUniverses PCUICUncheckedGuard.
From Stdlib Require Extraction ExtrOcamlBasic ExtrOCamlInt63 ExtrOCamlFloats ExtrOCamlPString.
Set Extraction Output Directory "mc".
Separate Extraction check_template_environment_bounded sprop_checker_flags
  unchecked_guard_checker raw_universes_decl on_udecl_dec check_arities check_block_second
  Ast.lift Ast.mkApps Ast.noccur_between Ast.subst Ast.subst_instance_constr
  Universe.of_level Universe.succ Universe.sup Sort.is_sprop Sort.sort_of_product Sort.sup
  Sort.super AUContext.make UnivConstraint.make UnivConstraintSet.add UnivConstraintSet.empty.
```

then build `yojson`, pack the extraction as `Metalean_checker` with a stub
conversion hook, and link the old sources from git:

```sh
export OCAMLPATH=$W/template-rocq/:$OCAMLPATH; ulimit -s unlimited
mkdir -p y && cd y
printf 'module Common = Yojson__Common\nmodule Codec = Yojson__Codec\nmodule Lexer_utils = Yojson__Lexer_utils\nmodule Basic = Yojson__Basic\nmodule Safe = Yojson__Safe\n' > yojson__.ml
for m in Common Codec Lexer_utils Basic Safe; do
  l=$(echo $m | tr A-Z a-z); cp $Y/$l.ml yojson__$m.ml; [ -f $Y/$l.mli ] && cp $Y/$l.mli yojson__$m.mli; done
printf 'include Yojson__Common\nmodule Safe = Yojson__Safe\n' > yojson.ml
ocamlfind ocamlopt -w -a -no-alias-deps -c yojson__.ml
for m in Common Codec Lexer_utils Basic Safe; do
  [ -f yojson__$m.mli ] && ocamlfind ocamlopt -w -a -open Yojson__ -c yojson__$m.mli
  ocamlfind ocamlopt -w -a -open Yojson__ -c yojson__$m.ml; done
ocamlfind ocamlopt -w -a -c yojson.ml && cd ..
echo 'let report () = ""' > mc/conversion_hook.ml && cd mc
ocamlfind ocamlopt -w -a -package rocq-runtime.kernel -for-pack Metalean_checker -c $(ocamlfind ocamldep -sort *.mli *.ml)
ocamlfind ocamlopt -pack -o ../metalean_checker.cmx $(ocamlfind ocamldep -sort *.ml | sed 's/\.ml/.cmx/g')
cd .. && mkdir -p src && cd src
for f in template_util lean_export quotient_template direct_template main; do
  git -C $W show 72a514d9e:tools/lean-template-import/$f.ml > $f.ml; done
ORDER=$(ocamlfind ocamldep -sort *.ml)
ocamlfind ocamlopt -w -a -I ../y -I .. -package rocq-runtime.kernel,unix -c $ORDER
ocamlfind ocamlopt -I ../y -package rocq-runtime.kernel,unix -linkpkg ../y/yojson__.cmx \
  ../y/yojson__Common.cmx ../y/yojson__Codec.cmx ../y/yojson__Lexer_utils.cmx ../y/yojson__Basic.cmx \
  ../y/yojson__Safe.cmx ../y/yojson.cmx ../metalean_checker.cmx $(echo $ORDER | sed 's/\.ml/.cmx/g') \
  -o ../old-importer.exe
```

`old-importer.exe [--fuel N] [--bisect] INPUT` has the old exit codes (0, 1,
2); compare them with `pipeline/checker.exe INPUT`.  For example
`python3 -I tools/lean-template-import/tests/test_import.py old-importer.exe`
passes the checks that predate the port (the dialect and `--reprint` checks
are new).

To regenerate the fixture with Lean 4.34.1 and lean4export 3.1.0:

```sh
cd tools/lean-template-import/tests
lean -o DirectImport.olean DirectImport.lean
LEAN_PATH=. lean4export DirectImport -- \
  emptyEta opaqueEta pairEta copyNext projectProof readIndexMk > DirectImport.ndjson
lean -o QuotImport.olean QuotImport.lean
LEAN_PATH=. lean4export QuotImport -- \
  liftTypeType liftTypeProp liftPropType liftPropProp liftTypeTypeMk liftPropTypeMk \
  indType indProp soundType soundProp > QuotImport.ndjson
```
