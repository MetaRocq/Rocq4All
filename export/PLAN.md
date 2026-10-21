# Implementation plan: unified Rocq/Lean importer over lean4export 3.1 NDJSON

Revision of `unified-import-design.md` after review; incorporates the user's decisions:
no user-facing fuel (bounded checker extracted at `infinite_fuel`; translator via Partial), fresh branch from
`origin/fully-annotated-syntax` with cherry-picks preferring upstream, and all review
corrections (sort swap, shared `proj`, memoized names/levels, `N` numbers, line-at-a-time
run, exit codes 0/1/2/3, executable `pipeline/checker.exe`, tests, spec document, output
re-import corollary, lenient `binderInfo`/`nondep`).

Overall status: done (WP0-WP10), except the optional WP11 (see its status).

Repository: `/home/yannick/research/computation/Rocq4All` (toolchain: opam switch
`plazy-dev`, Rocq 9.4). Reference sources used below:
- lean4export 3.1: `/home/yannick/research/repro/lean4export/{Export.lean,Export/Parse.lean,format_ndjson.md}`
  (NOT `/home/yannick/research/lean4export`, which is the old text format).
- Lean JSON printer: `~/.elan/toolchains/leanprover--lean4---v4.34.1/src/lean/Lean/Data/Json/Printer.lean`.
- Upstream translator: `git show origin/fully-annotated-syntax:tools/lean-template-import/<file>`.
- Current verified export: worktree `.claude/worktrees/export-roundtrip`, `export/theories/*.v`,
  `safechecker/theories/TemplateExport{Support,Pipeline}.v`, `pipeline/`.

Global rules for every work package: no new `Admitted`/`Axiom` (the only axioms are the
pre-existing `assumed_*`/`assumed_prop_*` hypotheses in `TemplateQuoteCheck.v`); `make`
(top level) and `make -C pipeline test` green; theorems are ONLY about parsing/printing,
the unified entry point, and the pipeline soundness restated for it. The Lean->Template
translation is unverified; acceptance is decided by the checker alone.

---------------------------------------------------------------------------------------
## 0. Fuel policy (user's final decision)

- Executable: the bounded checker at `infinite_fuel`, exactly as `pipeline/Driver.v` does
  today (`Parameter infinite_fuel : nat. Extract Constant infinite_fuel => "let rec f = Datatypes.S f in f".`):
  one run, no restarts, no `--fuel`/`METALEAN_FUEL`/budget option anywhere. `search_fuel`
  is NOT extracted (too slow: it re-runs the bounded checker at fuel 0, 1, 2, ...).
- Theorems: `unified_main_bounded res fuel s` is stated and proved sound for EVERY fuel
  (`unified_main_bounded_sound`), so the theorem covers exactly the extracted program at
  `infinite_fuel` (a terminating run peels finitely many `S`, see the comment in
  `pipeline/Driver.v`). The fuel-free `unified_main res s : partial checker_outcome` (built
  on upstream's `TemplateUnboundedChecker.check_template_environment`, i.e.
  `FuelSearch.search_fuel` over the bounded checker) is kept as the proof-level statement
  with `hasdef` (`↦`), exactly like today's `checker_main`, together with the existing
  bounded-implies-defined link (`unified_main_run`, via `check_template_environment_defined`)
  and `unified_main_sound`; it is not extracted.
- Translator (WP8): written with the Partial library (`orec` call trees run by
  `PartialFixpoint.computational_pfix`), no fuel, no budget. Verified to extract to plain
  recursion: `computational_image` is a `Wf.Fix` (the `Acc` argument built by
  `Acc_intro_generator 1000 (wf_partial f)` is erased, leaving `let rec`), and `orec_inst`
  (`Partial/PFix.v:189`, an Equations fixpoint structural in the `orec` tree whose other
  arguments are proofs) becomes a plain recursive interpreter: `o_ret v` returns `v`,
  `o_rec x k` calls the recursive function on `x` and continues with `k`. No restarts.
  WP8's first acceptance step is to inspect the extracted `.ml` for `computational_image`
  and `orec_inst` and confirm they are two `let rec`s with erased proof arguments (`__`);
  if that fails, fall back to structural `fuel` arguments run at `infinite_fuel` (no
  user-facing change).
- Semantics: with `infinite_fuel` a checker rejection is reported as REJECT when the bounded
  checker returns `None` (as today); a run may also not terminate (e.g. a looping `whnf` in
  the translator on a pathological input, formerly caught by upstream's 10M-tick budget), which
  the harnesses treat as REJECT by timeout (`timeout 300` in `pipeline/run_tests.sh`;
  `TimeoutExpired` in `test_import.py`). `--bisect` is kept (it only needs the bounded checker).
- Verdict comparison (E3): upstream ran at `--fuel 1000000`. Acceptance for WP8/WP10 is the
  same exit code as upstream on every fixture and mutation of `test_import.py`; for the arena
  tutorial (not available on this machine), run both when possible and LIST every
  difference; differences can only be inputs upstream rejected by fuel exhaustion or budget
  (we accept, reject at a deeper fuel, or time out). Record the list in the WP10 commit message.

---------------------------------------------------------------------------------------
## WP0. Fresh branch from upstream and cherry-picks (gate before any format work)

### Facts
- Merge base `5e363ba56`; upstream `origin/fully-annotated-syntax` is 48 commits ahead
  (305 files, +65k/-34k; `eee8c9142` regrouped the direct checker into 16 files,
  deleting `TemplateConversionComparison.v` and `TemplateConversionSyntactic.v`;
  `safechecker/_RocqProject.in` was rewritten).
- Our 13 commits (oldest first):
  1. `d977c50fe` TemplateExportSupport.v (+ `_RocqProject.in` line)
  2. `267bd13b4` export/: tokens, codecs, atoms, term round trip (new files only)
  3. `19a15adda` export/: environments (new files only)
  4. `63fc377ba` export/: env_equiv decision, ExportTests (export/ only)
  5. `6f8bea1eb` export/: doc (export/ only)
  6. `0b29f8286` export/: review fixes (export/ only)
  7. `7e401ca0a` "Make the Template environment checker extractable" (22 shared files)
  8. `78816df03` safechecker depends on export (Makefile, configure.sh, `_RocqProject.in`, TemplateExportSupport.v)
  9. `a31ad2d13` TemplateExportPipeline.v (+ `_RocqProject.in` line)
  10. `c13569af6` pipeline/ (+ top Makefile)
  11. `891922268` .gitignore
  12. `6f092394b` TemplateQuoteCheck.v + template-rocq/src/quoter.ml
  13. `3f78d347e` pipeline/ only
- Files changed on BOTH sides (conflict candidates): `pcuic/theories/Conversion/PCUICComputationalNormalComparison.v`,
  `pcuic/theories/PCUICCumulativitySpec.v`, `pcuic/theories/PCUICCumulSize.v`,
  `pcuic/theories/Typing/PCUICContextConversionTyp.v`, `pcuic/theories/Typing/PCUICWeakeningEnvTyp.v`,
  `safechecker/_RocqProject.in`, `safechecker/theories/PCUICPositivityCheck.v`,
  `safechecker/theories/PCUICSafeConversionAttemptProperties.v`, `safechecker/theories/PCUICSafeConversionView.v`,
  `safechecker/theories/TemplateConversionComparison.v` (deleted upstream),
  `safechecker/theories/TemplateConversionSyntactic.v` (deleted upstream),
  `safechecker/theories/TemplateEnvUniverses.v`, `safechecker/theories/TemplateFixpointCompleteness.v`,
  `safechecker/theories/TemplateQuoteCheck.v`, `safechecker/theories/TemplateRecursiveAliasPositivityTests.v`,
  `template-rocq/src/quoter.ml`. All but `_RocqProject.in`, `TemplateQuoteCheck.v` and
  `quoter.ml` are touched only by commit 7 on our side.

### Procedure
```
git fetch origin
git switch -c unified-import origin/fully-annotated-syntax
# Pass 1: everything except commit 7, in order
git cherry-pick d977c50fe 267bd13b4 19a15adda 63fc377ba 6f8bea1eb 0b29f8286 \
                78816df03 a31ad2d13 c13569af6 891922268 6f092394b 3f78d347e
```
Expected conflicts and resolutions (in a cherry-pick, `--ours` = upstream HEAD, `--theirs` = our commit):
- `d977c50fe`, `78816df03`, `a31ad2d13` on `safechecker/_RocqProject.in`: take upstream's
  file (`git checkout --ours`) and add by hand: `-R ../export/theories MetaRocq.Export`
  after the other `-R` lines; `theories/TemplateExportSupport.v` and
  `theories/TemplateExportPipeline.v` right after `theories/TemplateUnboundedChecker.v`
  (line ~146 upstream; Pipeline imports UnboundedChecker, Support imports IndCheck).
- `78816df03`/`c13569af6` on top-level `Makefile`, `configure.sh`: upstream did not touch
  them; expect clean.
- `6f092394b` on `template-rocq/src/quoter.ml`: upstream renamed `Names.KNset` ->
  `Names.KerName.Set` (lines ~499-525) and `Q.quote_ident (Names.Label.to_id proj)` ->
  `Q.quote_ident proj` (line ~441); our hunk replaces `universes_of_mib` (lines ~487-497)
  whose trailing context touches the renamed lines. Resolve: keep upstream's renames and
  our new `universes_of_mib` body verbatim. `TemplateQuoteCheck.v`: upstream inserted two
  `Require` names and `quoted_guard_annotations` above `quoted_resources`; our additions
  (`assumed_prop_*`, `quoted_prop_resources`, universe tests at EOF) should apply
  cleanly; if not, keep both.
- Compile check after pass 1 may fail in `TemplateExportSupport.v`/`TemplateExportPipeline.v`
  against upstream's new checker (e.g. names in `TemplateIndCheck`, projection/elim
  changes). Fix forward; the `destruct result as [Σ [[[[wfΣ] huniv] hretro] hdecls]]`
  pattern matches both the `×` and the `/\` shape of `checked_global_env`.

Pass 2: redo commit 7 by hand against upstream (do NOT cherry-pick it; its 22 hunks are
mechanical `×`->`/\` rewrites whose targets moved). Use `git show 7e401ca0a` as the
reference. Method: build, then run `make -C pipeline` (extraction of
`check_template_environment_bounded`); every "singleton inductive at Prop" extraction
error names the site to rewrite. Known required sites (all still `×` upstream, verified):
- `pcuic/theories/PCUICCumulativitySpec.v` `cumul_mfixpoint` tail
  (`d.(rarg) = d'.(rarg) /\ eq_binder_annot .. /\ cmp_sort ..`), `cumul_mfixpoint_impl`, the two
  `CumulSpec0IndAll` cases;
- restatements of that tail (`git grep "d.(rarg) = d'.(rarg) ×"` upstream):
  `Conversion/PCUICComputationalNormalComparison.v`, `Conversion/PCUICNormalFixCongruenceComplete.v`
  (new upstream), `Conversion/PCUICNormalSound.v`, `PCUICAlphaAdmissible.v`, `PCUICCumulSize.v`,
  `PCUICEquality.v` (new), `Typing/PCUICCompletion.v`, `Typing/PCUICWeakeningEnvTyp.v`,
  `safechecker/theories/PCUICArityTypingTransport.v`, `PCUICConstantEnvironmentTransport.v` (new),
  `PCUICConversionCongruence.v`, plus the Template conversion group files that absorbed
  the two deleted files (`TemplateConversionAgreements.v`, `TemplateConversionComparisonRanks.v`,
  `TemplateConversionSplitTypes.v`; grep `definition_body_relation`/`comp_mfix_comparison`);
- `safechecker/theories/PCUICPositivityCheck.v` `check_block_occurrence` (and its destructs);
- `safechecker/theories/PCUICSafeConversionView.v` `binder_sorts_agree`, `congruence_app/prod`,
  `computational_head_certificate`, `view_head_step`, `typed_head_stepper`,
  `lift_guarded_head_step`, `guarded_search_result`, `singleton_guard_typing/problem/certificates`,
  `singleton_contraction_certificate`; `PCUICSafeConversionAttemptProperties.v:750` (`.1` ->
  `proj1`, note the extra `fields` argument upstream); `TemplateFixpointCompleteness.v` if it
  still projects that certificate;
- `safechecker/theories/TemplateEnvWalk.v` `kn_decl_adaptation`, `check_declaration`,
  `checked_global_env`; `TemplateEnvCheck.v:276`; `TemplateConstructorCertificationTests.v`
  and `TemplateRecursiveAliasPositivityTests.v` (`environment.π2.1.1.1` -> `proj1 (proj1 environment.π2.1)`);
- `safechecker/theories/TemplateEnvUniverses.v` `check_ind_sorts_dec`: upstream rewrote
  the SProp branch (`check_sprop_elimination_dec kelim ctors`, extra `ctors` argument);
  redo the "decide the family condition first, then pair at the Type instance" restructuring
  on upstream's new code.
Obsolete: our hunks in `TemplateConversionComparison.v`/`TemplateConversionSyntactic.v`
(files gone; their moved content is covered by the grep above).

### Gate (must pass before WP1)
```
eval $(opam env --switch=plazy-dev --set-switch); ./configure.sh local && make -j
make -C pipeline && make -C pipeline test        # 30 tests, same verdicts as the manifest, fixpoint outputs
```
Plus: `safechecker/theories/TemplateQuoteCheck.v` examples pass; no new `Admitted`/`Axiom`
(`grep -rn "Admitted\|^Axiom" export safechecker/theories/TemplateExport*.v pipeline`).
Commit the redo of commit 7 as one commit "Make the Template environment checker
extractable to OCaml (against fully-annotated-syntax)".

Status: done (`f47ef3dc1`). Corrections to the site list of pass 2: not needed were
`PCUICNormalFixCongruenceComplete.v`, `PCUICEquality.v`, the `definition_metadata` site in
`PCUICConversionCongruence.v`, and `TemplateConversionAgreements.v`/`TemplateConversionComparisonRanks.v`/
`TemplateConversionSplitTypes.v`; needed but not listed were `PCUICNormalComparisonSteps.v` and
`TemplateRecursiveAnnotationCompleteness.v`.

---------------------------------------------------------------------------------------
## 1. Format: the `rocq4all` dialect of lean4export 3.1 (normative summary; full text in WP5b's `export/FORMAT.md`)

General
- NDJSON, one JSON object per line, `\n` terminated, compact (no whitespace), keys sorted
  at every depth by byte order (= Lean's `String` order), strings escaped exactly like
  `Lean.Json.compress`: `"`->`\"`, `\`->`\\`, LF->`\n`, CR->`\r`, other bytes < 0x20 ->
  `\u00xx` (lowercase hex), 0x7f and bytes >= 0x80 raw. Numbers are nonnegative decimal
  integers (`N`).
- Lean-reader rule (from lean4export's own `Export/Parse.lean`): a Lean reader matches the
  exact top-level key set (`{tag, in|il|ie}` or `{decl-tag}`), skips the meta line, ignores
  unknown keys INSIDE a tag's object. Therefore Rocq-only data appears either as a new
  top-level tag (Lean readers fail cleanly) or as extra keys inside a shared tag's object
  (ignored). Never as an extra top-level key.
- Meta (first line, exactly one): `{"meta":{"exporter":{"name":"rocq4all-export","version":"1.0.0"},"format":{"dialect":{"name":"rocq4all","version":"1"},"version":"3.1.0"},"rocq":{"version":"9.4"}}}`.
  Dialect detection = presence of `meta.format.dialect`. Lean parser rejects it; Rocq parser requires
  `dialect.name = "rocq4all"` and `dialect.version = "1"` (otherwise parse error).
- Tables: `in` (names; id 0 = anonymous implicit, ids from 1), `il` (levels; id 0 = zero
  implicit, ids from 1), `ie` (exprs; ids from 0). A record may reference only earlier ids
  of the right table (or 0 for in/il). Writers emit dense ids; readers require the ids of each
  table to be strictly increasing (sparse allowed; names and levels from 1, exprs from 0); the
  root of a term file is the last `ie` line.

Shared records (Lean meaning)
- `{"in":i,"str":{"pre":p,"str":s}}`, `{"in":i,"num":{"i":n,"pre":p}}`.
- `{"il":i,"succ":l}`, `{"il":i,"max":[a,b]}`, `{"il":i,"param":n}` (`imax` is read for Lean
  files, never written by Rocq).
- `{"bvar":n,"ie":i}`, `{"ie":i,"sort":l}`, `{"const":{"name":n,"us":[l..]},"ie":i}`,
  `{"app":{"arg":a,"fn":f},"ie":i}`,
  `{"forallE":{"binderInfo":"default","body":b,"name":n,"relevance":"irrelevant","type":t},"ie":i}`
  (`relevance` key only when `Irrelevant`), same for `lam`,
  `{"ie":i,"letE":{"body":b,"name":n,"nondep":false,"relevance":..,"type":t,"value":v}}`,
  `{"ie":i,"proj":{"idx":k,"ind":j,"npars":p,"struct":c,"typeName":n}}` (extra inner keys
  `ind` = index in the mutual block, `npars`; `idx` = field index = `proj_arg`). In a Rocq
  file `typeName` is the kername of the mutual block, with the inner index `ind` alongside it.
  Rocq parser is lenient: accepts any of the four `binderInfo` values and any boolean
  `nondep` (ignored; printer writes `"default"`/`false`), `natVal` as string or integer
  (Lean path only).
- Names: kername `(mp, id)` -> Lean name with exactly one `num` component marking the end
  of the base module path: `MPfile dp` -> `str` components of `dp` root first (i.e. `rev dp`, the
  stored dirpath being innermost first), then `num 0`; `MPbound dp id k` -> `dp` root first,
  `str id`, `num (k+1)`; `MPdot mp l` ->
  name(mp) ++ [`str l`]; kername -> name(mp) ++ [`str id`]. Binder `nNamed s` -> [`str s`],
  `nAnon` -> id 0.
- Levels/sorts: `Level.lzero` -> level 0; `Level.level s` -> `param` of name [`str s`];
  `Level.lvar n` -> `param` of name [`num n`]. A Rocq universe `{(l_i,k_i)}` (nonempty
  set) -> right-nested `max` chain, in `LevelExprSet.elements` order, of `succ^k_i(l_i)`;
  used unshifted in `const.us`, `ind.us`, `construct.us`, `case.pred.us`, constraints.
  Sorts (shifted by one succ): `sSProp` -> `sort 0` (Lean `Prop`);
  `sType u` -> `sort` of the chain of `succ^(k_i+1)(l_i)`; `sProp` -> Rocq-only
  `{"ie":i,"prop":null}`. Reader: `sort 0` -> `sSProp`; otherwise flatten `max`
  (reject `imax`), every leaf must have >= 1 `succ`, subtract one, rebuild with
  `universe_of_list` (Leibniz by `universe_of_list_elements`/`universe_eq`).
  `Set` therefore prints as `sort (succ 0)` = Lean `Type 0`. This shift is the dialect's own and
  is not meant to agree with the Lean->Template translator (WP8), which reads Lean `Type` as
  `Type@{Set+1}` (`Sort.super` of `SProp`), while the dialect prints `Set` as `sort (succ 0)`. The
  two never read the same file: the dialect is read only by the Rocq parser, Lean files only by
  the translator.

Rocq-only records (tag names chosen so that no Lean tag is reused)
- exprs: `{"ie":i,"prop":null}`, `{"ie":i,"ind":{"idx":j,"name":n,"us":[..]}}`,
  `{"construct":{"cidx":c,"idx":j,"name":n,"us":[..]},"ie":i}`,
  `{"cast":{"expr":e,"kind":"cast"|"vmcast"|"nativecast","type":t},"ie":i}`,
  `{"case":{"branches":[{"body":b,"names":[n..]}],"ind":{"idx":j,"name":n},"npar":p,"pred":{"invert":null|[e..],"names":[n..],"params":[e..],"return":r,"us":[l..]},"relevance":"relevant"|"irrelevant","scrut":c},"ie":i}`,
  `{"fix":{"defs":[{"body":b,"name":n,"rarg":k,"relevance":..,"type":t}],"idx":k},"ie":i}`, same `cofix`,
  `{"ie":i,"unsupported":null}` (printed for tVar/tEvar/primitives by the total printer; no parser accepts it).
  Binder names in `names` arrays are name ids (anonymous = 0) with relevance carried in a
  parallel structure: each entry is `{"name":n,"relevance":..}` with `relevance` optional.
- header/decls: `{"univs":{"cstrs":[{"l":a,"r":b,"type":"le"|"eq"}],"levels":[l..]}}`
  (levels and constraint sides are level ids), `{"retro":{"array":n|null,"float":n|null,"int":n|null,"string":n|null}}`,
  `{"rconst":{"body":e|null,"name":n,"relevance":..,"type":e,"univs":U}}`,
  `{"rinductive":{"bodies":[IB],"finite":"finite"|"cofinite"|"bifinite","name":n,"npars":p,"params":CTX,"univs":U,"variance":null|[..]}}`
  with `U = "mono" | {"poly":{"cstrs":[C],"names":[n..]}}` (name ids; universe names carry no relevance),
  `IB = {"ctors":[CB],"indices":CTX,"kelim":"sprop"|"prop"|"any","name":s,"projs":[PB],"relevance":..,"sort":e,"type":e}`,
  `CB = {"args":CTX,"arity":k,"indices":[e..],"name":s,"type":e}`, `PB = {"name":s,"relevance":..,"type":e}`,
  `CTX = [{"body":e|null,"name":n,"relevance":..,"type":e}]` in stored (newest-first) order.
  Every `relevance` of `rconst`, `IB`, `PB`, `CTX` (as of binders in terms) is optional, absent =
  `Relevant`, omitted by the printer when relevant; only `case.relevance` is always present.
  `IB.sort` is an EXPRESSION id whose record is `sort` or `prop` (the `tSort` of `ind_sort`), not a
  level id. Header order: after the meta line, `univs` then `retro`, exactly once each, then the
  declarations; term lines are allowed anywhere after the meta line (before, between, after header
  lines and declarations). Header and declaration lines are one-key objects; `in`/`il`/`ie` lines
  exact two-key objects; inner objects lenient.
  Declarations oldest first; all names/levels/exprs a declaration references are emitted
  before it (post-order); names and levels are memoized across the whole file, so a declaration's
  `in`/`il` lines may come from earlier declarations or the header.
- Lean readers reading a Rocq file: meta skipped, shared records parsed with Lean meaning,
  first Rocq-only tag fails cleanly.

---------------------------------------------------------------------------------------
## 2. Files (final layout)

As built (`export/_RocqProject.in` is authoritative for the library and its order).

export/theories (library `MetaRocq.Export`, in this order)
- `ExportJson.v`         WP1  json type, printer, parser, lines, escaping lemmas
- `ExportJsonCodec.v`    WP2  jcodec/fcodec and combinators
- `ExportMeta.v`         WP7  dialect-neutral meta line (`jenc_meta`/`jdec_meta`, format/dialect lookups)
- `ExportJsonAtoms.v`    WP3  names, levels, universes, sorts, instances, constraints, univdecl, contextset, retro, enums
- `ExportJsonTerm.v`     WP4  three tables, nodes, line step, memoized printer, term theorems
- `ExportJsonEnv.v`      WP5  header, declarations, env theorems, env_equiv decision
- `ExportTests.v`        WP5b computational tests
- `LeanAst.v`            WP7  Lean 3.1 AST and `lean_wf`
- `LeanFormat.v`         WP7  `parse_lean`, `print_lean`, theorems
- `LeanTests.v`          WP7  reprint tests of the Lean fixtures
- `LeanQuotient.v`       WP8  port of quotient_template.ml
- `LeanTranslate.v`      WP8  port of lean_export.ml checks + direct_template.ml (unverified)
- `ImportUnified.v`      WP9  dialect detection, `import_env`, `reprint`, theorems
- `ImportUnifiedTests.v` WP9  examples
Deleted (WP6): the token format `ExportKeywords.v`, `ExportTokens.v`, `ExportCodec.v`, `ExportAtoms.v`,
`ExportTerm.v`, `ExportEnv.v` (successors: `ExportJsonAtoms.v`, `ExportJsonTerm.v`, `ExportJsonEnv.v`).
- `export/FORMAT.md`     WP5b the dialect specification

safechecker/theories
- `TemplateExportSupport.v` WP5 (app-invariant lemmas), `TemplateExportPipeline.v` WP9 (unified entry and
  soundness), `TemplateExportPipelineTests.v` WP9 (`vm_compute` run of the bounded entry)

pipeline/
- `Driver.v` (extraction of `run_checker_sprop/prop` at `infinite_fuel`, `reprint`, `detect_dialect`, `bisect`),
  `Inputs.v` (test inputs and the extraction command), `main.ml`, `shell.ml`, `export_tests.ml`,
  `run_tests.sh`, `Makefile`
- `tests/*.ndjson` and `tests/manifest`: Rocq-dialect pipeline tests (`tests/out/`: outputs, ignored)
- `fixtures/lean/{DirectImport,Features,QuotImport}.ndjson`: Lean fixtures; `fixtures/lean/crafted/`: crafted
  Lean exports with their expected exit codes
tools/lean-template-import/
- `README.md`, `run.sh`, `build.sh` (repointed to `pipeline/checker.exe`), `tests/test_import.py` (ported),
  `tests/fuzz.py`, `tests/{DirectImport,QuotImport}.{lean,ndjson}`; the OCaml importer is deleted (WP10).

---------------------------------------------------------------------------------------
## 3. Work packages

Dependencies: WP0 -> WP1 -> WP2 -> {WP3 -> WP4 -> WP5 -> WP5b -> WP6, WP7 -> WP8} -> WP9 -> WP10 -> WP11 (optional).
WP7/WP8 run in parallel with WP3-WP6.

### WP1  Verified JSON layer — `export/theories/ExportJson.v`  (dep: WP0)
Definitions
```
Inductive json := JNull | JBool (b : bool) | JNum (n : N) | JStr (s : string)
                | JArr (l : list json) | JObj (kvs : list (string * json)).   (* order preserved, duplicates allowed *)
Definition escape_string (s : string) (rest : string) : string.      (* Lean escaping, prepend *)
Definition print_json (j : json) (rest : string) : string.           (* compact, keys as given, prepend *)
Definition print_line (j : json) (rest : string) : string := print_json j (String "010" rest).
Definition print_lines (js : list json) : string := fold_right print_line "" js.
Definition parse_json (s : string) : option (json * string).         (* lenient: whitespace, all escapes incl. \uXXXX
                                                                        and surrogate pairs -> UTF-8, lone surrogates rejected;
                                                                        no fractions/exponents/negatives; stops after the value *)
Definition parse_line (s : string) : option (json * string).         (* value, optional whitespace, "\n" *)
Definition parse_lines (s : string) : option (list json).            (* skips blank lines *)
```
Implementation notes: recursion on the input length as a structural measure (an extra
`nat` argument equal to `String.length s`; not user-facing); the printer is a
prepend-style function so lines are built once and appended (`print_json j (l ++ rest) =
print_json j l ++ rest` style lemma `print_json_app`). Tree depth is small; direct
recursion is fine (no stack machine needed).
Theorems
```
Lemma unescape_escape s rest : unescape (escape_string s rest) = Some (s, rest).   (* internal *)
Theorem parse_print_json j rest : rest = "" \/ starts_with_ws_or_newline rest -> parse_json (print_json j rest) = Some (j, rest).
Theorem parse_print_line j rest : parse_line (print_line j rest) = Some (j, rest).
Theorem parse_print_lines js : parse_lines (print_lines js) = Some js.
Theorem parse_lines_print_lines_parse s js : parse_lines s = Some js -> parse_lines (print_lines js) = Some js.   (* corollary *)
```
Acceptance: theorems above; `Example`s by `vm_compute` for the escaping golden cases
(string containing `"`, `\`, LF, CR, byte 0x01 -> `\u0001`, byte 0x1f -> `\u001f`, 0x7f raw,
UTF-8 "λ" raw) matching `Lean.Json.compress` output (generate the expected strings once with
`lean --run` on toolchain v4.34.1 and paste them); whitespace-tolerant parse of
Python-formatted `{"a": 1, "b": [2, 3]}`; `é` decodes to the two UTF-8 bytes.

Status: done. Deviations (also in the header of `ExportJson.v`):
- The parsers' measure is the input string itself (one byte peeled per call), not an extra
  `nat` equal to `String.length s`: same proof, and no unary number of the size of the file.
- `escape_string s rest` prints the quotes too (Lean's `renderString`); otherwise
  `unescape_escape` cannot hold for an arbitrary `rest`.
- `print_lines` is the tail-recursive version (`fold_left` over `rev'`), proved equal to
  `fold_right print_line ""` (`print_lines_spec`); likewise the value printer works on a
  reversed accumulator and is proved equal to the prepend-style `print_json_spec`
  (`print_json_eq`).
- `parse_line` also accepts the end of the input instead of the final `\n`, and blanks before
  the newline are space, TAB and CR (CRLF files). Numbers may have leading zeros.
- Known limit: `N.of_uint` on a number with ~10^5+ digits overflows the stack (binary
  arithmetic recurses in the number of bits); ids never come close. Same as `ExportTokens`.
- Strings are byte strings: bytes that are not UTF-8 are printed raw (as Lean prints the
  bytes of its UTF-8 strings); the parser decodes `\uXXXX` to UTF-8.

### WP2  Record codecs — `export/theories/ExportJsonCodec.v`  (dep: WP1)
```
Record jcodec {B A} (R : B -> A -> Prop) := { jenc : B -> json; jdec : json -> option A;
  jenc_dec : forall b a, R b a -> jdec (jenc b) = Some a }.
Record fcodec {B A} (R : B -> A -> Prop) := { fkeys : list string;               (* static, strictly sorted: checked by eq_refl *)
  fenc : B -> list (string * json); fdec : list (string * json) -> option A;
  fenc_keys : forall b, sublist (map fst (fenc b)) fkeys;                         (* hence sorted, duplicate-free *)
  fdec_ext : forall b a kvs, R b a -> (forall k, In k fkeys -> assoc k kvs = assoc k (fenc b)) -> fdec kvs = Some a }.
```
`assoc` = first occurrence; `fdec_ext` gives order-insensitivity and tolerance of unknown
keys in one statement. Combinators (all with their `*_dec` lemmas): `c_field k c`,
`c_ofield k c default` (key absent <-> default), `c_fpair` (disjoint key lists, merged
sorted), `c_object : fcodec R -> jcodec R` (`jenc b = JObj (fenc b)`), `c_tagged tag c`
(`{tag: payload}` objects), `c_list`, `c_option` (`null`), `c_enum`, `c_nat`/`c_N`,
`c_string`, `c_bool`, `c_view`/`c_canon`/`c_weaken` (same roles as today's `ExportCodec.v`).
Acceptance: all lemmas; every encoder's key list is a literal checked `Sorted` by `eq_refl`.

Status: done. Deviations (also in the header of `ExportJsonCodec.v`):
- `fcodec` has one more field, `fkeys_sorted : keys_sorted fkeys = true`, so that sortedness is
  part of the type (checked by `eq_refl` in `c_field`/`c_ofield`, and `c_fpair` takes
  `keys_sorted (merge_keys (fkeys c1) (fkeys c2)) = true`, which also gives disjointness).
  `fenc_sorted` derives that printed fields are strictly sorted.
- `c_ofield k c is_dflt dflt` relates by `ofield_rel R is_dflt dflt b a := if is_dflt b then
  a = dflt else R b a`; `c_lofield` is the exact version.
- `c_option c h` needs `h : forall b, is_null (jenc c b) = false` (usually `fun _ => eq_refl`).
- `c_tagged tag c` accepts exactly the one-key object `{tag: _}` (Lean readers match the
  top-level key set exactly); `c_object (c_field tag c)` is the lenient alternative.
- Extra: `c_unit` (`null`), `c_fview`/`c_fiso`/`c_fweaken`, `c_llist`/`c_loption`/`c_lfpair`.
  No sum/alternative combinator yet (WP3 needs one for `U = "mono" | {"poly":..}`).
- Exactness: `c_tagged` is exact (one-key object); `c_object` is lenient (unknown and
  repeated keys ignored). WP3 added `c_object_exact` for the top level of record lines.

### WP3  Atoms — `export/theories/ExportAtoms.v` (rewrite)  (dep: WP2)
```
Inductive lcomp := LStr (s : string) | LNum (n : N).   Definition lname := list lcomp.   (* root first *)
Definition encode_kn : kername -> lname.   Definition decode_kn : lname -> option kername.
Theorem decode_kn_encode_kn kn : decode_kn (encode_kn kn) = Some kn.
Definition encode_binder : name -> lname.  Definition decode_binder : lname -> option name.
Theorem decode_binder_encode_binder n : decode_binder (encode_binder n) = Some n.
Inductive llevel := LZero | LSucc (l : N) | LMax (a b : N) | LIMax (a b : N) | LParam (n : N).   (* syntactic, by id *)
Definition level_leaf : lname -> option Level.t.       (* [LStr s] -> level s; [LNum n] -> lvar n *)
Definition chain_of_universe : Universe.t -> list (Level.t * nat)   (* = elements *)
Definition universe_of_chain : list (Level.t * nat) -> option Universe.t := universe_of_list.
Theorem universe_chain_roundtrip u : universe_of_chain (chain_of_universe u) = Some u.      (* via universe_of_list_elements *)
Definition sort_leaves : Sort.t -> option (list (Level.t * nat))   (* sType u -> map (fun (l,k) => (l,k+1)) (elements u); sSProp -> Some [] meaning `sort 0`; sProp -> None (Rocq-only) *)
Definition sort_of_leaves : list (Level.t * nat) -> option Sort.t  (* [] -> sSProp; all k>=1 -> sType (universe_of_list (map pred)) *)
Theorem sort_leaves_roundtrip s : s <> Sort.sProp -> exists ls, sort_leaves s = Some ls /\ sort_of_leaves ls = Some s.
```
Plus `canon_cstrs/canon_levels/canon_univdecl/canon_contextset` and their `Equal` lemmas
kept verbatim; enums as `c_enum` (relevance, cast_kind, finite, kelim, constraint type,
variance, binderInfo with lenient decode). The table-level emission/parsing of names and
levels (which assigns ids) lives in WP4; WP3 is pure data.
Acceptance: the theorems above; `Example`s: `encode_kn (MPdot (MPbound ["M"] "X" 3) "N", "c")`
and `(MPfile ["Datatypes";"Init";"Corelib"], "7")` decode back; a name with zero or two
`LNum` decodes to `None`.

Status: done. Deviations (also in the header of `ExportJsonAtoms.v`):
- New file `export/theories/ExportJsonAtoms.v` (after `ExportJsonCodec.v` in `_RocqProject.in`);
  the token-based `ExportAtoms.v` stays until WP6 (then delete it and, if wanted, rename).
- "dp forward" is read as root first, i.e. `rev` of the stored dirpath:
  `(MPfile ["Datatypes";"Init";"Corelib"], "nat")` is `Corelib.Init.Datatypes.0.nat`.
  `MPbound`'s `num (k+1)` is read back with `Nat.pred (Pos.to_nat p)`.
- `llevel` has no `LZero`: zero is the implicit id 0 and never a line.
- New, for WP4: a table-free level tree `ltree := TZero | TSucc | TMax | TIMax | TParam (n : lname)`
  with `chain_of_ltree` (the max-chain `lchain := list (Level.t * nat)`, left to right; `imax`
  has none), `ltree_of_chain` (right-nested, `[] ↦ TZero`), `ltree_of_universe`,
  `ltree_of_sort`/`sort_of_ltree` (`TZero ↦ sSProp`), theorems `universe_ltree_roundtrip`,
  `sort_ltree_roundtrip`. Per-line readers given what earlier ids stand for (total lookups;
  the caller maps id 0 to `[]` for names and `[(lzero,0)]` for chains): `name_step`,
  `chain_step`, `universe_step`, `sort_step` (id 0 ↦ `sSProp`), related to the trees by
  `chain_step_tree` (via `llevel_node_rel`) and `sort_step_tree`. `level_of_chain` reads the
  levels of a context set (a leaf without `succ`). `lcomp_eqb`/`llevel_eqb` (+ `_spec`) for the
  memo tables.
- Line codecs: `c_name_line : ljcodec (N * name_rec)` with `name_rec := N * lcomp` (pre, component),
  `c_level_line : ljcodec (N * llevel)`; both are `c_alt`s of `c_object_exact`s, so an
  object with both `str` and `num`, an extra top-level key or a repeated key is refused;
  the inner `{"pre","str"}`/`{"i","pre"}` objects are lenient.
- Codecs containing references are parametrized by the reference codec and its relation
  (as `c_ref` in today's `ExportTerm`): `f_aname cN` (keys `name`, optional `relevance`;
  `aname_rel`), `c_cstr cU` (`cstr_rel`), `c_ctxset cL cC`/`c_univs_line` (`ctxset_rel`, sets
  read with `of_list`), `c_univdecl cN cC` (`"mono"` or `{"poly":..}`, `udecl_rel`),
  `c_retro cK hK`/`c_retro_line` (`retro_rel`). `ctxset_rel_canon` and `udecl_rel_canon`
  say that printing the `elements` is read back as `canon_contextset`/`canon_univdecl`.
  The canon definitions and `Equal` lemmas are copied verbatim.
- The universe-declaration names are `[n..]` (name ids), not `[{"name":n,"relevance":..}]`:
  Rocq's universe names have no relevance (section 1 updated).
- Enums: `c_relevance` (`relevant`/`irrelevant`) and `f_relevance` (key absent = `Relevant`),
  `c_cast_kind` (`cast`/`vmcast`/`nativecast`), `c_finite` (`finite`/`cofinite`/`bifinite`),
  `c_kelim` (`sprop`/`prop`/`any`; Template's `ind_kelim` is not an option), `c_ctype`
  (`le`/`eq`), `c_variance` (`irrelevant`/`covariant`/`invariant`), `c_ovariance` (`null` or
  array); `c_binder_info`, `c_nondep : ljcodec unit` print `"default"`/`false` and accept the
  four binder infos / any boolean.
- Added to `ExportJsonCodec.v` (appended, additive): `sum_rel`, `c_alt`/`c_lalt`, `keys_within`,
  `keys_nodup`, `c_object_exact` (+ `_ext`, `_foreign`, `_dup`). (A field alternative `c_falt` was
  added in WP3 and dropped in WP4 as unused: under `c_object_exact` its key set is the union of the
  alternatives, so it is not exact.)
- Examples compare universes by their `elements`: `vm_compute` on two Leibniz-equal universes
  built in different orders gets stuck on the (different) well-formedness proofs inside.
- Extraction smoke test: entry points of `ExportJson`, `ExportJsonAtoms` added to the
  `Separate Extraction` of `pipeline/Inputs.v`; the extracted modules compile (they are compiled
  into the pipeline library, but not linked into an executable nor run) and contain no `Obj.magic`.

Notes for WP4: emit a level by walking `ltree_of_universe`/`ltree_of_sort` children first,
memoizing `llevel`s (zero is id 0, no line); emit a name by walking `encode_kn`/`encode_binder`/
`leaf_name` component by component (memo: prefix id -> (lcomp, id)). On the parser side store,
per level id, the chain `chain_step` computes (not the tree: flattening a DAG of `max` lines
through the table would be exponential), and per name id the `lname` (`name_step`). The `prints`
invariant then needs `chain_of i = chain_of_ltree t` for the tree `t` printed as id `i`, and
`sort_step_tree` needs `i = 0 <-> t = TZero` (true since every `il` line has id >= 1 and no
line is `TZero`). Record lines (`ie` too) should use `c_object_exact`/`c_tagged`.

### WP4  Terms — `export/theories/ExportTerm.v`  (dep: WP3)
State
```
Record table := { tb_names : PositiveMap.t lname; tb_next_name : N;
                  tb_levels : PositiveMap.t llevel; tb_next_level : N;
                  tb_exprs : PositiveMap.t term; tb_next_expr : N }.
Record wstate := { w_names : PositiveMap.t (list (lcomp * N));   (* memo: prefix id -> children (component, id) *)
                   w_levels : list (llevel * N);                   (* memo *)
                   w_next_name w_next_level w_next_expr : N; w_out : list json }.
```
`exportable` strengthened: `tApp f args => negb (isApp f) && negb (is_nil args) && exportable f && forallb exportable args`;
`tVar/tEvar/tInt/tFloat/tString/tArray` false; `tSort sProp` stays exportable (Rocq-only record).
Line step `parse_term_line tb (j : json) : option table` dispatches on the top-level key
set (record lines are decoded with the exact key set, `c_object_exact`/`c_tagged`): `in` (name record -> table, checks `pre` earlier, id fresh and >= 1), `il` (level
record, checks refs, id >= 1), `ie` (expr record: shared or Rocq-only tag; `app` builds
`mkApp F a`; `sort` via `sort_of_leaves` after flattening through `tb_levels`; `const`
resolves `name` via `decode_kn`, `us` via `universe_of_chain` per level id).
Printer `print_term t ws : wstate * N` emits children first; `emit_name : lname -> wstate -> wstate * N`
walks the memo (`w_names`) component by component, emitting only missing prefixes;
`emit_level : llevel -> ...` likewise; `emit_universe`, `emit_sort`.
Generic line machinery kept: `run step st (s : string) : option S` lexes ONE line at a time
(`parse_line`) and steps (structural on the string length), `Runs st L st' := forall rest, run st (L ++ rest) = run st' rest`
for printed line blocks `L` (every printed line ends in `\n`, so `parse_line` is prefix-stable),
`prints` as today extended with the memo invariant
`memo_ok ws tb := (forall p c i, child w_names p c = Some i -> lookup_name tb i = Some (lookup_name tb p ++ [c])) /\ (forall l i, In (l,i) w_levels -> lookup_level tb i = Some l)`,
preserved by `table_ext` exactly like `lookup_rel`.
Theorems (unchanged names, now over JSON lines)
```
Theorem parse_print_term_file t : exportable t = true -> parse_term_file (print_term_file t) = Some t.
Theorem parse_term_file_exportable s t : parse_term_file s = Some t -> exportable t = true.
Theorem parse_print_term_file_checked t s : print_term_file_checked t = Some s -> parse_term_file s = Some t.
```
Acceptance: theorems; `ExportTests.every_constructor_roundtrip`-style examples including a
term with the same kername used twice (memo: the second `const` line reuses ids; the file
has exactly one `in` line per distinct prefix), a sort `max(u+1, Set)` and an instance
containing an algebraic universe; `tApp (tApp f [a]) [b]` and `tApp f []` are not exportable
and `print_term_file_checked` refuses them; `{"ie":0,"sort":0}` parses to `tSort sSProp`;
a file with `{"ie":0,"sort":1}` where level 1 is `param` of a two-component name is rejected;
`binderInfo:"implicit"` and `nondep:true` are accepted.

Status: done. Deviations (also in the header of `ExportJsonTerm.v`):
- New file `export/theories/ExportJsonTerm.v` (after `ExportJsonAtoms.v` in `_RocqProject.in`);
  the token-based `ExportTerm.v` stays until WP6.
- Ids of every table must be strictly increasing (sparse allowed, so fresh; names and levels
  >= 1 since `tb_next_name`/`tb_next_level` start at 1). The root of a term file is the last
  `ie` line, i.e. `tb_next_expr - 1`. Plain "fresh" would need a set of used ids and a separate
  "last id"; no writer produces decreasing ids.
- A record line is first decoded into `tline` (`TLName`/`TLLevel`/`TLExpr`) whose references are
  ids (`enode`, `epred`, `ebranch`, `edef`), by one exact `ljcodec` `c_term_line`: the table is
  chosen by the key `ie`/`il`/`in`; expression records are `c_object_exact` of `{"ie", tag}`
  per tag (`ie_line`), chosen by the non-`ie` key (`expr_tag`, `dispatch`), so
  `{"ie":1,"sort":0,"app":..}` is refused. The line is then resolved through the table by
  `tline_step`/`expr_step` (`name_step`, `chain_step`, `sort_step`, `universe_step`, `decode_kn`,
  `decode_binder`, `mkApp`). No codec of references is needed.
- Table: `tb_names : PositiveMap.t lname`, `tb_levels : PositiveMap.t lchain`,
  `tb_exprs : PositiveMap.t term` (keyed by `N.succ_pos id`) with `tb_next_*`; `name_of 0 = Some []`,
  `chain_of 0 = Some [(lzero,0)]`.
- Printer memo: names `PositiveMap.t (SMap.t N * list (N * N))` (prefix id -> `str` children in an
  AVL map on strings, `num` children in a list; spec `nmemo_find_add` stated with `lcomp_eqb`);
  levels `list (llevel * N)` searched with `llevel_eqb` (linear; few distinct levels in practice).
  Changed in WP5 (review of WP4): `lmemo := PositiveMap.t (list (llevel * N))`, bucketed by the
  first id of the record (`lbucket`), searched with `llevel_eqb` inside the bucket (`lmemo_find_add`).
  `memo_ok ws tb`: a memoized `(p, c) ↦ i` has `name_of tb p = Some pre` and
  `name_of tb i = Some (pre ++ [c])`; a memoized `l ↦ i` has `i <> 0`, `chain_of tb i = Some ch` and
  `chain_step .. l = Some ch`. `wf ws tb` = next ids agree + `table_wf` + `memo_ok`; `prints`
  quantifies over states with `wf` and re-establishes it. Level relation
  `level_rel tb i t := chain_of tb i = chain_of_ltree t /\ (i = 0 <-> t = TZero)`.
- Line machinery: `run step ticks st s` with `step : S -> json -> option S`, reading one line with
  `parse_line` (blank lines skipped; fuel = one byte of the input per line);
  `Runs st L st'` for a string `L` (`lines Ls = fold_right print_line ""`): for every `rest` and
  enough fuel, `run ticks st (L ++ rest) = run ticks' st' rest`. `LineState.ls_step_term` is
  now `parse_term_line (ls_table st) j = Some tb -> ls_step st j = Some (ls_update st tb)`.
- `case.relevance` is always printed (as in §1); all other relevances are `f_relevance`
  (absent = relevant). `"us":[]` is printed for empty instances.
- Unary `nat`s from file numbers (`tRel`, indices, `npars`, `rarg`, `num` components through
  `decode_kn`/`level_leaf`) are documented next to the `c_nat` caveat, not bounded (bounding
  would need a matching restriction in `exportable`).
- Theorems (same names): `parse_print_term_file`, `parse_term_file_exportable`,
  `parse_print_term_file_checked`; `Print Assumptions` shows only the primitive types
  `PrimInt63.int`/`PrimFloat.float`/`PrimString.string`.
- Examples (all by `vm_compute`): every record kind round trip; `two_consts` golden file (one
  `in` line per distinct prefix, `nat` used twice, `S` sharing the prefix); sort `max(u+1,Set)`
  golden and reprint; algebraic instance with the same universe twice (3 `il` lines);
  `tApp (tApp ..) ..` and `tApp f []` refused by `print_term_file_checked`; `unsupported`;
  `sort 0` = `SProp`; two-component `param` refused; lenient `binderInfo`/`nondep`/key order/
  whitespace/unknown inner key/no final newline; sparse increasing ids; refused: forward
  reference, duplicate id, `in` id 0, `imax` in a sort, two tags, unknown top-level key, Lean
  `def` line.
- Extraction smoke test extended with `print_term_file`, `parse_term_file`,
  `print_term_file_checked`, `parse_term_line`, `print_term`, `c_term_line`.
- Review fixes of WP3 done here: §1 sort-shift and dirpath wording, `ExportJsonAtoms` header,
  `c_falt` dropped, smoke-test wording.

Notes for WP5:
- `univs` references level ids, so term lines precede header lines: read the `meta` line before
  `run`, and let the env state accept term lines in every phase (the `ls_step_term` law is
  unconditional); dispatch as `match parse_term_line tb j with Some tb' => .. | None => decl/header
  line end`.
- Reuse the printer pieces and their `prints` lemmas: `emit_name`/`prints_name`,
  `emit_ltree`/`prints_ltree` (context-set levels: `emit_ltree (ltree_of_level l)`, read with
  `level_of_chain (chain_of tb i)`), `universeW`/`prints_universe` (constraint sides),
  `knW`/`prints_kn`, `binderW`/`prints_binder(s)` (universe-declaration names with
  `name_of`+`decode_binder`), `instanceW`/`prints_instance`, `prints_exprs`,
  `print_term_prints`; `prints_ret/pair/map/list/option/weaken`. A declaration line needs its own
  emit lemma like `prints_emitE` (use `Runs_line`, `lines_app`, `rev_append_app`); the resolved
  relation must hold in every table extension, which holds for lookups through the table.
- `TemplateExportSupport`: `exportable` now requires `negb (isApp f) && negb (is_nil args)`
  (`is_nil` is defined in `ExportJsonTerm`); add the `app_shaped` lemmas of the plan.
- If WP6 timing shows the linear level memo, key it by a map on `llevel`. (Done in WP5: bucketed.)

### WP5  Environments — `export/theories/ExportEnv.v`, `safechecker/theories/TemplateExportSupport.v`  (dep: WP4)
`ExportEnv.v`: header lines (`meta`, `univs`, `retro`), `rconst`/`rinductive` as fcodecs,
`rstate` with a header phase, `print_env`, `parse_env`, `print_env_checked`, `canon_env`,
`env_equiv`, `env_equiv_dec` (by comparing printed strings). Theorems, same statements as today:
```
Theorem parse_print_env_canon Σ : exportable_env Σ = true -> parse_env (print_env Σ) = Some (canon_env Σ).
Theorem parse_print_env Σ : exportable_env Σ = true -> exists Σ', parse_env (print_env Σ) = Some Σ' /\ env_equiv Σ Σ'.
Corollary print_env_injective Σ1 Σ2 : exportable_env Σ1 = true -> exportable_env Σ2 = true -> print_env Σ1 = print_env Σ2 -> env_equiv Σ1 Σ2.
Theorem env_equiv_dec_spec Σ Σ' : exportable_env Σ = true -> exportable_env Σ' = true -> env_equiv_dec Σ Σ' = true <-> env_equiv Σ Σ'.
Theorem parse_print_env_checked Σ s : print_env_checked Σ = Some s -> parse_env s = Some (canon_env Σ).
Theorem parse_env_exportable s Σ : parse_env s = Some Σ -> exportable_env Σ = true.
Corollary parse_print_parse s Σ : parse_env s = Some Σ -> parse_env (print_env Σ) = Some (canon_env Σ).
Theorem parse_env_dialect s Σ : parse_env s = Some Σ -> detect_dialect s = Some DRocq.   (* needs ImportUnified's detect_dialect; place in WP9 if circular *)
```
`TemplateExportSupport.v`: add
```
Definition app_shaped (t : Ast.term) : bool := match t with Ast.tApp g gs => negb (isApp g) && negb (is_nil gs) | _ => true end.
Lemma mkApps_app_shaped f l : app_shaped f = true -> app_shaped (Ast.mkApps f l) = true.
Lemma exportable_mkApps f args : app_shaped f = true -> exportable (Ast.mkApps f args) = exportable f && forallb exportable args.
Lemma trans_app_shaped t : app_shaped (trans t) = true.
Lemma abstract_inductive_block_app_shaped kn ninds k u t : app_shaped t = true -> app_shaped (abstract_inductive_block kn ninds k u t) = true.
```
and re-prove `trans_supported`, `abstract_inductive_block_supported`, `checked_trans_supported`
(statements unchanged). Budget 150-300 lines.
Acceptance: all theorems; `make` of safechecker green.
Note (from the WP7 review): the Rocq parser must require `meta.format.dialect`, read through
`ExportMeta`'s decoder (`jdec_meta`, `meta_format`, `format_dialect`), so that both dialects and
`detect_dialect` (WP9) decode the meta line the same way.

Status: done. Deviations (also in the header of `ExportJsonEnv.v`):
- New file `export/theories/ExportJsonEnv.v` (after `ExportJsonTerm.v` in `_RocqProject.in`); the
  token-based `ExportEnv.v` stays until WP6. Theorems with the statements of the plan:
  `parse_print_env_canon`, `parse_print_env`, `print_env_injective`, `env_equiv_dec_spec`,
  `parse_print_env_checked`, `parse_env_exportable`, `parse_print_parse` (`Print Assumptions`: only
  the primitive types, as WP4). `canon_env`/`env_equiv` (and `canon_cst`/`canon_mib`/`canon_decl`,
  the `*_equiv` relations) are copies of `ExportEnv`'s, unchanged; `env_equiv_dec` compares the
  printed strings (`String.eqb`), via `print_env_ext`.
- `parse_env_dialect` is not stated here (it needs WP9's `detect_dialect`). Instead
  `parse_env_meta : parse_env s = Some Σ -> exists m rest, parse_line s = Some (jenc_meta m, rest) /\
  rocq_meta_wf m = true` and `parse_env_has_dialect` (same with `meta_has_dialect m = true`).
  `rocq_meta_wf m` = `meta_format m = Some fmt`, `format_dialect fmt = Some d` and `d` decodes
  (`c_dialect`, a lenient object: unknown keys ignored, any key order) to name `"rocq4all"`, version
  `"1"`. Nothing else of the meta line is checked (not `format.version`, `exporter`, `rocq`).
  `ExportMeta.meta_has_dialect` and `LeanAst.meta_wf_no_dialect` were added for WP9.
- File layout: meta line, then term lines and the `univs` line, term lines and the `retro` line, then
  per declaration its term lines and its `rconst`/`rinductive` line. Parser state `rstate` (table,
  `rs_univs`, `rs_retro`, declarations): the first non-term line must be `univs`, the second `retro`,
  then declarations; both header lines are required at the end (`env_of_state`). Term lines are
  accepted in every phase (`ls_step_term`); a line with a key `ie`/`il`/`in` that does not resolve is
  an error (`is_term_line`), otherwise header or declaration (`header_or_decl`).
- Records: `rconst = {"body","name","relevance","type","univs"}`, `rinductive = {"bodies","finite",
  "name","npars","params","univs","variance"}` as in section 1; every `relevance` of a declaration,
  body, projection and context entry is optional (absent = relevant, `f_relevance`), as in terms
  except `case`. The `sort` of an inductive body is the id of the expression `tSort s` (any sort, also
  `sProp` via the `prop` record). Context-set levels are level ids read with `level_of_chain` (a leaf
  without `succ`; `lzero` is id 0); constraint sides are universe level ids; universe-declaration
  names are name ids of binder names; `name` of a declaration and the retroknowledge are name ids of
  kernames. Top-level declaration and header lines are one-key objects (`c_tagged`), inner objects
  lenient.
- Codecs: references are `c_ref lookup` (a number, resolved through the table of the line), so the
  WP3 codecs `c_univdecl`/`c_univs_line`/`c_retro_line`/`f_aname` are reused as they are; the printer
  uses the encoders at `empty_table` (`jenc_*_line` lemmas: the encoders do not depend on the table).
  Exportability of parsed declarations goes through a small decoder-invariant library (`dinv`,
  `dinv_ref/option/list/field/fpair/fiso/object/tagged`).
- Printer: one `wstate` for the whole file (`lineW` pushes a header/declaration line without
  touching the memo tables or next ids), so names and levels are memoized across declarations.
  Specification `lineW_spec` (from `prints` plus one line), `print_decl_spec`, `print_header_spec`.
- Review fixes of WP4 done here (separate commits): `null` renamed `is_nil`; the level memo is
  bucketed by the first id of the record (`lmemo`, `lbucket`, `lmemo_find_add`); section 1 states
  the id rules of readers and `proj.typeName`.
- `TemplateExportSupport.v` is switched to the JSON definitions (`ExportJsonTerm.exportable`,
  `ExportJsonEnv.exportable_*`): `app_shaped`, `not_app_shaped`, `mkApps_app_shaped`, conditional
  `exportable_mkApps` (proved directly from `Ast.mkApps`), `trans_app_shaped`,
  `abstract_inductive_block_not_app`, `abstract_inductive_block_app_shaped`; `trans_supported`,
  `wf_trans_global_env_supported`, `checked_trans_supported` unchanged in statement.
  Deviation: `abstract_inductive_block_supported` (and `exportable_ctx_mapi_rec`,
  `exportable_ctx_abstract`) is now an implication `exportable t -> exportable (abstract .. t)`: the
  equation is false for the strengthened `exportable` (abstraction flattens `tApp (tApp f [a]) [b]`,
  which is not exportable, into an exportable term). Only that direction is used.
  `TemplateExportPipeline.v` still prints the token format; it gets the token `exportable_env` from the
  JSON one by `exportable_env_json_token` (with `exportable_json_token`, `exportable_ctx_json_token`,
  `exportable_ibody_json_token`), a bridge to delete in WP6.
- Examples (`ExportJsonEnv.Examples`, `vm_compute`): a small environment (polymorphic constant,
  inductive, context set with a constraint, retroknowledge) reprints to itself, the meta line is the
  one of section 1, accepted minimal files (term lines in the header, lenient dialect object) and
  refused files (no dialect, dialect version 2, no meta line, header out of order or twice, no
  `retro`, Lean `def` line, unresolved declaration name, unresolved term line).
- Extraction smoke test: `print_env`, `parse_env`, `print_env_checked`, `env_step`,
  `env_equiv_dec` added to `pipeline/Inputs.v` (no `Obj.magic` in `ExportJsonEnv.ml`).

Notes for WP5b: `ExportJsonEnv.Examples` has the negative examples of the meta line and the header;
the quoted environments of `ExportTests` should compare printed strings (`env_equiv_dec`, or reprint
fixpoint as in `small_env_roundtrip`; `vm_compute` on Leibniz-equal universe sets gets stuck on their
proofs). FORMAT.md must state: optional `relevance` in declarations, `sort` as an expression id,
the header order, term lines anywhere, the lenient dialect object, and that the other meta members are
not read.

Notes for WP6: switch `TemplateExportPipeline` and `pipeline/` to `ExportJsonEnv` (same names
`print_env`, `parse_env`, `canon_env`, `env_equiv`, `parse_print_env_canon`, `env_equiv_canon`), then
delete the bridge `exportable_*_json_token` and the token files. Truncation tests: a file cut at a
line boundary after the `retro` line is a valid environment with fewer declarations (and a term file
cut after an `ie` line is a valid term), so negative truncation tests must cut in the middle of a
line. Measure the printer's time on the largest test (`synthetic_2000`) before and after the level
memo change (`765b02edc` vs its parent `203f5fd71`) and record it.

Notes for WP9: `dialects_disjoint` from `parse_env_meta` (or `parse_env_has_dialect`),
`LeanFormat.parse_lean_meta`, `parse_lean_wf` (`lean_wf` contains `meta_wf`) and
`meta_wf_no_dialect`: both first lines are `jenc_meta` of the same members (`jdec_jenc_meta`), which
have a dialect and have none. `exported_check` should then state `ExportJsonEnv.exportable_env`
(which `checked_trans_supported` provides directly).

### WP5b  Tests and specification  (dep: WP5)
- `export/theories/ExportTests.v`: adapt `term_roundtrip`/`env_roundtrip` to compare printed
  strings; keep all quoted environments (nat, add, vector, le_trans, point, universes,
  mutual, cofix, inverted); add the WP4 examples; negative examples: forward reference,
  duplicate id, id 0 for `in`, `imax` in a sort, missing dialect, wrong dialect version,
  Lean-style `{"def":...}` line in a Rocq file (parse error).
- `export/FORMAT.md`: the normative specification of section 1 with one example per record,
  the Lean-reader rule, the name encoding, the sort shift, id rules, and the versioning policy
  (`dialect.version` bumps on any incompatible change; `format.version` tracks lean4export).

Status: done.
- `ExportTests.v` imports `ExportJsonEnv` only. `term_roundtrip`/`env_roundtrip` compare printed
  strings (`String.eqb` of the reprint, `env_equiv_dec`). All quoted environments are kept (nat, add,
  vector, le_trans, point, universes, mutual, cofix, inverted) and still round trip, as do the quoted
  terms and `every_constructor`. The token-format examples are rewritten as JSON lines: odd names
  (now with quote, backslash, a control byte and the empty component), `tVar` printed but not parsed
  or checked-printed, a huge id (looked up, not allocated), cut mid-line, a hand-written app chain
  and environment, a decreasing id, and a DAG.
- New: mutations of the printed `quoted_add` environment, all by `vm_compute`:
  - the meta line: the full one, without `format.version`, or with unknown members is accepted;
    no dialect, version 2, another name, or a dialect that is not an object is refused;
  - truncation: a cut after the first declaration line gives one declaration; cuts 3 bytes before
    the end and in the middle are refused; a second meta line or an appended Lean `def` line is
    refused.
- The WP4/WP5 examples (record kinds, memo, sort shift, forward reference, duplicate id, `in` id 0,
  `imax` in a sort, no dialect, dialect version 2, Lean `def` line) stay where they are
  (`ExportJsonTerm.Examples`, `ExportJsonEnv.Examples`). The header of `ExportTests.v` points to them
  instead of duplicating them.
- `export/FORMAT.md` is the normative spec. It covers section 1 as corrected, the Lean-reader rule
  (exact top-level key sets; Rocq-only data as inner keys or new tags only), the Num-marker kername
  encoding (root first), the sort shift and the translator's different reading of Lean `Type`
  (`Type@{Set+1}`), the id rules (strictly increasing; the root of a term file is the last `ie`
  line; eager resolution of every line), the header order with term lines anywhere, optional
  `relevance` in declarations, `sort` as an expression id, the lenient dialect object (no other
  meta member is read), `proj.typeName` naming the mutual block, `c_object_exact` rejecting
  repeated keys, byte strings, the writer's canonical form with a complete example, the list of
  theorems, and the versioning policy.

### WP6  Pipeline switch  (dep: WP5b)
- `pipeline/Inputs.v`: tests written as `tests/<name>.ndjson`; manifest unchanged in shape.
- `pipeline/run_tests.sh`: `.r4a` -> `.ndjson`; keep the fixpoint check (output re-run must be
  byte-identical); negative tests: truncated file (cut in the middle of a line: a prefix of the
  file at a line boundary is a valid file), garbled file, and EVERY file in
  `pipeline/tests/lean/*.ndjson` (the two lean4export fixtures copied from
  `tools/lean-template-import/tests/`) must give PARSE ERROR with the Rocq-only entry
  (`checker.exe --rocq`, see WP10) ; wrap each run in `timeout 300`.
- `pipeline/Driver.v`, `main.ml`, `shell.ml`: unchanged except names (still `infinite_fuel`);
  `export_tests.exe` prints `.ndjson`.
Acceptance: `make -C pipeline test`: the same 30 verdicts as before WP1 (manifest), fixpoint
property on every ACCEPT, negative tests PARSE ERROR, Lean fixtures PARSE ERROR under the Rocq
parser; peak memory/time on `synthetic_2000` within 3x of the WP0 gate numbers (memo names/levels).

Status: done.
- `TemplateExportPipeline.v` imports `ExportJsonEnv(exportable_env, print_env, parse_env, canon_env,
  env_equiv, parse_print_env_canon, env_equiv_canon)`. The names and statements are unchanged.
  `exported_check` states `ExportJsonEnv.exportable_env`, which `checked_trans_supported` gives
  directly. The bridge (`exportable_json_token`, `exportable_ctx_json_token`,
  `exportable_ibody_json_token`, `exportable_env_json_token`) is deleted. `ExportJsonTerm(exportable)`
  is not imported, because nothing in the file uses it any more.
- Deleted: `ExportKeywords.v`, `ExportTokens.v`, `ExportCodec.v`, `ExportAtoms.v`, `ExportTerm.v`,
  `ExportEnv.v`. `ExportTests.v` was ported in WP5b, not deleted. The `ExportJson*` names are kept,
  with no rename.
- `pipeline/Inputs.v` requires `ExportJsonEnv` and `ExportTests`. It still needs `ExportTests` for the
  quoted environments (`quoted_nat`, `quoted_add`, ...), so that require stays, deviating from the
  review's suggestion. `export_tests` prints with `ExportJsonEnv.print_env`. The smoke-test entry points
  are dropped from `Separate Extraction`, since the JSON layer is now the pipeline. `export_tests.ml`
  writes `tests/<name>.ndjson`. `main.ml` and `Driver.v` are unchanged apart from comments.
- `pipeline/Makefile`: `extracted/.stamp` depends on `$(wildcard ../export/theories/*.vo
  ../safechecker/theories/*.vo)`, so rebuilding either library re-extracts. This was checked by
  touching a `.vo`.
- `pipeline/run_tests.sh` wraps every run in `timeout ${R4A_TIMEOUT:-300}`. Exit 124 is reported as
  TIMEOUT, and a run without a verdict as `CRASH(code)`; both are failures. The fixpoint check is kept.
  New cases built from `tests/add.ndjson`:
  - `cut_at_line`: up to the first declaration line, so one declaration. This is a valid file:
    ACCEPT and fixpoint.
  - `cut_mid_line` (5 lines plus 10 bytes) and `cut_last_line` (the last 3 bytes dropped): PARSE ERROR.
  - `garbled`, `no_dialect` (`format.dialect` removed), `dialect_version` (`"2"`), `dialect_name`,
    `two_metas`: PARSE ERROR.
  - `lean_def_after_header` and `lean_def_at_end` (a Lean `def` line in a Rocq file): PARSE ERROR.
  - `fixtures/lean/{DirectImport,Features,QuotImport}.ndjson` (fail at the meta line): PARSE ERROR.
- Results: all 28 manifest verdicts are the same as before the switch (22 ACCEPT with byte-identical
  fixpoint, 6 REJECT). The 13 new cases behave as expected. `failures: 0`; the whole suite takes 7.4s.
- Timings (`/usr/bin/time`, this machine):

  | run | before (token format, `97961dee0` binary) | after (`rocq4all` JSON) |
  |---|---|---|
  | `checker.exe` on `synthetic_2000` (parse+check+print) | 2.69s, 291MB | 2.40s, 253MB |
  | `checker.exe` on `stdlib_nat` (REJECT) | 0.46s, 49MB | 0.50s, 41MB |
  | `print_env` on `synthetic_2000` | 0.40s (token), 0.54s (JSON) | 0.49s |
  | `print_env` on `stdlib_nat` | 0.05s (token), 0.09s (JSON) | 0.09s |
  | `parse_env` on `synthetic_2000` | 0.51s (token), 0.42s (JSON) | 0.42s |
  | file size of `synthetic_2000` / `stdlib_nat` | 3.9MB / 0.67MB | 5.5MB / 0.99MB |

  The printer and parser times are CPU time inside a scratch benchmark linked against
  `pipeline.cmxa`. Its process peak (about 230MB) is dominated by the test data of `Inputs`, so the
  printer's own memory is the difference: about +120MB (token) and +176MB (JSON) on
  `synthetic_2000`. The "before" column of the JSON printer used the smoke-test extraction in the old
  binary. The earlier figure of 10.7s for `synthetic_2000` is not reproduced: the current binary
  takes 2.7s. This is well within the 3x bound.
- Level memo (`765b02edc` bucketed vs its parent's linear list), on the same `ExportJsonEnv` built in
  a scratch copy: `print_env` on `synthetic_2000` takes 0.46s in both variants, and 0.09s in both on
  `stdlib_nat`. These files have few distinct levels, so the bucketing makes no difference here. It
  only matters for files with many distinct levels.
- Review fixes of WP5 done here:
  - section 1 states optional relevance (only `case.relevance` is always present), `IB.sort` as an
    expression id of a `sort`/`prop` record, the header order with term lines anywhere, the line
    shapes and the memoization across the file;
  - a comment on `lbucket` mixing name ids (`LParam`) and level ids;
  - FORMAT.md additions: the writer's meta values, nothing before the meta line (no BOM; the
    reader skips whitespace), memoized `in`/`il` lines from earlier declarations.

Notes for WP9/WP10:
- `checker_outcome`, `checker_main_bounded` and friends still have the WP6 shape (`CheckParseError |
  CheckRejected | CheckAccepted`). WP9 replaces them with `unified_main_bounded`/`checker_outcome`
  with `CheckDeclined`/`CheckImportRejected`. `exported_check` already states the JSON
  `exportable_env`/`print_env`/`parse_env`. WP9 only adds `detect_dialect out = Some DRocq` and the
  `import_env` conjunct.
- `run_tests.sh` greps the verdict word from stdout and matches `" $VERDICT "`. When WP10 renames
  PARSE ERROR to DECLINED for Lean input under `--rocq`, update the expectations of the
  `lean_*`/`no_dialect`/`dialect_*` cases. In the default detect mode, `no_dialect` becomes a Lean
  file. It then fails in `parse_lean` (no `lean` member is required, but `format.version` 3.1.0
  is present, and the first Rocq-only tag, `univs`, is not a Lean record), so it is still a parse
  error.
- The Lean fixtures are read from `pipeline/fixtures/lean/` (not `tests/`, which is regenerated).
- `Inputs.v`'s `Separate Extraction` lists only the three entry points. WP10 adds `reprint`,
  `bisect_*` and the unified runs there or in `Driver.v`.
- `R4A_TIMEOUT` is the timeout knob. Keep its name, or rename it consistently in `test_import.py`.

### WP7  Lean 3.1 AST, parser, printer — `export/theories/LeanAst.v`, `LeanFormat.v`  (dep: WP2; parallel to WP3-6)
AST (ids kept, resolution is the translator's job):
```
Inductive lname_rec := LNStr (pre : N) (s : string) | LNNum (pre : N) (i : N).
Inductive llevel_rec := LLSucc (l : N) | LLMax (a b : N) | LLIMax (a b : N) | LLParam (n : N).
Inductive binfo := BDefault | BImplicit | BStrictImplicit | BInstImplicit.
Inductive lexpr_rec := LEBVar (n : N) | LESort (l : N) | LEConst (n : N) (us : list N) | LEApp (f a : N)
  | LELam (n ty body : N) (bi : binfo) | LEPi (n ty body : N) (bi : binfo) | LELet (n ty val body : N) (nondep : bool)
  | LEProj (tn : N) (idx : N) (s : N) | LENat (s : string) | LEStr (s : string) | LEMData (data : list (string * json)) (e : N).
Inductive hints := HAbbrev | HOpaque | HRegular (n : N).   Inductive safety := SUnsafe | SSafe | SPartial.
Record laxiom := { ax_name : N; ax_levelParams : list N; ax_type : N; ax_isUnsafe : bool }.
Record ldef := { def_name; def_levelParams; def_type; def_value : N; def_hints : hints; def_safety : safety; def_all : list N }.
Record lthm := { thm_name; thm_levelParams; thm_type; thm_value; thm_all }.
Record lopaque := { op_name; op_levelParams; op_type; op_value; op_isUnsafe : bool; op_all }.
Inductive quot_kind := QType | QCtor | QLift | QInd.   Record lquot := { q_name; q_levelParams; q_type; q_kind }.
Record linductive_val := { iv_name; iv_levelParams; iv_type; iv_numParams; iv_numIndices : N; iv_all : list N; iv_ctors : list N;
  iv_numNested : N; iv_isRec iv_isUnsafe iv_isReflexive : bool }.
Record lctor_val := { cv_name; cv_levelParams; cv_type; cv_induct; cv_cidx; cv_numParams; cv_numFields : N; cv_isUnsafe : bool }.
Record lrec_rule := { rr_ctor : N; rr_nfields : N; rr_rhs : N }.
Record lrec_val := { rv_name; rv_levelParams; rv_type; rv_all; rv_numParams; rv_numIndices; rv_numMotives; rv_numMinors : N;
  rv_rules : list lrec_rule; rv_k : bool; rv_isUnsafe : bool }.
Inductive ldecl := LAxiom (a : laxiom) | LDef (d : ldef) | LThm (t : lthm) | LOpaque (o : lopaque) | LQuot (q : lquot)
  | LInductive (types : list linductive_val) (ctors : list lctor_val) (recs : list lrec_val).
Inductive lline := LName (id : N) (r : lname_rec) | LLevel (id : N) (r : llevel_rec) | LExpr (id : N) (r : lexpr_rec) | LDecl (d : ldecl).
Record lfile := { lf_meta : list (string * json); lf_lines : list lline }.
Definition lean_wf (f : lfile) : bool.   (* meta: format.version = "3.1.0" and no format.dialect key; in/il ids >= 1;
                                            ids unique per table; every reference points to an earlier id of the right table
                                            (0 allowed for in/il refs); LENat string is decimal *)
Definition parse_lean (s : string) : option lfile.   (* first line meta (exactly one), then records (exact top-level key
                                                        set, c_object_exact/c_tagged); rejects dialect key;
                                                        natVal integer accepted and stored as its decimal string;
                                                        unknown keys inside tag objects ignored; unknown top-level key set -> None *)
Definition print_lean (f : lfile) : string.          (* meta printed raw; records canonical, sorted keys, natVal string *)
```
Theorems
```
Theorem parse_print_lean f : lean_wf f = true -> parse_lean (print_lean f) = Some f.
Theorem parse_lean_wf s f : parse_lean s = Some f -> lean_wf f = true.
Corollary lean_parse_print_parse s f : parse_lean s = Some f -> parse_lean (print_lean f) = Some f.
```
Fixtures: `pipeline/tests/lean/DirectImport.ndjson`, `QuotImport.ndjson` (copied from upstream),
and a hand-written `pipeline/tests/lean/Features.ndjson` covering `mdata` (lean4export only emits
it with `--export-mdata`), `nondep:true`, `natVal`, `strVal`, `imax`, `num` names, all four
`binderInfo`s, all `hints`/`safety` variants, `axiom`, `opaque`, `quot`, sparse ids, and
Python-style whitespace plus `é` escapes (byte-identity not required for this one).
Acceptance: theorems; `checker.exe --reprint` (WP10) on the two lean4export fixtures is
byte-identical (`cmp`); on `Features.ndjson` reprint∘parse is a fixpoint after one round.

Status: done. Theorems as stated (`parse_print_lean`, `parse_lean_wf`, `lean_parse_print_parse`,
closed under the global context). Deviations and details (also in the file headers):
- Fixtures live in `pipeline/fixtures/lean/` (DirectImport, QuotImport, Features), NOT
  `pipeline/tests/lean/`: `pipeline/tests/` is git-ignored and deleted by `run_tests.sh`
  (`rm -rf tests`) and `make clean`. WP6/WP10 must use `pipeline/fixtures/lean/*.ndjson`.
- Extra file `export/theories/LeanTests.v` (after `LeanFormat.v` in `_RocqProject.in`): small
  positive/negative `vm_compute` examples and the acceptance checks: the two lean4export fixtures
  reprint byte-identically (`reprint_identical`), `Features.ndjson` reprints to a different
  string which then reprints identically (`reprint_fixpoint`). The fixtures are copied there as one
  string literal per line (a single ~30KB literal overflows Rocq's parser stack); keep them in
  sync if the files change. Also checked by an extraction smoke test (not committed):
  `cmp` identical on both fixtures, fixpoint on Features.
- `parse_lean` = `parse_lean_syntax` (meta line, then one line at a time, `parse_items`) followed by
  the `lean_wf` check, so `parse_lean_wf` holds by construction; `parse_print_lean_syntax` is the
  unconditional syntactic round trip.
- `lean_wf` checks exactly the plan's list (meta `format.version = "3.1.0"` and no
  `format.dialect`; in/il ids >= 1; unique ids per table, sparse allowed; references to earlier
  ids of the right table, 0 allowed for names/levels; `natVal` decimal). Id sets are
  `PositiveSet`s (`N.succ_pos`). Duplicate declarations, unsafe/partial, block shapes are WP8's.
- Top level: a declaration is a one-key object; a name/level/expr record is a two-key object with
  the id key and the tag in either order. Any other key set (extra key, duplicated key, second
  meta line) fails, as in lean4export's reader. Inner objects are lenient (unknown keys ignored,
  first occurrence of a duplicated key wins; Lean's own JSON parser keeps the last one, which only
  matters for malformed input).
- Strictness kept from lean4export's reader: `binderInfo` (four values) and `nondep` are required;
  `mdata.data` must be an object (kept raw as `list (string * json)`, printed as read);
  `max`/`imax` are exactly two-element arrays; unknown `quot.kind`/`safety`/`hints`/`binderInfo`
  are parse errors.
- Leniency: `natVal` as a JSON integer (stored as `print_N n ""`, printed as a string);
  `opaque` without `isUnsafe` reads as `false` (as lean4export's reader) and is always printed.
  A `natVal` string must be digits only (Lean's `String.toNat?` also accepts `_` separators).
- No sum combinator was needed and `ExportJson*.v` are untouched; local helpers in `LeanFormat.v`:
  `mk_ljcodec`, `c_dfield` (always printed, default when absent), `c_N2`, `c_members`,
  `c_natval`, `c_hints` (hand-written sum).
- Notes for WP8/WP10: an unknown quotient kind is now a parse error (DECLINED, 2), where upstream's
  `lean_export.ml` rejected it (1) — `test_import.py` only checks accepted/not accepted, but a strict
  exit-code comparison will differ on the "unknown quotient primitive" mutation. Other parse-level
  failures (unknown/duplicate ids) were already `error` (2) upstream. A 3.0.0 file (e.g.
  lean4export's `examples/Nat.add_succ.ndjson`) is a parse error. Extracted speed: ~15µs/line to
  parse (27MB, 600k synthetic lines: 7s syntax, 2s `lean_wf`, 9s print, 2GB peak with OCaml
  char-list bytestrings).

- Review follow-ups (separate commit): the meta line codec (`jenc_meta`/`jdec_meta`, `jdec_meta_inv`)
  and the dialect-neutral lookups `meta_format`/`format_version`/`format_dialect` moved to the new
  `export/theories/ExportMeta.v` (after `ExportJsonCodec.v` in `_RocqProject.in`, before both dialects;
  `assoc`, so first occurrence wins); `meta_wf` uses them. `parse_lean` checks `meta_wf` right after
  the meta line (`parse_lean_with`), before reading records. New `parse_lean_meta : parse_lean s = Some f
  -> exists rest, parse_line s = Some (jenc_meta (lf_meta f), rest)`. `LeanTests.v` prints the
  assumptions of the theorems (closed).

### WP8  Translator port — `export/theories/LeanQuotient.v`, `LeanTranslate.v`  (dep: WP7; unverified)
Port of `lean_export.ml` (the semantic checks of `read`: single meta, unsafe/partial declined,
duplicate/misnamed declarations, quotient names/arities, unknown ids, duplicate universe
parameters) and `direct_template.ml` (+ `template_util.ml`, `quotient_template.ml`) to Rocq,
in the Partial library's `orec` monad (`From Partial Require Import Util Monad Partial PFix Effects`,
`From MetaRocq.SafeChecker Require Import PartialFixpoint`):
```
Inductive ires (A : Type) := IOk (a : A) | IReject (msg : string) | IDecline (msg : string).
Record istate := { st_symbols : SymMap.t symbol;   (* keyed by the JSON rendering of the Lean name, as upstream's kn *)
  st_globals : KernameMap.t global_decl; st_busy st_done : KernameSet.t; st_decls : global_declarations }.
(* one call type for the two mutually recursive clusters of direct_template.ml *)
Inductive call :=
  | CWhnf (st : istate) (t : term) | CApplyType (st : istate) (ty : term) (args : list term)
  | CInfer (st : istate) (ctx : context) (t : term) | CSort (st : istate) (ctx : context) (t : term)
  | CAnnotate (st : istate) (ctx : context) (t : term) | CProject (st : istate) (ctx : context) (k : nat) (c : term)
  | CTranslate (st : istate) (env : uenv) (e : N) | CReference (st : istate) (n : lname) (us : list Sort.t)
  | CEnsure (st : istate) (n : lname) (mask : N)
  | CBuildQuot .. | CBuildInductive .. | CBuildRecursor .. | CImport (st : istate) (decls : list ldecl).
Definition answer (c : call) : Type := (* term | Sort.t | global_env | unit ... per constructor *).
Definition ret (c : call) : Type := ires (answer c * istate).
Definition step (c : call) : orec call ret (ret c) :=  (* body of each upstream function; recursive calls are
  `r ← call (CWhnf st t) ;;` (MonadNotations); `ires` threading by a local bind; list iterations are
  structural folds in the orec monad *) ...
Definition run_call (c : call) : partial (ret c) := computational_pfix step c.
Definition import_lean (f : lfile) : partial import_result :=
  match resolve f with                            (* lean_export.ml checks; pure, total *)
  | IReject m => p_ret (ImportRejected m) | IDecline m => p_ret (ImportDeclined m)
  | IOk (st, decls) => p_map (fun r => match r with IOk (Σ, _) => ImportOk Σ | IReject m => ImportRejected m | IDecline m => ImportDeclined m end)
                             (run_call (CImport st decls)) end.
```
Everything else is an exact port: the `tVar "projection:<json name>:<k>"` placeholder,
kername scheme `(MPfile ["LeanDirect"], render(name) ++ "@" ++ mask)`, `LeanDirectQuotSignatures`,
`Nat` literals <= 100000 expanded to `S` chains, strings/mutual/nested declined, 12-universe
limit, `mdata` looked through, result `{| universes := empty; declarations := ...; retroknowledge := empty |}`.
No budget: upstream's `tick`/10M steps are dropped. Extraction: `computational_pfix` erases
to a `let rec` (`Wf.Fix`); `orec_inst` extracts to a plain recursive interpreter of the call
tree (one allocation per call; fine at fixture/tutorial scale). First acceptance step: inspect
`pipeline/extracted/PartialFixpoint.ml` and `PFix.ml` and confirm `computational_image` and
`orec_inst` are plain `let rec`s whose proof arguments are `__`; if not, rewrite the cluster
with structural `fuel` run at `infinite_fuel` (section 0).
Acceptance: on the two fixtures and every mutation of `test_import.py`, the same exit code as
the upstream OCaml importer (differential run of the old `tools/lean-template-import` build if
available, else the expected values hard-coded in the ported script), with timeouts counted
as REJECT; no theorem. Known exception: the "unknown quotient primitive" mutation is a parse
error (2) here and a rejection (1) upstream (WP7 makes an unknown `quot.kind` a parse error).

Status: done. Recursion scheme: Partial, as planned (no fuel fallback, no `infinite_fuel` in the
translator). Deviations and details (also in the file headers):
- `LeanQuotient.v` holds `template_util.ml` too (outcome type `ires` = `IOk | IReject | IDecline`,
  resolved names `lean_name := list lean_comp` with `NStr`/`NNum`, `show_name`, `render_name` =
  `Yojson.Safe.to_string` of the name with yojson's escaping, `kn`, `binder`, `products`, `take`,
  `drop`, ...) and `quotient_template.ml`. `LeanTranslate.v` holds `lean_export.ml`'s checks
  (`resolve`) and `direct_template.ml` (`step`, `import_lean`).
- The export library comes before the safe checker, so `LeanTranslate.v` cannot import
  `MetaRocq.SafeChecker.PartialFixpoint`; it carries an identical copy, `translator_pfix`
  (`Acc_intro_generator 1000 (wf_partial f)`, same body).
- `resolve` first turns the id tables into trees (`xlev`, `xexpr`, shared in memory; `mdata` is
  replaced by its expression, names by their component lists), in file order, and performs upstream's
  per-declaration checks in upstream's order, stopping at the first failure. `whnf`/`infer`/`annotate`/
  `project` take only the translated declarations (`genv`, a `KernameMap`); `translate`/`ensure` take
  and return `istate` (`st_globals`, `st_busy`/`st_done` as `KernameSet`s of `kn n mask`,
  `st_decls`). The symbol table (keyed by `(MPfile [], render_name n)`) is a section variable of `step`.
  The `call` type has one more constructor, `CImport`, for the top-level loop. `level`, `apply_type`,
  `sort_of` and the `build_*` functions are plain functions in the `orec` monad (`mlet`), not calls.
- Exactness: OCaml's evaluation order is reproduced where it decides the first failure or the order of
  declarations (arguments and constructor fields right to left, so `App f x` translates `x` first, `Lam`/
  `Pi` the body first, `Let` body, type, value; `List.map`/`List.init`/`let ... and ...` left to right).
  OCaml's structural equality is replaced by the tests it performs (`tRel j`, `eq_inductive`,
  `Kername.eqb`, `Instance.eqb` for the recursor's own instance, a permutation test for
  `List.sort compare indices = List.sort compare (vars nf nf)`). `abstract` is split into a check
  (`bad_self_reference`, same traversal) and the pure substitution.
- `import_result := ImportOk | ImportParseError | ImportDeclined msg | ImportRejected msg` is defined in
  `LeanTranslate.v` (WP9 should reuse it, not redefine it); `import_lean` never returns
  `ImportParseError`. Upstream's 10M-step budget is dropped.
- Extraction check (scratch extraction of `parse_lean`, `import_lean` and the bounded checker):
  `translator_image` is `let rec fix_F x = orec_inst f .. (f ..) (fun y _ _ -> fix_F (y,__))`, and
  `orec_inst` is `let rec orec_inst f a e r = match e with Rocq_o_ret x -> x | Rocq_o_grd (_, k) ->
  orec_inst f a (k __) r | Rocq_o_rec (x, k) -> orec_inst f a (k (r x __ __)) r`; `import_lean f`
  is a `partial` record, run as `(import_lean f).value __`.
- Differential test (scratch harness): the old OCaml importer (`lean_export.ml`, `direct_template.ml`,
  `quotient_template.ml`, `template_util.ml` unchanged except `string`/`unstring` for `ExtrOcamlChar`
  bytes) was built against the same extraction (packed as `Metalean_checker`, a stub instead of
  `Conversion_hook`, yojson 3.0.0 compiled from `~/.opam/rocq.9.2/lib/yojson/*.ml`) and run side by side
  with the port on every input; when both import, the two Template environments are compared with
  OCaml's `=`. Results: both fixtures ACCEPT (0) with identical environments; all 18 checks of
  `test_import.py` give the expected verdict, with the same exit code as upstream except "unknown
  quotient primitive" (2 vs 1, above); 30 hand-written cases (natVal 5/100000/100001/integer/huge,
  strVal, mdata, imax/max, unbound universe, names with quotes, backslashes, control bytes and UTF-8,
  letE, unexported/cyclic references, universe arity, 12/13 universes, axioms, unsafe/partial, opaque,
  theorem of a type, mutual, nested, unsafe inductive, constructor metadata, reserved `rec` name)
  agree in exit code and environment; 3600 random well-referenced mutations of the two fixtures (1800 each) agree
  except where the mutation broke the schema (a boolean field set to an integer: parse error here,
  ignored upstream). Timing: both fixtures translate in ~0.04s and check in ~0.04s; natVal 100000
  translates in 0.5s, but only with a raised stack (`ulimit -s unlimited`); at the default 8 MB
  stack it overflows (WP10 handles this).
- Known differences from upstream (all on input lean4export does not produce, or upstream's budget):
  (1) unknown `quot.kind`: 2 vs 1; (2) a parse error anywhere is reported (2) before any semantic
  check, while upstream stops at the first failing line, so a semantic rejection (1) on an earlier line
  wins there; (3) WP7's parser requires every field lean4export writes with its type and known enum
  values (`binderInfo`, `hints`, `safety`, `k`, `isUnsafe` as booleans, ...), upstream reads only the
  fields it uses; conversely upstream's `safe` also looks for `isUnsafe`/`safety` keys on records that do
  not have them (`thm`, or `safety` on an `axiom`), which the parser ignores; (4) `natVal` strings: digits
  only here, OCaml's `int_of_string` also takes `_`, `0x..`, a sign; numbers beyond OCaml's `int` (ids,
  `num` name components) are errors upstream, plain `N` here; (5) no translation budget: upstream
  declines after 10^7 steps, the port runs until it finishes (or the harness timeout); a stack overflow
  is a decline upstream, an OCaml exception here.


Notes for WP9/WP10 from WP8:
- Reuse `LeanTranslate.import_result`. `LeanQuotient` exports short names (`app` = `mkApps`, `rel`,
  `ind`, `kn`, `binder`, `inst`, `take`, `drop`, `products`, ...); `app` shadows `List.app` by name,
  so import it last or qualify.
- The executable evaluates `(import_lean f).value __` (Partial's extraction pattern); `step` is
  `Obj.magic`ed by extraction, harmless.
- WP10's differential run can rebuild the old importer as described in WP8's status (pack the pipeline
  extraction as `Metalean_checker`, yojson from source, two-line `template_util.ml` change) before the
  OCaml sources are deleted.

### WP9  Unified entry and pipeline soundness — `export/theories/ImportUnified.v`, `safechecker/theories/TemplateExportPipeline.v`  (dep: WP5, WP7, WP8)
```
Inductive dialect := DRocq | DLean.
Definition detect_dialect (s : string) : option dialect.     (* first line parses as {"meta":...}; DRocq iff meta.format.dialect present *)
Inductive import_result := ImportOk (Σ : Ast.Env.global_env) | ImportParseError | ImportDeclined (msg : string) | ImportRejected (msg : string).
Definition import_env (s : string) : partial import_result :=
  match detect_dialect s with
  | Some DRocq => p_ret (match parse_env s with Some Σ => ImportOk Σ | None => ImportParseError end)
  | Some DLean => match parse_lean s with Some f => import_lean f | None => p_ret ImportParseError end
  | None => p_ret ImportParseError end.
Theorem dialects_disjoint s Σ f : parse_env s = Some Σ -> parse_lean s = Some f -> False.
Theorem import_env_rocq s Σ : parse_env s = Some Σ -> import_env s ↦ ImportOk Σ.
Theorem import_env_lean s f : parse_lean s = Some f -> import_env s ≈ import_lean f.          (* partial_eq *)
Theorem import_env_parse_error s : parse_env s = None -> parse_lean s = None -> import_env s ↦ ImportParseError.
Corollary import_env_print Σ : exportable_env Σ = true -> import_env (print_env Σ) ↦ ImportOk (canon_env Σ).
```
(`import_env` is `partial` only because of the translator; on the Rocq dialect it is `p_ret`.
The executable evaluates `value (import_env s) __`, see WP10; `import_lean` recurses directly.)

Pipeline, extracted entry (replaces `checker_main_bounded`):
```
Inductive checker_outcome := CheckParseError | CheckDeclined (msg : string) | CheckImportRejected (msg : string)
  | CheckRejected | CheckAccepted (out : string).
Definition outcome_of_import {cf} (res : elaboration_resources cf) (r : import_result) : checker_outcome :=
  match r with
  | ImportOk raw => match check_template_environment_bounded res raw with Some result => export_checked result | None => CheckRejected end
  | ImportParseError => CheckParseError | ImportDeclined m => CheckDeclined m | ImportRejected m => CheckImportRejected m end.
Definition unified_main_bounded {cf} (res : environment_resources cf) (fuel : nat) (s : string)
    (h : defined (import_env s)) : checker_outcome :=
  outcome_of_import (resources_at_fuel res fuel) (value (import_env s) h).
Definition exported_check raw result Σt out : Prop :=   (* today's conjuncts plus *)
  ... /\ out = print_env Σt /\ parse_env out = Some (canon_env Σt) /\ env_equiv Σt (canon_env Σt)
  /\ detect_dialect out = Some DRocq /\ import_env out ↦ ImportOk (canon_env Σt).
Theorem unified_main_bounded_sound {cf} res fuel s h out : unified_main_bounded res fuel s h = CheckAccepted out ->
  exists raw result Σt, import_env s ↦ ImportOk raw
    /\ check_template_environment_bounded (resources_at_fuel res fuel) raw = Some result /\ exported_check raw result Σt out.
Lemma unified_main_bounded_parse_error {cf} res fuel s h : unified_main_bounded res fuel s h = CheckParseError <-> import_env s ↦ ImportParseError.
Lemma unified_main_bounded_rocq {cf} res fuel s Σ h : parse_env s = Some Σ ->
  unified_main_bounded res fuel s h = outcome_of_import (resources_at_fuel res fuel) (ImportOk Σ).
```
Pipeline, proof-level fuel-free entry (replaces `checker_main`; not extracted):
```
Definition unified_main {cf} (res : environment_resources cf) (s : string) : partial checker_outcome :=
  p_bind (import_env s) (fun r => match r with
    | ImportOk raw => p_bind (check_template_environment res raw) (fun result => p_ret (export_checked result))
    | ImportParseError => p_ret CheckParseError | ImportDeclined m => p_ret (CheckDeclined m) | ImportRejected m => p_ret (CheckImportRejected m) end).
Theorem unified_main_sound {cf} res s out : unified_main res s ↦ CheckAccepted out ->
  exists raw result Σt, import_env s ↦ ImportOk raw /\ check_template_environment res raw ↦ result /\ exported_check raw result Σt out.
Theorem unified_main_run {cf} res fuel s h out : unified_main_bounded res fuel s h = CheckAccepted out -> defined (unified_main res s) /\ unified_main res s ↦ CheckAccepted out.
   (* via check_template_environment_defined; note FuelSearch: the partial run may pick an earlier fuel and a different
      certificate, so only "defined" and the outcome constructor are related, not the printed output, unless
      export_checked is shown fuel-independent; state the weaker `defined (unified_main res s)` if the second conjunct resists *)
Theorem unified_main_defined_bounded {cf} res s (h : defined (unified_main res s)) :
  exists fuel h', unified_main_bounded res fuel s h' = value (unified_main res s) h.   (* via check_template_environment_run *)
```
`export_checked` is unchanged (`trans_global_env` of the certificate; `None` unreachable by
`checked_trans_global_env`).
Acceptance: all theorems; `Example` by `vm_compute`: `detect_dialect` on the two fixture
first lines is `Some DLean`, on `print_env quoted_nat.1` is `Some DRocq`;
`unified_main_bounded unbounded_quoted_resources 1000 (print_env quoted_nat.1) _` computes to
`CheckAccepted _` (`vm_compute`; the `defined` proof for the Rocq dialect is `I`-like from `p_ret`).

Status: done (`9269d55a1`).
- `export/theories/ImportUnified.v` (after `LeanTranslate.v`): `dialect`, `detect_dialect` exactly as in the
  WP5 sketch (`parse_line`, `jdec_meta`, `meta_has_dialect`), `import_env` via `import_in d s` (Rocq: `p_ret
  (import_rocq s)`; Lean: `parse_lean` then `LeanTranslate.import_lean`), reusing `LeanTranslate.import_result`.
  Proved: `detect_rocq`, `detect_lean`, `dialects_disjoint`, `import_env_rocq`, `import_env_lean` (`≈`, from the
  Leibniz `import_env_lean_eq`), `import_env_parse_error`, `import_env_print`, and `import_env_ok_inv` (an
  `ImportOk` comes from `parse_env` or from `parse_lean` + `import_lean`). `parse_env_dialect` of WP5 is
  `detect_rocq`. `reprint` (printer of the detected dialect) lives here, not in `Driver.v`.
  `ImportUnifiedTests.v`: `detect_dialect` is `Some DLean` on the three Lean fixtures, `Some DRocq` on
  `print_env quoted_nat.1`, `None` on a non-meta line and on `""`; `reprint` gives `DirectImport` and the
  printed `nat` back.
- `TemplateExportPipeline.v`: `checker_outcome`, `outcome_of_import`, `unified_main_bounded`, `unified_main`,
  `exported_check` (two new conjuncts) as planned; `checker_main*` are deleted. Theorems: `unified_main_bounded_sound`,
  `unified_main_bounded_parse_error`, `unified_main_bounded_rocq`, `unified_main_sound`, `unified_main_run`,
  `unified_main_defined_bounded`. Deviation: `unified_main_run` states
  `defined (unified_main res s) /\ exists out', unified_main res s ↦ CheckAccepted out'` (the weaker form the plan
  allows: the fuel search may find another certificate), mirroring the old `checker_main_bounded_defined`; the old
  `checker_main_run` direction (unbounded output = bounded output at some fuel) is `unified_main_defined_bounded`,
  which covers every outcome, not only acceptance.
- `TemplateExportPipelineTests.v` (safechecker, after `TemplateUnboundedCheckerTests.v`): `unified_main_bounded
  unbounded_quoted_resources 1000 (print_env quoted_nat.1) _` is `CheckAccepted _` by `vm_compute` (~60s); the
  definedness proof is `proj1 (import_env_print _ _)`. `Print Assumptions` of the pipeline theorems: only the
  pre-existing `guard_checking`, `guard_checking_correct`, `proof_irrelevance` and the primitive-type axioms.
- Extraction: the definedness argument is a `Prop` at the end of the entry points, so extraction drops it
  entirely: `run_checker_sprop : String.t -> checker_outcome`, and `unified_main_bounded` evaluates
  `(import_env s).value __` itself. The shell passes nothing.

### WP10  Executable, CLI, tests  (dep: WP9)
`pipeline/Driver.v` (as today, generalized):
```
Parameter infinite_fuel : nat.  Extract Constant infinite_fuel => "let rec f = Datatypes.S f in f".
Definition run_checker_sprop (s : string) : defined (import_env s) -> checker_outcome :=
  unified_main_bounded executable_sprop_resources infinite_fuel s.      (* same for prop *)
Definition reprint (s : string) : option string.           (* Rocq: parse_env then print_env; Lean: parse_lean then print_lean *)
Definition bisect_sprop (s : string) : defined (import_env s) -> option (nat * string).   (* binary search over declaration prefixes
                                                             with check_template_environment_bounded at infinite_fuel; plain code, no theorem *)
Separate Extraction run_checker_sprop run_checker_prop reprint bisect_sprop bisect_prop export_tests.
```
Extracted types: `string -> __ -> checker_outcome`; the trusted shell passes the erased
definedness proof `__` (the Partial library's own extraction pattern, `Partial/Examples.v`).
`pipeline/main.ml` (trusted shell): `checker.exe [--sprop|--prop] [--rocq|--lean] [--bisect] [--reprint] INPUT [OUTPUT]`.
`--rocq`/`--lean` force a dialect (tests: a Lean file under `--rocq` must be DECLINED); default: detect.
Verdict words and exit codes: `ACCEPT` 0 (OUTPUT written if given), `REJECT` 1 (`CheckRejected`
or `CheckImportRejected`, message on stderr), `DECLINED` 2 (`CheckParseError`, printed as
`PARSE ERROR`, and `CheckDeclined` with its message), usage 3. `--reprint`: writes the reprint
to OUTPUT, exit 0, or 2. `--bisect` on REJECT prints "First failing declaration #k: name".
No `--fuel`; `METALEAN_FUEL` and `METALEAN_CONVERSION` are ignored with a warning.
`pipeline/run_tests.sh`: every run wrapped in `timeout ${R4A_TIMEOUT:-300}`; exit 124 is
reported as TIMEOUT and counts as a failure (no test is expected to time out).
`tools/lean-template-import/run.sh`/`build.sh` become thin wrappers around `make -C pipeline`
and `pipeline/checker.exe` (no arena extraction, no `yojson`); `README.md` updated (no fuel,
exit codes, dialect, timeouts). `tests/test_import.py` ported: executable =
`pipeline/checker.exe`, `--bisect` kept, `MetaLean conversion` assertion dropped,
`TimeoutExpired` reported as a failure, expectations unchanged; add cases: each fixture with
`--rocq` -> 2; `print_env` output of a Rocq test with `--lean` -> 2; byte-identical `--reprint`
of the two fixtures; a Rocq-dialect file whose meta lacks `dialect` -> 2.
Note (from the WP7 review): `run_tests.sh` must run the byte-identical `--reprint` of
`pipeline/fixtures/lean/{DirectImport,QuotImport}.ndjson` on the real files with the extracted binary
and `cmp` them, so that the string copies of the fixtures in `LeanTests.v` cannot drift unnoticed.
Acceptance: `make -C pipeline test` green (WP6 criteria + the new Lean cases: both fixtures
ACCEPT, their outputs are Rocq dialect and re-check to byte-identical output); `python3 -I
tools/lean-template-import/tests/test_import.py pipeline/checker.exe` all PASS with the same
exit codes as upstream (section 0); old OCaml importer sources removed; tutorial differences
(if the arena is available) listed in the commit message.

Status: done (`fa74dfba8`, `59bde2836`; CLI in `9269d55a1`).
- `pipeline/Driver.v`: `run_checker_sprop/prop` (= `unified_main_bounded ... infinite_fuel`), `bisect_sprop/prop`
  (binary search over declaration prefixes with the bounded checker at `infinite_fuel`; returns the prefix length
  and `string_of_kername` of its newest declaration; no theorem). `Inputs.v` extracts `run_checker_sprop
  run_checker_prop ImportUnified.reprint ImportUnified.detect_dialect bisect_sprop bisect_prop export_tests`.
- `pipeline/main.ml`: `checker.exe [--sprop|--prop] [--rocq|--lean] [--bisect] [--reprint] INPUT [OUTPUT]`,
  flags in any order, OUTPUT optional. Exit codes 0 `ACCEPT`, 1 `REJECT` (checker, or `CheckImportRejected` with
  `rejected: msg` on stderr), 2 `DECLINED` (`declined: msg` on stderr) or `PARSE ERROR`, 3 usage (unknown flag
  such as `--fuel`, two sort or dialect flags, wrong arity). `--rocq`/`--lean` are implemented in the shell with
  the extracted `detect_dialect`: a file detected as the other dialect is DECLINED before anything runs (a
  refusal, so it cannot weaken `unified_main_bounded_sound`); a file without a meta line goes on to PARSE ERROR.
  `Stack_overflow`, `Out_of_memory` and `Sys_error` are DECLINED (2). `METALEAN_FUEL`/`METALEAN_CONVERSION` give a
  warning. No `--fuel`.
- `run_tests.sh` (`ulimit -s unlimited`, `R4A_TIMEOUT` kept): the 28 manifest tests, the WP6 negative tests (all
  still PARSE ERROR in detect mode; `no_dialect` under `--rocq` is DECLINED, and `no_meta` is new), the Lean
  fixtures (DirectImport/QuotImport ACCEPT with byte-identical re-check of the output under `--rocq`, Features
  REJECT by the translator, all three DECLINED under `--rocq`, a Rocq file DECLINED under `--lean`), `--reprint`
  byte-identical on DirectImport/QuotImport/add and a fixpoint on Features, the 32 crafted files against
  `fixtures/lean/crafted/manifest` (verdict and exit code), `--bisect` on `bad_ill_typed`
  (`First failing declaration #2: Driver.ill_typed`), natVal 100000 at a 1 MB stack (DECLINED, 2), five usage
  errors. Result: `failures: 0` in 14s; verdict lines: 38 ACCEPT (each with an identical fixpoint), 19 REJECT,
  12 DECLINED, 14 PARSE ERROR. natVal 100000: 1.7s, 370 MB (its output re-checks in 2.6s, 715 MB).
- `tools/lean-template-import`: `build.sh` = `make -C pipeline checker.exe`, `run.sh` = stack raised +
  `exec pipeline/checker.exe` (`METALEAN_BISECT` -> `--bisect`). `tests/test_import.py`: 29 checks pass (the 18
  upstream ones, natVal 100000/100001, both fixtures under `--rocq`, output is rocq4all and re-checks with and
  without `--rocq`, output under `--lean`, output without `format.dialect`, byte-identical `--reprint` of both
  fixtures); RLIMIT_STACK raised to the hard limit, timeouts and crashes are failures, exit 1 on any failure.
  `tests/fuzz.py`: checker alone, seed 2026, 300 mutations per fixture, 0 failures (DirectImport: 29 ACCEPT,
  231 REJECT, 22 DECLINED, 18 PARSE ERROR; QuotImport: 26/241/12/21). The OCaml sources and yojson are deleted.
- Differential evidence: the crafted cases and the two `diff_2_*` files are in `pipeline/fixtures/lean/crafted`
  with the manifest; the README documents the five differences and a verified recipe to rebuild the old importer
  from `72a514d9e` (extraction without `ExtrOcamlChar`, packed as `Metalean_checker`, stub `Conversion_hook`,
  yojson from source). With that rebuild: the 35 fixture/crafted files agree in exit code except the two
  `diff_2_*` (2 vs 0, expected); 3600 fuzzed mutations (seed 2026 x 300 and seed 7 x 1500 per fixture) agree in
  exit code; the old importer passes the 18 pre-port checks of the new `test_import.py`. The arena tutorial is not
  on this machine: no tutorial differences measured.
- Docs: tools README (CLI, verdicts, dialects, stack/timeouts, five differences, tests, differential evidence,
  rebuild recipe), top-level README section, FORMAT.md (detection and the CLI dialect options).

### WP11  Optional  (dep: WP10)
- Term memoization in the verified printer (DAG output), with `prints` extended as for names.
- `import_env_lines : list string -> ...` with `concat_lines` lemma if memory on large Lean
  exports becomes an issue (shell splits lines).
- `rocq_lines_shared`: a test (not a theorem) that every shared record of a Rocq output is
  accepted by lean4export's `Export/Parse.lean` up to the first Rocq-only tag.

Status: item 3 done; items 1 and 2 not done (no memory issue observed). Item 3 is
`pipeline/lean_reader.lean`, run by step 8 of `pipeline/run_tests.sh`, optional: skipped with a
message without a lean4export checkout (`R4A_LEAN4EXPORT`, default
`$HOME/research/repro/lean4export`) or a Lean (`R4A_LEAN`, default the toolchain of the checkout's
`lean-toolchain` under elan, v4.33.1 here, else `lean` on the PATH). It compiles lean4export's
`Export/Parse.lean` alone (it imports only Lean core) into `tests/out/lean` with `lean --root=. -o`,
so the checkout is not modified and lake is not needed, and runs the script with `lean --run`
(about 0.6s per file, 20s for the whole step). Checks: Lean's `parseStream` reads the two lean4export
fixtures (43 and 34 constants; the hand-written `Features.ndjson` has a blank line, which Lean's
reader rejects, so it is not used); a crafted file of shared records with every extra inner key
(`relevance` on `forallE`/`lam`/`letE`, `ind`/`npars` on `proj`); and for each of the 28 Rocq outputs of
the manifest (a) the meta line and the lines before the first Rocq-only record (often none: `univs` is
the second line unless names precede it), (b) the meta line and every shared record not referring to a
dropped expression (e.g. 9448 of 22923 records of `stdlib_nat`), both read, and (c) the full file
fails with `Unknown export object with keys [univs]`. Since (a) is often trivial, (b) is the
substantive check of the Lean-reader rule (FORMAT.md section 5).

---------------------------------------------------------------------------------------
## 4. Theorem inventory (what must exist at the end)
JSON: `parse_print_json`, `parse_print_line`, `parse_print_lines`, `parse_lines_print_lines_parse`.
Atoms: `decode_kn_encode_kn`, `decode_binder_encode_binder`, `universe_chain_roundtrip`, `sort_leaves_roundtrip`, canon `Equal` lemmas.
Terms: `parse_print_term_file`, `parse_term_file_exportable`, `parse_print_term_file_checked`.
Envs: `parse_print_env_canon`, `parse_print_env`, `print_env_injective`, `env_equiv_dec_spec`, `parse_print_env_checked`, `parse_env_exportable`, `parse_print_parse`.
Support: `exportable_mkApps` (conditional), `trans_app_shaped`, `trans_supported`, `checked_trans_supported`.
Lean: `parse_print_lean`, `parse_lean_wf`, `lean_parse_print_parse`.
Unified: `dialects_disjoint`, `import_env_rocq`, `import_env_lean`, `import_env_parse_error`, `import_env_print`.
Pipeline: `unified_main_bounded_sound` (the extracted program), `unified_main_bounded_parse_error`, `unified_main_bounded_rocq`, `unified_main_sound`, `unified_main_run`, `unified_main_defined_bounded` (proof-level `partial` entry); reused from upstream: `check_template_environment_run/defined/sound`.

## 5. Risks and notes for implementers
- WP0 is the largest risk (upstream +65k/-34k); do not start WP1 before the gate.
- The WP7 branch (`unified-import-lean`) runs in parallel: `export/_RocqProject.in` will
  conflict on merge (both add files after `ExportJsonCodec.v`; keep both, atoms first), and
  `ExportJsonCodec.v` gained an appended section in WP3 that WP7 copies locally (take WP3's).
- Reuse estimate: ~50% of `ExportTerm.v` proofs, ~70% of `ExportEnv.v`; the `enc_app`
  prepend lemmas disappear (JSON values are trees); `prints` gains the memo invariant.
- `Instance.t` in this fork is `list Universe.t`; `const.us` entries are max-chains.
- `tLetIn na def ty body` vs Lean `letE{type,value,body}`: field order differs; map by name.
- Lean fixtures never contain `mdata`/`nondep:true` (lean4export strips them by default).
- lean4export's reader requires `natVal` to be a string; ours prints strings always.
- Names of Lean-imported declarations print as `LeanDirect.0.<json>@<mask>`; acceptable.
- Rejection by the checker is "no certificate found" (fuel exhaustion and typed rejection are
  not distinguished by `check_template_environment_bounded`); at `infinite_fuel` a run accepts,
  rejects, or (translator divergence) runs until the harness timeout.
- Extraction of `partial`/`orec` code produces `Obj.magic` in places (as in the Partial
  library's own `Examples.v`); the shell supplies `__` for the erased definedness proof of
  `import_env`. If WP8's extraction check fails, the translator falls back to structural fuel
  at `infinite_fuel`, and `import_env` becomes total (then `h` arguments disappear).
