# Compact-parser CSLib benchmark

The [results and optimization notes](../../../prototype/fast-checker/README.md#full-cslib-run-with-the-compact-parser)
cover the Dec 3, 2026 run. The checker uses the published compact importer and
native LN replay. The full run used eager annotations and the existing term
interner.

## Reproduce the run and reports

Build the [native checker](../../../prototype/fast-checker/README.md#build-and-run)
with all three native flags. Run these commands from the repository root with
the paths for your checkout and the pinned export. Sampling requires Linux
x86-64, a C compiler, and an unstripped checker. The reports require Python
3.11+ and GNU binutils.

```sh
tools=tools/benchmarks/cslib-compact-full
ulimit -s unlimited
python3 "$tools/run.py" --sample "$checker" "$input" "$run"
python3 "$tools/compare.py" "$baseline" "$run" > "$run/comparison.txt"
python3 "$tools/profile_run.py" "$run" > "$run/profile.txt"
python3 "$tools/profile_run.py" "$run" --replay-cases > "$run/replay-cases.txt"
python3 "$tools/source-window.py" "$input" 250001 260000 > "$run/slow-window.tsv"
```

The runner creates a new run directory. It records binary and export hashes,
the verdict and exit status, phase checkpoints, ordered progress, native
worker timers, GNU time statistics, and RSS samples at 20s intervals. The
comparator requires two completed `ACCEPT` runs and checks the ordered
declaration names, kinds, and input digest. The sampler records leaf instruction pointers
at 10 ms CPU intervals. It attributes time to phases, source intervals,
and slow replay events. OCaml page-table lookup appears in work such as
hashing and comparison as well as in GC.

The original full runs are under these shared-workspace paths:

- Compact parser and reports: `/home/rocq4lean/artifacts/cslib-compact-full.NCNK4U`
- Baseline: `/home/rocq4lean/artifacts/cslib-ln-cumul-full.E1VhtR`
- Pinned export: `/home/rocq4lean/cslib-downstream-data/b0acc7a5e2eaf68d5fc97ae71a631b65c9536ada/cslib.ndjson`

## Annotation shortcut for review

[annotation-shortcut.patch](annotation-shortcut.patch) is the measured prototype
against generated `pipeline/_build` sources from `3185c3939`. Review or apply
it in a copy of the extraction with `patch -p1`. Rebuild the extracted archive
and link a native checker before running it. The original prototype build,
scripts, environment comparisons, and native logs are in
`/home/rocq4lean/artifacts/efficient-cslib-annotation.6Wkroi`.

The prototype uses a spare AST metadata bit for annotation-invariant
applications. Review the extent of the identity predicate against
`step_annotate`, `amemo`, and the mutual-inductive annotation override.
Also check the metadata mask and preservation of exact interning. The
prefix A/B used `CSLIB_MARK_ANNOTATION=1` in both arms and enabled
`CSLIB_SKIP_ANNOTATION=1` only in the treatment. Use the same settings for
a full-export comparison so both arms construct the same metadata.

The separate whole-theorem fusion experiment increased elapsed time from
444.6s to 518.4s on 60,000 sources with matching raw and checked environments.
Its prototype and parity logs are in
`/home/rocq4lean/artifacts/efficient-cslib-whole-theorem.9WibBk`.
