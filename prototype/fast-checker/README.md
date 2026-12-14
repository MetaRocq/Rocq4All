# Experimental CSLib checker

Build the upstream native pipeline under the repository's Rocq switch, then run
`prototype/fast-checker/build.sh OUTPUT_DIRECTORY`. The script copies the
rewritten extraction and replaces the ordinary LN constant worker in the copy.
The resulting executable runs the upstream sealed Lean importer and its
translation and annotation DAG memoization with
`fast_checker --incremental --ln --lean INPUT.ndjson`.

Use `fast_checker --template-first --lean INPUT.ndjson` to translate the
complete Lean export before checking. This mode builds the same translation
and annotation skeletons, releases the input and translator state before
replay, and uses the LN declaration worker with the final universe environment
and retroknowledge. Checked opaque bodies are sealed under the same
retroknowledge condition as in incremental LN mode. Phase checkpoints report
elapsed time and declaration counts. This mode returns a verdict without a
serialized environment.

Set `FAST_CHECKER_TESTS=1` when invoking `build.sh` to run the native worker
tests for hash collisions, table growth, binder depth during substitution
and cache cleanup on normal and exceptional exits. It also checks both
true and false equality claims against the standard and modified definitions
of `Nat.gcd`. The traversal tests exercise shared subterms under different
binders, changes in the local context and isolation between import states.

The LN worker applies universe assignments while converting polymorphic
constant types and bodies. Each assignment has its own table of source
nodes keyed by physical identity. Both the table and its LN terms live
for one declaration. Forms such as casts and fixpoints still pass through
Template substitution to retain the original checks and source metadata.
The cache tests compare the results with separate substitution and
conversion under different assignments.

For applications of the same abbreviation, the worker tries unfolding
before recursively comparing arguments. This avoids comparing discarded
arguments. When unfolding does not settle equality, the existing
congruence check still applies, with its projection guard intact.

During inference, consecutive products or lambdas can share an opening
pass. Each domain is instantiated with the preceding typed variables and
checked for relevance before extending the list. The worker opens the
remaining body once, with the innermost variable first. Closed tails use
the inference cache, and explicit local contexts retain single-binder
opening. Cache tests compare inferred types and rejection reasons for
both paths.

Template-first translation shares rendered keys within one translation.
Generated references can allocate the same Lean name many times. The
cache hashes all components and compares names by physical identity or
exact Lean name equality, including the distinction between string and
numeric components. It clears after 524,288 distinct entries.
A root-local table keeps the first result for
each expression stamp. When translating a chain of applications, the
worker visits arguments from right to left as before. It delays building
the flattened Template term and annotation skeleton of each intermediate
prefix until that prefix is requested. The annotation memo uses both the
context stamp and the expression stamp. These mutable tables are private
to the sequential native traversal, which evaluates each continuation once.

The fast build stores Template terms in weak slots. A hash selects the
initial slot. Reuse requires the existing exact node comparison, including
child identities. After 24 probes, collisions go to the original weak
table. Both tables reset together after one million insertions. The slot
array and parallel hashes reserve about 32 MiB on a 64-bit runtime.

The native build rewrites only the temporary extraction. It memoizes
dependency heights and inductive block operations within each traversal.
Naming and abstraction include the binder depth in their keys. The
Template-first driver caches successful translation requests within one
declaration. It still executes imports and dependency registration in
order. Annotation reuses results only within one root and with the same
local context. For canonical applications of unchanged atoms the
annotator can return its input directly. Encoded projections and binders
still take the full annotation path.

Set `FAST_CHECKER_CARRY_INDEX=1` when invoking `build.sh` to test a carried
name and positivity-rank index in Template-first replay. Each accepted
declaration extends one native hash table. Temporary extensions of the
current checked prefix use the entries they prepend and then the table.
Other prefixes use the existing extracted indexes. This option patches only
the copied extraction and has no correctness proof. It reports direct,
temporary-prefix and fallback lookup counts at the end of replay.

Set `FAST_CHECKER_LN_INFERENCE=1` when invoking `build.sh` to test strict LN
inference in `--template-first` mode. The copied extraction routes arity,
field, index, constructor-type and Nat-registration inference through LN.
Template conversion, structural, positivity, universe and primitive
declaration checks retain their existing workers. The experiment opens
Template contexts into typed LN variables and reuses inference answers
within a declaration and one typing configuration. Reentrant Nat
registration uses a separate LN arena. Both arenas clear at scope exit.
The executable reports bridge requests and inference cache hits and misses.
A failed native judgment rejects and an unsupported operation declines,
with no fallback to a backup checker.

Add `FAST_CHECKER_LN_CUMUL=1` to route the copied extraction's
`direct_check` comparisons through native LN cumulativity too. This covers
checks of local definitions, dependent arguments and constructor indices,
as well as Nat registration. The comparison shares the active inference
arena when the declaration prefix and universe model match. The existing
inductive worker still checks the structure of the block, performs
positivity and variance checks, and exposes heads where necessary.

If ordinary conversion gets stuck on two neutral terms, typed η first
checks that the inferred types are convertible. For an eligible record,
the worker compares the corresponding relevant projections. For a function,
it compares both applications to one fresh typed variable. A pending pair
guard prevents recursion on the same comparison. The native η tests accept
equality of two variables of type `PProd True True` and reject the same
claim for `PProd True Nat`.

For `Nat.gcd`, the worker checks the Nat and Bool literal families and runs
the extracted GCD entry validator before reducing a pair of literals. The
result of validation is cached for the current declaration. If validation
fails the worker uses ordinary unfolding.

The experimental worker has no global reduction fuel or arena cap. It uses
declaration-local LN caches, the upstream checked views, registered Nat
arithmetic shortcuts, and checks typed native strings against their canonical
expansion before lowering them to it. The default build uses the upstream
encoded LN worker after a failed or unsupported fast attempt, and the
upstream inductive and registered primitive workers. The experimental
worker has no correctness proof.

`ROCQ4ALL_PROGRESS_FILE` enables per-declaration JSONL progress.
`ROCQ4ALL_FAST_LOG` records outcomes and fast and fallback times for
ordinary constants. Neither setting changes the checking result.

## Structural recursion checks

To enable the extracted structural guard, rebuild the pipeline under the
repository's configured Rocq switch and build the native worker as follows.

```sh
make pipeline
FAST_CHECKER_STRUCTURAL_GUARD=1 FAST_CHECKER_TESTS=1 \
FAST_CHECKER_CARRY_INDEX=1 FAST_CHECKER_LN_INFERENCE=1 FAST_CHECKER_LN_CUMUL=1 \
  prototype/fast-checker/build.sh /tmp/guarded-checker
ulimit -s unlimited
OCAMLRUNPARAM=o=120 /tmp/guarded-checker/fast_checker --lean --template-first INPUT.ndjson
```

The guarded build only accepts Template-first invocations. It passes
the extracted nested structural guard to the existing recursive guard for
both inductives and constants. It reports direct successes, nested successes
and rejections on stderr. The default build keeps its original shape checks.

Guarded builds contract the leading lambdas of ordinary, nested and mutual
recursor rules using the extracted `TemplateDeltaHeights.beta_apply`.
This exposes recursive calls to the direct structural check before closing
recursive references. To test the guard with the previous translation,
also set `FAST_CHECKER_CONTRACT_RECURSORS=0` at build time.

The [CSLib and Mathlib measurements](../../tools/benchmarks/optimized-replay-20261214/structural-guard/README.md)
describe the experimental benchmark driver and the remaining proof gap
for the nested check.
