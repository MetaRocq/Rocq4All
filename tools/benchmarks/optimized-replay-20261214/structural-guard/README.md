# Structural recursion checks on CSLib and Mathlib

These measurements come from the guard development recorded at
`092911228`. They predate the port to the newer Template-first driver on
`fully-annotated-syntax`.

## Full exports with the strict guard and verified unit thunk shape

Both full exports passed with the general nested guard disabled. This
build first tries the existing structural check. The extended check
handles the remaining blocks using constructor paths and list callbacks.
Failure of both checks rejects the block.

| Library | Checks | Fast constants | Original structural | Case | List | Rejected |
|---|---:|---:|---:|---:|---:|---:|
| CSLib | 430,894 | 426,376 | 6,481 | 8 | 143 | 0 |
| Mathlib | 763,613 | 756,322 | 10,884 | 7 | 139 | 0 |

| Library | Parsing | Setup | Translation | Checking | Wall time | Peak GiB |
|---|---:|---:|---:|---:|---:|---:|
| CSLib | 00h01min41s | 00h00min50s | 00h05min57s | 00h13min39s | 00h22min07s | 13.00 |
| Mathlib | 00h03min41s | 00h02min26s | 00h16min27s | 00h39min05s | 01h01min39s | 30.53 |

The [strict measurements](strict.csv) use the optimized GRH driver with
the updated extracted translation and guards. CSLib ran on CPU 4 with
a 60s declaration limit, followed by Mathlib on CPU 11 without that limit.
Each used one worker, `--lean --template-first` and `OCAMLRUNPARAM=o=120`.
The slowest Mathlib check was the private `ProofWidgets.Penrose.Diagram`
proof at 120.95s. Wall times were 12.4% and 13.6% longer respectively
than the earlier contracted runs below. Single runs cannot isolate the
cost of the guard change.

The audits matched the input hashes, ordered source and declaration
names, and all check and constant outcomes against the earlier contracted
runs. No constant or index lookup fell back. The audits did not compare
the translated terms for equality.

The guard restricts functional access after a
[checked counterexample](../../../../safechecker/theories/template-typechecker/GuardChecker/TemplateFunctionalFieldAccessibility.v)
showed how a fully applied field could return the unchanged major.
The [proofs](../../../../safechecker/theories/README.md#list-elimination)
cover structural descent and immediate forcing of unit thunks. PCUIC
typing of genuinely cyclic blocks accepted only by the extension remains open.

## CSLib extended Template guard, 2026-12-15

The optimized GRH driver with `FAST_CHECKER_MIXED_GUARD=enforce` accepted
430,894 translated declarations from 409,596 source declarations. The run
used CPU 4, one worker, `OCAMLRUNPARAM=o=120`, and the 60-second declaration limit.
All 6,632 guard calls passed, including 6,481 structural checks, 8 constructor
paths and 143 list callbacks. No block was pending or unsupported.

| Parsing | Setup | Translation | Checking | Wall time | Peak GiB |
|---:|---:|---:|---:|---:|---:|
| 00h01min44s | 00h00min51s | 00h05min58s | 00h13min38s | 00h22min11s | 13.00 |

`TemplateMixedGuard.recursive_guard_descent` proves termination of the
nonstructural call relation for unit thunk forcing. Generalizing the
Rose/List set-model equations to arbitrary mutual blocks remains open.

## Earlier CSLib skeleton-only coverage, 2026-12-15

Two sequential runs used the optimized GRH driver, one worker on CPU 4,
`OCAMLRUNPARAM=o=120`, and the same 60-second declaration limit.
Both translated 409,596 source declarations to 430,894 declarations.

* Enforcement rejected `Lean.Syntax.rec` (mask 0) after 339 declarations.
  The block failed both the structural test and the nested candidate test.
* Audit accepted all 430,894 declarations in 00h22min03s with the strict
  guard deciding acceptance. Both guards ran, so the time includes both.

| Guard | Structural | Needs annotations | Outside mixed shape | Case | List |
|---|---:|---:|---:|---:|---:|
| Mixed audit | 6,481 | 0 | 151 | — | — |
| Strict | 6,481 | — | — | 8 | 143 |

The original mixed guard recognized a singleton Rose/List recursor
with seven leading lambdas. Supplying annotations alone would leave
all 151 unsupported blocks outside its candidate shape.

## Earlier measurements with the nested guard

The optimized native LN checker accepted both full Lean exports. With
recursor contraction, the direct structural check handled 97.82% of CSLib
guard calls and 98.71% of Mathlib guard calls. The nested check accepted
the remaining calls.

| Library | Guard and translation | Parsing | Setup | Translation | Checking | Wall time | Peak GiB |
|---|---|---:|---:|---:|---:|---:|---:|
| CSLib | Shape checks only | 00h01min34s | 00h00min45s | 00h05min05s | 00h12min24s | 00h19min49s | 13.00 |
| CSLib | Structural | 00h01min33s | 00h00min45s | 00h05min03s | 00h12min30s | 00h19min51s | 13.00 |
| CSLib | Structural with contraction | 00h01min33s | 00h00min46s | 00h05min15s | 00h12min07s | 00h19min41s | 13.00 |
| Mathlib | Shape checks only | 00h03min47s | 00h02min12s | 00h14min10s | 00h34min23s | 00h54min33s | 30.53 |
| Mathlib | Structural with contraction | 00h03min46s | 00h02min15s | 00h14min33s | 00h33min42s | 00h54min17s | 30.53 |

[Phase measurements and input and binary hashes](phases.csv) record each
run in seconds. Times above are rounded independently. Each configuration
ran once. Mathlib’s 16.31s wall time difference includes both the guard and
the translation change. It cannot isolate the cost of the guard.

## Guard activity

| Library | Contract recursor rules | Calls | Direct | Nested | Rejected |
|---|---|---:|---:|---:|---:|
| CSLib | No | 6,923 | 0 | 6,923 | 0 |
| CSLib | Yes | 6,923 | 6,772 | 151 | 0 |
| Mathlib | Yes | 11,313 | 11,167 | 146 | 0 |

Counts represent invocations. One declaration can contribute multiple
calls. The guard checks uniform relevance and tries direct structural
descent first, then nested descent if needed. The checker retains the
existing fixpoint shape checks. It rejects cofixpoints. In a separate
negative control, replacing a fixpoint body with a call on unchanged
arguments passed the shape checks and failed the structural check.

## Measurement scope

Each run used a single worker, `--lean --template-first` and
`OCAMLRUNPARAM=o=120`. The two guarded CSLib runs ran sequentially
on CPU 4 with a 60s limit per translation and declaration check.
Mathlib used CPU 11 without that limit, matching the [baseline](../README.md).
Its slowest check took 111.89s.

The audits matched the input hashes, all source ordinals and names, checked
declaration names in order and constant outcomes against the baseline.
CSLib had 409,596 inputs, 430,894 checks and 426,376 constants. Mathlib had
731,671 inputs, 763,613 checks and 756,322 constants. All constants used the
native worker, with zero fallback. The audits did not compare translated
terms field by field.

The full benchmarks used the experimental GRH driver and its extraction.
The same contracted binary ran both libraries. The [ordinary build](../../../../prototype/fast-checker/README.md#structural-recursion-checks)
on this branch extracts the guards directly from Rocq and exposes both modes.
The measurements above apply to the experimental binaries.

The direct guard has a [soundness theorem for typed blocks](../../../../safechecker/theories/template-typechecker/GuardChecker/TemplateStructuralGuardTyping.v)
under staged translation and the kernel assumptions. The [nested guard](../../../../safechecker/theories/template-typechecker/GuardChecker/TemplateNestedStructuralGuard.v)
proves a local property of recursive calls. The
[formal analysis](../../../../safechecker/theories/README.md#structural-template-guards)
shows why a nested success after direct failure cannot certify the unchanged
block under the current PCUIC structural rule. The counts above record
executable decisions. The native checker lacks an overall correctness proof.

## Targeted list elimination replay

A later experiment used the [list elimination build](../../../../prototype/fast-checker/README.md#reuse-listrec-for-nested-inductives).
Each export requested the distinct owners of nested successes from the
full classification, plus `String.instInhabited` and dependencies. Requesting
each name once can omit universe specializations from the full export.
The following counts apply only to these smaller exports.

| Export | Owners | Inputs | Checks | Fast constants | Original direct | Direct list | Nested before | Nested after |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| CSLib | 70 | 5,300 | 9,059 | 8,266 | 524 | 63 | 74 | 11 |
| Mathlib | 67 | 5,293 | 9,045 | 8,257 | 521 | 61 | 71 | 10 |

Both versions used the same list translation. The earlier guard sent
all blocks that failed the original structural check to the nested check.
The new guard first tries the direct list check. Both runs for each
export accepted the same ordered constant names with all fast outcomes
successful and zero guard rejections. The new runs used one worker on CPU
4, sequentially, with `OCAMLRUNPARAM=o=120` and a 60s declaration limit.
The [well-foundedness proof](../../../../safechecker/theories/README.md#list-elimination)
covers the direct list decisions.

The ten remaining Mathlib calls fall into four groups in a diagnostic
replay of the same selection.

| Observed form | Outer inductive |
|---|---|
| A local fixpoint remains | `Lean.PrefixTreeNode`, `Lean.Json`, `Lean.Elab.InfoTree`, `Lean.Widget.MsgEmbed` |
| A projected field is applied as a function | `Lean.ImportedTree`, `Lean.Meta.DiscrTree.Trie` |
| A singleton block also references an enclosing binding | `Lean.PersistentArrayNode`, `Lean.Widget.TaggedText` |
| A case on another type without a list fold | `Lean.AsyncList` (`Except`), `Lean.Language.Lean.CommandParsedSnapshot` (`Option`) |

## Direct constructor cases

A subsequent one-worker replay used the same selections and settings.
The direct traversal now also accepts blocks that pass with list head
propagation disabled. This covers the case analysis on `Option` and
`Except`. The [NestedCases fixture](../../../lean-template-import/tests/NestedCases.lean)
checks both constructors of each type. It went from two nested calls to
two direct case calls with zero nested calls.

| Export | Original direct | Direct case | Direct list | Nested | Rejected |
|---|---:|---:|---:|---:|---:|
| CSLib | 524 | 2 | 63 | 9 | 0 |
| Mathlib | 521 | 2 | 61 | 8 | 0 |

All 8,266 CSLib and 8,257 Mathlib fast constants matched the previous
targeted replay in name, order and outcome. Both replays kept the nested
guard enabled for the remaining blocks.

### Strict direct guard on the selected exports

This intermediate build checked fully applied singleton helpers against
both their own major and the enclosing block. It allowed arbitrary saturated
functional fields, a rule superseded by the restricted thunk check above. The dispatcher has no nested fallback. A block that fails both
the original structural check and the extended direct check is rejected.

| Selected export | Checked declarations | Fast constants | Original direct | Direct case | Direct list | Rejected |
|---|---:|---:|---:|---:|---:|---:|
| CSLib | 9,059 | 8,266 | 524 | 4 | 70 | 0 |
| Mathlib | 9,045 | 8,257 | 521 | 3 | 68 | 0 |

All constants matched the previous selected exports in name, order and
outcome. Both runs used one worker on CPU 4 with `OCAMLRUNPARAM=o=120`.
The [descent proof](../../../../safechecker/theories/README.md#list-elimination)
states the accessibility hypothesis for functional results and the
remaining PCUIC typing limitation.
