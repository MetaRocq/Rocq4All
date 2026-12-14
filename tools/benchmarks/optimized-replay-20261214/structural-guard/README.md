# Structural recursion checks on CSLib and Mathlib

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
proves a local property of recursive calls. Connecting it to typed PCUIC
obligations remains open. The native checker lacks an overall correctness proof.
