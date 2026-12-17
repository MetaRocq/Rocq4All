# CSLib and Mathlib replay on 14 December 2026

The optimized Rocq4All checker accepted both full Lean exports. Wall time fell
by **38.3% on CSLib** and **46.3% on Mathlib**. Each library ran once with
one worker. The optimized runs were sequential.

| Library | Checker | Parsing | Setup + translation | Checking | Wall time | Peak RSS (GiB) |
|---|---|---:|---:|---:|---:|---:|
| CSLib | Previous | 00h01min38s | 00h08min00s | 00h22min29s | 00h32min07s | 13.06 |
| CSLib | Optimized | 00h01min34s | 00h05min50s | 00h12min24s | **00h19min49s** | 13.00 |
| Mathlib | Previous | 00h03min16s | 00h21min11s | 01h17min09s | 01h41min36s | 34.81 |
| Mathlib | Optimized | 00h03min47s | 00h16min22s | 00h34min23s | **00h54min33s** | 30.53 |

[Phase measurements in seconds](phases.csv) label the optimized build
`delta`. Historical logs combine setup and translation. The optimized
CSLib run spent 00h00min45s on setup and 00h05min05s on translation.
Mathlib spent 00h02min12s and 00h14min10s respectively. Times are rounded
independently. Wall time excludes generating and hashing the export.

See also the [structural guard measurements](structural-guard/README.md).

## Coverage

| Library | Input records | Declarations checked | Fast constants | Fallbacks | Translation intervals | 20 slowest checks |
|---|---:|---:|---:|---:|---|---|
| CSLib | 409,596 | 430,894 | 426,376 | 0 | [CSV](cslib-translation.csv) | [CSV](cslib-slowest.csv) |
| Mathlib | 731,671 | 763,613 | 756,322 | 0 | [CSV](mathlib-translation.csv) | [CSV](mathlib-slowest.csv) |

For each library the audit matched the historical input digest, every checked
declaration name in order and every constant outcome. Translation introduces
auxiliary declarations. The interval files include setup in the first interval
and the final collection in the last. The intermediate measurements used the
GRH name cache before its repair. The intermediate Mathlib run finished
translation but stopped during checking.

Two checks warrant further investigation. The private Mathlib proof
`ProofWidgets.Penrose.Diagram._proof_1` took 109.64s to check, up from
8.24s. CSLib’s slowest check, `Equiv.Finset.disjUnionEquiv_symm_left`,
took 20.92s versus 0.0024s. These single observations do not establish
how much of each delay is reproducible.

## What changed

- Repeatedly constructed string references filled the translation cache with
  distinct objects for equivalent names. Comparing all Lean name components
  reduced translation of CSLib inputs 120,001–130,000 from 117.776s to 6.288s
  in a sampled prefix run. Changing the hash alone took 132.140s. The two
  pre-repair CSLib runs spent 710.092s on setup and translation with overlap
  and 692.143s in isolation.
- Restoring typed η resolved the rejection of
  `CategoryTheory.discreteCategory._proof_1`. The tests accept equality of
  proof-only records and reject the analogous claim with a data field.
- Unfolding matching abbreviations before comparing discarded arguments
  resolved a stall on `Polynomial.Bivariate.swap._proof_1`. The corrected
  checker took about 8ms on that proof in the full replay.

## Measurement scope

Both optimized measurements used the same experimental GRH driver and
extraction with `--lean --template-first` and `OCAMLRUNPARAM=o=120`.
Mathlib ran on logical CPU 11 without a declaration deadline, as in its
historical benchmark. CSLib ran on CPU 4 with a 60s per-declaration limit.
Only the optimized driver logged individual translation times.

The [ordinary checker](../../../prototype/fast-checker/README.md) at
`092911228` used a different extraction. Its strict and default builds passed the
native cache, GCD and typed η tests and both reduced Mathlib cases. The full
timings above apply to the experimental driver. The checks are empirical.
The native worker lacks an overall formal correctness proof.

The inputs use lean4export 3.1.0 and Lean 4.37.0-nightly-2026-11-17.
Regenerating Mathlib at revision `b0acc7a5e2eaf68d5fc97ae71a631b65c9536ada`
reproduced the historical export byte for byte.

| Artifact | SHA-256 |
|---|---|
| CSLib export | `8a259f93afcf27f4f6e2d970cdd3f2399b04cb465d7fd50f9ada91ace1daa97f` |
| Mathlib export | `abd8102532783ffa0401346884de311982188f24f9460f40c27f55c114d3664c` |
| Previous checker | `89345ce471c4b1e3053797c17493feef3627623b4325dc0f6325a9311c177678` |
| Optimized checker | `b2e4de994356a06e91e3f230714f0f60fa1585f96a938595a15f1f5e5d217121` |
