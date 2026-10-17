# Conversion benchmarks

From the repository root, after configuring the development:

```sh
opam exec --switch=rocq-dev -- make -C safechecker -f benchmarks/Makefile
```

The target first builds SafeChecker, then compiles `ConversionBenchmarks.v`.
Each labelled timing runs `vm_compute` on a complete conversion call and
checks its verdict. Timings exclude importing dependencies and checking the
final proof. Each evaluation has a 20-second timeout.

The suite covers:

- Acceptance of neutral application spines whose stored binder names differ,
  at 8, 16 and 32 arguments.
- Refutation propagated through 16, 32 and 64 product codomains.
- Acceptance after 8, 16 and 32 nested fixpoint applications whose recursive
  argument needs guarded singleton elimination.
- Acceptance after 8, 16 and 32 tail observations of a cofixpoint.
- Beta chains of length 8, 16 and 32, comparing the deep comparator
  `isconv_term`, run with the concrete total normalizer, against the public
  checker `isconv_term_view`.

The first four groups and the view half of the last group call
`isconv_term_view`, which takes no normalization function. The deep half
supplies `normalization_from_deep_normalization`, so it exercises the
effective backend. Input typing and metatheoretic certificates remain
parameters, as in the checker's computation tests.

This suite is optional and outside `_RocqProject`, so ordinary compilation
has no benchmark timing output. Compare timings on the same machine and switch;
these examples do not measure every checker path or total build time.

## Local results

Two runs on 2026-10-17 in `rocq-dev`, at commit `c4406a49`, in VM evaluation
seconds. The runs agreed to within 0.01 seconds; the table shows the first.

| Workload | Sizes | Seconds |
| --- | --- | --- |
| Application congruence | 8 / 16 / 32 arguments | 0.030 / 0.019 / 0.119 |
| Product refutation | 16 / 32 / 64 products | 0.005 / 0.012 / 0.034 |
| Guarded fixpoint arguments | 8 / 16 / 32 applications | 0.018 / 0.113 / 0.724 |
| Cofixpoint observations | 8 / 16 / 32 tails | 0.001 / 0.008 / 0.031 |
| Deep comparator, concrete backend | 8 / 16 / 32 beta steps | 0.102 / 0.178 / 2.323 |
| View checker | 8 / 16 / 32 beta steps | rounded to zero at the displayed precision |

All 18 cases returned the expected verdict. Separate probes, outside the
default suite, with the same 20-second limit:

| Workload | Sizes | Seconds |
| --- | --- | --- |
| Application congruence | 64 / 128 / 256 arguments | 1.02 / 6.34 / over 20 |
| Deep comparator, concrete backend | 64 beta steps | over 20 |
| View checker | 64 / 128 / 256 beta steps | 0.027 / 0.003 / 0.013 |

Compared with the run of 2026-10-15, before the totality proof and the
attempt-based drivers, application congruence at 32 arguments went from
6.931 to 0.119 seconds, and 64 arguments now finish in about a second
instead of exceeding the limit. It still grows roughly sixfold per doubling
from 32 arguments on, so the spine remains the steepest curve in the suite.
Product refutation, guarded fixpoints and cofixpoint observations are within
a few milliseconds of the earlier run. The deep comparator is 0.102 / 0.178 /
2.323 seconds against 0.113 / 0.246 / 1.612 then; it is no longer what the
checker runs, and the difference at 32 steps was not investigated. None of
these workloads targets the worst case of up to three traversals
(one-sided, swapped, paired) for a pair the first pass leaves undecided.
These examples do not establish an asymptotic bound.
