# RESULTS-nf0: the fold_Nadd size sweep (NOFALLBACK-PLAN §3, packet NF-0 bench)

Row family `fold_Nadd_n`: `List.fold_left N.add (List.repeat 1%N n) 0%N` against its `vm_compute` normal form at
type `N` (gen_rows.py; `fold_Nadd` itself is n = 20000 and is NOT run: uncapped it reached 58 GB).
Harness `_build-unary/harness` at dea019a84 + these rows, `run.sh` with `MEMMAX=12G` (every process in a systemd
user scope, MemoryMax=12G, no swap), 3 reps, timeout 300 s, Rocq's GC policy, host zbook under load ~7 (four
other agents building).  Raw: `results/nf0-fold-sweep.tsv` (2500/5000/10000, kchain20k), `results/nf0-fold-sweep-small.tsv`
(250/500/1000/2000).  Columns below: median wall (ms), allocated MB per run (median), peak RSS (`maxrss_KB`, new
last column of run.sh).  `oom` = killed at the 12 G cap.

| n | old ms | old alloc MB | old maxrss MB | lazy ms | lazy alloc MB | lazy maxrss MB | eager ms | eager maxrss MB |
|---|---|---|---|---|---|---|---|---|
| 250   | 20.5   | 87.5   | 159   | 106.2    | 447.9    | 364  | 0.381 | 75 |
| 500   | 70.6   | 281.9  | 329   | 1 258.1  | 3 457.5  | 861  | 0.539 | 75 |
| 1000  | 465.4  | 990.6  | 847   | 11 954.0 | 27 176.5 | 4 264 | 1.022 | 77 |
| 2000  | 2 560.5 | 3 687.7 | 2 359 | oom      | –        | >12 271 | 1.960 | 81 |
| 2500  | 5 429.4 | 5 676.1 | 3 456 | oom      | –        | >12 271 | 2.518 | 84 |
| 5000  | oom    | –      | >12 271 | oom    | –        | >12 271 | 5.644 | 93 |
| 10000 | oom    | –      | >12 271 | oom    | –        | >12 271 | 12.052 | 114 |

Control: `kchain20k` (same fold depth, accumulator never grows) lazy 13.2 ms / 123 MB, eager 13.4 ms / 124 MB
(old: oom at 12 G).

Growth per doubling of n (250 → 500 → 1000):
- **lazy**: wall ×11.8, ×9.5; allocation ×7.7, ×7.9; peak RSS ×2.4, ×5.0.  Time and allocation grow about
  **cubically** (n^3.0 allocation, n^3.2–3.6 wall), the live set at least quadratically (n^2.3 at the top).  The §3
  hypothesis (O(n²) frames re-materialised by the `Cunfold1`/re-`Dreduce` loop) is confirmed as a lower bound and
  is too optimistic: each of the n δ-steps rebuilds an O(n)-deep state, and the rebuilt states themselves grow with
  the accumulator's depth, so the work is ~n³ and the retained `orec` continuations ~n².  Extrapolated to n = 20000:
  ~8·10³ × 27 GB allocation, consistent with the 58 GB death of the full row.
- **eager**: linear (×1.4, ×1.9, ×1.9 wall; RSS flat at 75–114 MB); n = 10000 in 12 ms.
- **old** (the old conversion, not the lazy path): wall ×3.4, ×6.6, ×5.5 (≈ quadratic), out of 12 G from n = 5000.

Not a fallback (the engine never answers `None` on these rows); the fix is the post-PR performance packet NF-PERF
(in-place δ of the innermost stuck head under the current stack, ARCH-B rest), with this sweep as its gate.

Build note: the harness build (`make unary`) did not finish under the Makefile's `ulimit -v 16000000` nor under a
20 G cgroup: BenchAll.v's `Example mul30_vb : run_vb 0 row_mul30 20000 = …` (and `_vb_eager`, `mul30_neq_vb`) runs
out of 12–20 G in `vm_compute` on this tree (pre-existing, unrelated to the new rows).  The harness here was built
with those three Examples commented out locally (not committed; the Makefile's `ulimit -v` was replaced by a 20 G
cgroup and OCAMLPATH set by hand).
