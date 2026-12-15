# Slow declarations in the December certified LN replay

The [full runs](PROOF-HANDOFF.md#full-december-cslib-replay) measure the
checker from the input file. The probes below start with a prepared prefix
from the same export. Each probe checks the original declaration body,
compares the accepted view with the reference view and advances the actual
checked state through the selected interval. The 60-second limit applies
to each declaration. Positions are one-based in the translated order.

In the completed `ecaef37df` run on CPU 25, 1,257 of 499,170 declarations took more
than one second. They accounted for 4,924.88 seconds, or 45.7% of the
sum of declaration times. The 122 above ten seconds accounted for
2,082.89 seconds, or 19.3% of the same total.

## Two changes after registration reuse

The first checker (`321d787ba`) reuses complete Nat registrations after
an eligible accepted constant. The second (`ecaef37df`) also hashes
remaining fuel in the exact guarded evaluator and hoists closed byte
strings in the LN shortcuts. These measurements alternate the native
archives on CPU 21 in the order first, second, second, first. Each cell
is the mean of two sums of declaration times, excluding prefix setup.

| Positions | First (s) | Second (s) | Reduction |
|---|---:|---:|---:|
| 10636–11635 | 20.80 | 19.83 | 4.7% |
| 63260–63272, including `Polynomial.mul_comp` | 29.83 | 17.05 | 42.8% |
| 174608–175607 | 57.68 | 55.31 | 4.1% |
| 189000–189999, including time-unit conversions | 33.71 | 9.38 | 72.2% |

In a separate instrumented comparison on 189000–189999, hashing the fuel
reduced key comparisons from 634,159,427 to 14,971,840. Both versions
made 5,216,234 requests with 180,423 hits. Recursive calls on the same
term at different budgets used to land in the same bucket. The new hash
separates them and retains the original physical identity checks.

The registration-only run and the first, unpinned combined run overlapped
and used different sockets during observation.
Repeating the **same** second archive on CPUs 1 and 2 versus 25 and 26
gave mean times of 35.47 versus 29.38 seconds for position 78675, and
22.07 versus 17.39 seconds for position 357698. These differences are
large enough to obscure smaller gains. The selected windows cannot
predict a whole-library speedup.

## Where the time goes

These isolated probes instrument the closed arithmetic shortcut in the
second archive. Times include forcing the partial result. The columns
measure stages of the shortcut, so they omit other checker work. An
isolated probe starts with a cold registration cache.

| Position | Declaration or enclosing proof | Total (s) | Evaluate answer (s) | Validate context (s) | Check operands (s) |
|---:|---|---:|---:|---:|---:|
| 78675 | `HasFTaylorSeriesUpToOn.comp` | 37.00 | 10.97 | 4.11 | 14.14 |
| 150279 | PiL2 `subordinateOrthonormalBasisIndexFiberEquiv` | 36.37 | 2.09 | 9.11 | 20.84 |
| 271281 | `divNLoop._unary.induct_unfolding` | 47.76 | 2.67 | 3.00 | 8.55 |
| 330644 | `String.fromUTF8Lossy_surrogate_append` | 28.90 | 27.99 | <0.01 | <0.01 |
| 337087 | `Vector.extract_extract` | 23.34 | 17.97 | 0.13 | 1.77 |
| 357698 | CSLib `mergeSort_time_le` | 21.93 | 3.92 | 15.66 | 0.19 |
| 361391 | CSLib `loop_fin_run_exists` | 21.43 | 1.55 | 3.68 | 6.21 |
| 454002 | `Algebra.tensorQuotientTensorEquiv` | 25.37 | 0 | 0 | 0 |

- At 357698, 301 of 375 context requests hit. Keeping strong references
  to the last 512 contexts left the same 74 misses and the same 1,694
  prefix misses. The remaining context checks are expensive even when
  those keys stay live.
- At 271281, direct inference made 968,330 requests with 271,999 hits.
  The entire timed shortcut took 14.67 seconds. CPU sampling also found
  repeated descent into selected arguments, list length computation
  and term interning. The sampled attempt reached the 60-second limit.
  The table uses a separate successful run with stage timers.
- At 330644 one positive evaluation took nearly the entire time. At
  337087 the cost accumulated over 2,204 positive evaluations.
  At 454002 the timed shortcut never fired. Sampling there showed
  substitution, interning and receiver reduction.
- A diagnostic lookup cache at 150279 reused 21,808,619 of 23,035,756
  declaration lookups, reducing the same-CPU mean from 35.59 to 30.58
  seconds. A separate prototype using cached argument hashes for
  substitution reduced 78675 from 35.16 to 32.48 seconds and 330644
  from 29.63 to 26.42 seconds. Both comparisons used two runs per
  version in the same alternating order as above. These prototypes
  were separate from the `ecaef37df` run.

## Substitution, declaration lookup and context validation

The substitution table at `5eba71334` selects a bucket from the cached
subject hash, the cutoff capped at 64 and up to four cached argument
hashes. It still checks the entire cutoff and argument list on lookup.
The collision tests exercise cutoffs 64 and 65 and substitutions that
differ only after argument four.

At `361b2d701`, the Rocq lookup callback carries a proof that its answer
equals list lookup. The native cache stores completed answers, including
absence, for the current immutable declaration prefix only. The runtime
checks physical identity of the prefix and compares full kernel names.
Calls with a temporary prefix use the proved AVL lookup. Each declaration
step gets a fresh table, cleared at 8,192 entries. The native scoping
and key checks are part of the extraction trust boundary.

The first two rows below use the same executable with
`ROCQ4ALL_DECL_LOOKUP=0` and then with normal caching. A separate
`ROCQ4ALL_DECL_LOOKUP=check` run recomputed all 22,952,562 PiL2 hits and
5,735,263 merge-sort hits without a mismatch. Set
`ROCQ4ALL_DECL_LOOKUP_STATS=1` for request and hit counts.

The remaining rows compare `361b2d701` and `8b87d598b` with lookup caching
enabled in both. All rows use CPU 26 and the order before, after, after,
before. The times are means of the two declaration checks in each mode.

| Change | Position and proof | Before (s) | After (s) |
|---|---|---:|---:|
| Lookup cache | 150279 PiL2 | 29.86 | 25.98 |
| Lookup cache | 357698 merge sort | 18.77 | 17.69 |
| Context depth | 357698 merge sort | 17.76 | 15.02 |
| Context depth | 361391 automata | 18.16 | 18.27 |
| Context depth | 322955 array scan | 7.29 | 7.22 |
| Context depth | 216980 character successor | 1.42 | 1.40 |

For merge sort, nested validations reached the base worker while
checking a chain of local integer equalities. Increasing the shared
validation depth from 24 to 48 kept arithmetic available longer and
reduced lookup requests from 5,735,712 to 3,622,867. The other three
cases had unchanged request counts. Each stage still calls the next
smaller validator, with the original base worker at depth zero.
The existing induction proves correctness at the new depth. No successful
answer is transferred between different validators.
