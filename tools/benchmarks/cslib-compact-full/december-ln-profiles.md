# Slow declarations in the December certified LN replay

The [full runs](PROOF-HANDOFF.md#full-december-cslib-replay) measure the
checker from the input file. The probes below start with a prepared prefix
from the same export. Each probe checks the original declaration body,
compares the accepted view with the reference view and advances the actual
checked state through the selected interval. The 60-second limit applies
to each declaration. Positions are one-based in the translated order.

In the completed run on CPU 25, 1,257 of 499,170 declarations took more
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
  are excluded from the full checker runs.
