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

## Ordinary LN head reduction

At `863d2ae0d` an ordinary head reduction can reuse an earlier result when
the global inputs and subject match and the local lookups it performed
still give the same unfolding decisions and bodies. If a global body was
read or a case inspected, the context lengths must also match. Singleton
comparisons still run separately. The [Rocq proof](../../../pipeline/LNHeadReplay.v)
covers the reduction steps and the final failed contraction. Collecting
all observations and matching the keys remain native runtime obligations.

An earlier diagnostic found 44 different answers for repeated subjects
in the automata proof at 361391. Checking the observed bindings blocked
all 44 in the prototype. With `ROCQ4ALL_LN_HEAD_MEMO=check`, the extracted
checker recomputed all 521,553 hits across the 1,004 declarations below.
All results agreed. The full replay ran with normal caching and
`ROCQ4ALL_LN_HEAD_MEMO_STATS=1`.

We used the same executable on CPU 25 in the order disabled, enabled,
enabled, disabled. Setting `ROCQ4ALL_LN_HEAD_MEMO=0` disables the new cache.
The table reports mean declaration times in seconds, summed over the
interval for the last row. Each run checked the original bodies and
matched their reference views.

| Position | Proof or interval | Disabled | Enabled | Hits recomputed separately |
|---|---|---:|---:|---:|
| 454002 | `Algebra.tensorQuotientTensorEquiv` | 18.136 | 12.451 | 156,047 |
| 361391 | `loop_fin_run_exists` proof | 15.414 | 15.034 | 17,299 |
| 271281 | `divNLoop._unary.induct_unfolding` | 41.566 | 41.118 | 75,478 |
| 78675 | `HasFTaylorSeriesUpToOn.comp` | 24.922 | 24.637 | 10,008 |
| 174608–175607 | 1,000 consecutive declarations | 42.433 | 42.594 | 262,721 |

## Machine integer experiments

The [fast checker](../../../prototype/fast-checker/fast_constant.ml) gives
hash-consed nodes integer IDs. It stores both bound indices (`Rel`) and free
variable IDs (`FVar`) as OCaml integers, indexes local binding arrays by ID,
and keys instantiation by node ID and depth. Its cache uses a packed key
only for depths below 512.

The certified pipeline already uses machine integers for cached term hashes,
support summaries, transform depths and several scoped context and environment
IDs. The extracted `tRel` payload, LN names, renaming depths and list lengths
still use unary `Datatypes.nat`. A physical term identity check costs one
pointer comparison. Replacing it with an ID primarily changes how keys can
be stored and indexed.

In CPU samples of `863d2ae0d`, `Datatypes.length` alone accounted for 14.7%
at 271281, 7.3% at 361391 and 1.0% across 174608–175607. These exclusive
samples include lengths of all lists. Changing just the renaming cache's
depth to an integer gave mixed results, from 4.0% longer at 454002 to
1.2% shorter at 93180. A separate allocation probe at 271281 found that
using native list lengths and sharing the corresponding unary values up
to 1,024 reduced cumulative OCaml allocations from 62.0 to 37.6 GB.

We tested the following changes together in a separate diagnostic build
of the extracted modules. They are outside the certified replay above.

- Count list lengths with `Stdlib.List.length`, return a shared unary value
  through 1,024 and use the original computation for larger values.
- For a positive LN name, advance that many positions through the context.
  If the context is long enough, use the remaining list length as the
  machine index for lookup from the original head. Reject zero and
  out-of-range names as in the reference operation.
- Use the exact integer support bound for a direct table of `tRel` nodes
  at indices 0 through 1,023. Larger indices use the original interner.
- Hash inner requests by the existing scoped context ID. Different IDs
  force a miss. Matching IDs still require the original context equality.
  This can forgo reuse when two equal terms have different physical identities.

The same diagnostic binary ran on CPU 25 in the order disabled, enabled,
enabled, disabled. Each of the 2,005 original declarations matched its
reference view in all four runs under the 60-second limit. Times are mean
seconds for the indicated declaration or window. Other experiments ran
concurrently on separate cores for part of the test.

| Position | Disabled | Enabled | Time saved |
|---|---:|---:|---:|
| 271281 | 42.021 | 34.416 | 18.1% |
| 93180 | 14.057 | 11.734 | 16.5% |
| 454002 | 12.219 | 9.626 | 21.2% |
| 361391 | 15.187 | 14.121 | 7.0% |
| 78675 | 22.566 | 20.522 | 9.1% |
| 174608–175607 | 37.471 | 34.314 | 8.4% |
| 189000–189999 | 5.226 | 5.120 | 2.0% |

These selected cases do not estimate a whole-library speedup. The experiment
keeps the unary AST representation and measures targeted use of integer
indices and sharing. No global change to the extraction of `nat` was needed.
