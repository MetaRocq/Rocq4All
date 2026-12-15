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

## Native indices in the certified checker

The four changes above are available together in `f2e7f503a`.
The [native assumptions and correspondence proofs](../../../TO_REVIEW.md#machine-indices-in-the-ln-runtime)
cover lookup from the outside of an LN context, shared unary lengths
and the exact range of the relative-node table. An inner request still
needs the full context comparison after its integer ID matches.

The following measurements used the resulting archive on CPU 28 with
`ROCQ4ALL_NATIVE_INDICES` set to 0, 1, 1, 0 in that order. The full
replays and other checks ran concurrently on separate cores. Each of the
2,005 original declarations matched its reference view on every pass.
Times are mean seconds for checking the indicated proof or window.

| Position | Disabled | Enabled | Change in time |
|---|---:|---:|---:|
| 271281 | 45.131 | 39.544 | −12.4% |
| 93180 | 15.842 | 13.374 | −15.6% |
| 454002 | 13.230 | 12.003 | −9.3% |
| 361391 | 16.705 | 20.406 | +22.2% |
| 78675 | 23.682 | 22.286 | −5.9% |
| 174608–175607 | 39.614 | 37.945 | −4.2% |
| 189000–189999 | 5.434 | 5.404 | −0.6% |

The two enabled times at 361391 were 16.011 and 24.800 seconds. At
271281 cumulative OCaml allocations fell from 62.06 to 38.98 GB.
Verification mode recomputes lengths, node lookups and binder lookups.
At 271281 this diagnostic hit the 60-second limit twice while comparing
unary lengths with OCaml's polymorphic comparison. The verification-only
change in `5cf06b268` compares successors directly. All 2,005 declarations
then passed verification on CPU 29, including 271281 in 50.242 seconds.

### Comparison with the CSLib fast branch

The initial integer experiment used the prototype on
`fully-annotated-syntax`. A separate comparison with
[`work/cslib-fast-checker` at `9af77aed2`](https://github.com/tabareau/Rocq4All/tree/9af77aed29a36e9d562a724a537309f7e8f8f81b/prototype/fast-checker)
identified the following differences introduced by
[`62961b9e5`](https://github.com/tabareau/Rocq4All/commit/62961b9e57e1297506b1daa04e1ad3b4cf82fd67).

| Fast branch | Certified pipeline at `f2e7f503a` |
|---|---|
| `Term_ids` tables and a `Subst_keys` hash that mixes the term ID and the low nine depth bits | Scoped environment and context IDs, cached syntax hashes and physical subjects. The bounded relative-node table only handles small indices. |
| Open addressing for LN nodes and up to 24 probes in a separate weak Template table | A 16,384-slot recent-node table backed by the exact weak interner. |
| `tr_instance` applies universe assignments while converting constant types and bodies | `infer_constant` calls `shared_instance` followed by `K.read`. Combining the traversals would need to preserve the assignment, context size and all constructor checks. |
| Lazy reconstruction of intermediate application prefixes in `fast_spine.ml.inc` | Translation and annotation use expression and context stamps. The specific lazy reconstruction remains a candidate for measurement. |
| Pending substitutions across product and lambda chains | `infer_open` already carries depth and uses `open_binders` to open multiple binders in one pass. Application inference also has a proved `apply_spine` path. |

## Lean names and Template node sharing

Two backports from `work/cslib-fast-checker` at `9af77aed2` were tested
separately before the combined replay.

### Exact Lean names

Commit `051cdc0db` shares a rendered key across equal sequences of
numeric and string components during one translation. The Rocq lemma
`reuse_name_key` transports the rendering equation across the exact name
comparison. Outside translation the original weak physical cache remains
in use.

On CPU 30, the first 50,000 source declarations plus two support inputs
produced 52,792 checker declarations. With `ROCQ4ALL_LEAN_NAMES` set to
0, 1, 1, 0, translation took 42.6325, 41.8257, 42.6490 and 43.1794
seconds. The mean fell from 42.906 to 42.237 seconds. Cumulative OCaml
allocation rose from 40.592 to 41.122 GB. Every translated environment
matched the first one, including a separate `check` run that recomputed
all hits.

### Bounded Template probing

Commit `c8ff9106d` retains the 16,384 recent weak slots and probes up to
24 entries in a larger weak array before falling back to exact overflow
lookup. `bounded_recent_exact` proves that every answer has the requested
key assuming comparator soundness and the stated native callback contracts.
The search compares candidates even after hash matches. The tests cover
collisions at the last slot, wraparound, garbage collection and overflow.

The table reports mean seconds on CPU 29 with `ROCQ4ALL_BOUNDED_INTERN`
set to 0, 1, 1, 0. The archive and native-index settings stayed fixed.
All 2,005 original declaration bodies returned their expected views on
each pass. The full replays were running on other cores of the same socket.

| Position | Disabled | Enabled | Change in time |
|---|---:|---:|---:|
| 271281 | 43.533 | 38.879 | −10.7% |
| 93180 | 17.240 | 14.650 | −15.0% |
| 454002 | 15.513 | 13.899 | −10.4% |
| 361391 | 17.731 | 18.008 | +1.6% |
| 78675 | 27.402 | 25.915 | −5.4% |
| 174608–175607 | 43.470 | 42.391 | −2.5% |
| 189000–189999 | 7.178 | 7.490 | +4.4% |

At 271281 the enabled configuration allocated 41.17 GB cumulatively,
up from 38.98 GB. Timing variation was substantial on some proofs.
For example the two disabled runs at 93180 took 15.06 and 19.42 seconds.

### Other fast-branch experiments

The lazy application-prefix prototype reduced cumulative allocations
from 9.84 to 9.01 GB on a 15,000-source slice. Mean translation time
increased from 9.11 to 9.38 seconds, so it remains experimental.

Across the 174608–175607 window and five isolated proofs, all 276,963
instrumented calls to read a constant type after universe substitution
returned the same physical term. The existing support check avoided a
second traversal. The measurement covered constant types only. It leaves
open the value of fusing conversion with instantiation of constant bodies.

## Where the constant workers differ

The published fast structural benchmark used the November snapshot. To
remove that input difference, a diagnostic harness used the same December
declarations, prepared prefixes, guard, carried index, inductive checker
and driver from `c8ff9106d` for both workers. It selected either
`encoded_worker` or `Fast_constant.check` from `9af77aed2` via
`check_declaration_using`. The latter used strict inference, preloaded its
environment and used the canonical string expansion when the newer AST
deferred it. Supplied expansions still went through the fast worker's
comparison. This is a focused comparison of constant workers. The fast
implementation is experimental and the certified executable never calls it.

Each worker ran once per sample on CPU 30. Each pass returned the expected
views for all 2,005 declarations. The fast worker handled every constant
without fallback. The table measures the constant worker from entry through
forcing its partial result, excluding prefix preparation and common driver
work. Allocation is cumulative OCaml allocation inside those calls. Other
benchmarks ran on the same socket. These selected samples overrepresent
expensive proofs and do not estimate the whole-library ratio.

| Positions | Constants | Fast (s) | Certified (s) | Fast (MB) | Certified (MB) |
|---|---:|---:|---:|---:|---:|
| 174608–175607 | 992 | 3.872 | 40.857 | 4,365 | 36,957 |
| 189000–189999 | 990 | 1.153 | 6.424 | 845 | 7,653 |
| 78675, Taylor composition | 1 | 0.338 | 25.922 | 441 | 22,692 |
| 150279, PiL2 | 1 | 0.142 | 25.487 | 217 | 42,587 |
| 271281, BigNat | 1 | 1.621 | 39.174 | 4,047 | 41,064 |
| 357698, merge sort | 1 | 0.201 | 14.069 | 122 | 33,989 |
| 454002, tensor equivalence | 1 | 0.053 | 11.715 | 17 | 9,275 |

### Work after an arithmetic comparison succeeds

In [shortcut_check_closed](../../../safechecker/theories/template-typechecker/TemplateLNNatShortcut.v#L881-L898)
a positive comparison triggers two validations. Cached evidence can
satisfy some requests.

* `shortcut_validate` calls `arithmetic_context_with_backend`.
  [direct_context](../../../safechecker/theories/template-typechecker/TemplateDirectDeclarationCheck.v#L413-L430)
  checks each local declaration under its predecessors. It checks the
  sort of its type, binder relevance and the optional value against its
  declared type. The validator also compares the cast view of the context
  with the original.
* [shortcut_pair_check_with](../../../safechecker/theories/template-typechecker/TemplateLNShortcutValidation.v#L29-L41)
  checks that the cast views preserve both terms and infers their types.
  If the left has type A and the right has type B,
  [direct_check](../../../safechecker/theories/template-typechecker/TemplateDirectCheck.v#L178-L183)
  asks the backend to establish B ≤ A.

A separate instrumented certified pass on CPU 27 timed both construction
and execution of the partial computations. Total time includes the driver.
The counts include cache hits. The timing columns omit registration,
unsuccessful comparisons and the rest of the checker.

| Position | Total (s) | Positive answers | Computing positive answers (s) | Context (s) | Operands (s) |
|---|---:|---:|---:|---:|---:|
| 78675 | 25.981 | 105 | 7.584 | 2.761 | 9.841 |
| 150279 | 26.153 | 403 | 0.560 | 6.521 | 14.533 |
| 271281 | 40.092 | 917 | 0.299 | 2.761 | 8.527 |
| 357698 | 15.198 | 375 | 2.934 | 9.883 | 0.176 |
| 454002 | 12.914 | 0 | 0 | 0 | 0 |

For PiL2 the two validations took 80.5% of the declaration time.
The 174608 window also spent 12.56 seconds registering operations in
41.83 seconds. Its isolated run started with an empty registration cache
and published nothing, unlike a continuous replay from the beginning.

The tensor equivalence exercised no arithmetic shortcut. Its certified
worker made 369,617 inner memo requests with 9,954 hits. The fast worker
uses separate caches for core and full weak-head reduction keyed by local
node IDs. Its inference cache can also use node IDs because free variables
have distinct identities and carry their own bindings. In the certified
representation, reusing answers by term alone previously yielded 44
disagreements at 361391. Reuse across contexts requires preserving the
local dependencies of the computation.

## Prefix comparison on compact strings

The arithmetic recognizers test short byte prefixes on kernel names.
At `55c53ed07`, two slices use a relative-offset loop, avoiding the two
fresh suffixes that byte-by-byte elimination constructs at each step.
`LNReplayInstances.slice_prefix_exact` proves agreement with the Rocq
operation given the represented lengths and byte comparator. The runtime
continues to trust the immutable storage, offsets and byte access.
The ordinary comparator still handles ropes and other representations.

The extracted checker compared every slice result with the original
elimination in `ROCQ4ALL_SLICE_PREFIX=check` mode on 2,007 declarations.
All returned the expected checked views. The runtime suite also compared
random binary strings, offset slices, ropes and a 100,000-byte prefix.

The table reports mean seconds and cumulative allocation in decimal GB
for disabled, enabled, enabled, disabled runs of one executable. Both
settings include the equality checks for identical objects and unequal
slice lengths. Each measurement used CPU 27 except PiL2, which was
repeated on CPU 29 after a competing process shared CPU 27 in the first
series. Only the repeated PiL2 measurements are included.

| Position | Disabled (s) | Enabled (s) | Disabled (GB) | Enabled (GB) |
|---|---:|---:|---:|---:|
| 78675 | 24.593 | 22.419 | 21.74 | 16.42 |
| 93180 | 14.823 | 14.690 | 11.01 | 10.78 |
| 150279 | 23.451 | 23.679 | 41.44 | 26.63 |
| 271281 | 41.377 | 39.084 | 38.98 | 28.40 |
| 357698 | 14.103 | 13.419 | 33.91 | 15.28 |
| 361391 | 17.298 | 16.810 | 21.76 | 12.78 |
| 454002 | 12.678 | 12.791 | 8.68 | 8.62 |
| 174608–175607 | 42.122 | 41.821 | 35.31 | 33.38 |
| 189000–189999 | 7.046 | 6.610 | 7.69 | 6.88 |

Allocation fell on every workload. Elapsed time fell 8.8% on Taylor and
4.9% on merge sort, and rose about 1% on PiL2 and the tensor equivalence.
The smaller differences may reflect timing noise from concurrent replays.

### Comparing the two checker builds on one core

A second series compared the native archives of `bb2a934c6` and
`55c53ed07` with their default settings on CPU 30. It includes the
equality changes as well as prefix traversal. The order for each workload
was earlier, later, later, earlier. All four executions agreed with
the prepared reference views and visited the same positions and names.

| Position | Earlier (s) | Later (s) |
|---|---:|---:|
| 78675 | 20.320 | 19.823 |
| 93180 | 11.644 | 11.391 |
| 150279 | 20.714 | 19.911 |
| 271281 | 34.905 | 32.507 |
| 357698 | 12.099 | 10.920 |
| 361391 | 13.879 | 12.784 |
| 454002 | 9.558 | 9.661 |
| 174608–175607 | 34.018 | 34.056 |
| 189000–189999 | 4.932 | 4.804 |

Summing the means for this selection of 2,007 declarations gives
162.069 versus 155.857 seconds, a 3.83% reduction. Cumulative allocation
fell from 220.53 to 159.18 GB, a 27.82% reduction. Expensive proofs are
overrepresented here. The full runs also differed in CPU placement and
overlap with other jobs, so the two experiments answer different questions.
