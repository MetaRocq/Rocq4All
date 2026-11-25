# Sharing of argument comparisons

Status: implemented on branch `argcmp-share`, by the user's ruling of
2026-11-25 ("go with option 1"). It caches conversion answers in the trusted
extraction layer, and an independent review is to follow before any push.

## The profile

Measured on the sine statement (the `sin` benchmark input, about 35 s before
this change), with the production checker and a counting prototype.

- The statement issues 134 hinted probes, 22 of them outermost. Two
  outermost probes, on the same two sides, cost 17.4 s and 14.5 s: 31.9 s of
  32.4 s. Every weak-head request of the second is already a hit of the
  weak-head table.
- Each of the two contains 4 probes at depth 1, each of which contains 4 leaf
  probes at depth 2 (0.8 to 1.0 s each). A leaf does one `arguments_only`
  pass, in which one comparison (`Grind.CommRing.Expr.denote e` against a
  difference of `Complex.exp` terms) takes half of the work and is done
  twice.
- Counted over the whole statement by (level, context, left, right), the
  three argument comparers receive 5992 comparisons, of which 109 are
  distinct. The conversion requests are 78485, of which 825 are distinct.

The weak-head table does not remove this cost: the repeated work is the walk
of the comparison itself, whose weak-head requests are already replayed.

## The design

Source: `UntypedOpaqueConversion.argument_share level declarations universes
backend Γ t u reference := reference tt`, wrapped around the bodies of
`opaque_frontend_probe`, `opaque_structural_probe` and
`opaque_argument_probe`. The three definitions are equal to their former
bodies by reflexivity (`opaque_frontend_probe_reference` and the two others
in `UntypedOpaqueReplay.v`), and no statement about them changed.

Proved (`UntypedOpaqueReplay.v`, no axiom):

- `opaque_frontend_answer_unique`, `opaque_structural_answer_unique`,
  `opaque_argument_answer_unique`: a comparer has at most one answer for its
  inputs;
- `opaque_frontend_answer_replay` and the two others: a value that returns
  this answer has exactly the answers of the comparer.

Extraction: `argument_share` is realized by `Argument_memo.share`
(`pipeline/argument_memo.ml`), a table that lives in the declaration scope
of `Whnf_memo`.

### The key

| component | how it is compared | why it is needed |
|---|---|---|
| level | integer | the three comparers are different functions |
| declarations | physical identity | argument of the comparer |
| universe comparison | physical identity | argument of the comparer |
| staging tag of `Whnf_memo` | physical identity | defensive, see below |
| backend record | physical identity | carries selection, proposal, request body, executor and what they close over |
| local context | field by field, as `Whnf_memo` | argument of the comparer (it has one context) |
| left term, right term | physical identity, in order | arguments of the comparer |

A comparer has no other input: no fuel, no section variable, and no guard
argument. Its guarded runs are started by itself with the guard
`opaque_request_allowed declarations`. The oracle is forced inside a guard
node of the caller's tree, not sent as a request, so a guard in force around
the caller cannot forbid anything inside the comparison.

A staged request body enters a comparer only as a field of its backend
(`staged_split_backend`), so the backend component separates staged and
reference comparisons. The staging tag is kept as well so that a breach of
the extent invariant of `whnf_memo.ml` would separate entries instead of
mixing them.

### Which answers are stored

All completed ones: `Some true`, `Some false`, `None`. For the Rocq function
the uniqueness lemmas cover this. The extracted comparer differs from the
Rocq function in the way `whnf_memo.ml` documents (a replayed weak-head
answer hides its requests from a guarded run), so its answer may be a decline
at one moment and `Some true` later in the same declaration. The table then
replays the earlier answer. A verdict cannot change:

- `Some true` is stored only when a run returned it, and such a run is sound
  whatever the tables held (`opaque_argument_lazy_sound` and the two others,
  through `RequestGuard.run_replays`);
- any other answer is a declined proposal. The consumers of a comparer are
  proved correct for any oracle that is sound on `Some true` and defined
  (`untyped_complete_with`, `recursive_request_sound_with`,
  `recursive_defined_with`), and decide declined cases by their retained
  comparison.

Storing only `Some true` would be the smallest table with this property. All
answers are kept because the repeated comparisons of the profile include
declines, which a positive table would run again. The prototype measured
all-answer sharing at the three comparers at 6.0 to 6.5 s on sine (35.2 s
without), a positive-only table at the reference probe at 6.2 to 6.3 s, and
sharing of the hinted probe alone at 10.9 s.

### Scope, bound, check mode

The table is dropped when the declaration scope ends, also by an exception,
and is emptied when it reaches 1,048,576 entries. An answer is stored when the
forced value returns, and only if the same scope is still active; a comparison
that raises stores nothing.

`ROCQ4ALL_WHNF_MEMO_CHECK=1` makes every hit run the comparison again and
compare (exit code 4 on a difference). In that mode the weak-head table does
not replay either, so the extracted comparer behaves as the Rocq one and the
two answers must be equal. Check mode therefore validates the key, not the
state dependence described above, which rests on the argument of the previous
section.

## What is trusted

- A key match implies Rocq equality of the inputs (physical identity of
  extracted values implies their Rocq equality).
- The value stored is the one the reference returned for its key (read off
  the code: the store follows the call, with no interpreter in between).
- The verdict independence argument above, which combines proved lemmas with
  the documented guarded-probe difference of the extracted code.

## Measurements

MEASUREMENTS
