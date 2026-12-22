# CSLib recursor regression

The [exporter](ExportCallbacks.lean) asks Lean for four recursors and their
dependencies. The two expression types have three parameters, three
constructors and a list of recursive arguments in the call constructor.
`EvalExpr` is a dependent relation using `List.Forall₂`. The process type
places a recursive occurrence inside a pair in a list.

The [native test](../../../pipeline/structural_callbacks_tests.ml) uses
`Driver.template_first_check_with_guard` with the extracted
[`StructuralCallbacks.template`](../../../safechecker/theories/template-typechecker/GuardChecker/PCUICStructuralCallbacks.v).
It requires a new successful guard decision for each of the four owners
and checks that all previously accepted blocks still pass. It also
replaces the decreasing argument of the recursive call in
`Cslib.Mech.Expr.rec` with the original expression and requires rejection
of that block by the guard.

## Reproduce

Use the [downstream checkout](https://github.com/leanprover/downstream-lean4/tree/b0acc7a5e2eaf68d5fc97ae71a631b65c9536ada)
with CSLib and lean4export built. Run from a locally built Rocq4All tree
and set `DOWNSTREAM` to the absolute path of the downstream checkout.

```sh
export OCAMLRUNPARAM=o=120
root="$PWD"
make -C pipeline structural_callbacks_tests.exe
(
  cd "$DOWNSTREAM/cslib" || exit 1
  lake env bash -c '
    export LEAN_PATH="$1/lean4export/.lake/build/lib/lean:$LEAN_PATH"
    lean --run "$2"
  ' _ "$DOWNSTREAM" "$root/tools/benchmarks/cslib-callbacks/ExportCallbacks.lean"
) > callbacks.ndjson
pipeline/structural_callbacks_tests.exe callbacks.ndjson
```

With downstream-lean4 revision `b0acc7a5e`, the export contained 289 source
declarations. The test checked all 373 translated declarations. Three of
the 12 guard calls passed the previous guard. The new rule accepted the
remaining nine. The call on the unchanged expression was rejected.

For a larger export containing the same targets, use
`structural_callbacks_tests.exe --audit FILE` to continue past refusals.
In this mode the production Lean guard controls the run. The audit also
checks whether applying `LeanGuard.block` before the candidate guard
would recover each refusal. The default test always uses the original
Template syntax.

## Proof scope

The new route requires a closed fixpoint and uniform relevance. It checks
descent on the original syntax, including the callback passed to the list
eliminator. The proofs establish a well-founded call relation and
Template–PCUIC decision correspondence. The PCUIC checker takes an
explicit generator of annotated typing obligations.

[`callback_solution`](../../../setmodel/tests/Guard/ModelMutualGuard.v)
uses the proved call order for the induction. It still assumes semantic
typing, local branch rules and equations. The separate
[per-block proof](../../../setmodel/README.md#closed-callbacks-and-per-block-evidence)
establishes `GuardCheckerCorrect` for a guard requiring registration.
The executable regression supplies no registrations for the exported
declarations. Agreement on every untyped erasure is incompatible with
the PCUIC substitution law.

## Wider sample

A separate export of the [70 selected CSLib owners](../optimized-replay-20261214/structural-guard/README.md#targeted-list-elimination-replay)
and their dependencies yielded 5,300 source declarations and 6,317
translated checks with this pipeline. The production guard accepted the
export. Of 124 guard calls, 17 passed the previous guard on the original
syntax and another 100 passed the new callback rule. Lean preprocessing
recovered two calls in `Acc.rec` and one in `WellFounded.FixGraph.rec`.
One call in `Lean.Elab.InfoTree.rec` and three in `Lean.Widget.MsgEmbed.rec`
still failed. These counts describe the selected export only.
