# Guard instances

Each directory groups a guard with its implementation, proofs and examples.
The directories retain their existing Rocq module names so that users can
keep their imports. For example, the structural correctness proof still
uses `MetaRocq.SafeChecker.GuardChecker.PCUICStructuralGuardCorrect`.

The interfaces stay with their consumers. PCUIC defines
[`GuardChecker`](../pcuic/theories/PCUICGuard.v),
[`GuardCheckerCorrect`](../pcuic/theories/PCUICGuardSpecification.v) and
[obligation transport](../pcuic/theories/PCUICGuardObligations.v).
SafeChecker defines [Template agreement and correspondence](../safechecker/theories/template-typechecker/TemplateGuardSpecification.v).
SetModel defines [semantic soundness](../setmodel/theories/SetModelGuardSpecification.v).
These contracts are separate. For example, accepting every block satisfies
the transport laws but does not establish termination.

## PCUIC guard laws

| Instance | Proof of `GuardCheckerCorrect` | Related results |
| --- | --- | --- |
| [AlwaysReject](AlwaysReject/) | [`always_reject_guard_correct`](AlwaysReject/PCUIC/PCUICAlwaysRejectGuard.v) | [Template rejection](AlwaysReject/Checker/TemplateAlwaysRejectGuard.v) |
| [Unchecked](Unchecked/) | [`accept_all_guard_correct`](Unchecked/Checker/PCUICUncheckedGuard.v) | [Template checker](Unchecked/Checker/TemplateDirectUnguardedGuard.v) and [counterexample](Unchecked/Boundary/) |
| [Irrelevant](Irrelevant/) | [`irrelevant_guard_correct`](Irrelevant/Boundary/PCUICIrrelevantGuardBoundaryTests.v) | Proof-loop regression |
| [Elimination](Elimination/) | [`elim_guard_checker_correct`](Elimination/PCUIC/PCUICFixElimGuardCorrect.v) | [Template correspondence](Elimination/Template/TemplateFixElimGuardCorrect.v) and [semantics](Elimination/Instance/) |
| [Structural](Structural/) | [`structural_guard_checker_correct`](Structural/Checker/PCUICStructuralGuardCorrect.v) | [Body stability](Structural/Checker/PCUICStructuralGuardBodyStable.v), [Template typing](Structural/Checker/TemplateStructuralGuardTyping.v) and [model instance](Structural/Instance/GuardInst.v) |
| [NestedStructural](NestedStructural/) | [`nested_structural_correct`](NestedStructural/Checker/PCUICNestedStructuralCorrect.v) | [Closed nested list recursion](NestedStructural/Instance/NestedListGuardDirect.v) |
| [OpenStructural](OpenStructural/) | [`open_structural_correct`](OpenStructural/Checker/PCUICNestedMatchesCorrect.v) | [Nested matches](OpenStructural/Instance/NestedMatchesDirect.v) |
| [MethodStructural](MethodStructural/) | [`method_structural_correct`](MethodStructural/Checker/PCUICListMethodCorrect.v) | [Ambient methods](MethodStructural/Instance/ListMethodDirect.v) and [rose-tree tests](MethodStructural/Tests/) |
| [ClosedReplay](ClosedReplay/) | [`closed_correct`](ClosedReplay/Model/ClosedReplay.v) | Canonical closed blocks and body stability |
| [ReplayFallback](ReplayFallback/) | [`fallback_correct`](ReplayFallback/Model/ReplayFallback.v) | Structural checking with closed replay |
| [CertifiedCallbacks](CertifiedCallbacks/) | [`correct` and `certified_correct`](CertifiedCallbacks/Model/CertifiedCallbacks.v) | Body stability, typed correspondence and direct-model consistency with per-block registration |

## Descent, replay and model experiments

The following directories include executable checks, intermediate policies
and restricted semantic results. The [replay regressions](Replay/Regressions/)
include proofs that some of these checks violate substitution stability.

| Instance | Entry point or role |
| --- | --- |
| [NestedList](NestedList/) | [List traversal](NestedList/Checker/PCUICNestedListGuard.v) and its [interpretation](NestedList/Instance/NestedListSem.v) |
| [TemplateNestedStructural](TemplateNestedStructural/) | [Nested Template paths](TemplateNestedStructural/Checker/TemplateNestedStructuralGuard.v) and typing boundaries |
| [DirectList](DirectList/) | [Direct descent](DirectList/Checker/TemplateDirectListGuardSoundness.v), list eliminators and shared [model lemmas](DirectList/Model/) |
| [Skeleton](Skeleton/) | [Template skeleton classification](Skeleton/Checker/TemplateSkeletonGuard.v) |
| [Mixed](Mixed/) | [Structural and direct descent dispatch](Mixed/Checker/TemplateMixedGuard.v) |
| [Lean](Lean/) | [Lean rule preprocessing](Lean/Checker/TemplateLeanGuard.v), [staged decisions](Lean/Checker/PCUICLeanGuard.v) and [synchronized semantics](Lean/Semantics/ModelLeanGuard.v) |
| [StructuralCallbacks](StructuralCallbacks/) | [Closed callback descent](StructuralCallbacks/Checker/PCUICStructuralCallbacks.v). The certified policy above also requires branch evidence. |
| [Replay](Replay/) | [Annotated replay](Replay/Semantics/ModelReplayGuard.v), [hint selection](Replay/Model/ReplaySelection.v) and [direct solutions](Replay/Instance/LeanReplayDirect.v) |
| [LookupReplay](LookupReplay/) | [Lookup-based replay](LookupReplay/Model/LookupReplay.v) |
| [RepresentativeReplay](RepresentativeReplay/) | [Closed representative before canonicalization](RepresentativeReplay/Model/RepresentativeReplay.v) |
| [Mutual](Mutual/) | [Mutual recursion with local branch rules](Mutual/Model/ModelMutualGuard.v) |
| [Walk](Walk/) | [Computational tree walk](Walk/Tests/ModelWalkGuard.v) |
| [Tree](Tree/) | [Proof-valued tree traversal](Tree/Tests/ModelNestedListFixTests.v) |
| [Rose](Rose/) | [Rose-tree recursor](Rose/Tests/ModelRoseGuard.v) |
| [Global](Global/) | [Environment-level guard](Global/Tests/ModelGlobalGuard.v) |

## Building

When migrating a built checkout, run `make clean` before switching to this
layout. Leftover `.vo` files in the former directories can cause Rocq to
find two copies of a module.

From the repository root, run `./configure.sh local` once, then use
`make -j8 guard` for the default guard developments or
`make -j8 guard-tests` to include the optional guard examples.
`make all` includes the default guard developments.

The component manifests register each file at the layer that supplies its
dependencies. Add PCUIC-only modules to [PCUIC](../pcuic/_RocqProject.in),
checker modules to [SafeChecker](../safechecker/_RocqProject.in), and model
proofs to [SetModel](../setmodel/_RocqProject.in). Register opt-in examples in
[the test manifest](../setmodel/_RocqTests.in) and
[the coverage audit](../tools/check-build-coverage.py). A new physical
directory needs a corresponding `-R` mapping. Run `make check-build-coverage`
to check registration.
