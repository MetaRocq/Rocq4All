# Guard instances

The directories group related guards, proofs and examples. Existing guard
implementations keep their logical module names. For example,
`TemplateLeanGuard` lives in [Nested](Nested/Checker/TemplateLeanGuard.v).

The interfaces stay with their consumers. PCUIC defines
[`GuardChecker`](../pcuic/theories/PCUICGuard.v),
[`GuardCheckerCorrect`](../pcuic/theories/PCUICGuardSpecification.v) and
[obligation transport](../pcuic/theories/PCUICGuardObligations.v).
SafeChecker defines [Template agreement and correspondence](../safechecker/theories/template-typechecker/TemplateGuardSpecification.v).
SetModel defines [semantic soundness](../setmodel/theories/SetModelGuardSpecification.v).
These contracts are separate. For example, accepting every block satisfies
the transport laws but does not establish termination.

Theories under `pcuic/` and `safechecker/` do not import concrete guard
implementations. The [structural corollaries for incremental checking](Structural/Checker/TemplateIncrementalStructural.v)
specialize the sealed and locally nameless verdict theorems. Tests that
select a policy live here too. [Environment extraction tests](Tests/Checker/TemplateGuardTestRuns.v)
use AlwaysReject, and the [SProp cycle tests](Tests/Checker/TemplateUncheckedGuardTests.v)
use Unchecked.

## Guard families

| Directory | Role |
| --- | --- |
| [Structural](Structural/) | Structural descent, [correctness](Structural/Checker/PCUICStructuralGuardCorrect.v), [body stability](Structural/Checker/PCUICStructuralGuardBodyStable.v), [Template typing](Structural/Checker/TemplateStructuralGuardTyping.v) and [model instance](Structural/Instance/GuardInst.v) |
| [Nested](Nested/) | Extensions for nested fixpoints, matches and container traversals |
| [Elimination](Elimination/) | [Elimination guard laws](Elimination/PCUIC/PCUICFixElimGuardCorrect.v), [Template correspondence](Elimination/Template/TemplateFixElimGuardCorrect.v) and [semantics](Elimination/Instance/) |
| [Replay](Replay/) | Recheck descent on annotated PCUIC bodies and collect typing obligations |
| [AlwaysReject](AlwaysReject/) | Reject every recursive block in [PCUIC](AlwaysReject/PCUIC/PCUICAlwaysRejectGuard.v) and [Template](AlwaysReject/Checker/TemplateAlwaysRejectGuard.v) |
| [Unchecked](Unchecked/) | Skip termination and productivity checks. The [direct checker](Unchecked/Checker/TemplateDirectUnguardedGuard.v) still checks block shape. |
| [Tests](Tests/) | Examples and regressions, including [proof loops](Tests/Irrelevant/PCUICIrrelevantGuardBoundaryTests.v) and [tree traversal](Tests/Tree/ModelNestedListFixTests.v) |

By default the [executable driver](../pipeline/Driver.v) uses `lean_template_guard`
for Lean input in both builds. It selects `direct_unguarded_template_guard`
only for Rocq input. The optional [readback mode](#checking-a-complete-template-environment)
checks both dialects with the annotated Nested guard.
The [unchecked PCUIC guard](Unchecked/Checker/PCUICUncheckedGuard.v)
satisfies `GuardCheckerCorrect` because its decision is always true and its
obligation list is empty. A [typed loop](Unchecked/Boundary/PCUICConstantTrueGuardRefutationTests.v)
shows why this is insufficient for normalization.

## Nested

The [Template checker](Nested/Checker/TemplateLeanGuard.v) preprocesses
recursor rules and calls the [list guard](Nested/Checker/TemplateDirectListGuard.v).
See also the [PCUIC decisions](Nested/Checker/PCUICLeanGuard.v) and
[model interpretation](Nested/Semantics/ModelLeanGuard.v).
The following proofs cover specific extensions.

| Extension | Proof of `GuardCheckerCorrect` | Related results |
| --- | --- | --- |
| Closed nested list recursion | [`nested_structural_correct`](Nested/Checker/PCUICNestedStructuralCorrect.v) | [Direct model](Nested/Instance/NestedListGuardDirect.v) |
| Nested matches | [`open_structural_correct`](Nested/Checker/PCUICNestedMatchesCorrect.v) | [Direct model](Nested/Instance/NestedMatchesDirect.v) |
| Ambient methods | [`method_structural_correct`](Nested/Checker/PCUICListMethodCorrect.v) | [Direct model](Nested/Instance/ListMethodDirect.v) and [rose-tree tests](Nested/Tests/RoseSizeGuardTests.v) |
| [Nonrecursive mutual blocks](Nested/Model/Nonrecursive.v) and certified callbacks | [`correct` and `certified_correct`](Nested/Model/CertifiedCallbacks.v) | Body stability, typed correspondence and direct-model consistency. Only the extra callback rule needs registration. |
| Automatic mutual recursion and callbacks | [`AutomaticNested.correct`](Nested/Model/AutomaticNested.v) | [Cross-calls, callbacks and an open-block limitation](Nested/Regressions/AutomaticNestedTests.v) |
| Open mutual recursion with ambient methods | [`MethodInstances.correct`](Nested/Model/AmbientMethods.v) | [Typed substitutions and nondecreasing calls](Nested/Regressions/AmbientMethodsTests.v) |
| Multiple open blocks | [`MultipleBlocks.correct`](Nested/Model/MultipleBlocks.v) | [Two mutual blocks, substitutions and ambiguous registrations](Nested/Regressions/MultipleBlocksTests.v) |

### Set-model interpretation

[`NestedProduction.nested_guard_solves`](Nested/Instance/NestedProduction.v)
proves `GuardSolves` for the PCUIC guard synchronized with the Nested Template
decision (`pcuic_lean_guard`). [`MethodInstances`](Nested/Model/AmbientMethods.v)
and [`MultipleBlocks`](Nested/Model/MultipleBlocks.v) each provide their own
`nested_guard_solves`. All three proofs work for either value of `spines`.
Their production theorems use `false`, so the same guard checks the entire
environment and no extra plain-field condition is required. A successful
Template decision still needs typed PCUIC obligations.

[`NestedPlain`](Nested/Instance/NestedPlain.v) proves `GuardSolves` with
`spines = true` for `list_nested_guard`, `NestedStructural.checker`,
`OpenStructural.checker`, `MethodStructural.checker` and `AutomaticNested.checker`.
The supplied plain-field condition rules out the list-specific branch by
`no_list_field`. Other branches can still use successive matches or closed
Replay. [`rose_fields_not_plain`](Nested/Tests/RoseSizeGuardTests.v) shows why
the proof for `node : list rose -> rose` still uses the completed model
and a structurally checked base.

### Certifying one Nested block

[NestedCertificate.v](Nested/Model/NestedCertificate.v) uses one annotated block
for every member of a mutual fixpoint. Its erasure must equal the entire input.
For nonempty blocks in a well-formed local context, `representative_iff`
characterizes exactly when this gives a SafeChecker representative.

* `check` tests shape, the independent or method rule and the remaining
  typing obligations. Success still requires typed signatures and bodies.
  Unresolved obligations can be proved separately. The additional callback
  route requires a registration covering all variants.
* `sound_on` and `reannotated_witness` use the bidirectional annotation
  relation. They cover independent blocks, method applications and closed blocks
  in an empty context that rule preprocessing leaves unchanged. The callback
  registration condition still applies when the base guard rejects a block.
* `inference` proves direct recursive inference sound for an input when
  acceptance yields a certificate, under the usual environment, conversion,
  signature and body hypotheses.

The [Nested scan](Nested/Checker/TemplateDirectListGuard.v) checks calls
inside every argument of an applied lambda. Only an accessible path transfers
a descent mark to the binder. For example, if `j` is a strict subterm,
`(fun x => x) (f j)` passes. The result of `f j` has unknown size, so
`(fun x => f x) (f j)` fails. The [scan tests](Nested/Checker/TemplateNestedStructuralGuardTests.v)
also check unused arguments and multiple binders.

Template flattens `((fun g => g) id) (f j)` into one application. A
returned function can consume the remaining checked arguments if it is
in scope and independent of the recursive block. The same check applies
to a method defined by a let, match, projection or cast. For example,
`(let g := id in g) (f j)` passes when `j` is smaller. The scan inspects
the binding, its type and the body, even if the body ignores the binding.
An independent lambda may capture variables from the outer context.
Lambdas referring to the block still need the descent check.

`certificate_inst` transports a certificate for any nonempty block
through a typed substitution between well-formed contexts.
`witness_inst` supplies the resulting witness at the substituted
block's erasure. `NestedCertificate.validate` checks a single annotated
block using the built-in routes of the stable policy. `validated_inst`
transports its successful result without checking the instance again.
[The typed regressions](Nested/Regressions/NestedMethodTyping.v) cover
the ambient method, direct and higher-order identities, a let-bound
identity and a lambda returning an outer variable.

In the branch for `S (S k)`, the function `f` returns `m (f k)`. Replacing
the ambient method `m : nat -> nat` by predecessor written as a local
fixpoint preserves acceptance. The scanner checks independence of the
entire local fixpoint, including all member signatures and bodies. It
then checks each supplied argument, including `f k`, for decreasing
calls. A helper that refers to the enclosing block still has to take
accessible arguments and pass both descent checks.

[`scan_fix_substitution`](Nested/Checker/TemplateDirectListGuardSoundness.v)
proves that replacing an in-scope ambient variable by an independent,
well-scoped fixpoint preserves the scan result for the same arguments.
`NestedMethod.obligations_preserved` proves that the predecessor example
emits exactly the substituted obligations. `replaced_typed` proves typing
under the synchronized guard, while `stable_typed` transports the
certificate under the separate stable policy. General substitution for
arbitrary heads and blocks is a stronger property.

[Method substitution](Nested/Checker/TemplateMethodSubstitution.v)
also covers partially applied methods. Template flattens
`((fun x y => x) captured) (f k)` into one argument list. The checker
accepts the captured input when it is in scope and avoids the mutual
block. It still checks descent for `f k`. The proof of
`scan_subst_method` shows that only the substituted source arguments
determine the decision for a supported head. These heads include
variables, lambdas, local fixpoints, computed methods and constants.
Five-argument constant applications whose fourth argument refers to
the mutual block still go through the list eliminator check.

`chain_scan` proves equality of the decisions before and after a
simultaneous substitution for nested method applications built from
local variables, captures and recursive calls of arbitrary arity. The
selected major argument must be unchanged by substitution. This
preserves rejection of calls on the original major.
The [typed regression](Nested/Regressions/NestedMethodTyping.v) proves
that substituting the partially applied function above preserves the
exact obligations and gives a well-typed fixpoint.

For complete mutual blocks, `guard_subst` proves that the direct descent
decision is unchanged for the fragment described by `block`. Each member
takes its major from a product telescope with a visible inductive head
and matches on that major. Lambda domains and independent arguments may
depend on the substituted context. Case predicates and scrutinees must
be fixed by the substitution. The proof follows each branch under its
own binders, including successive matches.

`shape_subst` separately preserves the fixpoint shape test. With uniform
relevance, successful direct and shape checks, and scoped methods with
normalized application spines, `executable_subst` proves acceptance by
`template_recursive_guard lean_template_guard`. `ErasedMethods.executable_inst`
derives normalization automatically for methods erased from PCUIC.

Rule expansion can change after substitution. For example, replacing
`m` in a branch `m k` by `fun _ => captured` exposes the ambient variable
`captured`. The checker accepts an independent branch result only when
it is in scope and avoids the recursive binders. `branch_rule` proves
that newly enabled expansions in this fragment preserve acceptance.
`instantiate_subst` handles rules that already expanded before substitution.
The
[sibling regressions](Nested/Checker/TemplateNestedStructuralGuardTests.v)
exercise two mutually recursive definitions under two matches. Replacing
the method preserves acceptance on the smaller field and the direct
guard rejects recursion on the original major. These results concern
the guard decision. Recovering all typed PCUIC obligations for arbitrary
accepted definitions remains open.

### Nonrecursive mutual blocks

An open mutual block can use outer variables and give each member a
different arity. When none of its bodies refer to the recursive binders,
[Nonrecursive.v](Nested/Model/Nonrecursive.v) checks the block before the
method guard. It detects independence on the shared syntax, then removes
the recursive binders from each fully annotated body. Lifting the body
back must recover every annotation. The resulting obligation asks for
the lowered body at its declared type in the outer context.
`independent_annotations` proves that every certified block on this route
passes the full check, even for references that erasure hides.

`independent_sound` proves one-way guard soundness on this domain.
`independent_witness` uses bidirectional reannotation and any remaining
typing obligations to certify all members together. In
[the regressions](Nested/Regressions/NestedMethodTyping.v),
`OpenPair.witness` and `OpenPair.from_annotation` certify the two-member
block that captures a method. The obligation checker resolves both bodies.
`OpenPair.closed_witness` covers the closed pair, and `OpenPair.hidden_reference`
rules out certification of a specific let annotation that mentions the block.
`Reannotation.repaired` handles a hidden reference in an SProp annotation
by choosing a different annotation with the same erasure. Coverage of
every input accepted by the executable remains open.

### Recursive mutual blocks and callbacks

[AutomaticNested](Nested/Model/AutomaticNested.v) is a PCUIC policy for
checking annotations of Nested inputs. Independent blocks use the lowering
check above. A single recursive member whose major is its first argument
uses the existing method and structural rules. The other recursive blocks
use Structural followed by closed Replay. The choice depends on recursive
occurrences and the positions of the majors. Both survive substitution.

`check` tests shape, acceptance and the absence of unresolved typing
obligations. Given typed signatures and bodies, `members` proves typing
for every selection. `witness` uses that same block for the original
erased input. `from_annotation` accepts a bidirectional trace with matching
source view and erasure and recovers shape from the executable check.

The [tests](Nested/Regressions/AutomaticNestedTests.v) use two definitions
with successor equations `f (S n) = g n n` and `g a (S n) = f n`. The
major of `g` is its second argument. Passing `S n` there fails even when
the first argument is smaller. `cross_calls` and `callback_witness`
certify the decreasing pair and a higher-order consumer without manual
branch registration.

The environment theorem requires recovery for every accepted block.
`no_open_witness` and `recovery_fails` show why this premise fails under
the SProp kernel assumptions. In `f (S n) = m (g n n)` the method `m`
is free. Every typed representative retains that variable, and the
structural route rejects this pair because the members have different
numbers of arguments before the recursive argument. `open_witness`
certifies the same input under lookup Replay, including its typing
obligations. Substituting the typed identity for `m` breaks that
policy's acceptance. `substitution_failure` rules
out using it directly as a PCUIC guard.

### Mutual recursion with ambient methods

[AmbientMethods](Nested/Model/AmbientMethods.v) handles the open example
above with a policy parameterized by the original block and its source
context. For the equations `f (S n) = m (g n n)` and `g a (S n) = f n`,
the descent check runs on the open block with `m` still a variable.
Changing `m` to an identity lambda preserves that justification.

* `prepare_many fuel count mf` searches the product signatures and
  bodies for uses of the `count` ambient variables. Each path records the member,
  binders, branches and applications to traverse. `read_method_fill`
  proves that following a path in an instance and removing the
  intervening binders recovers that variable's replacement.
  `read_slots` combines these results into one substitution.
  The one-variable entry point `prepare` is still available.
* A variable without a path can be skipped only if replacing all such
  variables by a closed default leaves the entire annotated source
  unchanged. This allows unused locals and closed blocks. A reference
  found only in an annotation or beyond the search depth can prevent
  registration.
* `source_ready` checks the open block by lookup Replay. `project`
  instantiates the universes first, then substitutes ambient terms
  through each obligation's local context, term and type.
  An instance that fails to reconstruct the entire annotated block
  after stripping raised signatures gets an impossible obligation.
* `check` also verifies shape and discharges residual obligations.
  Given signature and body typing, `witness` covers every member of
  the same block. `witness_inst` transports the witness through any
  typed substitution, including substitutions into an open context.

[AmbientExample](Nested/Regressions/AmbientMethodsTests.v) uses the same
open block as `MutualCalls.no_open_witness`. Its certificate survives
direct and higher-order identities, a let-bound identity and a method
capturing another variable. A call on the original major fails even
when used as the source for a new family.

### Multiple blocks in one environment

[MultipleBlocks](Nested/Model/MultipleBlocks.v) uses one PCUIC guard
for registered blocks, structural recursion and closed Replay. Registered
product signatures can mention ambient types. The executable checks
signature scope in the outer context. Inside the body it also excludes
recursive references from lambda domains and local helper signatures.

1. Pass sources paired with their contexts to `BlockIndex.build`.
   It returns the search depth and the registry together. `member_bound`
   and `search_bound` show that more depth cannot change the traversal
   of a source signature or body. `prepare_all fuel` remains available
   for an explicit bound.
2. Use `MultipleBlocks.checker fuel blocks` with that result. The key
   records recursive argument positions and paths to recursive references.
   When several sources share a key, the registry compares their
   nameless types and bodies. Closed blocks use exact equality. For
   open terms it compares products, applications, lambdas, lets, case
   branches and rigid heads such as constants and inductives. Variables
   act as wildcards. Registration fails if this comparison cannot rule
   out overlap. `selects_source` proves lookup for the original sources
   and `select_prepared` extends this to all matching instances.
3. Registered paths require exact reconstruction. Ambiguity or a mismatch
   fails the check. On other paths the policy tries Structural and then
   closed Replay. Raising signatures, substituting terms and instantiating
   universes preserve this choice, so obligations stay consistent.
4. `check` also verifies ordinary shape and the remaining obligations.
   With typed signatures and bodies, `witness` certifies all members
   together. `witness_inst` transports the result under typed substitution.
   `from_annotation` accepts a checked bidirectional reannotation
   preserving the source view.

[CombinedExample](Nested/Regressions/MultipleBlocksTests.v) registers
four mutual blocks with the same signatures. Two compute `m (g n n)`
and `m (m (g n n))` in the successor branch. In `nested_blocks`, the
first member of the second block supplies the method of the first.
The third uses separate methods in its two members, with successor
equations `f (S n) = m (g n n)` and `g a (S n) = h (f n)`.
`independent_substitution` proves that its witness survives any typed
substitution for the two methods, including replacing just one. The
fourth block is closed. The tests also cover an unused local and reject
a call on the original major even though its key matches.

A fifth source has type `A -> nat -> nat` for an ambient type `A`.
`parameter_witness` and `specialize_witness` certify it before and after
specialization to `nat`. The same guard certifies an unregistered
structural definition with a polymorphic universe in `poly_witness`.

### Universe-polymorphic registration

`registered_witness` puts the same polymorphic definition through the
registered route. `registered_checks` checks the abstract block, a
concrete instance and two successive substitutions. The original-major
call fails both before and after specialization. `witness_universes`
transports a shared witness for all members given PCUIC's
`consistent_instance_ext` premise and the ordinary typing assumptions.

`branch_checks` registers two open blocks with the same type and
recursive call. Their base cases return zero and one. They remain
distinguishable after specialization and reversal of registry order.
`shared_path` puts two polymorphic blocks on the same recursive call
path. One takes a type followed by a natural number, and the other
takes those arguments in reverse order. Both pass before and after
universe instantiation. `universe_collision` and
`specialization_collision` reject pairs that can become identical.

`changing_obligations` shows that this example produces a typing
obligation with a free universe variable. The previous registration
check rejected such obligations.

`AmbientMethods.levels` reads sorts and universe instances in each
member's signature and body, including case branches, nested
fixpoints, primitive arrays and existential arguments. The PCUIC
substitutions leave predicate and branch contexts unchanged.
The decoder follows the original syntax, so terms substituted for
ambient variables cannot add positions. `read_levels` checks repeated
and reordered variables. `read_sparse_levels` checks variables found
only in a result type and a body, with unused levels between them.

When direct recovery fails, `prepare_candidate` abstracts each distinct
open universe expression as one parameter. This handles a maximum
without guessing either operand. Repeated expressions share a slot.
`prepare_many` checks reconstruction against the original trimmed block
and `prepared_matches` proves that the family contains it. The guard
still checks Replay on the generalized source. `compound_checks` covers
a maximum, coincident operands, an offset and a concrete instance.

### Certificates for the Nested executable

[NestedReadback](Nested/Model/NestedReadback.v) builds an annotated
candidate from the erased block, the PCUIC prefix and the local context.
It reads the signatures first, extends the context with all mutual
members, and checks lambda bodies against the expected result type.
Application annotations come from the function type. For cases, the
reader uses the declaration to rebuild the predicate and branch contexts.
It applies the same procedure to local fixpoints.

The reader can fail or guess an incorrect annotation. `validate_sound`
checks equality of the entire erasure and uses `CandidateTyping.certificate`
to establish typing of every member. In [MultipleBlocks](Nested/Model/MultipleBlocks.v),
`automatic_run` combines this validation with the Lean guard. It needs
the registry but no list of candidate blocks. `automatic_blocks` and
`automatic_inference` prove the witness and direct inference results for
that decision. The [tests](Nested/Regressions/NestedReadbackTests.v)
exercise an open mutual block, a second mutual block in method position,
a local predecessor and rejection of a looping method.

The erased kernel interface has no PCUIC prefix or annotated local
context. [StagedReadback](Nested/Model/StagedReadback.v) implements a
restricted guard for this interface. It reads the major argument's
declaration and reconstructs a block of enumerations with no parameters,
indices, projections or constructor arguments. `recover_exact` proves
the reconstructed declaration agrees with the original using the arity
and constructor equations of a well-formed environment. The validator
checks a closed candidate in that single-declaration environment.
Lookup agreement and weakening then transfer the proof to the original
environment and local context. `nested_blocks` proves `direct_kernel_blocks`
and `nested_environment` constructs the environment certificate given
the standard kernel assumptions and flag agreement.

This restricted guard accepts local fixpoints over enumerations.
It rejects the natural-number examples at the declaration check because
the successor constructor has a field. Those examples use the annotated
prefix through `automatic_run`. Neither result proves universal coverage
of the original erased Lean guard.

[HiddenField.no_inverse](Nested/Regressions/NestedReadbackTests.v)
shows why exact declaration recovery cannot extend to every field.
Adding a reflexive universe lift to the type of the successor field gives
a different well-formed PCUIC prefix with the same staged declarations.
[HiddenField.both_typed](Nested/Regressions/NestedReadbackTests.v)
proves that the same erased function, including a local predecessor
applied to the recursive result, has a typed representative in each
environment. The reader fills in the case contexts using each
environment's constructor telescope. For a reflexive universe lift,
replay checks the inner sort before applying the kernel's lowering
rule. The descent proof uses the same recursive field through the lift.

### Checking a complete Template environment

[ReadbackEnvironment.run](Nested/Model/ReadbackEnvironment.v) takes a
Template environment and starts with an empty annotation cache. It
checks global universes, then checks each declaration against the
previously checked prefix. Constants and inductive bodies use the same
Nested decision. The guard validates both closed and open fixpoint
blocks and rejects cofixpoints. The preliminary filter accepts either
the Lean guard's structural patterns or blocks with no calls. Both
paths require the same annotated typing and guard checks. The Template
checker sees the provisional arities during constructor checking.

For example, the following block captures the variable `x` from the
enclosing lambda.

```coq
fun x : nat =>
  fix f (n : nat) : nat :=
    match n with
    | O => x
    | S m => f m
    end
```

The guard first tries validation in the empty context so a closed
block can still be checked under unsupported binders. For open blocks,
[ReadbackContext.validate](Nested/Model/ReadbackContext.v) reconstructs
the local binder types from oldest to newest, checks their erasures and
well-formedness, then validates the block in that context. The proof
`context_ids` uses type conversion to show that each original variable
can stand for the reconstructed variable at the same position, even
when erasure hides a universe lift. Validation first treats local
definitions as assumptions. If that fails, it unfolds local definitions
in the binder types, including under products, preserving all binder
positions. `resolve_sound` justifies that step by substitution congruence.
The original fixpoint must still erase exactly to the input. This
does not perform arbitrary reduction inside the fixpoint body.

[ReadbackCache.select](Nested/Model/ReadbackCache.v) tries to reconstruct
each accepted inductive block before later declarations can use it. It
supports mutual blocks, parameters, indices, and record projections.
It checks parameter and argument telescopes, canonical arities, constructor
types, index instantiations, sorts, projection generation and exact erasure.
The proof reuses the successful formation and positivity checks
on the same Template block. This lets the environment proof choose a
validated annotation even when erasure has several well-typed preimages.

Ordinary constants can enter the cache after checking their type,
relevance, optional body and erasure. Their bodies can include recursive
blocks. The cache omits registered primitives, quotient declarations
and declarations that cannot be reconstructed. These stay in the checked
Template prefix, but a later fixpoint that needs their annotations may
be rejected. The declaration fold maintains
agreement between successful cache lookups and the full PCUIC prefix.
`guard_spec` uses that agreement to transfer block typing to the full
prefix, including during the temporary arities extension.

Under `direct_kernel_assumptions`, `run_sound` proves that a successful
run returns the translation of a well-formed PCUIC environment with
well-formed retroknowledge. `run_view` identifies that result with
`kernel_env_view` and proves `kernel_env_ok` for the input. The computation
is partial. `check_sound` covers the value wrapper given termination.
This is a separate entry point from the fixed erased guard below.

The [regressions](Nested/Regressions/ReadbackEnvironmentTests.v)
exercise a recursive successor field, captured variables and functions,
local aliases, projected fields, indexed families, earlier recursive
constants and method application after nested case splits. The extracted
tests also run the [nested rose-tree example](Nested/Regressions/RoseReadback.v)
through the reconstruction branch directly. After building the guard, run
them with the patched arena extraction plugin and the project's Rocq switch
active.

```sh
ROCQ_EXTRACTION_FINDLIB=/path/to/lean-arena-pipeline/findlib \
  guard/Nested/Regressions/check-readback.sh
```

### Checking a file

[ReadbackPipeline.main_sound](Nested/Model/ReadbackPipeline.v) connects
streaming import, full environment checking and the ordinary exporter.
Under the kernel assumptions for both policies, acceptance gives the exact
kernel view of the input and `exported_check` for the policy that checked
the environment. The OCaml shell uses the ordinary byte strings and native
literals.

1. [RecursorView](Nested/Model/RecursorView.v) exposes applications of
   explicit recursor methods to local variables for guard checking.
   The reader keeps the original applications for typing and exact
   re-erasure. [CandidateTyping](Nested/Model/CandidateTyping.v) checks
   beta steps along an indexed motive's application spine and uses
   conversion to compare the resulting types. The structural checker
   derives an induction hypothesis's relevance from its own sort.
2. If reconstruction rejects, [ScopedDescent](Nested/Model/ScopedDescent.v)
   checks the **whole environment again** using the direct checker's own
   annotated signatures and bodies. This handles projected fields and
   local callbacks such as those in `Tree.rec`. For binary induction,
   `positive_peano_ind` binds a partial recursive application to `twice`
   before matching on its major argument. The guard expands one such
   binding under the leading lambdas and checks the argument at each
   use. It also checks calls inside constructor arguments, as in
   `xO (succ p)`. The original syntax is retained for export.
   `expose_sound` proves that the inspected body is convertible to the
   original at the same type.

   Fixpoints must pass the original shape and scope checks. The
   inspected block must pass the Lean guard or contain no recursive
   references. In both cases the checker scans every body with
   `DirectList.check_body` at the actual local depth. A curried function
   can match its decreasing argument after introducing more arguments.
   The scan tracks that argument through the extra binders and certifies
   strict decrease and well-foundedness of the call relation.

   For cofixpoints, [StreamGuard](Nested/Model/StreamGuard.v) checks
   closed, single-definition streams such as `ones := cons 1 ones` and
   `repeat n := cons n (repeat n)`. The result must be a parameterless,
   index-free coinductive type with a single two-field constructor.
   The head cannot use the recursive binder. The tail must repeat the
   same call, with zero arguments or one unchanged argument.
   `StreamGuard.productive` proves that unfolding the checked Template
   definition exposes a constructor for every finite prefix length.
   The kernel separately checks the annotated type, body and cofixpoint
   shape. Other cofixpoint forms remain unsupported.

   The policy records the certified source block and its transformations
   under substitution, renaming and environment changes. It does not
   assume that scanning a substituted block produces the same verdict.

### Fixpoint solutions in the set model

Both executable policies satisfy `GuardCheckerCorrect`. The set model
also needs a unique solution for each accepted fixpoint block. The
import/export proof does not establish this property or termination of
the partial checker.

[The guard environment](../setmodel/theories/SetModelGuardSpecification.v)
contains the original `guard_environment_facts` and two additional
properties. Both completed declarations and temporary arities supply
these properties in [ModelGlobal](../setmodel/theories/Inductive/ModelGlobal.v).

- `ge_constants` in the original facts includes `ci_delta`. A constant
  with a body denotes the interpretation of that body at the given
  universe instance.
- `ge_wfm` carries the model's existing `gm_wfm` invariant. Every declared
  constant type and body belongs to the fragment the model interprets.
- `ge_replay` interprets a derivation under another guard once the caller
  proves that guard's fixpoint solutions and cofixpoint exclusion in the
  same environment. The two model constructions derive this from the
  soundness proof with its recursive cases supplied separately.

[ScopedDescentBoundary](Nested/Regressions/ScopedDescentBoundary.v)
exercises this equation on the identity function of type
`Bit → Alias`, where `Alias := Bit`. Both executable guards accept it.
Using only the interpretation of the earlier `Bit` declaration leaves
`Alias` empty. The recursive context then has no satisfying valuation,
so the semantic body judgment holds vacuously. The scoped guard asks
for no further checks. The regression proves that this interpretation
satisfies its fixpoint premises but fails the strengthened guard
environment (`prefix_excluded`). The original `RecursorView` outer
typing check also excludes it (`recursor_excludes_model`).

[ScopedIndependence](Nested/Instance/ScopedIndependence.v) proves that
the Template independence test on the exposed block implies absence of
recursive references in the computational parts of every annotated
body. Expanding a used partial application cannot hide a recursive
reference. The result survives all six scoped guard transformations.

For independent simultaneous blocks, `independent_seed_solution` builds
one initial value per signature from products, identities, lifts,
declared constants or nullary constructors of parameterless inductives.
The constructor case uses `guard_environment.ge_ind` to establish
membership. The `scoped_zero_solution` regression checks this route with
the original scoped guard and no additional typing obligations.

`independent_alias_solution` proves uniqueness for any independent
single definition of type `A → Alias` where the instantiated body of
`Alias` is `A`. The identity supplies an initial value even when the
actual body differs. The `scoped_in_model` regression now proves the
ordinary alias case using the general replay theorem below. It supplies
the structural typing derivation of the identity in the outer context.

[ScopedStreamBoundary](Nested/Regressions/ScopedStreamBoundary.v)
proves that `ScopedDescent.policy` cannot satisfy the full
`GuardSolves` record for any checker flags or value of `spines`. The executable and
the kernel accept `cofix repeat := Cons lo repeat` for streams of bits.
The concrete model interprets constructors inductively, so a stream
would have a strictly smaller stream as its tail. Constructor induction
excludes every such value. The body judgment in the recursive context
then holds vacuously, and the example supplies all of `cofix_prems`.
This contradicts `sgs_cofix` for both the PCUIC and Postel positivity
criteria.

[ScopedFixSoundness](Nested/Instance/ScopedFixSoundness.v) separates
the fixpoint field as `FixSoundness.fixes`. The projection
`project_fix` works for either value of `spines`. For an independent
mutual block, `Independent.independent_outer_iff` characterizes unique
solvability exactly. Evaluate the bodies with empty recursive slots.
Each result must belong to its declared type. Independence makes these
values invariant under every recursive assignment, so the vector of
results is the unique solution whenever membership holds. This needs
no typing premises. `scoped_outer_iff` transports the criterion from
the independence test on the exposed source.

[ScopedFixBoundary](Nested/Regressions/ScopedFixBoundary.v) refutes
the previous fixpoint-only interface (`old_fixes`) for
`ScopedDescent.policy` at `spines = false`, for arbitrary checker flags
and both positivity criteria. The example uses an axiom-free environment
with the stream above and one constant.

```text
Alias := (fun _ : Stream => Bit) repeat
fix identity (x : Bit) : Alias := x
```

The kernel unfolds `Alias` and reduces the application to `Bit`.
The identity passes the executable guard and typechecks both inside
and outside the recursive context. In the set model the lambda's
graph has empty domain. Applying it yields the empty set, so the
empty interpretation of `Alias` satisfies `ci_delta` and all of
`guard_environment_facts`. No function from the inhabited bit set to this
empty set exists. The recursive body judgment holds vacuously, but
there is no solution.

The cofixpoint occurs only in the global constant body. That body
fails `wfm` even though the environment passes `direct_okb`. The theorem
`excluded` uses `ge_wfm` alone to rule out this environment for every
interpretation. The outer semantic obligation of `RecursorView` also
excludes this example (`recursor_excludes_model`).

[ScopedReplay](Nested/Instance/ScopedReplay.v) uses `ge_replay` with
the structural guard. Any term with the right structural typing
derivation in the ambient context supplies a member of its signature.
`replay_vector` assembles simultaneous starting values. The witnesses
can differ from the actual recursive functions. For independent
blocks, `Independent.replay_solution` applies semantic body typing at
this assignment and removes the recursive slots using independence.
For recursive blocks, `local_solution` combines these values with the
source certificate, representations and locality. Neither proof uses
spine induction.

`candidates` tries the body with recursive binders removed and each
fieldless branch of a leading case, rebuilding the enclosing lambdas.
`checked_witnesses` proves that successful type checks against the
full signatures suffice. These are optional proof procedures. They
leave the executable guard and its obligations unchanged.

[ReadbackSolves.original_recursor_solves](Nested/Instance/ReadbackSolves.v)
proves `GuardSolves` for the executable `RecursorView.checker` in the
plain model (`spines = true`) with excluded middle for set membership
(`em_hyp`). The plain constructor field condition excludes the genuine
nested list rule. The proof uses the obligations already generated by
the checker. The production typing and consistency results are
`original_recursor_model` and `original_recursor_consistency`.

The per-block theorem `original_recursor_fix` also works in environments
with nested fields. It covers independent blocks, successful structural
checks on the inspected block, and successful unary match checks on that
block. The structural case uses `ListMethod.exclusive` to show that the
list method rule cannot have overridden the structural obligations.

[RecursorDirect.original_recursor_direct](Nested/Instance/RecursorDirect.v)
proves `guard_solutions_at RecursorView.checker` in the direct model
with membership excluded middle. It covers both nested list rules,
including a branch whose original application contracts to an ambient
method. The list obligations give a typed partial computation for the
inspected branch. The proof uses its answers to complete partial
tables, transfers agreement to the original branch, and gets result
membership from typing the original body. It does not require the
contracted block to be independently typable.

[RecursorDirect.original_recursor_solves](Nested/Instance/RecursorDirect.v)
proves `GuardSolves` for `RecursorView.checker` with `spines = false`
and an arbitrary positivity criterion. It assumes `em_hyp` and
[Fold.pair_induction](Nested/Instance/ScopedFold.v). The latter allows
induction through components of encoded pairs in the set universe.
`pair_induction_of_foundation` derives it from membership induction,
which is not part of `IZFU`. In an abstract guard environment,
`ge_ind_sub` exposes the constructor arguments. Pair induction then
reaches both the tail of a list and each child in a nested list field.
The direct-model theorem above continues to use the concrete block
induction and needs no foundation premise.

[ReadbackConsistency.readback_nested_consistency](Nested/Instance/ReadbackConsistency.v)
applies this generic theorem to an accepted reconstruction. It assumes
the direct kernel hypotheses, membership excluded middle and pair
induction. It checks empty retroknowledge, axiom freedom and
`template_direct_okb` on the accepted Template output. At the first
nested block, the check requires the cache to recover every older
declaration used as the model's environment. Newer constants can be
absent from the cache. The existing plain-field theorem remains
available without pair induction. Both results cover the reconstruction
branch. `main_nested_consistency` keeps the scoped fallback separate.

[ReadbackConsistencyTests](Nested/Regressions/ReadbackConsistencyTests.v)
proves a successful reconstruction of a declaration of `Void` and applies
both consistency theorems to it. [RoseReadback](Nested/Regressions/RoseReadback.v)
proves that reconstruction succeeds for a natural-number declaration
and for the complete nested rose-tree example. In the latter,
`RoseExecution.rose_run` checks all five declarations and
`rose_pipeline` proves that the pipeline returns the kernel view on
its first branch. The cache contains `size`, `add`, `rose`, `nat` and
`list`. The theorem `Nested.rose_consistent` uses that run to establish
consistency under the direct kernel hypotheses, membership excluded
middle and pair induction.

[RoseSizeGuardTests](Nested/Tests/RoseSizeGuardTests.v) exercises both
rules on `rose` with a `list rose` field. The regression checks the
inspected blocks, decisions and obligations and rejects a call on the
original tree. The model theorem assumes well-formedness of the
inductive environment and of the complete environment.
`rose_size_generic_model` uses the generic result and assumes only
well-formedness of the complete environment in addition to the two
set-theoretic premises.

For independent blocks, joint inhabitation of the signatures is
equivalent to existence of a unique solution. The checker supplies
inhabitants by checking the lowered bodies outside the recursive
context. `ScopedIndependence.recursor_free` proves that contracting
explicit methods preserves the independence test in both directions.

[RecursorStructural](Nested/Instance/RecursorStructural.v) recovers
the original case under the lambdas when the checker selected
structural obligations for the viewed block. The original typing
derivation gives the universe and elimination checks. The obligations
give a well-founded relation on calls and a typed table of answers
for the viewed branches. In
[ModelFixType](../setmodel/theories/Inductive/ModelFixType.v),
`step_reflect` transfers agreement on children to the original branches.
`fix_ok_original` uses excluded middle to keep each typed answer and
fill the remaining entries from the viewed table. This gives a total
assignment at which the original body's typing judgment applies.
The proof of `unchanged_solution` in the constructive model remains
available, as does `direct_unchanged_solution` for nested fields
under the direct model assumptions.

[NestedMatchesDirect](Nested/Instance/NestedMatchesDirect.v) proves
unique solutions for singleton blocks of type `I → I` on a unary inductive
with a nullary base constructor and one recursive successor field.
The body can match successive predecessors. A leaf can use the result
of the call on the current predecessor several times, including in an
explicit method applied to that predecessor. The proof evaluates the
typed body with a constant recursive function and then shows that the
selected branch depends only on the answer at the predecessor.
This removes the need for separate zero and ambient method judgments
in `matches_solution_from_body`.

The lemma `rule_agreement` applies to the actual `RecursorView.rule`
on application spines for any number of recursive binders. If two
assignments agree outside the block and the contracted results agree,
the original results agree too. The proof uses a member of either
application result to justify each beta step in both assignments.
The rule `read_rule` uses this fact at unary leaves, so the proof can
inspect the contracted method while solving the original equations.

[UnaryDescent](Nested/Instance/UnaryDescent.v) proves that a source
block satisfying `unary_descent` keeps that property through every
transformation recorded by `ScopedDescent.family`. The theorem
`scoped_family_solution` uses the original policy and requires the
source shape. The same file proves `contracted_branch` for any
computational inductive result. A typed evaluation at one assignment
provides a constructor tag. This suffices to transport branch induction
through contraction at every assignment with the same outer variables.

[ReadbackSolvesTests](Nested/Regressions/ReadbackSolvesTests.v)
checks the original scoped policy with empty obligations on `chain 0`
and solves the original body of `wrapped 0` for any guard. The
`wrapped_chain` regression covers a method that contracts to a second
predecessor match. Its original typing and solution use
`RecursorView.checker`.

[ScopedFold](Nested/Instance/ScopedFold.v) derives the list equations
for an annotated five-argument fold or a local helper capturing its
callback and base. The proof unfolds the actual singleton fixpoint at
a typed argument tuple. The guard environment supplies induction over
list values and the membership of each tail. For a global definition,
`declared_fold` uses the interpretation of its constant.
[ScopedFoldTrace](Nested/Instance/ScopedFoldTrace.v) relates the finite
traversal to that application on typed recursive tables. In the step
case, `head_branch` requests the answer at the head once and lets the
callback reuse it.

[ScopedFoldInversion](Nested/Instance/ScopedFoldInversion.v) recovers
the branch sizes and the callback expression from the erased fold
recognizer. The annotated term supplies the computational sorts and
the product and lambda structure. For a declared fold, a member of the
application result suffices to recover the argument domain.

[ScopedTransport](Nested/Instance/ScopedTransport.v) pulls the final
block's equations back through all six transformations. The equality
covers the types and each body at every simultaneous assignment.
[ScopedIteration](Nested/Instance/ScopedIteration.v) constructs an
annotated block whose erasure is exactly the view the guard scanned.
`with_scan` recovers the certificate for that block and transfers the
ordinary body judgment to it.

For mutual blocks with computational product prefixes and represented
major arguments, there are two ways to use the certificate.

- If each evaluation on typed tables depends only on certified calls,
  `scoped_iff` reduces unique solvability to simultaneous inhabitation
  of the signatures. Two iterations from arbitrary typed tables agree
  once both iteration counts exceed the mass of the rendered major.
- If a typed trace also describes how to compute on partial tables,
  `scoped_trace` obtains a solution without an initial assignment.
  [ScopedCover](Nested/Instance/ScopedCover.v) uses well-founded
  induction on certified calls to construct the total table. Both
  arguments evaluate the entire body without assuming a syntactic
  lambda prefix.

[ScopedFields](Nested/Instance/ScopedFields.v) proves representation and
locality for mutually recursive functions whose first argument is a
tree. The tree declaration is a single finite computational inductive
with no parameters or universe arguments. Constructors can mix direct
recursive fields with other data. Induction over semantic members
builds finite witnesses for the direct fields in branch binder order.
The other fields keep their positions but need no tree witness.

The `reads` relation describes the annotated bodies, including nested
matches, constructor applications, variable-headed application spines
and lambdas applied to local fields. Extra lambdas after the tree can
bind values of arbitrary types. `reads_at` tracks their binder levels
and those of the nonrecursive fields. A body can use these values as
ordinary arguments. Recursive calls and tree matches require a tree
slot. The relation still allows calls on the root.
`read_local` relates actual lookups in the reversed mutual assignment
to invocations in the erased program. The original scoped certificate
then supplies strict descent. These proofs add no executable checks.

- `scoped_fields_iff` allows dependent computational results. A unique
  solution exists exactly when the final signatures admit a simultaneous
  typed assignment. This holds across the six guard transformations.
- `scoped_arguments` constructs that assignment when each member can
  return a local expression built from its arguments by abstraction,
  application and type lifting. The proof uses the source signatures
  and needs no separate typing judgment for the recovered environment.
  `scoped_fields` specializes this to the identity on the tree type,
  even when the type is empty.
- [ScopedFieldsTests](Nested/Regressions/ScopedFieldsTests.v) checks a
  two-member block over binary trees. One member recurses through the
  other on both children. The second calls back under a lambda. Rocq
  checks both members' typing and the joint solution theorem. Replacing
  a child by the root preserves the syntax premise and fails the
  executable guard.
- The same file checks a labelled tree fold of type
  `tree → ∀ X : Type, (nat → X → X) → X → X`. The branch combines a label
  with the result on one child and passes that value to the other child.
  Returning the initial accumulator supplies a typed starting assignment
  for every `X`. The test checks kernel typing, rejection of a call on
  the root and unique solvability through the scoped transformations.

[ScopedFieldReplay](Nested/Instance/ScopedFieldReplay.v) checks the
`ScopedFields` data flow on the inspected source. It tracks ordinary
binder levels separately from recursive fields, including under local
callbacks and curried calls. `checked_solution` combines this check,
the original descent certificate and closed candidates checked at the
final signatures. For closed blocks, `checked_prems` replays the
annotation checks under both policies. This gives kernel typing under
the scoped policy and semantic typing from the structural derivations.
When exposure leaves the erased bodies unchanged, `checked_evidence`
derives the conversion witnesses by reflexivity. `checked_block`
combines these results with the scoped scan, so the remaining premises
besides the guard environment depend only on declarations and syntax.

In [ScopedFieldsTests](Nested/Regressions/ScopedFieldsTests.v),
`replay_mutual` recovers two constant functions and `replay_accumulator`
recovers the initial accumulator. Each proves unique solvability in
every guard environment for the example's declarations. Both derive
the fixpoint premises internally. `Concrete.mutual_in_model` and
`Concrete.accumulator_in_model` verify the declarations and construct
their production environments with the structural guard before applying
the scoped solutions. `reject_payload` confirms that the label between
the children cannot serve as a recursive child.

[ModelListCallback](Nested/Tests/ModelListCallback.v) proves coverage
and stability for a tree traversal using a declared fold. The proof derives
finite representations by mutual induction, reconstructs the recursive
environment and types the body from traversal traces. The tree's
mutual list field and the parameterized list used by the fold have
different declarations. The proof embeds the field values into the
fold's domain by constructor introduction. This establishes semantic
membership and makes no claim of PCUIC convertibility.

`source_solution` takes the recognized source in its declared local
context. `transported_solution` tracks the binary operation through
substitutions and needs its type only for callbacks containing a join.
When the output unfolds to computational inductive data, `data_solution`
derives the callback result type from the final block's ordinary typing
premises. Unrestricted `FixSoundness.fixes` for `ScopedDescent.policy`
with the strengthened environment remains open. The field and witness
tests give sufficient conditions. General scans still need representations
and typed traces, or locality and signature inhabitation. The stream
counterexample to the separate cofixpoint field continues to apply.

The separate fixpoint-only policies `ReadbackSolves.recursor` and
`ReadbackSolves.scoped` retain the original fixpoint predicates and
supplement their typing obligations. They satisfy `GuardSolves`.
`block_solution` applies to an existing derivation if its obligations
already cover the required ones. The CLI continues to use the original
policies.

Build the optional executable and run its CLI regressions from the
repository root with the patched extraction plugin.

```sh
ROCQ_EXTRACTION_FINDLIB=/path/to/lean-arena-pipeline/findlib \
  make -C pipeline readback-test
pipeline/checker.exe --readback --lean pipeline/fixtures/lean/QuotProp32.ndjson out.ndjson
pipeline/checker.exe --readback --rocq out.ndjson
```

`--readback` requires `readback_checker.exe` beside `checker.exe` and
supports `--prop`, `--sprop`, `--lean`, `--rocq` and optional output.
The CLI tests round-trip the Rocq fixtures `cofix` and `recursive_aliases`
and reject variants with the enclosing stream constructor removed.
No rejection is retried with the unguarded checker.
The ordinary checker remains the default.

### Constant checking with an annotated prefix

`StagedReadback.check_constant` runs the direct constant checker with
the Nested guard. It takes the PCUIC prefix and its translated Template
declarations. The Lean guard checks the staged input. The reader then
rebuilds the block against the annotated prefix and validates the whole
candidate, including local fixpoints. Validation runs in the empty
context, so accepted blocks can appear under binders but cannot capture
them. `prefix_sound` transfers the closed representative to the actual
context. `annotated_blocks` supplies the pointwise kernel witnesses.
`check_constant_sound` proves that successful checking returns the
erasure of a well-typed constant under the kernel assumptions, prefix
well-formedness, translation and retroknowledge conditions.

The guard here depends on the annotated prefix. A fixed erased guard
would have to work for every prefix translating to the same stage.
The enumeration certificate above remains the one available to the
fully erased environment checker.

[CandidateTyping](Nested/Model/CandidateTyping.v) checks untrusted
PCUIC annotations. It checks every signature, the extended fixpoint
context, and each body against its lifted type. For cases it checks
predicate and branch caches against the inductive declaration, verifies
the elimination conditions and types the scrutinee, motive and arms.
Alongside exact typing and selected beta conversions, the checker accepts
a lambda whose product differs only in the binder name. It verifies
relevance, sorts, domain and codomain and checks the target product.
For saturated constructors it can recursively check arguments against
the instantiated constructor telescope, including applications of local
fixpoints. A failed check can still mean that an annotation needs a
conversion or term form outside this fragment.

In [MultipleBlocks](Nested/Model/MultipleBlocks.v), `validates` looks
for one candidate with exactly the requested erasure that passes
`CandidateTyping.certificate`. This checks the guard, fixpoint shape,
annotations and obligations. It recursively checks local fixpoints in
applications and in the obligations left by case replay, using the
same guard policy in their local contexts. The size of the annotated
fixpoint bounds the nesting depth. Exhausting the bound fails the check.
`certificate_sound` gives a typing derivation for every member and
`certificate_obligations` recovers the full obligation list. The
validator skips invalid candidates. `validated_run` also requires the
original Lean guard to accept. `validated_blocks` and `validated_inference` justify
this check without assuming that any supplied candidate is typed.
`validated_original_inference` applies to the unchanged executable on
an input for which `validates` succeeds. The existing `certified_run`
is useful when separate typing derivations are already available.

These are per-block results. The validator takes a PCUIC environment,
local context and annotated candidates. The Lean driver sees erased
Template syntax and does not run this validator.
[The combined tests](Nested/Regressions/MultipleBlocksTests.v) cover
an open mutual block with a captured method, rejection of a wrong
sort and a corrupt predicate cache with the same erasure, and a
successful search after an invalid candidate. `validated_nested_witness`
checks a registered block used as a local method by another registered
block, including the obligations of both.

[RegistryBoundary](Nested/Regressions/RegistryBoundary.v) proves
`FiniteRegistries.no_certificate` for every fixed finite registry
and search depth. The example extends an open block with more members
than any registered source. Every reannotation has the same number
of members, so the guard must use fallback. The first two members
have different numbers of fixed arguments, which rules out structural
checking. The ambient method rules out closed Replay. This refutes
the global certificate for this policy even though individual inputs
can be certified after registration.

## Replay

[Replay](Replay/Semantics/ModelReplayGuard.v) uses [hints](Replay/Model/ReplaySelection.v)
to inspect the annotated block and generate [typing obligations](Replay/Model/ReplayObligations.v).
The [closed-block policy](Replay/Model/ClosedReplay.v) and its
[combination with structural checking](Replay/Model/ReplayFallback.v)
have `GuardCheckerCorrect` proofs (`closed_correct` and `fallback_correct`).
The [regressions](Replay/Regressions/) show why substitution stability
can fail for more general policies, including [lookup-based replay](Replay/Model/LookupReplay.v).

## Building

Import the guard and substitution lemmas directly. The [list checker](Nested/Checker/PCUICNestedListGuard.v)
still defines the module `NestedListGuard`.

| Former import | Direct import |
| --- | --- |
| `NestedListGuard` from SetModel | `From MetaRocq.SafeChecker.GuardChecker Require Import PCUICNestedListGuard.` |
| `PCUICFixShapeSubst` from SafeChecker | `From MetaRocq.PCUIC Require Import PCUICRecursionSyntaxLemmas.` |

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
