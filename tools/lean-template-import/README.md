# Direct Lean export to Template import

This executable reads Lean 4's NDJSON export (format 3.1.0), builds a Template
environment, and runs the extracted partial nested Rocq4All environment checker.
The backend accepts nested Template blocks without a universal termination
proof. Lean nested eliminators (`rec`, `rec_1`, ...) are translated together:
container helpers are placed inside the main recursive definition, recursive
containers use their own fixpoints, and record containers use projections.
This preserves the kernel restriction that a fixpoint recurses over one
inductive block. Temporary recursor signatures are never emitted as axioms.
`pipeline/fixtures/lean/NestedPipeline.ndjson`, exported with Lean 4.34.1 from
`tests/NestedPipeline.lean`, exercises Box, List, repeated nesting, indexed
containers and universe-polymorphic parameters. Its eight `rfl` computation
proofs are checked unchanged. General read-back of nested eliminators is not
yet covered by the admissible round-trip theorem; ordinary inputs retain that
theorem. A declined import remains distinct from positivity rejection.

```text
Lean NDJSON → Template environment → extracted Rocq4All environment checker
```

Primitive-projection types pass through the same staged term view as constructor
fields when their imported metadata does not already match the checked fields.
The exact projection validator still checks names, relevance, counts, record
flags and canonical types; the returned declaration stores the validated viewed
metadata. This handles higher-order eta expansion such as `H FreeM` becoming
`H (fun F A => FreeM F A)`, without accepting arbitrary replacement types.
`tests/EtaProjection.lean` and its Lean/raw Template exports reproduce this case;
the importer suite also checks malformed projection metadata remains rejected.

## Experimental mutual-block importer

The normal streaming importer is unchanged. A separate experimental entry point
accepts ordinary multi-family Lean blocks, emits a native Template mutual block,
and submits the entire output (including recursors) to the same public kernel
checker:

```sh
opam exec --switch=rocq-dev -- make -C export -f Makefile.rocq -j4 theories/LeanMutualTranslate.vo
opam exec --switch=rocq-dev -- make -C safechecker -f Makefile.safechecker -j4 theories/TemplateMutualImport.vo theories/GuardChecker/TemplateDirectUnguardedGuard.vo
opam exec --switch=rocq-dev -- make -C pipeline mutual_checker.exe
pipeline/mutual_checker.exe input.ndjson checked.ndjson
python3 tools/lean-template-import/tests/test_mutual_import.py \
  pipeline/mutual_checker.exe pipeline/checker.exe
```

Generate the component Makefiles with the usual local setup first. The existing
concrete executable guard is used, with its unchanged limitations on termination
certification. `TemplateMutualImport.run_mutual_import_sound` proves acceptance
soundness under the existing kernel certificate. It does not prove the mutual
translation preserves Lean source semantics, a Lean round trip, or definedness.
The auxiliary command explicitly labels that scope. Its output can be replayed
by the regular checker as raw Template input.

`LeanMutualTranslate.v` resolves each member and its constructors, validates the
complete member/constructor/recursor inventories, and translates references to a
shared block name with their actual member indices. Common parameter and universe
layouts are checked. Recursors are emitted as native mutual fixpoints with
all motives/minors and the rules belonging to each major-premise family;
temporary recursor signatures are never emitted as axioms. The old importer's
internal `idecl` lookup now respects a nonzero member index; the index-zero path
and existing importer proofs are preserved. Multi-family blocks themselves
remain refused by the normal reader.

`export/theories/LeanMutualTranslateRun.v` proves the source-expression part of
this interface. A completed `CTranslate` call agrees with a pure interpretation
that resolves grouped references to their common block and actual member index;
without groups, successful results agree with the original source translation.
The pure evaluator/inference/annotation subsystem simulates the ordinary call
graph, giving the existing annotation relation when the global namespace
invariant holds. This also proves source-form preservation automatically.

The same module gives compositional weakest-precondition contracts for actual
arity, constructor, and native-block generation. They retain source type
translation and annotation witnesses, parameter renaming, telescope structure,
constructor/result indices, family order and emitted block headers. The
`run_mutual_import_source_trace` theorem connects accepted inputs to the parsed
and resolved source and to the actual `CImport` graph. Four Rocq regressions check
nonzero family/constructor references, ordinary references, and references under
a binder and application.

The source proof tracks each uniquely selected exported recursor rule,
its field count, translated right-hand side and branch argument order, and the
major-premise metadata used by `nested_rec_body`.

`LeanMutualNativeFix.v` simultaneously binds all recursor references into a
native mutual `tFix` block. Its substitution theorem covers every Template term
form, including predicates, branches, arrays and nested recursive definitions.
`native_mutual_unfold_source` proves the general unfolding equation: the source
body is recovered with references expanded to the corresponding recursive
values under the correct number of binders. Reference-index and value lemmas
identify those values when group keys are distinct. In `TemplateMutualImport.v`,
`mutual_native_unfold_source` proves the same equation for the actual checker
operation `TemplateConversion.template_unfold`. No normalization or accessibility
hypothesis is needed for these syntactic equations.

Explicit mutual-source recursors use this native representation. The alternative
ordered closure and its finite-construction totality/adequate-bound independence
proofs remain in `LeanMutualClosure.v`. The ordinary nested path uses that ordered
closure for groups spanning separately declared inductive containers, as described
below; the ordinary singleton importer is unchanged.
`MutualRecursorEquations.lean` includes the auxiliary-cycle counterexample found
during the earlier closure proof, and its two open `rfl` equations must pass the
checker and raw-output replay. Formal controls also check reverse member-index
ordering and substitution beneath a local binder.

`mutual_build_recursors_native_source` connects the real recursor builder to
its source-rule contracts and an ordered emission trace. The trace records the
annotation graph, annotation-preservation result, inferred sort and exact pushed
constant for every member. `mutual_native_emission_declarations` proves that the
emitted declaration suffix contains precisely these constants, each with a body
and its original recursor type and universe declaration. This establishes the
recursor-emission phase; it does not assume a global declaration invariant.

`LeanMutualAnnotation` proves that erasure of recomputed annotation metadata is
compatible with lifting and substitution for all Template term forms. It then
transfers the native unfolding equation to an annotated block.
`mutual_annotated_runtime_unfold` uses the actual annotation-call graph and the
checker's `template_unfold`, rather than assuming an equation for its output.
`mutual_native_group_emission_equations` combines this with the emission trace:
each emitted member's annotated body unfolds to its source expansion modulo
recomputed metadata.

These annotation theorems explicitly require the source definition types and
bodies to satisfy `rshb`. Simultaneous binding preserves that predicate. The
condition excludes raw projection placeholders; those need the stronger `ann`
correspondence and are not covered by the erasure-only theorem. The formal
binder regression changes relevance and checks unfolding beneath the binder;
it is a syntax control, while the Lean fixtures check typed open equations.

`LeanMutualNamespace` proves the namespace component by functional induction
over every actual mutual-translator call. Translation, ensure/import traversal,
ordinary and grouped declarations, temporary signatures, parameter certificates,
and both recursor builders preserve `genv_ok`. The premise is a computable naming
condition on the resolved source: an inductive cannot be named `Quot`; quotient
primitives remain allowed. This is the existing ordinary source-name restriction,
not an assumption that generated environments are correctly named.
`mutual_import_namespace` applies it to completed imports, and
`run_mutual_import_namespaced_source` connects it to accepted public executions.
`mutual_namespaced_annotation` now derives the namespace premise of source
annotation correspondence from the actual translation graph. The naming check is
a proof-side condition here; normal import and checker behavior are unchanged.

`LeanMutualOrigins` establishes import-wide provenance by functional induction
across the actual mutual translator. Its invariant covers every lookup in
`st_globals`, including temporary arities and recursor signatures, and every
record in `st_decls`. A generated declaration must be a specialization of an
owned source declaration of the same kind, a constructor-parameter certificate
of an owned constructor, a recursor of an owned family, or a quotient certificate
of an owned primitive. Registry permissions come from actual resolution, not a
caller-supplied origin certificate, naming test, or output assumption.
`mutual_import_source_origins` applies this to every completed successful import.
`run_mutual_import_source_origins` transports it through the kernel's term view
to accepted checked output; in particular, every emitted inductive block has a
resolved source-inductive owner. Formal controls reject interpreting a source
constant or quotient primitive as an inductive owner.

This closes the key-and-kind provenance component, not the full state invariant:
the relation deliberately leaves declaration payloads unconstrained. In
particular it does not yet equate global universe arities, constructor member
metadata, translated constant bodies, or certificate contents with the source.
Those value/reference facts, preservation under later global updates, and
source-expanded readability are still needed for general source-file equality.

The ordinary nested-recursor path now uses the proved ordered closure.
Explicit mutual-source blocks retain their proved native simultaneous binding.
The previous auxiliary Bekić closure fails on a rose-tree container nested inside another inductive: its
Rose/List auxiliary cycle made Lean's open `rfl` equation fail at
`roseNodeEquation`. `NestedRecursorEquations.lean` records both the Rose-node
and List-cons computation equations; the standard streaming importer and the
experimental mutual entry point both check the export. This fixes the legacy
path rather than masking its failed equations. The retained alternative for
explicit blocks shares the ordered-closure definition and construction proofs. Nested recursors span separately declared container families; the
kernel forbids putting those families in one native fixpoint block.
The indexed inventory reader still targets explicit mutual-source layouts;
reading older nested auxiliary metadata is a separate outstanding obligation.

`LeanMutualResolve` proves the source ownership of the group registry for the
actual resolver. Resolving member metadata preserves existing declarations;
resolving a block prepends exactly its returned members; every ordinary line
preserves the earlier declaration inventory. Induction over the entire input
then establishes that every registered family and successful indexed group
lookup belongs to the resolved input. With the same source-name uniqueness
premise as the ordinary proof, an indexed lookup identifies the exact source
record, not just a similarly named family. Registry namespace facts follow from
the resolved source naming check, without a separate registry-naming premise.

Registry ownership is occurrence-sensitive: each registered family occurrence
occupies a distinct occurrence of the resolved declaration inventory.
`mutual_resolved_group_disjoint` derives disjoint group ownership under the
ordinary source-name uniqueness condition, and
`mutual_resolved_group_member_lookup` proves every member resolves back to its
own complete group. `mutual_source_names_unique` is a source-only computable
check supplying that condition. `run_mutual_import_coherent_trace` exposes this
address-consistency invariant for accepted imports; it does not supply the
remaining generated-global lookup invariant.

Mutual source recursion metadata is checked as well. Members must agree on
Lean's `isRec`, and the constructor fields must exhibit the declared recursion
status. Native mutual fixpoints require PCUIC `Finite` even for a nonrecursive
source group, so the reader recovers source recursion from actual group-field
occurrences rather than equating it with PCUIC finiteness. The actual builder's
source contract records this check, and
`mutual_resolved_emitted_recursion_readback` proves the recovered flag agrees
with each resolved source member. `MutualNonrecursive` exercises two enum
families; adversarial controls reject inconsistent and consistently falsified
recursion metadata. This repairs source fidelity without changing PCUIC rules.

`run_mutual_import_owned_source` connects this ownership to the actual accepted
parse/resolve/import/check trace. These results do not classify every emitted
constant, temporary signature or parameter certificate.

`LeanMutualBack` adds a separate indexed reverse reader. Family and constructor
references use the actual block member, with their source names recovered from
stored metadata justified by the local builder contracts. It reads every member
of a native block, validates existing constructor-parameter certificates, and
recovers a native recursor's multiple motives/minors and source rule heads.
Recursor types, like constructor types and rule bodies, are read after
`norm_term`: the checked generated `EvalExpr.below` types contain eta-expanded
inductive heads that otherwise differ from the canonical source types.
`mutual_back_rec_type_normalized` records the precise type-reading contract.
The optional second argument to `mutual_readback.exe` supplies the original
source export. This diagnostic compares every original native-group recursor
with `canon_rec_at`, including its type, universe parameters, rules and counts.
The runtime suite performs that comparison as well as inventory reading and
kernel replay, and rejects a deliberately changed source rule. This executable
comparison is not a proof of general source-file equality.

The whole recursive context is restored simultaneously, in reverse de Bruijn
order, including calls beneath binders. The reader checks the selected member,
recursor name/type/structural argument, unique named recursive definitions,
parameter/index/binder counts, branch fields, and universe metadata.

The new proofs establish indexed reference inverses, constructor-name
correspondence, ordered block inventory, metadata-erasure invariance, and
compatibility of source-reference restoration with native binding and actual
annotation preservation. `mutual_annotated_native_read` still requires the
source-expanded body to be readable in the corresponding environment; it does
not derive the missing global reference invariant.

`LeanMutualReadbackTerm.v` now proves the core-expression inverse from
explicit reference metadata: source universe arities, selected mutual-family
names, constructor names, and presence of referenced keys. The proof handles
binders, applications, lets, sorts, constants and bounded natural chains;
`mutual_read_annotated_execution` connects it directly to actual translation
and annotation graphs. The grouped reference facts follow from a local
`mutual_family_source` contract and lookup of its emitted block via
`mutual_family_reference_metadata`. These facts are not yet derived for the
complete final import state: payload preservation under subsequent updates,
constant/family and specialized-reference availability, and
parameter-certificate/read-back composition remain open. Original mask-zero
recursor completion and availability are proved below. The concrete two-member regression discharges the metadata hypotheses
for every core expression in its syntax model, including a nonzero-member
constructor under a binder and a changed relevance annotation. This syntax
model is not claimed to be a well-formed environment.

`LeanMutualMetadata.v` proves a reference-metadata frame for later updates.
It permits temporary arities to acquire constructors while preserving universe
telescopes, indexed family names and every previously readable constructor name.
It proves reflexivity/composition, preservation by fresh insertion and compatible
overwrite, and preservation of successful indexed term reading, including the
supported projection/case forms. The actual source arity contract now records
its empty constructor inventory; completing those arities with constructor fields
therefore supplies the metadata relation from builder evidence. The actual
`mutual_build_inductive_metadata` contract derives source-related arity and
finished-body inventories with this relation from the real builder. Controls exercise
staging/completion, later insertion, and failures for changed universes, renamed
families or removed constructors. The relation describes reference observations;
whole declaration-body semantics and deriving compatibility for every actual
import update remain separate obligations.

`TemplateMutualMetadata.v` proves that the public kernel view preserves this
reference metadata for every declaration and its complete indexed environment.
The environment-map proof accounts for overwritten keys and does not require a
separate uniqueness premise. `run_mutual_import_reference_frame` derives a raw
to checked metadata frame from actual accepted experimental import execution;
every term already readable using the raw reference environment remains readable
with the same result using the checked reference environment. No output-metadata
certificate is assumed. This preserves the environment used to read a term; it
does not identify that term with an elaborated declaration body. Formal controls
cover nonzero-member families and constructors beneath a binder after the kernel
view. The remaining import-call invariant must still establish the required
source metadata and compatible updates before this final checking phase.

`LeanMutualRecursorMetadata.v` derives the native recursor universe header
from the actual signature and emission passes. The signature guard establishes
each recursor's own universe-list length; it is not inferred from the associated
inductive family's universe count. The temporary signature lookup records that
header, type, and absent body. Successful native building emits an ordered
inventory of constants with real bodies and the corresponding universe arities,
including the specialization mask's removed universes. This inventory is derived
from execution contracts, without a supplied output-header certificate. With
distinct emitted keys, every inventory member has the required reference arity
in the output environment, independently of older entries. Metadata controls
cover an extra motive universe, a nonzero mask, and signature mismatch refusal.
`LeanMutualRecursorFrame.v` strengthens lookup to the actual post-emission
`st_globals` map, including overwrites of temporary signatures and arbitrary
older entries. The proof derives the complete map update from the native
emission trace and preserves reference arities through later compatible metadata
frames. `LeanMutualRecursorReferences.v` derives the required key uniqueness from
the source-only name check: registry occurrences embed in the resolved source,
so each registered group's full recursor inventory has distinct specialization
keys. `mutual_registered_recursors_reference_ready` therefore establishes all
of that native builder's source recursor reference arities without a supplied
output-key uniqueness or output-header certificate. Formal controls cover an old
signature overwritten by emission, preservation through a later distinct record,
and the necessity of preventing duplicate emitted keys.

`LeanMutualRecursorEnsure.v` connects these facts to the actual grouped
recursor `ensure` dispatch and completed partial executions. A fresh call derives
all group reference arities from source-only checks. Requested-header contracts
also handle partially installed busy groups: they require correctness of headers
that are present, and availability of headers whose keys are marked done, rather
than assuming the entire group is installed. Actual source-symbol and registry
ownership derive that the requested recursor belongs to the group. Formal
controls distinguish a usable first signature from a missing later signature and
show that a done bit alone need not accompany a valid header. The completed-record
invariant for reachable done flags is proved below.
The stronger live-global-map invariant for partially installed busy signatures
remains separate.

`LeanMutualDone.v` now proves the semantic done-cache invariant by functional
induction over the actual translator, covering ordinary, ordered nested and
native mutual recursor production, recursive translation, group bookkeeping,
quotients, and import traversal. A watched resolved-source recursor marked done
has an emitted constant with a real body and the correct specialization-aware
universe header. Source-name uniqueness supplies the permissions that separate
recursor names from declarations and constructor aliases; no cache-validity,
output-header, or output-record certificate is supplied. The invariant also
holds before every call reached by a finite operational prefix starting at
`st_init`, including calls that have not returned. Continuation prefixes require
actual response graphs. The usual source universe-mask bound recovers the
original recursor's universe arity; the masked invariant itself holds for all
masks.

`run_mutual_import_done_cache` exposes these witnesses from accepted execution,
and `mutual_done_cache_accepted_references` transports final done-record headers
to the accepted checked environment. The synthetic idle cache that previously
showed visitation alone was insufficient is now proved unreachable from the
initial state under the source-only naming condition. This closes the
emitted-record done invariant, not source-file equality: proving every required
source reference is completed/available, relating all declaration bodies and
parameter certificates, and composing the full source round trip remain open.
It also does not equate an arbitrary temporary global lookup with the completed
emitted record.

`LeanMutualRecursorAvailability.v` connects the invariant to successful idle
recursor requests. Source-name uniqueness identifies the actual symbol as the
owned source recursor; a cached return uses the proved reachable record, while
a fresh return uses the appropriate ordinary, ordered-nested or native producer.
`mutual_reachable_recursor_accepted_reference` then proves its arity in any later
accepted output. These theorems take operational-prefix, idle-state and actual
execution evidence, not a cached-validity or output-header premise. Composing
those witnesses for every required source reference remains part of the final
import/read-back theorem.

`LeanMutualStateGrowth.v` proves an unconditional state-effect invariant by
functional induction over every actual translator operation. Successful
translation, ensure and import preserve all existing global keys and the exact
emitted declaration list as a suffix, including payloads. Global-map payloads
can still be overwritten; a control explicitly distinguishes key growth from
header identity. The generic preservation engine is instantiated with proved
closures of these two properties, with no source naming/admissibility premise.

`TemplateMutualRecursorPersistence.v` uses that immutable declaration history to
avoid a separate compatible-overwrite premise for completed records. Final
acceptance supplies key uniqueness directly from executable freshness checks;
this argument needs no kernel normalization or guard-correctness certificate.
Every completed inventory then has a reference-metadata frame into the final
checked environment, and all successful term reads against that inventory
survive later translator calls and kernel elaboration. The actual native
recursor builder establishes a future-reference postcondition: its emitted
recursor headers have their source arities in every accepted continuation, from
its signature and emission guards. The actual native inductive builder also
establishes all members' universe arities, indexed family names and indexed
constructor names in every accepted continuation. Both future-reference models
are preserved through arbitrary later successful translation. No caller supplies
output headers, source-key uniqueness or a metadata-preservation proof for the
continuation. This applies
to completed declarations; it does not establish correctness of arbitrary
temporary signatures or cached flags. Duplicate emitted keys are incompatible
with final acceptance, and a retained completed record's raw payload cannot be
replaced by a second emitted record of the same key.

`LeanMutualRecursorCompletion.v` now proves the producer side of cache
validity for native groups. Its contract retains the exact final busy-key
removal and done-key insertion after the actual emission trace. Emission itself
changes neither flag set; the final done set is exactly the pre-emission set
plus the group's source recursor keys. Each marked group member has a real
emitted body and its specialization-aware source universe header, derived from
the existing signature guards. The fresh grouped `ensure` contract and its
actual-call-graph corollary derive the requested completed record from source
resolution and name checks. `mutual_fresh_ensure_accepted_reference` transports
that record into any accepted continuation, with no supplied output-header or
completed-record certificate. Formal controls keep prior flags, exclude foreign
new keys and distinguish a bare cached flag from completed emission. The
import-wide `LeanMutualDone` theorem above now connects reachable done flags
to their retained completed records.

`LeanNestedRecursorCompletion.v` extends the producer proof to ordinary
single-family recursors and ordered nested-container recursor groups. It
extracts the actual pushed records and their own universe arities from the
signature and emission guards, including the plain-constraint adjustment.
`mutual_fresh_recursor_completion` and its execution corollary cover every
fresh recursor dispatch branch. The public
`mutual_fresh_recursor_accepted_reference` preserves that source arity in a
later accepted output, using the exact emitted history; no group-selection,
output-record or header certificate is supplied by the caller. These producer contracts
require a fresh call (both done and busy are false); the separate execution
induction in `LeanMutualDone` handles cached returns. Source-file equality
remains open.

`LeanMutualImportRequests.v` proves request coverage for actual import graphs
and completed executions: every original declaration and every exported recursor
receives a successful mask-zero `ensure` call. Each witness retains the actual
call graph and exact declaration-suffix growth from its returned state to the
final state. `run_mutual_import_source_requests` obtains these witnesses directly
from accepted public executions, with no caller-supplied visitation certificate.
The proof includes state-threaded recursor traversal and later-call frames.
Coverage alone is not completion: a synthetic cached-state control records a
successful request while its emitted list remains empty. This is not a reachable
initial-import counterexample: `LeanMutualDone` now rules out reaching that
empty done cache under the source naming condition. The original mask-zero
recursor and constant coverage/completion compositions are proved below; family
references and nonzero specializations still require their own completion
and metadata arguments.

`LeanMutualSourceRecursors.v` closes that composition for every original source
recursor. Its proof follows the actual declaration and recursor folds while
propagating the reachable done invariant, idle states, and exact emitted history.
Cached calls obtain their existing record from the invariant; fresh calls obtain
one from the producer contracts. Later calls preserve the completed record.
`run_mutual_import_completed_source_recursors` derives the complete inventory
from accepted execution and the source-only name-uniqueness check. The caller
supplies no request/prefix/idle/done/cache or output-record witness.

`run_mutual_import_source_recursor_references` then establishes every original
recursor's own universe arity in the accepted checked environment, including its
extra motive universes. `run_mutual_import_source_recursor_bodies` additionally
proves its actual lookup has a defined constant body: neither temporary bodyless
signatures nor axioms suffice. These are mask-zero reference-availability and
body-existence results. They do not identify those bodies with the full source
recursor computation, cover every referenced nonzero specialization or family/constructor reference,
or prove parameter-certificate/source-file equality.

`LeanMutualConstantDone.v` and `LeanMutualSourceConstants.v` establish the
analogous result for every original source constant. The reachable-cache
invariant tracks both its own universe count and whether the source provides a
body: a definition cannot be justified by a bodyless signature, and an axiom
cannot acquire a body through a cached return. Source-name uniqueness separates
these keys from family, constructor, recursor and quotient bookkeeping. The
actual import traversal derives the records without request, cache, done-flag
or output-header premises.

`run_mutual_import_completed_source_constants` exposes that inventory;
`run_mutual_import_source_constant_references` proves the actual checked lookup,
correct universe arity and exactly the source's body presence. Public kernel
viewing preserves both `Some` and `None`. Metadata controls reject wrong body
presence and stale universe counts. These results concern original mask-zero
constants, not equality of source and target type/body expressions or axiom
admissibility.

`LeanMutualFamilyMetadata.v`, `LeanMutualFamilyDone.v` and
`LeanMutualSourceFamilies.v` now retain completed source family records, with
ordered inventories of all source constructors. The actual ordinary singleton
and native mutual producers establish the inventory; temporary arities with
empty constructor lists cannot satisfy it. The invariant handles arbitrary
universe masks, including Eq's constraint-stripping branch, and source naming
and resolver ownership derive its permissions internally.

`run_mutual_import_completed_source_families` derives a record for every
original source family from accepted import traversal, including members of
explicit and nested-generated mutual groups.
`run_mutual_import_source_family_references` transports these records into the
checked environment at `family_reference_target groups source mask`: the exact
first-owner block key and source member index selected by reference translation,
or the family's own key and index zero for an ordinary singleton. Source-only
name uniqueness and actual resolution derive this placement; it is retained
in the cache rather than supplied as an output certificate. Each original
mask-zero family has the source universe count, canonical family name and every
canonical constructor name at that precise address. The same address is used
by the completed-specialization theorem at arbitrary masks.

`LeanMutualExecutionTrace.v` records every actual callback and its response,
including calls below recursive descent. `LeanMutualTraceFlow.v` follows these
observations through the complete translator: keys busy or done at an
intermediate callback's input or successful output remain busy or done at the
completed import's output. Scoped removal is paired with done marking.
Final idleness therefore discharges intermediate busy references, rather than
requiring an inactivity or final-done premise from the caller.

`source_family_reachable_import_completed` and
`source_constructor_reachable_import_completed` derive final inventories for
actual reachable family and constructor ensures at arbitrary masks. Whole-block
cache records retain every member's exact metadata, so completion of a first
owner also justifies a request for a different mutual member.
`LeanMutualConstructorDone.v` separately validates constructor aliases, including
cached aliases that return before a family ensure is issued. Source naming and
resolution derive all permissions internally. Temporary empty-constructor
arities cannot satisfy either cache.

`LeanMutualSpecializations.v` extends completed-import settlement to constants
and recursors, including cached, busy and fresh requests.
`LeanMutualReferenceAvailability.v` connects successful operational `XConst`
translation to its actual ensure callback and derives mask bounds from the
validated source universe instance. It covers ordinary, grouped and cached
reference paths; no caller supplies a mask bound or output metadata witness.

The public `run_mutual_import_translated_family_references` theorem composes
these results with actual kernel acceptance. Every operational family or
constructor reference has the exact first-owner/member-index address selected
by translation, the source universe count, canonical family name, and full
ordered constructor-name inventory in the checked environment, including all
nonzero specializations produced by such references.
`run_mutual_import_translated_specialization_references` also supplies checked
constant availability with exact body presence, recursor universe arity,
and quotient primitive/certificate availability for every source reference.
These statements quantify actual reachable callbacks of the completed accepted
import, rather than requiring a caller-provided cache or declaration certificate.
There is no nonquotient side condition.

`LeanMutualQuotientMetadata.v` extracts both quotient records from the actual
producer. Mask zero has the exact fixed primitive type, no body and the expected
primitive tag. Supported nonzero masks have the fixed SProp implementation,
with plain annotated type/body and the same relevance erasures as the schema.
The source signature certificate retains the operational translation/annotation
of the exported type, the exact primitive reference as its body, the generated
universe context and no primitive tag. This source relation records the actual
annotation state; it does not assume its global typing invariant.

`LeanMutualQuotientDone.v` retains both records when the quotient key is marked
done, and `LeanMutualSourceQuotients.v` derives its permissions from source
uniqueness and resolution. Completed-trace settlement covers cached and busy
quotient requests just as for other constants.
`run_mutual_import_translated_quotient_semantics` derives the generated mask,
final primitive/certificate records, and successful normalized raw primitive
readback from accepted execution. It also transports checked lookups, universe
headers, primitive tags, exact body presence, and the certificate's primitive
reference. `run_mutual_import_source_quotient_semantics` covers every original
mask-zero quotient, including declarations never referenced by an expression.

`TemplateMutualPayload.v` transports the fixed primitive reader to the checked
environment. `run_mutual_import_source_quotient_readback` covers every original
quotient and `run_mutual_import_translated_quotient_readback` covers actual
references at all generated masks. The checked certificate's type has the
normal form of the operational source translation/annotation, and its body
remains the exact primitive reference.

More generally, `run_mutual_import_payload_normal_form` proves that accepted
mutual imports preserve all declaration payloads under the existing round-trip
normal form after naming each inductive block's internal references. Its
constant projection gives actual checked lookups with the same normalized
types and bodies for all constants, including recursors and certificates.
This reuses `kernel_view_named_norm` and `kv_constant_norm`: no caller supplies
payload equality, a typing invariant or a normalization premise. The normal
form strips casts and contracts syntactic head expansions; it does not evaluate
SProp proofs. Literal raw and checked syntax can differ. Correspondence with
the original source expressions, rather than just the producer's raw payload,
remains part of the general source round-trip work.

`TemplateMutualExpression.v` connects checked reference metadata to structural
expression readback. `run_mutual_import_expression_readback` proves the inverse
for actual reachable translations of variables, sorts, references, applications,
lambdas, products and lets, and for their successful annotations. The source
fragment is explicit in `mutual_reference_expr`. Its metadata oracle is derived
internally from the accepted import, including references at generated nonzero
masks; callers supply no global reference inventory or annotation typing premise.
This result reads the produced syntax. Lifting it through head contraction and
assembling stored declaration/certificate payloads into complete source-file
equality remain open.

Natural-literal synthesis is a separate route from source `XConst` references;
it is not covered by this expression lemma. Projections and strings are also
outside its stated source fragment.

Proof controls reject temporary arities, stale universe headers, wrong member
indices, a second member stored under its own key, and constructor aliases
marked done without an emitted record. Positive nonzero-mask controls cover
exact member addresses and cached aliases retaining completed inventories.
Quotient controls reject missing implementation bodies, unsupported masks,
and done entries that lack their source signature certificate.
The runtime importer and checker are unchanged.

The completed-reference availability and specialization steps are finished for
families, constructors, constants, recursors and quotients. They precede equality
of source and target types, bodies, parameter certificates and complete source
files.

`LeanMutualBusy.v` proves that every successful translation, ensure and import
call returns with a subset of its input busy flags. Its functional induction
covers ordinary, native mutual and ordered nested construction, including the
scoped addition and removal of group flags. A complete import from `st_init`
therefore has no busy flags left. The stronger source-request coverage proof
retains empty busy sets at both ends of each top-level original declaration and
recursor request; `run_mutual_import_idle_source_requests` derives that fact from
accepted public execution without a naming or cache-validity premise. These
requests cannot take a busy shortcut. They can still take a done-cache shortcut:
a synthetic idle cached state with no emitted declarations demonstrates why the
done-record reachability requires the separate `LeanMutualDone` proof. Another control
checks that clearing an inner group preserves a distinct outer busy key.

The remaining import-wide obligations concern correspondence with the original
source types, bodies and parameter certificates, temporary-signature payload
semantics, and complete source-file equality. No importer algorithm, acceptance
policy or kernel assumption is changed by these proofs.

The term reader retains the existing member-zero projection restriction. Formal
fixtures are syntax controls, not well-formed-environment claims.

For checked raw output, the optional diagnostic is:

```sh
make -C pipeline mutual_checker.exe mutual_readback.exe
python3 tools/lean-template-import/tests/test_mutual_import.py \
  pipeline/mutual_checker.exe pipeline/checker.exe pipeline/mutual_readback.exe
```

`mutual_readback.exe` reports native block/recursor inventory readability. The
three positive mutual fixtures, including CSLib's generated below and the
three-family cyclic equations, pass it after ordinary kernel checking and
raw-output replay. Successful inventory reading is **not** a source-file equality
check or a Lean round-trip certificate. The normal reader and its public
round-trip theorem are unchanged.

These results do not complete the source round-trip proof. The remaining state
invariant must connect every emitted declaration and temporary signature to its
source group, including parameter-conversion certificates. The generic native
unfolding equation must be connected to annotated source constructor rules and
full source computation. Existing singleton read-back certificates must also be
extended to multiple bodies and motives. Local contracts and execution traces
do not assert these missing global or read-back properties.

The experimental route accepts the two CSLib-generated
`Cslib.Mech.FunCallEval.EvalExpr.below` families at revision
`990e65a685bed413f43b139db900a36ad5322a10`, Lean 4.34.0. `MutualBelow.ndjson`
is that standard exporter dependency closure. `MutualInductives.lean` and its
export test polymorphic shared parameters, two/three-member recursive blocks,
constructors and all generated recursors. The suite rechecks emitted environments
with the normal checker and rejects malformed inventories, indices, rule/field
counts and unsafe inputs. Nested source mutual blocks and unsupported
parameter/universe layouts are still refused. Projection forms unsupported by
the singleton helper, including projections of nonzero family indices, remain
unsupported. This is not general Lean mutual support or a replacement for the
streaming reader.

## Sparse-case performance reproduction

`tests/SparseMatcherProbe.lean` reduces the CSLib process timeout to a
seven-constructor datatype and a Boolean classifier. Its standard Lean 4.34.0
export is checked in beside it. This input imports successfully and its datatype
passes positivity. Checking the generated `ActionProbe.isInternal._sparseCasesOn_1`
constant is slow: a proof-argument type comparison evaluates the closed expression
`1 &&& (97 >>> 1) == 1`. The largest literal in this export is 97. `SparseBitTest.lean` and its
export isolate exactly this Boolean constraint as a theorem proved by `rfl`, without
any sparse matcher or CSLib dependency. That export also remains incomplete at a
20-second limit: the bottleneck includes arithmetic conversion itself, not only
inference of generated matcher syntax. Run the benchmark with its `.ndjson`
path explicitly to reproduce that narrower test.

Run this separately from the functional importer regressions:

```sh
python3 tools/lean-template-import/tests/bench_sparse_cases.py \
  pipeline/checker.exe --timeout 30
```

The runner writes JSON with executable/input hashes, timing, output, and one of
accepted, rejected, import_refused, incomplete, or error. It exits nonzero unless
every input was accepted. In particular, a timeout is recorded as incomplete;
it is not a positivity or typing rejection. Additional export paths can follow
the executable to compare the original CSLib closures with the reproduction.

Lean provides an export workaround: put
`set_option backward.match.sparseCases false in` immediately before the affected
definition. `SparseMatcherExpanded.lean` uses ordinary case analysis and proves
in Lean, by cases and reflexivity, that its classifier agrees with the sparse
one. Only the expanded classifier is exported; its fixture is part of the normal
importer regression suite and is accepted by the unchanged checker.

`tests/cslib-no-sparse.patch` applies this setting locally to `Act.isInternal` and
`Sequent.allQuest` at CSLib revision
`990e65a685bed413f43b139db900a36ad5322a10`, using Lean 4.34.0. Rebuild the source
library and re-export the declarations after applying it. Do not disable the
setting globally: that changes other generated equation theorems, and the
pinned library's MLL development failed to elaborate in that experiment.
The local two-definition patch builds the complete pinned CSLib successfully
(3233 Lake jobs). Re-exporting the three timed-out closures after that build gives
these public-checker results at `593871d3d`:

| Re-exported family | Verdict | Seconds |
| --- | --- | ---: |
| `Cslib.Logic.CLL.Proof` | ACCEPT | 7.44 |
| `Cslib.StatefulProcesses.Cfg.Tr` | ACCEPT | 1.28 |
| `Cslib.StatefulProcesses.Network.Tr` | ACCEPT | 0.63 |

These measurements use rebuilt exports, not the original sparse-helper files.
The original-file evaluator performance remains open.

At `593871d3d`, declaration-level profiling of the three survey timeouts reached
these helpers after accepting all preceding declarations:

| Export | Slow helper | Accepted preceding declarations |
| --- | --- | ---: |
| `Cslib.Logic.CLL.Proof` | `Cslib.Logic.CLL.Sequent.allQuest._sparseCasesOn_1` | 596 |
| `Cslib.StatefulProcesses.Cfg.Tr` | `Cslib.StatefulProcesses.Act.isInternal._sparseCasesOn_1` | 440 |
| `Cslib.StatefulProcesses.Network.Tr` | same `Act.isInternal` helper | 430 |

The CLL helper stalls during declared-type inference; the process helper stalls
during body inference. Evaluation samples show beta substitution and reduction
of the generated natural-number bit tests. Isolated caching, substitution
sharing, early-comparison shortcuts, and eager-value experiments have not yet
resolved the reproduction; they are not production changes.

The separate `lazy-vm-conversion` branch offers sharing engines, but its current
certificates add `sn_resources` and `guard_resources` premises. Integrating that
engine requires an explicit contract decision; it is not an interchangeable
optimization under the existing assumptions.

The generated mutual `EvalExpr.below` refusal can now be handled by the separate
experimental importer above. The normal reader still represents one family per
`XDInd`; its original refusal and the baseline survey results remain unchanged.
The original nested `EvalExpr` family was already accepted.

## Build and run

The importer is part of the extracted pipeline, `pipeline/checker.exe`: the
Lean reader (`export/theories/LeanFormat.v`) and the translation
(`export/theories/LeanQuotient.v`, `LeanTranslate.v`) are Rocq code,
extracted together with the checker.  It replaces the OCaml importer that
used to live here (`lean_export.ml`, `direct_template.ml`, `template_util.ml`,
`quotient_template.ml`, `main.ml`, with `yojson`; see "The old OCaml
importer" below).  Build the theories first (`make` at the top level), then:

```sh
bash tools/lean-template-import/build.sh          # make -C pipeline checker.exe
bash tools/lean-template-import/run.sh export.ndjson
METALEAN_BISECT=1 bash tools/lean-template-import/run.sh export.ndjson
pipeline/checker.exe [--sprop|--prop] [--rocq|--lean] [--bisect] [--explain] [--back FILE] [--reprint] INPUT [OUTPUT]
```

`ROCQ4ALL_SWITCH` selects an opam switch for the build, `ROCQ4ALL_CHECKER`
another executable for `run.sh`.  The checker reads both dialects of the
lean4export 3.1 NDJSON format and detects which one from the meta line: a
Lean export, or the `rocq4all` dialect that the checker itself prints
(`export/FORMAT.md`).  `--lean` or `--rocq` insists on one; a file of the
other dialect is then `DECLINED`.  `--sprop` (the default) checks with
SProp and no Prop, which is what Lean exports need (Lean `Prop` is SProp);
`--prop` checks with Prop and no SProp.  On acceptance the checked
environment is written to OUTPUT, if given, in the `rocq4all` dialect; it
can be checked again (`--rocq`) and prints to the same bytes.
`--reprint` prints INPUT back in its own dialect without checking it
(lean4export's files come back byte for byte).  `--bisect` reports, after
a rejection by the checker, the first declaration whose prefix is rejected.
The verdict is the checker's, in both dialects.  That the checked
environment, read back, is the input up to the normal form ("What is
proven") is proved for an admissible input: for a Lean export, constants,
inductive types with their recursors and quotients, projections in
constants only, which every Lean export of the tests is except the
fixtures that witness the exclusions (`export/FORMAT.md` section 15).  After `ACCEPT` the shell reports on stderr whether a Lean
export is admissible, and whether a `rocq4all` file is plain or
admissible.  `--explain`, after `ACCEPT` of a Lean export, compares the
read-back with the normal form of the input and reports that they agree
(`agrees:`) or the first declaration that differs (also a declaration
that does not read back, or an input without a normal form); it is
diagnostics and does not change the verdict.  `--back FILE` writes, after
`ACCEPT`, the back-translation to FILE, in the dialect of the input: for a
Lean export a lean4export 3.1 file (lean4export's own reader parses it),
which the checker accepts again and whose own `--back` is the same file.

The executable uses compact byte-string slices backed by a private,
memory-mapped input snapshot (`pipeline/byte_string.ml`). The shell copies
INPUT in 64 KiB chunks into an unlinked temporary file, so it needs temporary
disk space equal to the input size. The snapshot keeps checking, read-back
validation and diagnostics consistent even if INPUT changes or OUTPUT names
the same file. It avoids both a whole-input OCaml string and a linked heap
node for every input byte. The extraction representation and file I/O remain
part of the trusted shell.

For Lean checking, `export/theories/LeanStream.v` fuses the existing JSON
parser, record decoder, reference validation and resolver, consuming records
without retaining the intermediate `list lline`. The parser's multiline-JSON
and whitespace behavior is preserved. A resolution rejection or refusal is
remembered while the remaining syntax/references are checked, so a later
parse error still takes precedence. `import_env_stream_spec` proves equality
with the original partial importer for every input; `Driver.streamed_main_equiv`
proves equality of the complete checker outcome. Kernel checking and
round-trip validation are unchanged.

Resolved expression DAGs, declaration environments and reference-ID sets still
consume memory. Read-back validation, `--reprint`, and diagnostics can still
construct parsed files; the change does not bound the memory needed by those
phases. `make -C pipeline test` includes compact-runtime tests and differential
checks against the retained original entry point, including errors after a
refusal, multiline JSON, and exact output/diagnostic equality.

CSLib memory regression (2026-10-27): the arena export of CSLib
`990e65a685bed413f43b139db900a36ad5322a10`, Lean 4.34.0, contains
2,422,584,798 bytes and 42,689,984 lines. Under the same 24 GiB address-space
limit, the original `468296f5c` executable aborted after 48 seconds with
23.2 GiB peak RSS. The compact incremental reader completed the scan in
6 minutes 41 seconds with 3.65 GiB peak RSS, returning `DECLINED` for nested
inductives. `Lean.Syntax` is the first unsupported nested inductive in the
export. This historical measurement predates nested-eliminator support; the
full CSLib export has not yet been revalidated with that support. The scan
continued after the refusal to preserve later parse-error precedence. Reproduce the resource limit with:

```sh
(ulimit -s unlimited; ulimit -v 25165824
 /usr/bin/time -v pipeline/checker.exe --lean cslib.ndjson)
```

Verdicts (stdout) and exit codes:

| exit | verdict | meaning |
|---|---|---|
| 0 | `ACCEPT` | the checker accepts the imported environment |
| 1 | `REJECT` | the checker rejects it, or the translation finds the export ill-formed (`rejected: ...` on stderr) |
| 2 | `DECLINED` | unsupported input (`declined: ...` on stderr: mutual inductive blocks, unsupported nested universe telescopes, string literals, ...), a file of the other dialect under `--rocq`/`--lean`, an unreadable file, an exhausted stack or memory |
| 2 | `PARSE ERROR` | the file parses in neither dialect |
| 3 | usage | a bad command line |

Only the word `ACCEPT` on stdout means that the file was accepted; scripts
must test for it rather than for exit code 0 alone.  `--reprint` exits 0
without checking anything.

The environment is checked by the nested kernel checker
(`run_template_nested_kernel_environment`), which needs every match to carry its
scrutinee's indices; the translation supplies them.  The guard checkers are
parameters of the checker. The executable uses `accept_all_guard` and
`direct_unguarded_template_guard`: it checks `wf_fixpoint`/`wf_cofixpoint`
restrictions but not termination or productivity (`pipeline/Driver.v`).
The checker and the translation have no step budget and run until they
finish.  A run that does not terminate gives no verdict; the test drivers wrap every run in a timeout
(`R4A_TIMEOUT` seconds, 300 by default) and count a timeout as a failure.
The translation recurses deeply (a `natVal` of 100000 is a chain of 100000
successors): `run.sh` and the test drivers raise the stack limit
(`ulimit -s unlimited`); at the default 8 MB such an input is `DECLINED`
("recursion stack exhausted").

The arena runner's `METALEAN_IMPORT=direct` path called the old executable;
point it at `run.sh` (same arguments, same exit codes).

## What is constructed

* Definitions and axioms retain their exported types; definitions retain their
  bodies, with binder relevance reconstructed from their types.
* Names preserve component boundaries and distinguish numeric components from
  strings. Sparse DAG identifiers are supported. The declaration of a Lean
  name `n` at the sort mask `m` (bit `i` set when the `i`-th universe
  parameter is specialized to SProp, see below) is named, in the output, with the label
  `render_name n @ m` (`render_name n` is the compact JSON array of the
  components, e.g. `["Nat","succ"]@0`) in the module `LeanDirect`, recursors
  in the module `LeanDirect.Rec` (`LeanQuotient.kn`, `kn_rec`), so that a
  recursor is recognisable by its name.
* Lean `Prop` maps to SProp. Universe-polymorphic declarations are checked at
  abstract positive universes; referenced SProp specializations are generated
  and checked separately. This is specialization of the imported environment,
  not a representation of Lean's sort polymorphism inside Rocq4All.
* A single inductive's parameters, indices, constructor fields, sorts,
  elimination permissions, and record projections are reconstructed. Constructor
  parameters take the shared parameter context's names and types; where Lean's
  types differ (convertibly, e.g. `id Type` for `Type`), a certificate in
  `LeanDirectCtorParams` makes the checker verify the conversion. Record
  projection types follow Rocq's convention: they live under the parameters
  and the record, with earlier fields as its projections.
* Recursors become Template eliminations, with a fixpoint for recursive
  families. Their exported computation rules supply branch bodies. The complete
  constructed definition must check at the exported recursor type. Recursors
  are definitions, never imported as axioms. Every match the importer builds
  (for recursors, projection fallbacks and quotients) carries its scrutinee's
  indices.
* Eta records use projections when interpreting their recursors; empty records
  need no projection. Indexed singleton propositions whose constructor indices
  permute their data fields can instantiate a branch directly from the indices.
  The checker verifies this definition at the original recursor type.
* Projections from ordinary proof structures become eliminations when primitive
  projections are unavailable. Lean's restriction on proof projections after a
  dependent data field is checked before that translation.
* Quotients are the kernel's quotient declarations (TO_REVIEW 1.10). Lean's
  `quotInfo` declarations `Quot`, `Quot.mk`, `Quot.lift` and `Quot.ind`, at
  the sort mask 0 (every universe parameter a `Type`), become constants
  without a body (`ConstantDecl`, `cst_body = None`) with `cst_quot = Some
  QuotType | QuotMk | QuotLift | QuotInd`, the universe parameters Lean
  declares (one, two for `Quot.lift`) without constraints, and the type
  `LeanQuotient.quot_prim_type`, the Template rendering of the kernel's
  schema `quot_type` (the checker compares the declared type syntactically
  with `trans (quot_type ...)`; `TemplateExportPipelineTests` checks that
  the rendering is that translation). Lean's `Prop` is `sSProp` in the
  schema, as everywhere in this importer (`--sprop`). The relevance is that
  of the schema's sort (`Relevant`, `Irrelevant` for `Quot.ind`). The
  environment's retroknowledge names them: `retro_quot := Some Quot`,
  `retro_quot_mk := Some Quot.mk` and `retro_eq := Some Eq` (the kernel
  names `LeanDirect.Quot@0`, `LeanDirect.Quot.mk@0`, `LeanDirect.Eq@0`),
  when these declarations are present; `Eq` at mask 0 is translated without
  the usual `type1 <= u` constraint, since the kernel's `quot_eq_shape`
  wants `Eq` at one level with no constraint. Each primitive's exported
  type is still checked against the canonical one through a certificate
  constant (`LeanDirectQuotSignatures`) whose type is the exported type and
  whose body is the primitive; the checker verifies it by conversion. The
  reductions of `Quot.lift` and `Quot.ind` on `Quot.mk` are the kernel's
  `cumul_quot_lift` and `cumul_quot_ind`.
* The specialisations of the primitives at a sort mask with the quotiented
  type in `SProp` (`Quot@1`, `Quot.mk@1`, `Quot.lift@1`, `Quot.lift@3`,
  `Quot.ind@1`) are definitions (`LeanQuotient.quot_sprop_def`): the
  quotient of a proposition is the proposition itself (`Quot α r := α`,
  `Quot.mk α r a := a`, `Quot.lift ... f h q := f q`, `Quot.ind ... mk q :=
  mk q`), which the kernel's proof irrelevance makes definitionally the
  quotient. `Quot.lift@2` (`α : Type`, `β : SProp`) is `Quot.ind@0` at the
  constant motive. Each specialisation also has its certificate.
* `Quot.sound` is an ordinary axiom: the quotients are the kernel's
  primitives, which have no representative projection, and the set model
  admits it (`setmodel/theories/ConsistencySpec.v`, `quot_sound_type`).

Only the environment checker can produce acceptance. Translation and relevance
discovery are unverified (Rocq code ported from the old OCaml importer, with no
theorem) and can refuse inputs; this is not a proved translation from Lean
typing. The kernel's ban on unfolding fixpoints over proofs is unchanged.

## What is proven

The format theorems (`export/theories`) are closed up to the axioms of Rocq's
primitive integers, floats and strings. The pipeline theorems rely on
exactly the axioms of the checker's `run_template_nested_kernel_environment_sound`:
these and `proof_irrelevance`. Like it, they take the guard checkers as
parameters and the checker's certificate as a hypothesis (checker flags
with the given `sprop`, the correctness of the PCUIC guard, the coincidence
of the Template guard with it (`TemplateGuardCoincide`, for fixpoints and cofixpoints), its fixpoint
obligation soundness (`TemplateGuardObligations`), and `direct_kernel_assumptions`: `Property1`,
`DeepNormalizationIn` and `DeclarativeComparisonInjectivity` of every
well-formed environment). `export/FORMAT.md` (section 13) lists the format
theorems in full.

* JSON (`ExportJson`): `parse_print_json j rest`,
  `parse_json (print_json j rest) = Some (j, rest)` when `rest` is empty or
  starts with whitespace, and `parse_print_lines js`,
  `parse_lines (print_lines js) = Some js`.
* Terms (`ExportJsonTerm`): `parse_print_term_file t`,
  `exportable t = true -> parse_term_file (print_term_file t) = Some t`.
* Environments of the `rocq4all` dialect (`ExportJsonEnv`):
  `parse_print_env_canon Σ`,
  `exportable_env Σ = true -> parse_env (print_env Σ) = Some (canon_env Σ)`,
  where `canon_env` rebuilds the universe sets from their elements; hence
  `parse_print_env Σ`, the same up to `env_equiv` (equal declarations and
  retroknowledge, universe sets and constraint sets equal as sets). Conversely
  `parse_env_exportable s Σ`, `parse_env s = Some Σ -> exportable_env Σ = true`.
* Lean exports (`LeanFormat`): `parse_print_lean f`,
  `lean_wf f = true -> parse_lean (print_lean f) = Some f`, and
  `parse_lean_wf s f`, `parse_lean s = Some f -> lean_wf f = true`.
* The unified entry (`ImportUnified`): `import_env s` detects the dialect from
  the meta line and no file parses in both (`dialects_disjoint`).
  `import_env_rocq`: `parse_env s = Some Σ -> import_env s ↦ ImportOk Σ`;
  `import_env_lean`: `parse_lean s = Some f -> import_env s ≈ import_lean f`;
  `import_env_parse_error` and its converse `import_env_parse_error_inv`: a
  file imports to `ImportParseError` exactly when neither parser accepts it;
  `import_env_print`:
  `exportable_env Σ = true -> import_env (print_env Σ) ↦ ImportOk (canon_env Σ)`.
* Dialect specifications (`export/theories/DialectSpec.v`): a dialect states
  what its normal form identifies (`equiv_d`, with `norm_kernel_d`:
  `norm_d f = norm_d f' <-> equiv_d f f'`) and what its read-back does not
  tell apart (`back_equiv_d`, with `back_inj_d`). `back_agrees_d`, the
  comparison the tests compute on fixtures, decides (R2) (`back_agrees_d_spec`);
  two environments that agree with one input are `back_equiv_d`
  (`back_agrees_d_inj`). For
  `rocq4all` both relations are `TemplateErase.env_erased` (below); for Lean,
  `back_equiv_d` is `lean_back_equiv` (`lean_back_inj` and `lean_back_cover`,
  below) and `equiv_d` is `LeanEquiv.lean_equiv`, proved to be the kernel of
  `norm_lean` (below). The laws make these relations
  the place to read what acceptance means; they do not by themselves exclude
  a trivial instance, the stated relations do.
* The partial pipeline (`safechecker/theories/TemplateNestedExportPipeline.v`):
  `run_unified_main_sound`, under the kernel certificate: if
  `run_unified_main sprop s ↦ CheckAccepted out`, then
  `import_env s ↦ ImportOk raw`, the checker returns an environment `Σt`
  (`run_template_nested_kernel_environment sprop raw ↦ Some Σt`), and
  `exported_check s Σt out` holds: there are checker flags `cf` and a PCUIC
  environment `Σ` with `wf Σ` and `trans_global_env Σ = Some Σt` (the
  conclusion of the checker's `run_template_nested_kernel_environment_sound`);
  `Σt` is exportable; `out = print_env Σt`, and `out` is of the `rocq4all`
  dialect, imports back to `canon_env Σt`, which is `env_equiv` to `Σt`, and
  reprints to itself. Acceptance depends on the checker alone
  (`run_unified_main_accepted`). The checker's soundness theorem does not
  relate `Σt` to `raw`; `run_template_nested_kernel_environment_view`
  (`safechecker/theories/TemplateNestedKernel.v`, section `TemplateNestedKernelView`) does, for either dialect:
  `Σt = kernel_env_view raw`, a function of the input computed without
  checking. It keeps the universes, the retroknowledge and the names and
  order of the declarations, copies what the checker does not elaborate
  (universes, relevances, sorts, `ind_kelim`, `ind_projs`, names and
  counts), and replaces every term by the checker's view of it: casts
  removed, bare and under-applied inductive types and constructors
  eta-expanded; arities rebuilt from the viewed parameters and indices
  (the checker requires the input's arity to be their products);
  constructor fields viewed with the references to their own block named
  and abstracted back. `run_unified_roundtrip` states the round trip for both
  dialects in one shape; its clauses (R1) to (R4), the admissibility
  hypotheses `rocq_admissible` and `lean_admissible`, and the fixtures of
  `pipeline/fixtures/lean/crafted` that witness the exclusions are in
  `export/FORMAT.md` section 15. An accepted input that is not admissible
  has (R1) only.

  `rocq_admissible f` is `ctors_plain f`: the view leaves every
  constructor unchanged. `types_plain f` (the view leaves every type
  unchanged, that is, no cast and no bare or under-applied inductive or
  constructor in the types of constants, parameters, indices, arities and
  constructors, and constructors refer to their block by its variable)
  implies it, and then every declaration of `f` is in `Σt` with the same
  type, universes and relevance (a constant) or as the same block, whole
  (an inductive) (`rocq_decls_verbatim`): names and types are verbatim,
  and only the bodies of constants are viewed. On every input, `f` and
  `Σt` are `env_erased` once every constructor names its own block
  (`kernel_name_env`, `rocq_named_erased`). Both properties are computed
  from `f` alone, and the executable reports them on acceptance (stderr,
  not a verdict). An input that is not admissible names its own block in
  a constructor (`pipeline/tests/named_block`). This is the remaining
  artefact of the normal forms: the view abstracts the block to its
  variable and `norm_template` does not name it back, unlike the Lean
  read-back of constructor types.

  The two equivalences of (R4) are the kernels of the normal forms.
  `env_erased` (`export/theories/TemplateErase.v`) is the kernel of
  `norm_template` (`export/theories/TemplateContract.v`), which removes
  casts, erases the `pinvert` annotation of matches, contracts
  eta-expanded inductive and constructor heads (`fun x1 .. xn => I x1 ..
  xn` becomes `I`) and takes the canonical form of the universe sets:
  `norm_template_erased`, `norm_template Σ = norm_template Σ'` exactly
  when `env_erased Σ Σ'`, which compares the universe sets as sets and the
  declarations field by field, with terms up to `erased`, the reflexive,
  transitive and congruence closure of cast removal, application
  flattening and the eta-contraction of inductive and constructor heads
  over a telescope, with `pinvert` not compared. So what a reader cannot
  rely on, in an input that is not plain, is what the erasure drops: the
  type of a cast (checked by the checker, but not in `Σt`) and the binder
  names and types of an eta-expanded head; in constant bodies, also in a
  plain input. `lean_equiv` (`export/theories/LeanEquiv.v`) is the kernel
  of `norm_lean`: `norm_lean_equiv`, `norm_lean f = norm_lean f'` exactly
  when `lean_equiv f f'`, that is, both have no normal form, or their
  declarations match one to one, with names that render alike, universe
  parameters that render alike, levels of equal value (`lev_equiv_eval`),
  and expressions `xequiv`: the least congruent equivalence with `natVal`
  literals as `Nat.succ` chains and eta-expanded inductive and constructor
  heads as the head; constructors in order, their parameter binder names
  not compared; recursors and rules in any order, one rule per
  constructor; the theorem flag not compared.
  `norm_lean`
  (`export/theories/LeanNorm.v`, `export/FORMAT.md` section 15) is the
  declarations as `resolve` reads them in a normal form: names compared by
  their dotted rendering (`a.b` as one component equals `a.b` as two, so a file
  with both has no normal form), levels normalised by an independent semantics
  of Lean levels, `natVal` as successor chains, eta-expanded heads
  contracted, constructor parameter binder names from the arity, theorems
  as definitions, recursor rules in constructor order, declarations
  sorted. A file without a normal form (names equal after rendering, a
  string literal, an unbound universe, a normal form that `resolve` would
  not read back (`lean_readable`: an inductive without recursors whose
  reserved recursor name `I.rec` renders as another declaration's name, or a
  recursor not named after its inductive in normal form, as for the
  inductive `[""]`), and the others listed in FORMAT.md section 15;
  `--explain` says which) does not round-trip, for certain
  (`print_no_normal_form`), and neither does a file that declares `Quot`,
  `Quot.mk`, `Quot.lift` or `Quot.ind` other than as the quotient
  primitives.
  Every specialisation of a declaration at a sort mask (a universe
  parameter at `SProp`) is compared with the input's declaration at that
  mask. Not compared: what `resolve` drops (`mdata`, binder infos, `nondep`,
  hints, safety, `all`, `isReflexive`, `k`), the `def`/`thm`/`opaque` tag,
  and data the checker derives (relevances, `ind_kelim`, projections,
  constructor arguments and indices, the predicates of eliminations, ...;
  FORMAT.md section 15). Trusted for Lean beyond the theorems: the first
  reading of the input by `resolve` (that `f` and the declarations it reads
  agree up to ids and `mdata` is not proved; its reading of the normal form
  is, see `LeanNormProps` below) and the agreement of the level semantics
  with Lean's (by the same author as the translation's). The read-back cannot
  read two essentially different checked environments as one file
  (`export/theories/LeanBackInj.v`, FORMAT.md section 13):
  `lean_back_inj f Σ Σ' g` (packaged with `lean_back_cover` as
  `DialectSpec.lean_back_equiv Σ Σ'`), if `back_lean f Σ = Some g` and
  `back_lean f Σ' = Some g`, then any two declarations of `norm_template Σ`
  and `norm_template Σ'` with the same kernel name (after `canon_kn`, which
  identifies Lean names that render alike) are equal up to an erasure of
  derived data (`erase_decl`: relevances, application nesting, projection
  forms, a recursor body as its rule heads, ...), at the same universe
  parameters and sort mask, those the read-back reads both at
  (`decl_env`: the mask of the kernel name and the universe parameters of
  the declaration of its name at mask 0, distinct after `canon_name`);
  `lean_back_cover`, the declarations at mask 0 of `norm_template Σ`
  whose kernel names decode (`decode_kn`), other than the quotient
  primitives, have names in `norm_template Σ'`. `lean_back_cover` leaves
  out the quotient certificates and the `LeanDirectCtorParams`
  certificates (their kernel names do not decode), and the specialisations
  at a sort mask other than 0 (one that no term refers to may be in one
  environment and not the other). Left out of both: the quotient
  primitives and their specialisations, compared with fixed terms
  (`quot_const_ok`), and the
  `LeanDirectCtorParams` certificates, whose information is inlined into
  the constructor types (a residual, FORMAT.md section 15). This rests
  on the checks the read-back makes (kinds of references, every reading
  in normal form, distinct kernel names, a structural comparison with the
  input's normal form); the declaration-level lemmas are in
  `export/theories/LeanErase.v`. `run_unified_roundtrip`
  states the round trip for both dialects at once.
* The kernel of the Lean normal form (`export/theories/LeanEquiv.v`,
  closed): `norm_lean_equiv`, `norm_lean f = norm_lean f' <-> lean_equiv f f'`,
  with no side condition (above; FORMAT.md section 13).
* The Lean normal form (`export/theories/LeanNormProps.v`): `norm_lean` is
  idempotent on files that have a normal form, and `resolve` reads the
  printed normal form back to the compared declarations
  (`norm_lean_idem`, `norm_lean_resolve`, `resolve_lfile_of`,
  `canon_x_idem`; closed under the global context). This removes `resolve`
  from the trust list for the comparison: only its first reading of the
  input remains trusted. `lfile_of` and its printing are injective on
  lists that pass `resolve`'s checks (`lfile_of_inj`,
  `print_lfile_of_inj`).

Nothing is proved about the Lean translation: `LeanTranslate` and
`LeanQuotient` are unverified, so the theorems speak about the environment the
translation produced, and about its comparison with the Lean export it came
from (the round trip above), not about the translation itself. Rejections and
refusals carry no theorem either.

What the executable trusts beyond these theorems is listed in the header of
`pipeline/Driver.v`: the checker's certificate, which the theorems assume
and the executable never builds (checker flags with the given `sprop`, the
correctness of the PCUIC guard, the coincidence of the Template guard with
it (`TemplateGuardCoincide`, for fixpoints and cofixpoints), its fixpoint
obligation soundness (`TemplateGuardObligations`), and `direct_kernel_assumptions`: `Property1`, `DeepNormalizationIn` and
`DeclarativeComparisonInjectivity` of every well-formed environment), and
the runtime guard parameter `direct_unguarded_template_guard`. Its specification
is relative to `accept_all_guard`; it checks the syntactic recursive-block
restrictions, with typed soundness `direct_unguarded_guard_spec`, but does not
check termination or productivity. The separate certificate premises are still
assumed; no closed normalization certificate for this unguarded kernel is
claimed. The consistency results in `setmodel/` instead concern
`structural_guard_checker`, and do not cover these executable verdicts.

## Current coverage

This first implementation supports single inductives, ordinary and dependent
recursors, nested eliminators, recursive data, records, unit eta, SProp elimination, quotients
with `Quot.sound`, and natural literals up to 100000 (the direct kernel
checker's time and memory grow quadratically with the successor chain: a
literal of 10000 takes about 25 s and 2.4 GB, one of 100000 does not finish
within the tests' timeout). Mutually defined
inductive blocks and string literals are explicitly
declined. Legacy text
exports are not read.

Kernel restrictions still apply: reduction of recursive `Acc` over proofs is not
changed here, and the Rule K policy differs from Lean's.

## Differences from the old OCaml importer

The port follows the old importer function by function, including OCaml's
evaluation order where it decides which failure is reported first; on every
input of the differential runs below both give the same exit code and,
when both import, the same Template environment, except for:

1. An unknown `quot.kind` is a parse error (2) here, a rejection (1) there.
2. A parse error anywhere in the file is reported (2) before any semantic
   check; the old importer stopped at the first failing line, so a semantic
   rejection (1) on an earlier line won there.
3. The reader checks every field lean4export writes, with its type and its
   known enumeration values (`binderInfo`, `hints`, `safety`, `k`, `isUnsafe`
   as a boolean, ...); the old importer read only the fields it used (so an
   integer `isUnsafe` is a parse error, 2, here and was ignored, 0, there).
   Conversely the old importer also looked for `isUnsafe`/`safety` on records
   that do not have them (`thm`, `safety` on an `axiom`), which is ignored here.
4. `natVal` strings are decimal digits only (OCaml's `int_of_string` also took
   `_`, `0x..` and a sign); numbers beyond OCaml's `int` (ids, `num` name
   components) were errors there and are plain naturals here.
5. No budget: the old importer declined after 10^7 translation steps; here
   the translation runs until it finishes.  A stack overflow is `DECLINED`
   (2) in both.

The translation follows the old importer's last version (commit `acd934f5b`),
including its constructor parameters, projection types, match indices and
applied projections; the differential runs below were made against an earlier
version (`72a514d9e`).
The pipeline checks with the nested kernel checker
(`run_template_nested_kernel_environment`); the direct kernel checker
remains only as the reference the nested one refines.
Its soundness theorem (`run_template_nested_kernel_environment_sound`) relates
the checked environment to a well-formed PCUIC environment, not to the
imported one: the round-trip check relates it to the input. The
translation also gives eta to Type structures whose fields are all proofs
(they have projections), as the old importer does since commit `db3b48736`
(`tests/ProofRecordEta.ndjson`).

## Tests

`tests/DirectImport.lean` is the source of the checked-in NDJSON fixture. It
covers an opaque unit inhabitant, empty unit eta, record eta, recursive data
reduction, proof elimination, and indexed SProp elimination with computation.
The test driver also mutates proof bodies, recursor types/rules, declaration
names, and universe parameters to check rejection.
`tests/QuotImport.lean` covers the four quotient lift specializations, their
computation rules, induction, and two theorems proved by `Quot.sound`; its
export `QuotImport.ndjson` declares `Quot.sound` and is accepted; mutations
declaring it at another type or as a theorem are rejected, and one not
declaring it is declined.
`QuotNoSound.ndjson`, the export of the roots other than the two `Quot.sound`
theorems (the first 447 lines of `QuotImport.ndjson`), is accepted; its
mutations check primitive signatures, metadata, and the source elimination
interface.
The driver also checks a `natVal` of 3000, the dialect options, that the
output is of the `rocq4all` dialect and re-checks, and the byte-identical
`--reprint` of the fixtures.  A crash, an exit code other than 0, 1, 2, or a
timeout is a failure.

```sh
python3 -I tools/lean-template-import/tests/test_import.py [pipeline/checker.exe]
python3 -I tools/lean-template-import/tests/fuzz.py [pipeline/checker.exe] [--count N] [--seed S]
make -C pipeline test
```

`fuzz.py` runs random well-referenced mutations of `DirectImport.ndjson` and
`QuotNoSound.ndjson` (300 each
by default, fixed seed) through the checker and requires exit code 0, 1 or 2
within the timeout. `make -C pipeline test` (`pipeline/run_tests.sh`) runs,
besides the Rocq tests, the Lean fixtures (`pipeline/fixtures/lean`, the three
lean4export files copied from `tests/` and the hand-written `Features.ndjson`)
and the crafted Lean exports of `pipeline/fixtures/lean/crafted` against the
exit codes of their `manifest`, and compares the `--reprint` of the
lean4export files with the files byte for byte (the copies of the fixtures in
`export/theories/LeanTests.v` thus cannot drift).

Add `--tutorial PATH/TO/_build/tests/tutorial` to report the full arena tutorial
comparison, including the unit eta tests `075_typeSingletonRecReduction`,
`108_unitEta1`, and `109_unitEta2`.

With the old OCaml importer, the full run agreed with Lean on **136/141**
tutorial verdicts, with zero disagreements between the two Rocq4All
conversion backends. The differences were the three existing positivity
rejections, the intentional `Acc` reduction rejection, and the existing Rule K
policy difference. All six quotient tests passed; `094_projProp6` was
rejected by the direct importer. (The arena was not available when the port
replaced the old importer; this comparison has not been rerun with
`pipeline/checker.exe`.)

## The old OCaml importer and the differential evidence

The port was compared with the old importer (as of commit `72a514d9e`) run on
the same extracted checker, side by side on every input:

* both fixtures, all mutations of `tests/test_import.py`, and the 30 crafted
  exports now in `pipeline/fixtures/lean/crafted` (natural literals, string
  literals, `mdata`, `imax`/`max`, unbound universes, odd names, `letE`,
  unexported and cyclic references, universe arity, 12/13 universes, axioms,
  unsafe/partial declarations, opaque, a theorem of a type, mutual blocks, malformed nested groups,
  constructor metadata, the reserved `rec` name): the same exit codes (the
  manifest records them), and the same environment whenever both imported,
  except difference 1 above;
* random mutations of the two fixtures (`fuzz.py`'s generator): several
  thousand during the port (seeds 2, 3, 5 and 6) and, with
  `pipeline/checker.exe` against the rebuilt old importer, 3600 more (seeds
  2026 and 7, 300 and 1500 per fixture): the same exit codes, except
  two inputs that set `isUnsafe` to an integer (difference 3; kept as
  `pipeline/fixtures/lean/crafted/diff_2_{446,547}.ndjson`, expected
  `PARSE ERROR`).

To rebuild the old importer for another comparison (a scratch directory; the
`yojson` 3.0.0 sources, e.g. from `opam source yojson.3.0.0`, at `$Y`; the
theories built at `$W` in a checkout of commit `1bc2c6250`, the last with the
bounded checker the old importer calls), extract the checker without
`ExtrOcamlChar` (the old importer builds bytes as `Byte` constructors):

```coq
(* OldImporter.v, compiled with the -R options of pipeline/Makefile *)
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import config Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateIndCheck TemplateEnvWalk
  TemplateEnvUniverses PCUICUncheckedGuard.
From Stdlib Require Extraction ExtrOcamlBasic ExtrOCamlInt63 ExtrOCamlFloats ExtrOCamlPString.
Set Extraction Output Directory "mc".
Separate Extraction check_template_environment_bounded sprop_checker_flags
  unchecked_guard_checker raw_universes_decl on_udecl_dec check_arities check_block_second
  Ast.lift Ast.mkApps Ast.noccur_between Ast.subst Ast.subst_instance_constr
  Universe.of_level Universe.succ Universe.sup Sort.is_sprop Sort.sort_of_product Sort.sup
  Sort.super AUContext.make UnivConstraint.make UnivConstraintSet.add UnivConstraintSet.empty.
```

then build `yojson`, pack the extraction as `Metalean_checker` with a stub
conversion hook, and link the old sources from git:

```sh
export OCAMLPATH=$W/template-rocq/:$OCAMLPATH; ulimit -s unlimited
mkdir -p y && cd y
printf 'module Common = Yojson__Common\nmodule Codec = Yojson__Codec\nmodule Lexer_utils = Yojson__Lexer_utils\nmodule Basic = Yojson__Basic\nmodule Safe = Yojson__Safe\n' > yojson__.ml
for m in Common Codec Lexer_utils Basic Safe; do
  l=$(echo $m | tr A-Z a-z); cp $Y/$l.ml yojson__$m.ml; [ -f $Y/$l.mli ] && cp $Y/$l.mli yojson__$m.mli; done
printf 'include Yojson__Common\nmodule Safe = Yojson__Safe\n' > yojson.ml
ocamlfind ocamlopt -w -a -no-alias-deps -c yojson__.ml
for m in Common Codec Lexer_utils Basic Safe; do
  [ -f yojson__$m.mli ] && ocamlfind ocamlopt -w -a -open Yojson__ -c yojson__$m.mli
  ocamlfind ocamlopt -w -a -open Yojson__ -c yojson__$m.ml; done
ocamlfind ocamlopt -w -a -c yojson.ml && cd ..
echo 'let report () = ""' > mc/conversion_hook.ml && cd mc
ocamlfind ocamlopt -w -a -package rocq-runtime.kernel -for-pack Metalean_checker -c $(ocamlfind ocamldep -sort *.mli *.ml)
ocamlfind ocamlopt -pack -o ../metalean_checker.cmx $(ocamlfind ocamldep -sort *.ml | sed 's/\.ml/.cmx/g')
cd .. && mkdir -p src && cd src
for f in template_util lean_export quotient_template direct_template main; do
  git -C $W show 72a514d9e:tools/lean-template-import/$f.ml > $f.ml; done
ORDER=$(ocamlfind ocamldep -sort *.ml)
ocamlfind ocamlopt -w -a -I ../y -I .. -package rocq-runtime.kernel,unix -c $ORDER
ocamlfind ocamlopt -I ../y -package rocq-runtime.kernel,unix -linkpkg ../y/yojson__.cmx \
  ../y/yojson__Common.cmx ../y/yojson__Codec.cmx ../y/yojson__Lexer_utils.cmx ../y/yojson__Basic.cmx \
  ../y/yojson__Safe.cmx ../y/yojson.cmx ../metalean_checker.cmx $(echo $ORDER | sed 's/\.ml/.cmx/g') \
  -o ../old-importer.exe
```

`old-importer.exe [--bisect] INPUT` has the old exit codes (0, 1,
2); compare them with `pipeline/checker.exe INPUT`.  For example
`python3 -I tools/lean-template-import/tests/test_import.py old-importer.exe`
passes the checks that predate the port (the dialect and `--reprint` checks
are new).

To regenerate the fixture with Lean 4.34.1 and lean4export 3.1.0:

```sh
cd tools/lean-template-import/tests
lean -o DirectImport.olean DirectImport.lean
LEAN_PATH=. lean4export DirectImport -- \
  emptyEta opaqueEta pairEta copyNext projectProof readIndexMk > DirectImport.ndjson
lean -o QuotImport.olean QuotImport.lean
LEAN_PATH=. lean4export QuotImport -- \
  liftTypeType liftTypeProp liftPropType liftPropProp liftTypeTypeMk liftPropTypeMk \
  indType indProp soundType soundProp > QuotImport.ndjson
LEAN_PATH=. lean4export QuotImport -- \
  liftTypeType liftTypeProp liftPropType liftPropProp liftTypeTypeMk liftPropTypeMk \
  indType indProp > QuotNoSound.ndjson
```
