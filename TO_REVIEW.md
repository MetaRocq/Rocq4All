# Spec changes awaiting review

## Cumulative exact typing (route 2, branch `cumulative-typing`)

Goal: make `type_Cumul` cumulative so that `Definition d_simple : Type := nat`
(body at `Set`, declared `Type@{u}`) is well typed. The design below is what the
branch implements; the ruling on application annotations closes the item.

**New `type_Cumul`.** The comparison premise moves from `Conv` to `Cumul`:

```
| type_Cumul : forall Σ Γ t A B s,
    Σ ;;; Γ |- t : A ->
    Σ ;;; Γ |- B : tSort s ->
    cumulSpec0 typing Σ Γ Cumul A B (tSort s) ->
    Σ ;;; Γ |- t : B
```

**`cumulSpec0` at `Cumul`** (everything not listed stays at `Conv`; inductive
instances stay exact and pointwise, as already ruled):
- `cumul_Sort`: `compare_sort Σ pb s s'`, index `tSort (Sort.super s')`.
  `leq_sort` keeps `Prop` and `SProp` apart from `Type`, so
  `Definition d : Type := True` stays rejected and the Prop copies cover it.
- `cumul_Prod`: domain `a ≤[Conv] a' : tSort s1` with `compare_sort Conv s1 s1'`;
  codomain `b ≤[pb] b' : tSort s2'` with `compare_sort pb s2 s2'`, indexed at
  the UPPER (right) sort, conclusion at `tSort (sort_of_product s1 s2')`. A
  left index fails the boundary: for `nat -> Set ≤ nat -> Type@{u}` the right
  codomain `Type@{u}` is not in `tSort (Set+1)`.
- `cumul_Cumul`: its index change premise moves to `Cumul`, mirroring
  `type_Cumul`.
- `cumul_beta`: the lambda's codomain annotation is COMPARED at `Cumul`
  against the application's (`B' ≤ B : tSort sB`, `compare_sort Cumul sB' sB`),
  domain and names still aligned. This is forced: delta creates such redexes
  from ordinary Rocq code (`g := fun _ : nat => nat` inferred at
  `nat -> Set`, `f : nat -> Type := g`, then `f 0` unfolds to
  `tApp _ Set (u+1) nat Type@{u} (tLambda _ Set (Set+1) nat Set nat) 0`), the
  certificate rule `dn_beta` already fires on misaligned annotations, and with
  the aligned rule no congruence relates the redex to `nat` (it would need
  `Set ≡ Type@{u}`), so the checker would be incomplete on Rocq input and the
  normalizer's beta step unsound.

**Restated open statements** (in `PCUICNormalInjectivity.v`, their single home):
- `Property1` / `DeepTypeCtorInjStatement`: `dtca_Prod` becomes
  `compare_sort Conv sA sA'`, `sconv Σ Γ A A' sA`, `compare_sort pb sB sB'`,
  `sconv_pb Σ (Γ ,, vass na sA A) pb B B' sB'` (codomain at `pb`, upper sort).
  `dtca_Sort` already uses `compare_sort pb`; `dtca_Ind` and `dtca_ne` stay
  at `Conv`.
  Correction (approved): the code had kept `compare_sort Conv sB sB'`, which
  made `Property1` false once `cumul_Prod` compared codomain sorts at `pb`.
  Counterexample: with `t0 = Sort.type0`, `t1 = Sort.super t0`, the whnf
  products `tProd na sA t1 A (tSort t0)` and
  `tProd na sA (Sort.super t1) A (tSort t1)` are related by `cumul_Prod` at
  `Cumul` (codomains by `cumul_Sort Cumul t0 t1`), and `Property1` would give
  `compare_sort Conv t1 (Sort.super t1)`. `dtca_Prod` now takes
  `compare_sort pb sB sB'`, as stated here and as in `cumul_Prod`.
- `DeepNormalizationIn` (class in `PCUICNormalCertificate.v`) is FALSE as
  stated: `fun x : nat => x` is typed at `nat -> nat : Type@{u}`, and every
  type certificate at a product pins the sort (`dn_type_prod`:
  `normal_sort_eqb S (sort_of_product sA sB)`), so no certificate exists at
  `Type@{u}`. Restatement: the type certificates (`dn_type_sort`,
  `dn_type_prod`, `dn_type_ind`, `dn_type_neutral`, and the `dn_normal_*`
  type cases) take `normal_sort_leqb` for the outer sort index.
- Unicity becomes principality: `head_type t P` and a directed `Cumul` chain
  `P ≤ T` for every `t : T`. The derived lemma `conversion_retype`
  (`t ≡ u : A -> t : B -> t ≡ u : B`, `PCUICNormalSound.v:356`) is FALSE:
  with `u` the redex above, `u ≡ nat : Type@{u}` and `nat : Set`, but `u` is
  not typed at `Set`. Conversions only retype upward, so the normal-form
  soundness/completeness development (the `typing_unique_path` uses: 26 in
  `PCUICNormalSound.v`, 14 in `PCUICComputationalNormalComparison.v`, 9 in
  `PCUICNormalComparisonSteps.v`, about 51 in 23 files overall) has to be
  restructured around the principal type.

**Why `Property2` and `DeclarativeNeutralInjectivity` had to change.**
Both compare the codomain annotation of neutral applications exactly
(`nfApp` in `normal_form_eqb` compares `sb` and `b`; `dna_app` asks
`B ≡ B' : tSort sb` and `compare_sort Conv sb sb'`). Under route 2 with the
relaxed beta above, function eta plus beta identifies applications that
differ only in that annotation. Counterexample, `Γ = [h : nat -> Set]`,
`a := O`, `B := Set`, `B' := Type@{u}`:
1. `h ≡ fun y : nat => tApp _ Set (Set+1) nat Set h y : nat -> Set` by
   `cumul_η_fun` (its premise is an aligned beta).
2. Raise to `nat -> Type@{u}` by `cumul_Cumul` (`nat -> Set ≤ nat -> Type@{u}`).
3. `cumul_App` at the node `tApp _ Set (u+1) nat Type@{u} _ a`:
   `tApp .. Type@{u} h a ≡ tApp .. Type@{u} (fun y => tApp .. Set h y) a`.
4. Relaxed beta (lambda codomain `Set ≤ Type@{u}`): the right side
   `≡ tApp _ Set (Set+1) nat Set h a`.
So `tApp _ Set (u+1) nat Type@{u} h O ≡ tApp _ Set (Set+1) nat Set h O :
Type@{u}`. Both are `whne`, both stand in relevant sorts, and their
`deep_neutral` certificates record `nfApp` with codomain `nfSort Type@{u}`
resp. `nfSort Set`, so `normal_form_eqb` is false; `dna_app` would need
`Set ≡ Type@{u}`. The set model validates this conversion, so the
annotation is genuinely not determined by the term's value: it is an upper
bound. Lambdas are not affected (`dn_normal_fun` reads its annotations from
the type), cases and projections are not reached by any reduction that
mixes annotations.

**Ruling (option a), SUPERSEDED (see the neutral certificate ruling below):
neutral applications do not compare their codomain.**
`nfApp` in `normal_form_eqb` / `normal_form_leqb`, `dna_app`, and the
checkers' neutral spine comparison drop the comparison of an application
node's codomain annotation `B` and its sort `sB`. This is the single
exception to "a spine comparison walks every stored annotation"; every other
stored annotation, including an application's domain `A` and `sA`, is still
compared. Justification: the counterexample above, where the conversion is
derivable and validated by the model, so comparing the codomain would make
the comparator incomplete. `Property2` and `DeclarativeNeutralInjectivity`
are restated with that comparison removed, which only weakens them.
Rejected alternatives: keeping aligned beta (misaligned redexes from delta
stay stuck, so `f 0` is not convertible to `nat`), and removing the codomain
from `tApp` (changes the annotated syntax).

**Blocker (Stage 1): retyping a conversion at another type of its left
endpoint is false.** The development downstream of the conversion boundary
relies on `conv_retarget` (`PCUICAlphaAdmissible.v`) and its twin
`conversion_retype` (`PCUICNormalSound.v`): from `t ≡ u : A` and `t : B`,
conclude `t ≡ u : B`. Both are proved from uniqueness of typing, and both are
false under cumulative typing. Counterexample, in `Γ = [h : nat -> Set]`:
`t := tApp _ Set (Set+1) nat Set h O` (head type `Set`) and
`u := tApp _ Set (u+1) nat Type@{u} h O` (head type `Type@{u}`, the function
raised by `cumul_Prod` at `Set ≤ u`). Then `t ≡ u : Type@{u}` (the
derivation of the counterexample above, read with `cumul_Sym`) and `t : Set`,
but `t ≡ u : Set` would type `u` at `Set` by the boundary, and `u`'s only
types are those above `Type@{u}`.

What does hold (proved on branch `cumulative-typing-wip`): principality,
`typing_principal` (two types of a term are both reached from its head type
by directed typed cumulativity chains), and retyping UPWARD along such a
chain. What the consumers would need instead is narrowing, "`t ≡ u : A`,
`t : B`, `u : B` give `t ≡ u : B`". It is plausible (the model validates it),
but it is not a restatement of an existing open statement and it is not
provable by induction on the conversion: a `cumul_Trans` step may pass
through a term with no type `B` (the `u` above, between `t` and `t`). It
would be a new open statement, or a new proof through normalization, which
is itself proved using `conversion_retype`. Stage 1 is stopped here for a
ruling.

**Ruling (narrowing).** Narrowing was accepted as an open statement,
`ConversionNarrowing` in `PCUICNormalInjectivity.v`, believed true because
both endpoints, typed at `B`, have a common normal form and subject reduction
retypes each reduct at `B`; to be discharged with the typed confluence and
normalization work. `cmp_at_lift` in `PCUICAlphaCase.v` is proved without
it (the case parameters' comparisons are taken at their head type, which
commutes with lifting, `head_type_lift`, and raised with
`conv_retarget_head`). Its uses are listed in the ruling on narrowing at
fixed-type rules below.

**Ruling (application nodes record their head; neutrals promise a
representative).** Approved, supersedes the earlier `dn_neutral_app`
ruling and the two findings that led here (texts at `114b680ad`).

Why: in `Γ = [h : nat -> Set]`, `t := tApp _ nat Type@{u} h O : Type@{u}` is
a neutral whose node codomain is strictly above its head's. A certificate
recording the head's inferred type `Set` cannot also promise `t : Set`
(every type of `t` is above `Type@{u}`), and recording the node's type makes
forms depend on upper bounds (`tApp .. Type@{u} (tApp .. (nat -> Set) h O) O`
and the same with `nat -> Type@{u}` are convertible but would get different
forms). Fix spines have the same issue (`F : nat -> Set` a fixpoint,
`tApp _ nat Type@{u} F x`).

Uniform rule, for EVERY application node (`dn_neutral_app`, fix spines
`dn_spine_cons`/`dn_neutral_fix`, both copies):
- the node records its HEAD's inferred annotation forms (`nfApp`, `nfArg`);
- the head's product is compared to the node's by `≤`: `normal_form_leqb` in
  the untyped copy, the premises of `cumul_Prod` in the typed copy (domain
  `Conv`, codomain `Cumul` at the node's codomain sort, stated in the node's
  domain context);
- a fix spine is indexed by the representative prefix (each node rebuilt at
  its head's inferred annotations); typing premises that are underivable
  for widened nodes are dropped.

What a neutral certificate `nj_neutral Γ t n A s` promises changes from
`t : A` to a representative: some `t'` with `t' : A` and `t ≡ t' : T` for
every `T` with `t : T`. `t'` rebuilds every widened application node at its
head's inferred annotations (`t' = t` when nothing was widened). Neutral
comparison soundness produces the representatives: equal forms give
`t ≡ t'`, `t' ≡ u' : A`, `u' ≡ u`, which lifts to any common type of `t`
and `u` (so `DeepNormal/DeepNeutralContextComparisonAt` take both `t : T`
and `u : T`; with only `t : T` they are false, see the `conversion_retype`
counterexample above). The step from a node to its representative is
`cumul_App` plus `app_codomain_upcast`; no product comparison is inverted.
`dn_normal_neutral`/`dn_type_neutral` keep the single outer `≤` step, and
`DeepNormalizationIn` keeps its statement.

**Ruling (reduction certificates convert at the source's head type).**
Approved, option (i); supersedes the option (ii) choice. Problem: `dn_red_type`
and `dn_red_term` carried `A ≡ A' : tSort s` (resp. `t ≡ t' : A`) at the
recorded type, which under cumulative typing is not principal, so the type
comparison (`deep_type_reduction_comparison_step`) had the right side's
reduction only at its own recorded sort and needed it at the left one; the
both-typed retyping that `typing_unique` used to give is not available.
Option (ii) (prove every reduction step converts at every type, as
`elementary_whred_sound` does with `Property1`) fails at `dn_iota_irrel`: its
guard conversion `ic_left ≡ ic_right : tSort psort` is comparison soundness of
the step's own sub-derivations, which the soundness induction does not provide
for the right side; the computational layer needs `comp_residuals` threaded
through every comparison lemma for that. Decision: both typed rules take
`head_type Σ Γ src H` and state the conversion at `H`; `conv_retarget_head`
carries it to every type of the source (`red_type_conv_at`,
`red_term_conv_at` in `PCUICNeutralRepresentative.v`). This is the same
"principal type plus one upward step" principle as the neutral rulings. The
untyped copy has no conversion premise and is unchanged. Consequence:
`normal_derivation_typing` and `deep_normal_soundness` take `wf Σ` (and
`GuardCheckerCorrect`), since moving the conversion to the recorded sort uses
principality.

**Ruling (narrowing at fixed-type rules).** `ConversionNarrowing`
(PCUICNormalInjectivity.v) is KEPT as an open assumption and certificate
soundness takes it (`hNarrow`). It may be used wherever a `cumulSpec0` rule
concludes at a fixed type rather than at the principal type of its endpoints:
the eta rules (`cumul_η_fun`, `cumul_η_record`, and any other eta variant) and
`cumul_PI`. Reason: these rules fix the conclusion type (the product, the
record type, the certified proposition), the reducts have no head type tied to
it, and relevance or injectivity along cumulativity chains (`chain_sorts`) is
only proved above `PCUICNormalSound.v`, from `Property1` and normalization.
Any other use needs its own ruling; everywhere else the proved routes are used
(`conv_retarget_head`, neutral representatives, atom lemmas). Current sites:

- record eta: `deep_normal_record_context_comparison` and its unit variant
  (`cumul_η_record`), with `record_params_reverse`;
- function eta: `deep_normal_lambda_context_comparison_step`
  (`cumul_η_fun`), and its copy in `PCUICComputationalNormalComparison.v`;
- proof irrelevance: `deep_normal_proof_context_retype_of_type_conv` /
  `deep_normal_proof_context_comparison` (`cumul_PI`);
- separately approved earlier: `chain_comparison_at_sort` /
  `typing_types_comparison` in `PCUICComputationalNormalSound.v`.

**Ruling (sort-class agreement, derived).** `SortClassAgreement Σ`
(`PCUICNormalInjectivity.v`): two sortings of one type lie in the same sort
family. Reason: below `PCUICNormalComplete.v` nothing excludes a type sorted
both propositionally and in a `Type` universe, because the types a cumulativity
chain passes through need not be weak-head normal and `Property1` only speaks
about weak-head normal ones; without it a chain between two types cannot be
collapsed into one comparison at a common sort (`chain_collapse`). It is not
open: `sort_class_agreement` in `PCUICNormalComplete.v` derives it from `wf`,
`DeepNormalizationIn` and `Property1` (a head reduct of the common head type is
a sort, and `Property1` at `Cumul` keeps the family along each chain step).
Uses: `quot_reduct_retyping` (`hSorts`), `chain_collapse`, and through them
`normal_derivation_elementary` and `ComputationalCertification`; it is
discharged where the roots already assume normalization.

**Ruling (type comparisons at every common type, option A).**
`DeepTypeContextComparisonAt` now concludes, for two compared types `A` and
`B` in the left context, `forall X, A : X -> B : X -> A ≡ B : X`, the same
shape as `DeepNormalContextComparisonAt`. This is slightly stronger than
"every sort both inhabit", and needs no extra premise: every producer already
concludes at any type through the head type (`conv_retarget_head`), a
representative, or an atom (`deep_type_atom_at`); the old shape is recovered
with `X := tSort S` and the left certificate's own typing. Reason: comparing
branches needs the right body at the left branch type, which is the branch
type conversion at the left branch sort, while both branch types are only
known to inhabit their own recorded sorts. `branches_comparison_sound`
therefore gains a clause for each branch type form, and
`deep_branches_comparison` takes the two branch sortings from
`case_branch_typing` and the sort equation `psort p = psort p'`. Inside the
soundness induction, a type certificate also exposes the comparisons of a
product's components (`type_components_sound`), since application nodes and
spine arguments record the components of a product reached only through the
product's type certificate; this is internal to the proof and changes no rule.

Ruling (determinism compares normal forms, not recorded sorts): certificates
record any sort above the type's own (`normal_sort_leqb`), so the recorded sort
is not canonical, and the sort-equality halves of `normal_derivation_determinism`,
`deep_type_unique` and `deep_normal_unique` in `PCUICDeepNormalDeterminism.v`
are false. They are replaced by `Sort.is_sprop s = Sort.is_sprop s'`, which still
holds (`normal_sort_leqb` relates SProp only with SProp) and which the induction
needs to tell the proof rule from relevant `dn_normal`. Normal-form equality is
kept; the exported `TypeNormalUnique`/`DeepNormalUnique` already compare normal
forms only. The application and spine-cons cases now read their recorded
annotations from the head type's product, whose normal form determinism equates.

Constructor observers compare along the declared telescope (approved, no
narrowing): the observer value theorems (`indexed_constructor_field_values_convert`,
the parameterized spine observers and their prop variants) conclude each field
pair at the left constructor's declared field type, read through `cumul_iota_rel`
and `cumul_Cumul` (indexed) or the recorded `dna_app` domains of the annotated
observer spine (parameterized), and assemble into a `cumul_ctx_inst` over
`rev (cstr_telescope ...)`, from which `args_walk_instances_decl` builds the walk.

**Narrowing sites, complete list (soundness and completeness).** Every direct
use of `ConversionNarrowing` is at one of the approved fixed-type rules:
- proof irrelevance (`cumul_PI`): `deep_normal_proof_context_retype_of_type_conv`
  (PCUICNormalSound.v) and `comp_normal_proof_comparison`
  (PCUICComputationalNormalComparison.v);
- function eta (`cumul_η_fun`): `comp_whnf_lambda_comparison`
  (PCUICComputationalNormalComparison.v) and, on the completeness side,
  `lambda_whnf_declarative_comparison_step` (PCUICNormalComparisonSteps.v), which
  reads the two functions' conversion at the left function type;
- record eta (`cumul_η_record`): `record_params_reverse` (PCUICNormalSound.v),
  `comp_whnf_record_comparison` (PCUICComputationalNormalComparison.v) and, on
  the completeness side, `args_walk_narrow_aux`/`args_walk_narrow_decl`
  (PCUICNormalComparisonSteps.v), used by
  `record_normal_forms_declarative_comparison_step` to walk the record
  telescope with each field pair read at the left declared field type.
Every other `hNarrow` parameter is transitive: it is passed to
`normal_derivation_comparison_sound` or to a lemma that calls one of the sites
above (PCUICNeutralRecordedType.v, PCUICNormalAppInjectivity.v,
PCUICNormalCaseComplete.v, PCUICNormalStructuralComplete.v,
PCUICNormalComparisonInduction.v, PCUICComputationalNormalCertification.v,
PCUICNormalComparisonEquivalence.v). The exported theorems
`certified_normal_comparison_iff_from_injectivity` and
`normal_derivation_comparison_iff_from_injectivity` therefore take a
`narrowing : ConversionNarrowing Σ` argument. The two chain lemmas
(`chain_comparison_at_sort`, `typing_types_comparison`) listed as approved in
the narrowing ruling above no longer exist: chains are collapsed with
`chain_collapse` and `hSorts`, without narrowing. The certification residual
guard reaches narrowing only through `normal_derivation_comparison_sound`.

**Coinductive constructor injectivity, restated.** The hypothesis
`CoinductiveConstructorInjectivity` (PCUICNormalComparisonInduction.v,
`coinductive_constructor_arguments`) now concludes the argument comparison
along the constructor telescope, `cumul_ctx_inst .. args args'
(List.rev (cstr_telescope i md cd u))`, instead of `All2 (fun a b => ∑ A,
a ≡ b : A)`. The old form is too weak under cumulative typing (each pair at
an unrelated type cannot be walked along the telescope), and the new one is
the form the finite constructor case obtains from its observers. The safechecker
consumer (`PCUICConstructorComparison.v:61`) can return the telescope
comparison directly.

**Spine and term-comparison invariants.** With cumulative typing, two terms
compared at `T` no longer have equal certified types, only convertible ones.
The completeness invariants in PCUICNormalComparisonSteps.v are repaired
accordingly: `term_comparison_below` takes `t ≡ u : T` at any `T` together with
`∑ S, A ≡ B : tSort S` for the two certification types (it used to require a
single `A`); spine comparison carries a conversion between the two head types
instead of their equality; argument walks carry convertible declared types and
retype each right argument along the earlier pairs. No statement outside the
induction changes.

**Rulings 1 to 4 (approved).**
1. Reading a conversion at a whnf type: a conversion at any type of `t` is read
   at a rigid type above `t`'s head type (`conv_read_at_ind`,
   `conv_read_at_sort`, `conv_read_at_conv_type`, `conv_read_at_positive`,
   `construct_conv_read`, `type_conv_ind`, `type_conv_sort`,
   `types_whnf_agreement`, PCUICSortClassAgreement.v), replacing
   `conversion_retype`.
2. Two sortings of one type agree on the sort family, not on the sort:
   `sort_class_agreement`, used for coherence of recorded sorts; determinism
   and `normal_derivation_joinable_comparison` now report
   `Sort.is_sprop s = Sort.is_sprop s'` instead of `normal_sort_eqb`.
3. A chain comparison concludes `normal_sort_leqb`/`normal_form_leqb`, not
   equality (`chain_collapse` with `hSorts`, `cumul_trans_at_sorts`).
4. Structural completeness observes the two sides at a common sort, the upper
   one given by `chain_collapse`, instead of at a unique sort.

**Certification at the caller's sort.** See the section "Certificate rules
leave free the sort of a type fixed by the term" below; it is part of route 2.
In addition, `cert_product_components` reads a product's codomain sorts with
`normal_sort_leqb` (property1 at `Cumul` gives only `≤` on codomains).

**Option (A) for the comparison properties, in one line.** Every type and
term comparison property concludes at every common type
(`forall X, A : X -> B : X -> A ≡ B : X`), as described in the option A ruling
above.

**Application annotation agreement, restated.**
`property2app_annotation_agreement` (PCUICNormalAppInjectivity.v) used to take
`Property2App` and a conversion of two whne applications at a sort. It now
takes a context bridge, two neutral head certificates with equal forms and the
typings of the two recorded products, and derives the agreement from
`neutral_recorded_types` and `Property1`. Reason: application nodes record
their head's product, which the old conversion premise did not determine.

**Bridged recorded types.** `neutral_recorded_types`
(PCUICNeutralRecordedType.v) states that two neutral certificates in bridged
contexts (`normal_ctx_bridge Γ Δ`) with equal forms record types convertible at
some sort: `∑ S, T ≡ T' : tSort S`. It replaces the uniqueness of the type of
a neutral that `typing_unique` gave; the case comparisons also compare the two
result types (`CaseNeutralTypesAt`).

**Branch-type conversion.** `branch_type_conv_sorts`
(PCUICNormalComparisonSteps.v) converts the branch types of one constructor in
two cases at a common upper sort, from the parameter and index comparison along
`ind_telescope`, the predicate context conversion and the return type
conversion. It needs `hNorm` and `hInj` (to read sorts and inductive types at a
whnf), so the branches step of the comparison induction takes them; the branch
agreement is indexed by constructor and the case result types come from it.

**Predicate context conversion at telescope level (PCUICAlphaCase.v).**
`alpha_predicate_ctx_cc_tel` derives the conversion of the two instantiated
predicate contexts from parameter comparisons typed along
`List.rev (ind_params md)@[u]` (`cumul_ctx_inst`), instead of from parameters
compared at one common type each, which cumulative typing no longer provides.
`cmp_at_lift` is still proved without narrowing.

**Dropped size bound.** `spine_selected_normal_property`
(PCUICNormalComparisonInduction.v) no longer bounds `nf_size nA < nf_size n`
for the selected argument's domain form: the recorded argument form carries
the head's annotation forms, not the node's, so the domain form is not a
subterm of the spine form. The bound on the argument form `narg` is kept, and
it is the only one the induction uses.

**Signature changes in this stage.** `projection_retyping` (and
`projection_retyping_sorted`, PCUICProjectionRetyping.v) take `hNorm` before
`hInj`; the read projection is compared from the read type through
`projection_retyping_at_sort`. `certify_computational_projection_step` takes
`hNorm`. `deep_normal_comparison_sound` keeps its original statement (an
intermediate extra typing premise was removed; the typing is derived from the
certificate). `normal_derivation_joinable_comparison` reports sort family
agreement (ruling 2).

**Retired outer type-cumulativity layer (approved, option A).** Deleted:
`PCUICTypeCumulativity.v` with its `Transport`, `Rules`, `Substitution`,
`SubstitutionTests` and `Tests` companions, `PCUICCumulativeCore.v`,
`PCUICCumulativeCoreSubstitution.v` and `PCUICCumulativeCoreTests.v`. That layer
formalised cumulativity as an outer check (`type_cumul`, `cumulative_check`)
over exact typing. Once exact typing is itself cumulative (`type_Cumul` at
`Cumul`), its sort and check-spec theorems are false: `tSort sProp` is typed at
two universes, so `type_cumul_sorts` no longer orders a unique sort; a check can
pass through `Type5` while the target is `Type1`, so `cumulative_check_spec`
(inferred type compared with the expected one) is no longer equivalent to the
judgment; product congruence needed equal domain sorts, which cumulative
typing no longer determines; and the negative typability tests (terms with no
exact type) now have types. Cumulative `type_Cumul` supersedes the layer. No
file outside it used its lemmas; `PCUICUpperBoundTypingTests.v` only imported
`PCUICCumulativeCoreTests` to check that its regression terms coincide with the
old counterexample, and that example was dropped with the import.
`PCUICNormalCumulativity.v` (`normal_form_leqb`, `normal_sort_leqb`) is kept.

## Universe cumulativity experiment (`restore-universe-cumulativity`)

**Status (route 2): the outer layer described here is retired.** The files
`PCUICTypeCumulativity.v`, its `Transport`, `Rules`, `Substitution`,
`SubstitutionTests` and `Tests` companions, `PCUICCumulativeCore.v`,
`PCUICCumulativeCoreSubstitution.v` and `PCUICCumulativeCoreTests.v` were
removed on `cumulative-typing`; cumulative `type_Cumul` supersedes them (see
"Retired outer type-cumulativity layer" in the route-2 section). The
paragraphs below that describe those files are kept as history only.
`PCUICNormalCumulativity.v` and the `PCUICUpperBound*` files remain.

This branch is based on `fully-annotated-syntax` at `468296f5c`. Its first step is
`PCUICNormalCumulativity.v`: a separate, total structural comparator and
inductive specification for normal-form cumulativity. Type universes and
product codomains are ordered; product domains, binder relevance, domain-sort
annotations and global universe instances remain invariant. SProp and Prop
remain separate, following the existing `leq_sort` specification.

The comparison has proofs of reflection, inclusion of conversion, reflexivity,
transitivity, antisymmetry modulo conversion, and preservation of both boolean
outcomes when either operand is replaced by an equivalent normal form.
Regression examples distinguish promotion from conversion and check rejected
reverse promotion, domain changes, relevance changes and instance promotion.
The original eleven normal-form regressions pass, and the six original order
assumption audits are closed under the global context.

`PCUICTypeCumulativity.v` now connects this order to existing exact typing.
Its `type_cumul` specification existentially retains normalization certificates
in `Prop`; `type_cumul_spec` and `type_cumul_reject` show that any supplied
certificates decide the same proposition, including rejection. The relation
is reflexive on sorted types and transitive, includes existing conversion,
is invariant under conversion at either endpoint, and mutual subtyping gives
existing conversion. `type_cumul_sorts` proves that promotion also orders the
sorts assigned to the two types. Sort promotion and product-codomain promotion
have explicit rules; the original product rule shares the domain and binder.

`cumulative_check` is an outer checking judgment: an existing exact typing of
the subject followed by subtyping of its type. `cumulative_check_spec` proves
that comparing certified normal forms of an inferred and expected type decides
this judgment, independently of the exact type representative returned by
inference. The proof uses existing exact-type uniqueness through heterogeneous
conversion chains. `cumulative_check_dec` packages acceptance and rejection.
This decision still takes an exact typing derivation and normalization
certificates; it does not infer types or compute normal forms from raw input.

`PCUICTypeCumulativityTransport.v` proves preservation and reflection under
injective, typing-preserving renaming, and preservation under weakening.
Reflection is stated for sorted source types and exactly typed subjects;
it preserves rejected checks as well as accepted ones. A computational example
shows why arbitrary variable-collapsing maps cannot preserve rejection.

Subtyping and outer checking are also invariant under `normal_ctx_bridge`,
with well-formed destination contexts. The proof obtains fresh certificates
in the destination context and uses normal-form comparison completeness;
it does not claim a bound on the size of transported certificates.
`type_cumul_prod_congr` now permits convertible domains and changed binder
names. Each body is typed in its own binder context, while codomain subtyping
is checked in the left context. Domain-sort equality and codomain-sort order
are derived from typing and subtyping, not additional rule premises.
This is context conversion, not narrowing a declaration by strict subtyping.

`PCUICTypeCumulativityRules.v` gives an inductive presentation using existing
conversion, sort promotion, product congruence and transitivity. Soundness and
completeness prove this presentation equivalent to `type_cumul`. Completeness
exposes certified type heads and, for products, compares the right codomain in
the left binder context using a fresh normalization certificate.

`PCUICTypeCumulativitySubstitution.v` proves preservation under exact typed
substitutions (`subslet`), including substitution beneath a retained context
extension and substitution of context definitions. Its structural proof uses
the inductive presentation, so substitution may create new reductions without
requiring a substitution operation on normal forms. Corollaries transport
`type_cumul` and `cumulative_check`, with zero-index and single-assumption
specializations. The substituted argument must have an existing exact typing;
a merely cumulatively checked argument is not covered by these theorems.

`PCUICUpperBoundTyping.v` replaces the failed exact-annotation experiment for
the universe-promotion fragment. Its `upper_typing` judgment handles variables,
sorts, products, lambdas and applications; `ut_promote` raises a sort type
according to `leq_sort`. Domain and codomain annotations are checked bounds,
not necessarily the smallest universes of their components. Context formation
uses this same cumulative judgment. The raw typing relation is meaningful
under `upper_wf_context`; it does not import the old exact context invariant.

The structural theory proves renaming, weakening and arbitrary well-typed
parallel substitution. Its substitution maps may contain cumulatively typed
arguments; no old `typing` premise is used. Lifting a substitution under a binder
preserves that invariant. Single-argument substitution consequently preserves
both term typing and type sorting, and substituted declaration types can extend
a valid cumulative context. `upper_typing_beta` proves root beta preservation,
including promoted and converted result types.
`upper_typing_validity` proves that a term's assigned type is sorted in every
valid context. In particular, sorting the substituted application result is now
a consequence of substitution, not an extra rule premise. These theorems need
no normalization or injectivity hypotheses.

The original counterexample
`(fun X : Type2 => forall y : X, X) Type0` now retains its type after beta
reduction. Its reduct keeps the two stored sort-2 annotations: `Type0 : Type1`
is promoted to `Type0 : Type2` when those bounds are checked.
`bound_uses_the_original_counterexample` proves literal equality with the old
counterexample's source and reduct, so the regression does not change annotations
or replace the tested term. Further examples cover nested products, use of the
reduct as another binder's domain, validity of the substituted context, and
rejection of universe lowering and insufficient product annotations.

`PCUICUpperBoundEquality.v` defines the declarative beta-conversion relation;
`PCUICUpperBoundConversion.v` re-exports it and provides typed endpoint
wrappers. The raw relation is independent of the typing judgment. It compares actual sort nodes by `eq_sort`, while product,
lambda and application congruence permit different recorded universe bounds.
Binder relevance is preserved. The relation has reflexivity, symmetry,
transitivity, congruence and beta; it does not yet include eta or proof
irrelevance. Typed endpoint wrappers validate each term independently, so
ignoring a bound in comparison does not waive its typing obligation.
Type conversion permits different endpoint sorting bounds; a common upper
bound can also be used to give both types the same sort.

Conversion is preserved by arbitrary parallel substitution. For well-typed
source syntax, pointwise convertible substitutions give convertible results,
including dependent annotations. The typed two-substitution theorem retains
both endpoint typings and conversion of their resulting types. Application
argument congruence handles the genuinely dependent case `f u : B[u]` versus
`f v : B[v]`. A regression uses `f : forall X : Type2, X`, with a beta redex and
its reduct as the two arguments, and proves that the resulting types differ
syntactically but are convertible. These theorems now cover derivations using
`ut_convert` as well as universe promotion.

`PCUICUpperBoundModel.v` proves confluence of parallel beta reduction in a
syntactic model that retains actual sorts, binder relevance and all dependent
term annotations, while omitting binder names and stored universe bounds.
Complete development gives the triangle and diamond properties; substitution
preserves parallel reduction. This proof does not assume normalization.
`PCUICUpperBoundInjectivity.v` proves that erasure commutes with substitution
and sends every raw conversion to joinability in this model. The converse is
proved for the supported variable/sort/product/lambda/application fragment,
using a canonical embedding and conversion round trips. Unsupported source
constructors map to one opaque node; no reflection claim is made for them.

Consequently, conversion of two products in the fragment implies equal binder
relevance and conversion of their domains and codomains in the original raw
relation. The typed corollary obtains the fragment premises from typing.
Sort conversion implies `eq_sort`; a sort cannot convert to a product in
either direction. These results handle arbitrary symmetry and transitivity
chains, not just direct congruence constructors.

`ut_convert` now lets an upper-bound term change its assigned type to a
convertible, independently sorted type. Renaming, cumulative parallel and
singleton substitution, typing validity, and root beta preservation are all
reproved for this enlarged judgment. Lambda inversion returns conversion
between its own product and the assigned type rather than literal equality.
The beta proof uses product injectivity to check the argument at the lambda's
own domain, substitutes it into the body, and converts the resulting codomain
to the application's expected type. Thus lambda and application annotations
may genuinely differ. `upper_sort_bound` similarly characterizes the assigned
type of a sort up to conversion; `upper_sort_bound_sort` supplies the universe
lower bound when the assigned type is itself a sort.

New regressions apply an identity whose domain and codomain are `Type1` using
application annotations that are beta aliases for `Type1`, with larger stored
bounds. The application and its reduct retain the alias as their assigned type.
They also exercise substitution through a conversion rule and prove rejection
of distinct universes, mismatched product components/relevance, universe
lowering, and assigning a product type to a sort.

`PCUICUpperBoundContext.v` proves context conversion for the replacement
judgment. Each assumption is sorted in its own prefix; converted declarations
may have different names and checked bounds, but must have matching relevance
and convertible types. Identity substitutions transport typing without changing
its subject or assigned type. The context relation is reflexive on valid
contexts, symmetric and transitive, and transport works in both directions.
This is conversion of declared types, not narrowing by strict subtyping.

`PCUICUpperBoundReduction.v` closes beta reduction under every term-valued
field of products, lambdas and applications, including dependent annotations.
`upper_typing_step` and `upper_typing_steps` prove contextual subject reduction
for this entire fragment in valid assumption contexts, preserving the original
assigned type. Reducing a binder domain transports the body into the changed
context; reducing a dependent argument converts its new natural result type
back to the old one. Reduction also commutes with arbitrary parallel
substitution. Separate theorems permit reduction of assigned types and context
declarations, including beneath retained dependent declarations, and combine
these with subject reduction. Stored universe bounds are never rewritten.

The new regressions cover every reduction position, a bound variable passed
through beta reduction beneath a lambda, genuinely dependent product bodies
and application results, three-step reduction through annotations and beta,
and reduction of a declaration beneath another declaration depending on it.
They also check bidirectional context transport with different bounds and
exclude disguising unequal universes as converted context declarations.

`PCUICUpperBoundSubtyping.v` adds product cumulativity to the replacement
fragment: domains remain convertible and codomains compare cumulatively,
including beneath further dependent products. The relation is defined over the
confluent model modulo joinability. Transitivity, antisymmetry modulo
conversion, product inversion, sort separation and arbitrary parallel
substitution are proved without normalization assumptions. Reflection of model
joinability back to raw conversion requires supported endpoints. Unsupported
constructors still erase to opaque, so this model must be extended before
adding typing rules for the rest of PCUIC.

`ut_subsume` now permits a term's type to grow along this relation, requiring
independent sorting of the target type. Lambda inversion returns subtyping of
its own annotated product to the assigned type. Beta preservation converts the
argument across invariant domains and then uses codomain subtyping after
substitution. Renaming, cumulative substitution, validity, universe lower
bounds and contextual subject reduction have all been reproved for this
stronger typing judgment.

`PCUICUpperBoundNarrowing.v` transports typing into contexts whose declarations
have smaller types. Both contexts are checked in their own prefixes; later
declarations may depend on earlier narrowed assumptions. The relation is
reflexive and transitive and includes context conversion, but is not symmetric.
The new tests pass a strictly promoted function as a higher-order argument,
reduce both resulting beta steps while preserving the assigned type, and
narrow a function declaration used by an application. They also cover retained
dependent declarations and reject reverse promotion, changed product domains
and changed relevance.

`PCUICUpperBoundComparison.v` supplies a total structural acceptance shortcut.
It ignores stored bounds and binder names, compares relevance and actual sort
nodes, and is proved sound for the new conversion relation. It succeeds on
identical terms typed in the fragment. A false result is **inconclusive**, not
rejection: the beta-redex/reduct regression both fails the shortcut and has a
conversion proof. A further regression accepts structurally equal products
with an invalid bound but proves the invalid endpoint untypable. Thus callers
must establish endpoint typing before treating a shortcut success as typed
conversion. This is not a reducing conversion checker or a typing algorithm.

The same comparison module now provides `upper_subtyping_shortcut`, ordering
actual sorts and recursively comparing product codomains while comparing
domains by the conversion shortcut. It preserves every successful conversion
shortcut and is sound for subsumption with typed source and sorted target.
Its false result is also inconclusive, as demonstrated by a beta alias below
a strictly larger universe. Neither shortcut validates stored bounds.

`PCUICUpperBoundPrincipality.v` proves principality for the replacement
judgment, including conversion and strict function subsumption. A total
annotation reader returns the type fixed by the annotated constructor (or the
shifted declaration for a variable). Every typing derivation has this same
readable, typable principal type below its assigned type. Any other least
assigned type is convertible to it. This is principality for the annotated
judgment; the reader does not minimize the bounds written into the syntax.
Reader failure excludes typing, but reader success alone validates nothing.
Checking a known typable subject against an independently sorted target is
equivalent to subtyping its principal type. Reduction, cumulative substitution
and context narrowing can lower the principal type, as their new theorems and
regressions demonstrate; literal reader-output preservation would be false.

`PCUICUpperBoundBidirectional.v` supplies mutually defined syntax-directed
inference and checking rules. Inference validates the immediate subterms,
stored bounds and relevance; subsumption occurs in checking. The rules are
sound, and complete for the replacement judgment in valid contexts. Checking
soundness requires its expected type to be independently sorted. Inference
returns exactly the annotation reader's result and is literally unique, even
when the subject also checks at a strictly larger type. The relation still
uses declarative subtyping premises: this proves the checker specification,
not an executable decision procedure or normalization theorem.

Nineteen new regressions cover higher-order inference, converted type aliases,
the original annotation counterexample before and after reduction, strict
principal-type decrease, narrowing and dependent lookup. Negative examples
show why a successful reader answer cannot replace checking: it accepts both
an insufficient product bound and an application whose function is a sort,
while the bidirectional or declarative rules reject them.

`PCUICUpperBoundEvaluation.v` adds executable contextual beta reduction and
bounded normalization over the supported syntax. Root beta takes priority;
otherwise the reducer visits all supported bodies and annotations, exposing
application functions before their arguments. A successful normalization
returns a supported term with no remaining contextual beta step, preserves
its original assigned type in a valid context, and is stable and unique as
the budget increases. Unsupported endpoints and exhausted budgets return
`None`; neither outcome rejects typing or conversion. A separate theorem
proves eventual success for a typed input supplied with accessibility for the
reduction relation. That theorem consumes strong normalization of the input;
it does not establish strong normalization of all typed terms. The reducing
conversion/subtyping acceptance functions normalize both operands and apply
the proved structural shortcuts. Success is sound and budget-monotone; false
is inconclusive, including when a raw looping term is compared with itself.

`PCUICUpperBoundChecker.v` implements the bidirectional validation by
structural recursion over annotated terms. It checks universe well-formedness,
relevance, domains, codomains, bodies, functions and arguments. Each comparison
has its own beta-step budget. Explicit conditionals check annotations before
their consumers; a failed recursive inference never supplies a type to a
comparison. Successful inference returns the annotation-determined principal
type and entails both bidirectional and declarative typing. `upper_check_at`
first validates the expected type at a supplied universe bound, then checks
the subject; success entails both typings. Context validity is still a caller
responsibility. Successful inference and checking remain successful with any
larger comparison budget. This is a sound, terminating bounded validator, not
a decision procedure: `None`/false includes insufficient comparison budgets,
and completeness of normalization-based comparison is not yet proved.

Forty-two new regressions cover alias exposure, dependent annotations,
root-beta priority, capture avoidance, higher-order function subsumption,
original counterexample preservation, universe flags, invalid annotations and
expected types, and unsupported syntax. A self-reproducing raw beta redex never
reports normality at any budget, while discarding it in a root beta step can
succeed. A well-typed alias application fails with a smaller comparison budget
and succeeds with a larger one, explicitly demonstrating why failure cannot
be interpreted as a negative typing decision.

The old `PCUICCumulativeCore.v` and its tests were first retained as a **retired
experiment**, documenting why exact-typing endpoints cannot support cumulative
substitution; route 2 has since deleted them (see the status note above), and
`PCUICUpperBoundTypingTests.v` no longer imports them. Its counterexample remains true of that old judgment; it does
not apply to `upper_typing`. The earlier comparator and certificate-based
`type_cumul` theorems still concern exactly typed endpoints and are not asserted
to decide this replacement judgment. Likewise, the old principal-inference and
conservativity theorems do not automatically transfer to the replacement.

All 198 regression examples pass in the targeted dependency build. All thirty-three
new files are included in the PCUIC project; build coverage accounts for 498
sources. A full checkout build was not run. Eighteen audits cover model
confluence, the reflection/injectivity bridge, conversion-enabled substitution,
beta preservation, validity, typed conversion, and regressions. Sixteen further
audits cover context transport, contextual reduction, reduction of types and
context declarations, and the dependent regressions. Twenty additional audits
cover cumulative subtyping, the strengthened typing and preservation results,
narrowing, structural acceptance and the higher-order regressions. Eighteen
further audits cover principality, bidirectional soundness/completeness and
the new regressions. Twenty-four additional audits cover bounded evaluation,
its conditional accessibility theorem, executable validation, budget
monotonicity and the new regressions. Their only global assumption names are the existing primitive carrier types
`PrimFloat.float`, `PrimInt63.int`, and `PrimString.string`. No normalization or
injectivity hypotheses, admits, or new axioms were added.

The annotation/substitution counterexample is fixed and conversion is enabled
in the replacement fragment, but production cumulativity remains unfinished.
Product cumulativity, context narrowing and contextual subject reduction now
cover the replacement fragment, not the remaining PCUIC constructors.
Confluence and preservation do not establish normalization or a total
conversion algorithm. Strong normalization of all well-typed inputs,
completeness of reducing comparison, an unbounded checker, context validation,
lets, globals, inductives, recursive definitions and quotients remain to be
integrated. The production comparator, `cumulSpec0`,
typing rules, checker and quotient rules remain unchanged.

### Template inductives by translation (irrelevant variance)

Design (decided with the user; the quoter part is implemented, see
"Quoter translation" below).
A Rocq template inductive is imported as a universe-polymorphic CUMULATIVE
inductive with one universe variable per template level, and each of those
variables gets `Variance.Irrelevant` in `ind_variance`. The quoter computes an
explicit instance for every occurrence, from the sorts of the parameters at
that occurrence. Instances are frozen at quote time whereas Rocq recomputes
template sorts after substitution, so an occurrence obtained by reduction,
such as `prod@{w,w} nat nat`, must be identified with the quoted
`prod@{Set,Set} nat nat`. Cumulativity covers the typing direction
(`Set <= Type@{w}`); irrelevance covers the conversion direction: for a fully
applied `tInd`/`tConstruct` (always the case in this syntax) the instance at
an irrelevant position is ignored, since the parameter arguments determine
the sort. Template occurrences that Rocq lowers to `Prop` (all
parameters carrying the conclusion quality are propositions) are quoted as
occurrences of a specialised copy of the block at `Prop` (see below).

Soundness argument. An irrelevant level must be determined by the
parameters, so it may occur only in the parameter context, the index
context, the conclusion sort/arity (all instantiated by the supplied
arguments or fixed by them), and annotations (checked bounds that duplicate
the sorts of the types they annotate). It must not occur in any sort node or
universe instance of the constructor arguments, the constructor indices or
the projection types, except in a recursive occurrence of the block itself at
its own abstract instance (template `list@{i}` stores `list@{i} A`), which
Template's translation turns into a variable anyway. Under this condition two instances that
agree off the irrelevant positions instantiate the block's data to the same
terms up to annotation sorts; on the cumulative fragment that is
`upper_conversion` (`irrelevant_instances_upper_conversion`). A block that
stores a `Type@{i}` in a field is rejected: its level cannot be recomputed.

What is in place (files under `pcuic/theories/Conversion/`):

- `PCUICNormalVariance.v`: `nf_erase` erases the irrelevant instance
  positions of every `nfInd`/`nfConstruct` node, read from a lookup
  `inductive -> option (list Variance.t)` (a checker takes it from
  `ind_variance`); `normal_form_variance_eqb`/`_leqb` compare the erased forms
  with the unchanged `normal_form_eqb`/`normal_form_leqb`, so the comparison
  stays structural and syntax directed. Proved: reflexivity, symmetry,
  transitivity, antisymmetry, inclusion of the invariant comparisons,
  identity without irrelevant positions (`nf_erase_no_irrelevant`), and
  `normal_form_variance_eqb_ind`/`_construct` (instances agreeing at relevant
  positions compare equal). Relevant positions stay invariant: no covariant
  inductive cumulativity is added.
- Well-formedness condition (`pcuic/theories/PCUICAst.v`, section
  `IrrelevantFree`): `pcuic_inductive_variance_ok kn mdecl :=
  variance_universes_ok mdecl && irrelevant_variance_ok kn mdecl`.
  `variance_universes_ok`: `ind_variance = None`, or `Some v` on a polymorphic
  block with `#|v|` equal to its number of levels (`Some _` on a monomorphic
  block is rejected). `irrelevant_variance_ok kn mdecl`: with
  `irr := irrelevant_positions v`, every constructor's `cstr_args` (types and
  bodies) and `cstr_indices`, and every `proj_type`, satisfies
  `irr_free irr own`, where `irr_free` checks sort nodes and universe
  instances (`tSort`, `tConst`/`tInd`/`tConstruct`, case `puinst`, primitive
  array universes) and `own := own_occurrence kn #|ind_bodies| (abstract
  instance)` exempts the block's own occurrences, exactly the occurrences
  Template's `abstract_inductive_block` abstracts. It is the new field
  `onVariance : inductive_variance_ok mind mdecl = true` of
  `EnvironmentTyping.on_inductive`; the generic side takes
  `inductive_variance_ok : kername -> mutual_inductive_body -> bool` (and its
  stability under `arities_decl`) as parameters of the `TermUtils` signature
  (`common/theories/Environment.v`), which `PCUICTermUtils` instantiates with
  `pcuic_inductive_variance_ok`. The orphan comment in `EnvironmentTyping.v`
  now points to it.
- Template checker (`template-pcuic/theories/PCUICToTemplateVariance.v`):
  `template_variance_okb raw` decides the condition on the Template block,
  with `template_variance_okb_trans : trans_minductive_body kn md = Some raw ->
  template_variance_okb raw = pcuic_inductive_variance_ok kn md` (and
  `template_variance_universes_ok` for the arity stage, which sees no
  constructors). `direct_arities` checks `template_variance_universes_ok`
  (`arities_decl` keeps only that half: `pcuic_inductive_variance_ok_arities`),
  and `direct_inductive` checks `template_variance_okb` on the finished block;
  soundness and completeness (`direct_arities_correct/_complete`,
  `direct_inductive_sound/_complete`) are reproved, so
  `check_template_kernel_environment_sound/_complete` keep their statements.
  The Lean importer emits `ind_variance := None` (`export/theories/LeanTranslate.v`),
  which the condition accepts. `template_term_ind` moved here from
  `TemplateExportSupport.v`.
- `PCUICTemplateVariance.v`: `irr_free_annotated` (also reading annotation
  types) and the soundness lemma on the upper fragment.
- `PCUICTemplateVarianceTests.v` and
  `template-pcuic/theories/PCUICToTemplateVarianceTests.v` (the Template
  decision on the translated fixtures, agreeing with the PCUIC one): a
  `prod`-like block with both levels irrelevant, and a template `list` with a
  recursive occurrence at its own instance, are accepted; the wrong variance
  length, variance on a monomorphic block, and `list` at a foreign instance
  are rejected; a field storing `Type@{i}`, or `i` in an instance
  of an argument type, is rejected; `prod@{w,w} nat nat` and
  `prod@{Set,Set} nat nat` compare equal (both directions of the order), and
  are distinguished by the invariant comparison and at an invariant position.

What was already in place, and why the exact conversion is unchanged.
`PCUICEquality.v` already has `cmp_universe_variance` (Irrelevant => True),
`cmp_opt_variance` and `global_variance_gen` (a fully applied `IndRef` reads
`ind_variance`; a fully applied `ConstructRef` is `AllIrrelevant`), used by the
legacy `eq_term_upto_univ` `eq_Ind`/`eq_Construct`. The exact conversion
`cumulSpec0` (`cumul_Ind`/`cumul_Construct`), `normal_form_eqb`, and the safe
checker compare instances pointwise. They are deliberately not changed:
exact typing checks each argument against the parameter types instantiated by
the instance, so in a well-typed occurrence the template levels are pinned by
the argument sorts and `prod@{w,w} nat nat` is not exactly typable unless
`w = Set`; skipping positions there would only break the endpoint typing of
`cumul_Ind` (the right endpoint's sort `ind_sort@[u']` differs). The template
identification arises only in the cumulative world, where it lives on the
normal-form order.

Ruling (2026-10-27): the exact rules stay pointwise. Making `cumul_Ind`/
`cumul_Construct` skip irrelevant positions would falsify the open
statements as stated: `Property1` (`dtca_Ind` concludes equal instances;
`Inductive P@{i} : Set := mk` with `i` Irrelevant gives convertible
`P@{a}`, `P@{b}` at `Set`) and `Property2` (convertible neutrals with
syntactically equal normal forms). When inductives enter the cumulative
fragment, the variance-aware comparison goes into that fragment's own
conversion relation, leaving the exact layer and its assumptions unchanged.

Open:
- The well-formedness condition reads only what Template keeps, so it does
  not look at stored annotation types (`tLambda` codomain, `tApp`
  domain/codomain, `tLetIn` body type, case `psort`, projection instance and
  parameters). The soundness lemma on the upper fragment
  (`irrelevant_instances_upper_conversion`) assumes the stronger
  `irr_free_annotated`, which also reads those annotations, because
  `upper_conversion` compares them. Frozen annotations mentioning an
  irrelevant level are to be handled with the variance-aware conversion of the
  cumulative fragment (they are checked bounds there).
- `nfCase`/`nfProj` instances are still compared pointwise; once cases enter
  the cumulative fragment their instance should be erased like the block's.
- `SProp` lowering: not produced by Rocq 9.1 (a template parameter cannot be
  instantiated by an `SProp` type: `fun P : SProp => prod P P` is a universe
  inconsistency), so the quoter keeps a clear error for it.
- The importer direction (Template -> Rocq unquoting) erases the instances of
  template inductives and maps a copy `<label>@Prop...` back to the original
  block (`denoter.ml`, `unquote_inductive_instance`; `constr_denoter.ml`,
  `unquote_inductive_kn`), so a quoted term reads back to the original; this
  adaptation (original term = translated term with the template instances
  erased and the copies renamed to their originals) is a remark, not a proved
  statement.
- The copies at `Prop` are a quoter-side construction: nothing on the
  Template side relates a copy to its original (no statement that the copy is
  the original's instance at `Prop`), and conversion does not identify
  `prod@Prop A B` with `prod A B` (Rocq never needs it: an occurrence's
  lowering is determined by its parameter sorts).
- Levels used inside constructor arguments are made `Invariant` (e.g. `nest`
  above). This is conservative: a nested occurrence `wrap@{u} A` is itself
  irrelevant in `u`, so a finer analysis could keep such levels `Irrelevant`.
- The direct-checker tests run on `wrap`, `nest`, `both`; `prod` and `list`
  are accepted too (checked by hand) but take 2 to 5 minutes each.

#### Quoter translation (implemented)

Rocq 9.1 exposes template data in `mind_template : template_universes option`
(`template_param_arguments`, `template_concl`, `template_context` binding the
template levels and qualities, `template_defaults`), the block itself being
`Monomorphic`; the raw `mind_params_ctxt`, arities and `mind_sort` mention the
bound levels (`Var i`). The quoter (`template-rocq/src/quoter.ml`) now emits,
for a template block:
- `ind_universes := Polymorphic_ctx` over the universe part of
  `template_context` (with its universe constraints; sort qualities are
  translated as `Type`, as elsewhere in the quoter), the raw contexts and
  sorts referring to these levels as `lvar i` (no default substitution);
- `ind_variance := Some v`, `v_i = Irrelevant` unless level `i` occurs in a
  constructor argument context, a constructor's conclusion indices or a
  projection type (including through the instance computed for a nested
  template occurrence), where it is `Invariant`. The produced blocks therefore
  satisfy `template_variance_okb`. Example: `#[universes(template)] Inductive
  wrap (A : Type) : Type := mkw : A -> wrap A` quotes with params
  `A : tSort (sType (lvar 0))`, `ind_sort := sType (lvar 0)`,
  `Polymorphic_ctx (AUContext.make [nAnon] empty)`, `Some [Irrelevant]`;
  `prod`/`sum`/`sigT` get `[Irrelevant; Irrelevant]`, `list`/`option`/`eq`
  `[Irrelevant]`.
- Every `tInd`/`tConstruct` occurrence and every `tCase` (`puinst`) on a
  template block gets the instance the Rocq kernel computes: the sort of each
  parameter argument as in `Typeops.make_param_univs` (via
  `Retyping.get_type_of` and `dest_arity`), then
  `Inductive.instantiate_template_universes`, with `template_defaults` for
  levels not fixed by an argument. Instances may be algebraic: `prod nat nat`
  gets `[Set; Set]`; in `fun A : Type@{u} => list (list A)` the inner `list`
  gets `[u]` and the outer `[max(Set, u)]`. The default levels are added to
  the quoted universe set.
- `Prop` lowering, by specialised copies (`Quoter.template_copy`): when the
  block's conclusion is not `Prop` but `template_subst_sort` gives `Prop` at an
  occurrence (`prod True True`, `mkw True I`), the occurrence (`tInd`,
  `tConstruct`, the `tCase` inductive and `puinst`, and a `tProj` whose
  argument's type is lowered) refers to a copy of the whole mutual block,
  emitted once per quoted environment (memoised on the block and the
  quality assignment) right after the original block. The copy:
  - is named `<label>@Prop` (its bodies `<typename>@Prop`, constructor names
    unchanged), or `<label>@Prop_<code>` when only some template qualities are
    lowered (`code` = `P`/`T` per quality). `@` cannot occur in a Rocq
    identifier, so the name cannot clash with a user name; Template kernames
    are strings and the direct checker accepts it;
  - substitutes the template qualities (`Prop` for those Rocq lowers, `Type`
    for the others) in the parameters, arities, sorts, relevances, constructor
    and projection types, so the lowered parameters become `Prop` and the
    conclusion sort `Prop`; its own recursive occurrences point to the copy;
  - keeps polymorphic the template levels that still occur, renumbered, with
    `Irrelevant` variance (`Invariant` under the same constructor-argument
    rule as above), and is `Monomorphic_ctx` without variance when none
    remains; occurrences get the computed instance restricted to these levels;
  - is type-checked by the Rocq kernel (`IndTyping.typecheck_inductive` on the
    copy as a mutual inductive entry), which also computes its eliminations
    (`mind_squashed`, quoted as `ind_kelim`). The quoter fails if the copy has
    fewer eliminations than the original block, since Rocq eliminates a
    lowered occurrence as the original (for `prod True True`, into `Type`). This
    cannot happen for Rocq template blocks: a block lowerable to `Prop` has at
    most one constructor, whose arguments are all in lowered parameter sorts,
    so the copy has singleton elimination (`IntoAny`).
  Example: `prod True True` quotes as `tApp (tInd prod@Prop []) [True; True]`
  with `prod@Prop` (in `Corelib.Init.Datatypes`) having parameters
  `A B : tSort sProp`, one body `prod@Prop : Prop` with constructor `pair`,
  `ind_kelim := IntoAny`, `Monomorphic_ctx`, `ind_variance := None`; for
  `#[universes(template)] Inductive tm2 (A B : Type) : Type := mkt2 : A -> tm2 A B`
  (`B` does not reach the conclusion sort, so `tm2 True nat : Prop`),
  `tm2 True nat` uses `tm2@Prop` with `A : tSort sProp`, `B : tSort (sType (lvar 0))`,
  `Polymorphic_ctx [nAnon]`, `Some [Irrelevant]` and instance `[Set]`.
  Blocks concluding in `Prop` (`eq`) are not copied. `list True : Set` is not
  lowered (its sort contains `Set`), nor is `prod nat True`. `SProp` lowering
  does not occur in Rocq 9.1 and is an error.
- Tests: `safechecker/theories/TemplateQuoteTemplateTests.v` (variances and
  `template_variance_okb`, instances including two different instances of
  `wrap` in one body and a case, the direct checker accepting the quoted
  `wrap`, `nest`, `both`; the copies at `Prop`: `prod True True`, `mkw True I`,
  the partial copy `tm2@Prop`, the shape of `prod@Prop` (parameters, sort,
  universes, variance, `template_variance_okb`, `ind_kelim`, position after
  `prod`), a term mixing `prod nat nat` and `prod True True` with the copy
  emitted once, matches on lowered occurrences into `Prop` and into `Set`, the
  read-back by unquoting, and the absence of `SProp` lowering) and
  `safechecker/theories/TemplateQuoteTemplatePropTests.v` (the direct checker
  accepting `wrap@Prop`, `prod@Prop`, `tm2@Prop` and the matches `unwrap_true`
  (into `Prop`), `wrap_true_nat` (into `Set`), `fst_true`).
  Quoted Rocq `Prop` is checked in the checker's `Prop` flavour
  (`direct_global_declaration false`, `direct_inductive false`: `wf_sort sProp`
  holds exactly when `use_sprop = false`). `quot_step`
  (`TemplateDirectQuotTests.v`) now also steps a two-constructor match on a
  non-boolean scrutinee (e.g. a list) whose value computes to a constructor;
  `prod@Prop` needed it.

## Persistent algebraic universe states (`efficient-algebraic-universe`)

The second pass shares one prepared checking model across each constant or
mutual block's conversion, instance, arity, constructor, and sort-bound checks.
Declaration admissibility retains its independently extended global model.
Complete-check benchmarks and their limitations are recorded in the safechecker
README and `tools/benchmarks/universe-environments.json`. The branch integrates
`fully-annotated-syntax` through `2e4dbc319`; both checker builds and the universe
and environment extraction suites pass without new theorem assumptions.

Added a certified persistent model interface in `common/theories/UniverseState.v`
and wired it into the curried universe decisions, Template comparison callbacks,
instance checking, constructor bounds and declaration-universe validation.
The environment walk shares its prepared global universe checker; each declaration
extends that state independently. Equality issues one `Eq` query instead of
preparing separate models for both inequalities. Runtime proof fields erase.

New state/decision theorem audits are closed under the global context. The
standalone extracted regression and differential suite is
`python3 tools/test-universe-state.py`; `--benchmark` compares model reuse with
the previous implementation, including preparation costs. No result cache or
restricted graph solver has been introduced. The full safechecker build and all
13 extracted environment regressions (`python3 tools/test-direct-environment.py`)
also pass.

## Current implementation: direct checker only (2026-10-22)

The older annotated recovery checker, bounded normalization/positivity
evaluators, and budget-search wrappers have been retired at the user’s request.
The direct Template and staged checkers and the separate UntypedSafeChecker
remain, with their existing soundness and completeness contracts. Shared
metadata, typing, and certificate lemmas are retained even where their filenames
originate in the older development. See [the SafeChecker README](safechecker/theories/README.md)
for the supported entry points. Historical entries below may refer to retired
modules. This retirement adds no standalone axiom or admission.

This is a review document for the specification (`cumulSpec0`, `typing`, the
declarations' well-formedness), organised by theme rather than by date:

1. what still needs your ruling;
2. decisions taken without you;
3. the changes themselves, grouped by what they change;
4. where the development stands and what it still assumes.

Each entry gives the counterexample or the reason and stops. The detailed
narrative is in git:

- the dated work log this file replaced: `git show 6a9cc119f:TO_REVIEW.md`;
- the older 193-section log: `git show eb88a8f0:TO_REVIEW.md`. The comments
  in `pcuic/theories` that cite "section N of TO_REVIEW.md" use those numbers,
  and so do the bracketed numbers `(N)` below;
- a commit hash next to an entry is the commit that introduced it; read the
  entry in full with `git show <hash>:TO_REVIEW.md`.

Guiding principle for the spec: a `cumulSpec0` rule carries the premises of its
`type_*` rule, and a node carries every variable its rule speaks about, with
duplicated data COMPARED (never forced equal) at the types the typing rule
gives it. The shape reference for the typed conversion is logrel-mltt, branch
`impredicativity-cast-compute-refl`, `Definition/Typed.agda`.

---

## 1. What needs your ruling

### 1.1 The large-elimination test for SProp subsingletons (`e75a09764`, 2026-10-20)

In `check_ind_sorts` (`common/theories/EnvironmentTyping.v`), an SProp
inductive with one constructor may eliminate into any sort when every relevant
field occurs literally as an index of the constructor's conclusion
(`constructor_indices_cover`, positions counting lets). With no constructor it
always may; with several it never may. This is Lean's subsingleton rule. It
subsumes the old rule (all fields are proofs) and gives `Eq`, `HEq` and `Acc`
large elimination. Decidability of conversion is kept by the existing ban on
unfolding fixpoints over proofs, not by this rule.

The singleton reduction (the irrelevant iota rules) gains
`constructor_fields_are_proofs cdecl = true`. It rebuilds every field as an
irrelevant projection, so an inductive with an index-determined data field
eliminates by ordinary iota only. Lean's K-like reduction is narrower still: it
needs a constructor with no fields.

**Question:** is the literal occurrence test `In (tRel k) cstr_indices` (what
Lean checks) the right one?

### 1.2 Matches and fixpoints on records are ruled out (`8571bf412`, `f7999a5c1`)

Record eta relates a stuck record `x` to the constructor applied to its
projections. So `match x with mk a => 0` is declaratively `0`, and a
fixpoint recursing on a record unfolds whatever `x` is. Weak head reduction
does not eta expand a stuck scrutinee, so no syntax-directed algorithm can be
complete with these terms in the language. There are two repairs:

- **rule them out (implemented).** `case_side_conditions` has
  `no_eta : eta_record idecl = false`, and `wf_fixpoint` has
  `check_no_projections` (which tests the same criterion) on the recursive
  block. Nothing becomes inexpressible: by eta, a match on a record equals its
  branch instantiated with the projections. For a unit record the branch takes
  no arguments.
- **reduce them**, as Lean's kernel (`toCtorWhenStructure`) and Rocq's
  (`eta_expand_ind_stack`) do. This means a weak head rule that projects out
  of a non-constructor scrutinee of record type, with its determinism,
  soundness and normalization consequences.

The first is much smaller. The second is closer to Lean, and is needed if a
translation from Lean should keep `casesOn` on structures as a match.

### 1.3 Structure-like inductives without projections are not records (`f7999a5c1`, 2026-09-29)

Record eta is keyed on `eta_record` (`PCUICCumulativitySpec.v`): one
constructor, no indices, and `#|ind_projs|` equal to the number of the
constructor's non-let arguments. This covers the zero-field case (eta for
unit, which used to be missing from the spec itself).

**Deliberate divergence from Lean:** Lean treats every one-constructor,
non-indexed inductive as structure-like, including one that declares no
projections but has fields. Here such an inductive is not a record, so it has
no eta, and matching on it stays allowed (it is the only way to eliminate it).
Closing the gap needs the eta-expanding weak head rule of 1.2.

### 1.4 `dn_neutral_proj` carries `consistent_instance_ext` (`fe8c0340c`, 2026-09-30)

When `cumul_Proj` started comparing the projection's universe instance instead
of sharing it, `type_Proj` and the normalization rule `dn_neutral_proj` (in
`Conversion/PCUICDeepNormal.v`) gained the premise that the recorded instance
is declared. There were two options:

- the premise on the rule (chosen). This makes the normalization ASSUMPTION
  ask for more, although the fact follows from the typing it presupposes;
- letting `PCUICDeepNormal.v` derive it through the typing boundary. That
  would make `normal_derivation_typing`, today `wf`-free, depend on `wf Σ`,
  and would pull the typing boundary under the normalization layer.

The criterion behind the choice is the one `type_Ind`, `type_Construct` and
`type_Const` follow: a rule states that the instance its node records is
declared.

### 1.5 Property 1 is assumed in its SORTED form (`c3a271b26`, 2026-09-23)

`Property1` (`DeepTypeCtorInjStatement`, `Conversion/PCUICNormalInjectivity.v`)
relates two weak head normal types, EACH typed at a sort, that are related by
`cumulSpec0` at a sort. Its product case returns the domain and codomain
comparisons with their endpoints typed at the comparison's sort. Its neutral
case types both sides at the conversion's own sort.

The reason: the unsorted form returns conversions at existential sorts, with
nothing typing the components there. Bridging that gap is the conversion
boundary applied to a conversion that injectivity produced. Such a conversion
is not a sub-derivation of anything, so the size-bounded boundary available
inside `cumul_typing` does not reach it.

**This is a strengthening.** It is equivalent to the unsorted form only under
the conversion boundary. Arguing for it: the semantics (a logical relation at a
product) gives typed components.

### 1.6 `ind_type_sort` may be removable (`85c004e63`, `f75562469`)

`one_inductive_body.ind_type_sort` records the sort of the arity. It was added
because `arities_context` built a `vass` from `ind_type` alone, and that
context is now gone. Its only remaining reader is `idecl_binder`
(`Syntax/PCUICCases.v`), where only the binder NAME matters to `wf_predicate`.
It is pinned by `ind_type_sort_eq`. It is kept for now. **Question:** remove it,
or keep it as recorded data?

### 1.7 `destArity_spec` holds only under `sorted_arity` (`edd37e7b3`)

`destArity` keeps each binder's domain sort but forgets the codomain sort a
node records, while `it_mkProd_or_LetIn` recomputes those sorts. So the old
`destArity_spec` is false: a `tProd` whose recorded codomain sort is not the
computed one refutes it. It is now stated under `sorted_arity T u`
(`Syntax/PCUICLiftSubst.v`); a well-typed arity satisfies the predicate.
**Alternative:** make `destArity` check the recorded sorts and fail on a
mismatch, which turns a syntactic function into one that tests sorts.

### 1.8 Two strengthenings of the guard contract (`ef2dfeb4e`, `4c7a14c16`)

The guard condition is abstract. Like `checker_flags`, the guard checker
(`PCUICGuard.GuardChecker`) is a parameter of the whole
development, passed as a class argument `{gc : GuardChecker}`, and its
contract (`PCUICGuardSpecification.GuardCheckerCorrect`) is a hypothesis
`{gcc : GuardCheckerCorrect}` of the theorems that use it. Nothing about the
guard is postulated. Besides the guard, a checker gives the obligations
`type_Fix` asks to be typed (`guard_obligations`); their laws are the class
`PCUICGuardObligations.GuardObligationsCorrect`, the third field of
`GuardCheckerCorrect` next to the `Fix` and `CoFix` records. Two instances: `accept_all_guard`
(`PCUICUncheckedGuard`, every block accepted, no obligations, every law
trivial) and the recursor-shaped guard `structural_guard_checker`
(`PCUICStructuralGuard`, in `safechecker/theories/GuardChecker/` like every concrete
guard: PCUIC depends only on the interface), whose contract is
`PCUICStructuralGuardCorrect.structural_guard_checker_correct`. It runs its
check on the nameless annotation skeleton of the block and of the inductive
block it looks up (`FixShape.skeleton_accepted`), so it reads neither
annotations nor binder names and accepts alpha-equivalent blocks alike
(`guard_eq_term`, `PCUICFixShapeAlpha.skeleton_accepted_upto_names`). The annotation checks the guard used to make
are made by the obligations, which are the unsatisfiable `annotation_mismatch`
when they fail; `type_Fix` accepts the same blocks as before
(`PCUICFixShapeSkeletonCheck.fix_obligations_skeleton` and its corollary
`fix_guard_premises`). Stability of the fixpoint guard under universe
instantiation and renaming is upstream's, with `wf Σ` added to
`guard_inst_condition` and `guard_rename_condition` (the looked-up inductive
declarations must be closed), and the typed obligations of a guarded block
move with it (`PCUICFixObligationSubst`, for every guard). Two fields make the
contract stronger:

- `guard_extends` asks for `lookup_agree Σ Σ'` instead of `extends Σ Σ'`. The
  four conditions are: universes grow, retroknowledge grows, lookups agree,
  and containment is preserved. This is forced by `arities_env` (3b), which
  is not well formed and is not an `extends` of the prefix. Every concrete
  checker satisfies it, because a guard reads the environment only by lookup.
- `guard_term_reannotation` and `guard_environment_reannotation` (2026-10-21):
  acceptance survives equal computational skeletons of the recursive
  definitions and matching global lookups modulo declaration skeletons. A
  verified guard must prove both; the current one does.

Since the obligations read annotations, the Fix case of the retired
annotation-recovery completeness needed the obligations of a reconstructed
block to validate; that layer is gone with the annotated checker, and nothing
in the remaining development assumes it.

The axiom `guard_red1` (guard preserved by a one-step reduction) was dropped.
**Please confirm** that these are acceptable shapes for the guard contract.

### 1.9 The Template guard and its coincidence with PCUIC's (2026-10-22)

`TemplateGuardSpecification.v` declares a decidable guard on Template recursive
blocks (the class `TemplateGuardChecker`, a parameter `{tgc}` like
`checker_flags`), seen in a staged Template environment, and states as the
class `TemplateGuardCoincide` (a hypothesis `{tgco}`) that for every PCUIC
block `mfix` in `Γ` over `Σ`, and every staged translation `ds` of `Σ`'s
declarations:

    template_guard ... ds is_cofix (trans_local Γ) (map template_erased_definition mfix) = true
    <-> fix_guard Σ Γ mfix      (cofix_guard for cofixpoints)

The kernel's syntactic restrictions `wf_fixpoint`/`wf_cofixpoint` (every body
a lambda, each recursive argument or conclusion an inductive of one completed
block of the right finiteness, no eta record) are not part of the coincidence:
`TemplateRecursiveWellformed.v` decides them on the Template block
(`direct_wf_fixpoint`, `direct_wf_cofixpoint`, reading the staged
environment) and proves them sound (`direct_wf_fixpoint_sound`, under
`Property1`: `trans` flattens an inductive node's spine, and only typing
excludes a node applied further) and complete (`direct_wf_fixpoint_complete`,
syntactic except that the kernel's verdict concerns a declared block, which
has a body, so its staged entry is completed) for every block whose
definition types are typed; `direct_wf_fixpoint_agrees` is the equivalence.
`template_recursive_guard` conjoins the Template guard with these checks;
`template_guard_sound` and `template_guard_complete` are its specification,
and `check_template_kernel_environment` runs it. Its certificate
`direct_kernel_environment_certificate` has the two guard checkers as
parameters and carries the flags, `GuardCheckerCorrect`,
`TemplateGuardCoincide` and `TemplateGuardObligations` (which depend on the
flags) as fields. Soundness yields `∑ cf Σ, @wf cf gc Σ * ...`; completeness
takes all four classes as arguments. One choice to check:

- The coincidence is stated for every block, typed or not. The previous
  interface (`direct_recursive_guard_spec`) only asked it of well-typed
  blocks, which is weaker and would suffice.

With obligations in `type_Fix`, a separate class `TemplateGuardObligations`
(a hypothesis `{tgob}` of `template_guard_sound`, `template_guard_resources`,
the certificate and the completeness theorem) states
`template_guard_obligations`: an accepted block of fixpoints with typed
definitions has typed obligations.  Every Template guard satisfies it at a
PCUIC guard without obligations (`template_guard_obligations_none`).

Extraction passes `direct_unguarded_template_guard`
(`TemplateDirectUnguardedGuard.v`) at `accept_all_guard`: the Template guard
accepts every block, as `accept_all_guard` does, so it satisfies
`TemplateGuardCoincide` (`direct_unguarded_guard_coincide`) and
`TemplateGuardObligations` (`direct_unguarded_guard_obligations`), and
`template_recursive_guard` then runs exactly the oracle `direct_unguarded_guard`
(`direct_unguarded_recursive_guard`), whose own specification is
`direct_unguarded_guard_spec`.

### 1.10 Lean's quotient types as declarations and a reduction (2026-10-23)

Lean's `Quot`, `Quot.mk`, `Quot.lift` and `Quot.ind` are constants without a
body. `constant_body` (`Environment.v`) has a field `cst_quot : option
quot_kind` with `quot_kind := QuotType | QuotMk | QuotLift | QuotInd`;
ordinary constants carry `None`. The well-formedness of a constant
declaration (`on_constant_decl`) keeps the typing of its type and body and
adds `on_quot_decl`: a constant with `cst_quot = Some k` has no body, a
polymorphic `cst_universes` with the right number of levels (one, two for
`Quot.lift`) and no constraints, and a type syntactically equal to the schema
`quot_type quot quot_mk eq k`. The schema is built from `tProd`, `tSort`,
`tRel`, `mkApps (tConst ...)` and the fully applied `tInd (mkInd eq 0)`,
with `Prop` read as `sSProp` and the levels as `Level.lvar 0` and
`Level.lvar 1`. Choices to check:

- The kernel names of `Quot`, `Quot.mk` and `Eq` that the schema mentions
  come from three new `Retroknowledge` fields `retro_quot`, `retro_quot_mk`
  and `retro_eq : option kername`, as for the primitive types. A missing
  name makes every quotient declaration ill-formed (`quot_schema` is `None`).
  The schema needs `tConst` in the `Term` signature, which was added. The
  shape of `Eq` is checked syntactically for `Quot.lift` (`quot_eq_shape`,
  the third conjunct of `quot_names_kinds` at `QuotLift`, 2026-10-23): the
  name `retro_eq` is an inductive block with one level and no constraints,
  two parameters, one body in `sSProp` with one constructor, whose
  parameters and indices are the three assumptions `α : Sort u`, `a : α`,
  `b : α` (as `[tRel 1; tRel 0; tSort (sType u)]`, latest first). This is
  Lean's `check_eq_type` and what the direct checker needs to type the
  `tInd eq` node of the schema (`PCUICQuotSchemaTyping.eq_ind_typed`); the
  schema is checked against the declared type, not typed again. Since
  2026-10-24 the predicate also pins the shape of the constructor, as
  `check_eq_type` does for `Eq.refl : Eq α a a`: `cstr_args = []` and
  `cstr_indices = [tRel 0]` (the index is the parameter `a`). Without this
  an `Eq'` whose constructor is `forall α a b, Eq' α a b` would pass the
  shape check, every `respect_ty` would be inhabited, and the reduction
  of `Quot.lift f h (Quot.mk r a)` to `f a` would be unsound for the
  intended semantics (nothing would tie `f` to the relation). The model's
  `eq_shape` (`setmodel/theories/ConsistencySpec.v`) pins the same
  constructor. The Template check (`direct_eq_shape`) reads the index on
  the declaration as stored, open over the block's arity below the
  parameters; its soundness and completeness use the well-formedness of the
  environment to know the block has two parameters, so the stored index is
  `tRel 0` as well.
- The retroknowledge names are tied to the declared constants (2026-10-23):
  `quot_names_kinds` asks that a constant of kind `QuotType` be the one
  `retro_quot` names and a constant of kind `QuotMk` the one `retro_quot_mk`
  names, so there is exactly one `Quot` and one `Quot.mk`, as in Lean. The
  conversion rules still key on the kinds. See 1.11 for why.
- The four constants are not required to be declared in order; the typing
  of the schema already forces `Quot` to be declared before `Quot.mk`, and
  `Quot.mk` and `Eq` before `Quot.lift` and `Quot.ind`.
- The reductions are the two rules `cumul_quot_lift` and `cumul_quot_ind` of
  `cumulSpec0`, in the style of `cumul_fix` and `cumul_proj`: the redex is a
  spine of six (five) nodes and further arguments on the constant of kind
  `QuotLift` (`QuotInd`), typed as a whole at `T`; the sixth (fifth) node's
  argument is a spine of three nodes on the constant of kind `QuotMk`; the
  reduct `mkApps f (fa :: args)` is typed at the same `T`, where `f` is the
  fourth node's argument and `fa` is any annotation whose argument is
  `Quot.mk`'s third argument. Typing the reduct is a premise, as at
  `cumul_proj`, because reading `f`'s type off the schema instantiated by the
  spine would need injectivity; the rule compares nothing else and forces no
  annotation. Both sides are typed by the premises, so the boundary lemma is
  `conv_boundary_quot`.
- Rocq's quoter never produces a quotient constant and leaves the three
  retroknowledge names empty. The Lean importer (`export/theories/LeanTranslate.v`,
  2026-10-24) emits Lean's `quotInfo` declarations at sort mask 0 as
  quotient declarations: `ConstantDecl` without a body, `cst_quot = Some k`,
  Lean's universe parameters without constraints, the type
  `LeanQuotient.quot_prim_type k` (the Template rendering of the schema,
  checked against `trans (quot_type ...)` in `TemplateExportPipelineTests`),
  and the relevance of the schema's sort; the environment's retroknowledge
  sets `retro_quot`, `retro_quot_mk` and `retro_eq` to the kernel names of
  `Quot@0`, `Quot.mk@0` and `Eq@0` when they are declared, and `Eq@0` is
  translated with no universe constraint (`quot_eq_shape`). The exported
  types are still checked by conversion through the certificate constants.
  The specialisations with the quotiented type in `SProp` are definitions
  (the quotient of a proposition is itself; `Quot.lift@2` is `Quot.ind@0`
  at a constant motive), as the schema has no `SProp` instance.
  `Quot.sound` is now imported as an ordinary axiom (see 1.11, last item).
- The Template direct checker accepts a declaration with `cst_quot = Some
  k` (`direct_quot_declaration`, 2026-10-23) when the three retroknowledge
  names are set and the boolean `direct_quot_checks` holds: no body;
  `quot_universesb` (the polymorphic context has `quot_nlevels k` levels and
  no constraints); the declared relevance is that of the schema's sort
  `quot_sort k` (`Relevant` except for `Quot.ind`, whose type is in
  `SProp`); the sorts the schema mentions are in scope (`SProp`, the level
  `lvar 0`, and `lvar 1` for `Quot.lift`); the name ties
  (`direct_quot_names`: `retro_quot = Some kn` for `QuotType`,
  `retro_quot_mk = Some kn` and `retro_quot` a declared `QuotType` constant
  for `QuotMk`, both names declared with their kinds for the eliminators,
  plus the `Eq` shape above for `QuotLift`); and the declared type, with its
  casts stripped, equal (`eqb` on Template terms) to the translation of the
  PCUIC schema `quot_type`. The type is not inferred: the returned sort is
  `quot_sort k`, and soundness types the schema in PCUIC
  (`PCUICQuotSchemaTyping.quot_schema_typed`, from the name ties, the
  retroknowledge and the sorts in scope). Completeness uses the typing of
  the declared type only for its universes (`typing_wf_universes`) and its
  relevance (`sort_relevance_unique`). The completeness theorems of
  `TemplateDirectEnvCheck` and `TemplateDirectKernelCompleteness` have no
  `quot_free` hypothesis any more. While typing the schema, the sort
  annotations `s_L1`..`s_L5` of `Quot.lift` and `s_I0`..`s_I3` of `Quot.ind`
  were found off by one binder (each used the next outer binder's domain)
  and corrected to what `type_Prod` computes; the `Quot.ind` ones were all
  convertible to `sSProp`, the `Quot.lift` ones were not typable.

### 1.11 The quotient reductions in the normal forms (2026-10-23)

The weak head step relations (`normal_derivation` in `PCUICDeepNormal.v`,
`certified_derivation` in `PCUICNormalCertificate.v`) reduce `Quot.lift`
and `Quot.ind` applied to `Quot.mk`, and the neutral judgment knows that an
eliminator spine is stuck only on a stuck argument. Choices to check:

- The matched argument must be relevant. `cumul_quot_lift` and
  `cumul_quot_ind` now carry `typing n6.(aa_arg) Tq` and `is_relevant Tq`
  (`n5` for `Quot.ind`), as `cumul_fix` does for its recursive argument.
  Without it a `Quot.mk` in `SProp` is convertible to any proof of the same
  type, so `Quot.lift f h p` would be convertible to `f a` for every
  irrelevant `p`, and no normal form could witness that. Lean reduces a
  quotient in `Prop` as well; this is a divergence, in the direction of
  the fixpoint rules.
- The lift reduction also asks the stored codomain of the node `a` of the
  `Quot.mk r a` spine not to be propositional: `cumul_quot_lift`,
  `dn_quot_lift` (both the deep and the certified one) carry
  `Sort.is_propositional m3.(aa_scod) = false` (`mk3` in the normal forms), and the typed checker's quotient
  step tests that annotation before contracting. `Quot.ind` has no such
  premise. This is a second divergence from Lean, which ignores
  annotations. The set model (`setmodel/`) needs it: it reads the
  annotations of a term directly and cannot recover them without product
  injectivity (`Property1`), so a `Quot.mk` node annotated with a
  propositional codomain would denote the empty set there and the argument
  `a` would be lost. On a well-annotated spine the codomain is the sort of
  `Quot α r`, a `Type` sort, so the premise only excludes spines whose
  annotations disagree with the schema. The Template step and the Lean
  importer's `step_whnf` work on unannotated terms, whose translated
  annotations are computed from the schema, so they need no test. The
  premise asks for a non-propositional sort rather than a relevant one
  because the impredicative `Prop` is relevant but denotes a proof in the
  set model; under `use_sprop` the two coincide on well-formed sorts.
- The step rules are `dn_quot_lift` and `dn_quot_ind` (the redex is exactly
  the six-node (five-node) spine, further arguments go through the
  application congruence `dn_step_app`) and `dn_quot_lift_arg`,
  `dn_quot_ind_arg` (a step of the matched argument, as `dn_fix_arg`). The
  reduct is `tApp na sA sB A B f a` with the node `tProd na sA sB A B`
  computed by `quot_function_domain` from the declared type of the
  eliminator instantiated by the first three nodes, so the step is
  deterministic; the certified rule carries the typing of both sides at the
  same `T`, as `cumul_proj` and `cumul_fix` do.
- A `Quot.mk` spine stays neutral (it is a bodyless constant application);
  it is not a value former. The neutral rules `dn_whne_quot_lift_stuck` and
  `dn_whne_quot_ind_stuck` ask the matched argument to be neutral and not a
  three-node spine on a constant of kind `QuotMk` (`quot_mk_spineb`);
  `dn_whne_quot_lift_irrel` and `dn_whne_quot_ind_irrel` cover an
  irrelevant matched argument. `dn_whne_app` excludes a head that is an
  eliminator applied to exactly five (four) nodes (`quot_eliminator_headb`),
  so a six-node (five-node) spine is neutral only through the quot rules;
  under-applied eliminators are neutral through `dn_whne_app` as before.
- `on_quot_decl` now also asks that `retro_quot` names a constant of kind
  `QuotType` and `retro_quot_mk` one of kind `QuotMk` when a `QuotMk`,
  `QuotLift` or `QuotInd` constant is declared (`quot_names_kinds`). The
  neutral bridge of `PCUICNormalComparisonInduction.v` transports a stuck
  eliminator across contexts by transporting its matched argument, whose
  type is the spine `Quot α r`; that it is neutral needs `Quot` to be a
  bodyless constant, which this requirement gives.
- Typing the reduct of a quot step from the typing of its redex needs more
  than Property 1: the matched argument is typed at `Quot α' r'` by
  `Quot.mk`'s schema and at `Quot α r` by the eliminator's, and `f a`
  needs `α' ≡ α`, which is the injectivity of a neutral spine. The
  statement is `QuotReductRetyping` in `PCUICNormalInjectivity.v`, proved
  (2026-10-23) as `quot_reduct_retyping` in
  `PCUICQuotReductRetyping.v` from `wf Σ`, `Property1 Σ` and
  `DeclarativeNeutralInjectivity Σ`: the eliminator spine is walked node by
  node (`spine_step_subst`, Property 1 relates each stored annotation to
  the schema binder), the two `Quot` spines are compared by
  `declarative_neutral_app_left` (`quot_spine_injective`), and for
  `Quot.ind` the schema's `Quot.mk` spine is converted to the matched one
  (`cumul_Const` on the instance, `conv_app_step` on the nodes, `cumul_App`
  on the motive). The consumers (`computational_derivation_certification`,
  `computational_normal_certification`, `ComputationalComparison`,
  `normal_derivation_elementary`) now take `hHeads :
  DeclarativeNeutralInjectivity Σ` and derive the retyping.
- The `Quot.ind` half needs `Quot.mk` to be unique: the reduct's type
  mentions the schema's `Quot.mk`, the one `retro_quot_mk` names, while the
  redex matched a spine on any constant of kind `QuotMk`; with two such
  constants the two types are distinct neutrals and the statement is false.
  Hence well-formedness now ties the kinds `QuotType` and `QuotMk` to the
  retroknowledge names (`quot_names_kinds Σ kn k`, `on_quot_decl` and
  `on_constant_decl` take the kername). This matches Lean, which has
  exactly one `Quot` and one `Quot.mk`; the eliminators are not made
  unique, nothing needs it.
- `observer_whne_mkApps` and the observer field lemmas of
  `PCUICNormalComparisonSteps.v` take `quot_kind_of Σ (head handler) = None`:
  a spine on a handler is neutral for every argument list only when the
  handler is not a quotient eliminator. The handlers used are `tRel 0`.
- The safechecker carries `hHeads : DeclarativeNeutralInjectivity Σ` next
  to `hInj` everywhere the computational certification or comparison
  soundness is used; the assumption bundles have no field for it, the
  value is the `comparison_neutral_injectivity` component of their
  comparison field (`direct_model_heads` for `direct_check_model`). No
  theorem, record field, certificate or section assumes
  `QuotReductRetyping`.
- The typed checker performs the quot reductions: `quot_computational_step`
  (contraction when the matched argument is a `Quot.mk` spine
  (`quot_mk_spine_view`), otherwise a step of the matched argument) in the
  computational head step, and `guarded_quot_argument_step` in the guarded
  head search. The guard positions (`retained_guard_position`) gained
  `rgp_quot`: a guard inside the relevant matched argument of an eliminator
  spine is a position of the spine, as `rgp_fix` does for the recursive
  argument of a fixpoint.
- The Template weak head step performs the quot reductions. In
  `TemplateConversionPartial.v`, `p_application_step` dispatches a constant
  head on the `cst_quot` of its looked-up declaration to `p_quot_step`,
  which mirrors the certificate rules: with `matched` the index of the
  matched node (5 for `QuotLift`, 4 for `QuotInd`), an under-applied
  eliminator stops; otherwise the relevance of the matched binder is read
  off the eliminator's declared type (`template_quot_relevance`, through
  `template_telescope_binder`, as `template_fix_relevance` does for
  fixpoints); an irrelevant node stops; a relevant node is weak-head
  reduced by the local whnf request, and if the result is a three-argument
  spine on a constant of kind `QuotMk` (`p_quot_mk_spine`) the step
  continues with `mkApps f (m3 :: rest)` (`f` the fourth argument, `rest`
  the arguments after the matched node), else it stops with the reduced
  node in place. Soundness of the read relevance is
  `template_quot_relevance_typed` (TemplateConversionPartialProofs,
  section `QuotSpines`): the eliminator's type is the schema
  (`quot_eliminator_schema`), whose matched binder is `nq`, relevant, so
  `spine_binder_relevance` compares it with the sort of the node's type.
- The completeness proofs follow that step. The four quot cases of
  `template_partial_head_step` and `staged_head_step` use
  `template_partial_constructor_quot` (the matched node is a `Quot.mk`
  spine, which the Template step reduces to itself and recognizes) and
  `template_partial_reducing_quot_argument` (the matched node reduces
  first; its task is smaller by `template_quot_argument_smaller`, the
  twin of `template_fix_argument_smaller` in TemplateConversionHeadRanks).
  The neutral endpoint theorems treat a stuck eliminator spine as the
  certificate does: `template_partial_endpoint_quot_stuck` (the node is
  neutral and no `Quot.mk` spine, `template_quot_mk_spine_none`) and
  `template_partial_endpoint_quot_irrelevant`. Since a five (four) node
  eliminator spine is no longer an endpoint for every continuation, the
  second component of `template_partial_neutral_endpoint` now excludes the
  continuations completing such a spine (`template_spine_completes`); the
  only consumers are the application case of the same theorem and
  `template_partial_certified_whnf_endpoint`, which uses the first
  component. The environment facts both routes need are packaged as
  `template_constants_translated` (TemplateConversionFoundations), proved
  by `template_constants_of_translation` for translated environments and
  `staged_constants_translated` (TemplateStagedReaders) for staged ones.
- The direct checker accepts quotient constants (ruling 1.10, 2026-10-23):
  `on_quot_decl` is decided syntactically by `direct_quot_checks`
  (`TemplateDirectDeclarationCheck`), and the typing half of
  `on_constant_decl` comes from `PCUICQuotSchemaTyping`, which types every
  schema instance from the environment facts the checks establish, so the
  completeness theorems of `TemplateDirectEnvCheck` and
  `TemplateDirectKernelCompleteness` no longer need `quot_free`.
- `Quot.sound` (2026-10-25). The set model now interprets quotients
  genuinely: `Quot α r` is the set of classes of `α` under the equivalence
  closure of `r` (the least equivalence containing it, defined
  impredicatively by the saturated subsets of `α`, no choice), `Quot.mk`
  is the class of its argument, `Quot.lift f h q` is the union of the
  values of `f` on the class `q` (equal to `f a` on the class of `a`, since
  `h` makes `f` constant on classes, read off `Eq` by `eq_elim`), and
  `Quot.ind` is a proof (`ModelSets` quotient section, `ModelSound.quot_val`,
  `ModelBlocks.quot_lift_facts`). In that model `Quot.sound` holds, so it
  is a safe axiom: `ConsistencySpec.quot_sound_type` recognises exactly
  `forall α r a b, r a b -> Quot.mk α r a = Quot.mk α r b` with both
  `Quot.mk` the constant of kind `QuotMk` at the same instance and `Eq` of
  `eq_shape`; `ModelAxioms.quot_sound_valid` proves it. The importer no
  longer declines `Quot.sound`: it is an ordinary bodyless constant, and
  the fixtures `quot_sound_axiom`, `quot_sound_def` and `QuotImport` are
  accepted. Choice to check: the importer also emits the specialisation
  `Quot.sound@1` at `α : SProp`, where `Quot@1` and `Quot.mk@1` are
  definitions (the quotient of a proposition is itself). Its type is not of
  the `quot_sound_type` shape, so a second shape `sprop_eq_type` was added:
  a telescope of propositional products ending in `@eq A x y` with `Eq` of
  `eq_shape` and its type parameter in a propositional sort (Lean's `Eq`
  specialised to `SProp`); it holds in the model since `x` and `y` are
  proofs of the proposition `A` (`ModelAxioms.sprop_eq_valid`). It is
  also provable in the kernel by definitional proof irrelevance, so it adds
  no strength. The match against the importer's exact output is checked on
  hand-written terms in `AxiomExamples` (`lean_quot_sound`,
  `lean_quot_sound_sprop`), not on the importer's output itself: no
  executable test runs `safe_axiom_type` on an imported environment.

---

## 2. Decisions taken without you

Ordered roughly by how much they change the theory.

- **Inductive cumulativity is ruled out** (49, 50, 53), your ruling. `cumul_Ind`
  and `cumul_Construct` were unsound: they index their conclusion at a type
  pinned by typing the LEFT side only. The rules that compared instances
  through VARIANCE (`cumul_Ind`, `cumul_Construct`, and the algorithmic
  counterparts) compare them positionwise at `Conv`, as `cumul_Const` does.
  The spec has no cumulativity at all: universes are compared by equality
  everywhere.
- **Property 1 is an assumption, not a theorem.** For a time (2026-09-16/17)
  `DeepNormalizationIn` had a binary field (convertible terms normalize to
  equal forms) and Property 1 was derived from it. On 2026-09-18 (`6d562d850`)
  the binary field was removed and Property 1 assumed explicitly. Property 1
  is also the property the FSCD 2025 paper singles out as implying equational
  consistency, so it is the natural root hypothesis.
- **Injectivity has a second half** (`32a978b72`, 2026-10-03). Two convertible
  neutrals must have comparable normal forms. Nothing in Property 1 implies
  this: its neutral case records only that both sides are neutral and
  convertible. It is assumed separately, now as
  `DeclarativeComparisonInjectivity` (neutral heads at positive types, plus
  coinductive constructor injectivity), and is kept apart from `Property1` so
  that its many consumers need not project.
- **Redex equations stay** (`02672c34a`, 2026-10-01). `cumul_beta` requires the
  application's and the lambda's annotations to agree. `cumul_iota_rel` and
  `cumul_proj` require the constructor node's `cstr_node_type` to BE the type
  the eliminator reads. Typing gives these only up to conversion, but this is
  not a restriction:
  - a general redex is reached from an aligned one by the node congruences;
  - the reduct is literally unchanged by the alignment
    (`iota_red_parameters_free`, `nth_error_parameters_free`,
    `beta_step_comparison_injective`).

  Relaxing to conversions would put injectivity into the conversion boundary,
  which is proved upstream of `Property1`.
- **The constructor node's instance stays free in iota and projection
  reduction.** Forcing it equal to the consumer's instance would lose redexes
  whose instance is merely convertible.
- **`cumul_LetIn` keeps its `vdef` premise** (`977d0bd84`, 2026-10-02). It
  compares the bodies under `vdef`, mirroring `type_LetIn`. A `vass` premise
  would relate strictly fewer terms, which would change the theory, not just a
  proof.
- **`cumul_iota_irrel` is a reduction** (54, 59), your correction. A match on a
  constructor spine of irrelevant type that is itself relevant must step. It
  compares at `Conv` (43), not at its conclusion's `pb`.
- **Both iota rules carry the DECLARED relevance**
  (`idecl.(ind_relevance) = Relevant` and `= Irrelevant` respectively). The
  irrelevant rule needs it to type its own right-hand side: `make_projections`
  tags its matches `Irrelevant`, so every field must be a proposition, which
  `ind_relevance_compat` derives from it in one step. The relevant rule takes
  the mirror premise, which makes the two rules syntactically exclusive.
- **`cumul_fix`'s relevance premise is on the structural argument** (28, 29),
  your reading (a). Stuck fixpoints became a fourth `whne` case.
- **A match carries its indices in its syntax** (`pindices`, tied by
  `indices_eq`) and its sort (`psort`, tied by `sort_eq`), as Lean's recursors
  do. `cumul_predicate` compares `pparams ++ pindices` along the declared
  telescope (`b9b981d39`, 2026-09-18). This supersedes the earlier note that
  `cumul_Case` does not compare indices.
- **`cumul_Case` was not given the operational relevance selector**
  (`c3818d02a`, 2026-09-15). The weak head rules read relevance from the
  declaration. The declarative rule was left alone because adding the selector
  would change the spec proper.
- **`type_Prim` is commented out** (16), because `cumulSpec0` has no typed
  congruence for primitives (`cumul_Prim` is untyped and commented out). That
  gap blocks the universe instance congruence. The comment in `PCUICTyping.v`
  says what restoring both needs.
- **`nfProj` does not record the field type** (2026-09-19, with you). The field
  type is determined by the record type and the projected neutral, and its
  normal form at one side's instance is not the other side's.
- **Positivity holds up to reduction** (`17d8e19c3`, 2026-10-20), as in Lean and
  Rocq: `positive_cstr_arg` gains `pos_arg_red`, with the reduction given by
  `positivity_step` (`PCUICPositivityReduction.v`). The step is untyped,
  deterministic, and blind to cached annotations. Choices:
  - iota fires only at a relevant inductive;
  - a fixpoint unfolds, or has its recursive argument reduced, only when that
    argument is relevant, as read off the DECLARED type's binder
    (`telescope_binder`) and not off the application's annotation;
  - delta and iota require closed bodies and branch contexts.

  Consequence: positivity is no longer preserved when a local definition's
  value changes freely (`x I` under `x := fun X => X` versus
  `fun X => X -> False`).
- **A deterministic weak head strategy instead of confluence** (19, 20): `whred1`
  is a sub-relation of `red1` with at most one step.
- **Saturating `type_Proj` makes the typing boundary a theorem** (120), your
  idea. **The presupposition principle** (116-118): a `cumulSpec0` rule may carry
  a typing premise for free when no `type_*` rule has to be rebuilt into it.
- **`DeepNormalizationIn` was inconsistent and was repaired** (`0319b7fb5`,
  2026-10-01). With `wf Σ` alone it proved `False`. The rules `dn_neutral_app`,
  `dn_neutral_proj` and `dn_spine_cons` read a sub-derivation at the type the
  node STORES, which typing gives only up to conversion.

  Counterexample: `f x` with
  `f : (X : Prop) -> (let Y : Type := Prop in Prop)`, stored as
  `(X : Prop) -> Prop`.

  The repair reads each sub-derivation at its own type, as `dn_neutral_case`
  already did, and deletes `dn_spine_step`. Re-indexing along a conversion was
  rejected because it makes the type of a neutral non-determined.

---

## 3. The changes themselves

### 3a. `cumulSpec0`

Rule shape and soundness:

- **Unconstrained conclusion types** (1). Eleven rules bound their conclusion
  type universally, so `Conversion_implies_typing` was false
  (`Σ ;;; [] ⊢ tConst c [] =s tConst c [] : tRel 0` for any `Σ`). Each now
  mirrors its `type_*` rule.
- **Four discrepancies** (2):
  - `cumul_iota_rel` dropped `args` from the scrutinee;
  - the iota rules never typed the branches;
  - `cumul_Prod` lacked `lift_typing`;
  - `cumul_zeta` used `vass` where the definition must be in scope.
- **`cumul_Cumul` added** (3), so that the judgment is closed under `type_Cumul`.
- **Instance consistency for both instances** wherever an instance is compared:
  `cumul_Ind`, `cumul_Construct` (4) and `cumul_Proj`. An instance comparison
  does not give declaredness of either side.

Comparing duplicated data instead of sharing it (2026-09-28/30, `1d5ddcbdd`):

- `cumul_App`, `cumul_Lambda`, `cumul_Prod`, `cumul_LetIn` and `cumul_Proj` take
  a second sort per annotation, with `compare_sort Σ Conv` and `wf_sort` of the
  right sort. The latter is forced: a sort equal under the constraints may
  mention an undeclared level.
- `cumul_App` and the spine walk compare the binder annotation
  (`eq_binder_annot`) instead of forcing one `na`.
- `cumul_Proj` compares the universe instance.
- `cumul_mfixpoint` compares `dsort` with `compare_sort Conv`. Sharing it is
  impossible because a block's typing is guarded and the guard is stable only
  along `upto_names`. Without this, the fixpoint cases of deep comparison
  soundness are unprovable.
- `All_decls_alpha_pb` takes a relation on sorts. A TYPED comparison of
  declarations still shares one sort, while an untyped one relates two.

Rules forced by the annotated syntax (2026-09-24/25, `85c004e63`, `f75562469`):

- `cumul_App` mirrors `type_App`: two conversions for domain and codomain
  instead of the paranoid product premise, plus `lift_typing (j_vass_s ..)` for
  the binder.
- `cumul_LetIn` concludes at the zeta reduct, as `type_LetIn` does.
- `cumul_Ind` and `cumul_Construct` walk the arguments with `cumul_ctx_inst`
  against the declared telescope, at the type the LEFT node's arguments give.
  No rule uses `cumul_spine_inst` any more.
- `cumul_iota_rel` and `cumul_proj` carry the constructor's walk
  `ctx_inst .. args (List.rev (cstr_telescope .. v))` at the CONSUMER's instance
  `v`, plus the equation `cstr_node_type .. v args = <the type the scrutinee is
  used at>`. These replace injectivity in the conversion boundary.
  `cumul_proj` gains `declared_projection`, and `cumul_iota_rel` gains the
  `nth_error` of the constructor.
- `case_motive` and `case_type` are defined once and are shared by
  `type_Case`, `cumul_Case` and both iota rules.
- `cumul_η_record` relates the two expansions through `record_eta`, which is
  keyed on `eta_record` (1.3).

Irrelevant iota:

- The two defects of `cumul_iota_irrel` are fixed (7, 12), and with them
  `make_projections`. The let-free premise is gone.
- It carries its elimination premise (131, 132) and the declared relevance
  (section 2). Its right-hand side's typing is now a theorem.
- It carries `constructor_fields_are_proofs` (1.1).

Removed rules:

- **`cumul_Alpha` deleted** (`d459b5033`, 2026-09-30). It is admissible:
  `PCUICAlphaAdmissible.alpha_cumulSpec0` and
  `PCUICAlphaCase.alpha_cumulSpec0_closed` derive it from the congruences once
  every annotation is compared. It would be false at `Cumul`, since `eq_term`
  admits a larger sort. Every congruence is now keyed on a node.
- **`cumul_cofix_case` deleted** (`177644755`). Typing admits no instance:
  `case_side_conditions` forbids a `CoFinite` scrutinee family, while
  `wf_cofixpoint` forces a cofixpoint to conclude in one
  (`cofix_case_scrutinee_absurd`, by walking the spine under `Property1`).
  What is lost is a corner of a feature Lean does not have. Read the rule at
  `ab8f7706`.

### 3b. `typing` and declarations

Annotated syntax (2026-09-24/25):

- `context_decl` gains `decl_sort`, `def` gains `dsort`, and
  `one_inductive_body` gains `ind_type_sort` (1.6). `projection_body` gains
  `proj_sort`, the predicate gains `psort`, and `tProj` records its instance,
  parameters and sort.
- **A let is typed by its zeta reduct**, `T {0 := b}`, as Lean does for `letE`.
- `type_App` takes `lift_typing (j_vass_s na A sA)` and the codomain's sorting,
  instead of the paranoid `tProd .. : tSort s`.
- `type_LetIn` sorts the body's type under `vdef`. This is forced by the
  substitution congruence.
- `type_Proj` walks the parameters it records (`ctx_inst` against
  `ind_params@[u]`), carries the saturated field type's sorting (120) and the
  instance's consistency. The consistency premise is redundant; it is carried
  because `PCUICSubstCongr.v` sits below the typing boundary.
- **Fully applied inductives and constructors.** `tInd ind u args` and
  `tConstruct ind n u args` carry unannotated arguments. `type_Ind` and
  `type_Construct` walk the whole telescope and conclude at
  `tSort (ind_sort@[u])` and `cstr_node_type` respectively, so a saturated
  node's type is never a product. `type_of_constructor` is no longer the type
  of any term.
- **Constructors are typed in `arities_env Σ kn mdecl`**: Σ with the block
  declared and its constructors and projections stripped, as Lean's kernel
  does. `inds` and `arities_context` are gone, and a constructor type names its
  block. `globenv_size` counts constructors and projections, so recursion into
  `arities_env` decreases. `weaken_arities_prop_typing` is a theorem.
- **Positivity uses `no_ind_occ`** (occurrences are names now). A recursive
  occurrence must be at the block's abstract instance.
- `type_Case`: `indices_eq`, `sort_eq`, `no_eta` and `not_cofinite` in
  `case_side_conditions`.
- `wf_fixpoint` has `check_no_projections` (1.2).

Well-formedness at the recorded sort (2026-09-25/26):

- `wf_local` (`All_local_env`), `type_local_ctx` and `sorts_local_ctx` type a
  declaration AT the sort it records. Otherwise unicity of typing fails for
  every term built from the context.
- `on_def_type` types `dtype` at `dsort`.
- `subst_instance` moves `dsort`, and `closedu` tests it. Otherwise
  `closedu_subst_instance` is false.
- `on_one_decl` (one-step context reduction) keeps the sort.
- `urenaming` does not relate sorts.

Other:

- `type_Prim` commented out (16).
- `check_ind_sorts`: SProp subsingleton large elimination (1.1).
- `positive_cstr_arg`: `pos_arg_red` (section 2).

### 3c. Reduction and normalization

- **`whred1`**, a deterministic weak head reduction (19), is a sub-relation of
  `red1`.
  - `wh_iota` repaired (40); `wh_iota_irrel` added (59).
  - The rules read relevance through the declaration
    (`idecl.(ind_relevance)`, the fixpoint's recursive argument binder), not
    through typing.
  - The legacy and active weak head presentations were shown to coincide. Five
    ill-typed shapes (free rel, `tVar`, `tEvar`, undeclared constant, `tPrim`)
    were dropped, so progress takes a typing derivation.
- **`PCUICReduction.v` defects** (18): `red_iota_rel` had a reduction premise
  where `cumul_iota_rel` has a typing one. That file is no longer built.
- **Deep normalization** (`Conversion/PCUICDeepNormal.v`, the computational
  relation, and `Conversion/PCUICNormalCertificate.v`, the certified one):
  - the computational relation has no typing premises, and every sort is an
    annotation it compares;
  - `dn_iota` and `dn_proj` compare the scrutinee's instance with the
    consumer's;
  - the irrelevant-match rules normalize the two tested types at the
    predicate's sort;
  - neutrals infer their types, and a match carries its indices so the
    irrelevant-match test is syntax directed;
  - sub-derivations are read at their own type (section 2).
- `positivity_step` (section 2) is a separate untyped reduction, used only by
  positivity.

### 3d. The conversion checker

The algorithmic conversion is now comparison of certified deep normal forms
(`normal_form_eqb`):

- soundness: `Conversion/PCUICNormalSound.v`, from `wf Σ`;
- completeness: `Conversion/PCUICNormalComparisonInduction.v`, under the
  assumptions of section 4. The proof places the two terms as arguments of a
  fresh neutral function of type `A -> Type₀` and uses application
  congruence.

The earlier `logrel-mltt`-shaped judgments (`PCUICConvCheck`, then the
`PCUICAlgoConv*` relation with `hcn_Case_irrel` and spine-carrying
`hcd_CoFix`) are deleted.

Their finding that survives is that the LEGACY `conv_ne` could not be complete:
`whne` counted irrelevant matches (`whne_tCase_irrel`, `whne_tCase_empty`) as
neutral, but `cn_Case` required a relevant inductive. So `False_rect B h`, with
`h` a proof of an empty irrelevant inductive, was not related to itself. Read
it at `8571bf412`.

### 3e. Outside the specification

- **A fourth conjunct in `usubst`** (9), `Syntax/PCUICInstDef.v`. This changes a
  definition of Matthieu's.
- **`make_projections`** takes the branch context separately (7), and its motive
  is lifted (8).
- **Guard contract** strengthened (1.8).
- **`positionR`** leaves `app_dom`/`app_cod` unordered: the machine never
  descends into the product an application duplicates.
- **Spines are computed from contexts** (`app_spine`), never stored. Store only
  what a typing rule's node must carry.
- **Executable checker** (`safechecker/theories`). The environment checker
  `check_template_kernel_environment` runs on Template syntax only, with
  annotated witnesses only in proofs. It is total, sound, and complete on
  erased well-formed environments. Positivity, projections, universe and
  elimination checks are included. The guard is the Template guard the checker
  is given (`TemplateGuardSpecification`, 1.9). The PCUIC guard is the instance the
  checker runs at: `structural_guard_checker` (decided by
  `structural_guard_dec`) or `accept_all_guard`, at which the checker's result
  is `wf` for the kernel without the guard condition, i.e. typing modulo
  termination; consistency is claimed only for the structural guard, at the
  level of PCUIC typing (`setmodel/`, see its [README](setmodel/README.md)).
  A consistency corollary for the checker's runs needs a structural Template
  guard (one coinciding with `structural_guard_checker`) and is left as a
  follow-up. The
  Template guard `direct_unguarded_template_guard`
  (`TemplateDirectUnguardedGuard.v`) decides `wf_fixpoint`/`wf_cofixpoint` on
  Template syntax and meets the direct checker's soundness contract at
  `accept_all_guard` (`direct_unguarded_guard_spec`, which needs `Property1`: an
  application whose head is an inductive node is ill typed, and `trans` would
  confuse it with a longer node), not `TemplateGuardCoincide`. The OCaml
  drivers run it.

---

## 4. Where the development stands, 2026-10-21

### Proved

- **Unicity of typing**, `PCUICAnnotatedTypingUnique.typing_unique`, from `wf Σ`:
  two types of one term are related by a conversion `Chain`.
- **The conversion boundary**: `cumulSpec0_typing`,
  `Conversion_implies_typing` and `Cumulativity_implies_typing` (`wf Σ` and
  `DeepNormalizationIn Σ`).
- **Determinism of deep normalization**:
  - computational relation: `normal_derivation_determinism`, assuming nothing;
  - certified relation: under the assumptions below.
- **Comparison soundness**:
  - certified forms: `PCUICNormalSound`, from `wf Σ`;
  - computational forms: `comp_deep_normal_comparison_sound`, from `wf Σ` and
    `Property1`.
- **Comparison completeness**: convertible terms with certified normalizations
  have equal forms. Also proved: normalization uniqueness, reduction
  invariance, context transport, retyping, substitution, and annotation
  invariance of application and projection.
- **Subject reduction pieces** that used to be premises: projected-field
  retyping, record eta instantiation, the irrelevant iota guard, and cofix
  projection reduct typing.
- **The direct Template environment checker** (3e).
- **Consistency** for the recursor-shaped guard `structural_guard_checker`, in
  every model of an intuitionistic set theory with universes
  (`setmodel/theories/ConsistencySpec.v`, `SupportedSpec.v`,
  `CheckerConsistencySpec.v`; see
  [setmodel/README.md](setmodel/README.md)).

### Assumed (the general completeness theorem's hypotheses)

| Assumption | Contract |
| --- | --- |
| `wf Σ` | The environment is well formed. |
| `DeepNormalizationIn Σ` | A typed term has a certified normalization at a supplied sort of its type (unary). |
| `Property1 Σ` | Two sorted weak head normal types related at a sort agree on their head (1.5). |
| `DeclarativeComparisonInjectivity Σ` | Injectivity of opaque neutral heads at positive types, and of coinductive constructors (section 2). |
| `SortClassAgreement Σ` | Derived, not open: two sortings of one type share a sort family; proved as `sort_class_agreement` from `wf`, `DeepNormalizationIn` and `Property1` (`PCUICNormalComplete.v`). |
| `ConversionNarrowing Σ` | A conversion at one type holds at any type both endpoints have (`PCUICNormalInjectivity.v`); used at the fixed-type rules (eta, `cumul_PI`) and the two chain lemmas of `PCUICComputationalNormalSound.v` (route 2 rulings). |

Normalization is assumed, not proved.

### Other open statements

- The guard checkers are parameters, not assumptions: `GuardChecker` and
  `TemplateGuardChecker` are class arguments like `checker_flags`. Their
  contracts `GuardCheckerCorrect` (1.8) and `TemplateGuardCoincide` (1.9) are
  class hypotheses of the theorems that use them; `structural_guard_checker_correct`
  and `accept_all_guard_correct` prove the first for the two instances.
- `CacheChildrenReducedPositivityStatement` and
  `SaturatedValueReplacementStatement`
  (`safechecker/theories/{PCUIC,Template}PositivityOpenStatements.v`). Checker
  soundness does not depend on them.

### Retired

The 2026-09-14 inventory of open hypotheses (`hbeta`, `hCtorParams`, `gaps`,
`hNeTypeEq`, `hCoFixReindex`, `hRelExcl`, (O5), (O8), the whnf-layer
transitivity statements, `TypeCtorInjStatement`, `no_junk_at_ind`,
`NeutralAtProdStatement`, `DeepTypeSortAlign`, the let-free telescope
restrictions, and others) belonged to the legacy weak head and algorithmic
development. None of these names remains in the tree. The inventory is at
`6a9cc119f` (sections 4 to 6).

---

## 5. Plan: a one-context, almost untyped checker (`UntypedSafeChecker/`)

The split checker (`TemplateConversionTwoContexts.v`) carries two contexts and
two types, and weak-head normalises a type at every node. Both sides are
treated symmetrically because the right operand's certificate lives in its own
context: `dn_normal_fun` normalises `u x` in `Γ, x:A_right`, at the domain of
the right type. The new checker keeps one context and no types at runtime,
like Lean's kernel. The work is in a separate folder, so the split checker and
its proofs stay untouched until the new one is proved.

### 5.1 Runtime algorithm

- State `(Γ, t, u)`; no types. Proof invariant: `∃ A B, Γ ⊢ t : A`,
  `Γ ⊢ u : B`, `A ≡ B`, with the types existential, as annotated terms are
  for the direct checker.
- Before any descent, decide whether `t` is a proof. `dn_normal_proof` is a
  leaf, so a congruence descent into proofs would have no measure.
- Weak head reduction, then compare heads: sorts, products, lambdas, and
  syntactic function eta (`λ` against anything else).
- Two other terms: if their type is an eta record, compare projections. This
  covers records without fields, whose certificate `dn_normal_record` says
  nothing about the neutral. Otherwise neutral congruence, arguments compared
  without types.
- Types are inferred only for these two checks, by the existing inference
  that does not check its input (`TemplatePartial.infer`).

### 5.2 Termination (the definedness half of completeness)

Order on (left certificate, right certificate), lexicographic, both
`certified_derivation`s from `DeepNormalizationIn`, which already holds in
every context and expands eta along the type:

- reducing the right operand moves to a sub-derivation of the right one;
- reducing or descending on the left moves to a sub-derivation of the left
  one, and the right one is obtained again:
  - product injectivity (`Property1`) gives `A_left ≡ A_right`;
  - `context_conversion_typing` (`PCUICContextConversionTyp.v`) types the
    right operand in the left context;
  - `deep_type_normalization_in` gives the new right certificate.
- `λ` against a neutral and record projections land on sub-derivations
  because the normal forms are eta long.

Normal forms are compared up to `normal_form_eqb`, so a new right certificate
may differ from the old one up to universes. The order uses derivations only.

### 5.3 Correctness

- Soundness: each step is a `cumulSpec0` rule in the left context.
- Completeness: when congruence fails and neither the proof nor the record
  check applies, the terms are not convertible. The neutral injectivity
  statements (`DeepNeutralInjStatement`, `DeclarativeComparisonInjectivity`)
  are the relevant lemmas.
- Inference of an unchecked well-typed term returns a type convertible to
  its type.

### 5.4 Steps

1. **Algorithm without types (started).** `UntypedConversion.v`: requests
   `untyped_conv` and `untyped_neutral`, with whnf, inference and sorting
   imported from `TemplatePartial`; run with `computational_pfix`.
   Congruence on matches (predicate and branch contexts taken from the left
   operand) and on recursive blocks is included. `UntypedConversionTests.v`
   checks, by `vm_compute` on a bounded observation: distinct variables,
   proof irrelevance, beta, function eta, record eta in both directions and
   its failure on two record variables, a fieldless record, and congruence on
   matches and fixpoints. Still to do: cumulativity, and lets in the
   context. The singleton guard of an irrelevant match (the one comparison
   a local step asks for, `TemplateConversionPartial.p_case_step`) is served
   by this checker's own comparison, not by the split one.
2. **Soundness (started).** `UntypedConversionGraph.v` makes the local
   requests a `template_local_model` (so the generic reduction and inference
   lemmas of `TemplateConversionPartialProofs` apply) and gives an induction
   principle over the call graph: `returns_under P` is an execution whose
   recursive calls satisfy `P`, and `untyped_graph_ind` turns a step
   property proved under `P` into a property of every graph value, with
   inversion lemmas for the checker's combinators.
   `UntypedConversionSoundness.v` states the property carried: an accepted
   comparison of two terms typed in the same context at convertible types is
   a `cumulSpec0` conversion (`untyped_convertible`; the types must be
   convertible, because irrelevance is decided before any descent), a weak
   head normal form is a reduct, an inferred type is a type, an inferred sort
   is a sort. `untyped_sound` derives the theorem from the record
   `untyped_soundness_obligations`, one obligation per request kind (whnf,
   infer, sort, conversion step, neutral step), each of the form
   "`returns_under` the step implies the property". Neutral comparisons
   carry the stronger `template_heterogeneous_conversion` (a rigid head fixes
   the type, so no convertibility of the types is assumed). Discharged so
   far: the syntactic shortcut (`shortcut_sound`) and, in
   `UntypedNeutralSoundness.v`, the neutral step (`neutral_step_sound`) for
   variables, constants, projections and ordinary applications (head
   conversion plus argument conversions assembled by `property1_product_injective`
   and `reconstructed_application_conversion`) and for global applications
   (`global_application_sound`: an inductive or constructor head is compared
   by name and instance inline, `global_heads`, with no recursive call, so
   that the arguments are those of a saturated node; the right arguments are
   moved to the left instance by `ctx_inst_instances` and the telescope walk
   of `cumul_Ind`/`cumul_Construct` comes from `untyped_telescope_walk`);
   matches are in `UntypedCaseSoundness.v`/`UntypedCaseAssembly.v` and
   (co)fixpoints in `UntypedFixSoundness.v` (`recursive_block_sound`: the
   types compared as sorts give `recursive_contexts_conv`, the right bodies
   are read under the left block by `def_body_moved`, and `cumul_Fix`/
   `cumul_CoFix` take each side's guard and well-formedness from its own
   inversion). The conversion step is
   split into `conv_step` (shortcut, proof check, weak head normalisation of
   both sides) and `head_step` (the comparison of the two heads);
   `UntypedConversionStepSoundness.v` proves `conv_step_sound` (chaining
   the reducts with `cumul_Trans`, the irrelevance verdict by `cumul_PI`
   when the types are convertible) and `head_step_sound` for sorts; its
   `product_head_sound` proves the product case (domains compared as sorts,
   the right codomain retyped by context conversion, then `cumul_Prod`);
   `lambda_head_sound` proves the lambda and eta cases: the comparison is
   read as one of the two eta bodies `eta_body` under the left lambda's
   binder, where a lambda side reduces to its body by
   `beta_step_comparison_injective`, and `eta_fun_conversion` concludes at
   that lambda's product, which the other side is typed at by uniqueness of
   types (`comparable_product`). `UntypedRecordSoundness.v` proves the
   default head: a left type that is a record with eta sends the checker to
   the projections, compared without types; `untyped_telescope_walk` rebuilds
   the typed telescope walk `cumul_η_record` needs from the pointwise
   conversions, one field at a time (each field's two types are convertible
   by substitution congruence of the prefix), and anything else is the
   neutral comparison. The irrelevance verdict on two sorts is absurd
   (`irrelevant_sort_absurd`: a term typed at a sort has `super s` for the
   sort of its type, never `SProp`). `untyped_sound_from_steps` assembles
   the theorem from what is still assumed: `untyped_local_obligations` (the
   shared weak head, type and sort inference requests).

   Matches, step one (done): `case_branches` is a top-level loop and
   `UntypedCaseSoundness.v` reads an accepting run off into `case_facts`
   (instance verdict, pairwise accepted parameters, inversion indices,
   scrutinee, returns under the left `template_predicate_context`, and per
   branch the constructor, the left `template_branch_application` fields
   and the accepted bodies); `obligation_case` is now stated on
   `case_facts` only.

   Matches, step two (done): `UntypedCaseAssembly.v` proves
   `case_facts_sound`: the Template match is inverted (`trans_case_inv`),
   both sides' `inversion_tCase` data is identified by
   `declared_inductive_inj`, the parameter and index walk comes from
   `untyped_telescope_walk` after `ctx_inst_instances`, the scrutinees'
   types from `inductive_nodes_conversion`, the returns are compared at two
   sorts in the left predicate context (`template_predicate_context_source`,
   `predicate_context_conversion_from_spines`, `context_conversion_typing`),
   the sorts by `property1_sort`, and `case_comparison_assembled` closes.
   The one remaining obligation is `obligation_branches`
   (`untyped_case_obligations`): from the two `case_branch_typing`s, the
   walk, the instance and return conversions and `branch_facts`, produce
   `cumul_branches`; this is the branch-context conversion
   (`template_case_branch_application`, `case_branch_context_eq`,
   `reconstructed_branch_context_conversion`) and the branch-type
   conversion (`case_branch_type_params_conv`) described below.

   Matches, step three (done): `branches_sound` walks the two
   `case_branch_typing`s with `branch_facts` (`translated_constructor`
   identifies the constructor behind the Template block,
   `template_case_branch_application` the fields with
   `inst_case_branch_context`, `reconstructed_branch_context_conversion`
   and `case_branch_context_eq` retype the right body in the left branch
   context). The two branch types are convertible in the left branch
   context by `branch_types_conv`: `case_branch_spine_params`
   (`PCUICConversionCongruence.v`) derives the spine hypotheses `ccp` and
   `hsub` from the two match typings, the predicate walk and the branch
   sortings, and `case_branch_type_params_conv` concludes. The match case
   is closed: `untyped_case_sound` has no obligation left (the facts carry
   both match typings and the sort comparison from `case_facts_sound`).
   The convertibility premise on the operand types is `comparable_types`:
   convertible at some sort, or both operands are sorts (needed for the
   domains of products, whose sorts may differ). Every comparison step is
   proved.

   Local requests (done). Weak head normalisation, type and sort inference
   are the split checker's own partial steps; the one comparison they issue
   (the singleton guard of an irrelevant match) is routed to the split
   comparison through a new request `untyped_split`, served by
   `TemplateSplit.step`. The local fragment of this checker's graph is thus
   the split checker's graph (`split_import_graph`, `import_graph`), and
   their soundness is the split checker's totality read through the
   functionality of that graph: `template_split_value_head_total` (new in
   `TemplateConversionSplitTotality.v`, from `DeepNormalizationIn` on a
   term whose type's sort is not `SProp`), `template_split_reader_total`
   and `template_split_sort_total` (`UntypedLocalSoundness.v`,
   `untyped_local_sound`). The whnf request is therefore sound only for
   relevant terms, which is how the step uses it (after the proof check).
   `untyped_checker_sound` is the soundness theorem with no obligation
   left, under `wf Σ`, `Property1`, `DeepNormalizationIn`,
   `DeclarativeComparisonInjectivity` and the translation of the
   environment. The extracted checker keeps the split comparison for the
   singleton-guard path only.
3. **Termination and completeness**, by 5.2 and 5.3. Framework in place
   (`UntypedCompleteness.v`): the split graph transfers into this checker's
   graph (`transfer_split_tree`, indexed by the embedded request; a local
   child of a split tree is a local request, so `untyped_import` is the split
   importer composed with the split embedding and the local model names the
   target of each request), the local requests are total
   (`whnf_total` from the new `template_split_head_task_total`, `infer_total`,
   `sort_total`), the task order is well founded (`task_lt_wf`), and
   `untyped_complete` follows from `untyped_completeness_obligations`
   (progress on type and value tasks under the induction hypothesis). Tasks
   (`untyped_task`) compare two operands in one context whose types (and
   sorts) are distinct but convertible, as the arguments after a head
   agreement are; a type task carries two sorts.
   `UntypedCompletenessSteps.v` proves the value step (`values_complete`):
   shortcut, proof check (sorts of one type agree on being propositional),
   weak head reduction of both operands by their certificates, second
   shortcut; `true` answers are correct by soundness (`progress_of_answer`),
   so only existence and the completeness direction are proved by induction.
   `UntypedHeadCompleteness.v` dispatches the head step on the shape of the
   two Template heads (`head_step_complete`), proving the sort case
   (`sorts_complete`, by `property1_sort`). Open, as the fields of
   `untyped_head_case_obligations`: only the neutral branch
   (`case_neutral`, `untyped_neutral_case_obligations`); the eta-record
   branch is proved (`record_complete` in `UntypedRecordCompleteness.v`:
   a fresh certificate of the left operand at the inductive is a record
   node whose argument certificates bound the projections, compared by the
   telescope walk `record_walk_complete`), and the dispatch between them
   (`default_complete`) runs the record probe by totality and uses
   `Property1` to relate the probe's inductive to the certificate's.
   `untyped_complete_from_neutral` assembles completeness from the neutral
   case alone.

   The neutral case (`case_neutral`, `UntypedNeutralCompleteness.v`) is
   proved up to two obligation records. At a product the left operand's
   fresh certificate is an eta node (`dn_normal_fun`), not a neutral one, so
   the outer lemma (`eta_descent`) descends through the eta expansions in an
   extended context `Γ,,,Δ`, working on the spine
   `mkApps (lift0 #|Δ| t) extra`; it ends either at a `dn_normal_neutral`
   node (`db_neutral`: positive type by `comparison_neutral_whnf_positive`,
   the right operand neutral too since the forms agree by
   `comparison_complete_observe`, agreement by
   `declarative_neutral_injectivity`) or at an eta record under products
   (`db_record`; unreachable now that the head step eta expands both
   operands at every product type, see below). The inner lemma
   (`neutral_complete`, strong induction on the size of the neutral
   certificate of the expanded spine) handles variables, constants,
   projections and ordinary application spines (`applied_complete`: head
   compared recursively through `untyped_neutral`, its soundness
   `neutral_answer_sound` plus `property1_product_injective` typing the next
   argument, arguments walked by `spine_walk` as value tasks whose
   certificates are brought back from `Γ,,,Δ` to `Γ` by
   `certificate_strengthening` and whose conversions are transported by
   `conversion_strengthening`, both via `certified_derivation_rename` and
   `rename_nf_eqb`). The shape fields `shape_case` and `shape_fix`
   (`untyped_neutral_shape_obligations`) are discharged:
   `UntypedFixCompleteness.v` (`fix_shape_complete`: the two blocks through
   `Untyped.recursive_block`, types and bodies as value tasks with the
   right body retyped by `def_body_moved`, bodies strengthened under the
   fixpoint context by `certificate_strengthening_ctx`) and
   `UntypedCaseCompleteness.v` (`case_shape_complete`: `case_heads_complete`
   mirrors the soundness assembly `case_facts_sound`/`branches_sound`:
   instance, parameters and indices by `telescope_walk`, scrutinee as a
   value task from a certificate rebuilt with `dn_normal_neutral`, return
   under the left predicate context by `type_certificate_strengthening_ctx`,
   branches by `branches_walk`; the lifted predicate/branch contexts are
   identified with lifted contexts by `rename_case_predicate_context` and
   `rename_case_branch_type`). `neutral_shapes_complete` packs them and
   `untyped_complete_from_tops` states completeness from the
   `untyped_neutral_top_obligations`. Those are discharged in
   `UntypedGlobalCompleteness.v`: `top_ind`/`top_construct` compare
   saturated inductive and constructor nodes (`ind_complete`,
   `construct_complete`; completeness through `property1_ind_left` and the
   pairwise argument soundness `deep_args_sound_pairwise`), and `top_cofix`
   runs the eta descent with a cofixpoint spine as left operand
   (`descent_head`, bottom `db_cofix`) and closes with the coinductive
   head injectivity (`cofix_heads_complete`, `cofix_shape_complete`).
   The eta record gap (two distinct neutrals at `A -> unit` are made
   convertible by `cumul_η_record` while `neutral_step` answered `false`)
   is closed by the checker itself: `Untyped.head_default` infers and
   reduces the left operand's type and, at a product, compares the eta
   expansions of both operands under the binder (`conv (vass na A :: Γ)
   (mkApps (lift 1 0 t) [tRel 0]) (mkApps (lift 1 0 u) [tRel 0])`), so the
   neutral comparison is only ever reached at a non-product type and the
   record comparison is reached at an eta record below any number of
   products. Soundness is `product_default_sound` (via `eta_sound`),
   completeness reuses `eta_complete` in `default_complete`; the neutral
   obligation `case_neutral` now carries `H <> tProd …`, `eta_descent`
   is parametrised by a proposition `viaProduct` that `db_record` requires
   and that the top-level calls instantiate with `False`. The final
   statement is `Theorem untyped_complete` (`UntypedGlobalCompleteness.v`),
   with no remaining hypotheses besides the section context.
   Design notes kept from the plan: `Untyped.neutral_step` recurses on
   the head of a projection or of an application spine (a smaller
   `nj_neutral`) and compares arguments, case data and fixpoint blocks as
   values (`untyped_conv`, bounded by `hi_ih` since their forms are
   sub-forms); the completeness direction uses
   `declarative_neutral_injectivity hComparison.(comparison_neutral_injectivity)`
   on `t ≡ u` with both `whne`, yielding `declarative_neutral_agree`
   (`dna_rel`, `dna_const` with instance comparison, `dna_app` with
   convertible domains/codomains/heads/arguments, projections, cases,
   fixpoints), which supplies the recursive calls' premises. Application
   spines: `trans (mkApps h args) = T.tApp (trans h) (map trans args)`
   (`spine`, `ordinary_application_origin` in `UntypedNeutralSoundness.v`),
   nested `dn_neutral_app` nodes give each argument's certificate at the
   domain of the head's product; the argument walk is the product-telescope
   analogue of `record_walk_complete`. Global heads (`global_heads`) compare
   inductive/constructor names and instances inline. `pure None` answers
   (casts, lets, evars, primitives) cannot arise from `trans` of a typed
   term. There is no type task: a type is compared as a value at its
   sort, with `deep_normal_typed_at_sort` relating the certificates, and a
   value task only requires comparable types (convertible, or two sorts),
   as soundness does. Products and
   the three lambda/eta branches are proved (`prods_complete`,
   `eta_complete`, `lambda_complete`: the reduced left operand is
   normalised afresh at the product the algorithm descends with, which
   `comparison_complete_observe` relates to the parent's certificate), and
   so are the pairs answered `false` (`mismatch_complete`: the two normal
   forms agree, and a form is a sort or a product exactly when its term is,
   `whnf_form_shape`). The measure is the size (`nf_size`) of the
   left operand's normal form alone (`task_size`): a child's left certificate
   is re-obtained in the algorithm's context where that differs from the
   parent certificate's (a lambda's own domain instead of its type's), and
   `joint_comparison_induction` makes normal forms agree across convertible
   contexts (`normal_form_eqb_size`), so the child's form is the parent's
   sub-form up to `normal_form_eqb`. Tasks carry only the left certificate;
   the right operand's is re-obtained in each step.
4. **Lazy delta.** Lean compares `c a` with `c b` before unfolding `c`. The
   certificate of `c a` need not cover `a`, so speculative comparisons are not
   bounded by 5.2. Proposal: a speculative mode that does no reduction
   (syntax and universes only); it terminates on term size and needs only
   soundness, a failure falling back to unfolding. Full speculation would need
   strong normalisation, which is not assumed.
5. **Cheaper relevance** — done. `Untyped.template_relevance` reads a
   term's relevance off its annotations as Rocq's `relevance_of_term` does
   (binder of a variable, declaration of a constant, inductive of a
   constructor, the case's mark, the projection's declaration, the
   fixpoint's definition; applications and casts take their head's), and
   `is_proof` matches on it instead of inferring and sorting a type.
   `UntypedRelevance.v` proves `relevance_typed` by induction on typing: the
   computed relevance is that of the sort of any type of the term (two sorts
   of one type agree by `property1_sort`; projections go through
   `on_projection`'s `on_proj_sort`/`on_proj_relevance` on the smashed
   fields), hence `is_proof_typed`, which the soundness (`conv_step_sound`)
   and completeness (`values_complete`) of the value step use in place of
   the old inference unfolding.
6. **Switch** the direct environment checker to this conversion once 2 and 3
   are done, and compare on the arena perf suite.

## Certificate rules leave free the sort of a type fixed by the term

Certification now certifies at the caller's sort: `nj_type`, `nj_type_whnf`,
`nj_normal`, `nj_normal_whnf`, `nj_red_type` and `nj_red_term` hold at any
sort `s0` that types the type, and the type judgements also return that
`s0` is SProp exactly when the computed sort is. Because of that, a
certificate rule cannot bound the sort of a type that the term itself fixes.
Counterexample: take an opaque cofixpoint whose declared type is
`(fun X : Type2 => X) Stream` and use it at `Stream : Type0`. The declared
type is typed only from `Type2` up, while the caller certifies the target
`tInd Stream` at `Type0`, so no sort satisfies `sT ≤ s`. The same happens to
an opaque constant `c : (fun X : Type2 => X) Nat` used at `Nat`, and to a
variable whose declared type reduces to a sort or a product. The following
certificate rules (PCUICNormalCertificate.v) therefore lose their
sort-bound premise; the computational rules (PCUICDeepNormal.v) are
unchanged:
- `dn_normal_neutral`: no `s' ≤ s` (`nA' ≤ nA` kept);
- `dn_normal_cofix`: no `sT ≤ s` (`nI = nT` kept);
- `dn_spine_cons`: no `sT = sort_of_product sA' sB'`;
- `dn_type_neutral`: no `S = super s'` (`s' ≤ s` kept: it is proved from
  the principal representative, as the neutral's type is a sort);
- `dn_neutral_app`: no `S = sort_of_product sA' sB'`.
The normal-form comparison premises are kept, and they are what the
consumers use: equal (or `≤`) normal forms already relate the two types,
and the sort at which the stored type is typed carries no information, since
any sort typing it gives the same normal form. The construct rule keeps its
`sT ≤ s` because the constructor's type is syntactically the inductive, so
the bound is provable (through `property1_ind_left` and
`compare_sort_instances_agree`). Neutral certification is now stated in
representative form, `cert_representative × ∑ s1, A : tSort s1 × neutral at
s1`, and the projection and case scrutinees are certified at the sort the
∑ provides (the stored inductive is retyped there through
`cert_scrutinee_sort`). The renaming of certificates
(PCUICNormalCertificateRename.v) is adapted; it never used the bounds.

## Reduction-congruence completeness corpus dropped

PCUICNormalCongruenceComplete.v and PCUICNormalFixCongruenceComplete.v are
deleted, together with the three theorems of PCUICNormalComparisonEquivalence.v
built on them (`certified_neutral_reduction_congruence_comparison`,
`normal_derivation_neutral_reduction_congruence_comparison_iff`,
`normal_derivation_cofix_reduction_congruence_comparison_iff`). Nothing else in
the tree used them. Since application nodes and spine entries record the
head's principal product (`nfApp`, `nfArg r0 sA0 sB0 nA0 nB0 narg`) instead of
the stored annotation, these statements no longer hold or no longer follow
locally. Counterexample to `spine_reduction_congruence_comparison`: in
Γ = [h : tProd x Set Set Nat Nat ; g : tProd x Set Type0 Nat Nat], the
one-entry spine at annotation (dom Nat at Set, cod Nat at Type0) certifies
both heads (Set ≤ Type0 and Type0 ≤ Type0 meet `compare_sort Cumul sB'
aa_scod`), the entries agree by reflexivity, yet the recorded codomain sorts
are Set and Type0, so the forms differ. For heads of equal type the first
entry is fine, but the next incoming types are `B'{0 := a}` and `B'{0 := b}`
with `a`, `b` only weak-head joinable, which need not be weak-head joinable
themselves (take `B' = f (tRel 0)` with `f` neutral); the `nrc_app` case of the
neutral congruence has the same problem. Bringing the corpus back needs a
substitution-congruence theorem for deep normal forms: the forms of `C{a}`
and `C{b}` agree when `a` and `b` are joinable.
