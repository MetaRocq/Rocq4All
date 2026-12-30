# Exploration: adding `Prop <= Type` to the specification

Branch `explore/prop-le-type-spec`, from `ln-shortcuts` (d0e131fb0).
This note is the only committed file. The experiment that produced the
build counts below is not committed (it contains an experiment-only axiom);
it is saved as a patch at
`/home/rocq4lean/metalean-handoff-20261204/r188/prople/experiment.patch`.

## Verdict

**Feasible with conditions**, and the conditions cut the demand.

1. `Prop <= Type@{u}` can be added to `leq_sort` soundly, with the lift
   `tUp Prop s A` interpreted as the identity, provided `conv_up_Prod` is
   restricted to lifts that keep the kind of the codomain sort
   (`is_propositional sB = is_propositional s'`). A lift out of `Prop` is then
   ALWAYS stuck on a product: it never moves into the codomain, whatever the
   universe levels are.
2. The level-based design of the request (push the lift when the product on
   the right has the target sort, that is when `sA <= s'`) is NOT sound in the
   set model of this repository, at any level. It is the rule of Rocq, and it
   is consistent, but only in models that use Aczel's encoding of functions.
   Adopting it means rewriting the function layer of the set model.
3. `SProp` must stay unrelated to `Type` (and to `Prop`). This is the mode
   used for Lean imports, so nothing here helps Lean inputs.
4. With the always-stuck rule, a proposition can be passed where a type is
   expected (`eq P`, `ex`, `sigT`, `prod`, `option`, `False_rect P`, a `Prop`
   motive whose branches have no hypothesis), but a `Prop` valued function
   type is NOT identified with the product of lifted propositions. So a `Prop`
   motive for a `Type` eliminator with function typed branches (`peano_rect`,
   `binary_rect`, `well_founded_induction_type`) and the `CMorphisms` classes
   on `Prop` valued relations are not covered without eta expanding coercions
   inserted by the importer. Rough estimate: 45 to 48 of the 59 modules of
   cause A are in reach of the stuck design, 11 to 14 are not (estimate from
   the classification report, not measured).

## A. What the sources say (read)

- `leq_sort_` (`common/theories/Universes.v`, about l.1897): `SProp <= SProp`,
  `Prop <= Prop`, `Type u <= Type u'` when `u <= u'`, nothing else.
  `leqb_sort_` and `eq_sort_` have the same diagonal shape.
- Relevance: `relevance_of_family` maps `fSProp` to `Irrelevant` and
  everything else, `Prop` included, to `Relevant`.
  `isSortRel s rel := relevance_of_sort s = rel`, and
  `j_vass_s na ty s := TypUnivRel ty s na.(binder_relevance)`
  (`common/theories/BasicAst.v`), so the mark of a binder is the relevance of
  the sort its type is checked at.
- `Sort.is_propositional` holds for `SProp` and `Prop`; `is_sprop` for `SProp`
  only. `sort_of_product dom rng` is `rng` when `rng` is propositional
  (impredicativity) and `sup dom rng` otherwise.
- Flags: `checker_flags` is the single boolean `use_sprop`
  (`common/theories/config.v`, "select exactly one propositional sort").
  `wf_sort` accepts `SProp` exactly when `use_sprop = true` and `Prop` exactly
  when `use_sprop = false`. `--prop` in `pipeline/main.ml` means "Prop and no
  SProp"; the default (Lean) mode is "SProp and no Prop".
- Hence under `--prop` there is NO irrelevant sort: `conv_PI` asks for a sort
  with `isSortRel s Irrelevant` and never fires. `Prop` is not definitionally
  proof irrelevant in the specification, in either mode.
- `conv_up_Prod` (`pcuic/theories/PCUICCumulativitySpec.v`): from
  `lift_typing (j_vass_s na A sA)`, `B : tSort sB`, `wf_sort s'` and
  `leq_sort (sort_of_product sA sB) s'`,
  `tUp (sort_of_product sA sB) s' (tProd na sA sB A B) = tProd na sA s' A (tUp sB s' B) : tSort s'`.
  Its right side is well sorted at `s'` only through `sort_of_product_up`
  (`leq_sort (sop sA sB) s' -> leq_sort sB s' /\ eq_sort (sop sA s') s'`).

Where a lift `Prop -> Type` breaks things:

- (a) Relevance marks: nowhere. Both sorts are `Relevant`. The remark in
  `TO_REVIEW.md` decision (d), "including it would make `tUp` change relevance
  class", and the comment on `type_Up` in `PCUICTyping.v` are inaccurate on
  this point: what changes is `is_propositional`, not relevance. Checked by
  compilation: `leq_relevance_eq`, `leq_relevance_opt`, `leq_relevance`,
  `geq_relevance` compile unchanged.
- (b) `conv_up_Prod`: with `sA = Type u`, `sB = Prop`, `s' = Type v` and `u`
  not below `v`, the premise holds (`sop = Prop <= Type v`) but the right side
  has sort `Type (max u v)`, not `Type v`. `sort_of_product_up` is false.
- (c) Every statement saying that `leq_sort` or a chain of lifts preserves
  propositionality: `leq_prop_is_propositonal` (Universes),
  `leq_sort_propositional` (set model), `leq_sort_kind` and `chain_sort_kind`
  (safechecker), `direct_below_propositional` (safechecker), and the
  definition `sort_join` together with its mirror `template_sort_join`.
- (c') Subsingleton elimination: `elim_sort_prop_ind` allows `IntoAny` when
  all stored argument sorts of the single constructor are propositional. An
  argument of type `tUp Prop s P` has stored sort `s`, so lifting an argument
  silently turns the inductive into `IntoProp`. This is conservative (sound)
  but it is why `direct_below_propositional` was needed for completeness of
  the erased checker.

## B. The set model (read)

`setmodel/theories/Core/ModelInterp.v`: `interp_sort` is `V n` for `Type n`
and the powerset of the one point set for `Prop` and `SProp`. A product whose
codomain sort is propositional is `propPi A B` (a subset of the one point
set); otherwise it is `setPi`, a set of functions represented as plain graphs
(`lam A f` in `ModelSets.v` is built by replacement, it is not Aczel's
encoding). Terms at a propositional sort are the empty set.
`interp (tUp _ _ A) = interp A`.

- `type_Up`: needs `interp_sort_leq`. For `Prop <= Type n` the goal is
  "a subset of the one point set belongs to `V n`", which is
  `sub_oneS_in_univ` (`ModelSets.v` l.59). Sound.
- `type_Raise`, `type_Lower`: the proof is `exact Xt`. Sound unchanged.
- `lvl_leq`: `lvl Prop = 0`, still true.
- A stuck lifted impredicative product `tUp Prop s (forall x : A, P)` is
  interpreted as `propPi`, a member of `V n`; its proofs are the empty set.
  Sound.
- `conv_up_Prod` from a `Prop` product to a `Type` sort: the left side is
  `propPi A B`, which is `{0}` when all fibres are inhabited; the right side
  is `setPi`, whose only element is the graph `{(a, 0) | a in A}`. These
  differ as soon as `A` is inhabited. UNSOUND in this model, independently of
  the levels. The soundness proof uses `leq_sort_propositional` exactly here
  and in `conv_case_up` (`ModelSound.v` l.3909 and l.3930).
- `conv_case_up` from `Prop` to `Type`: the left match is interpreted as the
  empty set (propositional return sort), the right one by the real
  computation. Both lie in the interpretation of the predicate, a subset of
  the one point set, so they agree; but this needs a new argument using the
  typing premise. A small real obligation.
- `conv_up_dom` with a domain lifted from `Prop` to `Type`: both sides have
  the same interpretation (the lift is the identity and the codomain kind is
  unchanged). Sound.

So the model accepts `Prop <= Type` with identity lifts and forces the kind
condition on `conv_up_Prod`. With Aczel's encoding
(`lam A f = {(a, b) | a in A, b in f a}`) the constant empty function is the
empty set, `propPi` and `setPi` coincide on proposition valued families and
the level-based rule would be sound; that is the classical model of Rocq's
`Prop <= Type`.

## C. Paper check of the syntactic design

- Subject reduction: no new redex is created. A lambda raised to
  `tUp Prop s (forall x : A, P)` has a stuck type and must be lowered
  (`type_Lower`, silent) before it is applied. Annotations stay faithful:
  `B : tSort Prop` cannot be stored at a `Type` sort, only `tUp Prop s B` can.
- Relevance and proof irrelevance: under `--prop` nothing is irrelevant, so
  there is no interaction. If `SProp <= Type` were added, a binder of type
  `tUp SProp s P` would be marked `Relevant` while all its inhabitants are
  convertible (`conv_PI` at `P`, then `conv_Raise`). That breaks
  `leq_relevance_eq`, uniqueness of the relevance of a term and relevance
  directed conversion. Keep `SProp` unrelated.
- Uniqueness of types up to lifts: the class of a type now spans two kinds.
  "A chain preserves relevance" stays true, "a chain preserves the kind"
  becomes false. The serious consequence: `Chain` is no longer a congruence
  under a product codomain. `P` and `tUp Prop s P` are chained (one raise),
  but `forall x : A, P` and `forall x : A, tUp Prop s P` are not (in the
  model they have different elements). See `cod_raise` below.
- `conv_Up`, `conv_up_up`, `conv_up_refl`, `conv_up_dom`, `conv_fix_up`,
  `type_UpA` (an arity `nat -> Prop` has codomain sort `Type 1`, so
  `arity_relevant` holds) are unaffected. `conv_up_Ind` cannot fire across
  kinds because of its `eq_sort` premise.
- No counterexample to consistency or subject reduction was found for the
  always-stuck design. The level-based design has a counterexample to its
  soundness in THIS model only (above), not to its consistency.

## D. Experiment (compiled)

Minimal change:

- `Universes.v`: `leq_sort_` and `leqb_sort_` gain the case `sProp, sType _`.
- `PCUICCumulativitySpec.v`: `conv_up_Prod` gains the premise
  `Sort.is_propositional sB = Sort.is_propositional s'` (needed for well
  sortedness, see `conv_boundary_up_Prod`); both hand written induction
  principles and `PCUICCumulSize.v` follow.
- An experiment-only axiom `EXPERIMENT_kind : forall s s',
  is_propositional s = is_propositional s'` marks the places where a proof
  needs the kind condition and does not have it. It is inconsistent and
  exists only to let the keep-going build go past those places. It is used
  ONLY at the sites listed under (ii) and (iii).

Build counts (keep-going, `bk.sh`):

| package | result |
|---|---|
| common | `BUILD OK common (21 compiled)` after 3 repairs in `Universes.v` |
| template | `BUILD OK template (19 compiled)` |
| pcuic | `BUILD OK pcuic` after 6 rounds, each round stopping on 1 error; 18 marker uses in 5 files |
| export | `BUILD OK export (48 compiled)` |
| safechecker | not completed, stopped after 3 rounds: `FAILED safechecker (1 errors)` each time, after 62, then 129, then 81 more compiled files (272 of 478); 8 marker uses in 3 files |
| pipeline, setmodel | not built |

Keep-going stops the dependents of a failed file, so each round shows one
error; the counts are per round, not a total.

### common, `Universes.v`

- (i) `leq_csort_of_product_mon`, `leq_sort_product_mon`: new case, two line
  repairs. Monotonicity of `sort_of_product` still holds.
- (ii) `sort_of_product_up` is false. Restated with the extra hypothesis
  `is_propositional sB = is_propositional s'`; proof unchanged.
- (ii) `leq_prop_is_propositonal` (`leq_sort s1 s2 -> (is_propositional s1
  <-> is_propositional s2)`) is false. Only
  `is_propositional s2 -> is_propositional s1` remains.
- Unchanged and compiled: `leq_relevance*`, `geq_relevance`, transitivity,
  antisymmetry, `leq_sort_prop_no_prop_sub_type`, `sort_le_prop_inv`,
  `is_allowed_elimination_monotone`, `UniversesDec`.

### pcuic

(i) Mechanical, repaired in the experiment:

- `Conversion/PCUICOnFreeVarsSpec.v`, `Typing/PCUICRenameTyp.v`,
  `Typing/PCUICInstTyp.v`, `Typing/PCUICContextConversionTyp.v`: one more
  introduction name in the `conv_up_Prod` case.
- `Typing/PCUICUnivSubstitutionTyp.v`: one more goal (the kind of a sort is
  stable under universe substitution; one line).
- `PCUICAnnotatedCumulTyping.v`, `conv_boundary_up_Prod`: takes the new
  premise.
- `Conversion/PCUICNormalSound.v`, `leq_sort_sup_of_common`: more cases, true.
- `Conversion/PCUICArityRaise.v`: the DEFINITION `sort_join` must return
  `Type v` for `Prop, Type v` and `Type u, Prop`; `sort_join_lub` then holds.
- `Typing/PCUICWeakeningEnvTyp.v`, `PCUICCompletion.v`,
  `PCUICBodyWeakeningEnv.v`: compiled unchanged.

(ii) Statements that are now false (each compiled only with the marker):

- `PCUICProductChains.cod_raise`:
  `Chain (tProd na sA s0 A B) (tProd na sA s1 A (tUp s0 s1 B))` from
  `leq_sort s0 s1`. False for `s0 = Prop`, `s1 = Type`. Needs the hypothesis
  that `s0` and `s1` have the same kind. Its client `prod_cod_chain_of`
  (`Chain B B' -> Chain (tProd A B) (tProd A B')` for any two sorts) is then
  false as stated; it has clients in `PCUICTowerNormal`, `PCUICErasedRaise`
  and three safechecker files.
- `PCUICChainCollapse.lift_whnf`: "the lift of a type with a weak head normal
  form has one, which agrees with the same types": for a product it returns
  `tProd na sA s' A (tUp sB s' B)`. Across kinds the weak head normal form
  must be the stuck `tUp Prop s' (tProd ...)`, a new head shape, and
  `lagree` (agreement up to lifts) has no constructor relating a product to
  a lifted product.
- `PCUICComputationalNormalSound.up_prod_step_comparison_sound`: the
  normaliser step `tUp s s' (tProd na sA sB A B) = tProd na sA s' A (tUp sB s' B)`.
  The normaliser itself must stop on a kind changing lift.
- `PCUICNormalSound.sort_of_product_sup_up` and `prod_lifted_comparison`,
  `deep_type_el_prod_upper`, `normal_whnf_lambda_context_comparison_step`;
  `PCUICComputationalNormalComparison.comp_type_el_prod_upper`,
  `comp_whnf_lambda_comparison`. These prove that the comparison up to lifts
  (`el_gen` in `PCUICNormalForms.v`) is sound, by lifting both products to a
  common upper sort and pushing the lift into the codomain. `el_gen` compares
  intermediate codomain sorts by RELEVANCE only, so today it would accept
  `forall x : A, P` against `forall x : A, tUp Prop s P`, which the
  restricted `conv_up_Prod` does not relate. The definition of `el_gen` must
  also compare `is_propositional` of the two codomain sorts.

(iii) Real obligations:

1. A theory of chains that separates kinds: a chain whose two ends have the
   same kind can be replaced by one that never changes kind (injectivity of
   the stuck lift `tUp Prop s` up to conversion). This is what replaces
   `prod_cod_chain_of` and `chain_sort_kind` and what uniqueness of types
   needs under a binder.
2. Soundness of the comparison up to lifts when both products are in `Prop`
   and the common upper sort is a `Type`: the argument "lift both sides and
   push" is gone; compare the two `Prop` products directly, swapping domains
   with `conv_up_dom` at `Prop`, then use `conv_Up`.
3. The new stuck head `tUp Prop s (tProd ...)` in the weak head normal forms,
   in `lagree`, in the injectivity statement and in normalisation
   certificates.
4. Set model: `conv_case_up` across kinds (section B), and every use of
   `leq_sort_propositional`, `lvl_product_up` and `sort_of_product_up` in
   `setmodel` (by grep: `ModelSound`, `ModelNestedAuto`, `ModelPairField`,
   `ModelSatLvl`, `ModelDpi`, `ModelConstSmall` and Legacy files). Not built.

### safechecker (partial)

- (ii) `PCUICSafeConversionElChains.leq_sort_kind`
  (`leq_sort s s' -> sort_kind s = sort_kind s'`) is false, and with it
  `chain_sort_kind` ("along a chain the sorts keep their kind").
- (ii) `TemplateDirectInductive.direct_below_propositional`
  (`leq_sort r s -> is_propositional s = is_propositional r`) is false; it
  supports completeness of the inductive sort check up to smaller inferred
  sorts, which interacts with subsingleton elimination (A, c').
- (i) `TemplateConversionTwoContexts.template_sort_join` must mirror
  `sort_join` (a change in checker code, found at
  `TemplateConversionSplitInferred.v` l.204).
- (ii) `TemplateConversionSplitInferred.sort_family_join`
  (`sort_family_of a <> sort_family_of b -> sort_join a b = None`) and
  `leq_sort_family` (`leq_sort a b -> sort_family_of a = sort_family_of b`)
  are false (l.702, where the experiment stopped). The section comment says
  that sorts without a join "belong to different families"; with
  `Prop <= Type` a `Prop` type and a `Type` type do have a join.
- Marker at 6 explicit `conv_up_Prod` uses
  (`TemplateConversionFoundations` 2, `PCUICSafeConversionElChains` 4).
- Not mapped: the kernel files, in particular whether the executable
  comparison ignores codomain lifts in the same way as `el_gen` (it is proved
  against it, so it very likely does and must change too).

## E. What would change, and size

Statements that change: `leq_sort_`, `leqb_sort_`, `conv_up_Prod` (and its
boundary lemma and induction principles), `sort_of_product_up`,
`leq_prop_is_propositonal`, `sort_join`, `template_sort_join`, `el_gen` (and
any executable mirror), `cod_raise`, `prod_cod_chain_of`, `lift_whnf`,
`lagree`, `up_prod_step_comparison_sound`, `sort_of_product_sup_up`,
`prod_lifted_comparison`, the four `el` soundness lemmas, `leq_sort_kind`,
`chain_sort_kind`, `direct_below_propositional`, `leq_sort_propositional`
(model), `lvl_product_up` (model), plus the comments in `PCUICTyping.v` and
`TO_REVIEW.md` (d).

Rough size (estimate, not measured): common and the typing metatheory of
pcuic are a day. The conversion layer (chains, normal forms, `el`
comparison) is the real work: about 10 statements to restate and 3 new
arguments, across files of several thousand lines, 2 to 4 weeks. The
safechecker kernel and the set model were not mapped; by the grep counts
they are at least as large again. The level-based (Rocq) rule would add a
rewrite of the function encoding of the set model on top.

Alternatives if the stuck design is judged not worth it:

- Importer-side encoding, no change to the specification: wrap a proposition
  used as a type in a one constructor inductive `Box (P : Prop) : Type`.
  This is accepted today: `constructor_arg_smaller`
  (`common/theories/EnvironmentTyping.v` l.2205) is
  `is_propositional argsort \/ leq_sort argsort ind_sort`, so a `Type`
  inductive may already store a `Prop` argument. The price is that the
  coercion is a constructor and a match instead of the identity, so imported
  statements change shape (`eq (Box P) (box a) (box b)` instead of
  `eq P a b`) and the importer must insert `box` and the unboxing match in
  terms. It reaches the same modules as the stuck lift, and the eta
  expanding coercions for motives can come from the same pass.
- Restricting `Prop <= Type` to the non strict `Prop` mode is already what
  this note assumes: in the `SProp` mode the relation must not be added.

## Verified by compilation versus by reading

Compiled: everything in section D for common, template, pcuic, export (with
the marker at the listed sites) and the first safechecker rounds. Read only:
sections A, B, C, the set model claims (no setmodel build), the demand
estimate, and the classification of each marked site as false or as needing
a new argument.

## Open questions

- Is the always-stuck rule acceptable for the demand, given that function
  typed branches need eta expanding coercions from the importer?
- Should the model move to Aczel's encoding of functions, which would allow
  the level-based rule and make `Prop` products and `Type` products agree?
- The executable kernel: does it need the kind test in its lift-insensitive
  comparison, and what does that cost in the LN kernel proofs?
- Nothing in `setmodel` was built with the change; the claims of section B
  are from reading the interpretation and the soundness proof.

## Implementation log (always-stuck rule, started after the exploration)

The exploration above ended with an uncommitted experiment. The sections
below record the real implementation, stage by stage. Every changed
definition or statement is also recorded in `TO_REVIEW.md`.

### Stage 0: the two obligations that decide the project (hand arguments)

Notation: `Chain` is the relation "same elements" generated by typed
conversion at any sort and by `X ~ tUp s s' X`. A chain step is KIND
PRESERVING when it is a conversion, or a raise or lower step with
`is_propositional s = is_propositional s'`.

Obligation (i), precise statement. `prod_cod_chain_of` as stated today

    Chain (Γ ,, x : A) B B' -> B : tSort sB -> B' : tSort sB' ->
    Chain Γ (tProd na sA sB A B) (tProd na sA sB' A B')

is FALSE with `Prop <= Type`: take `B : Prop` and `B' := tUp Prop s B`.
The two products are interpreted as `propPi` and `setPi` in the set model
and differ as soon as `A` and the fibres are inhabited, while every chain is
an equality of interpretations. The replacement adds the hypothesis
`Sort.is_propositional sB = Sort.is_propositional sB'`. `cod_raise` gets the
hypothesis `Sort.is_propositional s0 = Sort.is_propositional s1` and is then
provable with the restricted `conv_up_Prod` (both uses are at sorts of the
kind of `s0`).

Proof plan for the replacement (no counterexample found). Walk the chain
from `B` keeping, for the current point `X`, one of:

- (same kind as `B`) a chain between the two products
  `tProd na sA sB A B` and `tProd na sA sX A X`;
- (other kind) a proposition `P` with `B` and `X` both related to `P`,
  where a `Prop` type is related to `P` when it converts to `P` at `Prop`
  and a `Type` type `T : tSort t` is related to `P` when
  `tUp t U T ≡ tUp Prop U P : tSort U` for every common upper sort `U`.

Conversions, raises, and lowers inside `Type` keep the second invariant by
`conv_up_up`. Inside `Prop` every lift is `tUp Prop Prop X ≡ X`
(`conv_up_refl`), so a chain that stays in `Prop` is a conversion at `Prop`.
The only step that needs an idea is the lower step from `Type` to `Prop`,
which needs

    (InjP)  tUp Prop U X ≡ tUp Prop U P : tSort U  ->  X ≡ P : tSort Prop.

(InjP) follows from the assumed `DeepTypeCtorInjStatement`: a lift out of
`Prop` is always stuck in the new design (on a sort it is ill typed, on an
inductive, a neutral and now a product it is a weak head normal form), so
the weak head normal form of `tUp Prop U X` is `tUp Prop U W` with `W` the
weak head normal form of `X`, and constructor agreement of two stuck lifts
is `dtca_Up`, which gives conversion of the bodies at the source sort. The
remaining case is `dtca_Ind_irr` (two nodes of a block with a variance under
lifts), where the bodies are two instances of one inductive at `Prop`.

Trust cost: the TEXT of `DeepTypeCtorInjStatement` does not change (its case
`dtca_Up` already speaks of arbitrary stuck lifts), but its MEANING does,
because `whnf` gains the stuck head `tUp Prop s (tProd ..)`; the assumed
statement now also says that such a head is not convertible to a product.
Likewise `DeepNormalizationIn` must now produce the new head, and the step
`dn_up_prod` gets the kind side condition.

Obligation (ii), precise statement: for deep normal types that the
lift-insensitive comparison `el_gen` accepts (with the new test that the
codomain sorts of two products agree in `is_propositional`), `A : tSort S`
and `B : tSort S'`, one has `tUp S U A ≡ tUp S' U B : tSort U` for every
common upper sort `U` (`DeepTypeElUpperAt`). New case: both are products
with codomain sort `Prop` and `U` is a `Type`. Proof: `Prop` is itself a
common upper sort of the two codomain sorts, so the induction hypothesis on
the codomains gives `B ≡ B' : tSort Prop` after `conv_up_refl`; the domains
are aligned with `conv_up_dom`, whose two sorts `sort_of_product s Prop` are
both `Prop`; hence the two products convert at `Prop`, and `conv_Up` lifts
that conversion to `U`. So the comparison is sound, and the mixed case (one
codomain in `Prop`, the other in `Type`) is exactly what the new test
rejects. No counterexample found.

### Stage 1 and the start of stage 2: state and handoff

Stage 1 (common, `PCUICCumulativitySpec`, typing metatheory), no axiom:

- `common/theories/Universes.v`: `leq_sort_` and `leqb_sort_` gain the case
  `sProp, sType _`; `sort_of_product_up` gains the hypothesis
  `Sort.is_propositional sB = Sort.is_propositional s'`;
  `leq_prop_is_propositonal` keeps the direction
  `Sort.is_propositional s2 -> Sort.is_propositional s1`; the proofs of
  `leq_csort_of_product_mon` and `leq_sort_product_mon` are repaired.
- `PCUICCumulativitySpec.v`: `conv_up_Prod` gains the last premise
  `Sort.is_propositional sB = Sort.is_propositional s'` (both induction
  principles and `PCUICCumulSize.v` follow).
- `PCUICAnnotatedCumulTyping.conv_boundary_up_Prod` gains the same
  hypothesis; `PCUICOnFreeVarsSpec`, `PCUICRenameTyp`, `PCUICInstTyp`,
  `PCUICContextConversionTyp`, `PCUICUnivSubstitutionTyp` are adapted.
- `PCUICArityRaise.sort_join` returns `Some (sType _)` for a `Prop`/`Type`
  pair; `PCUICNormalSound.leq_sort_sup_of_common` is re-proved.

Stage 2 edits already made (definitions only, proofs not yet adapted):

- `PCUICDeepNormal.v` and `PCUICNormalCertificate.v`: `dn_up_prod` gains the
  premise `Sort.is_propositional s = Sort.is_propositional s'`; a new LAST
  constructor `dn_whnf_up_prod Γ s s' na sA sB A B :
  normal_sort_eqb Σ s s' = false ->
  Sort.is_propositional s <> Sort.is_propositional s' ->
  whnf (tUp s s' (tProd na sA sB A B))`.
- `PCUICNormalForms.v`: the conjunct
  `eqb (Sort.is_propositional sb) (Sort.is_propositional sb')` follows the
  codomain relevance test at the five sites (`el_gen` on `nfProd`,
  `normal_form_eqb` on `nfProd`, `nfLambda`, `nfApp`, `nfArg`);
  `el_gen_prod_inv` and `el_gen_prod_intro` expose it.

Work list for stage 2, in dependency order:

1. Every inversion on the two derivation inductives that analyses a weak
   head normal lift now has the case `dn_whnf_up_prod`. First failure seen:
   `PCUICDeepNormalDeterminism.whnf_up_whnf_body` (l.724). The lemmas
   `whnf_up_body`, `whnf_up_code_shape`, `whnf_up_not_intro`,
   `certified_whnf_up_body` state that the body of a stuck lift is not a
   product: they must be restated as "not a lift, and a product only when
   the two sorts differ in `is_propositional`".
2. `PCUICNormalSound.v`: `sort_of_product_sup_up`, `prod_lifted_comparison`,
   `deep_type_el_prod_upper`, `normal_whnf_lambda_context_comparison_step`
   (obligation (ii) above gives the argument for two `Prop` codomains; the
   mixed case is excluded by the new test in `el_gen`).
3. `PCUICChainCollapse.v`: `lagree_prod` must compare `lift_core` of both
   sides when the lift is the stuck one, and record
   `Sort.is_propositional sB = Sort.is_propositional sB'`; `lift_whnf` gets
   the stuck branch in its product case.
4. `PCUICProductChains.v`: `cod_raise` with the hypothesis
   `Sort.is_propositional s0 = Sort.is_propositional s1`;
   `prod_cod_chain_of` with `Sort.is_propositional sB =
   Sort.is_propositional sB'`, proved by the invariant of obligation (i).
5. `PCUICComputationalNormalSound.up_prod_step_comparison_sound`,
   `PCUICComputationalNormalComparison.comp_type_el_prod_upper` and
   `comp_whnf_lambda_comparison`.

The marker axiom of the exploration is deleted. The places where it was
used are listed in section D; in the saved work tree they still mention the
deleted name and therefore do not compile.

### Stage 2, second session: what compiled, what did not, and the handoff

Status: STOPPED inside stage 2 with pcuic red. No source change is committed;
the work in progress is the patch
`/home/rocq4lean/metalean-handoff-20261204/r188/prople/wip-stage2.patch`
(apply with `git apply` on this branch; it also carries the TO_REVIEW.md
section with old and new statements). The marker axiom `EXPERIMENT_kind` no
longer exists; the 17 places that still name it (listed below) simply do not
compile. The patch contains ONE temporary `Admitted`
(`deep_normal_whnf_lambda_inv`, tagged `WIP_STAGE2`), see below; it must go
before any commit.

Compiled in this session (single file builds through
`bk.sh pcuic -f Makefile.rocq theories/Conversion/X.vo`; note that the top
Makefile of a package ignores a file target, the generated `Makefile.rocq`
must be named):

- common, the specification, the typing metatheory and every pcuic file below
  `PCUICDeepNormalDeterminism.v` compile with NO marker (keep-going build,
  2 errors, both in the conversion layer).
- `PCUICDeepNormalDeterminism.v` and `PCUICNormalFormEquality.v` compile with
  the new certificate constructor and the kind test.
- `PCUICNormalSound.v` compiles (`BUILD OK pcuic (1 compiled)`) with no marker
  and with the single temporary `Admitted` named above. In particular the
  following are now PROVED by compilation under the always stuck rule:
  - `is_propositional_sup_product`, `kind_cross_prop` (new helper lemmas);
  - `sort_of_product_sup_up` and `prod_lifted_comparison` with the two new
    hypotheses `Sort.is_propositional sb = Sort.is_propositional U` and
    `Sort.is_propositional sb' = Sort.is_propositional U`;
  - `deep_type_el_prod_upper`, statement UNCHANGED: this is hard obligation
    (ii). The proof goes as planned in stage 0: a core claim at every upper
    sort of the kind of the codomains; when the requested upper sort `U` has
    the other kind, both codomain sorts are `Prop`, the core claim is used at
    `Prop`, the two lifts are removed with `conv_up_refl`, and the two
    products, convertible at `Prop`, are lifted with `conv_Up`;
  - `normal_whnf_lambda_context_comparison_step`, statement unchanged, modulo
    the admitted inversion it calls.

New finding of this session (a statement that is now FALSE and was not in the
map): `deep_normal_whnf_lambda_inv` (PCUICNormalSound.v) says that a term
whose weak head normal form is a lambda has a type that is syntactically a
product. With the stuck head, a lambda can be normalised at
`tUp Prop s (tProd ..)` through `dn_normal_at_up`, so the type is a product
OR a stuck lift of one. Restatement to use: there are `na Dom Cod` with
`lift_core T = tProd na sa sb Dom Cod` and
`nf_strip_up nT = nfProd r sa sb nDom nCod`, the term typed at the product,
the product typed at some sort `S0` with
`normal_sort_eqb Σ S0 (sort_of_product sa sb) = true`, and the three
sub-derivations as before. The proof is the existing last case read
positively (`deep_normal_whnf_peel`, `deep_normal_whnf_lambda_type_prod`, and
`whnf_up_not_intro` to see that only one lift is present). Its users must
then conclude at the lifted type with `conv_Raise`: PCUICNormalSound.v (2
uses in `normal_whnf_lambda_context_comparison_step`),
PCUICNormalComparisonSteps.v (l.1050, 1052, 1209, 3298),
PCUICNormalComparisonInduction.v (l.2095, 2322, 2635), and the computational
twin `comp_deep_normal_whnf_lambda_inv` in
PCUICComputationalNormalComparison.v (l.1299, 1302). The cheapest shape is a
core lemma taking the product typed components as hypotheses (the present
proof, verbatim) and a thin wrapper per user.

Remaining work in stage 2, in dependency order:

1. `deep_normal_whnf_lambda_inv` and its users, as above.
2. PCUICChainCollapse.v (markers at l.573, 584): `lagree` through `lift_core`
   with the kind premise, `lagree_refl`, `lagree_same_core`, `lagree_conv`
   (second use of the injectivity statement on the bodies of two stuck lifts),
   `whnf_up_retarget` for a product body, the stuck branch of `lift_whnf`, a
   lemma giving equal kinds of the codomain sorts of chain related products.
3. PCUICProductChains.v (markers at l.107, 116): `cod_raise` and
   `prod_cod_chain_of` with the kind hypotheses; this is hard obligation (i),
   still a hand argument (stage 0 above), nothing of it is compiled.
4. PCUICNormalStructuralComplete.v l.750 and PCUICErasureNormalDeterminism.v
   l.3112: the new goal of `el_gen_prod_intro`; `chain_product_right` restated
   through `lift_core`.
5. PCUICComputationalNormalSound.v l.1865 (`up_prod_step_comparison_sound`
   needs the kind premise of `dn_up_prod`, and the match on certificate
   constructors at l.1784 needs the new case) and
   PCUICComputationalNormalComparison.v l.765, 777, 1371, 1374 (same repair as
   in PCUICNormalSound.v; the destructuring of the kind conjunct is already
   inserted at l.1314, 1569, 3227).
6. Files not yet reached by any build with the new constructor:
   PCUICNormalComplete.v, PCUICNormalComparisonInduction.v,
   PCUICNormalComparisonSteps.v, PCUICTowerNormal.v, PCUICErasedRaise.v,
   PCUICArityRaise.v.

Stages 3 to 5 are not started. Known safechecker work: markers at
TemplateConversionFoundations.v l.459, 466; TemplateDirectInductive.v l.559;
PCUICSafeConversionElChains.v l.38, 443, 444, 529, 530; the false statements
`leq_sort_kind`, `chain_sort_kind`, `direct_below_propositional`,
`sort_family_join`, `leq_sort_family`; every site that builds or inverts a
weak head normal lift (list in the handoff of the previous subsection); the
executable comparison must gain the kind test (it has no occurrence of the
codomain relevance test today, so its own test has to be located first).

Trust cost, to be ruled on before stage 2 is called done: the TEXT of the
assumed statements `DeepTypeCtorInjStatement` and `DeepNormalizationIn` is
unchanged, but both quantify over certificates and weak head normal forms, and
the certificate inductive has one more constructor (`dn_whnf_up_prod`) and one
more premise (`dn_up_prod`). So the assumptions now also assert that a lift of
a product out of `Prop` is a weak head normal form that is not convertible to
a product, and that normalisation stops there. This is not a pure addition of
a mirrored case for the injectivity statement: it is a new disjointness claim
between two type formers. In the set model it holds for inhabited domains
(`{∅}` against a singleton graph) and FAILS for an empty domain, where both
sides are `{∅}`; since conversion in this system is typed and the model is not
complete, this is not a counterexample to the syntactic statement, but it
means the model cannot be used to justify it.

## Stage 2, second session: results, a counterexample, handoff

Source diff of this session (on top of b4190594c, replaces wip-stage2.patch):
`/home/rocq4lean/metalean-handoff-20261204/r188/prople/wip-stage2b.patch`.
It contains no `Admitted` and no axiom in the files listed as compiled.

### Compiled (single files and partial pcuic builds)

PCUICNormalSound.v, PCUICDeepNormalDeterminism.v, PCUICChainCollapse.v,
PCUICProductChains.v, PCUICTowerNormal.v, PCUICErasedRaise.v,
PCUICErasedFieldRetyping.v. Statements: see TO_REVIEW.md (in the patch).

- `deep_normal_whnf_lambda_inv` is restated through `raises` and
  `nf_strip_up`; its user in PCUICNormalSound.v is repaired.
- The agreement relation is `lagree_gen k`, through `lift_core`. The flag
  breaks a circularity: the kind of the sort of a product needs uniqueness of
  sorts (`sort_of_type_compare`), which is proved from the collapse at
  `k = false`; the collapse is then run again at `k = true`.
- Kind separation, compiled: `chain_product_kind`. No chain relates a
  product with a propositional codomain sort to one with a codomain in a
  `Type`.

### Obligation (i): verdict

- Codomains that are not propositions: PROVED by compilation
  (`prod_cod_chain_of` with two hypotheses `is_propositional _ = false`).
  This covers every pcuic caller (one end is always a sort).
- Two propositional codomains: OPEN, no counterexample. The walk keeps
  `tUp b M B ≡ tUp x M X : tSort M`; coming back to `Prop` needs
  `tUp Prop M X ≡ tUp Prop M P : tSort M -> X ≡ P : tSort Prop`. The assumed
  `DeepTypeCtorInjStatement` gives it in the case `dtca_Up` but not in the
  case `dtca_Ind_irr` (two instances of a movable cumulative inductive at
  `Prop`: only a variance comparison and `ind_args_chain`). It needs a
  stronger assumed statement or another route. Only one safechecker caller
  needs it (UntypedConversionStepSoundness.v l.273).
- Mixed kinds: false, as known.

### A FALSE theorem: `erasure_normal_determinism` (stop point)

`erasure_property (nj_type Γ A n s)` says: for every well sorted `B` with
`ea A = ea B`, the forms are accepted by `normal_type_el_eqb`. Under the
always stuck rule take, in a context with `D : Type` and `Q : Prop`,

    A := tProd na sD sProp D Q                         : tSort sProp
    B := tProd na sD (sType u) D (tUp sProp (sType u) Q) : tSort (sType _)

`erase_annotations` drops lifts and sort annotations, so `ea A = ea B`. Both
are well sorted and in normal form. Their forms are
`nfProd r sD sProp nD nQ` and `nfProd r sD (sType u) nD (nfUp sProp (sType u) nQ)`
and `el_gen` rejects them by the kind test (checked by compilation: for all
`eqf phi sx sy r sa a b u`,
`el_gen eqf phi sx (nfProd r sa sProp a b) sy (nfProd r sa (sType u) a (nfUp sProp (sType u) b)) = false`).
The kind test cannot be dropped: `chain_product_kind` (compiled) shows `A` and
`B` are related by no chain. So the lemma ending at
PCUICErasureNormalDeterminism.v l.3112 (product case) is false, and with it
the theorem. A hypothesis on the kinds of the two sorts at the root does not
repair it: `Π (x : Π E Q). C` and `Π (x : Π E (tUp Prop U Q)). C` have the
same erasure and the same sort, and are not accepted either.

Meaning: with a stuck lift of a product out of `Prop`, a lift-free term no
longer has one elaboration up to chains. Erasure determinism is what the
erased checkers of the safechecker rest on (about 20 files import it). This
needs a design decision (keep a kind mark in the erasure, a hereditary kind
agreement as a hypothesis, or abandon always stuck); it was not taken here.

### Remaining stage 2 work, in order

1. Decide the point above. Everything below PCUICErasureNormalDeterminism
   is blocked by it.
2. PCUICNormalStructuralComplete.v: `chain_product_right` restated and its
   user repaired with `chain_product_kind` (edited, never compiled).
3. PCUICComputationalNormalSound.v l.1784: `dn_up_prod` now has 11
   arguments (first error of the last build); marker at l.1865; new
   constructor case.
4. PCUICComputationalNormalComparison.v markers l.765, 777, 1371, 1374;
   twin `comp_deep_normal_whnf_lambda_inv` (l.1237) and `comp_tower_prod_whnf`
   (l.4879) to restate as their models.
5. Users of `deep_normal_whnf_lambda_inv`: PCUICNormalComparisonSteps.v
   l.1050, 1052, 1209, 3298; PCUICNormalComparisonInduction.v l.2095, 2322,
   2635 (one more component `S0`; `subst` on the type replaced by `raises`).
6. Not reached: PCUICNormalComplete, PCUICArityRaise, PCUICRaiseJoin,
   PCUICNormalAppInjectivity (users of `lagree`, probably unchanged).
7. Safechecker users of `tower_prod_whnf` (4 sites) and of
   `chain_product_right` (6 sites) need the new conclusions (stage 3).

## Outward lift rule and Aczel encoding

Scoping only, no tracked source changed. Each claim is tagged (read),
(compiled) or (hand). The compiled part is one scratch file,
`/tmp/claude-1004/r188/prople/scratch/Aczel.v`, checked with
`/opt/opam/rocq-dev/bin/rocq c` against the stale objects of `utils` and
`setmodel/theories/Core` (they load; no package was built).

Proposal. For a codomain in `Prop` the lift moves OUT of the product:

    conv_prod_up_out : forall na A Q sA sB s'',
      lift_typing typing Σ Γ (j_vass_s na A sA) ->
      typing Σ (Γ ,, vass na sA A) Q (tSort sB) ->
      Sort.is_propositional sB = true ->
      wf_sort Σ s'' -> Sort.is_propositional s'' = false ->
      leq_sort (global_ext_constraints Σ) sB s'' ->
      Σ ⨾ Γ ⊢ tProd na sA s'' A (tUp sB s'' Q)
          ≡ tUp sB (Sort.sort_of_product sA s'') (tProd na sA sB A Q)
          : tSort (Sort.sort_of_product sA s'')

Both sides have the stated sort: the left by `type_Prod`, the right by
`type_Up` because `sort_of_product sA sB = sB` and `sB <= sop sA s''`. The
rule is always defined. `tUp Prop s (forall x : A, Q)` with `s` not above
`sA` is not the image of any product and stays an outer lift.

### Verdict

**Feasible with conditions.** The rule repairs the two failures of the always
stuck design (chains are again a congruence under a codomain, erasure
determinism holds for both counterexamples), and the model equation it needs
is proved (compiled) for Aczel's encoding. The conditions:

1. The function layer of the set model moves to Aczel's encoding, and the
   lemmas that use "the empty set is not a function on an inhabited domain"
   are replaced by new arguments (three lemma families, below). This is the
   part with a real risk.
2. A product is no longer a weak head normal form by its head alone: its
   head depends on the end of its codomain spine. Either the notion of weak
   head normal form changes, or the assumed injectivity statement
   `DeepTypeCtorInjStatement` gains a case "product against lifted `Prop`
   product". This is a trust decision, opposite to the one of stage 2.
3. `SProp` stays unrelated, as before. Subsingleton elimination must read the
   principal sort of a constructor argument, not its stored sort.

### A. Set model

Current definitions (read):

- `ModelSets.v` l.98 `lam A f := ZFreplacement A (fun x y => y ≡ ⟨x; f x⟩)`
  (a graph), l.121 `app F a := ⋃ {b ϵ ⋃⋃F | ⟨a; b⟩ ∈ F}`, l.301
  `propPi A B := {x ϵ oneS | ∀ a ∈ A, ∅ ∈ B a}`.
- `ZFLibrary.v` l.540 `setArr A B := {R ϵ 𝒫(A ⨯ B) | isFunRel ..}`, l.766
  `setPi n A B := {f ϵ A ⇒ 𝕍 n | ∀ a ∈ A, setAppArr A (𝕍 n) f a ∈ B a}`.
- `ModelInterp.v` l.140 to 150: a product is `propPi` when the codomain sort
  is propositional and `setPi (lvl (sop s1 s2))` otherwise; a lambda or an
  application whose codomain sort is propositional is `∅`, otherwise `lam` or
  `app`; l.173 `interp (tUp _ _ A) = interp A`.

The rule is false in the current model. With `A = {∅}` and `Q = {∅}`:
`propPi A Q = {∅}` and `setPi n A Q = { {⟨∅;∅⟩} }`, and a pair is not empty.
(compiled: `current_differs n : setPi n oneS (fun _ => oneS) ≡ propPi oneS
(fun _ => oneS) -> FalseS`.) The two sides agree only when `A` is empty.

Aczel's encoding (compiled, intuitionistic, no excluded middle used):

    alam A f := ⋃ (repl A (fun a => repl (f a) (fun z => ⟨a; z⟩)))
    aapp F a := {z ϵ ⋃⋃F | ⟨a; z⟩ ∈ F}
    aPi A B  := {F ϵ 𝒫 (alam A (fun a => ⋃ (B a))) |
                   F ≡ alam A (aapp F) ∧ ∀ a ∈ A, aapp F a ∈ B a}

Compiled in the scratch file: `in_aapp`, `in_alam`, beta `aapp_alam`,
`aapp_alam_dom`, `aapp_empty`, `aapp_elem`, `alam_ext`, `alam_empty`
(a function with empty values is `∅`), `alam_in_aPi`, `aapp_in_aPi`, eta
`aPi_eta : F ∈ aPi A B -> F ≡ alam A (aapp F)`, `aPi_funext`, universe
closure `alam_in_univ` and `aPi_in_univ` (same hypotheses as `setPi_typing`),
and the decisive equation

    aPi_propPi : (∀ a ∈ A, B a ⊂ oneS) -> aPi A B ≡ propPi A B.

So the soundness case of the new rule is `aPi_propPi` plus
`sub_oneS_in_univ` for the sort. `aPi` has no level argument, so
`setPi_level` and `setPi_incl` become trivial; a dummy level can be kept to
leave the 83 lines that mention `setPi` untouched.

What survives by statement (grep over the 410 `.v` files of
`setmodel/theories`, 294 of them under `Legacy/`; counts are lines / files):
`app_lam` 48/22, `lam_ext` 66/34, `lam_in_pi` 14/12, `app_in_pi` 20/13,
`pi_funext` 3/3, `setPi_ext` 39/24, `setPi_typing` 6/5, `setPi_level` 7/4,
`setPi_incl` 3/2, `app_empty` 5/4, `app_lam_dom` 13/8, `app_elem` 4/3, and
all of `propPi_*` (`propPi_ext` 37/23, `propPi_app` 23/15,
`empty_in_propPi` 14/9). Their scratch counterparts are the lemmas listed
above. Eta for functions holds: `conv_η_fun` (`ModelSound.v`, about l.3866)
uses only `pi_funext` and `oneS_unique`. `conv_PI` uses only `oneS_unique`
and is untouched. The propositional branches of `interp` for lambda and
application can stay: under Aczel they agree with the general branch
(`alam_empty`, `aapp_empty`), which is exactly what makes a lambda annotated
at `Prop` and the same lambda annotated at `forall x : A, tUp Prop s Q`
denote the same set.

What uses the graph encoding directly (same grep): `in_lam` 14/4 (ModelSets
10, ModelAccess 2, ModelSound 1, ModelFix 1), `pair_in_lam` 5/2, `app_unique`
7/3 (ModelSets, ModelAccess, ModelW), `app_out` 2/1, `app_graph` 14/8 (4 in
Legacy), `lam_in_arr` 5/4, `setAppArr` 79/13 (ZFLibrary 21, ZFAcc 21,
ContainerFam 6, ModelAccess 5, NestedGuard 4, NestedGen 2, Recursive 2,
ModelSets 3, Legacy 15 in 5 files), `graphToRel` 32/6, `setArr_cod_mono`,
`setAppArr_cod_mono`, `setArr_cod_restrict` 13 lines in 4 files outside
ModelSets, `unfold setPi` 8 lines (6 in Legacy), `unfold app` 4 lines
(ContainerFam l.63, FixOk l.479, Dpi l.347, NestedAuto l.107). In total
about 20 files outside `ModelSets.v` and `ZFLibrary.v`, of which about 8 in
Legacy, and on the order of 100 lines.

Two groups must be told apart:

- Internal graphs that are not interpretations of products: the recursion of
  `ZFNat.v` and `ZFAcc.v` on library graphs, and the W trees. The axiom
  `ZFuniv_W` (`SetTheory.v` l.109 to 122) is stated with `ZFgraph`, and
  `ModelW.graph_app` (l.64), `graph_ext` (l.73), `ModelNestedGuardedW` and
  `ModelAccess` l.457, 799, 893 apply `lam` and `app` to such graphs. These
  keep the present definitions under new names (say `glam`, `gapp`). The
  tree of a functional constructor argument is built by replacement from a
  meta level function (`ModelW.v` l.338), so the W layer reads a model
  function only through `app`; the inductive construction itself does not
  depend on the encoding of model functions (read, not rebuilt).
- Model functions read through the library application
  (`setAppArr D (𝕍 m) f d` in ModelAccess l.1079 to 1100, NestedGen l.1128,
  ContainerFam, NestedGuard, Recursive) or through `app_graph`: restate with
  `app`. Mechanical.

What becomes FALSE (compiled witnesses `empty_in_aPi`, `alam_dom_lost`):

1. `ModelSound.pi_pair` (l.382), `empty_not_pi` (l.395), `lam_dom_pi`
   (l.388), and their clients `dead_node`, `lam_node_dom`, `dead_spine`
   (l.764), `dead_spine_some`: "a node whose head is `∅` and whose product
   has an inhabited domain has a propositional codomain annotation". With the
   rule this is false in the SYNTAX too: a proof raised to
   `tUp Prop s (forall x : A, Q)` is applied at a node annotated with a
   `Type` codomain. `close_prop` (l.780) then needs "the type is a subset of
   the one point set" from another source than the annotation.
2. `ModelFix.lam_dom` (l.398) and `empty_not_in_pi` (l.406), used in
   `uncn_lambdas` (l.432, 433) to exclude a lambda annotated at `Prop` under
   a product annotated at a `Type`. That case becomes real. The discipline
   `relprods` (49 lines in 10 files of `Inductive/` and `Guard/`) assumes
   that the annotations of the products of a fixpoint type describe its
   lambdas.
3. `Guard/ModelNestedFix.typed_singleton_unfold` (l.129): "a graph entry
   witnesses a solution; the inhabited domain premise is essential". The
   junk value of `fix_val` is `∅`, and `∅` is now a legitimate function.

The replacement fact in all three is "the value is `∅` and it is the only
element of its type". The value part is free (`aapp_empty`). The type part
is not: `∅ ∈ aPi A B` and `aPi A B ⊂ oneS` do not give `B a ⊂ oneS` without
a case analysis on `a ≡ a0`, and the model is intuitionistic (`IZFU`). So the
sub-singleton fact must be carried by the typing invariants (`spine_ok`,
`top_ok`, the fixpoint typing hypotheses), or the specification must require
the lambdas of a fixpoint body to carry the annotations of its type.

Riskiest lemma: `ModelFix.uncn_lambdas` together with the `relprods`
discipline of the fixpoint and guard layer; second, `ModelSound.dead_spine`
with `close_prop` (cases `conv_quot_ind` and the dead spines). Neither was
attempted.

Other obligations (read): the case `conv_up_Prod` keeps its present proof
for kind preserving lifts (`leq_sort_propositional` at l.3909 becomes the
kind premise); `conv_case_up` across kinds needs the argument of section B
of this note; `leq_sort_propositional`, `lvl_product_up`,
`sort_of_product_up` occur on 7 lines, all in `ModelSound.v`.

Size (estimate): `ModelSets.v` function layer about 300 lines rewritten (the
scratch file is 160 lines and covers the core), about 100 mechanical lines
in about 20 files, one new soundness case of about 30 lines, and the three
families above, which are the unknown. One to three weeks, most of it in 1
to 3 above, plus full `setmodel` rebuilds.

### B. Syntax side

Rules. Write R1 for `conv_up_refl`, R2 for `conv_up_up`, R3 for
`conv_up_Prod` restricted to kind preserving lifts (stage 1, in practice
`Type` to `Type`, oriented inward), R4 for `conv_up_dom` (outward), R5 for
the new rule (outward). No other rule is needed:

- Lambdas and applications. `conv_beta` (`PCUICCumulativitySpec.v` l.1463)
  already accepts a lambda whose annotations differ from those of the node
  (comment l.1471: "its own annotations may differ from the node's, e.g. by
  lift placement"). So `tLambda na sA s'' A (tUp sB s'' Q) t` and
  `tLambda na sA sB A Q t`, the second raised and converted by R5, are
  convertible at `tProd na sA s'' A (tUp sB s'' Q)` by `conv_η_fun` and two
  beta steps (hand). No term level companion rule.
- `type_Raise`, `type_Lower`: unchanged. A term of type
  `tUp Prop s (forall x : A, Q)` with `s` not above `sA` is lowered before it
  is applied, as today.
- `conv_upA_beta` produces `tUp Prop s (f x)` in a codomain; R5 then fires.
  No rule needed.

Critical pairs (hand), joinable up to `eq_sort` on the annotations:

- R3 over R5, `tUp (sop sA s'') t (Π A (tUp Prop s'' Q))`: R3, R2, R5 give
  `tUp Prop (sop sA t) (Π A Q)`; R5, R2 give `tUp Prop t (Π A Q)`. The
  premise of R3 gives `sA <= t`, so `sop sA t` and `t` are equal sorts.
- R4 with R5, `Π (tUp s1 s1' A) (tUp Prop s'' Q)`: R4, R5, R2 and R5, R4,
  R1 both give `tUp Prop (sop s1' s'') (Π A Q)` (R4 at a `Prop` codomain is a
  lift from `Prop` to `Prop`).
- R5 under R5 (nested codomains): one path, the lift climbs to the root of
  the block.
- R5 with R1: none, the target of R5 is not propositional.
- Termination: R3 only moves `Type` to `Type` lifts inward, R5 only moves
  lifts out of `Prop` outward, R4 produces a lift whose source is a product
  sort; no rule undoes another.

Normal forms (hand): a lift out of `Prop` occurs only (a) at the root of a
maximal block of products ending in a `Prop` codomain, with any target sort,
(b) on a stuck `Prop` type (neutral, inductive), (c) where a `Type` is
expected in an argument position. It never occurs directly as the codomain
of a product.

The real cost: a product is not head stable. `forall x : D, F x` with
`F x` reducing to `tUp Prop s Q` is a product whose normal form is an outer
lift, so the head of a type is known only after normalising the end of its
codomain spine. Two ways: (i) weak head normalisation keeps products, and
the comparison of `Π A B` against `tUp Prop s (Π A' Q)` at a common sort
compares `B` with `tUp Prop sB Q` (the rule read inward, on demand, always
possible because the common sort is above `sA`); (ii) the certificates use
the outward form. In both cases `DeepTypeCtorInjStatement` must state that
a product and a stuck lifted `Prop` product may be convertible, with
convertible domains and codomains up to that lift. In stage 2 the assumed
statement said the opposite (disjoint heads), and the model could not
justify it; with Aczel's encoding the two sides are the same set.

Erasure determinism (hand):

- `Π x : D, Q` and `Π x : D, tUp Prop U Q`: the second converts by R5 to
  `tUp Prop (sop sD U) (Π x : D, Q)`, one raise step from the first. Chain
  related.
- `Π (x : Π E Q), C` and `Π (x : Π E (tUp Prop U Q)), C`: the domain of the
  second converts by R5 to a lift of the domain of the first, then R4 moves
  that lift to the root (the codomain is typed in both contexts by
  `type_Raise` and `type_Lower` on the variable). Chain related.
- `cod_raise` holds again for every `s0 <= s1` (R3 inside `Type`, R1 inside
  `Prop`, R5 from `Prop` to `Type`), so `prod_cod_chain_of` is true as
  ORIGINALLY stated, by induction on the chain, and the open case of
  obligation (i) (the injectivity (InjP) and `dtca_Ind_irr`) is not needed.

Counterexample hunt (hand, none found). Checked: lifts in argument
positions (the expected sort is fixed by the head, and
`tUp Prop s (Π A Q)` against `Π A (tUp Prop s'' Q)` is R5 when
`sop sA s''` is `s`, and has a single form otherwise), lambdas (above),
match return types (`conv_case_up`), fixpoint types (`conv_fix_up`), arity
lifts. Uniqueness of sorts: R5 relates two terms at one sort, and every
annotated term still has one sort up to `eq_sort`; the class of a type is
`{Prop} ∪ {Type u | u >= u0}`, which has a least element. One point that is
not a counterexample but must be handled: `elim_sort_prop_ind` reads the
STORED sort of a constructor argument, and the stored sorts of
`forall x : D, Q` and `forall x : D, tUp Prop s Q` differ while the types are
chain related. The declaration check must use the principal sort (sound in
the model: both are subsets of the one point set).

### C. Principal types

With `F (x : D) : Type@{u} := tUp Prop (Type u) Q`:
`forall x : D, F x : tSort (sop sD (Type u))` and `forall x : D, Q : Prop`.
After delta and beta in the codomain, R5 gives
`forall x : D, F x ≡ tUp Prop (sop sD (Type u)) (forall x : D, Q)` at
`sop sD (Type u)`. They are convertible up to one outer lift, at the sort of
the larger one; they are not convertible at a common sort without that lift,
as for any universe lift today.

The sort of an annotated product is determined by its annotations, not by its
erased normal form (this was already so inside `Type`). What the erased
normal form determines is the lift free core and its least sort: `Prop`
exactly when the end of the codomain spine has least sort `Prop`. The
annotated normal form is then the core with lifts at the root and at the
argument positions, and each of these is fixed by the expected sort. So
"erased normal form plus least sort inference" determines the annotated
normal form up to chains, which is the statement of
`erasure_normal_determinism` (acceptance by the lift insensitive comparison),
and the checker rule "infer `Prop` when possible" is least sort inference.
Hand argument; it relies on the normal form description of B.

### D. What survives of `wip-stage2b.patch`

- Stage 1 (`leq_sort_`, `leqb_sort_`, restated `sort_of_product_up`,
  one-directional `leq_prop_is_propositonal`, the kind premise of
  `conv_up_Prod`, `sort_join`, the six typing metatheory files): survives.
  R5 is one more constructor (two induction principles, `PCUICCumulSize`, one
  case per metatheory file).
- `dn_up_prod` with its kind premise and the stuck head `dn_whnf_up_prod`:
  survive, the stuck lifted `Prop` product is still the normal form. A new
  certificate step is needed for R5, with the head stability decision of B.
- `deep_normal_whnf_lambda_inv` through `raises` and `nf_strip_up`:
  survives unchanged (a lambda can still be normalised at a stuck lift).
- `deep_type_el_prod_upper`, case of two `Prop` codomains (compiled in
  stage 2): survives. The mixed case, which the kind test excluded, becomes
  a new case proved by R5.
- The kind test in `el_gen` and `normal_form_eqb` (five sites,
  `el_gen_prod_inv`, `el_gen_prod_intro`): must be REMOVED, back to the
  comparison by relevance. It is what rejects the counterexample pair.
- `chain_product_kind`, `prod_kind_hyp`, `prod_kind_true`, `kind_rel` and
  the flag `k` of `lagree_gen`: redone. `chain_product_kind` is false under
  R5 (the counterexample pair is chain related across kinds). `lagree_gen`
  keeps its shape through `lift_core`, but its product case must relate
  codomains up to a lift again instead of asking equal kinds; the two pass
  collapse (`k = false` then `k = true`) loses its purpose.
- `prod_cod_chain_of` with two `is_propositional _ = false` hypotheses and
  `cod_raise` with the kind hypothesis: replaced by the original statements.
- `lconv`, `lconv_chain`, `chain_lift_core`, the tower lemmas,
  `kind_cross_prop`, `is_propositional_sup_product`: independent of the
  design, kept.
- The safechecker false statements (`leq_sort_kind`, `chain_sort_kind`,
  `direct_below_propositional`, `sort_family_join`, `leq_sort_family`) are
  false in both designs.

### E. Staged plan

0. Done: the model equation `aPi_propPi` and the function layer lemmas, in
   the scratch file (compiled).
1. Smallest decisive next step, still in scratch (days): restate
   `dead_node` / `close_prop` and `uncn_lambdas` so that the sub-singleton
   fact comes from the typing invariant, and prove them over `aPi`. If this
   needs a hypothesis on fixpoint bodies in the specification, decide it
   here.
2. Swap the function layer in `ModelSets.v` (graphs renamed for W, Acc and
   Nat; a dummy level on `setPi`), one keep-going build of `setmodel` to
   measure the breakage. One to three weeks with step 1.
3. Specification: add R5; typing metatheory. A day or two.
4. Conversion layer: remove the kind test, restore `prod_cod_chain_of`, new
   normal form step, the head stability decision and the restated injectivity
   assumption, `PCUICErasureNormalDeterminism`. Two to four weeks.
5. Safechecker and kernels: not mapped, at least as large as step 4.

All sizes are estimates, none measured.

### Read, compiled, hand

- Read: the definitions and line numbers above, the grep counts, the
  conversion and typing rules, the summary of the patch.
- Compiled (scratch only): everything named in A under "compiled",
  including `current_differs`, `aPi_propPi`, `empty_in_aPi`,
  `alam_dom_lost`.
- Hand: the soundness case of R5 in `ModelSound` (it reduces to
  `aPi_propPi` but was not written), all of B, C and D, the classification of
  the false lemmas and their repair, and every size.

## Outward lift rule: the PCUIC side in detail

Follow up of the previous section, on the syntax only. Tags as before:
(read), (compiled), (hand). Compiled here: one more scratch file,
`/tmp/claude-1004/r188/prople/scratch/CodRaiseOut.v`, against the objects of
`pcuic/theories` on disk (they load with `/opt/opam/rocq-dev/bin/rocq`).
Everything else in this section is read or hand argument. Line numbers are
those of the committed sources of this branch.

### Summary

**Feasible with conditions, and cheaper than stage 2 if the rule is used as
an equation of the chain theory and not as a reduction step.** Three points
carry the answer:

1. The outward rule and the level rule are the same equation. The outward
   rule at target `sop sA s''` is `conv_up_Prod` with a `Prop` codomain and a
   target above `sA`; conversely the level rule at `s'` with `sA <= s'` is the
   outward rule at `s'' := s'` (then `sop sA s'` and `s'` are equal sorts).
   So the specification gains one equation, and its orientation only matters
   for the normal form certificates and for the argument that justifies the
   assumed injectivity.
2. With that equation, `Chain` is again a congruence under product
   codomains, the lift insensitive comparison `el_gen` of the committed
   source (no kind test) is sound again, and `erasure_normal_determinism`
   holds again by its original proof.
3. The one real change of meaning is in the assumed
   `DeepTypeCtorInjStatement`: a weak head normal product and a stuck lifted
   `Prop` product can now be convertible, so the statement needs a mixed
   case. Its justification is confluence of the oriented system (outward),
   which is where the user's orientation is used.

### 1. Rule set and its place in `PCUICCumulativitySpec.v`

Existing rules (read, l.1766 to l.1803): `conv_up_refl`, `conv_up_up`,
`conv_up_Prod` (in the committed text:
`tUp (sop sA sB) s' (tProd na sA sB A B) ≡ tProd na sA s' A (tUp sB s' B) :
tSort s'`, premises `lift_typing (j_vass_s na A sA)`, `B : tSort sB`,
`wf_sort s'`, `leq_sort (sop sA sB) s'`), `conv_up_dom` (lift on a domain
moves to the root).

New constructor, placed right after `conv_up_Prod` (number 36 in both hand
written induction principles, comments at l.2395 and l.3296, so the later
cases shift by one; also `PCUICCumulSize.v`):

    | conv_prod_up_out : forall na A Q sA sB s'',
        lift_typing typing Σ Γ (j_vass_s na A sA) ->
        typing Σ (Γ ,, vass na sA A) Q (tSort sB) ->
        Sort.is_propositional sB = true ->
        wf_sort Σ s'' -> Sort.is_propositional s'' = false ->
        leq_sort (global_ext_constraints Σ) sB s'' ->
        Σ ⨾ Γ ⊢ tProd na sA s'' A (tUp sB s'' Q)
            ≡ tUp sB (Sort.sort_of_product sA s'') (tProd na sA sB A Q)
            : tSort (Sort.sort_of_product sA s'')

`conv_up_Prod` keeps the kind premise of stage 2
(`Sort.is_propositional sB = Sort.is_propositional s'`). An equivalent and
smaller edit is to replace that kind premise by the disjunction "same kind,
or `leq_sort sA s'`"; the separate constructor is preferable because it
states the target `sop sA s''` and so needs no level test.

Boundary lemma (the case of `conv_typing`, hand): left side by `type_Up` on
`Q` then `type_Prod`; right side by `type_Prod` at `sop sA sB`, which
computes to `sB` for a propositional `sB`, then `type_Up` with
`sB <= sop sA s''` (from `sB <= s''` and `leq_sort_product`) and
`wf_sort (sop sA s'')` (from `wf_sort sA`, `wf_sort s''`). No premise is
missing. `SProp` is excluded by `leq_sort sB s''`, since `SProp` is below no
`Type`.

No companion rule is needed (hand, from the rules read):

- `conv_up_up` and `conv_up_refl` as they are.
- Lambda and application annotations: `conv_beta` (l.1463) asks only that the
  lambda be typed at the product of the application node, so beta fires
  across the two annotations; with `conv_η_fun` this relates
  `tApp na sA s'' A (tUp sB s'' Q) f a` and `tApp na sA sB A Q f a` (expand
  `f`, one beta), exactly as for a `Type` to `Type` lift today.
- `type_Raise`, `type_Lower`, `conv_Raise`, `conv_Lower` unchanged.

### 2. Layer by layer

**Typing metatheory.** One more case, of the shape of the `conv_up_Prod`
case, in each proof by induction on the conversion: `PCUICRenameTyp`,
`PCUICInstTyp`, `PCUICUnivSubstitutionTyp`, `PCUICContextConversionTyp`,
`PCUICOnFreeVarsSpec`, `PCUICCumulSize`, `PCUICAnnotatedCumulTyping` (the
files the stage 2 patch touched for its premise, 2 to 5 lines each there).
`conv_up_Prod` is mentioned on 36 lines in 19 files, which bounds the number
of case sites. The premises are stable: `is_propositional` is invariant
under universe substitution and `leq_sort` is monotone. Uniqueness of sorts
(`conv_sorts_agree`, 14 lines in 7 files) is not affected: the rule relates
two types at one sort and every annotated type keeps one sort.
`sort_of_product_up` and `sort_join` stay as restated in stage 1. Principal
types: see the previous section, C.

**Normal forms and certificates.** Recommended: no new reduction step.

- `tUp s s' (tProd na sA sB A Q)` across kinds is a weak head normal type
  former: `dn_whnf_up_prod` of stage 2, unchanged.
- `dn_up_prod` keeps its stage 2 kind premise (a `Type` to `Type` lift on a
  product still moves inward).
- A product whose codomain is a lifted proposition STAYS normal, and
  `dn_whnf_prod` (`PCUICDeepNormal.v` l.346, no premise) is untouched.

So the two sides of the new rule are two normal forms of one class, exactly
as the two sides of `conv_up_dom` are today (there is no certificate step for
`conv_up_dom`; uniqueness of normal forms is only up to the lift insensitive
comparison). The literal outward orientation, where the product with a
lifted `Prop` codomain is NOT normal, is possible but expensive: a product
would be weak head normal only if the weak head normal form of its codomain
is not a lift out of `Prop`, so `dn_whnf_prod` gains a premise under a
binder, and `dn_whnf_prod` is used on 123 lines in 44 files. Nothing found
in this study needs that orientation in the certificates.

**Chain theory.** `Chain` (`PCUICConversionChain.v` l.13) is again a
congruence under product codomains:

- Compiled: `cod_raise_out` in the scratch file. From the new rule as a
  hypothesis, `Chain (tProd na sA sB A Q) (tProd na sA s'' A (tUp sB s'' Q))`
  for `sB` propositional and `s''` not: one `chain_raise` to `sop sA s''`
  and the rule read right to left.
- Read: the committed proof of `cod_raise` (`PCUICProductChains.v` l.90)
  uses `conv_up_Prod` twice, both times at the target `sop sA s1`, which is
  above `sA`. So it is the new equation in the cross kind case, and the
  kind preserving rule otherwise. Hence `cod_raise` holds for every
  `s0 <= s1` and `prod_cod_chain_of` (l.121) holds as ORIGINALLY stated, by
  its committed induction on the chain (hand for the assembly).
- Consequently: `chain_product_kind`, `prod_kind_hyp`, `prod_kind_true` and
  `kind_rel` of the patch are false or useless and go away; the open case of
  stage 2 (two propositional codomains, the injectivity (InjP) and
  `dtca_Ind_irr`) is no longer needed.
- `lagree` (`PCUICChainCollapse.v` l.371): the product case already asks
  chains on domains and instantiated codomains, with no sort condition, so
  its statement fits. `lift_core` strips one root lift, so the ends
  `Π A (tUp Prop s Q)` and `tUp Prop s' (Π A Q)` have product cores related
  by `lagree_prod`. `lagree_core` asks `is_prod = false` on both sides, which
  remains right. The collapse `chain_collapse` must redo its step case
  "product against stuck lifted product" with the mixed injectivity case
  below; `lift_whnf` keeps its stage 2 statement (a lift across kinds on a
  product is weak head normal). The flag `k` of `lagree_gen` was introduced
  for the circularity with `sort_of_type_compare` (41 lines in 14 files);
  whether it is still needed once the kind hypothesis is gone was not
  determined.

**Lift insensitive comparison.** `el_gen` (`PCUICNormalForms.v` l.219, read)
in the committed source compares codomain sorts by relevance only, erases
lifts at the root and along product spines, and compares the carried sorts
with `normal_sort_eqb` only when both walks reach a core. `Prop` and `Type`
are both relevant, so this is the right comparison under the rule and the
kind test of stage 2 (five sites) is dropped. `normal_form_eqb` is mentioned
on 1098 lines in 57 files, but its text returns to the committed one, so
these do not move.

**`erasure_normal_determinism`** (`PCUICErasureNormalDeterminism.v` l.5383;
hand). Claim: two normal types with equal erasure are accepted by `el_gen`,
and acceptance gives a chain.

- Product case. Let `X = nfProd r sa sb a b` and `Y` a normal form with the
  same erasure. Erasure drops lifts and sort annotations, so `Y` is a
  product `nfProd r sa' sb' a' b'` under some root lifts, with erasure-equal
  domain and codomain. `el_gen` skips the root lifts of `Y`, then asks
  (1) equal relevance of `sa`, `sa'`: both are the relevance of the binder;
  (2) `el_gen` on the domains: induction hypothesis;
  (3) `el_gen` on the codomains: induction hypothesis in the context of the
  left binder; the right codomain is typed there because the two domains are
  chain related and `type_Raise`, `type_Lower` are silent on the variable;
  (4) equal relevance of `sb`, `sb'`: (3) gives a chain between the
  codomains, a chain moves a sort only along `leq_sort`, and `leq_sort`
  preserves relevance (`Prop <= Type` is relevant on both sides, `SProp` is
  related to nothing).
  With the kind test, (4) asked equal kinds, which is exactly what fails.
- Base case of the walk, unchanged: when both sides reach a core that is
  neither a lift nor a product, the carried sorts are the sorts of the two
  cores, and the sort of a core is determined by its erasure (head of a
  neutral, declaration of an inductive, successor for a sort).
- Counterexample pair: `Π D Q` at `Prop` against `Π D (tUp Prop u Q)`. The
  codomain walk on the right skips the lift and carries `Prop`; both reach
  `Q` at `Prop`. Accepted.
- Nested pair: the domains are the previous pair (accepted, at carried
  sorts `Prop` and `sop sE u`, which are never compared because the walk
  goes on to their codomains); then `C` against `C` at equal sorts.
  Accepted.
- A product against a stuck lifted `Prop` product: the root lift is
  skipped. Accepted.
- Soundness of acceptance (`el_gen` gives a chain) is `prod_cod_chain_of`,
  `prod_dom_chain_of` and `chain_raise`, restored above.

**Lambda inversion and application.**

- No new application form. `tApp` stores a syntactic product; a function
  `f : tUp sB s (Π A Q)` is first lowered (`type_Lower`) and the node is
  annotated at `(sA, sB, A, Q)`. This is the principal annotation and the
  one the checker produces (strip the stuck lift, as stage 2 already does).
  When `s` is `sop sA s''` the node may also be annotated at
  `(sA, s'', A, tUp sB s'' Q)` through the new rule and `type_Conv`; the two
  nodes are convertible by eta and beta (section 1).
- `deep_normal_whnf_lambda_inv`, as restated in stage 2 through `raises`,
  `nf_strip_up` and `lift_core`, already covers a lambda checked at a stuck
  lifted product. The new situation is a lambda annotated at `(sB, Q)`
  checked at the product `Π A (tUp sB s'' Q)`: this is the case "annotations
  differ by lift placement" that exists today inside `Type`, and it was
  excluded in stage 2 by `chain_product_kind`. It comes back, with the
  committed argument (chain between the two products, then `lagree_prod`).
- Subject reduction for beta. `conv_beta` types the lambda at the product of
  the node. Its boundary needs the body at the node's codomain: from the
  lambda's own product to the node's product there is a chain; `lagree_prod`
  gives a chain between the instantiated codomains; the body is retyped
  along it by `type_Raise`, `type_Lower`, `type_Conv`. For the new rule the
  chain is `Q{a}` raised to `tUp sB s'' Q{a}`. No new argument, but it uses
  the chain collapse, hence the injectivity assumption.
- Eta at a lifted product type: `conv_η_fun` at `Π A Q` after `type_Lower`,
  then `conv_Raise`.

### 3. The assumed statements

`DeepTypeCtorInjStatement` (`PCUICNormalInjectivity.v` l.117, read): two
weak head normal types convertible at a sort satisfy `deep_type_ctor_agree`
(l.65), whose cases are `dtca_Sort`, `dtca_Prod` (domains and codomains
related by `Chain`, sorts by relevance only), `dtca_Ind`, `dtca_ne`,
`dtca_Up` (two stuck lifts: equal sorts, bodies convertible at the source
sort), `dtca_Ind_irr` (with `lift_pair`: each side possibly under one stuck
lift). The statement is mentioned on 827 lines in 294 files, almost all as a
hypothesis passed along; `dtca_Prod` is matched in 4 files, `dtca_Up` in 1,
`deep_type_ctor_agree` in 12.

Its meaning changes, in the opposite direction to stage 2:

- Stage 2 made it say "a stuck lifted `Prop` product is not convertible to a
  product". Under the rule that is FALSE: `Π A (tUp sB s'' Q)` and
  `tUp sB (sop sA s'') (Π A Q)` are both weak head normal and convertible,
  and no existing case relates a product and a lift.
- Restatement: let `dtca_Prod` conclude through `lift_pair`, as
  `dtca_Ind_irr` does: the two types are two products, each possibly under
  one stuck lift, with chain related domains and chain related codomains.
  The mixed instance is the new content.
- Product against product is unchanged, and still up to chains. Two
  convertible products have the same sort, so their codomain sorts have the
  same kind; the cross kind situation only shows up in the mixed case.
- Two stuck lifted `Prop` products: `dtca_Up` (bodies convertible at
  `Prop`), unchanged.

Justification of the new content (hand). Orient the lift rules: refl, up-up,
`Type` lifts inward, domain lifts outward, lifts out of `Prop` outward. The
critical pairs of the previous section join and the system terminates
(section 4). In that system a product with a `Type` codomain rewrites to a
root lift only when its codomain rewrites to a lift out of `Prop`, and a
root lift out of `Prop` on a product is never removed. So if a product and a
stuck lifted `Prop` product have a common reduct, the codomain of the first
reduces to a lift of (a reduct of) the codomain of the second: this is the
chain asked by the mixed case, and the domains are related as in
`dtca_Prod`. This is the only place where the user's orientation is used,
and it is what makes the mixed case no stronger an assumption than
`dtca_Prod` is today.

Counterexample hunt for product injectivity (hand, none found):

- `Π (x : False), nat` against `tUp Prop Set (Π (x : False), True)`: equal
  in the set model (both one point), and the mixed case would ask a chain
  from `nat` to `True`. Not a counterexample: the statement is about
  derivable conversion and no rule relates them. It shows that the mixed
  case cannot be justified by the model, only by the rewriting argument.
- `Π (X : Type u), Q` lifted to a small `Type 0`: no product has that sort
  with a domain chain related to `Type u`, so only `dtca_Up` applies.
- A domain lift and a codomain lift together
  (`Π (tUp s1 s1' A) (tUp Prop s'' Q)`): both orders of the two rules give
  the same root lift; the agreement is by chains on both components.
- Codomain compared under the left binder while the right codomain is typed
  under a chain related domain: same situation as `dtca_Prod` today.

`DeepNormalizationIn` (813 lines in 294 files): its statement mentions the
normal form derivations, which under the recommendation are those of stage 2
(one more weak head normal shape, the stuck lifted `Prop` product). No
further change of meaning. Under the literal outward orientation it would
also assert termination of codomain normalisation inside weak head
normalisation of products.

### 4. Impredicativity and iterated products

- `Π (A : Type u), Q` with `Q : Prop` has sort `Prop`. A lift on its domain
  moves to the root by `conv_up_dom` as a lift from `Prop` to `Prop`, removed
  by `conv_up_refl`. Its lift to any `Type v`, also below `u + 1`, is a
  stuck outer lift: a small type whose only possible elements are proofs,
  as in Rocq.
- `Π x, Π y, tUp Prop s Q`: the inner product becomes
  `tUp Prop (sop sB s) (Π y, Q)`, which is again a lift out of `Prop` in a
  codomain, so the outer product becomes
  `tUp Prop (sop sA (sop sB s)) (Π x, Π y, Q)`. One step per binder.
- Termination (hand): a lift out of `Prop` only moves up through binders
  and is never pushed back (the inward rule requires equal kinds); a domain
  lift becomes a root lift, then possibly a codomain lift, never a domain
  lift again; `Type` lifts move inward and merge. Lexicographic measure:
  number of domain lifts, total binder depth of lifts out of `Prop`, total
  height of `Type` lifts.
- Confluence (hand): the critical pairs of the previous section, including
  a `Type` lift over a product whose codomain is a lifted proposition
  (inward then outward, or outward then merge, both give one root lift out
  of `Prop`).
- No rule creates a new product or changes a domain, so no logical strength
  is added beyond `Prop <= Type` itself.

### 5. Verdict and plan for the PCUIC side

Feasible with conditions. The conditions are the restated injectivity
assumption (section 3) and the unmapped safechecker layer.

Base: start from `wip-stage2b.patch`, not from scratch, and undo part of it.

1. Specification: add `conv_prod_up_out`; two induction principles,
   `PCUICCumulSize`, six typing metatheory cases. About 150 lines, one to
   two days including the rebuild of `pcuic` up to typing.
2. Return to the committed text for the kind test in `PCUICNormalForms.v`
   (14 lines of the patch), `PCUICNormalFormEquality.v` (5),
   `PCUICNormalStructuralComplete.v` (37), and for `cod_raise`,
   `prod_cod_chain_of` in `PCUICProductChains.v` (136 lines of the patch),
   with the cross kind case of `cod_raise` proved as in the scratch file.
   Two to three days.
3. `PCUICNormalInjectivity.v`: `dtca_Prod` through `lift_pair`; consumers in
   4 files for `dtca_Prod`, 12 for `deep_type_ctor_agree`. Then
   `PCUICChainCollapse.v` (534 changed lines in the patch): remove the kind
   machinery, add the mixed step. One week. Riskiest lemma on this side:
   `chain_collapse` with `lagree_conv`.
4. Keep from the patch: `PCUICDeepNormal.v`, `PCUICNormalCertificate.v`
   (`dn_whnf_up_prod`), `PCUICNormalSound.v` (226 lines; the cross kind
   lambda case comes back), `PCUICDeepNormalDeterminism.v`,
   `PCUICTowerNormal.v`, `PCUICErasedRaise.v`,
   `PCUICErasedFieldRetyping.v`. `PCUICErasureNormalDeterminism.v` returns
   to its committed proof (4 lines in the patch). Three to five days of
   repair.
5. Safechecker and template checker: the false statements listed in section
   C of this note (`leq_sort_kind`, `chain_sort_kind`,
   `direct_below_propositional`, `sort_family_join`, `leq_sort_family`) are
   independent of the rule. Not mapped. Weeks.

Smallest decisive compiled step: steps 1 and 2 up to
`PCUICProductChains.v` with `prod_cod_chain_of` in its original statement.
The chain part is already compiled in scratch from the rule as a hypothesis
(`cod_raise_out`), so the remaining uncertainty of that step is only the
typing metatheory cases. The first step that can actually fail is 3
(`chain_collapse` with the mixed injectivity case).

All sizes are estimates. Not done: no tracked source was changed, the rule
was not added to the specification, no proof of the metatheory was replayed.

## Outward rule, steps 1 and 2: compiled results (third session)

Sources are NOT committed (pcuic is red by design before step 3). The source
diff against this commit's parent is
`/home/rocq4lean/metalean-handoff-20261204/r188/prople/wip-outward.patch`
(30 files, includes `TO_REVIEW.md`; `git apply` on bd166da86). It starts from
`wip-stage2b.patch`, which still applied.

### The rule as compiled

In `pcuic/theories/PCUICCumulativitySpec.v`, after `conv_up_Prod`:

```
| conv_prod_up_out : forall na A Q sA sB s'',
    lift_typing typing Σ Γ (j_vass_s na A sA) ->
    typing Σ (Γ ,, vass na sA A) Q (tSort sB) ->
    Sort.is_propositional sB = true ->
    wf_sort Σ s'' ->
    Sort.is_propositional s'' = false ->
    leq_sort (global_ext_constraints Σ) sB s'' ->
    Σ ⨾ Γ ⊢ tProd na sA s'' A (tUp sB s'' Q)
        ≡ tUp sB (Sort.sort_of_product sA s'') (tProd na sA sB A Q)
        : tSort (Sort.sort_of_product sA s'')
```

### Compiled

`common`: `BUILD OK common (21 compiled)`. In `pcuic`, 171 of 197 objects are
rebuilt against the new specification; the last full run ends with
`FAILED pcuic (2 errors)`, the two files of the next subsection.

- Step 1, all compiled: both induction principles, `PCUICCumulSize`,
  `conv_boundary_prod_up_out` in `PCUICAnnotatedCumulTyping`, and one case in
  `PCUICRenameTyp`, `PCUICInstTyp`, `PCUICUnivSubstitutionTyp`,
  `PCUICContextConversionTyp`, `PCUICOnFreeVarsSpec`, `PCUICWeakeningEnvTyp`,
  `PCUICCompletion`, `PCUICBodyWeakeningEnv`, `PCUICSubstCongr`. The cases
  have the shape of the `conv_up_Prod` cases; nothing unexpected.
- Step 2, compiled: `PCUICNormalForms`, `PCUICNormalFormEquality` back to the
  committed text; `PCUICProductChains` with `cod_raise` and
  `prod_cod_chain_of` in their ORIGINAL statements (`cod_raise_same` for
  equal kinds, `cod_raise_out` for the cross kind case through the new rule,
  as in `CodRaiseOut.v`); `PCUICChainCollapse` without the kind flag
  (`lagree` is one inductive again, reading `lift_core`; `kind_rel`,
  `prod_kind_hyp`, `prod_kind_true`, `chain_product_kind` removed);
  `PCUICErasedRaise`, `PCUICTowerNormal`, `PCUICErasedFieldRetyping`,
  `PCUICDeepNormalDeterminism`, `PCUICNormalSoundVariance`,
  `PCUICComputationalNormalSound`.
- New, compiled, in `PCUICNormalSound`: `prod_lifted_mixed` and
  `prod_lifted_upper`. Soundness of the lift insensitive comparison of two
  products holds with NO kind hypothesis: when one codomain sort is
  propositional and the other is not, the propositional product changes its
  domain in `Prop` (`prod_domain_swap`), and its lift is the product of the
  lifted codomain by `conv_prod_up_out`. So `deep_type_el_prod_upper` and the
  lambda case of the comparison are proved for the committed `el_gen`.

### Not compiled, and why

1. `PCUICNormalStructuralComplete.v`.
   - `deep_type_whnf_up_core` ("the body of a weak head normal lift is a core
     form") is FALSE: `tUp sB s (tProd ...)` across kinds is weak head normal
     (`dn_whnf_up_prod`). This was already the case in stage 2, which did not
     reach the file.
   - `el_eqb_strict_at_sort` ("type forms equal up to lifts at equal sorts
     are strictly equal") is FALSE with the outward rule (hand argument).
     Pair: `n = nfProd r sA s'' a (nfUp sB s'' q)`, the normal form of
     `tProd na sA s'' A (tUp sB s'' Q)`, and
     `m = nfUp sB (sop sA s'') (nfProd r sA sB a q)`, the normal form of the
     stuck lift `tUp sB (sop sA s'') (tProd na sA sB A Q)`, both at the sort
     `sop sA s''`. `el_gen` accepts (root lift of `m` skipped, both codomain
     sorts relevant, the codomain walk skips `nfUp`), `normal_form_eqb n m`
     is `false`. These are the two sides of `conv_prod_up_out`: two distinct
     normal forms of convertible types at ONE sort. Before, lift placement
     was unique at a given sort; section 2 of the previous part ("two normal
     forms of one class, as for `conv_up_dom`") missed that this lemma
     asserts strict uniqueness. Users: `PCUICNormalStructuralComplete` l.827,
     `PCUICNormalComparisonSteps` l.1328, l.1359, `PCUICNormalComparisonInduction`
     l.3782, `PCUICErasureNormalDeterminism` l.1677, safechecker
     `PCUICSafeConversionView` l.1051.
   This needs a ruling, independent of step 3. Options: (a) the literal
   outward orientation in the certificates (a product whose codomain
   normalizes to a lift out of `Prop` is not normal and steps to the stuck
   lift; `dn_whnf_prod` gains a premise, 123 lines in 44 files); (b) the
   inward orientation for normal forms only (the stuck lift
   `tUp sB (sop sA s'') (Π A Q)` steps to `Π A (tUp sB s'' Q)` when the
   target has the shape `sop sA s''`, which is not a syntactic test on a
   sort, so probably not workable); (c) weaken every user of strict equality
   at equal sorts to `el_gen`. Option (a) restores uniqueness and makes
   `deep_type_whnf_up_core` the only residual change.
2. `PCUICComputationalNormalComparison.v`: `comp_deep_normal_whnf_lambda_inv`
   (l.1230) concludes `T = tProd ...`, false for a lambda normalized at a
   stuck lifted product (stage 2 residue). To do: restate like
   `deep_normal_whnf_lambda_inv` (`raises`, `nf_strip_up`), and port the head
   of `comp_whnf_lambda_comparison` (l.1281) from the lambda case of
   `PCUICNormalSound`. No obstruction seen; not blocked on step 3. The rest
   of the file is adapted (`prod_lifted_upper`; no `EXPERIMENT_kind` left in
   pcuic).
3. Downstream of 1 and 2, not reached: `PCUICArityRaise`, `PCUICRaiseJoin`,
   `PCUICNormalAppInjectivity`, `PCUICNormalValueInjectivity`,
   `PCUICNormalCaseComplete`, `PCUICNormalCongruenceComplete`,
   `PCUICNormalFixCongruenceComplete`, `PCUICNormalContextComplete`,
   `PCUICNormalReductionComplete`, `PCUICNormalComparisonSteps`,
   `PCUICNormalComparisonInduction`, `PCUICNormalComparisonEquivalence`,
   `PCUICNormalComplete`, `PCUICErasureNormalDeterminism`,
   `PCUICErasureMismatch`, `PCUICComputationalNormalCertification`,
   `PCUICConstructorObserver`, `PCUICFixArgumentRelevance`,
   `PCUICTemplateVarianceTests`. Known sites there: users of
   `deep_normal_whnf_lambda_inv` (`PCUICNormalComparisonSteps` l.1050, 1052,
   1209, 3298; `PCUICNormalComparisonInduction` l.2095, 2322, 2635) and
   `lagree` patterns (`PCUICArityRaise`, `PCUICRaiseJoin` l.122,
   `PCUICNormalComparisonInduction` l.1149, `PCUICNormalComplete` l.5142,
   `PCUICErasureNormalDeterminism` l.577).
4. Safechecker: not built. The patch still carries the stage 2 uses of
   `EXPERIMENT_kind` (undefined) in `TemplateConversionFoundations.v`,
   `TemplateDirectInductive.v`, `PCUICSafeConversionElChains.v`; they need
   real proofs.

### Step 3: what is blocked on the assumed statements

`DeepTypeCtorInjStatement` is REFUTED as stated by the new rule (hand, from
compiled parts): the two sides of `conv_prod_up_out` are weak head normal
(`dn_whnf_prod`, `dn_whnf_up_prod`), convertible at one sort, and no
constructor of `deep_type_ctor_agree` relates a `tProd` to a `tUp` of a
`tProd`. Hence every file taking `hInj` compiles under an inconsistent
hypothesis until `dtca_Prod` goes through `lift_pair`. The text of the
assumed statements was not edited. In `PCUICChainCollapse.v`, false as
stated though compiled from `hInj`:

- `prod_conv_agree` (l.462): a weak head normal form convertible to a weak
  head normal product is a product. False: the stuck lift. Needed: conclude
  that `lift_core P'` is a product, with the two chains, from the mixed case
  of `dtca_Prod`.
- `conv_whnf_not_prod` (l.479): must be stated on `lift_core`.
- `lagree_prod_step` (l.492): its premise converts the two lift cores at one
  sort; in the mixed case the cores `Π A Q : sB` and `Π A (tUp sB s'' Q)`
  live in different kinds, so the premise must become the chain data of the
  restated `dtca_Prod`.
- `lagree_conv` (l.514) and `chain_collapse` (l.716): statements fit as they
  are. `lagree_prod` asks chains on domains and instantiated codomains with
  no sort condition, and reads `lift_core` on both sides; in the mixed case
  the codomains `Q{a}` and `tUp sB s'' Q{a}` are related by a raise. They
  look provable once `dtca_Prod` gives, for a product against a product
  under root lifts, the domain chain and the codomain chain. No
  counterexample found. `lift_whnf` keeps its stage 2 proof (compiled): a
  cross kind lift on a product is stuck, and a product with a lifted `Prop`
  codomain has a non propositional sort, so it is never lifted across kinds.

### Read, compiled, hand

- Compiled: everything under "Compiled".
- Hand: the two refutations (`DeepTypeCtorInjStatement`,
  `el_eqb_strict_at_sort`), the falsity of `prod_conv_agree` and
  `conv_whnf_not_prod`, the assessment of `lagree_conv` / `chain_collapse`.

## Outward rule oriented in the certificates (fourth session)

Sources are NOT committed (pcuic is not green). The work in progress is
`/home/rocq4lean/metalean-handoff-20261204/r188/prople/wip-outward2.patch`
(diff against e2397fa78, it contains `wip-outward.patch` plus this session;
apply with `git apply` on a clean tree).

### Task 0: paper check (hand arguments, nothing here is compiled)

Orientation studied: a product `tProd na sA sB A B` with `sB` not
propositional whose codomain has head normal form `tUp s s'' Q` with `s`
propositional and `s''` not (`prop_lift`) is not a weak head normal form; its
head normal form is `tUp s (sop sA sB) (tProd na sA s A Q)`, which is weak
head normal by `dn_whnf_up_prod`.

(i) Uniqueness of normal forms at a sort (`el_eqb_strict_at_sort`): true
again, by hand. The only failure of the last session was a top level
`nfUp (nfProd ..)` against `nfProd ..`. Under the orientation a weak head
normal product has a codomain whose head normal form is not a lift out of a
propositional sort, so its normal form is never related by `el_gen` to the
normal form of a lifted propositional product. The proof needs one new
lemma: for head normal `B`, `B'` with normal forms `n` at a propositional
sort and `m` at a non propositional sort, `el_gen s n s' m = true` implies
`prop_lift B' = true`. The `nfIndV` case uses that being propositional is
stable under universe instantiation of `ind_sort` (`nf_up` erases the lift on
`nfIndV`, so the argument must be at the level of terms, not of normal forms).

(ii) `DeepTypeCtorInjStatement` AS STATED: consistent, no mixed case, by
hand. Product against product goes through `dtca_Prod`; lifted propositional
product against lifted propositional product through `dtca_Up`; the mixed
case does not arise because a product convertible to `tUp s S (Π A Q)` has a
codomain convertible to `tUp s sB Q`, whose head normal form is then a lift
out of a propositional sort (a non lift whnf type former is not convertible
to such a lift: a sort is never in `Prop`, an inductive keeps its kind,
neutral against lift and kind preserving lift against kind changing lift are
already excluded by the statement before this change), so the product is not
weak head normal. No counterexample found. The text of
`DeepTypeCtorInjStatement`, `deep_type_ctor_agree` and `DeepNormalizationIn`
is untouched.
Remark: `conv_prod_up_out` identifies products with different codomain sorts
(`Π (A : Type 1). tUp Prop Type0 Q` and `Π (A : Type 1). tUp Prop Type1 Q`
are both convertible to `tUp Prop Type1 (Π A Q)`); under the orientation
neither is weak head normal, so this does not contradict `dtca_Prod`.

(iii) `deep_type_whnf_up_core`: to restate as "the body is a core form, or it
is `nfProd` and the two sorts differ in kind". `prod_conv_agree` and
`conv_whnf_not_prod`: true again as stated, but for WEAK HEAD NORMAL
products; their use sites that feed an arbitrary product must first head
normalise it (a typed product is weak head normal, or has a lifted
propositional product as head normal form).

(iv) Yes, whnf of a product now depends on head normalising the codomain
(along the spine of products only, not deep), and this breaks things:

1. The outward move cannot be an `nj_step`. `value_former (tProd ..) = true`
   and `step_not_value_former` (a value does not step) are used about 350
   times (90 in `PCUICDeepNormalDeterminism`, 102 in `PCUICNormalComplete`, 52
   in `PCUICSafeConversionView`). Worse, `erase_step` (`PCUICErasureSimulation`)
   states that a step is erased to an equality or to ONE erased head step;
   the outward step erases `Π A B` to `Π |A| |Q|`, which differs from
   `Π |A| |B|` by a reduction under the binder. So as a step the rule is a
   counterexample to `erase_step_property`.
   Decision taken: `nj_step` is unchanged, products never step, and the move
   is a second constructor `dn_red_type_out` of the type head reduction
   judgment `nj_red_type`. Consequence: a typed product may be neither weak
   head normal nor reducible, and the head normal form of a type is no longer
   on its `whred` path (it is only convertible to it).
2. About 60 sites in pcuic and 70 in safechecker build `dn_whnf_prod` for an
   arbitrary product to feed `hInj` / `chain_lagree`. Each needs the
   codomain head normalised first (`hNorm`, typing, subject reduction);
   `PCUICNormalInjectivity` l.668/723/736 sit before `PCUICNormalSound`.
3. OPEN DESIGN PROBLEM, found while compiling: the term rules are driven by
   the head normal form of the TYPE. `dn_normal_fun` normalises a term at a
   type that IS a product, and the driver rules pass `nj_red_type A A'`. With
   the orientation, `λ x. t : Π (x : A). tUp Prop Type Q` has type head normal
   form `tUp Prop S (Π A Q)`, at which no rule normalises a lambda: as it
   stands `DeepNormalizationIn` is not derivable for such terms. Same for
   `dn_neutral_red` (premise `nj_red_type`): the type of an applied head
   `f : Π A. tUp Prop Type Q` is rewritten to the lifted product and
   `dn_neutral_app` no longer sees a product; `neutral_types_related`
   (common `whred` reduct of the two inferred types) is false across
   `dn_red_type_out`. A decision is needed, one of:
   (a) term rules read the type through `nj_red` to a product (before the
       outward move) and only type normal forms use the move; then the type
       index of `dn_normal_fun` (`nfProd`) is not the normal form of the type
       (`nfUp (nfProd)`), and consumers matching on it change;
   (b) a new rule eta expands at `tUp s S (tProd na sA s A Q)` (cross kind),
       as at `Π A. tUp s S Q` (codomain sort `S`, since `sop sA S = S`; the
       original `sB` is not recoverable from `S`);
   (c) terms at a type lifted out of `Prop` are compared irrelevantly.
4. Termination: the new premises are sub derivations under the binder, so
   every induction on certificates stays structural; iterated products float
   the lift one binder per nested `dn_red_type_out`. Checker side: whnf of a
   product must head normalise the codomain, so the fuel/termination
   argument of the whnf function gains a recursive call under a binder.

### Compiled this session (with the patch)

Exact constructor texts, old and new, are in `TO_REVIEW.md` inside the patch
(section "Outward rule oriented in the certificates"): `prop_lift`,
`dn_whnf_prod` (three premises), `dn_whnf_prod_prop`, `dn_whnf_up_prod` (one
more premise), `dn_red_type_out`, in both twins.

- `PCUICNormalSyntax`, `PCUICDeepNormal`, `PCUICNormalCertificate`: compile.
- `PCUICDeepNormalDeterminism`: compiles up to l.2954, inside the main
  induction. Compiled before that point: `whnf_prod_inv`,
  `type_whnf_up_product_unique`, `type_product_unique` (with the new
  hypothesis `RedTypeUnique`), and in `normal_derivation_determinism_strong`
  the cases `dn_whnf_prod`, `dn_whnf_prod_prop`, `dn_red_type`,
  `dn_red_type_out` (unicity of the type head normal form across the two
  constructors, compiled) and `dn_type_neutral`. The induction now proves
  `determinism_property j × whnf_prod_property j`; the second component of
  the `nj_red_type` clause of `determinism_property` became `unit`.
- Red at l.2954: neutral case `tRel`, sub case `dn_neutral_red`
  (`depelim hm2` has two cases; the second needs
  `neutral_types_related_red_r` across `dn_red_type_out`, which is point 3
  above and is false as stated).
- Not reached: everything after `PCUICDeepNormalDeterminism`. The second
  determinism induction (`PCUICNormalComplete.v` l.3663, certified twin)
  needs the same treatment.

### Handoff

1. Decide point 3 (a/b/c). Until then `PCUICDeepNormalDeterminism` cannot be
   closed: the neutral rules need either `dn_neutral_red` restricted to
   `nj_red` + `nj_whnf` (the old `dn_red_type` content) or a restated
   `neutral_types_related`.
2. Then resume at `PCUICDeepNormalDeterminism.v` l.2954 and go on in build
   order; `dn_whnf_prod` sites as in point 2.
3. Safechecker untouched this session: the undefined `EXPERIMENT_kind` uses of
   `wip-outward.patch` are still in the patch.

## Option (a) implemented, and a blocking finding on `DeepNormalizationIn` (fifth session)

Work in progress saved as
`/home/rocq4lean/metalean-handoff-20261204/r188/prople/wip-outward3.patch`
(`git diff e2397fa78`, supersedes `wip-outward2.patch`). The tree is
restored; nothing but this section is committed. pcuic is NOT green.

### Option (a): verdict

Decision taken: term-directed rules read the type through plain head
reduction (`nj_red`) to a type former; only type normal forms use
`dn_red_type_out`.

Paper check, no counterexample found.

- A lambda at `Π A (tUp Prop S Q)` is eta expanded at that plain product and
  gets `nfLambda r sA S nA (nfUp nQ) nb`; read at the lifted product
  `tUp Prop S' (Π A Q)` (through `dn_normal_at_up` then `dn_normal_fun`) it
  gets `nfLambda r sA Prop nA nQ nb'`. `normal_form_eqb` on `nfLambda` compares
  sorts by relevance and domain and codomain by `el_gen`, which skips `nfUp`,
  and the two bodies are both normalised at `Q` (`type_Lower`), so the erased
  forms agree.
- Term determinism (same term, same type) holds by construction and is
  machine checked in the plain twin (below).
- The session four claim "no rule normalises a lambda at the out form" was
  inexact: `dn_normal_at_up` does. Option (a) is still the right choice,
  since that path produces eta nodes with an annotation `Π A Q` that the
  strict comparison of `dn_neutral_app` does not expect.

Rules changed, in both twins (old and new text in TO_REVIEW.md):

1. `dn_normal_red`: two more premises `nj_red Γ A A'` and `nj_whnf Γ A'`
   (the out result is excluded here).
2. New `dn_normal_red_prod`: `nj_red Γ T (tProd ..)`, `nj_type Γ T nT S`,
   `nj_red_term` and `nj_normal_whnf` at the product, conclusion
   `nj_normal Γ t n T nT S` (certified twin: typing and conversion premises).
3. `dn_neutral_red`: premise `nj_red Γ A A'` instead of `nj_red_type`.
4. `dn_neutral_app`: `nj_type_whnf` instead of `nj_type` for the head type.
5. `dn_spine_cons`: `nj_red Γ T (tProd ..)` instead of `nj_red_type`.

What compiled with the patch (single file builds, in build order):
PCUICNormalSyntax, PCUICDeepNormal, PCUICNormalDerivationTests,
PCUICDeepNormalDeterminism (the whole of
`normal_derivation_determinism_strong`, so determinism of terms and types
holds for the plain twin with the oriented rule and option (a)),
PCUICNormalCertificate, PCUICNormalCertificateRename, PCUICNormalInjectivity,
PCUICProductSortAgreement, PCUICNormalSound. First red file:
PCUICChainCollapse.v, `lift_whnf`, at `refine (dn_whnf_prod _ ..)` for the
product `tProd na sA s' A (tUp sB s' B)` (l.703 of the patched file).
Everything after it in build order is unbuilt.

### BLOCKING: the conditional `dn_whnf_prod` makes `DeepNormalizationIn` false

This comes from the orientation of the fourth session, not from option (a).

Take any typed product `P = Π (x : A), B` with codomain sort `sB` not
propositional and codomain head normal form a lift out of `Prop`, for
instance `B = tUp Prop (Type u) (tRel k)` with `tRel k : Prop` in the
context (weak head normal by `dn_whnf_up_ne`, `prop_lift B = true`).

1. `P` is not weak head normal: `whnf_prod_inv` gives a head reduct `B'` of
   the codomain with `prop_lift B' = false`, and that reduct is unique
   (determinism of `nj_red_type`), so `B' = B`, contradiction.
2. `P` has no step (`step_not_value_former`).
3. `P : tSort S` is also a TERM. The only rules that conclude `nj_normal`
   for it are `dn_normal_red` (its `nj_red_term` premise, `dn_red_term`,
   asks `nj_red Γ P t'` and `nj_whnf Γ t'`, so `t' = P` and `whnf P`),
   `dn_normal_red_prod` (the type `tSort S` would reduce to a product) and
   `dn_normal_proof` (the type `tSort S` would live in `SProp`).
   Machine checked in the patch: `prod_term_normal_whnf` in
   PCUICChainCollapse.v, `deep_normal Σ Γ (tProd ..) n (tSort S) nS s' ->
   whnf Σ Γ (tProd ..)` (certified twin).

So `deep_type_normalization_in` has no value at `(Γ, P, tSort S)`:
`DeepNormalizationIn Σ` is unsatisfiable in every `Σ`, and every theorem
taking `hNorm` is vacuous. Steps 1 and 2 are hand arguments on top of
compiled lemmas of the plain twin; the transfer of `whnf_prod_inv` and of
`nj_red_type` determinism to the certified twin is not machine checked.

The two protected statements pull in opposite directions:

- conditional `dn_whnf_prod` (session four): `DeepTypeCtorInjStatement` is
  consistent, `DeepNormalizationIn` is false;
- unconditional `dn_whnf_prod`, out move only in `nj_red_type`:
  `DeepNormalizationIn` is fine, but `Π A (tUp Prop S Q)` and
  `tUp Prop S' (Π A Q)` are two convertible `whnf` types with no case in
  `deep_type_ctor_agree`, so `DeepTypeCtorInjStatement` is false.

Alternatives, a decision is needed before going on:

(A) Keep the conditional `nj_whnf`, and let the TERM driver stop on
    products: a second constructor of `nj_red_term` (or a premise
    "`nj_whnf t'` or `t'` is a product") so that `dn_normal_prod` applies to
    any product reached by `nj_red`. No protected text changes. Cost:
    `deep_red_term_whnf` becomes false, every inversion of `deep_red_term`
    that reads `whnf t'` gets a product case, and the term form of such a
    product is `nfProd` while its type form is `nfUp (nfProd)`; the bridge
    `sort_typed_normal_is_type` (term form of a type equals its type form)
    must then be restated modulo `el_gen`.
(B) Make the out move a real step `nj_step (Π A B) (tUp s S (Π A Q))`.
    Then products with a lifted codomain reduce, both statements hold as
    written. Cost: the step depends on the head normal form of the codomain
    (a `nj_red_type` premise inside `nj_step`), `step_not_value_former` is
    false, and reduction no longer commutes with erasure in the obvious way
    (the fourth session rejected this for these reasons).
(C) Change a protected text: add a `tUp`/`tProd` case to
    `deep_type_ctor_agree`, or state `DeepTypeCtorInjStatement` on type head
    normal forms (`deep_red_type` results) instead of `whnf`.

Independent of that choice, a second cost of the conditional rule showed up:
in the certified twin, `whnf` of a product needs a typed head reduction of
its codomain, so lemmas about arbitrary products
(`type_ctor_inj_product_injective`, `type_ctor_inj_prod_not_ind`,
`type_ctor_inj_ind_not_prod`) now take `whnf` hypotheses, and `lift_whnf`
(ChainCollapse) needs a reduction level lemma "a same kind lift of a weak
head normal type head reduces to a weak head normal type that is not a prop
lift" (induction on the `nj_whnf` derivation, cases as in `lift_whnf`),
because the product `Π A (tUp sB s' B)` it returns must come with a head
reduction of `tUp sB s' B`, not only a conversion.

### Handoff

1. Decide (A), (B) or (C).
2. `git apply wip-outward3.patch`. The .vo files on disk match the patched
   sources up to PCUICNormalSound; PCUICChainCollapse.vo and later are
   stale or missing.
3. Resume at PCUICChainCollapse.v `lift_whnf` (l.703 and the kind changing
   branch just above, already repaired), then `chain_lagree` users at about
   l.756, 866, 875, 887, then the list of point 2 of the previous section.
4. Safechecker untouched: the undefined `EXPERIMENT_kind` uses are still in
   the patch.

## Alternative (A), step 0: paper check FAILS on point (2) (sixth session)

Decision received: alternative (A), keep the conditional `nj_whnf` and give
`nj_red_term` a second way to stop, on ANY product, without `nj_whnf`.
Step 0 was done before any edit. It fails, so nothing was implemented: the
sources are untouched, `wip-outward3.patch` is still the current work in
progress (apply it with
`git apply --exclude=pcuic/PROP_LE_TYPE_EXPLORATION.md`, the note hunk no
longer applies since the fifth section is committed). Nothing was built this
session; everything below is a hand argument read off the patched sources.

Notation: `sA` any sort, `p` a propositional sort (`Prop`), `S` a non
propositional sort with `p <= S`, `S1 = sort_of_product sA S`,
`Γ ⊢ A : sA`, `Γ, a : A ⊢ Q : p`, with `Q` weak head neutral (a variable).

    t = tProd na sA S A (tUp p S Q)          (not whnf, no step)
    u = tUp p S1 (tProd na sA p A Q)         (whnf by dn_whnf_up_prod)

`conv_prod_up_out` is exactly `Γ ⊢ t ≡ u : tSort S1`.

### (1) Determinism of term normal forms: holds

`nj_red Γ t0 t'` with `nj_whnf t'` and `nj_red Γ t0 (tProd ..)` are two
reducts on one deterministic `nj_step` path; a whnf does not step and a
product does not step (`step_not_value_former`), so the two ends are equal.
The result of `nj_red_term` stays unique. At a product term the rule that
concludes `nj_normal_whnf` is selected by the shape of the type as before
(`dn_normal_prod` at a sort, `dn_normal_at_up` at a stuck lift;
`dn_normal_fun` and `dn_normal_neutral` ask `nj_whnf` or `nj_whne` of the
term and none of their uses relied on the `nj_whnf` premise of
`dn_red_term`).

### (3) Satisfiability of `DeepNormalizationIn` on the example: holds

For `t : tSort S1` as a term, with (A):
`dn_normal_red` with the type `tSort S1` (`dn_red_type`, `dn_red_refl`,
`dn_whnf_sort`), the new product stop `nj_red_term Γ t t (tSort S1) U`
from `dn_red_refl`, then `dn_normal_prod` with `nj_type Γ A nA sA` and
`nj_type (Γ, a : A) (tUp p S Q) (nfUp p S nQ) S` (`dn_type_red` by
`dn_red_type` on the whnf `tUp p S Q` (`dn_whnf_up_ne`), `dn_type_up`,
`dn_type_neutral` for `Q`). Term form:

    n = nfProd r sA S nA (nfUp p S nQ)

As a type (unchanged by (A)): `dn_type_red` with `dn_red_type_out` to `u`,
then `dn_type_up` and `dn_type_prod`:

    nT = nfUp p S1 (nfProd r sA p nA nQ)

### (4) Consistency of `DeepTypeCtorInjStatement`: unchanged

The statement only mentions `whnf`, i.e. `nj_whnf`, which (A) does not
touch. The fourth session argument stands as it was.

### (2) `erasure_property` for a product as a term: FALSE under (A)

Counterexample: `t` and `u` above, in the same context, both at `tSort S1`.

- `ea t = ea u`: `erase_annotations (tUp _ _ X) = erase_annotations X` and a
  product is erased to `tProd na er_sort er_sort |A| |B|`, so both are
  `tProd na er_sort er_sort |A| |Q|`.
- The other hypotheses of the `nj_normal` clause hold: same context, both
  typed at `tSort S1`, the chain between the two types is reflexivity.
- `nj_normal Γ t n (tSort S1)` with `n = nfProd r sA S nA (nfUp p S nQ)`
  (derivation of point (3)).
- `nj_normal Γ u m (tSort S1)`: `dn_normal_red`, `dn_red_term` (`u` is whnf
  by `dn_whnf_up_prod` and `dn_whnf_prod_prop`), `dn_normal_up`, with
  `m = nf_up p S1 (nfProd r sA p nA nQ) = nfUp p S1 (nfProd r sA p nA nQ)`.
- Conclusion asked: `normal_form_eqb Σ n m = true`. But `normal_form_eqb`
  has no case for `nfProd` against `nfUp` (it falls in `| _, _ => false`).

So the `nj_normal` clause of `erasure_property`
(PCUICErasureNormalDeterminism.v l.398) is false under (A). This is not a
matter of how that one property is phrased: `t ≡ u` is a conversion rule and
the two terms get normal forms that the comparison of the checker rejects,
so completeness of the term comparison fails whenever such a pair occurs
where terms are compared strictly (arguments of an inductive, of a
constructor, of an application: `nfCons` compares with `normal_form_eqb`).
It is the failure of the third session ("top level `nfUp (nfProd ..)`
against `nfProd ..`") moved from types to terms of a sort. Restating
`sort_typed_normal_is_type` modulo `el_gen`, as planned, does not repair it;
one would have to make `normal_form_eqb` itself compare `nfProd` and `nfUp`
nodes up to lift placement, which its comment on `nfProd` forbids (term
level products must sit at one sort for soundness).

### Second gap, independent of (A): a neutral whose type is a lifted product

Context `x : tUp p S1 (tProd na sA p A Q), y : A`. The term
`tApp na sA p A Q x y` is typed (`type_Lower` then application) and is weak
head neutral (`dn_whne_app`). Its only neutral rule, `dn_neutral_app`, asks
`nj_neutral Γ x nf (tProd ..) _`. The types at which `x` is neutral are
`tUp p S1 (tProd ..)` (`dn_neutral_rel`) and its `nj_red` reducts
(`dn_neutral_red`), and that lift does not step (`dn_up_prod` asks for a
kind preserving lift, `dn_step_up` for a step of the product).
`dn_neutral_lower` is stated for `tUp s s' (tInd ..)` only. So this term has
no certificate and `DeepNormalizationIn` fails on it as soon as kind
changing lifts are stuck on products (`dn_whnf_up_prod`). Repair, not done:
extend `dn_neutral_lower` to a stuck lift of a product, with the premises of
`type_Lower` in the certified twin; the determinism of inferred neutral
types (`neutral_types_related`) then needs a lowering case.

### What the alternatives cost, seen from here

(A') Variant of (A) that passes the counterexample: the second constructor
    of `nj_red_term` is the out move itself, the mirror of
    `dn_red_type_out`:
    `nj_red Γ t0 (tProd na sA sB A B)`, `sB` not propositional,
    `nj_red_type (Γ, a : A) B (tUp s s'' Q) sB`, `prop_lift` true, give
    `nj_red_term Γ t0 (tUp s (sop sA sB) (tProd na sA s A Q)) T U`.
    Then the head reduct of a term is still whnf (`deep_red_term_whnf` stays
    true, by the proof of `deep_red_type_whnf`), the term form of `t` is the
    `dn_normal_up` form `nfUp p S1 (nfProd ..)`, equal to its type form and
    to the form of `u`, and `sort_typed_normal_is_type` keeps its statement
    (one more case, sent to `dn_red_type_out`). No protected text changes.
    Costs: the head reduct of a term is no longer on its `whred` path
    (inversions of `deep_red_term` that read a reduction get a case that is
    only a conversion, by `conv_prod_up_out`); the `nj_red_term` clause of
    `erasure_property` (`ea t' = ea u'`) must compare `|B|` with `|Q|`
    where `B` only head reduces to `tUp s s'' Q`. That last point is ALSO
    open for the `nj_red_type` clause with `dn_red_type_out` as it stands in
    the patch (PCUICErasureNormalDeterminism was never reached): if one side
    is a whnf product `Π A B1` and the other is moved out from `Π A B2`
    with `|B1| = |B2|`, the clause asks `|B1| = |Q|`, which is syntactic
    equality of erasures across a head reduction under the binder. It holds
    when `B2` is already the lift; in general it needs the clause restated
    (equal erased head normal forms of the codomains) or an argument that
    typed terms of equal erasure head reduce alike under the binder. Not
    checked.
(B) Out move as an `nj_step`: both protected statements hold as written and
    terms and types agree for free, but `step_not_value_former` is false
    (about 350 uses, fourth session count) and the step depends on a
    `nj_red_type` premise under the binder; `erase_step_property` is false
    as stated (the step erases to a reduction under a binder).
(C) Change a protected text: unconditional `dn_whnf_prod`, plus a
    `tProd`/`tUp` case in `deep_type_ctor_agree` (or the statement on
    `deep_red_type` results). This removes the conditional rule and all its
    costs (about 130 `dn_whnf_prod` sites, `lift_whnf`), but the term
    problem above remains in the same form (a whnf product term and a whnf
    lifted product term that are convertible with different forms), so (C)
    still needs the out move in `nj_red_term` or a looser `normal_form_eqb`.

### Handoff

1. Decide between (A'), (B), (C); (A) as specified is refuted by the pair
   `t`, `u` above.
2. Whatever is chosen, extend `dn_neutral_lower` to lifted products.
3. Before more repair work on the oriented design, settle on paper the
   erasure clause of `nj_red_type` across `dn_red_type_out` (end of (A')).
4. Then resume as in the fifth section handoff (PCUICChainCollapse.v
   `lift_whnf`, l.703 of the patched file).

## Paper round: the erasure clause across the out move, (A'), lowering, and an assessment (seventh session)

Read only round. The patch was applied to read and the tree restored; no
source edit, no build. EVERYTHING in this section is a hand argument read
off the patched sources, nothing is compiled. Notation of the previous
section: `p` propositional, `S` not, `q : p` a variable (weak head neutral),
`A0 : sA`, `S1 = sort_of_product sA S`, and
`I0 = tLambda X (tSort p) .. (tRel 0)` the identity on `tSort p`, so that
`R = tApp .. I0 q : p` is a beta redex with reduct `q`.

### 1. The `nj_red_type` clause of `erasure_property`: FALSE across `dn_red_type_out`

Text in the tree (PCUICErasureNormalDeterminism.v l.408, unchanged by the
patch):

    | nj_red_type Γ A A' s => forall Γ' B B' s' s0 s0',
        erasure_move Γ Γ' -> ea A = ea B ->
        Σ ⨾ Γ ⊢ A : tSort s0 -> Σ ⨾ Γ' ⊢ B : tSort s0' ->
        normal_derivation Σ (nj_red_type Γ' B B' s') -> ea A' = ea B'

with `erasure_move Γ Γ' = normal_ctx_move Σ Γ' Γ × (erase_bodies Γ =
erase_bodies Γ')`, and `ea (tUp _ _ X) = ea X`, `ea (tProd na _ _ A B) =
tProd na er_sort er_sort (ea A) (ea B)`.

Counterexample, `Γ' = Γ = (q : tSort p)`, any `A0`:

    A = tProd na sA p A0 R                 : tSort (sop sA p)
    B = tProd na sA S A0 (tUp p S R)       : tSort S1

- `ea A = ea B = Π |A0|. |R|` (the lift is erased).
- `A` is whnf by `dn_whnf_prod_prop` (codomain sort propositional, no
  premise on the codomain), so `A' = A` by `dn_red_type`, and
  `ea A' = Π |A0|. |R|`, where `|R|` is an erased beta redex.
- `B`: its codomain head reduces `tUp p S R -> tUp p S q` (`dn_step_up` over
  `dn_beta`), whnf by `dn_whnf_up_ne`, `prop_lift` true, so by
  `dn_red_type_out` `B' = tUp p S1 (tProd na sA p A0 q)` and
  `ea B' = Π |A0|. |q|`.
- `|R| <> |q|`. The clause fails.

The cause is structural, not the choice of example: the out move makes the
head normal form of a type contain a codomain that was head reduced under
the binder, while the clause compares erased head reducts syntactically, and
the other side keeps its codomain unreduced. Variants:

- Whnf product against moved product, `|B1| = |B2|`: fails as soon as the
  codomain that is moved takes an erasure visible step before reaching the
  lift (the example; delta or beta alike), or when the whnf side has a
  redex (the example again, `B1 = R`). It holds only when both codomains
  are already head normal up to erasure invisible steps.
- Both moved out: holds. Both codomains are reduced to `tUp _ _ Q1`,
  `tUp _ _ Q2`, and the induction hypothesis of the premise
  `nj_red_type (Γ ,, vass na sA A) B (tUp s s'' Q) sB` of `dn_red_type_out`
  gives `|Q1| = |Q2|`; the domains agree by `kept_red` on
  `nj_red Γ T (tProd ..)` as in the old proof (`red_whnf_erasure`).
- Nested: `A = Π A0. Π A1. tUp p S R` against `B = Π A0. Π A1. R` (all
  codomain sorts of `B` propositional, `B` whnf). `A` is moved twice, to
  `tUp p _ (Π A0. Π A1. q)`. The erasures differ two binders deep, so any
  repair must be recursive along the codomain spine.

Restated text (not implemented). Erasures are compared up to erased head
reduction along product codomains:

    Inductive ejoin (Δ : context) : term -> term -> Type :=
    | ej_base e1 e2 e :
        erased_red Σ Δ e1 e -> erased_red Σ Δ e2 e -> ejoin Δ e1 e2
    | ej_prod e1 e2 na d c1 c2 :
        erased_red Σ Δ e1 (tProd na er_sort er_sort d c1) ->
        erased_red Σ Δ e2 (tProd na er_sort er_sort d c2) ->
        ejoin (Δ ,, vass na er_sort d) c1 c2 -> ejoin Δ e1 e2.

(`erased_red` the reflexive transitive closure of `erased_step`.) In the
clauses `nj_red_type`, `nj_type`, `nj_type_whnf` the hypothesis
`ea A = ea B` becomes `ejoin (erase_context Γ') (ea A) (ea B)`, and the
conclusion of `nj_red_type` becomes `ejoin (erase_context Γ') (ea A')
(ea B')`. The hypothesis must be weakened too, not only the conclusion: in
the product case of `nj_type_whnf` the induction hypothesis of the codomain
is applied to `B1` against `Q2`, whose erasures are only joinable. Equal
erasures give `ej_base` with two empty reductions, so every external
consumer that supplies `ea A = ea B` keeps working through a corollary.

Proof sketch of the restated `nj_red_type` clause, by the same induction on
derivations: (i) for the plain reducts `P1`, `P2` (`nj_red`), `ea A`
erased reduces to `ea P1` by the `kept_red` hypothesis of `nj_red` and the
simulation `erase_step`, same on the other side, and `ejoin` is transported
along these reductions if erased head reduction is deterministic and the
erasure of a plain reduct is erased normal; (ii) for a side that is moved
out, `|B|` erased reduces to `|tUp s s'' Q| = |Q|` by (i) applied to the
codomain, which is `ej_prod`; nested moves use the induction hypothesis of
the `nj_red_type` premise of `dn_red_type_out`. NOT checked: that
`erased_step` is deterministic on these erasures, and that `stuck_at` (a
typed statement about terms of that erasure) gives what "erased normal"
means in (i). The second point is where I expect trouble.

Consumers (grep on the patched tree):
- PCUICErasureNormalDeterminism.v, 5400 lines: 17 hypotheses of the form
  `ea _ = ea _` in clause and lemma statements, 72 mentions of
  `erasure_property` at the type, term and reduct clauses, 73 lemmas named
  `*_erasure`; directly `red_type_erasure`, `red_term_erasure`,
  `red_whnf_erasure`, `type_red_erasure` (l.2817, feeds the conclusion of the
  reduct clause to the `nj_type_whnf` clause, and calls `dn_red_type` on a
  peeled type), and every `nj_type_whnf` case.
- Outside: `erasure_normal_determinism` is used 0 times elsewhere in pcuic,
  5 times in safechecker (UntypedMovableCompleteness 2,
  PCUICCertifiedNormalComputation 1, TemplateConversionSplitMovable 1,
  TemplateConversionSplitTypes 1). Which clauses they read was not checked.

### 2. (A'): the second constructor of `nj_red_term` is the out move

Rule: `nj_red Γ t0 (tProd na sA sB A B)`, `is_propositional sB = false`,
`nj_red_type (Γ ,, vass na sA A) B (tUp s s'' Q) sB`,
`prop_lift (tUp s s'' Q) = true` give
`nj_red_term Γ t0 (tUp s (sop sA sB) (tProd na sA s A Q)) T U`.
Pair of the previous section: `t = Π A0. tUp p S q`,
`u = tUp p S1 (Π A0. q)`.

- (1) Determinism: holds. The two constructors are exclusive: if the
  product reduct is whnf (`dn_whnf_prod`) the head reduct of its codomain is
  not a `prop_lift`, and that reduct is unique (determinism of
  `nj_red_type`, compiled in the plain twin); `Q` is then unique.
- (2) `nj_normal` clause on `t`/`u`: holds. `t` head reduces to `u`
  literally, so both get `nfUp p S1 (nfProd r sA p nA nq)` by
  `dn_normal_up`. As arguments (`nfCons`, `nj_args`, `dn_neutral_app`): the
  two arguments are normalised by `nj_normal` at `tSort S1` and get that same
  form, `normal_form_eqb` on `nfUp`/`nfUp` then `nfProd`/`nfProd` is true.
  (Under literal (A) it was `nfProd` against `nfUp`, false.) Not examined:
  arguments of a variance block (`el_args`, `nfIndV`).
- (2') `nj_red_term` clause (`ea t' = ea u'`): FALSE as stated, same
  cause as point 1. `t1 = Π A0. tUp p S R` and `u1 = tUp p S1 (Π A0. R)`,
  both at the relevant type `tSort S1`, equal erasure; `t1' = tUp p S1
  (Π A0. q)`, `u1' = u1` (whnf by `dn_whnf_up_prod` and `dn_whnf_prod_prop`),
  and `Π |A0|. |q| <> Π |A0|. |R|`. It needs the conclusion `ejoin`, and
  then the `nj_normal_whnf` clause needs the hypothesis `ejoin` (used only
  when both subjects erase to products; elsewhere `ejoin` of two stuck
  erasures is equality). With that, the forms of `t1` and `u1` agree:
  both `nfUp p S1 (nfProd r sA p nA nq)`, since the type form of `R` is the
  form of `q`.
- (3) `DeepNormalizationIn` on `t`: holds. `dn_normal_red` at `tSort S1`,
  the new constructor from `dn_red_refl` and the codomain reduct, then
  `dn_normal_up` (`nj_whnf` by `dn_whnf_up_prod` over `dn_whnf_prod_prop`,
  `nj_type_whnf Γ (Π A0. q) _ p` by `dn_type_prod`). Certified twin: the
  typing of the reduct is `type_Up` and its conversion to `t` is
  `conv_prod_up_out`, not subject reduction.
- (4) `DeepTypeCtorInjStatement`: unchanged, `nj_whnf` is not touched.
- `deep_red_term_whnf` stays true; `sort_typed_normal_is_type` keeps its
  text with one more case (to `dn_red_type_out`).

So (A') passes the checks that refuted (A), at the price of restating the
reduct clauses of `erasure_property` (point 1), which the oriented design
needs anyway for `nj_red_type`.

One lemma is assumed by every design here and is not checked: for the strict
term comparison, a product `Π A0. B1` whose codomain reduct is a
`prop_lift` and a product `Π A0. B2` at the same sort whose codomain reduct
is not, cannot have equal erasure in moved contexts. On the type side this
is lemma (i) of the fourth session (through `el_gen`); on the erasure side
it needs "the kind of the sort of a head normal type is determined by its
erasure across `erasure_move`".

### 3. `dn_neutral_lower` for lifted products

Needed in every design: also the eta expansion of a variable
`x : tUp p S1 (Π A0. Q)` (`dn_normal_at_up` then `dn_normal_fun`) has body
`x a`, whose `dn_neutral_app` asks `x` neutral at a product.

Plain twin (PCUICDeepNormal.v):

    | dn_neutral_lower_prod Γ t n s s' na sA sB A B :
        Sort.is_propositional s <> Sort.is_propositional s' ->
        normal_derivation
          (nj_neutral Γ t n (tUp s s' (tProd na sA sB A B)) s') ->
        normal_derivation (nj_neutral Γ t n (tProd na sA sB A B) s)

Certified twin (PCUICNormalCertificate.v), with the premises of
`type_Lower` as `dn_neutral_lower` has them:

    | dn_neutral_lower_prod Γ t n s s' na sA sB A B :
        Sort.is_propositional s <> Sort.is_propositional s' ->
        certified_derivation
          (nj_neutral Γ t n (tUp s s' (tProd na sA sB A B)) s') ->
        typing Σ Γ (tProd na sA sB A B) (tSort s) ->
        wf_sort Σ s' ->
        leq_sort (global_ext_constraints Σ) s s' ->
        certified_derivation (nj_neutral Γ t n (tProd na sA sB A B) s)

The kind premise is necessary for determinism: a kind preserving lift of a
product steps (`dn_up_prod`) to `Π A. tUp sB s' B`, which `dn_neutral_red`
already reaches; lowering it as well would give the two unrelated readings
`Π A. B` and `Π A. tUp sB s' B`.

Effect on `neutral_types_related` (PCUICDeepNormalDeterminism.v l.1828,
`whred` reducts equal up to `strip_ind_up`):
- `strip_ind_up` also strips `tUp s s' (tProd ..)` when the kinds of `s`
  and `s'` differ (computable; 28 mentions in 2 pcuic files, 14 in 2
  safechecker files).
- New `red_from_up_prod`: a kind changing lift of a product has no reduct
  but itself (`dn_up_refl` excluded since equal sorts have one kind,
  `dn_up_prod` by the kind premise, `dn_step_up` since a product does not
  step). Then `strip_ind_up_cases`, `strip_ind_up_red`,
  `neutral_types_related_lower_l/_r` get the product case by the proofs of
  the inductive case.
- `neutral_types_related_value_former` ("two related value formers are
  equal", 6 uses in 2 files): true as stated if `value_former (tUp ..)` is
  false, to check; at `dn_neutral_app` both head types are products under no
  lift, so they are equal and the result type `B'{0 := a}` is determined.
- The form `n` is unchanged by lowering, so the form component of the
  determinism clause is untouched. Erasure clause for neutrals (Chain between
  inferred types): `Π A0. Q` and its lift are Chain related. Soundness:
  `type_Lower`.
- `dn_neutral_lower` is mentioned in 7 pcuic files and 4 safechecker files;
  each inversion of `nj_neutral` gets one case. The checker must lower the
  inferred type of an applied head when it is a kind changing lift of a
  product (safechecker, not looked at).

### 4. Assessment

The oriented rule is not converging. Sessions four to seven each found a
new face of ONE fact: the out move makes the head normal form of a type (or
term) depend on reduction under a binder, and the development assumes in
three independent places that head forms are reached by head steps only:
(a) values do not step and head forms lie on the `whred` path
(`step_not_value_former`, 43 mentions in pcuic; the fifth session
refutation of `DeepNormalizationIn`); (b) term rules read products off head
reduced types (option (a) of the fifth session, `dn_normal_red_prod`);
(c) erasure commutes with head reduction and head reducts of equal erasure
have equal erasure (points 1 and 2' above). Each repair so far has been
local and has exposed the next layer.

Known remaining work for oriented + (A'), all unbuilt:
1. restated reduct and type clauses of `erasure_property` (point 1), with
   two unchecked ingredients, in a 5400 line file;
2. the kind lemma through erasure (end of point 2), unchecked;
3. conditional `dn_whnf_prod`: 54 mentions in 20 pcuic files and 67 in 23
   safechecker files, each needing a typed head reduction of the codomain,
   and the reduction level lemma for `lift_whnf`;
4. `dn_neutral_lower_prod` (point 3) and the checker side;
5. the checker's whnf of a product must head normalise the codomain
   (termination under a binder), safechecker entirely untouched, 9
   undefined `EXPERIMENT_kind` mentions.
My estimate: 5 known obstructions, 2 of them not settled on paper, and a
high chance (I would say more likely than not) that at least one more
appears in PCUICNormalComplete or the comparison files, which have never
been built against this design.

(C) as proposed (unconditional `dn_whnf_prod`, a `tProd`/`tUp` case in
`deep_type_ctor_agree`, out move in `nj_red_type`/`nj_red_term` only), on
the same checks:
- Determinism: `dn_red_type` and `dn_red_type_out` now BOTH apply to
  `Π A0. tUp p S q` (it is whnf). `dn_red_type`/`dn_red_term` need the side
  condition "if the reduct is a product with non propositional codomain
  sort, its codomain reduct is not a `prop_lift`". The conditional premise
  moves from `nj_whnf` to the two reduct rules; then determinism holds.
- `DeepNormalizationIn`: holds, products are whnf again. Item 3 above
  disappears for `dn_whnf_prod` sites and reappears, smaller, at the sites
  that build `dn_red_type` for a product.
- `DeepTypeCtorInjStatement`: holds with the new case; consumers that
  invert `deep_type_ctor_agree` (24 mentions in 7 pcuic files, 7 in 5
  safechecker files) get two mixed cases.
- Erasure clauses: SAME failure and same restatement as points 1 and 2',
  since the out move is still in the reduct judgments. Items 1, 2, 4 and
  the option (a) rules stay.
So (C) removes obstruction (a) and keeps (b) and (c).

A variant I think is better, (C'), new and only sketched here: no out move
in any reduction judgment. `nj_whnf`, `nj_red_type`, `nj_red_term` are as
before the fourth session. The identification is made where the codomain is
normalised anyway, in the FORM rules: `dn_type_prod` and `dn_normal_prod`
each split in two on the head reduct of the codomain (a premise
`nj_red_type (Γ ,, vass na sA A) B B' sB` and `prop_lift B'`), and in the
`prop_lift` case `B' = tUp s s'' Q` they return
`nfUp s (sop sA sB) (nfProd r sA s nA nQ)`. Then:
- (a), (b), (c) do not arise: head forms are on the `whred` path, term
  rules read plain products (option (a) and `dn_normal_red_prod` can be
  reverted), and the reduct clauses of `erasure_property` are true as they
  stand. The pair `t`/`u` and the pairs `A`/`B`, `t1`/`u1` above get equal
  forms; in the `nj_type_whnf` clause the mixed case uses the induction
  hypothesis of the codomain and the fact that `el_gen` skips `nfUp`.
- Determinism: by unicity of the codomain reduct, as for (A').
- `DeepNormalizationIn`: holds (both rules always apply to a typed product).
- Cost: a protected text changes as in (C), a case
  `tProd na sA sB A B` against `tUp s S (tProd na' sA' s A' Q)` (and its
  symmetric) in `deep_type_ctor_agree`, with `Chain` on the domains and
  between `B` and `Q`; the form of a product type is no longer always
  `nfProd`, so `dn_neutral_app` must compare the head type form with a form
  built by the same rules instead of a literal `nfProd`, and inversions of
  `nj_type_whnf` at a product get a second case; lemma (i) of the fourth
  session and the kind lemma through erasure are still needed; item 4
  (lowering) is still needed.
I have not checked (C') against PCUICNormalComplete or the comparison
files either; its advantage is that it leaves the reduction layer, the
value/step lemmas and the erasure simulation exactly as in the committed
tree, which is where every obstruction so far came from.

Recommendation: stop repairing the oriented rule. If a protected text may
change, do (C') (or (C)), after a paper round on the new
`deep_type_ctor_agree` case. If no protected text may change, (A') is the
only candidate left and its first task is point 1, on paper, before any
build.

## Paper round: (C') and a weakened injectivity assumption (eighth session)

Paper only. No source edit, no build. The patch `wip-outward3.patch` was
applied for reading and removed (`git checkout -- .`). "Read" means read in
the sources (committed tree unless "patched" is said); "hand" means an
argument made here and not compiled. Notation of the sixth and seventh
sessions: `p` propositional, `S` not, `S1 = sop sA S`, `Q` at sort `p`,
`t = tProd na sA S A (tUp p S Q)`, `u = tUp p S1 (tProd na sA p A Q)`.

### 0. Summary

- (C') should be stated with a smart constructor on normal forms and not
  with a split on the head reduct of the codomain: the split of the seventh
  session (on `prop_lift` of the `nj_red_type` reduct) is WRONG on nested
  products (item 4.1). With the smart constructor there is no new premise
  and determinism is free.
- W2 (guarded whnf form, guard stated through the normal form that
  `hNorm` returns) is a literal weakening of today's text, passes every
  critical pair I could build, and from W2 plus `hNorm` the agreement "up
  to the out move" for arbitrary whnf types is a THEOREM (item 3), whose
  extra case is exactly the mixed constructor of C1. So C1 is not needed
  as an assumption.
- W1 (deep form) is weaker still but not usable: there is no readback from
  `normal_form` to `term` in the tree (read: grep for readback, reify,
  term_of_normal finds nothing relevant), and consumers hold head reducts.
- Two findings that are independent of the choice of assumption: `nf_up`
  erases a kind changing lift on `nfIndV` and this breaks unique forms at
  a sort under (C') (item 4.2); the lowering rule of the seventh session is
  not sufficient for an application annotated at the non propositional
  product (item 4.6).
- Recommendation: (C') with `nf_prod`, assumption W2. Smallest decisive
  compiled step: item 6, step 1 and 2 (four files).

### 1. Exact texts

Read: today's text (PCUICNormalInjectivity.v l.117).

    Definition DeepTypeCtorInjStatement Σ : Type :=
      forall Γ A B s s' S,
        whnf Σ Γ A -> whnf Σ Γ B ->
        Σ ⨾ Γ ⊢ A : tSort s -> Σ ⨾ Γ ⊢ B : tSort s' ->
        Σ ⨾ Γ ⊢ A ≡ B : tSort S ->
        deep_type_ctor_agree Σ Γ A B.

Read: `DeepNormalizationIn` (PCUICNormalCertificate.v l.1174) returns, for
`typing Σ Γ t A` and `typing Σ Γ A (tSort s)`, forms `nA`, `n` and
`deep_normal Σ Γ t n A nA s`. For a type `T : tSort s` this is the form of
`T` read as a TERM of the sort (rule `dn_normal_prod` for a product), so the
guard below is stated on that judgment: it is what a consumer gets for free
(`whnf_at_sort`, PCUICChainCollapse.v l.131, already inverts it this way).

Proposed definitions (PCUICNormalForms.v for the first two):

    Definition nf_out (n : normal_form) : bool :=
      match n with
      | nfUp s s' _ => Sort.is_propositional s && negb (Sort.is_propositional s')
      | _ => false
      end.

    (* (C'): the form of a product. *)
    Definition nf_prod r sA sB nA nB : normal_form :=
      match nB with
      | nfUp s s'' nQ =>
          if Sort.is_propositional s && negb (Sort.is_propositional s'')
          then nfUp s (Sort.sort_of_product sA sB) (nfProd r sA s nA nQ)
          else nfProd r sA sB nA nB
      | _ => nfProd r sA sB nA nB
      end.

    (* A is out-normal at the head. *)
    Definition out_head_normal Σ Γ (A : term) : Type :=
      (is_prod A = false) +
      (∑ n s nS S, deep_normal Σ Γ A n (tSort s) nS S × nf_out n = false).

W2 (recommended):

    Definition DeepTypeCtorInjStatement Σ : Type :=
      forall Γ A B s s' S,
        whnf Σ Γ A -> whnf Σ Γ B ->
        out_head_normal Σ Γ A -> out_head_normal Σ Γ B ->
        Σ ⨾ Γ ⊢ A : tSort s -> Σ ⨾ Γ ⊢ B : tSort s' ->
        Σ ⨾ Γ ⊢ A ≡ B : tSort S ->
        deep_type_ctor_agree Σ Γ A B.

`deep_type_ctor_agree` is unchanged. The guard is decidable once the form
is known (it is a boolean on `n`), the form exists by `hNorm` and is unique
by determinism, and for a non product it is `inl eq_refl`. It is nested by
construction: `nf_prod` propagates the lift from any depth of the codomain
spine. A guard on the `nj_red_type` reduct of the codomain alone is NOT
enough (pair 4 below). An equivalent reduction level guard, if a text
without normal forms is preferred, is the inductive
`out_head Γ T`: the `nj_red_type` reduct of `T` is a `prop_lift`, or it is
`tProd na sA sB A B` with `out_head (Γ ,, vass na sA A) B`; the guard is
then "A is not a product, or its codomain is not `out_head`". A negative
hypothesis of this kind cannot be discharged by `hNorm` directly, so I
recommend the form based text.

W1 (deep form). There is no notion of "term that is its own normal form"
in the tree. The closest statable text adds to W2 that the guard holds
hereditarily:

    Inductive out_normal_deep Σ Γ : term -> Type :=   (* sketch *)
    | ond_prod : out_head_normal Σ Γ (tProd na sA sB A B) ->
        out_normal_deep Σ Γ A -> out_normal_deep Σ (Γ ,, vass na sA A) B ->
        out_normal_deep Σ Γ (tProd na sA sB A B)
    | ond_up : out_normal_deep Σ Γ A -> out_normal_deep Σ Γ (tUp s s' A)
    | ond_other : is_prod T = false -> lift_core T = T -> out_normal_deep Σ Γ T.

and W1 is W2 with `out_normal_deep` in place of `out_head_normal` (a
further variant asks that every subterm be whnf). Implications, by
inspection of the texts: today => W2 => W1 (each adds hypotheses and keeps
the conclusion), so both are true weakenings. C1 keeps today's hypotheses
and enlarges the conclusion: today => C1 as well, but C1 does not follow
from W2 without `hNorm`, and W2 does not follow from C1 without a
refutation of the mixed case under the guard.

Consistency under (C'), hand. The test is: two guarded whnf types with
equal forms at a sort (lemma (i) of the fourth session) must agree by a
constructor of `deep_type_ctor_agree`. Under (C') a type at a non
propositional sort has a form with `nf_out` true exactly when it is
convertible to some `tUp p S P` (item 3, lemma `out_witness`, and its
converse by `conv_prod_up_out`).

1. `t` against `u`: `t` has form `nfUp p S1 (nfProd r sA p nA nQ)`, so its
   guard fails and W2 says nothing. `u` against `u' = tUp p S1' (..)`:
   `dtca_Up`. `u` against a guarded product `Π A' B'`: forms `nfUp ..`
   against `nfProd ..` at the same sort, not equal. No counterexample.
2. Redex variant `Π A ((fun X => X) (tUp p S q))` and the delta variant:
   whnf products; the form of the codomain is `nfUp p S nq`, the guard
   fails. A syntactic guard (`prop_lift` of the codomain) would be wrong
   here; the form based guard is not.
3. Lifted domain (`conv_up_dom`, read l.1807 of the patched spec):
   `Π (tUp s1 s1' A) B ≡ tUp (sop s1 s2) (sop s1' s2) (Π A B)`. If `s2` is
   propositional both sorts are `s2` and the lift is dropped; otherwise both
   are non propositional, the lift keeps the kind and steps by
   `dn_up_prod` to `Π A (tUp s2 _ B)`: two products, `dtca_Prod` with a
   chain on the domains, as today. No kind changing lift on a product is
   created by a domain.
4. Nested: `t2 = Π A0. Π A1. tUp p S Q` against
   `u2 = tUp p S2 (Π A0. Π A1. Q)`. They are convertible (out move under
   the first binder, then at the root). The codomain `Π A1. tUp p S Q` of
   `t2` is whnf and is not a `prop_lift`, so a guard on the head reduct of
   the codomain accepts `t2`, and W2 with that guard is FALSE under (C').
   With the form based guard, `nf_prod` gives `t2` the form
   `nfUp p S2 (nfProd .. (nfProd ..))`, the guard fails. This is why the
   guard must be nested.
5. `conv_up_Prod` with a kind preserving lift: `tUp S1 s' (Π A B)` steps to
   `Π A (tUp S s' B)`; if `B ≡ tUp p S Q` the codomain reduces by
   `dn_up_up` to `tUp p s' Q` and the product is not guarded. The other
   path `tUp S1 s' (tUp p S1 (Π A Q)) -> tUp p s' (Π A Q)` gives the form
   `nfUp p s' ..` where the first gives `nfUp p (sop sA s') ..`; the two
   sorts are equal universes and not syntactically equal, as everywhere
   else on the tree (`normal_sort_eqb`). No counterexample.
6. Two guarded products with different codomain sorts: under the guard the
   codomains are not lifts out of `Prop`, so the remark of the fourth
   session (`Π (A:Type1). tUp Prop Type0 Q` against
   `Π (A:Type1). tUp Prop Type1 Q`) concerns unguarded products only. Under
   (C') both get the form `nfUp Prop Type1 (nfProd ..)`.
7. Inductives under lifts: `conv_up_Ind` (read, spec l.1876) asks
   `leq_sort ind_sort@[u] s'` and `eq_sort ind_sort@[u'] s'`; instantiation
   keeps the kind of a sort (read: `subst_instance_arity_relevant`,
   PCUICUnivSubstitutionConv.v l.879, proof by `destruct k`), so the rule
   never crosses kinds, and a guarded product over a block is never
   convertible to a lift out of `Prop`. But see item 4.2 for the FORM of
   such a lift.
8. Products at a propositional sort: form `nfProd`, guard true, agreement
   by `dtca_Prod` as today.

I found no counterexample to W2 with the form based guard. The argument
rests on unique forms at a sort, which is itself only a paper claim.

### 2. Use sites

Counts (grep, committed tree): pcuic `type_ctor_inj_` 21 mentions in 6
files, `deep_type_ctor_agree` 23 in 7, `DeepTypeCtorInjStatement` 174 in
37; safechecker 31 in 17, 7 in 5, 649 in 254. Almost all is threading.
Direct applications of the hypothesis (names `hInj`, `injective`, `inj`;
heuristic grep, each hit read with its enclosing lemma): 33 in pcuic and 10
in safechecker on the committed tree (36 and 10 with the patch, which adds
`prod_conv_agree`, `conv_whnf_not_prod`, `chain_sort_end_kind` in
PCUICChainCollapse.v).

Class (a), one side is syntactically a sort, an inductive, a neutral or a
lifted inductive: 23 in pcuic, 8 in safechecker.
- PCUICNormalInjectivity.v `type_ctor_inj_sort`, `type_ctor_inj_ind_left`;
  PCUICChainCollapse.v `var_step_left`, `var_step_right`, `var_step`,
  `chain_sorts_collapse`; PCUICNormalStructuralComplete.v l.242, 259
  (structural head against a head reduct), l.488 (`core_conv_var_node_absurd`);
  PCUICConstructorObserver.v l.3065, 3111; PCUICNormalComparisonInduction.v
  l.1157, 1307, 1743 (neutral head); PCUICNormalValueInjectivity.v l.632,
  672; PCUICNormalComplete.v l.978, 5150; PCUICNormalAppInjectivity.v l.685;
  PCUICNormalCaseComplete.v l.134; PCUICNormalComparisonSteps.v l.695, 858,
  1614.
- safechecker: TemplateConversionSimulations.v l.1840, 1939;
  UntypedNeutralSoundness.v l.218; PCUICSafeConversionElChains.v l.758, 788;
  PCUICSafeConversionView.v l.915, 2483, 5025.
- Under W2: the named side is not a product, guard `inl eq_refl`. The
  other side is an arbitrary whnf type (often a head reduct, or a
  `lift_core`). Its guard is obtained by corollary 3.2 below: a whnf type
  convertible to a sort, an inductive, a neutral or a lifted inductive is
  out-normal at the head. So these sites call the corollary in place of
  `hInj` and are otherwise unchanged. No measure is involved.
  Two of them compare a sort with a concrete product whose codomain is a
  sort (PCUICConstructorObserver.v l.3065, PCUICNormalValueInjectivity.v
  l.632): same corollary.

Class (b), one side is syntactically a product, the other an arbitrary whnf
type: 3 in pcuic (`type_ctor_inj_product_left`,
PCUICNormalComparisonSteps.v l.908 and 918). Under W2 the product may be
unguarded. Theorem 3.1 gives: the other side is a product with the same
chains as today, or it is a lifted propositional product (mixed case).
`type_ctor_inj_product_left` gets one more disjunct; its derived wrappers
for TWO syntactic products (`type_ctor_inj_product_injective`, read l.652
to 755) keep their statements (both-products case of 3.1), and
`type_ctor_inj_prod_not_ind`, `type_ctor_inj_ind_not_prod` keep theirs
through class (a). The `whnf` hypotheses that the patch had to add to these
wrappers go away, since `dn_whnf_prod` is unconditional again. In
`type_product_declarative_comparison_step` (l.887) the hypothesis
`deep_type Σ Γ A (nfProd r sa sb nA nB) S` already selects the guarded
case on the left; the unguarded product is a new step, or better the
existing lift step extended to accept a product head with form
`nfUp p S1 (nfProd ..)`. The measure there is `nf_size`, and `nQ` is a
strict subform of `nfUp p S1 (nfProd r sA p nA nQ)`: it decreases.

Class (c), two arbitrary whnf types: 7 in pcuic, 2 in safechecker.
- PCUICChainCollapse.v `lagree_conv` (the "only use of Property 1" for
  chains), `lift_whnf` (reflexive use `hInj Γ W W` to classify `W`),
  `chain_ctor_agree` (non product cores); PCUICErasureNormalDeterminism.v
  l.3695 (`chain_type_class`, on lift cores); PCUICNormalValueInjectivity.v
  l.109; PCUICNormalComparisonInduction.v l.1920; PCUICErasedFieldRetyping.v
  l.64. Safechecker: TemplateConversionSplitTypes.v l.2611,
  PCUICSafeConversionView.v l.4959.
- These use theorem 3.1 and get the mixed case. `lift_whnf`: the use is
  reflexive, the mixed case needs `W` to be a product and a lift at once,
  so 3.1 returns `deep_type_ctor_agree Σ Γ W W` as today (hand). Its
  product case must however split on the kind of the lift: kind preserving,
  `V = tProd na sA s' A (tUp sB s' B)` as today; kind changing,
  `V = tUp s1 s' W` by `dn_whnf_up_prod`. For the second, `lagree W0 W`
  with a product `W0` must be transported to `lagree W0 V` where `V` is a
  lifted product, and no constructor of `lagree` (read l.371) does this:
  `lagree_prod` asks two products and `lagree_core` asks `is_prod = false`
  on both. Fix: state `lagree_prod` on lift cores (both `lift_core T` and
  `lift_core U` are products, chains on domains and substituted
  codomains), as `lagree_var` and `lagree_core` already do. Consumers that
  know the end is syntactically a product (`chain_product_collapse`,
  `chain_product_codomains`) keep their statements. `lagree_conv` then
  closes its mixed case with the chains of 3.1.
- Sites that then recurse (PCUICNormalComparisonInduction.v l.1920,
  PCUICSafeConversionView.v l.4959 is a refutation and does not recurse):
  the recursion is on components of the forms; in the mixed case the
  components are `nA` and `nQ` on both sides, strict subforms. Not checked
  in the files beyond the statements.

Summary: 31 of 43 direct sites are class (a) and change by one name; 12
need the mixed case; the wrappers keep their statements.

### 3. The derived lemma (hand, with the lemmas it needs)

Lemma `out_witness` (new). If `deep_type Σ Γ T n s` (or the term rule
`dn_normal_prod` at a sort) and `nf_out n = true` with `n = nfUp p S nQ`,
then there is `Q` with `Σ ⨾ Γ ⊢ Q : tSort p`,
`Σ ⨾ Γ ⊢ T ≡ tUp p S' Q : tSort s` for the sort `S'` of `T`, and
`deep_type Σ Γ Q nQ p` by a derivation not higher than the given one.
Proof by induction on the derivation: `dn_type_red` gives the conversion to
the head reduct; the head rule is `dn_type_up` (then `Q` is the body, the
lift is stuck so its body is a core form) or `dn_type_prod` in the lift
case of `nf_prod` (then the induction hypothesis on the codomain gives
`Q1`, and `Q = tProd na sA p A Q1` by `conv_Prod` and `conv_prod_up_out`).
The other head rules give forms with `nf_out` false, PROVIDED `nf_up` does
not erase a kind changing lift (item 4.2). Needs typing inversion of `tUp`
and `tProd`, nothing from PCUICChainCollapse.

Head out-normalisation. For a whnf type `A` with `hNorm`: if `A` is not a
product, or its form has `nf_out` false, put `A° = A`; it is guarded.
Otherwise `A = tProd na sA sB A0 Bc`, `out_witness` on the codomain gives
`Q`, and `A° = tUp p (sop sA sB) (tProd na sA p A0 Q)`, which is whnf by
`dn_whnf_up_prod`, convertible to `A`, and guarded (not a product).

Theorem 3.1 (from W2 and `hNorm`). For whnf `A`, `B`, typed at sorts and
convertible:

    deep_type_ctor_agree Σ Γ A B
    + prod_up_agree Σ Γ A B + prod_up_agree Σ Γ B A

where

    prod_up_agree Σ Γ A B :=
      ∑ na sA sB A0 Bc na' sA' p S' A0' Q',
        A = tProd na sA sB A0 Bc × B = tUp p S' (tProd na' sA' p A0' Q') ×
        Sort.is_propositional p = true × Sort.is_propositional sB = false ×
        eq_binder_annot na na' ×
        relevance_of_sort sA = relevance_of_sort sA' × wf_sort Σ sA' ×
        Chain Σ Γ A0 A0' × Chain Σ (Γ ,, vass na sA A0) Bc Q'.

Proof. Apply W2 to `A°`, `B°`.
- Neither moved: the conclusion of W2.
- Both moved: W2 can only answer `dtca_Up` (a stuck lift is not neutral,
  and the `lift_pair` of `dtca_Ind_irr` has inductive cores), so
  `Π A0 Q ≡ Π B0 Q'` at `p`. Both are whnf products at a propositional
  sort, hence guarded; W2 again gives `dtca_Prod`: `Chain A0 B0` and
  `Chain Q Q'`. Then `Chain Bc Bc'` is: the conversion `Bc ≡ tUp p sB Q`,
  `chain_lower`, the chain, `chain_raise`, the conversion back. So the
  answer is `dtca_Prod` for `A`, `B`: two whnf products ALWAYS agree by
  `dtca_Prod`, as today. (The relevances of the codomain sorts agree
  because both are non propositional.)
- Only `A` moved: `B = tUp p' S' P'` with `Π A0 Q ≡ P'` at `p`. `P'` is the
  body of a stuck lift: W2 on `Π A0 Q` and `P'` (both guarded) gives
  `dtca_Prod`, so `P' = Π A0' Q'` with the chains; compose with
  `Bc ≡ tUp p sB Q` and `chain_lower`: this is `prod_up_agree`.
The proof uses only `Chain` constructors, `conv_Prod`,
`conv_prod_up_out` and `out_witness`: it can sit in
PCUICNormalInjectivity.v, before PCUICChainCollapse.v. `cod_raise` and
`cod_raise_out` (patched PCUICProductChains.v l.131, 151, read) are the
same chains seen from the product side and are after PCUICChainCollapse.v;
`prod_lifted_mixed` (patched PCUICNormalSound.v l.3892) is the consumer
side of the same case in soundness. Chain collapse is not needed for 3.1;
it is a consumer.

Corollary 3.2. If `A` is whnf, not a product and not a lift, or a lift
whose body is not a product, then for every whnf `B` convertible to it
`deep_type_ctor_agree Σ Γ A B` holds (the mixed cases of 3.1 are excluded
by the shapes; for a lifted inductive the body of `B` would be a product
convertible at `p` to an inductive, which W2 refutes).

So `prod_up_agree` is exactly the mixed constructor of C1, obtained as a
theorem. This is the main point of the session.

### 4. (C') against the rest

4.1 The split (hand). The seventh session split `dn_type_prod` on
`prop_lift` of the head reduct of the codomain. On
`t2 = Π A0. Π A1. tUp p S Q` this gives `nfProd nA0 (nfUp p S' (nfProd ..))`
while `u2` gets `nfUp p S2 (nfProd nA0 (nfProd ..))`: two convertible types
at one sort with different forms. The split must be on the FORM of the
codomain, which is `nf_prod`. Rule texts under (C'): `dn_type_prod`,
`dn_normal_prod` and the type index of `dn_normal_fun` (read l.419: the
index is the literal `nfProd na.(binder_relevance) sA sB nA nB`) use
`nf_prod` in place of `nfProd`; no premise is added. Determinism of these
rules is then immediate. `DeepNormalizationIn` is satisfiable as far as
these rules go: they apply to every typed product.

4.2 `nf_up` and `nfIndV` (read PCUICNormalForms.v l.149:
`nf_up s s' (nfIndV i _ m a) = nfIndV i s' m a`). `ind_movable` (read, spec
l.1053) does not exclude a propositional `ind_sort`, so a variance block
may live in `Prop`. Then `Π A. tUp p S (tInd ..)` has form
`nfProd nA (nfIndV i S m a)` (the test of `nf_prod` does not see a lift)
and `tUp p S1 (Π A. tInd ..)` has form `nfUp p S1 (nfProd nA (nfIndV i p m a))`.
They are convertible, at one sort, with different forms: lemma (i) fails
for (C') as it stands. Fix (hand): `nf_up` keeps `nfUp` when the kinds of
`s` and `s'` differ. This loses nothing, since `conv_up_Ind` never crosses
kinds (pair 7). `el_gen` ignores the stored sort of `nfIndV` and skips
`nfUp` on both sides (read l.223 to 241), so the comparisons up to lifts
are not affected. `nf_up_indV_inv` and its users need the kind hypothesis.

4.3 `erasure_property` (read l.398 to 440). No reduction judgment
changes, so the clauses for `nj_step`, `nj_red`, `nj_red_type`,
`nj_red_term`, `nj_whnf` are those of the committed tree plus the stuck
kind changing lift. The pairs of the seventh session: `Π A0 R` against
`Π A0 (tUp p S R)` are both whnf, each is its own reduct, erasures equal:
the clause holds. The nested pair and `t1`/`u1`: same. Form clauses:
- `nj_type`: conclusion `normal_type_el_eqb`, up to lifts. In the product
  case the induction hypothesis gives the codomain forms equal up to
  lifts; `nf_prod` may add a root `nfUp` on one side only, which `el_gen`
  skips, and then compares `nfProd` with sorts by relevance. Holds (hand).
- `nj_normal`: conclusion strict `normal_form_eqb`, under `Chain Σ Γ A B`
  between the two types. For two types read as terms the two sorts are
  chain related, hence equal; the claim is unique forms at a sort, lemma
  (i) with 4.2. `t`/`u`: both `nfUp p S1 (nfProd r sA p nA nQ)`. The pair
  of the fourth session's remark: both `nfUp Prop Type1 (..)`.
- The "kind lemma through erasure" is not needed for the reduct clauses
  any more. Its role in the strict clause is played by lemma (i): at one
  non propositional sort, a codomain form `nfUp p sB nQ` and a codomain
  form with `nf_out` false cannot be equal up to lifts. Lemma (i) itself
  still needs its proof (induction on forms with the kind of `ind_sort`
  stable under instantiation).
- Read: two helper statements in PCUICErasureNormalDeterminism.v compare a
  function type form with a literal product form (l.4601
  `normal_form_eqb Σ nTf (nfProd ..) = true`, l.5282 the same for spines).
  They must be restated with `nf_prod`, or up to lifts.

4.4 Lemma (i) (unique forms at a sort): true by hand under (C') with
`nf_prod` and the fix 4.2; false without 4.2; false with the head reduct
split (4.1).

4.5 `dn_neutral_app` (read l.590). The head `f` is neutral at a SYNTACTIC
product `tProd na' sA' sB' A' B'`, with a premise
`nj_type Γ (tProd na' ..) nTf S` whose form `nTf` is free. Nothing in the
rule asks for `nfProd`, so the rule stands; `dn_neutral_red` brings the
inferred type to its whnf through plain `nj_red_type`, and products are
whnf. Option (a) is not needed.

4.6 Lowering. A neutral `x` whose inferred type has whnf
`tUp p S1 (Π A Q)` needs `dn_neutral_lower_prod` (seventh session) to
become a neutral at `Π A Q`. By 3.1 this is the only new shape: the whnf
of the inferred type is convertible to the annotation product, so it is a
product or a lifted propositional product. NEW FINDING (hand): this is not
enough for the application annotated at the non propositional product,
`tApp na sA S A (tUp p S Q) x y`, which is typable. `dn_neutral_app` asks
`convSpec0 (tProd na' sA' sB' A' B') (tProd na sA sB A B) (tSort (sop sA sB))`
and `normal_sort_eqb Σ S (sop sA sB)`: after lowering the head product is
at `p` and the annotation at `S1`, both premises fail, and the term has no
certificate. A rule is needed, for instance

    | dn_neutral_app_up Γ na sA sB A B f a ... p S' na' sA' A' Q' :
        Sort.is_propositional p = true -> Sort.is_propositional sB = false ->
        nj_neutral Γ f nf (tUp p S' (tProd na' sA' p A' Q')) S' ->
        convSpec0 (tUp p S' (tProd na' sA' p A' Q')) (tProd na sA sB A B)
          (tSort (sop sA sB)) -> (other premises as dn_neutral_app) ->
        nj_neutral Γ (tApp na sA sB A B f a) (nfApp ..)
          (tUp p sB (Q'{0 := a})) sB

and the same for `dn_spine_cons`. With it the lowering rule is only needed
for the application annotated at `Π A Q`. `neutral_types_related`
(PCUICDeepNormalDeterminism.v l.1828) gets the corresponding cases. This is
a gap of every design with a stuck kind changing lift on products, not of
(C') in particular.

4.7 Terms at a lifted product. At `tUp p S1 (Π A Q)`: `dn_normal_at_up`
then `dn_normal_fun` at `Π A Q` (the term is typed there by lowering),
form `nfLambda r sA p nA nQ nb`, type index `nf_up p S1 (nfProd ..)`. At
`Π A (tUp p S Q)`: `dn_normal_fun`, form `nfLambda r sA S nA (nfUp p S nQ) nb`,
type index `nf_prod .. = nfUp p S1 (nfProd ..)`: the two type indices are
now EQUAL, where option (a) had them differ. The two `nfLambda` differ in
the stored codomain; the fifth session read that `normal_form_eqb`
compares them by relevance and up to lifts.

4.8 PCUICNormalComplete.v and the comparison files, first look (read by
grep on `nfProd`: 70 mentions in 14 pcuic files, 22 in 10 safechecker
files; `dn_type_prod` or `dn_normal_prod` in about 12 pcuic and 6
safechecker files). Places that invert a type derivation at a product and
expect `nfProd`:
- PCUICComputationalNormalComparison.v l.1246
  (`(T = tProd ..) × (nT = nfProd ..)`), l.206 and 1096 (`n = nfProd ..`
  under `comp_residuals`), and the `CompType..At (nfProd ..)` lemmas l.691,
  848, 872, 1126;
- PCUICNormalComparisonSteps.v l.892 (`deep_type Σ Γ A (nfProd ..) S`) and
  `canonical_type_head` l.1232 (`cth_product`);
- PCUICNormalStructuralComplete.v l.146 (`m = nfProd ..`) and
  `structural_type_form`;
- PCUICNormalComplete.v l.5396 (one mention);
- PCUICNormalSound.v (19 mentions) and PCUICDeepNormal.v twin rules.
Each gets a second case "the form is `nfUp p S1 (nfProd ..)` and the type
is a product", which should be routed to the existing treatment of a lift
whose body is a product, using `out_witness`. I did not read the proofs.
The computational side (safechecker TemplateLNKernelConversion.v, 7
mentions, PCUICCertifiedNormalComputation.v) must compute `nf_prod`.

### 5. The patch under (C')

Survive: `conv_prod_up_out` and all the typing side (PCUICCumulativitySpec,
PCUICCumulSize, PCUICAnnotatedCumulTyping, the Typing files, Universes.v
with `Prop <= Type`); the kind premise of `conv_up_Prod` and `dn_up_prod`;
`dn_whnf_up_prod`; `prop_lift`; `cod_raise_same`, `cod_raise_out`,
`cod_raise` and the chain side of PCUICProductChains.v;
`prod_lifted_mixed`; `chain_sort_end_kind`; the derivation tests as
regression inputs.
Revert: the conditional `dn_whnf_prod` and `dn_whnf_prod_prop` (back to the
unconditional rule); `dn_red_type_out`; option (a), that is the extra
premises of `dn_normal_red`, the `nj_red` premises of `dn_neutral_red` and
`dn_spine_cons`, `nj_type_whnf` in `dn_neutral_app`; `dn_normal_red_prod`;
the `whnf` hypotheses added to the `type_ctor_inj_*` wrappers; the cases
added to determinism for the out move; `prod_conv_agree` and
`conv_whnf_not_prod` as stated (under (C') a whnf type convertible to a
whnf product may be a lifted product: they become the mixed case of 3.1);
the patched `lift_whnf` (redo with `lagree_prod` on cores).
New: `nf_out`, `nf_prod`, the `nf_up` fix, `out_witness`, theorem 3.1,
`dn_neutral_app_up` and its spine twin, `dn_neutral_lower_prod`.

### 6. Verdict, plan, obstructions

Verdict: W2 with (C') stated through `nf_prod`. W2 is a weakening of the
present assumption, so the trust base shrinks in text; the mixed
constructor of C1 becomes a theorem. W1 is weaker but would need a
readback of forms and its soundness, a development of its own. C1 is
dominated by W2. Parking remains reasonable if step 2 below fails.

Staged plan.
1. PCUICNormalForms.v: `nf_out`, `nf_prod`, `nf_up` fix. Both twins
   (PCUICDeepNormal.v, PCUICNormalCertificate.v), starting from the patch
   with the reverts of item 5: `nf_prod` in `dn_type_prod`,
   `dn_normal_prod`, index of `dn_normal_fun`. Compile through
   PCUICNormalDerivationTests.v with tests for `t`, `u`, `t2`, `u2`, the
   redex variant and the lifted `Prop` block (equal forms expected).
2. DECISIVE: PCUICNormalInjectivity.v with the W2 text, `out_witness`,
   theorem 3.1, corollary 3.2, the wrappers with unchanged statements.
   This is one file and it validates that W2 is usable. If `out_witness`
   or the both-moved case fails here, stop.
3. PCUICDeepNormalDeterminism.v (should be close to the committed proof),
   then PCUICChainCollapse.v with `lagree_prod` on cores and the kind split
   in `lift_whnf`, through `chain_lagree` and `chain_product_collapse`.
4. `dn_neutral_app_up`, lowering, `neutral_types_related`; a paper check
   that `DeepNormalizationIn` is satisfiable for neutral spines first.
5. PCUICNormalSound.v, PCUICErasureNormalDeterminism.v (lemma (i), the two
   literal product comparisons), the comparison files, then safechecker.

Remaining obstructions, honestly:
- Unique forms at a sort (lemma (i)) is still unproved; (C') and the
  consistency of W2 both rest on it. Item 4.2 shows it is fragile.
- Item 4.6: the neutral rules are not settled, and each new neutral rule
  touches determinism and `neutral_types_related_value_former`.
- The comparison files were only grepped (4.8). The second case at each
  product inversion is routine if the lift step accepts a product head,
  unknown otherwise.
- `out_witness` needs the form of a stuck lift body to never be `nf_out`
  for a kind preserving lift; this uses `deep_type_whnf_up_core` in its
  restated form (fourth session, point iii).
- Size: 12 direct sites with a new case, about 30 files mentioning product
  forms, plus the reverts. My estimate is several sessions after step 2,
  against an unbounded repair for the oriented designs.

Verified by compilation in this session: nothing. Read: the statements and
rules quoted with line numbers. Everything else is hand argument.

## (C') and W2 compiled through the injectivity file (ninth session)

Sources are NOT committed (pcuic is not green after
`PCUICNormalInjectivity.v`). The work is the patch
`metalean-handoff-20261204/r188/prople/wip-cprime.patch` (diff against
a832ec40f, 32 files, includes the new file
`pcuic/theories/Conversion/PCUICChainCtxTransport.v` and a `TO_REVIEW.md`
section with every changed statement). Add the line
`theories/Conversion/PCUICChainCtxTransport.v` to the generated
`pcuic/_RocqProject` too (before `PCUICNormalInjectivity.v`) when applying.

### Base

The base is `wip-outward.patch` (state after "steps 1 and 2"), not
`wip-outward3.patch`: what the third patch adds in the rule files is exactly
what section 5 of the previous section reverts. Added by hand from the third
patch: `prop_lift`. Not carried over: `chain_sort_end_kind` (it lives in
`PCUICChainCollapse.v`, a later file, out of scope). The safechecker files
are at HEAD (nothing named `EXPERIMENT_kind`).

### Step 1 (compiled through `PCUICNormalDerivationTests.v`)

`nf_out`, `nf_prod` as in the previous section; `nf_up` keeps `nfUp` on an
`nfIndV` when the kinds of the two sorts differ. `nf_prod` in the conclusion
of `dn_type_prod`, `dn_normal_prod` and in the type index of `dn_normal_fun`,
both twins. One change NOT in the previous section: the premise of the plain
`dn_neutral_app` compares the form of the function type with
`nf_prod .. nA nB` instead of `nfProd .. nA nB` (otherwise an application at
a type `Π A (tUp p S Q)` has no neutral derivation). The certified
`dn_neutral_app` has no such premise.

Forms obtained in the tests (plain twin, `p = sProp`, `U = Type 1`,
`A = tSort sProp`, `Q = tRel 0`, `S1 = sop U U`, `S2 = sop U S1`):

- `Π A (tUp p U Q)` and `tUp p S1 (Π A Q)`: both
  `nfUp p S1 (nfProd Relevant U p (nfSort p) (nfRel 0))`.
- nested pair `Π A (Π A (tUp p U Q))` and `tUp p S2 (Π A (Π A Q))`: both
  `nfUp p S2 (nfProd Relevant U p nA (nfProd Relevant U p nA (nfRel 0)))`.
- redex variant (codomain a beta redex reducing to `tUp p U Q`): the first
  form again.
- lifted Prop block `I` (form `nI`, an `nfIndV`):
  `nf_up p U nI = nfUp p U nI` by computation, and `Π A (tUp p U I)`,
  `tUp p S1 (Π A I)` both at `nfUp p S1 (nfProd Relevant U p nA nI)`.

### Step 2 (compiled, `PCUICNormalInjectivity.v`, no `Admitted`)

W2 is stated as written, with the certified `deep_normal`; no reordering of
the build was needed for the statement. Proved from `wfΣ`, `hNorm` and W2:

    Lemma out_witness {Γ T n s} :
      deep_type Σ Γ T n s -> nf_out n = true -> out_wit Γ T s.
    (* out_wit Γ T s := ∑ p Q, is_prop p = true × is_prop s = false ×
         leq_sort p s × Q : tSort p × T ≡ tUp p s Q : tSort s *)

    Theorem type_ctor_inj_out Γ A B s s' S :
      whnf Σ Γ A -> whnf Σ Γ B ->
      Σ ⨾ Γ ⊢ A : tSort s -> Σ ⨾ Γ ⊢ B : tSort s' ->
      Σ ⨾ Γ ⊢ A ≡ B : tSort S ->
      deep_type_ctor_agree Σ Γ A B + prod_up_agree Σ Γ A B + prod_up_agree Σ Γ B A.

    Corollary type_ctor_inj_prod_free Γ A B s s' S :
      prod_free_head A = true ->
      whnf Σ Γ A -> whnf Σ Γ B ->
      Σ ⨾ Γ ⊢ A : tSort s -> Σ ⨾ Γ ⊢ B : tSort s' ->
      Σ ⨾ Γ ⊢ A ≡ B : tSort S -> deep_type_ctor_agree Σ Γ A B.

`type_ctor_inj_product_left` gains the disjunct
`prod_up_agree Σ Γ (tProd na sA sB A B) Y`; the other wrappers keep their
statements, with no `whnf` hypothesis added.

Deviations from the previous section, all found while proving:

1. `out_witness` does not return `deep_type Σ Γ Q nQ p` for the body (not
   needed by theorem 3.1), and the lift it returns targets the sort of the
   type itself. The induction also proves that the form of a neutral is
   never `nf_out`, which is the second obstruction listed before: it is
   closed, because of the `nf_up` fix (`nf_out (nf_up s s' n) = true` forces
   the kinds of `s` and `s'` to differ).
2. `prod_up_agree` has one more variable, `pB`: the codomain annotation of
   the product under the lift, with `is_propositional pB = true`. W2 gives
   it up to `eq_sort` only (`eq_sort Σ p pB` is derivable, not `p = pB`).
3. The "both moved" case needs the witness of the right codomain, typed
   under the right binder, in the left binder context. This uses
   `normal_swap_typing` and `normal_swap_conv`, which lived in
   `PCUICNormalSound.v` (after the injectivity file). They do not use
   injectivity, so they move to a new file `PCUICChainCtxTransport.v` placed
   before it. This is the only reordering.
4. The section of the wrappers gains `wfΣ`, `hNorm`, `gcc` and the
   positivity instances as hypotheses (theorem 3.1 normalizes products to
   read their forms). Every caller of a wrapper in later files has to pass
   them.
5. Corollary 3.2 is stated with the syntactic test `prod_free_head` (not a
   product, and not a lift whose body is a product).

Uniqueness of forms (lemma (i)) is NOT used anywhere in step 2: the case
analysis is on the form that `hNorm` returns for each side, and W2 is applied
to the head normalized pair.

### Not done

`PCUICNormalCertificateRename.v` (needs a renaming lemma for `nf_prod`),
determinism, soundness, the chain collapse and the comparison files are not
adapted; `nf_up_nfUp_inv` has a weaker conclusion and nine later files use
it. Lemma (i) is still unproved. The term level pair of the sixth session
(a function at `Π A (tUp p S Q)` against a raised function at
`tUp p S1 (Π A Q)`) is not examined here: `dn_normal_fun` now carries the
type form `nf_prod ..`, which is an `nfUp`, and the comparison of term forms
at such a type is the next thing to check.

## Tenth session: term level pair, neutral rules, repairs up to the plain comparison file

Work in progress is NOT committed (package not green). It is in
`/home/rocq4lean/metalean-handoff-20261204/r188/prople/wip-cprime2.patch`
(diff against a832ec40f, supersedes `wip-cprime.patch`; apply with
`git apply --exclude=pcuic/PROP_LE_TYPE_EXPLORATION.md`, then add
`theories/Conversion/PCUICChainCtxTransport.v` to the generated
`pcuic/_RocqProject` before `PCUICNormalInjectivity.v`). The full record of
rules and changed statements is in the TO_REVIEW.md part of the patch
(section on Prop <= Type, subsections of the tenth session).

### Step 3a, verdict: term forms agree under the strict `normal_form_eqb`

Compiled as tests in section `OutwardLift` of PCUICNormalDerivationTests.v.

- Lambda. At `Pi A (tUp p S Q)` (`o_f_at_t`): form
  `nfLambda r sA S nA (nfUp p S nQ) nb`. Read at `tUp p S1 (Pi A Q)` through
  `dn_normal_at_up` (`o_f_at_u`): form `nfLambda r sA p nA nQ nb`. Both have
  type index `nfUp p S1 (nfProd r sA p nA nQ)`. `o_lam_eqb` proves that
  `normal_form_eqb` accepts the pair: lambda and application annotations are
  compared by relevance of sorts and by `el_gen`, which erases lifts, and
  `sProp` and `Type` are both relevant. No loosening of `normal_form_eqb`.
- Neutral applied. `o_napp_S = nfApp r sA S (nfRel 1) nA (nfUp p S nQ) narg`
  and `o_napp_p = nfApp r sA p (nfRel 1) nA nQ narg`; `o_napp_eqb` proves they
  are accepted. All four mixes of head type and annotation derive
  (`o_app_t_S`, `o_app_t_p`, `o_app_u_S`, `o_app_u_p`).
- The predecessor's change of the plain `dn_neutral_app` premise to `nf_prod`
  is right: the head type's form comes from `dn_type_prod`, so it is `nf_prod`
  shaped.

### Rules added (both twins, at the end of the inductives)

Design differs from the eighth section sketch: there is NO
`dn_neutral_lower_prod`. The type a neutral is read at never changes, so
`strip_ind_up` and `neutral_types_related` are untouched; each new rule is an
application or spine rule selected by the shape of the head type and the kind
of the annotation's codomain sort.

- N1 `dn_neutral_app_lower`: head at `tUp p S (Pi A' Q')`, propositional
  annotation; result `Q'{0:=a}` at `pB`.
- N2 `dn_neutral_app_up`: head at `tUp p S (Pi A' Q')`, annotation with a non
  propositional codomain sort; result `tUp pB sB (Q'{0:=a})` at `sB`.
- N3 `dn_neutral_app_low`: head at a product at a non propositional sort,
  propositional annotation (a mix missing from the sketch); head type form
  compared with `nfUp (sop sA sB) S (nfProd r sA sB nA nB)`.
- N4 `dn_spine_cons_up`, N5 `dn_spine_cons_lower`: spine twins of N2 and N1
  (the incoming type reduces to `tUp p sT (Pi A' Q')`).

They change the meaning of the assumed `DeepNormalizationIn` through the
certificate inductive; full texts and justification are in TO_REVIEW.md.

### What compiles (with the patch)

Everything in build order up to and including PCUICComputationalNormalSound.v:
PCUICNormalForms (helpers `nf_up_shape`, `nf_prod_shape`, inversions),
PCUICNormalRenaming, PCUICDeepNormal, PCUICNormalDerivationTests,
PCUICDeepNormalDeterminism (determinism with `nf_prod` and the five rules, no
statement changed), PCUICNormalCertificate, PCUICNormalCertificateRename,
PCUICNormalInjectivity (new `out_witness_d`), PCUICProductSortAgreement,
PCUICNormalSound (soundness with the five rules, compiled; six statements
restated), PCUICChainCollapse (`lagree_conv` handles the mixed case of
`type_ctor_inj_out` in both directions; three helper statements gained an
`is_up .. = false` hypothesis), ArityRaise, RaiseJoin, ProductChains,
TowerNormal, PCUICNormalSoundVariance (false lemma `certified_up_core`
removed, `indV_args_sound` extended), PCUICErasedFieldRetyping,
PCUICComputationalNormalSound.

### First red file and remaining list

PCUICComputationalNormalComparison.v, first error at about l.785 in
`comp_deep_type_whnf_strip_up_conv`: the call of the restated
`comp_deep_type_whnf_up_inv` now returns a sum. To do there, following the
certified twins in PCUICNormalSound.v (`deep_type_whnf_strip_up_conv`,
`deep_type_el_up_upper`, each with an outward case built on
`deep_type_out_lift_conv`): split on `nf_out`, use `comp_out_witness` in the
outward case. Then, in that file: the other caller of the inversion (about
l.860), `comp_deep_normal_whnf_prod_inv` and `comp_deep_normal_whnf_lambda_inv`
(conclusions with a literal `nfProd`, restate with `nf_prod` as
`deep_normal_whnf_lambda_inv`), `comp_up_core` (false, remove as
`certified_up_core`; `comp_type_indV_both` as `deep_type_indV_both`),
`comp_indV_args_sound` (add the `nfUp` case), the inductions over plain
derivations (cases for N1 to N5, `comp_neutral_app_inv` first).
Second red file seen in the same package build: PCUICNormalStructuralComplete.v
l.150. Not reached: PCUICNormalComplete and everything after it
(ComparisonSteps, ComparisonInduction, ErasureNormalDeterminism, ...).
Safechecker untouched and unbuilt.

### Hand argument

Nothing in the compiled part is a hand argument. Lemma (i) of the eighth
section (unique forms at a sort) was not needed so far. Completeness for the
five new rules (the checker producing them) is not examined.

## Eleventh session: comp comparison green, structural completeness in progress (W2, design (C'))

Work in progress saved as
`/home/rocq4lean/metalean-handoff-20261204/r188/prople/wip-cprime3.patch`
(diff against a832ec40f; apply with
`git apply --exclude=pcuic/PROP_LE_TYPE_EXPLORATION.md`). Applying it
touches source timestamps, so the first build recompiles pcuic from the
early files (about one hour); the later single file builds are short.

### What compiles

Everything through `PCUICComputationalNormalComparison.v` (last harness
line for that file: no `^Error`, the file was then rebuilt as a dependency
of `PCUICNormalStructuralComplete.vo`). In that file all five items of the
tenth section are done: outward cases through `comp_out_witness`,
`nf_prod` in the product and lambda inversions, `comp_up_core` removed and
`comp_type_indV_both` redone, the `nfUp` case of `comp_indV_args_sound`,
and the cases for N1 to N5 in the plain derivation inductions. The changed
statements are listed in TO_REVIEW.md (eleventh session).

### First red file: PCUICNormalStructuralComplete.v

Compiled part (up to about l.660): the class (a) call sites
(`structural_core_comparison_complete`, `core_conv_var_node_absurd`) use
`type_ctor_inj_prod_free`; `deep_type_whnf_up_cases` (a weak head type
with a lift form is a lift or a product with an outward form);
`deep_type_whnf_lift_core` with a third alternative
`(is_prod B = true) × (nf_out m = true)`; `core_conv_prod_absurd`;
`prod_tail`, `prod_el_parts`; `deep_type_whnf_up_sorts`.

Current first error: `prop_relevance_eq` (about l.664),
"Cannot infer the implicit parameter univ of Sort.to_family": the proof
`destruct s, s'; cbn; intros; try discriminate; reflexivity` needs
`cbn [relevance_of_sort Sort.is_propositional]` or `unfold relevance_of_sort`
instead of the bare `cbn`. The lemmas after it are written and not yet
compiled: `whnf_up_out_body_absurd`, the new `deep_type_whnf_up_core`,
`indV_form_kind0`, `indV_form_kind`, `declared_inductive_same`. The kind lemmas
`kind_change_out`, `prop_leq_eq`, `prop_eqb_eq` before it compile.

Written but never reached by the compiler: the new proof of
`chain_el_comparison_complete_in` (l.920) (three cases:
core form with a product on the right is absurd by
`core_conv_prod_absurd`; product case through `prod_el_parts` and a chain
tail `B' ≡ tUp p sb Q` then `chain_lower`; lift case through
`out_witness_d_whnf` and `chain_raise`) but were never reached by the
compiler; `el_eqb_strict_at_sort` still has its old proof.
`PCUICNormalCaseComplete.v` l.128 uses `deep_type_whnf_lift_core` and
needs the third alternative (absurd by `core_conv_prod_absurd`).

### Lemma (i), `el_eqb_strict_at_sort`: status and proof plan

Not proved. No counterexample found; the statement is believed true under
(C') and the plan below was checked by hand case by case. It fails with
the old proof because `deep_type_whnf_up_core` (the body of a weak head
lift form is a core form) is false under (C'): the body of an OUTWARD lift
`nfUp p S _` may be `nfProd` (a stuck lift of a propositional product by
`dn_whnf_up_prod`, or a product whose codomain has an outward form, by
`nf_prod`) or `nfIndV` (`nf_up` keeps a kind changing lift on a node).

Ingredients (all in the patch unless said otherwise):

1. New `deep_type_whnf_up_core`: the body is not a lift, the two sorts
   differ, the sort is the outer one, the inner sort is propositional when
   the outer is, and the body is a core form or the lift is outward.
2. `indV_form_kind`: the sort stored by `nfIndV i s _ _` has the kind of
   `ind_sort` of the declaration of `i` and is equal to it when
   propositional (from `dn_type_indV`, which stores `ind_sort@[u]`, and
   `nf_up`, which absorbs only kind preserving lifts). Hence one inductive
   never has a form at a propositional and at a non propositional sort,
   and never at `Prop` and at `SProp`.
3. TO WRITE, (ii): if `x` is a form at a propositional sort, `y` a form at
   a non propositional sort and `el_gen sx x sy y = true`, then
   `nf_out y = true`. By induction on `nf_size x`, cases on `x` after
   reduction to weak head forms: `x` a lift (not outward, so core body) or
   a core form: `el_gen_generic` gives the core sort of `y` propositional,
   so `y` is a lift from a propositional sort; `x = nfProd`:
   `el_gen_prod_inv`, then `y` is an outward lift or a real product, and in
   the second case the induction hypothesis on the codomains contradicts
   `nf_out yb = false` (from `nf_prod_nfProd_inv`); `x = nfIndV`:
   `el_gen_indV_inv` and item 2.
4. TO WRITE, (ii'), the mirror: `x` at a non propositional sort, `y` at a
   propositional one, `el_gen` true, then `nf_out x = true`.
5. TO WRITE, body lemma: for a weak head type with form
   `nfUp s s' (nfProd r sa sb xa xb)` and `s` propositional, `s = sb` and
   `xb` is the form at `sb` of some type (the codomain, or the proposition
   under the outward lift of the codomain given by `out_witness_d`).
6. Main proof, cases on the two forms `n` (at `s`) and `m` (at `s'`):
   both lifts: core bodies as before; `nfProd` bodies: both inner sorts
   are the codomain sorts (item 5), equal by `prop_relevance_eq` from the
   relevance test of `el_gen`, and the `nfProd` clause of
   `normal_form_eqb` is the clause of `el_gen` plus the product sort;
   `nfIndV` bodies: item 2 and `declared_inductive_same`.
   One lift, one not: a core body contradicts the sorts as before; an
   outward lift over `nfProd` against a real product contradicts (ii) or
   (ii') on the codomains; over `nfIndV` contradicts item 2.
   Neither is a lift: the old last branch, unchanged.

### Completeness for N1 to N5

NOT examined in this session (PCUICNormalComplete.v was not reached). The
derivation producer has to emit `dn_neutral_app_lower`,
`dn_neutral_app_up`, `dn_neutral_app_low`, `dn_spine_cons_up`,
`dn_spine_cons_lower`; whether the present producer can do so without a
further rule is open.

### Remaining list, in build order

1. PCUICNormalStructuralComplete.v: fix `prop_relevance_eq`, compile the
   lemmas after it, write items 3 to 6.
2. PCUICNormalCaseComplete.v l.128 (third alternative of
   `deep_type_whnf_lift_core`); l.134 applies `hInj` directly and needs
   `type_ctor_inj_prod_free` (the left side is a neutral).
3. PCUICNormalComplete.v: direct `hInj` uses at about l.978 and l.5150
   (class (a), a sort on the left); certified twin determinism about
   l.3663; completeness for N1 to N5.
4. PCUICNormalComparisonSteps.v (l.921 uses
   `deep_type_whnf_product_parts`, now with `nf_prod`),
   PCUICNormalComparisonInduction.v (l.1134, l.1374 need `wfΣ hNorm`;
   l.1920 class (c)), PCUICComputationalNormalCertification.v,
   PCUICNormalValueInjectivity.v (l.109 class (c)),
   PCUICErasureNormalDeterminism.v (l.3695 class (c); helpers l.4601 and
   l.5282 with `nf_prod`), then the rest of pcuic.

### Trust and hand argument

No certificate rule was added in this session; no Axiom, Admitted or
Parameter. Nothing compiled is a hand argument. Hand arguments: lemma (i)
(plan above) and the completeness for N1 to N5 (not examined).

## Twelfth session: lemma (i) proved, twin determinism and producer complete for N1 to N5; first red file is PCUICErasureNormalDeterminism.v

Work in progress patch: `metalean-handoff-20261204/r188/prople/wip-cprime4.patch`
(diff against a832ec40f; apply with
`git apply --exclude=pcuic/PROP_LE_TYPE_EXPLORATION.md`). It supersedes
`wip-cprime3.patch`. The tree was restored to HEAD after saving the patch.

### What compiles (single file harness builds, in build order)

- PCUICNormalStructuralComplete.v: `BUILD OK pcuic (1 compiled) 23:53:43`
- PCUICNormalComplete.v: `BUILD OK pcuic (1 compiled) 00:54:35`
- PCUICNormalValueInjectivity.v, PCUICConstructorObserver.v (class (a) call sites)
- PCUICNormalComparisonSteps.v: `BUILD OK pcuic (1 compiled) 01:16:40`
- PCUICNormalComparisonInduction.v: `BUILD OK pcuic (1 compiled) 01:36:07`
- PCUICNormalCaseComplete.v and the files between, without further change
- PCUICComputationalNormalCertification.v: `BUILD OK pcuic (1 compiled) 01:45:09`

First red file: PCUICErasureNormalDeterminism.v, last build
`FAILED pcuic (1 errors) 01:48:35`, error in `up_code_clash`
("Expected a single focused goal but 2 goals are focused", in the bullet
after `depelim w`).

### Lemma (i): PROVED

`el_eqb_strict_at_sort` compiles with its statement unchanged, by the plan of
the eleventh section: `whnf_form_cases` classifies the form of a weak head
normal type, `el_kind_out_r` / `el_kind_out_l` are lemmas (ii) and (ii')
(an `el_gen` equality between a form at a non propositional sort and one at a
propositional sort forces the former to be outward), `whnf_prod_form_parts`
is the body lemma, then a case analysis. It is no longer a risk.

### N1 to N5: determinism and completeness done, no further rule

- Twin determinism (`normal_derivation_determinism` in PCUICNormalComplete.v)
  has the cases for the five rules, ported from the plain twin.
- The comparison induction (`certified_neutral_whne_bridge`,
  `certified_neutral_comparison_step`, `certified_constant_spine_type`)
  handles the five rules; the internal inductive `whred_instantiate` got two
  constructors for an application at a lifted propositional product.
- The producer `computational_derivation_certification` emits the five
  certified rules from the five plain ones. The head is lowered with
  `type_Lower`, then `chain_product_collapse` on the two products gives the
  chains of the components; for N2 and N4 the result is raised with
  `type_Raise`, the needed `leq_sort pB sB` coming from
  `certification_up_leq`. No further certificate rule was forced.
- All use sites that the eighth section called class (c) in
  PCUICNormalComparisonInduction.v and PCUICNormalValueInjectivity.v turned
  out to have a neutral or core left type, so class (a)
  (`type_ctor_inj_prod_free`) was enough. The only genuine mixed case is in
  `type_product_declarative_comparison_step`, refuted with `el_kind_out_l`.

### Open point found: `up_code_clash` is false as stated

`up_code_clash {Δ t S s1 s2 A1 S2}` says that a weak head normal stuck lift
`tUp s1 s2 A1` cannot have a body with the erasure of a non lift value former
`t` typed at a sort equal to `s2`. With `dn_whnf_up_prod` the body can be a
propositional product, and `t` can be the product at the larger sort whose
codomain is lifted: both have the same erasure. This is exactly
`conv_prod_up_out`, and the two forms agree (`nf_prod` moves the lift
outward), so the erasure theorem is not threatened, but the lemma must get a
product alternative (conclusion `False` replaced by: `A1` and `t` are
products), and its two callers (about l.3346 and l.3623 of the patched file)
must close the product case by comparing forms through
`el_gen_nf_prod_intro` (new, in the same file) instead of by absurdity. This
is the next step and it is a hand argument for now.

### Remaining list, in build order

1. PCUICErasureNormalDeterminism.v: `up_code_clash` and its two callers as
   above; then the statements still mentioning `nfProd` (patched file
   l.3441 of the original numbering, the `nj_normal_whnf` product lemma;
   l.3728; helpers l.4601 and l.5282, to restate with `nf_prod` as was done
   for `type_prod_erasure` and `certification_app_compatible`); the main
   induction needs cases for N1 to N5 (`type_prod_erasure` already compiles
   with `nf_prod`; `out_form_relevance` gives the side conditions).
2. PCUICNormalComparisonEquivalence.v, PCUICTemplateVarianceTests.v and the
   rest of pcuic until `bk.sh pcuic` is green; then template and export.

### Trust and hand argument

No certificate rule added, no change to `DeepTypeCtorInjStatement`,
`deep_type_ctor_agree` or `DeepNormalizationIn`, no Axiom, Admitted or
Parameter, no public theorem restated (`chain_conversion_at_sort` compiles
unchanged). Changed internal statements are recorded, old and new text, in
the twelfth subsection of the Prop <= Type section of TO_REVIEW.md inside
the patch. Everything listed under "What compiles" is machine checked.
Hand arguments: the repair of `up_code_clash` and the remaining cases of the
erasure determinism proof for N1 to N5 (not examined beyond the first error).

## Thirteenth session: pcuic, template and export green; safechecker map

State: commit 5146dda9a contains the sources. `bk.sh pcuic` reports
`BUILD OK pcuic` with 0 `^Error` (198 files), then `BUILD OK template
(34 compiled)` and `BUILD OK export (48 compiled)` with no source change.
Changed statements are listed in TO_REVIEW.md, Prop <= Type section,
"Thirteenth session" (public: `raise_prod_target`, `raise_prod_source`,
conclusion now about `lift_core H`; the rest is internal to
PCUICErasureNormalDeterminism.v).

Erasure determinism: `up_code_clash` was false under (C') and now returns a
product alternative; the pair (stuck lift of a propositional product, product
at the larger sort with outward codomain form) is accepted by
`normal_form_eqb` through `nf_prod` (machine checked in `normal_prod_erasure`
and `normal_up_erasure`). Applications and spines use one rule independent
tail lemma each (`neutral_app_tail`, `spine_cons_gen`) covering N1 to N5.

Safechecker map (one keep-going `bk.sh safechecker`, nothing repaired):
`FAILED safechecker (1 errors)`; 61 of 478 files compiled, 1 failed, 416
are blocked behind it.
- First and only red: `theories/pcuic-typechecker/PCUICSafeConversionElChains.v`
  l.37, `leq_sort_kind` (`leq_sort φ s s' -> sort_kind s = sort_kind s'`),
  "No such contradiction". The statement is false with Prop <= Type; it is
  used at l.71 and l.75 of the same file. This needs a design decision, not a
  proof patch.
- Predicted by grep (not compiled): 11 uses of `raise_prod_target` /
  `raise_prod_source` whose results must now go through `lift_core`
  (TemplateConversionSplitTotality.v:1567, TemplateConversionSplitInferred.v:218,
  UntypedNeutralCompleteness.v:751, UntypedHeadCompleteness.v:820,
  TemplateDirectCheckCompleteness.v:600, TemplateLNKernelTyping.v:4244,
  PCUICRaiseInterpolation.v:160 and 204, TemplateLNKernelConversion.v:11613,
  18749 and 44658); `whnf_conv_sort wfΣ hInj` calls that need the extra
  `hNorm` (TemplateConversionSplitTotality.v:1519 to 1538); 26 files mention
  `nfProd`, the application or spine rules, `lagree` or `dn_whnf_up`.
- `EXPERIMENT_kind`: no source file mentions it any more (only two stale
  lines in the build artifact TemplateConversionFoundations.glob). 24 source
  files are newer than their objects from the earlier patch, among them
  TemplateConversionFoundations.v.

## Fourteenth session: safechecker stage, step 0 (paper) and repair log

Base: d33355879. "Read" means read in the sources, "hand" an argument made
here and not compiled. This first part was written BEFORE any edit of the
safechecker.

### Step 0 (a): consumers of `leq_sort_kind` and `chain_sort_kind`

Read (grep on `safechecker/theories`): `leq_sort_kind` is used only at
l.71 and l.75 of PCUICSafeConversionElChains.v, both inside
`chain_sort_kind`; `chain_sort_kind` has ONE consumer, `product_chain`
(same file, l.418), in the branch where the codomain sorts `sb`, `sb'` are
not `normal_sort_eqb`. There it is used to exclude mixed kinds, so that both
codomain sorts are `sType` and the chain between the two products goes
through `conv_up_Prod` on both sides at a common upper sort.

Replacement (hand): both lemmas are deleted, nothing replaces them as a
statement. `product_chain` keeps its statement and gets a case split on
`Sort.is_propositional sb`, `Sort.is_propositional sb'`:
- both false: the old proof, with the kind premise of `conv_up_Prod`
  discharged by "both sorts are `sType`";
- both true: the sorts are `sProp`/`sProp` or `sSProp`/`sSProp` (equal, so
  this is the `normal_sort_eqb` branch) or `sProp`/`sSProp`; the last pair
  is refuted by `chain_upper_conversion`-style common lower sort, or more
  simply by the weak form `chain_sort_family` below;
- mixed, say `sb = sProp`, `sb' = sType u'`: NEW derivable case. With
  `U` a type sort above `sb'` and `sop sa' sb'`:
  `Π A B` raises to `tUp sProp (sop sa U) (Π A B)`, which is
  `Π A (tUp sProp U B)` by `conv_prod_up_out` (symmetric), then
  `Π A' (tUp sb' U B')` by `conv_Prod` and the conversion of the lifted
  codomains (`chain_conversion_at_sort`, unchanged), then
  `tUp (sop sa' sb') U (Π A' B')` by `conv_up_Prod` (kinds agree: both
  type sorts), then lowers to `Π A' B'`. The two outer sorts `sop sa U`
  and `U` are equal universes (`sort_of_product_up`), so one retyping.
The only kind fact still needed is the weak one: along a chain, being
`sSProp` is preserved (`leq_sort` relates `sSProp` only to itself). I state
it as `chain_sort_family` with `sort_family s := match s with sSProp => 0 |
_ => 1 end` (proof: the old proof of `chain_sort_kind`).

The other "false" lemmas of the earlier scratch work:
- `sort_family_of` (TemplateConversionSplitInferred.v l.695): coarsen to
  two families (`sSProp` against `sProp`/`sType`). Then `sort_join_family`,
  `sort_family_join`, `leq_sort_family`, `eq_sort_family` are all TRUE
  again with their texts unchanged, since `sort_join a b = None` iff
  exactly one of the two is `sSProp`. Their consumer
  `infer_template_conversion_backend_types` keeps its statement.
- `template_sort_join` must mirror `PCUICArityRaise.sort_join` (two added
  cases): the proofs use `change (template_sort_join a b) with (sort_join a b)`.
- `direct_below_propositional` (TemplateDirectInductive.v l.556, equality
  of kinds for a declared sort and a smaller inferred sort): replaced by
  the implication "declared propositional implies inferred propositional"
  (`leq_prop_is_propositonal`). Its consumers: (1)
  `direct_smaller_sorts_below` uses exactly this direction and keeps its
  statement; (2) `direct_prop_elimination_sorts_below` (equality of
  `elim_sort_prop_ind` on declared and inferred sorts) becomes the
  inclusion `ind_eliminations_subset (elim declared) (elim inferred)`;
  (3) `direct_inductive_sorts_below` (the checker's sort test on declared
  sorts implies the test on inferred sorts) keeps its statement by
  transitivity of `ind_eliminations_subset`; (4) the public
  `direct_block_sorts_complete_below` keeps its statement.

### Step 0 (b): the executable side

Template syntax has no `tUp`, so the outward rule is invisible in every
checker input and in every executable comparison of Template terms; it only
appears in the correctness proofs, where the PCUIC elaboration of a
Template term carries lifts. Functions whose behaviour changes:

1. Sort comparison. `template_prepared_leq_sort_dec`
   (TemplateConversion.v l.186) is a decision of the spec `leq_sort`
   written by `destruct s, s'` with `left; exact I` first: with the new
   `leq_sort_` it answers "yes" on `sProp, sType _` with NO source change
   (its comment "relates sorts of the same kind only" is stale). It feeds
   `template_sort_leq`, used by the cumulativity worker
   (`template_cumul_step`, TemplateConversionCumul.v l.103), the LN kernel
   (`cumul_heads_sorts`, TemplateLNKernelConversion.v l.3005 and 4118) and
   the spine interpolant (TemplateDirectCheck.v l.336). `leqb_sort_`
   (common) already has the case. So `P : Prop` used where a `Type` is
   expected is accepted by the sort head rule of the cumulativity check.
2. Sort join. `template_sort_join` (TemplateConversionTwoContexts.v l.322)
   gains `sProp, sType v => Some (sType v)` and the symmetric case
   (inference mode comparison of two terms whose types are `Prop` and
   `Type`: before, "no join", answer false; now compared at the type sort).
3. Erased comparison of a product with lifted codomain and the lifted
   product: nothing executable. Both elaborations erase to the same
   Template product; the identification lives in `normal_form_eqb` /
   `nf_prod` (pcuic, green) and in the chain lemmas (`product_chain`).
4. Least sort. Inference already returns `sort_of_product sA sB`, which is
   `sProp` for a `Prop` codomain; with (1) this least sort is accepted at
   any `Type`. No change.
5. Inductive declarations. `direct_prepared_inductive_sorts` is unchanged.
   It is run on the INFERRED argument sorts; a declaration whose PCUIC
   elaboration declares an argument at a type sort through a lift out of
   `Prop` is inferred at `sProp`, so the checker can allow more
   eliminations than that particular elaboration; soundness is unaffected
   because the checker's own elaboration uses the inferred sorts
   (`direct_constructor_encoding`: `map decl_sort = direct_constructor_sorts`),
   and completeness holds by the inclusion of step 0 (a).
6. NOT changed, flagged: the guard checker compares kinds with boolean
   equality (`PCUICFixShape.v` l.525, 613, 637:
   `Sort.is_propositional .. == Sort.is_propositional ..`) and
   `TemplateLNNatShortcut.v` tests `negb (Sort.is_propositional s)`. These
   are run on what the checker infers; they cannot reject an input that
   was accepted before (see below), but a fixpoint whose branches mix a
   proposition used at a `Type` may be rejected: possible incompleteness
   on NEW inputs only, to be confirmed by the completeness proofs.

Rejection of currently accepted inputs (hand): the two behaviour changes
are monotone (`leq` false to true on one pair of sort shapes, `join` none
to some on the same pairs). An answer of the sort comparison is consumed
negatively in one place, `direct_spine_interpolant` (TemplateDirectCheck.v
l.336: keep the inferred sort `X` if it is below the expected `A`, else
`A`): on `Prop` against `Type` it now keeps `Prop` where it kept `Type`;
before the change that input was then rejected by the final comparison
(`Prop` against `Type` had no relation), so no accepted input changes.
I found no input accepted before and rejected now.

Statements against the spec: soundness is existential over the
elaboration ("accepted implies some annotated derivation"), completeness
is "the erasure of every derivable PCUIC judgment is accepted". With the
feature both keep their texts; the new derivations (lifts out of `Prop`,
`conv_prod_up_out`) enlarge the completeness obligation, which is where
the repairs are expected.

### Step 0 (c): counterexample hunt (soundness), hand

- `F : Set := forall A : Prop, A`. Checker: body type inferred `sProp`
  (`sort_of_product`), `leq_sort sProp (sType Set)`: accepted. Spec:
  `tUp sProp Set (Π A:Prop. A) : tSort Set` by `type_Up`. Derivable.
- A function `f : Π D. B'` with `B'` a proposition, expected at
  `Π D. A'` with `A'` a type whose erasure is convertible to that of `B'`
  (for instance a constant `c : Type := True`): the worker recurses under
  the product and accepts by erased conversion. Spec: `A'` reduces to
  `tUp sProp s True`, `Π D (tUp sProp s True)` is
  `tUp sProp (sop sD s) (Π D True)` by `conv_prod_up_out`, and `f` is
  retyped by `type_Up`. Derivable, and this is exactly the rule's purpose.
- `Prop : Prop`: the type of `tSort sProp` is `tSort (super sProp)`, a
  type sort, and `leq_sort (sType _) sProp` is still `False`. Rejected.
- SProp target: `leq_sort sProp sSProp`, `leq_sort sSProp (sType _)` and
  the join with `sSProp` are unchanged. Rejected.
- `sort_of_product` with a `Prop` codomain used at a `Type`, then
  eliminated: an inductive `I : Prop` with one constructor
  `c : (forall A : Prop, A) -> I`. Inferred argument sort `sProp`, all
  propositional, large elimination allowed, as in Rocq. If the user wrote
  the argument at a type sort, Template syntax cannot express it (no
  lift), so the checker still sees a proposition; the elaboration it
  returns declares `sProp`. Sound. An argument that is a proposition only
  after unfolding a constant declared in `Type` is inferred at the type
  sort: conservative.
- `elim_sort_prop_ind` reads stored sorts: in a `tCase` the checker reads
  the stored `ind_kelim` of the environment, never recomputes it, and the
  stored value was validated at declaration time against the elaboration's
  own sorts. The return sort of the predicate is inferred (least), the
  result is lifted outside the match. No gap found.
- Universe polymorphism: `leq_sort sProp (sType u)` is `True` for every
  `u` and every constraint set, and instantiation preserves the shape of a
  sort (no sort variables in this tree; read:
  `subst_instance_arity_relevant`). A check accepted at a polymorphic
  declaration stays derivable at every instance.
- Two types with the same erasure and different kinds, for instance
  `id Prop P` and `id Type0 P`: the erasures differ in the argument
  (`Prop` against `Type0`), the comparison rejects unless `id` unfolds, in
  which case both sides reduce to `P` and the spec has the chain.

Verdict of step 0: no soundness problem found; no public root theorem is
expected to change; the repair proceeds. All of (b), (c) is a hand
argument; the machine check is the recompilation of the unchanged
soundness and completeness statements.

### Repair log (fourteenth session): NOT green, stopped on a design point

State: the tree is restored to d33355879 for safechecker; the work is in
`/home/rocq4lean/metalean-handoff-20261204/r188/prople/wip-safe1.patch`
(`git diff d33355879 -- safechecker`, 37 files, +1219 -168, no new file;
apply with `git apply`). With the patch, 447 of 478 files compile. No
Axiom, Admitted, Parameter or Extract Constant was added; the texts of
`DeepTypeCtorInjStatement`, `deep_type_ctor_agree`, `DeepNormalizationIn`,
the spec rules and the certificate rules are untouched.

FIRST RED FILE (with the patch):
`safechecker/theories/template-cumulativity-checker/TemplateConversionPrincipalReaders.v`
l.665, `template_lagree_product_shape`
(`lagree Γ (tProd na sa sb A B) H -> {nb sc sd D E & H = tProd nb sc sd D E}`).
It is FALSE under `conv_prod_up_out`: `lagree_prod` only gives
`lift_core H = tProd ..`, and `H` can be the stuck lift
`tUp sProp S (tProd ..)`.

This is not a script repair. The consumer
`template_principal_product_exposure` (l.670: a term with two types, one
of them a product, has an inferred type that weak head reduces to a
product) is false too: a variable `h : tUp sProp S (tProd na sA sProp A Q)`
is typable at the product `tProd na sA s'' A (tUp sProp s'' Q)`. Such a
head is reachable from Template input, for instance `x : id Type1 F`
with `F := forall A : Prop, A` (the elaboration lifts `F` in the argument
of `id`), then `x P`. Hence `template_principal_app_source`,
`template_principal_spine_source` and
`Theorem template_principal_source_exists` (every certified neutral has a
`template_principal_source`) fail for the present inductive
`template_principal_source` (l.49), whose application constructors demand
`C.whred Σ Γ T (tProd ..)`.

Design needed (NOT done, to be decided before resuming):
1. new constructors of `template_principal_source` and
   `template_principal_spine` exposing a product through a stuck lift
   (`C.whred Σ Γ T (tUp p S (tProd nb sc pB D Q))`; result `Q{0:=a}` when
   the annotated codomain sort is propositional, `tUp pB sb (Q{0:=a})`
   otherwise, as in `dn_neutral_app_lower` / `dn_neutral_app_up` and the
   two spine twins);
2. a third case of `principal_exposure` (l.244) or a statement through
   `lift_core`, since the certificate type and the source type then
   differ by a lift of a non inductive;
3. matching fields in `Record template_reader_model` (l.117). On the
   Template side they should be provable with no executable change: the
   translation erases lifts, so `trans (tUp p S (tProd nb sc pB D Q))` is
   the Template product and `trans (tUp pB sb X) = trans X`. This is
   exactly where "the outward rule is invisible in Template syntax" has
   to be PROVED. Instances to extend: `template_split_reader_model`
   (TemplateConversionSplitNeutrals.v l.1354), `staged_principal_reader_model`
   (TemplateStaged.v l.2413), three in TemplateLNKernelConversion.v
   (l.19181, 19270, 42530), `template_trace_model`;
4. the two absurd bullets written in the patch for the twin rules in
   `template_model_reader_in_context` and
   `template_model_spine_reader_in_context` become real cases; other users:
   TemplateConversionSplitValues.v l.2963, 3014, 3034, 3325,
   TemplateConversionSplitTotality.v l.591, TemplateStaged.v l.2465 to 2530.
No public root theorem has been seen to need weakening so far, but this
point decides it for the Template checkers, and it is not reached yet.

Remaining files (stale with the patch, in build order; most are only
downstream of the red file, the known real sites are marked):
TemplateConversionPrincipalReaders (RED), TemplateConversionSplitTotality
(`raise_prod_target` l.1567, `whnf_conv_sort` needs `hNorm` l.1519 to
1538), TemplateConversionSplitTypes (direct `hInj` l.2611),
TemplateConversionSplitValues (two `positive_head_tags_agree` calls
already patched, not compiled), TemplateConversionSplitInferred and
TemplateConversionTwoContexts if rebuilt (`template_sort_join`,
`sort_family_of`: planned in step 0 (a), NOT yet edited; they compiled
because nothing upstream forced the false lemmas yet: check),
TemplateConversionSplitMovable l.229 (`tower_prod_whnf` is a sum now),
TemplateDirectArityCheck, TemplateDirectArityCheckCompleteness,
TemplateNatZeroHead, TemplateNatSuccessorNumeral,
TemplateDirectCheckCompleteness (`raise_prod_*` l.600), TemplateDirectInductive
(`direct_below_propositional`, plan in step 0 (a), not edited),
TemplateDirectInductiveCorrectness, TemplateStaged,
TemplateNestedPositivityLinks, TemplateNestedPositivitySoundness,
TemplateKernelView, TemplateNestedInductive, TemplateNestedKernel,
TemplateNestedPositivityTests, UntypedCompletenessSteps,
UntypedConversionSoundness, UntypedFixSoundness, UntypedMovableInductives,
UntypedMovableConstructors, UntypedGlobalCompleteness,
UntypedHeadCompleteness (`raise_prod_*` l.820), UntypedNeutralSoundness
(direct `hInj` l.218), UntypedNeutralCompleteness (l.751),
UntypedRecordCompleteness, UntypedRecordSoundness,
TemplateLNKernelConversion (`raise_prod_*` l.11613, 18749, 44658;
`chain_prod_core_absurd` l.35619, 50994; `tower_prod_whnf` l.43798),
TemplateLNKernelTyping (l.4244), TemplateLNInductiveArities, then the
pipeline package. The mass replacement
`type_ctor_inj_X hInj` to `type_ctor_inj_X wfΣ hNorm hInj` (about 27 sites)
guessed the local names and is unverified in the files above.

Correction of step 0. Two claims above were wrong or incomplete:
- (a) the kind lemmas were not deleted: `sort_kind` was made coarse
  (SProp 0, Prop and Type 1) and `leq_sort_kind`, `chain_sort_kind` keep
  their texts;
- (b) "the erased comparison is not executable" holds for the Template
  checkers only. The PCUIC view checker (pcuic-typechecker, terms with
  `tUp`, with a totality proof) needed EXECUTABLE changes, all in
  PCUICSafeConversionView.v unless said otherwise:
  1. `recursive_computational_head_body`: a lift of a product steps
     inside the product only when the two sorts have the same kind;
  2. `guarded_whnf_head_using`: a lift of a product out of the
     propositions is recognized as a whnf (`dn_whnf_up_prod`);
  3. `el_dispatch`: dispatches on `is_prod (lift_core X)`; two sides whose
     cores are products are compared after peeling the stuck lift
     (new measure lemma `el_side_peel`), instead of being rejected;
  4. `try_origin_head_rejection`: a product against a lift is no longer
     rejected by head tags;
  5. new stage `try_origin_mixed_optional` (after the head rejection in
     `try_origin_value_heads`): a product against a lifted product at a
     sort is decided by the chain comparison, with totality lemma
     `try_origin_mixed_optional_total` and a new field `stopped_mixed`;
  6. PCUICNormalization.v: the normalizer returns `nf_prod` forms and
     tests the head type of an application against `nf_prod`. Open: it
     only accepts a head whose type is a raw product, so it may be
     incomplete on the twin application rules (not examined).
  These are all behaviour changes on terms containing a lifted product
  only; no input accepted before was seen to be rejected.

Changed statements in the patch (to be copied into TO_REVIEW.md when
the package is green; none is a public root theorem):
- ElChains `sort_kind`: `sType _ => 2` became `sType _ => 1`.
- ElChains `chain_prod_core_absurd`: `is_prod W <> is_prod Z` became
  `is_prod (lift_core W) <> is_prod (lift_core Z)` (old one false).
- ElChains `chain_cores`: hypothesis `is_prod W = false` became
  `is_prod (lift_core W) = false`.
- ElChains `stuck_lifts_conversion`: same text, now after
  `Context hComp` (extra section argument).
- ElChains new: `is_prod_core_false`, `whnf_up_prod_kinds`,
  `whnf_up_prod_source`, `same_sort_family`, `product_chain_lifted_kind`,
  `product_chain_out`. `product_chain`, `product_chain_lifted`,
  `deep_type_core`: statements unchanged, new proofs (mixed kinds
  through `conv_prod_up_out`).
- PCUICConversionCongruence `prod_components_conversion_inverse` and View
  `sort_conversion_universe_agreement`, `reject_disagreeing_types`: same
  text, now depend on the section variable `hNorm`.
- View `el_cores`: new parameter `cX : is_prod (lift_core X) = false`.
- View `positive_normal_head_tag`: conclusion gains the disjunct
  `source_head_tag t = 2 /\ form_head_tag n = 8`.
- View `positive_head_tags_agree`: new hypothesis `unmixed` excluding the
  tag pairs (2,8) and (8,2).
- View new: `nf_prod_eqb_codomains`, `el_side_peel`,
  `try_origin_mixed_optional`.
- HeadComparison `try_origin_head_rejection_total`: new hypothesis
  `unmixed` (boolean form). `failed_head_tags_agree`: conclusion became
  equal tags or the pair (2,8) or (8,2). `tower_head_total`: new
  hypothesis `up_core C = tSort l`. New `try_origin_mixed_optional_total`.
- HeadProgress `ordinary_body_up_prod`: new hypothesis
  `Sort.is_propositional s = Sort.is_propositional s'`.
- AttemptTotal record `value_dispatch_stopped`: new field `stopped_mixed`.
- PCUICNormalization `normalize_term_function`,
  PCUICNormalizationCompleteness `normalize_application_neutral_success`,
  PCUICNormalizationCertificateTypes `certified_inferred_product_cache`:
  `nfProd ..` became `nf_prod ..`.
- PCUICCertifiedNormalComputation new: `el_nf_prod_unfold`,
  `computational_lift_prod_type`.
- TemplateConversionHeadRanks `template_wrap_frame_stops`: the shape
  hypothesis also excludes `tProd`.
- PCUICNativeTypingPositivityTests: new
  `native_conv_prod_up_out_constructor_positive`, indices from 37 shifted.
- Statements unchanged with new proofs: `product_codomain_raise`
  (Foundations), `disagreeing_type_formers_refuted`,
  `value_former_neutral_refuted`, `el_dispatch_total`,
  `positive_dispatch_not_stopped`, `certified_deep_derivation_computation`
  (five twin bullets), the `retained_*_requests` lemmas (twin bullets).

Not done: `bk.sh pipeline`, step 2 (chain.sh i66 i65, new tests). Build
tips: the safechecker makefile is `Makefile.safechecker`; the Rocq MCP
does not load here (Dynlink error), goals are read with a `Show.`
sentence in the build log; new certificate cases go in extra bullets at
the end of an induction, never in a trailing `all:`.

## Fifteenth session: principal readers done, safechecker red in one file

State: tree clean at the commit of this note; the work is in
`/home/rocq4lean/metalean-handoff-20261204/r188/prople/wip-safe2.patch`
(`git diff d33355879`, 49 files, applies to this commit with `git apply`;
it contains `wip-safe1.patch`). With it `bk.sh safechecker` has exactly ONE
`^Error`:

    File "./theories/template-typechecker/TemplateLNKernelConversion.v", line 22399, characters 9-10:
    Error: This proof is focused, but cannot be unfocused this way

(lemma `ranked_nonproduct_simple_heads`). Every other safechecker file
compiles, except the files that import TemplateLNKernelConversion
(TemplateLNKernelTyping, TemplateLNInductiveArities, TemplateLNEnvironment,
TemplateLNReferenceLeaves, TemplateLNConstantCheck, TemplateLNNatShortcut,
TemplateLNConversionTests), which were not attempted. TemplateStaged, all
Untyped*, all Split*, the Direct* and the nested positivity files are
green. No Axiom, Admitted, Parameter or Extract Constant was added.
Leftover of the fourteenth session still in the patch: a harmless `Show.`
at PCUICSafeConversionAttemptTotal.v l.439 (remove it at the next full
rebuild).

### Task 1: design adopted for the principal readers (machine checked)

- `template_principal_source` has two new constructors,
  `principal_application_lower` and `principal_application_up`: the type of
  the head reduces (`C.whred`) to `tUp p S (tProd nb sc pB D Q)`, a
  `C.whnf` witness of that stuck lift is stored, and the result type is
  `subst0 [a] Q` when `Sort.is_propositional sb = true`, respectively
  `tUp pB sb (subst0 [a] Q)` when it is `false` (certificate rules N1, N2).
  `template_principal_spine` has the twins `principal_spine_cons_lower`
  and `principal_spine_cons_up` (branching on
  `Sort.is_propositional a.(aa_scod)`).
- `principal_exposure` keeps its two cases: in N1 and N2 the certified
  type and the source type coincide by `whnf_reduct_unique`.
- `Record template_reader_model` has four new fields, `reader_cons_lower`,
  `reader_cons_up`, `reader_app_lower`, `reader_app_up`, whose head premise
  is `reader_head Γ T (tUp p S (tProd nb sc pB D Q))`. All instances
  (`template_split_reader_model`, `staged_principal_reader_model`, the two
  carrier readers and the rebased reader of TemplateLNKernelConversion,
  `template_trace_model`) prove them with the proofs of `reader_cons` and
  `reader_app`: `trans` erases `tUp` (PCUICToTemplate.v l.28), so the
  Template request is the same. No executable function is touched by this.
- The false lemmas `template_lagree_product_shape`,
  `template_principal_product_exposure`, `template_principal_app_source`
  and `template_principal_spine_source` are deleted (they had no user
  outside the file). `template_principal_source_exists` builds the source
  of a fixpoint application from the certified spine
  (`template_spine_principal_source`, `template_principal_mkApps`).
- Views that exposed a product keep exposing one, but the reduction may
  end at a term `W` with `trans W = trans (tProd ..)`: for the "up" twin
  the product is `tProd na sA scod A (tUp pB scod Q)` at sort
  `sort_of_product sA scod` (`cod_raise_out`), for the "lower" twin the
  core product at sort `p` (`type_Lower`).

### Executable changes

- `template_sort_join` (TemplateConversionTwoContexts.v, used by
  `template_join_step` of the Template split checker) gained the two mixed
  cases `sProp, sType v => Some (sType v)` and
  `sType u, sProp => Some (sType u)`, mirroring `PCUICArityRaise.sort_join`
  (anticipated in step 0 (a) of the fourteenth session).
- No other executable Template or LN function changed. No root theorem was
  restated so far (the LN root theorems are not reached yet).

### Changed statements in the patch (beyond the fourteenth session list)

All internal unless said otherwise.
- PrincipalReaders: the inductives and the record above; new
  `template_principal_mkApps`, `template_spine_principal_source`; four
  lemmas deleted (above).
- SplitNeutrals: `Record template_split_spine_view` (new fields
  `spine_product_sort`, `spine_end`, `spine_stop` on the end,
  `spine_end_trans`; product typed at its own sort); new
  `Record template_split_application_step` replacing
  `template_application_certificates` in
  `template_split_retained_application`, which takes a new first argument
  `wfΣ`; new `template_stuck_lift_lower`, `template_stuck_lift_up`.
- SplitValues: `ordinary_walk_cons` (end term `W`, stop witness, `trans`
  equation, product sort, bound `csize red + csize stop < bound`);
  `Record template_split_ordinary_step` likewise.
- SplitTotality: new `template_lifted_product_chain` (a stopped type whose
  lift core is a product is Chain related to a product with the same
  Template translation). `template_backend_reader_product`,
  `template_backend_reader_sort`, `template_backend_reader_inductive`
  keep their statements.
- SplitTypes: `template_split_inductive_conversion_iff` takes `hNorm`.
- SplitInferred: `sort_family_of` has two families (Prop with Type, SProp);
  the step lemmas `template_join_step_complete`,
  `template_cumul_step_complete`, `template_cumul_step_total` take the
  induction hypothesis `forall m, nf_core_size m < nf_core_size n -> goal m`
  instead of the `nfProd` shaped one (the three theorems keep their
  statements, by strong induction on `nf_core_size`); new
  `nf_core_size_nf_up`, `nf_core_size_nf_prod`, `product_core_parts`.
- UntypedHeadCompleteness: `product_normal_parts` concludes
  `n = nf_prod ..`; `form_prod` also accepts `nfUp _ _ (nfProd ..)`;
  `whnf_form_shape` takes `unlifted t`; field `case_neutral` of
  `untyped_head_case_obligations`, `nonproduct_not_upA`,
  `neutral_case_goal`, the `top` hypothesis of `eta_descent` and the
  hypothesis in UntypedRecordCompleteness l.283 say
  `lift_core H <> tProd ..` instead of `H <> tProd ..`.
- UntypedNeutralCompleteness: `whnf_up_inner` has a fourth case (the body
  of a stopped lift may be a product).
- TemplateDirectInductive: `direct_below_propositional` is the implication
  `is_propositional s = true -> is_propositional r = true`;
  `direct_propositional_sorts_below` likewise;
  `direct_prop_elimination_sorts_below` is the implication between the two
  `ind_eliminations_subset` facts (new argument `kelim`).
  `direct_block_sorts_complete_below` (public) is unchanged.
- TemplateLNKernelConversion (Local lemmas): `encoded_cumul_progress_step`
  and `encoded_cumul_complete_step` take the `nf_core_size` induction
  hypothesis.
- Statements unchanged with new proofs (twin bullets, `lagree` case order
  prod, core, var, `type_ctor_inj_prod_free` with an explicit freeness
  proof instead of the direct `hInj`): SplitMovable
  `template_split_arity_side` (`tower_arity_whnf`), DeltaFreeQuotSoundness
  `up_not_quot`, `arity_not_neutral`, UntypedRecordSoundness
  `raise_prod_split`, UntypedNeutralSoundness `up_not_ind`,
  UntypedCompletenessSteps `lift_core_whnf`, `values_complete`,
  UntypedNeutralCompleteness `spine_certificates`, `eta_descent` (new eta
  step below a stuck lift of a product), UntypedFixCompleteness
  `spine_arg_certificates`, `fix_spine_certificates`,
  TemplateDirectCheckCompleteness `direct_product_view_accepts`,
  `direct_projection_accepts`, PCUICNestedPositivityNormalization
  (`nested_positive_size_nf_prod`), and in TemplateLNKernelConversion
  `counted_product_carrier`, `coupled_certified_product_progress`,
  `coupled_inductive_chain`, `coupled_ordinary_inductive_agreement`,
  `coupled_inductive_argument_bounds`, `neutral_core_certificate`,
  `stopped_raised_product_erasure`, `simple_type_head_chain`,
  `ranked_sorted_whnf_transport`.
- The mass replacement `type_ctor_inj_X wfΣ hNorm hInj` was checked by
  compilation at every site reached (all files but the LN ones after
  l.22399).

### The blocker: head dispatch of the LN completeness proof

`ranked_nonproduct_simple_heads Γ lhs rhs` (l.22378) assumes
`isProd lhs && isProd rhs = false` and derives that the lift cores are not
both products. This is false now: a stopped head may be
`tUp p S (tProd ..)` (`dn_whnf_up_prod`), which is not `isProd` although
its core is a product and its Template translation is a product. The same
dispatch on `PCUICAstUtils.isProd l && PCUICAstUtils.isProd h` is used
from l.21816 to l.56163 (`ranked_rigid_sorted_heads` l.27898 and about 40
statements: the `= false` side at l.27931, 30172, 34142, 35286, 35319,
35528, 39602, 41901, 45757, 45851; the `= true` side at l.28206, 28256,
28425, 29744, 30139, 35400, 36154, 36246, 36331, 36374, 36494, 39613,
42099, 42159, 45906).

The executable checker needs no change (hand argument): it sees the erased
terms, so on a stuck lift of a product against a product (or two stuck
lifts) it runs the product comparison, which is what `lagree_prod` asks
(domain chain, codomain chains of the cores). The proof must follow:
1. dispatch on `isProd (lift_core l) && isProd (lift_core h)` everywhere
   (including `ranked_rigid_sorted_heads`), so that the "non product"
   side keeps its proofs;
2. on the product side, each lemma that does
   `destruct l; try discriminate products` gets `tUp` cases. They cannot
   be reduced to the plain case by replacing the head: the product with
   the lift pushed into the codomain is only Chain related to the stuck
   lift (different sort when `sort_of_product sA S <> S`), not convertible
   at the same sort, and these lemmas carry `convSpec0 a l (tSort u)`,
   `deep_type_whnf` certificates and rank bounds
   (`case_product_children_fit`, `nf_core_size`) that are read off the
   product certificate. Each of them (`ranked_ordinary_product_children`,
   `ranked_sorted_progress_or_wait` with the constructor
   `sorted_path_product`, `counted_product_heads_progress`,
   `counted_split_product_residual`, `ranked_case_product_endpoints`, and
   the ones behind l.36154 to 45906) has to be restated on the lift core
   (typing through `lift_core_typing`, relation through
   `lift_core_chain`, observation through `trans_lift_core`, certificate
   through `deep_type_whnf_up_cases` / `deep_type_whnf_lift_core`).
   Tools ready: `related_at_heads`, `sorted_related_chain`,
   `template_lifted_product_chain`, `coupled_residual_answer` and
   `carried_head` depend on heads only through `quote Γ _`, hence through
   `trans`.
This is a redesign of the product side of the LN completeness proof, not
a local repair; it was not started. Whether the public LN theorems keep
their statements is expected (no executable change) but not yet checked.

### Remaining list

TemplateLNKernelConversion from l.22399 (the dispatch above; the known
later sites `chain_prod_core_absurd` about l.35619 and 50994,
`tower_prod_whnf` about l.43798, `raise_prod_*` about l.44658),
TemplateLNKernelTyping l.4244, TemplateLNInductiveArities and the other
LN files, then task 3 (TO_REVIEW.md, `bk.sh pipeline`, `chain.sh i66
i65`). Build tips: one rebuild of TemplateLNKernelConversion up to l.22399
takes about five minutes; `chain_lagree` results must be destructed with
explicit patterns (order prod, core, var); Ltac definitions cannot name
run time hypotheses (pass the names as arguments); `Show.` prints only
focused goals.

## Set model stage, session one: design check negative, stopped before any source change

State: branch `explore/prop-le-type-spec`, no setmodel source touched, `setmodel`
NOT rebuilt on this branch (still stale against the new common/pcuic, so there
is no "first red file" yet). The only new file is a scratch outside the tree,
`/home/rocq4lean/metalean-handoff-20261204/r188/prople/AczelCheck.v` (copy of
`Aczel.v` plus three lemmas, compiles against the existing Core set theory
objects). No `wip-model1.patch` was written since the diff is empty.

SProp precondition: `leq_sort_` (common/theories/Universes.v) has the cases
`sSProp, sSProp | sProp, sProp => True`, `sProp, sType _ => True`,
`sType u, sType u' => leq_universe u u'`, everything else `False`. SProp <= Type
is not derivable. Nothing on the SProp side of the model was touched.

### Outcome of the design check (plan step 0)

The plan was to replace graphs by Aczel's encoding for non propositional
products and to repair the three "the value is ∅, hence the position is
propositional" families (`dead_spine`/`close_prop`, `uncn_lambdas`,
`typed_singleton_unfold`). Reading the clients showed that the graph layer
provides a second, more basic fact, and that this one is used in genuinely
non propositional positions:

    lam A' f ∈ setPi n A B  ->  a ∈ A  ->  a ∈ A'        (domain recovery)

Clients (all in the unconditional route, none in Legacy only):

- Core/ModelSound.v, case `conv_beta`, branch where both sorts are non
  propositional: `lam_node_dom` turns `⟦a⟧ ∈ ⟦A⟧` (node annotation) into
  `⟦a⟧ ∈ ⟦A'⟧` (the lambda's own annotation) before `app_lam`. The rule
  `conv_beta` of PCUICCumulativitySpec.v has the premises `a : A` and
  `tLambda na' sA' sB' A' B' t : tProd na sA sB A B`, and neither `a : A'`
  nor `A ≡ A'`.
- Core/ModelSound.v `spine_pi_lam` (quotient rules `conv_quot_lift`,
  `conv_quot_ind`): node annotations against the declared telescope.
- Inductive/ModelFix.v `uncn_lambdas` through `lam_dom`: lambdas of a fix
  body against the `relprods` products of the fix type.
- Guard/ModelNestedFix.v `typed_singleton_unfold`.

Over the Aczel layer domain recovery is false, and so is the semantic
statement of the `conv_beta` case. Machine checked in `AczelCheck.v`:

    Lemma foreign_beta_hyps :
      alam ∅ (fun _ => oneS) ∈ aPi oneS (fun _ => 𝒫 oneS) ∧
      (∀ x ∈ oneS, oneS ∈ 𝒫 oneS) ∧ ∅ ∈ oneS.
    Lemma foreign_beta_false :
      aapp (alam ∅ (fun _ => oneS)) ∅ ≡ (fun _ : ZFSet => oneS) ∅ -> FalseS.
    Lemma lam_dom_false :
      (forall A B D f x, alam D f ∈ aPi A B -> x ∈ A -> x ∈ D) -> FalseS.

Read syntactically: `fun (x : Empty) => True` and `fun (x : Unit) => False`
both denote ∅, and ∅ is an element of the interpretation of `Unit -> Prop`.
So every semantic induction hypothesis of the `conv_beta` case holds for the
node `tApp _ Unit Prop (fun (x : Empty) => True) tt`, and its conclusion
(value `True`, that is `oneS`) fails, the application being ∅. The instance
is not derivable in PCUIC (presumably), but the soundness induction only has
the semantic hypotheses.

### It is not specific to Aczel's encoding (hand argument, not machine checked)

Take any interpretation with
(i) proofs of propositions interpreted by ∅ (the interpretation shared by Prop
and SProp, which the constraint asks to keep),
(ii) `conv_prod_up_out` sound with the lift as the identity,
(iii) lambda extensional in its domain and body (needed for the congruence
rule),
(iv) beta for well annotated redexes.
Then `fun (x : Unit) => I`, annotated with codomain `tUp Prop s True`, lies in
`⟦Π Unit (Up True)⟧ = ⟦Up (Π Unit True)⟧ = {∅}`, hence `lam 1 (fun _ => ∅) = ∅`,
which is also `⟦fun (x : Unit) => False⟧` since `⟦False⟧ = ∅`. In the same way
`lam ∅ f = lam ∅ (fun _ => ∅) = ∅` for every `f`. So
`⟦fun (x : Empty) => True⟧ = ⟦fun (x : Unit) => False⟧ ∈ ⟦Unit -> Prop⟧` and
beta with foreign annotations has a false semantic instance. More generally
`⟦Π A (Up True)⟧ = {∅}` for every `A`, so no semantic injectivity of product
domains can hold in a model of the rule, whereas graphs had it for free.

Ideas considered and discarded: a hybrid encoding recording the domain (then
the rule is false, see `current_differs`); a semantic principal type invariant
carried through `type_Conv` (conversion soundness only gives equality of
sets, which forgets the domain); universes à la Tarski (the rule is false on
codes unless codes are quotiented, and then injectivity of codes fails for
the same reason; this would also be a rewrite of the whole model); changing
the interpretation of Prop only (loses impredicativity as it is proved today
and rewrites the propositional layer).

### What is needed, and why this session stopped

The soundness of `conv_beta` as stated needs a syntactic fact: from
`tLambda na' sA' sB' A' B' t : tProd na sA sB A B` and `a : A` obtain
`a : A'` (product domain injectivity up to lifts). In pcuic this exists only
as the ASSUMED `DeepTypeCtorInjStatement` (constructor `dtca_Prod`,
Conversion/PCUICNormalInjectivity.v). The unconditional consistency theorems
do not depend on it today (in setmodel it is mentioned in Legacy/Pipeline
only). The task rules say: no pcuic edit, no weakening of a public theorem,
stop if a pcuic side fact is missing. Hence the stop.

Alternatives, all respecting "Prop only, not SProp" (none touches the SProp
side of the model), for a decision:

A. Spec change in pcuic: add to `conv_beta` the premise `Σ ;;; Γ |- a : A'`
   (or domain agreement `A ≡ A'`), and the analogous agreement of the fix
   body lambdas with the fix type and of quotient spine annotations with the
   declared type. With `a ∈ ⟦A'⟧` the Aczel beta `aapp_alam` applies and the
   case closes. Cost: every producer of `conv_beta` in pcuic, template and
   safechecker must supply the premise, which for the checkers is again
   injectivity of products, now needed on the pcuic side (reduction of an
   ill annotated redex). Not attempted, not sized.
B. Keep the spec, make the consistency theorems conditional on a product
   domain injectivity statement. This weakens the public theorems and the
   statement is itself only assumed. Not recommended.
C. Give up `conv_prod_up_out` (keep Prop <= Type with the always stuck lift
   on products, the state before the outward rule). Then graphs can stay,
   `tUp` is the identity on values of sorts, `Π A (Up Q)` and `Up (Π A Q)`
   are simply different sets, and the model change reduces to sort inclusion
   lemmas (`leq_sort_propositional`, `lvl_product_up`, `conv_case_up`) plus
   the kind premise of `conv_up_Prod`. This looks proportionate for the
   model, but undoes the reason the rule was introduced (see "Outward lift
   rule and Aczel encoding"). Not checked in detail: `type_Lower` from Type
   to Prop on a lifted product would still need the lift to be reflected.
D. Restrict the rule so that it is semantically an equation between graphs.
   I found no such restriction: `setPi n A (fun _ => oneS)` is the set of
   total graphs into `oneS`, a singleton whose element is not ∅ unless `A`
   is empty, while proofs are ∅.

Not examined, because the stop came before: whether `dead_spine`,
`close_prop`, `empty_not_pi` (the "∅ value means propositional" family) can
be restated from sort annotations alone. They become moot under A only if
the annotations agree; they are still needed for the quotient rules.

## Option A, session one: domain agreement in beta (design and sizing)

Starting point: 330c41d53. With the Aczel encoding of functions the model
has no domain recovery (`lam_dom_false` in the scratch `AczelCheck.v`), so
every client of it needs the agreement of the two annotations as a premise.

### Sizing: producers of `conv_beta`

Direct uses of the constructor outside the specification file:

| site | relation between `A` (node) and `A'` (lambda) |
| --- | --- |
| pcuic `PCUICNatContinuations.v` (1) | syntactic equality |
| pcuic `PCUICAnnotatedBeta.v` (1) | syntactic equality |
| pcuic `Conversion/PCUICNormalSound.v`, `normal_eta_expansion_conv_gen` (1) | syntactic equality |
| pcuic `Conversion/PCUICNormalSound.v`, `normal_app_codomain_transport` (1) | relaxed; `A'` is the domain of the right node, in a context `Δ` related to `Γ` by `normal_ctx_bridge`; no assumed statement in scope |
| pcuic `Conversion/PCUICComputationalNormalSound.v`, `beta_step_comparison_injective` (1) | relaxed; a `Chain` from `chain_product_collapse`, which uses `DeepNormalizationIn` and `DeepTypeCtorInjStatement`, both already hypotheses there |
| safechecker `TemplateLNReduction.v`, `TemplateNatWorkerConversion.v`, `GuardChecker/TemplateFunctionalFieldAccessibility.v`, `TemplateConversionDirectTests.v` (1 each) | syntactic equality |
| structural transports (context conversion, rename, inst, universe substitution, environment weakening twice, completion, free variables, size and combined induction principle; one case each) | carry the premise |

All other beta steps (`dn_step`, the certificates, subject reduction, the
checker soundness proofs) go through `beta_step_comparison_injective` or
`normal_app_codomain_transport`; there is no third relaxed producer.

### The premise chosen for `conv_beta`

Four premises are added, all stated at the lambda's own annotations:

    lift_typing typing Σ Γ (j_vass_s na' A' sA')
    typing Σ (Γ ,, vass na' sA' A') B' (tSort sB')
    typing Σ (Γ ,, vass na' sA' A') t B'
    typing Σ Γ a A'

The first three are the premises of `type_Lambda` for the lambda of the
redex; they follow from the existing premise typing the lambda by inversion
(`annotated_lambda_parts`, no assumed statement), so they do not restrict
the rule. They are there because the model proof is an induction over the
derivation and has induction hypotheses for premises only, and because the
structural transports need the domain judgement to extend the context. The
fourth, `a : A'`, is the domain agreement proper.

Why typing of the argument rather than a `Chain` or a conversion between
`A` and `A'`: the model needs exactly `⟦a⟧ ∈ ⟦A'⟧` (`aapp_alam` needs the
argument in the domain of the `alam`), which is the semantic reading of
`a : A'`; a chain would have to be interpreted first (one lemma per chain
constructor) to give the same fact. Every producer has it: by equality at
the seven sites with identical annotations; at
`normal_app_codomain_transport` from `tRel 0 : lift0 1 A'` in `Δ ,, A'`,
moved along the bridge of the extended contexts and substituted by `b`
(no assumed statement); at `beta_step_comparison_injective` by substituting
`a` in the `hr0 : Γ ,, A |- tRel 0 : lift0 1 A'` it already builds.

Why the body at `B'` is needed and not only the argument. Over Aczel the
interpretation of the lambda is `∅` when its own codomain sort `sB'` is
propositional. The node's `sB` may then be non propositional (the lambda
typed at a raised product: `type_Raise` and `conv_prod_up_out` allow it; the
graph layer excluded this with `empty_not_pi`). The case analysis of the
beta case:

* `sB'` and `sB` both non propositional: `aapp (alam ⟦A'⟧ F) ⟦a⟧ = F ⟦a⟧`
  by `aapp_alam`, from `⟦a⟧ ∈ ⟦A'⟧`.
* `sB` propositional: both sides are elements of `⟦B⟧(a) ⊂ 1`, hence `∅`.
* `sB'` propositional, `sB` not: the left side is `aapp ∅ ⟦a⟧ = ∅`; the
  right side is `⟦t⟧(a)`, which is `∅` because `t : B'`, `B' : tSort sB'`
  and `⟦a⟧ ∈ ⟦A'⟧`. Without the body premise this fails: body `True`,
  `B = Prop`.

### Quotient spines (`conv_quot_lift`, `conv_quot_ind`): NOT changed yet

Producers: pcuic `Conversion/PCUICComputationalNormalSound.v` (one each, in
`normal_derivation_elementary_reduction_sound`, both assumed statements in
scope), safechecker `TemplateConversionDeltaFreeQuotSoundness.v` (both in
scope); nine structural transports and two test files.

Over Aczel the "dead node" family needs no domain recovery: an element of a
`propPi` is `∅` and `aapp ∅ x = ∅`, so a node with propositional codomain
has the value `aapp F a` whatever the lambda is, and the `nonprop_nodes`
hypothesis of `spine_pi_lam` can go; `close_prop` and `empty_not_pi` are
replaced by `aPi_propPi` and `aapp_empty`. What remains is `tele_in`: the
six arguments of the `Quot.lift` spine and the three of the `Quot.mk` spine
must lie in the domains of the DECLARED telescope, which the node
annotations no longer give. For `conv_quot_ind` the reduct
`mkApps n4.aa_arg (fa :: args)` must also be `∅`, so the fourth argument
must be typed at a product with propositional codomain.

Premise proposed (next session): the arguments typed against the declared
telescope, `ctx_inst (typing Σ) Γ (map aa_arg [n1; ...; n6]) (List.rev tele)`
with `tele` the telescope of `decl.(cst_type)@[u]`, and the same for
`m1 m2 m3` against the type of `Quot.mk`. Both producers have the assumed
statements, and derive it from the typing of the spine by product
injectivity, in the style of `PCUICQuotReductRetyping.v`. New proofs at two
sites, not sized precisely.

### Fixpoints (`type_Fix`, `conv_Fix`): NOT changed yet

`uncn_lambdas` needs, for the leading lambdas of each body against the
leading products of `lift0 #|mfix| dtype`: `a ∈ ⟦A_i⟧ -> a ∈ ⟦AL_i⟧` (type
domain into lambda domain). Syntactic equality of the annotations is not
available: the checker elaborates the body and the type separately and the
body is typed at the type by conversion, so requiring equality would weaken
checker completeness.

Premise proposed: a second list of obligations, in the format of the
existing guard obligations so that every structural transport treats it as
it treats `guard_obligations`:

    All (on_obligation (typing Σ) Γ) (domain_obligations mfix)

where `domain_obligations` is computed from the syntax: for each definition
and each leading lambda/product pair `i`, context `fix_context mfix ,,, A_1
.. A_i` (the TYPE's domains), term `tRel 0`, type `lift0 1 AL_i`.
Producers: about 25 `type_Fix` applications; those that rebuild a block
from an inverted `type_Fix` carry the premise; those that build one from
checked bodies (`TemplateDirectCheckEliminations.v`,
`TemplateLNKernelTyping.v`, `TemplateDirectReconstruction.v`,
`TemplateConversionSplitValues.v`, `PCUICCertifiedNormalComputation.v`, the
nested guard typing files through their callers) have both assumed
statements in scope and get it from one generic lemma (lambda typed at a
product gives `tRel 0` at the lambda's domain, by `chain_product_collapse`,
iterated). The commutation of `domain_obligations` with renaming,
instantiation and universe substitution is new work. This is the largest
item and is not started.

`typed_singleton_unfold` is a different problem: it extracts a solution
from `f ∈ setPi n X Y` and `a ∈ X` ("inhabited domain gives a non empty
graph"), which has no Aczel counterpart; it needs a restatement on the
model side, not a premise.

### Option A, session one: outcome

Implemented: the `conv_beta` change only (four premises, see TO_REVIEW.md,
"Option A: domain agreement in beta"). `common`, `pcuic`, `template`,
`export`, `safechecker` are green; `setmodel` was not rebuilt and is red as
before. No executable function and no theorem statement other than the rule
and its induction principles (`PCUICCumulativitySpec.v`, `PCUICCumulSize.v`)
changed. The two relaxed producers needed three lines each
(`normal_app_codomain_transport` uses its context bridge and
`PCUICSubstitution.substitution0`, plus a local copy `normal_lambda_parts` of
`annotated_lambda_parts`; `beta_step_comparison_injective` substitutes in its
`hr0`).

Machine checked on the model side: the scratch file
`/home/rocq4lean/metalean-handoff-20261204/r188/prople/AczelBeta.v`
(compiled against the setmodel Core set theory) proves `beta_sem`: with
`a ∈ A`, `a ∈ A'`, the body in `B` over `A` and in `B'` over `A'`, and each
codomain below `oneS` when its sort is propositional, the redex value
(`∅` if the node is propositional, else `aapp` of `∅` or `alam A' F`
according to the lambda's sort) equals the body at `a`, in all four sort
combinations; and `beta_mixed_needs_body`, the failure of the mixed case
without the body at the lambda's own codomain. Not machine checked: that the
interpretation of the syntax reduces to this statement (substitution lemma,
identity lifts), which is the model stage itself.

Remaining for Option A (not started in sources): the quotient rules, the
`type_Fix` domain obligations, and the model restatement of
`typed_singleton_unfold`, as designed above.

## Option A, session two: fixpoints and quotient rules (STOPPED, tree unchanged)

State: sources are back at 32549cf99; nothing but this section is committed.
The work in progress is
`/home/rocq4lean/metalean-handoff-20261204/r188/prople/wip-optA2.patch`
(`git diff 32549cf99`, 10 pcuic files, no new file), with working notes in
`optA2-design-notes.txt` and the scratch files `AczelFix.v`, `AczelQuot.v`
next to it. The patch touched `PCUICTyping.v`, so the `.vo` files of pcuic and
of everything downstream are stale and a plain rebuild is needed before the
tree is green again.

### What the model needs (machine checked over the Aczel layer)

`AczelFix.v` (`fix_read_sem`): reading a tower of body lambdas at a tuple taken
in the product domains of the TYPE is sound as soon as, at each level, (i) the
component lies in the lambda's own domain and (ii) where the lambda's own
codomain sort is propositional, its body is a proof at its own codomain.
Without (i) or (ii) the one lambda counterexamples are `lam_dom_false` and
`beta_mixed_needs_body`. Only `type_Fix` and `conv_Fix` (both blocks) use this;
the unfolding rule `conv_fix` and `conv_fix_up` only use the typing of the
whole redex. A closed form obligation (`on_obligation`, the closed lambda at
the closed product) is not enough: when a sort on the lambda side is
propositional the closed lambda is the empty set.

`AczelQuot.v` (`quot_spine_sem`, `quot_ind_reduct_sem`): `conv_quot_lift`
needs the six arguments of the `Quot.lift` spine and the three of the
`Quot.mk` spine in the domains of the DECLARED telescopes; `conv_quot_ind`
needs only its fourth argument typed at a product whose codomain sort is
propositional (the left side is empty because the spine is dead: hand
argument, as in the model's `dead_node`).

### Premises tried

A nested inductive inside `typing` was rejected: the safechecker mirrors
`typing` for positivity (`nested-checker/PCUICNativeTypingData.v`, fixed list
of containers), so the premise is an `All` over a computed list.

In `PCUICFixObligation.v`: `dom_obligations Δ b T` walks `T` (through `tUp`)
and `b` together while `T` is a product and `b` a lambda, and emits, for
`tLambda _ s1L s2L AL BL b'` against `tProd na s1 _ A B`, with
`Δ' := Δ ,, vass na s1 A`: `Δ ⊢ A : tSort s1`, `Δ' ⊢ tRel 0 : lift0 1 AL`,
`Δ' ⊢ BL : tSort s2L`, `Δ' ⊢ b' : BL`, then recurses in `Δ'`.
`domain_obligations mfix := flat_map (fun d => dom_obligations [] d.(dbody)
(lift0 #|mfix| d.(dtype))) mfix`, and the new last premise of `type_Fix` (and,
for `mfix` and `mfix'`, of `conv_Fix`) was

    All (fun ob => typing Σ (Γ ,,, fix_context mfix ,,, ob_ctx ob)
                     (ob_term ob) (ob_type ob)) (domain_obligations mfix)

Quotients: `spine_obligations args T` pairs each argument with the domain of
the current product and substitutes; `conv_quot_lift` got
`All (fun p => typing Σ Γ p.1 p.2) (spine_obligations (map aa_arg [n1; ...; n6]) decl.(cst_type)@[u])`
and the same for `[m1; m2; m3]` at `decl'.(cst_type)@[u']`; `conv_quot_ind`
got binders `na4 sA4 sB4 A4 B4` and premises
`typing Σ Γ n4.(aa_arg) (tProd na4 sA4 sB4 A4 B4)`,
`Sort.is_propositional sB4 = true`.

Compiled with these: `PCUICFixObligation.v`, `PCUICTyping.v` (size and both
induction principles), `PCUICCumulativitySpec.v` (rules and both principles),
`PCUICCumulSize.v`, `Typing/PCUICWeakeningEnvTyp.v`, `PCUICCompletion.v`,
`PCUICBodyWeakeningEnv.v`, `Conversion/PCUICOnFreeVarsSpec.v`,
`Typing/PCUICRenameTyp.v` (all four rules: renaming keeps `tRel` a `tRel`, and
the quotient telescopes are closed).

### Why it stopped: the fix premise is not stable under substitution

First red file and line: `pcuic/theories/Typing/PCUICInstTyp.v`, the new lemma
`dom_agree_inst` (about l.292 with the patch applied), goal

    dom_agree (typing Σ) Δ b.[σ] (σ n)

from a hypothesis that is `unit` (the walk had stopped at `T = tRel n`).
A substitution can turn a variable type into a product, and a variable body
into a lambda, so the substituted fixpoint has MORE obligations than the
original and nothing supplies them: they are exactly domain agreement of a
lambda typed at a convertible product, which needs injectivity of products
(`DeepTypeCtorInjStatement`), and `PCUICInstTyp.v` sits below everything that
has it. Any syntactic walk whose depth is read off the terms has this defect.
The quotient premises are not affected (closed declared telescopes). Also red
and not yet looked at: `Typing/PCUICContextConversionTyp.v` l.491 and
`Typing/PCUICUnivSubstitutionTyp.v` l.593 (expected routine).

The depth cannot be taken from existing spec data either: `wf_fixpoint` only
gives `isLambda_up` of the body (one lambda) and counts the binders of the type
through `tLetIn`; the model reads `m` lambdas and products where `m` is the
depth of the guard's shape (`#|fs_rest ++ fs_tele|`, safechecker
`GuardChecker/PCUICFixShape.v`), which can exceed `rarg + 1`, and `fix_guard`
is abstract in pcuic.

### Options for the next session (a decision is needed)

1. Record the depth: a number per definition stable under substitution (a new
   premise such as "body has `k` lambdas and type has `k` products, `tUp`
   aside" as a boolean, with the walk bounded by `k`). `k = rarg + 1` needs no
   new data but restricts `type_Fix` to bodies with `rarg + 1` syntactic
   lambdas and types with as many syntactic products (no `tLetIn` among them),
   and the model would have to read only `rarg + 1` levels instead of the
   guard's depth; whether the model can do that is not checked.
2. Expose the guard's depth in `GuardChecker` (a class change that reaches the
   root theorems: needs approval).
3. Keep the unbounded walk and give the substitution lemma the injectivity
   statement: not possible without moving the assumed statements below the
   basic transports.

Producer survey for `type_Fix` and `conv_Fix` (who carries, who must build the
premise) and the route for the quotient producers (`spine_step` in
`Conversion/PCUICQuotReductRetyping.v`, both producers have the assumed
statements) are in `optA2-design-notes.txt`. No producer was edited. No
executable function, root theorem or assumed statement was changed.

## Option A, fixpoints: bounded depth check

Read-only design check (no tracked source edited, no package build). Each
claim is tagged READ (read in the sources at 7bdda2d5b), HAND (argument on
paper, not compiled) or COMPILED (scratch file
`/home/rocq4lean/metalean-handoff-20261204/r188/prople/DepthCheck.v`,
compiled against the pcuic syntax objects only; the safechecker objects are
stale and do not load).

### 1. How many lambdas the model reads

READ. The number is not `rarg + 1` and it is not one number: it is a
parameter `m : nat -> nat` of the model's fixpoint construction, chosen by
each guard.

- `setmodel/theories/Inductive/ModelFix.v`, section `FixRec`: parameters
  `m`, `inner`; hypotheses `hrel : relprods (m k) (fdty k)` and
  `hstrip : strip_lambdas (m k) (fdbody k) = Some (inner k)`. Nodes are
  pairs `(k, e)` with `e ∈ dsetn (m k) (fdty k) γ`, a tuple taken in the
  domains of the TYPE. `finner_body` is the only caller of
  `uncn_lambdas` (l.414), which is the one lemma that reads lambdas
  against products (`lam_dom`, `empty_not_in_pi`, then `app_lam`).
  `strip_lambdas` (safechecker
  `template-typechecker/GuardChecker/PCUICFixShape.v` l.109) reads
  syntactic `tLambda` only, it does not look through `tUp` or `tUpA`;
  `relprods`/`strip_prods` read products through `strip_up` and stop on
  anything else, `tLetIn` included.
- Structural guard: `def_shape_lk` (PCUICFixShape.v l.259) strips
  `S rarg` lambdas, then `peel_lambdas` counts ALL the remaining ones
  (`nrest`) and requires the core to be `tCase _ _ (tRel nrest) _`. The
  model uses `m = S rarg + #|fs_rest|` (ModelFixOk.v `sf_body` l.110, l.622;
  ModelFixType.v `tm` l.560, `fix_sol_rec` call l.2080; ModelFixSol.v
  l.54, 288, 889). `fs_rest` and `fs_tele` are both taken from the TYPE,
  and every branch obligation is typed in
  `ih_context ++ brctx ++ fs_rest ++ fs_tele`.
- Lean replay guard: `m k = S rarg` exactly
  (ModelLeanGuard.v `memberb` l.663 to 667, `member_obs` l.889).
- Nested list guard: `rarg = 0` and `m = 1`
  (Guard/NestedListGuard.v l.144, 258; Instance/NestedListSem.v l.2134).
- Generic clients keep `m` abstract: `fix_sol_of_nodes`,
  `fix_sol_nested` (Guard/ModelNestedFix.v l.169),
  ModelGuardedCalls.v l.184/240, ModelNestedGuard.v l.638,
  ModelNestedGlobal.v l.42/361.
- `typed_singleton_unfold` (ModelNestedFix.v l.129) reads no lambda: it
  extracts a solution from `f ∈ setPi n X Y` and `a ∈ X`. It needs a model
  side restatement for the Aczel encoding, not a premise.

So the depth can exceed `rarg + 1`: exactly for the structural guard, when
lambdas sit between the recursive argument and the `match` (accumulator
style, `nrest > 0`).

HAND. Reading only `rarg + 1` levels is not enough for the structural
guard as the model stands. After `rarg + 1` levels the remaining body is
`λ Δ_rest^L. match`, an Aczel function over the LAMBDA's domains, while the
branch obligations give membership of the `match` only at tuples of the
TYPE's `fs_rest`. Membership of that function in `Π fs_rest. B'` at a
tuple `a` of the type's domains needs `a` in the lambda's domains (else the
application is `∅`, which is not in `B' a` in general): this is domain
agreement again at each `Δ_rest` level. Treating the rest "as an ordinary
term through the beta argument" does not help, since no application node
with its own premises is present; the reader is the model's recursion.
Moving `fs_rest` in the obligations to the body's annotations only moves
the same gap to `hmem`. Conclusion: the premise must cover the depth
the guard reads, `m`, and `m` is guard data.

Lemmas that change (model side): `uncn_lambdas` (takes the obligations (i)
and (ii) of session two in semantic form in place of `lam_dom` and
`empty_not_in_pi`; statement as `fix_read_sem` of `AczelFix.v`),
`finner_body`, the `FixRec` hypotheses and hence `fix_sol_of_nodes`,
`fix_sol_rec`, `fix_sol_nested`, and each guard's caller listed above,
which must hand over the semantic obligations for its own `m`;
`ModelSound.v` `fix_prems` (l.2260, used l.3465, 3638, 3639, 4320) gains
the new premise as one more component.

### 2. Option 1: k := rarg + 1, boolean test plus k obligations

(a) Stability.

COMPILED (`DepthCheck.v`). For
`depth_ok n b T` := `b` has `n` syntactic leading lambdas and `T` has `n`
leading products read through `tUp`:
`depth_ok_inst : depth_ok n b T -> depth_ok n (inst σ b) (inst τ T)`.
Substitution cannot break the test nor change which binders are the first
`n`, because `inst` only acts at `tRel` and the test passes no `tRel`. The
same file has `count_unstable`: the unbounded count of leading lambdas goes
from 0 to 1 under substitution of a free variable core.
READ. The same facts exist in the (stale) safechecker objects:
`strip_lambdas_inst`, `strip_prods_inst`, `relprods_inst`,
`peel_lambdas_inst` (PCUICFixShapeInst.v l.40, 62, 71, 164), the last one
only for a `tCase` core.

HAND. With the test as a premise, the obligation list of a bounded walk
commutes with `inst`, `rename`, universe instantiation
(`map inst_ob`, etc.), so transport is a `map` over an `All` and uses no
injectivity: the `tRel` cases that blocked `dom_agree_inst` are excluded by
the test. Context conversion and environment weakening only change the
ambient context and environment of each open judgement and go through the
induction hypotheses as for `All_def_body_c`. `tLetIn`: both walks stop on
it; the test is false, so a body or a type with a let among its first `n`
binders is rejected. `check_one_fix` reads the type with
`decompose_prod_assum_up`, through lets, so this is a restriction of the
type side (none of the three model guards accepts such a type today, since
they all go through `strip_prods`).

Is `rarg + 1` syntactic lambdas a restriction of `type_Fix`? READ: yes.
`wf_fixpoint_gen` (PCUICCumulativitySpec.v l.718) only asks `isLambda_up`,
one lambda, read through `tUp` and `tUpA` at the root. TO_REVIEW note 107
(ruled 2026-11-10) introduced this precisely because the checker elaborates
`fix F (n : nat) : Type@{1} := nat` with body
`tUpA (nat -> Type@{0}) Type@{1} (fun n => nat)`. Such a body fails the
test. So the test cannot be an unconditional premise of `type_Fix` without
reverting note 107 and breaking `direct_wf_fixpoint_sound` /
`template_guard_sound` again. The same holds below a first lambda: a body
`λ x. tUpA .. (λ n. ..)` or `λ x. g` with `g` a variable is typable today.
Importers: READ, the Lean replay guard already demands
`strip_lambdas (S rarg)` and `strip_prods (S rarg)` (ModelLeanGuard.v
l.663 to 667), and the structural guard demands more; HAND, Rocq's kernel
asks `rarg + 1` abstractions of the body up to weak head reduction, and
exported `Fixpoint`s have them syntactically. So the test restricts
nothing that a model guard accepts, but it does restrict `type_Fix` with
`accept_all_guard` and the elaborated bodies of note 107.

(b) Producers. HAND: unchanged from the session two classification, the
walk being a prefix of the unbounded one: carriers (PCUICFixTyping.v:76,
PCUICNormalSound.v 6671 and 7761, TemplateDirectCheckCompleteness.v:1597,
TemplateAnnotationSearch.v:143) transport it; `fix_up_assembly` needs
invariance under `up_def` (the type walk reads through `tUp`, bodies are
the same); fresh producers have `hInj` and `hNorm` in scope and use
`annotated_lambda_parts` plus `chain_product_collapse`; the open point
"lambda typed at `tUp s s' T'`" of session two remains.

(c) Sufficiency. HAND: with obligations (i) at each level and (ii) where
the lambda's own codomain sort is propositional, `fix_read_sem`
(`AczelFix.v`) gives the read at depth `k`, mixed case included
(`relprods` makes all the type's codomain sorts non propositional, so a
propositional lambda side sort is exactly the mixed case and (ii) covers
it). This suffices for the Lean replay guard and the nested list guard
(`m = rarg + 1`). It does NOT suffice for the structural guard when
`nrest > 0` (item 1).

Verdict on option 1: stable, but the wrong depth, and as an unconditional
test it contradicts note 107.

### 3. Alternatives

No syntactic depth larger than `rarg + 1` works. HAND, two counterexamples
to stability of "walk while lambda meets product", both legitimate today:
`fix f (n : nat) : A -> A := λ n. g` with `g` a free variable, and
`fix f (n : nat) : X := λ n. λ a. t` with `X` a free type variable;
substituting `g := λ a. a` or `X := A -> B` lengthens the common prefix and
creates an obligation that only product injectivity can discharge.
Requiring instead that the type has as many products as the body has
lambdas rejects `Fixpoint f (n : nat) : relation nat := fun x y => ..`
style definitions. So the depth must be data.

- Depth stored in `def`. Syntax change in `def` (shared with Template and
  with every `map_def`, quoting, the exporters and the Lean readback
  `export/theories/LeanBack.v`, `LeanReadback*.v`); the Template
  translation would have to invent the number. Cost high, and the number is
  guard knowledge anyway. Not recommended.
- Depth through `GuardChecker`. One new field, for instance
  `guard_depth : global_env_ext -> def sort term -> nat`. READ: the class
  (PCUICGuard.v l.12) already carries `guard_obligations`, and
  `GuardObligationsCorrect` (PCUICGuardObligations.v l.112) already has the
  matching transport laws under `fix_guard` (`_inst`, `_rename`,
  `_subst_instance`, `_raise`, `_arities_swap`, `_rename_inductives`).
  Depth laws of the same shape are needed and are equalities of numbers.
  HAND: instances are `S rarg + nrest` read off `def_shape` for the
  structural guard (stable by `def_shape_inst`, PCUICFixShapeInst.v l.260,
  and `peel_lambdas_inst`), `S rarg` for the replay guards and the nested
  list guard, `0` for `accept_all_guard` and the test guards (about twenty
  instances, list in the session notes). Depth `0` gives no obligation, so
  note 107 bodies and `accept_all_guard` are untouched. Root theorems keep
  their statements: they are already parametric in `GuardChecker` and its
  correctness classes; what changes is the class definition, its instances
  and the law proofs for the structural guard.
- Syntactic agreement of annotations (body lambda domains equal to the fix
  type's product domains up to `tUp`, lifted by `#|mfix|`, for the first k
  binders). Stable: both sides are substituted alike (HAND, with
  `inst_lift0_up`). But: (1) it still needs k, so it does not remove the
  depth question; (2) it is false for legitimate typed blocks, since a
  lambda domain may be convertible and not equal to the product domain, and
  two elaborations of one Template term may differ in sort annotations and
  `tUp` placement; `direct_recursive_guard_spec` quantifies over every
  typed block whose erasure the Template guard accepts, so the Template
  guard would have to test agreement on erased terms and the model would
  then need a coherence theorem (equal erasure plus typed implies equal
  interpretation), which we do not have; (3) it conflicts with the
  reannotation law of `GuardFixCofixCorrect` (guard invariant along equal
  `skeleton_def`) and with `guard_eq_term_condition` unless stated up to
  `eq_term`; (4) normal form producers (PCUICNormalSound.v 7761) reduce
  inside annotations independently and cannot maintain it; (5) it does not
  give obligation (ii): the mixed case still needs the body typed at the
  lambda's own codomain. As a typing premise it fails on (2) and (4). It
  remains usable as a sufficient check INSIDE a producer (equal annotations
  give obligation (i) by the variable rule), nothing more.

### 4. Verdict and recommendation

Keep the open obligations of session two, bound the walk by a depth
supplied by the guard, and guard the walk by the decidable test.

Rule text (last premises of `type_Fix`; the same pair for `mfix` and
`mfix'` in `conv_Fix`):

    forallb (fun d => depth_ok (guard_depth Σ d) d.(dbody) d.(dtype)) mfix ->
    All (fun ob => Σ ⨾ Γ ,,, fix_context mfix ,,, ob_ctx ob ⊢ ob_term ob : ob_type ob)
        (domain_obligations Σ mfix) ->

with `depth_ok` as in `DepthCheck.v`,
`domain_obligations Σ mfix := flat_map (fun d => dom_obligations (guard_depth Σ d) [] d.(dbody) (lift0 #|mfix| d.(dtype))) mfix`,
and `dom_obligations n Δ b T` the walk of the wip patch with fuel `n`: at
`tLambda _ s1L s2L AL BL b'` against `strip_up T = tProd na s1 _ A B`,
with `Δ' := Δ ,, vass na s1 A`, it emits `Δ ⊢ A : tSort s1`,
`Δ' ⊢ tRel 0 : lift0 1 AL`, `Δ' ⊢ BL : tSort s2L`, `Δ' ⊢ b' : BL`, and
continues with `n - 1`; it emits nothing at fuel `0` or at any other shape
(unreachable under the test). Emitting the last two only when `s2L` is
propositional is possible and smaller; emitting them always keeps the walk
independent of sorts.

Files to change: `pcuic/theories/PCUICGuard.v` (field),
`PCUICGuardObligations.v` (depth laws), `PCUICFixObligation.v` (bounded
walk, `depth_ok`), `PCUICTyping.v` (rule, size, two induction principles),
`PCUICCumulativitySpec.v` and `PCUICCumulSize.v` (`conv_Fix` and
principles), the transports already green with the unbounded premise
(`Typing/PCUICWeakeningEnvTyp.v`, `PCUICCompletion.v`,
`PCUICBodyWeakeningEnv.v`, `Conversion/PCUICOnFreeVarsSpec.v`,
`Typing/PCUICRenameTyp.v`), then `Typing/PCUICInstTyp.v`,
`Typing/PCUICContextConversionTyp.v`, `Typing/PCUICUnivSubstitutionTyp.v`;
the producers of session two; the guard instances and, for the structural
guard, `PCUICFixShapeInst.v` and its rename, universe and nameless
siblings; in setmodel `ModelFix.v` (`uncn_lambdas`, `FixRec`),
`ModelFixOk.v`, `ModelFixType.v`, `ModelFixSol.v`, `ModelNestedGuard.v`,
`ModelNestedGlobal.v`, `ModelLeanGuard.v`, `Guard/ModelNestedFix.v`,
`Guard/ModelGuardedCalls.v`, `Guard/NestedListGuard.v`,
`Instance/NestedListSem.v`, `Core/ModelSound.v` (`fix_prems`).

Smallest decisive compiled step: in the wip patch, replace `dom_agree_inst`
of `Typing/PCUICInstTyp.v` (about l.292) by the fuelled statement

    depth_ok n b T ->
    dom_obligations n (inst_context σ Δ) b.[up #|Δ| σ'] T.[up #|Δ| σ]
      = map (inst_ob ..) (dom_obligations n Δ b T)

with `guard_depth` a section variable assumed invariant under `inst`, and
close the `type_Fix` case of the substitution lemma. `DepthCheck.v` settles
the boolean half; the list half is the same induction. If that case
closes without injectivity, the remaining two red files follow the same
pattern and the design is settled; the second check, on the model side, is
`uncn_lambdas` restated with semantic obligations for an arbitrary `m`.

Open points: the producer case "lambda typed at `tUp s s' T'`" (session
two); whether `guard_depth` should rather be a list returned for the block
(needed only if a guard's depth depends on the other definitions; none
does today); the fallback if the class change is refused is option 1 with
the structural guard restricted to `nrest = 0`, which rejects accumulator
style definitions.

## After rebase, session one

Base 30e3b7ddb, tip before this session dea170891. First compilation of the
rebased branch. No source file changed.

- utils, common, pcuic, template, export, pipeline: green without any repair.
- safechecker: green except one chain. First (and only) red file and line:
  `guard/Elimination/Template/TemplateFixElimGuardCorrect.v`, line 1325,
  `sort_family_leq` (`leq_sort φ s s' -> Sort.to_family s = Sort.to_family s'`),
  false under Prop <= Type. It feeds the root `template_elim_guard_sound`,
  which appears false as stated (a Prop to Type lift at the motive
  application is erased by the Template translation but rejected by
  `check_result_sorts`). STOPPED for a ruling; details and possible rulings
  in TO_REVIEW.md, "After rebase on 30e3b7ddb". Not built behind it:
  `guard/Elimination/Template/TemplateFixElimGuardTests.v`.
- guard: the files compiled by the pcuic project (4 of 4) and by the
  safechecker project (49 of 51) are green. The files compiled by the
  setmodel project (`make -C setmodel guard`) were NOT built: the set model
  is not adapted to this branch.
- Orphan objects of renamed sources must be removed after such a rebase
  (49 here), otherwise `Require` is ambiguous.
- Chain `chain.sh i69 i67`: pipeline tests `failures: 0`
  (`natlit_tests: 447734 checks, 0 failures`), BINARY NEW, 38 ACCEPT,
  VERDICTS SAME, ASSUM SAME 60, FIX DIFF. The fixture difference is two
  fixtures absent from the baseline list `fix_rb.txt`:
  `MutualProp32.ndjson ACCEPT` and `QuotProp32.ndjson DECLINED`; every
  fixture present in the baseline has the same verdict.

Remaining: the ruling on the Elim guard item; the setmodel hosted part of
`guard/`; the fixpoint premise of Option A (unchanged).

## Elimination guard after rebase

Tip a62064bac. Verdict: STOPPED, form (iii). No tracked source is changed
by this session; the attempted repair is saved as
`/home/rocq4lean/metalean-handoff-20261204/r188/prople/wip-elim1.patch`
(against a62064bac, touches only
`guard/Elimination/Template/TemplateFixElimGuardCorrect.v`).
`TemplateFixElimGuardCorrect.v` and `TemplateFixElimGuardTests.v` are still
red, the safechecker project is not green. Tags: MACHINE (compiled), READ,
HAND.

### 1. What the design is

READ. `safechecker/theories/template-typechecker/TemplateGuardSpecification.v`
has two families of contracts.

- Over ARBITRARY typed blocks: class `TemplateGuardCorrespondence` (l.137,
  fields `template_guard_acceptance_sound`,
  `template_guard_acceptance_complete`; hypotheses `wf`, staged translation,
  the two deep statements, comparison injectivity, `wf_local`,
  `All on_def_type`, `All on_def_body`, `wf_fixpoint`; no annotation trace)
  and class `TemplateGuardObligations` (l.184). The header comment calls
  them "separate contracts for clients starting from PCUIC erasure". They
  are consumed by `template_guard_sound`, `template_guard_resources`,
  `template_guard_resources_complete`, `certify_direct_kernel_environment`
  (`TemplateDirectInductiveCorrectness.v` l.314, 642, 421) and by
  `guard_readback_iff`, `guard_source_iff`, `recursive_guard_view_iff`
  (`TemplateGuardReadback.v` l.150 to 225).
- Over the bidirectional REANNOTATION: `TemplateGuardAgreement` /
  `TemplateGuardCompatibility` (same file l.50) and, in
  `TemplateGuardReadback.v` l.222 to 320, `checked_reannotation` (which
  holds `TemplateBidirectional.annotation_derivation .. (ej_mfix Γ
  (fix_context out) source out)`), `guard_comparison_on`,
  `guard_compatible_on`, `guard_sound_on`, `compatible_sound_on`,
  `guard_blocks_on`, `certify_kernel_on`. The Nested guards are stated this
  way (`guard/Nested/Model/NestedCertificate.v` l.246 `independent_sound`,
  l.328 `sound_on`; `guard/Nested/Checker/TemplateNestedStructuralGuardTyping.v`
  l.341 `guard_compatible_on`; `guard/README.md` l.85 to 100, 200 to 232,
  308 to 318).

The elimination guard was still on the first family: instance
`elim_guard_correspondence : TemplateGuardCorrespondence` (l.5002) built
from the root `template_elim_guard_sound` (l.4969), and
`elim_guard_template_obligations` (l.5016, trivial, the guard has no
obligations). Consumers of the instance: the `Section Readback` of the same
file and, in `TemplateFixElimGuardTests.v`, `sound_resources` and
`complete_resources` (l.531 to 543) and `lifted_cast_view_iff` (l.799).
Nothing else in the tree uses it (the setmodel hosted Replay and Nested
files use only `TemplateFixElimGuardLayout.SyntaxReadback.annotation_skeleton_nl`).
So the user's ruling fits: the elimination guard should move to the second
family, and its class instance over arbitrary typed blocks should go.

### 2. The hand counterexample is real

MACHINE for the executable half, scratch file
`/home/rocq4lean/metalean-handoff-20261204/r188/prople/PropLiftCx.v`
(prefix l.1 to 527 of the tests file with its one broken step admitted, see
5, plus a module `PropLift`). With `E` the empty inductive of the tests,
`lo = Sort.type0`, `P : E -> Prop` and `px i := P applied to tRel 0` read
at de Bruijn index `i`:

    plain  := fix of type Π P, Π e, px 1, body λ P e. match e return px 2, psort sProp
    lifted := the same with result tUp sProp lo (px _) in both places, psort lo

`template_erased_definition plain = template_erased_definition lifted`,
`TemplateFixElimGuard.check_fix .. [erased lifted] = true`,
`PCUICFixElimGuard.check_fix Σ [] [plain] = true`,
`PCUICFixElimGuard.check_fix Σ [] [lifted] = false`, all by `vm_compute`.
HAND: `lifted` is typed on this branch (`type_Up` with
`leq_sort sProp (sType _)`, `type_Case` at `ps = lo`, no branch). So the
old root statement and `TemplateGuardCorrespondence` for the elimination
guard are false with Prop <= Type; form (ii) is not available.

### 3. Form (i): what was done and where it stops

The patch (MACHINE for everything listed here, modulo the point below):

- deletes `sort_family_leq`;
- adds `plain_result_spine : term -> bool` (false on `tUp` and `tUpA`,
  descends product codomain, lambda body, let body, application head, case
  `preturn`) and `plain_result_def d` (type and body);
- adds the premise `plain_result_spine t = true` to
  `typed_motive_application`, `motive_application_sort_family`,
  `typed_observed_motive_sort`; the premise `plain_result_def` (one
  definition, or `forallb` on the block) to `declared_motive_cached_family`,
  `case_motive_cached_family`, `checked_component_result_sorts`,
  `checked_block_result_sorts`, `template_elim_guard_sound_from_recovery`;
  new lemmas `decomposed_plain_spine`, `opened_plain_return`;
- proves `reannotated_plain_judgment` by induction on
  `annotation_derivation`: no rule outputs `tUp` or `tUpA` on the result
  spine, hence `reannotated_plain_result : annotation_derivation .. (ej_mfix
  Γ Ξ source defs) -> forallb plain_result_def defs = true`;
- restates the root with the trace (old and new in TO_REVIEW.md), removes
  `elim_guard_correspondence`, adds `elim_guard_compatible_on allow :
  guard_compatible_on allow` and `elim_guard_sound_on`, and reproves the
  `Section Readback` lemmas under a boolean plainness hypothesis.

It stops at a SECOND lemma made false by Prop <= Type, l.2999 of the
original file, independent of the motive application:

    chain_prop_flag : Chain Σ Γ A B -> A : tSort s -> B : tSort s' ->
      Sort.is_propositional s = Sort.is_propositional s'

fails in the cases `chain_raise` and `chain_lower`
(`pcuic/theories/PCUICConversionChain.v` l.13). It feeds
`assigned_prop_flag` (l.3023: the propositional status of the type of a
subject does not depend on the type assigned), `erased_code_prop_flag`
(l.3265) and the whole comparison l.3380 to 4780 ending in
`copied_model_view_aligned` (l.4779) and `align_checked_pair` (l.4981),
which give the premise `model_views` of
`template_elim_guard_sound_from_recovery`: the candidate block and the
generated reference block, having the same nameless annotation skeleton,
have the same `model_sort_view`.

HAND. These statements are false for arbitrary typed terms: `t : A : Prop`
also has `t : tUp sProp (sType u) A : Type` by `type_Raise`, and
`model_sort_view` (`guard/Elimination/PCUIC/PCUICFixElimGuard.v` l.99)
records the propositional flag of EVERY sort cache in the term (`tProd`,
`tLambda`, `tApp` codomain sorts, `psort`, `tProj`), while the skeleton
forgets them. An application node whose cache is `tUp sProp (sType u) B0`
with `sb = sType u` has the same skeleton and the other flag. The
plain spine restriction does not reach these caches, and a syntactic "no
lift" restriction is not true of reannotated caches (they are copies of
inferred types, which may contain lifts coming from the context).

MACHINE (diagnostic, reverted): with only the two lift cases of
`chain_prop_flag` admitted, the whole patched file compiles
(`BUILD OK safechecker (1 compiled) 11:34:40`). So `chain_prop_flag` is the
only red point left in the file after the patch.

### 4. Smallest restatement, for a ruling

What is missing is a principal flag theorem: in the output of
`annotation_derivation`, every sort cache read by `model_sort_view` is the
sort INFERRED for the cached type (true by construction: `annotate_App`,
`annotate_Lambda`, `annotate_Prod`, `annotate_Case` copy what `ej_sort` /
`ej_product` return), and two such principal annotations of terms with the
same skeleton, typed in contexts related by `normal_ctx_move`, carry the
same flags. The second half needs "the inferred sort has the least family"
(if `A : tSort s` is the inferred sorting and `A : tSort s'` is any other,
`leq_sort s s'`, so `s'` propositional implies `s` propositional), which is
the bidirectional principality statement at sorts. It has to hold on BOTH
sides of `align_checked_pair`: the reannotated `defs` and the generated
reference block, which is produced by the guard and is not the output of
`annotation_derivation`; either the generator is shown to emit least
flags, or the comparison is weakened.

Three ways out, for the owner:

(a) `model_sort_view` compares flags only where the PCUIC guard reads them.
    Changing it is an executable change of the PCUIC guard: excluded by the
    rules of this session.
(b) Keep the functions, prove the principal flag theorem for reannotated
    terms and for the generated reference, then apply the patch. Large:
    `chain_prop_flag` becomes one directional (`leq`), and the section
    l.2985 to 4780 must be redone with "least flag" in place of "the flag".
(c) Drop the Template soundness of the elimination guard on this branch
    (keep completeness `C.elim_guard_acceptance_complete`, which is
    unaffected, and the PCUIC side `elim_guard_checker_correct`, which the
    set model uses), and state soundness as the conditional theorem the
    patch already proves: `template_elim_guard_sound_from_recovery` with
    the premise `model_views` left to the caller.

### 5. Third finding: the tests file is red on its own

MACHINE. `TemplateFixElimGuardTests.v` l.430 to 433, before it imports the
correctness file: `exact (conv_beta typing Σ cx .. judgeY codsort preturn
argX lambdatyped)` no longer checks, because commit f151cdc11 "Option A
(beta only)" gave `conv_beta` (`pcuic/theories/PCUICCumulativitySpec.v`
l.1463) eight premises (the four of the redex at the application's
annotations, then the same four at the lambda's own annotations). Passing
the four available proofs twice does not typecheck as is. With that step
admitted in the scratch copy, the rest of l.1 to 527 compiles. Not
repaired here.

### 6. Option A fixpoint premise, in the light of the ruling

Question: do reannotated fix bodies have leading lambda annotations equal
(or equal up to `tUp`) to the fix type's product domains, to the depth each
guard reads, so that domain agreement can be obtained inside the set model
guard soundness instead of in `type_Fix`?

READ. No, on both counts.

- Reannotation does not produce syntactic agreement.
  `TemplateBidirectional.annotation_derivation`: `annotate_mfix_cons` sorts
  the type (`ej_sort Γ rd.dtype d.(dtype) d.(dsort)`) and CHECKS the body
  (`ej_check (Γ,,,Ξ) rd.dbody d.(dbody) (lift0 #|Ξ| d.(dtype))`);
  `annotate_check` is inference followed by one conversion test;
  `annotate_Lambda` takes the domain from the raw Template lambda's own
  annotation. So the lambda domains of a reannotated body are the user's
  domains, convertible to the product domains of the type, not equal:
  `Fixpoint f (n : nat) : T := fun (n : id nat) => ..` reannotates with
  `id nat` against `nat`. Agreement up to conversion is what the trace
  gives, and turning it into the membership the Aczel reading needs is
  product injectivity plus soundness of conversion in the model.
- The set model guard soundness has no trace. Its interface is
  `semantic_guard_sound_with_induction`
  (`setmodel/theories/SetModelGuardSpecification.v` l.138): `sgs_fix`
  receives `fix_prems Σ g Γ mfix` (`setmodel/theories/Core/ModelSound.v`
  l.2219), that is the premises of `type_Fix` under the model's induction
  hypothesis, for ANY PCUIC block reached by the induction on a typing
  derivation. PCUIC typing derivations are not reannotation outputs
  (substitution instances, reducts, the generated reference blocks), and
  `GuardShape` (`setmodel/theories/Inductive/GuardShape.v`) only fixes the
  obligation list and excludes cofixpoints. The guard's own view of the
  block (`def_shape_lk`, `strip_lambdas`, `relprods`) is read on that
  arbitrary block. The reannotation relation lives on the Template side
  (`safechecker`), which the model does not see.

READ plus HAND. What the model can use is exactly `fix_prems`, and its last
component is already a per guard typing channel:
`All (on_obligation ..) (guard_obligations Σ mfix)`, the existing class
field (`pcuic/theories/PCUICGuard.v` l.15, premise of `type_Fix` at
`PCUICTyping.v` l.521, transport laws in `PCUICGuardObligations.v`,
induction hypothesis included in `fix_prems`). An obligation is
`Γ ,,, ob_ctx ⊢ ob_term : ob_type` in closed form. The four judgments of
the proposed walk (`Δ ⊢ A : tSort s1`, `Δ' ⊢ tRel 0 : lift0 1 AL`,
`Δ' ⊢ BL : tSort s2L`, `Δ' ⊢ b' : BL`) are of that form, with the
recursive calls abstracted as the structural guard already does in
`def_obligations` (`guard/Structural/Checker/PCUICFixShape.v` l.455 to
490). So the class change can be avoided WITHOUT the reannotation fact:
each guard appends its domain obligations, to its own depth `m`, to its
`guard_obligations`; `type_Fix`, `conv_Fix` and the class stay as they
are; the model reads them from `fix_prems` in `uncn_lambdas`.

What would have to be proved for that route:
1. per guard, the transport laws of `GuardObligationsCorrect` for the
   enlarged list (for the structural guard this is the fuelled
   `dom_obligations` lemma of the previous section with `n` read off
   `def_shape`; for replay and nested list, depth `S rarg`);
2. that the bodies' reference to the block (`fix_context`) fits the closed
   form of `on_obligation`, whose context is `Γ` alone: the walk's
   judgments mention only the type's domains and the lambda annotations up
   to the last one, `b' : BL`, which sees the recursive calls and must be
   abstracted like the existing branch obligations (HAND, not checked);
3. on the Template side, `TemplateGuardObligations` (l.184) for each guard:
   an accepted typed block has typed obligations. This is where the user's
   remark helps: for a reannotated block the domain obligation follows from
   the `annotate_check` conversion and product injectivity
   (`DeepTypeCtorInjStatement` is a hypothesis there). But the class is
   stated over arbitrary typed blocks, without trace, like
   `TemplateGuardCorrespondence`; it would have to be consumed through a
   reannotation version, as in 1 above. For an arbitrary typed block the
   obligation is derivable too, by inversion of the body typing and
   product injectivity, so the trace is a convenience, not a need;
4. on the model side, the restatement of `uncn_lambdas` with semantic
   obligations for an arbitrary `m` (unchanged from the previous section).

Assessment: the reannotation ruling does not remove the premise; the
existing `guard_obligations` field probably removes the need for
`guard_depth`. The open risk is point 2 and the producers of typing
derivations (every place that builds `type_Fix` must now supply the larger
list, which is what the class laws are for). Not implemented, not compiled.

## Option A, fixpoints: domain obligations through guard_obligations (check)

Read only design check on tip 59b0147bf, no tracked source changed, no
package built. Idea checked: leave `type_Fix`, `conv_Fix` and the
`GuardChecker` class alone, and let each guard append the four judgments
per lambda level to its own `guard_obligations Σ mfix`. Scratch file,
compiled against the current pcuic objects (rc=0, no `Admitted`, only the
primitive type axioms under `Print Assumptions`):
`/home/rocq4lean/metalean-handoff-20261204/r188/prople/DomObligations.v`.

Short verdict: the form fits and the laws are satisfiable (the feared
obstruction on reannotation does not exist, and the real one, the raise
law, has a compiled way around it). The route is nevertheless MORE invasive
than `guard_depth` for the guard package, because the list is read by an
executable obligation checker, pinned by regressions and by three "the list
is `[]`" facts, and because the only producers on the Template side exist
only for guards whose list is empty.

### 1. Shape of obligations, and the candidate definition

READ. `pcuic/theories/PCUICFixObligation.v`: `fix_obligation` is
`{ ob_ctx ; ob_term ; ob_type ; ob_sort }`, meaning
`Γ ,,, ob_ctx ⊢ ob_term : ob_type` with `ob_type` of sort `ob_sort`, and
`on_obligation P Γ ob := P Γ (ob_lambda ob) (ob_pi ob) × P Γ (ob_pi ob)
(tSort (ob_pi_sort ob))`, the closed lambda at the closed product. The
context is `Γ` ALONE: the premise of `type_Fix` (`PCUICTyping.v` l.521) is
`All (on_obligation (typing Σ) Γ) (guard_obligations Σ mfix)` and
`guard_obligations` takes `Σ` and `mfix` only, no `Γ`, no `fix_context`.
`conv_Fix` (`PCUICCumulativitySpec.v` l.1430) asks the lists of both blocks
as two separate premises.

READ. The structural obligations (`branch_obligation`,
`guard/Structural/Checker/PCUICFixShape.v` l.380 to 500) never mention the
fix variables: `ob_ctx := ih_context brctx ihs ++ brctx ++ fs_rest ++
fs_tele` is built from the TYPE's telescope, and the term comes out of
`abstract`, which replaces each recursive call by an induction hypothesis
variable and fails if a fix variable remains. That abstraction is not
available here: `AL`, `BL` and `b'` are arbitrary terms under
`fix_context` (a body lambda below the recursive argument contains the
whole match). So the four judgments can only be put in closed form by
abstracting over the fix variables themselves, `ob_ctx := F ,,, Δ'` with
`F` a copy of the fix context.

Candidate (COMPILED definition):

```
Definition base_def d := {| dname := d.(dname); dtype := strip_up d.(dtype);
  dsort := strip_up_sort d.(dsort) d.(dtype); dbody := d.(dbody); rarg := d.(rarg) |}.
Definition base_fix_context m := fix_context (map base_def m).
Fixpoint dom_obs F n Δ b T := match n with 0 => [] | S n =>
  match b, strip_up T with
  | tLambda naL s1L s2L AL BL b', tProd na s1 s2 A B =>
    let Δ' := Δ ,, vass na s1 A in
       mk (F ,,, Δ)  A        (tSort s1)   (Sort.super s1)
    :: mk (F ,,, Δ') (tRel 0) (lift0 1 AL) s1L
    :: mk (F ,,, Δ') BL       (tSort s2L)  (Sort.super s2L)
    :: mk (F ,,, Δ') b'       BL           s2L
    :: dom_obs F n Δ' b' B
  | _, _ => [annotation_mismatch] end end.
Definition dom_obligations_as_fix_obligations depth mfix :=
  flat_map (fun d => dom_obs (base_fix_context mfix) (depth d) []
                       d.(dbody) (lift0 #|mfix| d.(dtype))) mfix.
```

Three choices in it, each forced:

- `F` is the fix context at `strip_up` of each signature (innermost sort),
  not `fix_context mfix`. Reason: the raise law (section 2).
- a failed shape test emits `annotation_mismatch` (the untypable obligation
  the structural guard already uses, `PCUICFixShape.v`), so that "the
  obligations are typed", which is a hypothesis of the transport laws,
  implies `depth_ok`.
- `depth : def sort term -> nat` is the guard's own number (`S rarg +
  #|fs_rest|`, `S rarg`, ..).

COMPILED. `close_ob` (an open judgment plus the sorting of its type gives
`on_obligation`, by `type_annotated_lambda_prod` and `type_annotated_prod`
of `PCUICAnnotatedSpine.v`), `dom_obs_typed` and

```
Lemma dom_obligations_typed depth Γ mfix :
  All (fun d => no_root_up d.(dtype)) mfix ->
  All (fun d => agree (depth d) d.(dbody) (lift0 #|mfix| d.(dtype)) ×
       ∑ U, Σ ;;; Γ ,,, fix_context mfix |- d.(dbody) : U) mfix ->
  All (on_obligation (typing Σ) Γ) (dom_obligations_as_fix_obligations depth mfix).
```

where `agree n b T` says that the first `n` lambdas of `b` carry the name,
domain sort and domain of the products of `T` syntactically. So with
syntactic agreement the obligations follow from the ordinary body premise
alone (inversion of the lambda, `type_Rel`, one weakening), with no
injectivity. `b' : BL` is faithful in this form: the recursive calls are
the variables of `F`.

HAND, not compiled. (a) Signatures with a `tUp` at the root: the body is
typed in `Γ ,,, fix_context mfix` and must be moved to
`Γ ,,, base_fix_context mfix`; this is the identity substitution, with the
fix variables retyped by `type_Raise` (`PCUICTyping.v` l.563, term
unchanged). (b) Without syntactic agreement (the normal case, see the
previous section: `annotate_Lambda` keeps the user's domain), judgment 2
`Δ' ⊢ tRel 0 : lift0 1 AL` needs `A <= AL`, obtained from
`Π AL BL <= Π A B`, that is product injectivity. Nothing weaker gives it.

Gap found (HAND). The closed form loses information exactly where the
model needs it. Opening `Γ ⊢ λ ctx. t : Π ctx. T` in the Aczel model is
fine when `ob_sort` is not propositional (lambda and product have the same
`ob_ctx`, so the domains agree syntactically). When `ob_sort` is
propositional the closed lambda is the empty set and one gets only
`∅ ∈ ⟦T⟧` at each tuple. For judgment 4 that is what `fix_read_sem` asks.
For judgment 2 with `s1L` propositional it gives `∅ ∈ ⟦AL⟧`, and the model
needs `a ∈ ⟦AL⟧` for `a ∈ ⟦A⟧`: it must know that `s1` is propositional
too. Repair: `dom_obs` also tests `Sort.is_propositional s1 ==
Sort.is_propositional s1L` and emits `annotation_mismatch` otherwise (the
structural list already contains such sort kind tests, `PCUICFixShape.v`
l.190, 338, 426, 450); then judgment 1 gives `⟦A⟧ ⊆ 1`. The compiled file
does NOT contain this test.

### 2. The laws

READ. `GuardObligationsCorrect` (`pcuic/theories/PCUICGuardObligations.v`
l.112) has seven laws, ALL equalities of lists:

1. `guard_obligations_lookups`: same list in `Σ'` when the lookups agree;
2. `guard_obligations_complete`: same list in `arities_env Σ kn md`;
3. `guard_obligations_arities_swap`;
4. `guard_obligations_subst_instance`: `= map (si_ob u) ..`;
5. `guard_obligations_inst`: `= map (inst_ob σ) ..`, under `fix_guard`,
   `wf Σ` and typed obligations;
6. `guard_obligations_rename`: `= map (inst_ob (ren f)) ..`;
7. `guard_obligations_raise`: `fix_guard Σ Γ mfix -> raised_mfix mfix mfix'
   -> guard_obligations Σ mfix' = guard_obligations Σ mfix`, where
   `raised_mfix` wraps some signatures as `tUp d.(dsort) s d.(dtype)`.

No law compares the lists of two blocks related by `eq_term`, `upto_names`
or reannotation: `guard_eq_term_condition` and `guard_raise_condition`
(`PCUICGuardSpecification.v`) are about the guard PREDICATE, and `conv_Fix`
carries both lists. So the obstruction expected on reannotation is absent.

The one law that compares two different blocks is 7, and it is the real
constraint: `fix_context mfix'` has the raised types, so an obligation over
`fix_context` is NOT invariant, while every existing obligation is (none
mentions the fix variables). It is used in exactly one place,
`Conversion/PCUICNormalSound.v` l.6645 (`fix_guard_raise`, both sides of
`fix_up_assembly`). Taking `F` at `strip_up` repairs it.

COMPILED (generic, for any `depth`):

- `dom_obligations_raise : (forall s d, depth (up_def s d) = depth d) ->
  raised_mfix mfix mfix' -> dom_obligations_as_fix_obligations depth mfix'
  = dom_obligations_as_fix_obligations depth mfix` (law 7);
- `dom_obs_inst`, and `dom_obligations_inst : (forall k d, depth (map_def
  (inst σ) (inst (up k σ)) d) = depth d) -> forallb (fun d => prod_headed
  d.(dtype) && depth_ok (depth d) d.(dbody) d.(dtype)) mfix ->
  dom_obligations_as_fix_obligations depth (inst_mfix mfix σ) = map
  (inst_ob σ) (..)` (law 5, hence 6 with `σ := ren f`); it reuses
  `depth_ok_inst` of `DepthCheck.v`. `prod_headed` (the signature is a
  product under its lifts) is needed because `strip_up` does not commute
  with `inst` on a variable head.

HAND for the rest. The side condition of law 5 follows from the typed
obligations when every `depth d >= 1` (a failed test emits the untypable
obligation); laws 1 to 3 hold because the list depends on `Σ` only through
`depth`, like the existing list; law 4 is the same induction as law 5,
easier (`strip_up` commutes with `subst_instance` unconditionally), plus,
if the sort kind test of section 1 is added, invariance of
`Sort.is_propositional` under instantiation, which the structural law proof
already needs for its own tests.

Per guard:

- structural: `depth d := S d.(rarg) + #|fs_rest|` from `def_shape`;
  invariant under `inst` by `def_shape_inst`
  (`PCUICFixShapeInst.v` l.260, READ), under `up_def` because `relprods`
  and `strip_prods` read through `strip_up` (READ, not compiled). When
  `def_shape` fails the list is already `[annotation_mismatch]`. Satisfied.
- replay and nested list: `depth d := S d.(rarg)`, a function of `rarg`
  only, so all invariances are trivial. Satisfied as far as the LAWS go;
  see section 3 for why these guards are the expensive ones.
- elimination guard: today its list is `[]`. Its model proof reads the body
  lambdas against the WHOLE spine of the type
  (`guard/Elimination/Instance/PCUICFixElimGuardSemanticsCorrect.v` l.429,
  `lam_dom` inside the recursion of `elim_body_at`), so under Aczel
  functions it needs domain obligations too, with depth the length of its
  spine. I did not check that this depth is stable under substitution.

### 3. Who proves the obligations

READ. In pcuic nobody produces them, they are carried (inversion lemmas,
`PCUICNormalSound.v` 6210/6632/7730, `PCUICNormalCertificate.v` 755,
`PCUICErasureNormalDeterminism.v` 5648) or transported by the laws.

READ. On the Template side the only producer is the class
`TemplateGuardObligations`
(`safechecker/theories/template-typechecker/TemplateGuardSpecification.v`
l.184): from `wf_local`, typed signatures, typed bodies and a successful
`template_guard` it must give `∥ All (on_obligation (typing Σ) Γ)
(guard_obligations Σ mfix) ∥`. Three facts:

- its field has NO `DeepTypeCtorInjStatement` or `DeepNormalizationIn`
  hypothesis; those appear only in `template_guard_sound` (l.217 to 236),
  which calls the field. By section 1 (b) the domain obligations of a block
  with convertible, not equal, annotations need product injectivity. So the
  field's STATEMENT would have to gain the injectivity hypothesis, in an
  interface file of safechecker consumed by `TemplateDirectKernelCompleteness`,
  `TemplateNestedKernel`, `TemplateSealedKernel`,
  `TemplateDirectInductiveCorrectness`;
- it has exactly two instances, both by `template_guard_obligations_none`
  (the list is `[]`): `guard/Unchecked/Checker/TemplateDirectUnguardedGuard.v`
  l.123 and `guard/Elimination/Template/TemplateFixElimGuardCorrect.v`
  l.5017. With a non empty elimination list the second one becomes a real
  proof (inversion of each body lambda, injectivity, the retyping of the
  fix variables), new work in a file of the guard package;
- for the guards whose list is not empty the class is REFUTED today:
  `guard/Replay/Regressions/LeanGuardBoundary.v` l.275 to 283
  (`obligation_law_fails`) and
  `guard/Nested/Checker/TemplateNestedStructuralGuardBoundary.v` l.341
  (`nested_guard_obligations_impossible`). Those guards produce their
  obligations by other means, next point.

READ. A second fact pins the empty list in pcuic:
`GuardAcceptsEliminators.eliminator_guard_no_obligations : forall Σ defs,
guard_obligations Σ defs = []`
(`SyntacticPositivity/PCUICEliminatorsSpecification.v` l.30, used at
`PCUICSyntacticPositivityEliminatorsCorrect.v` l.10667, instance at
`guard/Elimination/PCUIC/PCUICFixElimGuardCorrect.v` l.2442). It would have
to become "the obligations of a generated eliminator block are typed";
`dom_obligations_typed` is the lemma for it if the generator copies the
domains (not checked).

READ. An EXECUTABLE obligation checker exists and is run by guards:
`guard/Replay/Model/ReplayObligations.v` (built by setmodel only):
`check fuel Γ t T` (l.68) is a syntax directed sufficient test, types
compared with `==`, no case for `tFix` or `tCase`; `obligations fuel Γ obs`
(l.143) runs it on `ob_lambda`/`ob_pi` of every element of the list;
`pending` (l.424) returns the unresolved ones. It is called on the guard's
whole list by the replay guard (`Replay/Semantics/ModelReplayGuard.v`
l.1159 to 1162, `supplemental`, a conjunct of the guard decision; also
l.1168, 1259, 1412) and by the nested certificates
(`NestedCertificate.check`, `AutomaticNested.check` l.164,
`AmbientMethods.check` l.1095, `MultipleBlocks.check` l.809,
`CandidateTyping.certificate`; guard/README.md l.209 "The obligation
checker resolves both bodies", l.606). HAND consequence: appended domain
obligations go through this test. Judgment 2 passes only when `AL` equals
`A` syntactically, and judgment 4 `b' : BL` is the typing of the whole
remaining body, typically a match, for which `check` has no case. So
either these guards start REJECTING blocks they accept today, or
`check` is extended to matches and fixpoints (a type checker), or the
domain part is kept out of the executable test and discharged elsewhere,
which is a second list, that is `guard_depth` under another name. The
regressions pin the present behaviour by `vm_compute`:
`Replay/Regressions/ModelLeanGuardTests.v` l.93, 162, 169, 174 to 180,
783, 804, 952 (`#|pending ..| = 1`), `LeanGuardBoundary.v` l.299.

The LN kernel and the direct checker do not run an obligation checker
themselves; they take `TemplateGuardObligations` as a class parameter.

### 4. Model side

READ. `fix_prems` (`setmodel/theories/Core/ModelSound.v` l.2219 to 2226)
gives, for each element of `guard_obligations Σ mfix`, `TPX Γ (ob_lambda
ob) (ob_pi ob)` and `TPX Γ (ob_pi ob) (tSort (ob_pi_sort ob))`, typing plus
the semantic property (l.788). The only caller of `uncn_lambdas`
(`setmodel/theories/Inductive/ModelFix.v` l.413 to 437) is `finner_body`
(l.539), with `E := ctx_env #|mfix| (List.rev l) γ` for ANY list `l` of
values in the interpretations of the signatures (hypothesis `hbody` of
section `FixRec`, l.452). An obligation over `F ,,, Δ'` opens at exactly
those tuples, and `interp (tUp _ _ A) = interp A`
(`Core/ModelInterp.v` l.173), so taking `F` at `strip_up` costs nothing.
The information is available in the needed form.

Restated hypothesis (HAND, setmodel objects are stale, nothing compiled):

```
Fixpoint dom_sem m t γ E body : Prop := match m with 0 => True | S m =>
  match body, strip_up t with
  | tLambda _ s1L s2L AL BL b', tProd _ s1 s2 A B =>
      forall a, a ∈ interp g v γ A ->
        a ∈ interp g v E AL
        /\ (Sort.is_propositional s2L ->
              interp g v (scons a E) b' ∈ interp g v (scons a E) BL)
        /\ dom_sem m B (scons a γ) (scons a E) b'
  | _, _ => False end end.
Lemma uncn_lambdas m t γ body inner E e :
  FixShape.strip_lambdas m body = Some inner -> relprods m t ->
  dom_sem m t γ E body -> e ∈ dsetn g v m t γ ->
  uncn m t (interp g v E body) e ≡ interp g v (tenvn m E e) inner.
```

`dom_sem` replaces `interp g v E body ∈ interp g v γ t`, and the two
places where the present proof uses `lam_dom` and `empty_not_in_pi` use its
first and second conjunct. `finner_body` obtains `dom_sem` from the
obligations of the definition, opened at `l` and the prefix of `e`; the
first conjunct at a propositional `s1L` needs the sort kind test of
section 1. `GuardShape.gsh_obligations`
(`setmodel/theories/Inductive/GuardShape.v` l.10 to 13) is an EQUALITY of
the guard's list with `FixShape.fix_obligation_list` and must be restated
(the list ends with the structural one, or contains both parts).

### 5. Counts

READ. 29 record sites define `guard_obligations` under guard/. 6 are `[]`
(elimination, unchecked, always reject, `Tests/Irrelevant`, `Tests/Rose`,
`Nested/Model/ScopedDescent`); 23 are not: structural 1, replay 8
(`ModelReplayGuard.v` 1060, 1070, 1858, 1861, `RepresentativeReplay`,
`LookupReplay`, `ClosedReplay`, `ReplayFallback`), nested 11
(`Nested/Checker` 5, `Nested/Model` 6), tests 3 (`Tree`, `Walk`,
`Global`). Lists that would change: those 23, plus the elimination guard
(section 2), so 24; `Tests/Rose` and `ScopedDescent` not checked.

Seven law proofs: about 12 to 14 distinct `GuardObligationsCorrect` or
`GuardCheckerCorrect` proofs, about 10 with a non empty list
(`structural_guard_obligations_correct`, `nested_structural_correct`,
`open_structural_correct`, `method_structural_correct`,
`CertifiedCallbacks.correct`, `AutomaticNested.correct`,
`MethodInstances.correct`, `MultipleBlocks.correct`, replay
`closed_correct` and `fallback_correct`), plus the elimination one, which
stops being trivial. With the generic lemmas of `DomObligations.v` each
law for `old ++ dom` is the old proof plus one rewrite, provided the
guard's depth is shown invariant.

Compiled by setmodel only (objects stale in this tree): every replay guard
and its laws, all of `Nested/Model`, `Nested/Instance`, the
`Elimination/Instance` model proof, `ReplayObligations.v`, and the
regressions (about 68 of the 123 files of guard/). Compiled by safechecker:
`Structural/Checker` and `Nested/Checker` (5 instances, 4 law proofs),
`Elimination/Template`. Compiled by pcuic: `Elimination/PCUIC`,
`AlwaysReject/PCUIC`.

### 6. Verdict

Viable in principle, not recommended.

What holds: the closed form can express the four judgments faithfully
(over the fix variables), the list satisfies all seven laws for the
structural, replay and nested guards with a generic library (raise and
inst laws compiled, the others by the same pattern), no law compares
blocks along `eq_term` or reannotation, and `fix_prems` hands the model
exactly what `uncn_lambdas` needs.

Obstructions, in order of weight:

1. Producers. The obligations are provable only with product injectivity,
   and the one Template side producer, `TemplateGuardObligations`, neither
   has that hypothesis nor any instance for a guard with a non empty list
   (two instances by `[]`, two refutations). The elimination guard, which
   is one of the two, needs domain obligations. So the route changes a
   safechecker interface statement and the pcuic class
   `GuardAcceptsEliminators`, which is what it was meant to avoid.
2. The executable obligation checker of the replay and nested guards would
   be run on judgments it cannot decide (`b' : BL`), changing guard
   decisions and pinned regressions, all in setmodel only files.
3. The propositional gap of section 1, repairable by a sort kind test.

Comparison with `guard_depth`. In both routes the per guard datum is the
same number and its invariance under substitution and raising. With the
class field, guards add one definition and its invariance facts; their
obligation lists, the executable checker, the regressions, the three `[]`
facts and `TemplateGuardObligations` are untouched; the judgments are a
premise of `type_Fix`/`conv_Fix`, generated once in pcuic by the function
of `DomObligations.v`, and produced by the carriers and by producers that
already hold `DeepTypeCtorInjStatement`. The cost is the visible change of
two rules and one class. With the obligation route the rules and the class
keep their text, and the cost lands on 24 lists, about 11 law proofs, an
executable checker, two interface statements and the regressions, most of
it in files of the other contributors that only setmodel compiles.
`guard_depth` is the less invasive route for the guard package.

Usable under either route: `DomObligations.v` (definition in closed form,
`close_ob`, `dom_obs_typed`, raise and inst laws). If the premise goes into
`type_Fix`, the same list can be stated there with `on_obligation`, and the
`strip_up` fix context is still what makes it invariant under `up_def`
(needed by `fix_up_assembly`).

### Read, compiled, hand

- Compiled: `DomObligations.v` only (definitions, `dom_obligations_raise`,
  `dom_obs_inst`, `dom_obligations_inst`, `close_ob`, `dom_obs_typed`,
  `dom_obligations_typed`).
- Read: every file and line cited above.
- Hand: retyping the fix variables at `strip_up`; the need for injectivity
  without syntactic agreement; laws 1 to 4 and 6 for the appended list; the
  depth invariances per guard; the propositional gap and its repair; the
  behaviour of `ReplayObligations.check` on the new obligations; `dom_sem`
  and the restated `uncn_lambdas`.

## Elimination guard, least kind ruling: counterexample (STOPPED)

Tip before this session fceec29a4. Ruling received: "inferred types are
principal, which means the sort is the least kind, you should be able to
prove it", that is option (b) of "Elimination guard after rebase": prove a
principal flag theorem and use it in place of `chain_prop_flag`. Verdict:
STOPPED at the paper check, before any long proof. The premise of the
ruling fails in this development, and the root statement of
`wip-elim1.patch` appears false for an arbitrary well formed environment.
`TemplateFixElimGuardCorrect.v` is unchanged (the patch was applied, read,
and reverted; it still applies to this tip). Tags: MACHINE, READ, HAND.

### 1. Where the flags come from

READ (`safechecker/theories/template-cumulativity-checker/TemplateBidirectional.v`
l.163, `annotation_derivation`).

- No rule outputs `tUp` or `tUpA`. `annotate_check` is inference followed
  by ONE conversion test at a common sort `s` (both `inferred` and
  `expected` sorted at the same `s`); it never inserts a lift.
- `annotate_Rel` infers `lift0 (S n) decl_type`, `annotate_Const` the
  declared type: the inferred type of a variable or constant is its
  declared type, as written.
- `annotate_Lambda` caches `B`, the type inferred for the body, and `sB`
  from `ej_sort (Γ ,, vass na sA A) (trans B) B sB`. So `B` must itself be
  an output (hence without lift node outside application caches), and `sB`
  is the sort of `B` as written (`annotate_sort`: `whred` of the inferred
  type of `B` to a sort). `B` is NOT normalised.
- `annotate_App` caches the `A`, `B`, `sA`, `sB` of the `whred` product of
  the head's inferred type; `annotate_Prod` caches the inferred sorts.
- The reference block is `gen_elim_block mib kn u s`
  (`PCUICSyntacticPositivityEliminators.v` l.383): not an output of the
  annotation relation. Constructor argument types and indices are COPIED
  from `mib`, caches included, so its flags at those positions are whatever
  the environment stores.

READ (`pcuic/theories/PCUICTyping.v`). `type_Lambda` asks `B : tSort s2`
and `t : B` for ANY type `B` of the body; `type_Lower` gives `t : A` from
`t : tUp s s' A`; `type_Conv` is conversion at a common sort.

### 2. The premise is false: the inferred kind is not least

Inference does not look through a type that REDUCES to a lift. Let the
environment have `F : Prop` and the defined constant
`C : Type0 := tUp sProp Type0 F`, and let `q : C`. Then `q : F` as well
(`conv_delta`, `type_Conv`, `type_Lower`), and for the Template term
`fun y : C => q`:

    inferred (annotate_Rel, annotate_Lambda):  tLambda _ Type0 Type0 C C q   flag Type
    also typed (type_Lambda at body type F):   tLambda _ Type0 sProp C F q   flag Prop

Same annotation skeleton, same context, both typed, and the INFERRED cache
is the higher one. So "the sort cached by inference is the least kind" is
false, and so is every statement of the form "the flag of a principal
cache is determined by skeleton and context among typed terms". A local
definition `Z := tUp sProp Type0 P` in the context does the same without a
constant. The adversarial shapes named in the plan do not by themselves
give this: with `x : tUp sProp Type0 P` in context, `fun y => x` is not
reannotable at all (the codomain `tUp ..` is not an output), and an
application whose head type is a stuck lift of a product is not either
(`annotate_product` needs `whred` to a product, no `tUpA` is inserted).
The failure needs a lift that is hidden behind a redex.

The true statement in that direction is determinism: two OUTPUTS of the
annotation relation for the same Template source in the same context
agree. It does not apply to the reference block, which is generated.

### 3. Consequence for the root statement (MACHINE on the executable side)

Scratch file
`/home/rocq4lean/metalean-handoff-20261204/r188/prople/LeastKindCx.v`
(compiled with `rc.sh`, `rc=0`; every example by `vm_compute`).
Environment `Σ`: axiom `F : Prop`, constant `C : Type0 := tUp sProp Type0 F`,
and

    Inductive I : C -> Type0 := c : forall q : C, I ((fun y : C => q) q)

where the redex in the index is stored with the LOW annotation
(`B := F`, `sB := sProp` on the lambda and on the application node).
`reference := gen_elim_block (block F sProp) I [] Type0` and
`candidate := gen_elim_block (block C Type0) I [] Type0`, the same
eliminator with the HIGH annotation (`B := C`, `sB := Type0`) on the copies
of the redex. Checked:

- `same_skeleton`: `nl (annotation_skeleton (tFix candidate 0)) = nl (annotation_skeleton (tFix reference 0))`;
- `same_erasure`: `map template_erased_definition candidate = map template_erased_definition reference`;
- `views_differ`: `forallb2 check_component_model_view candidate reference = false`;
- `verdicts`: `TemplateFixElimGuard.check_fix staged [] (map template_erased_definition candidate) = true`,
  `PCUICFixElimGuard.check_fix Σ [] reference = true`,
  `PCUICFixElimGuard.check_fix Σ [] candidate = false`;
- `staged_ok`: `staged_declarations_translation Σ.1.(declarations) staged`.

HAND (not machine checked):

- `Σ` is well formed: the low redex is typed (`q : C`, delta, `type_Lower`,
  `type_Lambda` at `F : Prop`, `type_App`), and is an index of type `C` by
  `type_Raise` and conversion; `leq_sort sProp Type0` holds on this branch.
- The Template erasure of `candidate` (which is also that of `reference`)
  is reannotable, and ANY output `d` of the annotation relation on it has
  the high flag at the redex in the minor premise: `annotate_Rel` gives `C`
  for `q`, `annotate_Lambda` copies it, and the sort of `C` is unique
  (`sort_of_type_compare`), not propositional. So
  `model_sort_view d.(dtype)` differs from the reference's and
  `PG.check_fix Σ [] d = false`, whatever its other caches are, while the
  Template verdict only reads the erasure and is `true`.
- Reannotation succeeds: the two places where the stored low redex meets
  the user's high one (`c q : I low` against the motive's domain `I high`,
  and the branch type) are `annotate_check` conversions between typed terms
  with EQUAL erasure, convertible by
  `PCUICCertifiedNormalComputation.erasure_coherence`. That the executable
  `isconv_term_view` answers `true` on them was not run.

If the three hand points hold, `template_elim_guard_sound` with the
`annotation_derivation` hypothesis (the statement of `wip-elim1.patch`) is
FALSE for this `Σ`: the trace, typing and Template acceptance hold and
`PG.check_fix` is `false`. The counterexample needs an environment whose
stored annotation is not the one inference would produce; `wf Σ` allows it.

### 4. What would make option (b) true (for a ruling)

(b1) Add a premise that makes the reference principal too. Either on the
     environment ("every declaration of `Σ` is an output of the annotation
     relation", no such predicate exists today; then the reference, being
     copies of declaration data plus generated nodes, would need a proof
     that the generator's own caches are the inferred ones), or directly on
     the block: the reference `gen_elim_block ..` is itself reannotation
     stable. Then the comparison is determinism of inference on equal
     skeletons, and the section l.2985 to 4780 has to be redone on that
     basis (it currently compares two ARBITRARY typed terms, which is the
     false part).
(b2) Make inference produce the least kind: lower through `whred` to a
     lift in `annotate_Lambda` / `annotate_App`. Executable change of the
     reannotator; not least for the reference either without (b1).
(a) and (c) of "Elimination guard after rebase", section 4, are unchanged.

### 5. Tests file

MACHINE on the prefix. `TemplateFixElimGuardTests.v` l.430 to 433: the
`conv_beta` step is repaired by passing the four redex premises twice
(`judgeY codsort preturn argX judgeY codsort preturn argX lambdatyped`):
here the lambda's own annotations are those of the application node. Lines
1 to 527 with this change compile as a scratch copy (`rc=0`). The earlier
note saying that this does not typecheck was wrong. The file as a whole
stays red: from l.528 it requires `TemplateFixElimGuardCorrect`.

### Compiled, read, hand

- Compiled: `LeastKindCx.v` (scratch), the 527 line prefix of the tests
  file with the repaired step (scratch). No project build was run: no
  compiled source of a green file changed.
- Read: the annotation relation, the typing rules cited, the PCUIC guard.
- Hand: section 2 typings, the three points of section 3.

## Elimination guard, principal environment ruling: design check (STOPPED)

Tip before this session 285fe69de. Ruling received: "your counter example
use a constant whose type is not principal, if you assume that the global
context only has constants with principal types, it should be fine". Task:
add an environment hypothesis to `template_elim_guard_sound` and finish the
proof. Verdict: STOPPED at step 0 (design), before any proof. No tracked
source is changed; `wip-elim1.patch` was applied, read and reverted, and
still applies to this tip. No build was run (no compiled file changed).
Tags: READ, HAND. Nothing new is MACHINE in this section.

### 1. No determinism lemma, no environment predicate exists

READ. `annotation_derivation` is used in `TemplateBidirectional.v`,
`TemplateDirectReconstruction.v`, `TemplateCheckCompleteness.v`,
`TemplateDirectInductiveCorrectness.v`, `TemplateGuardReadback.v`,
`TemplateGuardSpecification.v` and the guard files. There is no
functionality or uniqueness lemma for it, and no predicate anywhere saying
that the declarations of `Σ` are annotation or elaboration outputs.
Determinism by source alone would not be enough anyway: `annotate_Cast`
drops the cast from the output and returns the user's type, so the user's
`source` and the erasure of the reference are different sources; the
statement needed is "two outputs with the same erasure have the same
flags".

### 2. H1 (declarations are annotation outputs) collapses to "no lift in the environment"

HAND, from READ of the rules. No rule of `annotation_derivation` outputs
`tUp` or `tUpA`, and `annotate_check` never inserts one. The caches of an
output are copies of inferred types, which are built from context types,
declared types, substitution, universe instantiation and `whred`. So, by
induction on the environment, H1 implies H0: no declaration of `Σ`
contains a `tUp` or `tUpA` node at all, caches included (modulo the lemma
"reduction of a lift free term in a lift free environment and context is
lift free", not proved). Under H1 the whole reannotated world never uses
Prop <= Type. H0 is a boolean predicate on `Σ`, and it excludes the
environment of `LeastKindCx.v` (the body of `C` is `tUp sProp Type0 F`).
`gen_elim_block` (`PCUICSyntacticPositivityEliminators.v`) constructs no
lift, so under H0 the reference is lift free too.

The naive "principal cache" predicate H2 has the defect already noted (a
bound `q : C` has the lower type `F` after delta), and a semantic version
("the weak head normal form of every cached type is hereditarily not a
lift") is not stable under substitution without a logical relation. The
syntactic H0 is the only invariant found that is closed under lifting,
substitution and instantiation for free.

### 3. The pipeline cannot discharge H0, H1, or any environment hypothesis today

READ. Two independent reasons.

- The contracts quantify over every well formed environment.
  `direct_kernel_blocks` (`TemplateDirectInductiveCorrectness.v` l.329) is
  `forall Σ ds, wf Σ -> staged_declarations_translation .. -> forall Γ co
  raw, ..`, and `guard_comparison_on` / `recover_on`
  (`TemplateGuardReadback.v` l.234, l.271) are of the same form. The PCUIC
  environment is never built; the certificate holds for all `Σ` over the
  Template declarations. An environment premise can be routed through
  `allow : block_restriction` (it receives `Σ` and `Γ`), so
  `elim_guard_compatible_on allow` can be stated under "allow implies the
  premise", but then `recover_on allow` has to prove the premise for an
  arbitrary well formed `Σ`, which is false (the counterexample is well
  formed). Discharging it needs `direct_kernel_blocks` and its clients
  restated over a restricted class of environments: a pipeline change.
- The elaborated environments DO contain lifts. The direct checker inserts
  a lift at check positions: `direct_spine_interpolant`
  (`TemplateDirectCheck.v` l.325, "a saturated spine at a sort is lifted
  outside the head"), witness `tUp x a h` at l.974, and
  `TemplateDirectDeclarationCheck.v` l.669 ("a context type is elaborated
  by inference alone and never coerced. A constructor index may be
  coerced"). Any declaration that uses a proposition where a type is
  expected (a constant `C : Type0 := F` with `F : Prop`, a constructor
  argument `Option (a = b)`) is elaborated with a `tUp`. Such an
  environment violates H0 and H1, although its annotations are principal
  in the sense of the ruling (inference plus a coercion at check
  positions). So "declarations are outputs of `annotation_derivation`" is
  not the notion of principal the pipeline implements; the right relation
  would be the direct checker's own elaboration, which today exists only
  as an existential PCUIC witness inside opaque proofs, with no relational
  specification of its caches.

Side remark for the owner. `annotation_derivation` never inserts a lift,
while environments have them at check positions. A block whose own check
positions need a lift (an argument `a = b` passed at a `Type` parameter)
has no `annotation_derivation`, so the `guard_comparison_on` contracts are
vacuous on it, and `recover_on` has to fail there or go another way. Not
investigated further.

### 4. What the proof would cost under H0 (plan, nothing compiled)

The comparison section of `TemplateFixElimGuardCorrect.v` (l.2985 to 4780
of the patched file) is generic: two typed terms with the same erasure in
`normal_ctx_move` related contexts. Its false core is `chain_prop_flag`.
The replacement under H0 (plus "Γ is lift free", needed because the root
theorem takes an arbitrary `Γ`; or a proof that the closed block never
reads `Γ`):

(L) `Chain Σ Γ A B`, `A : tSort s`, `B : tSort s'`, `A`, `B`, `Γ`, `Σ`
    lift free, then `is_propositional s = is_propositional s'`.

Tools that exist: `PCUICChainCollapse.chain_lagree` (weak head normal ends
of a chain agree: products with chain related domains and codomains,
`chain_product_codomains`; non products convertible at one sort; or two
nodes of a cumulative block), `whnf_at_sort`, `sort_of_type_compare`,
`prod_typed_kind`. Missing:

1. lift freeness is preserved by the certified reduction behind
   `whnf_at_sort` / `deep_type_normalization_in` (induction over the
   `certified_derivation` rules, with lift, substitution, instantiation,
   iota, fix unfolding, projections, primitives);
2. (L) itself: the lift can sit in the codomain of a product
   (`tProd na sA s' A (tUp sB s' B)`, `lift_whnf`), so the argument
   recurses through product codomains and needs an induction on the deep
   normal form, plus transport of the right hand codomain from the context
   `Γ ,, A'` to `Γ ,, A` along a chain;
3. outputs of `annotation_derivation` are lift free, caches included
   (induction on the relation, uses 1 for `whred`);
4. `gen_elim_block` preserves lift freeness (syntactic, through the whole
   generator);
5. the 1400 line comparison section redone with lift freeness carried
   through the zeta substitutions `σ`, `τ` of `substituted_prop_flags`
   (every lemma statement changes).

Estimate: several thousand lines, items 1 and 2 in machinery (certified
normal forms) not touched before in this exploration. Not started, because
of section 3: the hypothesis it would serve cannot be discharged by the
pipeline and excludes every environment that uses Prop <= Type.

An alternative with a smaller proof: assume directly that the reference
block of each declared inductive is an output of `annotation_derivation`
of its own erasure, and prove determinism of the relation up to casts,
binder names and weakening of `Γ` (needs determinism of `whred`,
`PCUICDeepNormalDeterminism`). It is a hypothesis on the environment and
the generator together, it is not the ruling, and the pipeline cannot
discharge it either (same two reasons).

### 5. For a ruling

(r1) Accept H0 ("no lift node in `Σ` and `Γ`") as the hypothesis, knowing
     it is not dischargeable for environments elaborated with coercions and
     that the proof is the plan of section 4.
(r2) Specify principal as the direct checker's elaboration: needs a
     relational specification of the elaborated PCUIC environment (lifts
     only at check positions, caches inferred) exported by the pipeline,
     and the kernel contracts restated over such environments. Then the
     user's block should be elaborated by the same relation, not by
     `annotation_derivation`. Pipeline work, out of scope here.
(r3) Options (a) (`model_sort_view` compares only what the guard reads,
     executable change) and (c) (keep completeness and the PCUIC side,
     state Template soundness conditionally on the model views) of
     "Elimination guard after rebase", section 4, are unchanged.

### Read, hand

- Read: `annotation_derivation`, `TemplateGuardReadback.v` contracts,
  `direct_kernel_blocks`, `direct_spine_interpolant` and the comments
  cited, `PCUICChainCollapse.v` statements, `annotation_skeleton` (erases
  `tUp`, `tUpA`), the generator for lift nodes (none).
- Hand: H1 implies H0; (L) and the plan of section 4.
- State of the tree: clean at 285fe69de plus this note;
  `TemplateFixElimGuardCorrect.v` and `TemplateFixElimGuardTests.v` still
  red, safechecker not green.

## After rebase on 45623304b

- Rebased from 30e3b7ddb onto 45623304b (29 local commits) and rebuilt:
  utils, common, pcuic, template, export, pipeline green; safechecker green
  except the known pair `TemplateFixElimGuardCorrect.v` (l.1327,
  `sort_family_leq`) and `TemplateFixElimGuardTests.v`. setmodel not built.
- No repair was needed. The incoming
  `TemplateLNFastConversion.v` (memo-parametric fast conversion, new
  extraction lines by other contributors) compiles unchanged on the branch;
  the remaining incoming changes are compiled only by setmodel or are OCaml
  files of the pipeline.
- Chain i70 against i69: failures 0, 38 ACCEPT, VERDICTS SAME, ASSUM SAME
  60, fixtures identical to i69. Checker binary
  `/tmp/claude-1004/r188/bin/i70.checker.exe`.
- Open items unchanged: elimination guard soundness (environment
  hypothesis ruling), `guard_depth` class change, set model.

## Elimination guard parked: conditional Template soundness (2026-12-28)

Decision of the user: option (c) of the previous section. The Template
soundness of the elimination guard is stated conditionally on the agreement
of model views until the reannotation contracts are restated over the
lift-aware relation `DirectReconstruction.annotation_derivation`.

- Applied `wip-elim1.patch` (it applied cleanly after the two rebases), then
  removed the false `chain_prop_flag` and the 34 lemmas that depended on it
  (list in TO_REVIEW.md, "Elimination guard parked").
- Hypothesis: `elim_model_views_agree Σ defs = true`, where
  `elim_model_views_agree` is the last conjunct of `PG.check_fix` taken
  alone (`forallb2 check_component_model_view defs reference` for the
  recovered header and the generated reference, `true` when either is not
  recovered). Boolean, closed blocks discharge it by computation; necessary
  for the PCUIC guard to accept (`elim_model_views_agree_of_check_fix`).
  A hypothesis in the shape of `chain_prop_flag` was rejected: it is false
  in every environment, so the theorem would have been vacuous.
- It reaches the root `template_elim_guard_sound`,
  `template_elim_guard_sound_plain`, `elim_guard_plain_readback_iff`, the
  five lemmas of `Section Readback`, and the contract theorems
  `elim_guard_compatible_on allow` / `elim_guard_sound_on allow` through
  `elim_model_views_allowed allow` (the restriction implies the agreement).
  No interface file changed. The `TemplateGuardCorrespondence` instance
  stays removed (false with Prop <= Type, `PropLiftCx.v`).
- Not proved: the hypothesis from a "no lift" side condition. That is the
  H0 plan of the previous section (lift freeness of Σ, Γ and the block gives
  flag preservation along chains); the comparison lemmas independent of the
  false lemma were kept in the file for it.
- Tests: `sound_resources` / `complete_resources` replaced by
  `sound_contract`, `compatible_contract`, `obligation_resources`;
  `lifted_cast_view_iff` kept with the hypotheses discharged by `eq_refl`;
  second `conv_beta` step of `check_case` repaired.
- State: `bk.sh safechecker` green, 0 errors. setmodel not built. The
  READMEs `guard/README.md` l.29 and `safechecker/theories/README.md`
  l.419-427 still describe the unconditional readback lemmas.
- Main line finding written up at the end of TO_REVIEW.md: the reannotation
  guard contracts are vacuous on blocks that need a coercion.
- Open items: H0 discharge or restatement of the contracts over the
  lift-aware relation; `guard_depth` class change; set model.

## Option A, fixpoints: guard_depth, design confirmation (2026-12-28, step 0)

Written before any hand edit (only `wip-optA2.patch` was applied, it applies
cleanly on cd7ce6779).

### Decisions that differ from the approved text, and why

1. OPEN form, not the closed form of `DomObligations.v`. The premise is the
   one session two already compiled transports for, bounded by the depth:
   `All (fun ob => typing Σ (Γ ,,, fix_context mfix ,,, ob_ctx ob) (ob_term ob) (ob_type ob)) (domain_obligations Σ mfix)`.
   Reason (READ, `setmodel/theories/Core/ModelInterp.v` l.144): the model
   interprets `tLambda _ _ s2 A _ t` as the empty set when `s2` is
   propositional. `on_obligation` closes a judgment by lambdas, so a closed
   judgment 2 (`tRel 0 : lift0 1 AL`, sort `s1L`) with `s1L` propositional
   only yields `∅ ∈ ⟦AL⟧`, and a closed judgment 4 with `s2L` propositional
   only yields `∅ ∈ ⟦BL⟧`, not `⟦b'⟧ ∈ ⟦BL⟧`, which is what
   `AczelFix.fix_read_sem` asks (`sok`: `p' = true -> sval (b a) ∈ BL a`).
   The repair proposed last week, the test
   `is_propositional s1 == is_propositional s1L`, cannot be supplied by
   producers: a lambda `fun x : P^Prop => b` is typable at
   `forall x : (tUp Prop Type P)^Type, B` (`type_Raise` then `conv_up_dom`),
   and `dtca_Prod` of `DeepTypeCtorInjStatement` gives equal RELEVANCE of the
   domain sorts only, so the checker would have to run a new test, a change
   of executable behaviour. The open judgments are the hypotheses of
   `fix_read_sem` verbatim (soundness of `Γ ,,, fix_context ,,, Δ' ⊢ tRel 0 :
   lift0 1 AL` at a tuple is `a ∈ ⟦AL⟧`), for every sort kind, so NO kind
   test is needed and none is included. The bounded form is covered by
   `AczelFix.v` (`sok` is by recursion on the tuple), no new scratch lemma.
   The context of each judgment is well formed by the judgments before it,
   which is how `dom_agree_rename` / `dom_agree_inst` of the patch work.
   The premise is an `All` over a computed list, as the mirror
   `PCUICNativeTypingData.v` needs.
2. Raise invariance is then not syntactic (the fix context of the raised
   block has `tUp` on its variables): it is a retyping of the fix variables
   by `type_Lower`, done once where `guard_obligations_raise` is used
   (`Conversion/PCUICNormalSound.v`, `fix_up_assembly`), which already
   retypes the bodies. The walk itself strips the lifts of the type.
3. Elimination guard: depth 0 in this session. Its model proof
   (`guard/Elimination/Instance/PCUICFixElimGuardSemanticsCorrect.v` l.405
   to 432) reads one lambda per product of the WHOLE type spine, so the
   depth it needs is the number of leading lambda/product pairs. A non zero
   depth there needs (a) the typing of the domain obligations of generated
   eliminators under the abstract class `GuardAcceptsEliminators`
   (`PCUICSyntacticPositivityEliminatorsCorrect.v` l.10667, today
   `eliminator_guard_no_obligations`), and (b) the field of
   `TemplateGuardObligations` for the elimination guard, which has no
   injectivity hypothesis (obligations check section 3). (b) is a change of
   an interface statement, a stop condition. The guard is parked; with depth
   0 the class `GuardAcceptsEliminators` gains the law
   `eliminator_guard_no_depth : forall Σ d, guard_depth Σ d = 0`.
   To be redone in the set model stage for this guard.

### Text

`PCUICFixObligation.v`:
```
Definition annotation_mismatch : fix_obligation :=
  mk_fix_obligation [] (tEvar 0 []) (tSort Sort.type0) Sort.type1.
Fixpoint dom_obligations (n : nat) (Δ : context) (b T : term) : list fix_obligation :=
  match n with 0 => [] | S n =>
    match b, strip_up T with
    | tLambda _ s1L s2L AL BL b', tProd na s1 _ A B =>
        let Δ' := Δ ,, vass na s1 A in
        mk_fix_obligation Δ A (tSort s1) (Sort.super s1)
        :: mk_fix_obligation Δ' (tRel 0) (lift0 1 AL) s1L
        :: mk_fix_obligation Δ' BL (tSort s2L) (Sort.super s2L)
        :: mk_fix_obligation Δ' b' BL s2L
        :: dom_obligations n Δ' b' B
    | _, _ => [annotation_mismatch] end end.
Definition domain_obligations_at (depth : def sort term -> nat) (mfix : mfixpoint) :=
  flat_map (fun d => dom_obligations (depth d) [] d.(dbody) (lift0 #|mfix| d.(dtype))) mfix.
```
`PCUICGuard.v`: field `guard_depth : global_env_ext -> def sort term -> nat`
in `GuardChecker`, and
`domain_obligations Σ mfix := domain_obligations_at (guard_depth Σ) mfix`.

Premise of `type_Fix`, and of `conv_Fix` for `mfix` and for `mfix'`:
`All (fun ob => typing Σ (Γ ,,, fix_context mfix ,,, ob_ctx ob) (ob_term ob) (ob_type ob)) (domain_obligations Σ mfix)`.
Depth 0 gives the empty list.

Laws (in `GuardObligationsCorrect`, which every instance already proves;
a sibling class would add a typeclass argument to every transport), all
under `fix_guard Σ Γ mfix`, stated on `map (guard_depth Σ) mfix`: inst,
rename, universe instantiation (`(Σ.1, univs)`), raise (`raised_mfix`),
arities environment (shape of `guard_obligations_complete` /
`_arities_swap`), environment extension if the transports ask for it. The
exact list is fixed by the proofs and recorded in TO_REVIEW.md.

Depths: structural `S rarg + #|fs_rest|` when `def_shape` succeeds, else 0;
replay and nested guards `S rarg`; elimination 0 (decision 3);
always-reject, unchecked, test guards 0.

Producers (grep `type_Fix\b|conv_Fix\b`, without setmodel): pcuic
transports `Typing/PCUIC{WeakeningEnvTyp,Completion,BodyWeakeningEnv,RenameTyp,InstTyp,ContextConversionTyp,UnivSubstitutionTyp,SubstCongr,UnivInstanceCongr}.v`,
`PCUICAlphaAdmissible.v`, `PCUICFixTyping.v`, `PCUICConversionBoundary.v`,
`Conversion/PCUIC{OnFreeVarsSpec,NormalSound,NormalCertificate,ErasureNormalDeterminism,FixArgumentRelevance,ComputationalNormalCertification,ComputationalNormalComparison}.v`,
`SyntacticPositivity/PCUICSyntacticPositivityEliminatorsCorrect.v`;
safechecker: the list of the session two section plus
`UntypedFixSoundness.v`, `PCUICConversionCongruence.v`,
`TemplateConversion{BinderNames,Simulations}.v`, `TemplateGuardReadback.v`,
`TemplateGuardSpecification.v`, `TemplateRecursiveWellformed.v`,
`TemplateDirectInductiveCorrectness.v`, mirror `PCUICNativeTypingData.v`;
guard: `Structural/Checker`, `Nested/Checker`, `Elimination/Template`,
`Unchecked/Boundary`, `Tests/Checker` (compiled by safechecker), the rest
setmodel only.

## Option A, fixpoints: guard_depth, stage 1 state (2026-12-28, pcuic green)

State of the commit that carries this section: utils, common, pcuic GREEN
(full pcuic build, 0 errors). template and export: not rebuilt yet (they do
not see the changed files, expected unaffected). safechecker and pipeline:
RED until the next stages (they see the new premises); setmodel red as
before.

What differs from the step 0 text above.

1. The premise is as planned (open judgments over `domain_obligations Σ
   mfix`), see TO_REVIEW.md "Option A: guard_depth and domain obligations for
   fixpoints" for the exact text of every changed statement.
2. One more law than planned, `guard_depth_shape` (the accepted block has
   `guard_depth` abstractions facing as many products, boolean `dom_shape`),
   because a failed shape emits the untypable `annotation_mismatch` and the
   producers need to know it does not occur. `guard_depth_inst` and
   `guard_depth_shape` take the typed guard obligations as a hypothesis, like
   `guard_obligations_inst`.
3. Depth of the structural guard and of the nested checker guards is the
   syntactic `PCUICGuardDepth.def_depth d := matched_depth d.(dbody)
   d.(dtype)` (leading abstractions facing a product through lifts), not
   `S rarg + nrest` read from `def_shape`: structural acceptance is decided
   on the nameless skeleton, `def_shape` may fail on an accepted block. The
   count is at least what the model reads. Only the inst law is specific to a
   guard (structural: `def_shape` from typed obligations gives a `tCase`
   core under the peeled abstractions; nested closed branch: the block is
   closed; list method and matches: one abstraction over a `tCase`).
4. Elimination guard depth 0 and law `eliminator_guard_no_depth` in
   `GuardAcceptsEliminators` (deviation 2 of the TO_REVIEW subsection).
5. Raise: `domain_obligations_raise` is syntactic (the walk passes a root
   `tUp`, the depth is stable by `guard_depth_raise`), the typing moves along
   `normal_ctx_bridge` in `fix_up_assembly`; no `type_Lower` on the fix
   variables was needed.
6. Certificate inductives unchanged; the producers of pcuic recover the
   domain obligations of a typed fixpoint by `typing_fix_block` /
   `fix_typing_parts` / `inversion_tFix` (inversion), so no pcuic producer
   needed injectivity. `PCUICFixDomainTyping.domain_obligations_typed`
   (bodies typed, `DeepNormalizationIn`, `DeepTypeCtorInjStatement`) is
   ready for the safechecker producers that build a block from typed bodies.
7. Quotient rules: premises of session two are in; producers in
   `normal_derivation_elementary_reduction_sound` use
   `PCUICQuotReductRetyping.const_spine_obligations` and
   `quot_ind_minor_product`.

guard/ files touched so far. Compiled by pcuic (green):
AlwaysReject/PCUIC/PCUICAlwaysRejectGuard.v,
Elimination/PCUIC/PCUICFixElimGuard.v,
Elimination/PCUIC/PCUICFixElimGuardCorrect.v. Compiled by safechecker,
edited but NOT YET COMPILED: Structural/Checker/PCUICStructuralGuard.v,
Structural/Checker/PCUICStructuralGuardCorrect.v,
Nested/Checker/{PCUICNestedStructural,PCUICNestedStructuralCorrect,
PCUICNestedMatchesCorrect,PCUICListMethodCorrect,PCUICNestedListGuard,
PCUICLeanGuard}.v, Unchecked/Checker/PCUICUncheckedGuard.v,
Tests/Irrelevant/PCUICIrrelevantGuardBoundaryTests.v. Compiled only by
setmodel, FIELD ONLY, laws NOT written, NOT COMPILED:
Replay/Model/{RepresentativeReplay,ReplayFallback,LookupReplay,ClosedReplay}.v
(def_depth), Replay/Semantics/ModelReplayGuard.v (`with_obs` 0, the others
def_depth), Tests/Global/ModelGlobalGuard.v, Tests/Walk/ModelWalkGuard.v,
Tests/Rose/ModelRoseGuard.v, Tests/Tree/ModelNestedListFixTests.v (0),
Nested/Instance/ReadbackSolves.v (depth of the base guard),
Nested/Model/{CertifiedCallbacks,ModelMutualGuard,AutomaticNested,
MultipleBlocks,AmbientMethods,RecursorView}.v (def_depth),
Nested/Model/ScopedDescent.v (0, it has no obligations). Their
`GuardCheckerCorrect` proofs each need the seven depth bullets (generic for
`def_depth` except the inst law, `constant_depth_laws` for 0).

Remaining, in build order: template, export (rebuild only); safechecker:
guard instances above, then users of `inversion_tFix`, `typing_fix_block`,
`fix_typing_parts`, `fix_up_assembly`, `conv_boundary_Fix`, producers of
`type_Fix` / `conv_Fix` (list in the step 0 section), users of the
quotient rules (TemplateConversionDeltaFreeQuotSoundness.v, the
PCUICNativeTyping tests), the mirror nested-checker/PCUICNativeTypingData.v;
pipeline; binary i71 and `chain.sh i71 i70`.

## Option A, fixpoints: guard_depth, stage 3 in progress (2026-12-28, handoff)

Committed state: stage 1 commit (pcuic green, template and export rebuilt
with 0 errors after it). safechecker and pipeline RED, setmodel red as
before. Uncommitted safechecker work is saved as
/home/rocq4lean/metalean-handoff-20261204/r188/prople/wip-depth1.patch
(diff against this branch tip before this notes commit, applies with
`git apply`; 11 files).

What the patch contains and what compiled with it.
- guard/Structural/Checker/PCUICStructuralGuardCorrect.v: COMPILES (0
  errors), all depth laws of the structural guard proved (fixes to the
  version in the stage 1 commit: case order in `head_prod_strip_up`,
  `All_map_eq` in `structural_depth_inst`, `inst` written without the sigma
  notation). The stage 1 commit version of this file does NOT compile
  without the patch.
- safechecker, compiled with the patch: pcuic-typechecker/
  PCUICConversionCongruence.v and PCUICSafeConversionView.v (`inversion_tFix`
  patterns with the new component, `fix_up_assembly` with `dom dom'`),
  template-cumulativity-checker/PCUICCertifiedNormalComputation.v and
  TemplateConversionSplitValues.v (domain obligations recovered by
  `annotated_mkApps_head` and `typing_fix_block`),
  TemplateConversionSimulations.v, TemplateConversionBinderNames.v
  (`rebuild_fix_names` gains a hypothesis: typed `domain_obligations Σ es`,
  next to its obligations hypothesis; the lemma has no caller; CHANGED
  STATEMENT to add to TO_REVIEW.md), TemplateConversionDeltaFreeQuotSoundness.v
  (`conv_quot_lift` producer through `const_spine_obligations` and the two
  spine length lemmas), almost-untyped-template-checker/UntypedFixCompleteness.v.
  The nested checker guard files of the stage 1 commit (Nested/Checker/*,
  Unchecked/Checker/PCUICUncheckedGuard.v) were reached by these builds
  without error as far as the log shows, but check them again.
- In the patch, NOT compiled: template-typechecker/TemplateGuardReadback.v
  (`guard_blocks_on`) and TemplateDirectInductiveCorrectness.v
  (`bidirectional_guard_blocks`): the `type_Fix` call gets
  `(PCUICFixDomainTyping.domain_obligations_typed well norm inj Γ out gd obs
  (All_def_body_c_of defs))`; a `Require` of
  `MetaRocq.PCUIC.Conversion.PCUICFixDomainTyping` may be missing.

First red file: safechecker
template-typechecker/TemplateDirectCheckEliminations.v l.1033
(`direct_recursive_keep_annotations`, `eapply type_Fix; first
[eassumption|eauto]`). The certificate `direct_recursive_guard_strong`
(same file, about l.1000) gives guard, shape and typed guard obligations
but no domain obligations. To decide there: if the section has `wf Σ`,
`DeepNormalizationIn`, `DeepTypeCtorInjStatement`, use
`domain_obligations_typed` with the typed bodies; if this is on the path
of an UNCONDITIONAL root theorem, this is the stop condition of the brief
and must be reported, not worked around. The same question for the class
`TemplateGuardObligations` (TemplateGuardSpecification.v l.184, no
injectivity hypothesis).

Remaining in build order after it (from grep, not yet visited):
template-typechecker/TemplateDirectReconstruction.v l.532,
TemplateDirectCheckCompleteness.v l.1597 (typing induction case, takes the
new premise as two more intros), TemplateGuardReadback.v l.309,
TemplateDirectInductiveCorrectness.v l.402, TemplateLNKernelTyping.v
l.7057, TemplateLNKernelConversion.v (`inversion_tFix` patterns l.17260,
19000, 60550), template-cumulativity-checker/TemplateAnnotationSearch.v
l.143 and TemplateConversionVerdicts.v l.593 passed already;
nested-checker/PCUICNativeTypingData.v (mirror of `typing`,
`actual_type_Fix_preserved`) and the PCUICNativeTyping*Tests.v for the
quotient rules; guard files compiled by safechecker with `type_Fix` or
`inversion_tFix` users (Elimination/Template/TemplateFixElimGuardCorrect.v
l.1318, Nested/Checker/TemplateNestedStructuralGuard{Boundary,Typing}.v,
Structural/Checker/{PCUICGuardCorrectProofs,PCUICStructuralGuardTests,
TemplateStructuralGuardTyping}.v, Tests/Checker/TemplateUncheckedGuardTests.v,
Tests/Irrelevant/PCUICIrrelevantGuardBoundaryTests.v whose law proof still
needs `constant_depth_laws`, Unchecked/Boundary/
PCUICConstantTrueGuardRefutationTests.v); then pipeline, binary i71,
`chain.sh i71 i70`. `guard_depth` is a class field of the guard used by
the executable: expect it to be extracted if the extracted record is kept;
behaviour should not change (the checker never calls it).

Hand argument only: that `def_depth` is at least the depth the model reads
for each guard (structural `S rarg + nrest`, nested and replay `S rarg`);
the laws for the setmodel only instances (fields added, proofs not
written); the model side (`uncn_lambdas` restated over the open
judgments, as in AczelFix.v `fix_read_sem`).

## Option A, fixpoints: guard_depth, stage 3 session two

State: safechecker GREEN (commit 10b6788cf), pipeline green, binary i71,
chain i71 against i70 clean. Set model NOT built.

Step 0 (the open question of the handoff). `direct_recursive_keep_annotations`
(TemplateDirectCheckEliminations.v) sits in `Section Correctness`, whose
Context already has `wfΣ : wf Σ`, `hInj : DeepTypeCtorInjStatement Σ` and
`hNorm : TypingCertificates.DeepNormalizationIn Σ`. The certificate
`direct_recursive_guard_strong` gives the guard, the shape and the typed
guard obligations, the lemma's own hypothesis gives typed bodies, so
`PCUICFixDomainTyping.domain_obligations_typed wfΣ hNorm hInj` supplies the
new premise. No root theorem gained a hypothesis and the class
`TemplateGuardObligations` is unchanged. The only visible effect: the lemma
now uses these three section variables, so outside the section it takes
three more arguments. Its two compiled callers (`template_guard_sound`,
`direct_unguarded_guard_spec`) had them in scope.

Changed statements (old and new text in TO_REVIEW.md, sub-subsection
"Safechecker stage (session two): restated lemmas"):
- `rebuild_fix_names` (TemplateConversionBinderNames.v): one more hypothesis,
  the typed `domain_obligations Σ es`. It has one caller, `align_elim_fix`
  (TemplateFixElimGuardCorrect.v), discharged by `domain_obligations_at_zero`
  since the elimination guard has depth 0. The earlier note "no caller" was
  wrong.
- `nested_structural_fix_with_certificate`
  (TemplateNestedStructuralGuardTyping.v): conclusion is now squashed,
  because its section only has squashed injectivity and normalization
  (`kernel_injectivity assumptions`, `kernel_normalization assumptions`).
  Used once, in the same file, under a squash. TO REVIEW: this is a weaker
  Theorem; the alternative is to take the two hypotheses unsquashed.
- `loop_fix_typed`, `loop_typed`, `loop_normalized`
  (TemplateUncheckedGuardTests.v, Section TypedCycle over an abstract guard):
  new section hypothesis `depth : guard_depth cycle_env loop_def = 0`;
  callers pass one more `eq_refl`.
- `direct_recursive_keep_annotations`: text unchanged, three more implicit
  section arguments as said above.

Proof only changes: `typed_helper` (TemplateNestedStructuralGuardBoundary.v,
structural guard, depth 1: the four domain obligations are typed by hand
from `empty_sorted`, `empty_rel`, `sorted_result`, `empty_match_typed`),
`relevant_loop_fix_typed`, `irrelevant_guard_correct`
(`constant_depth_laws`), `PCUICNestedMatchesCorrect.depth_inst` (a
hypothesis name shadowed the function `ty`), `guard_blocks_on`,
`bidirectional_guard_blocks`, the Fix cases of TemplateDirectReconstruction,
TemplateDirectCheckCompleteness, TemplateLNKernelTyping,
TemplateLNKernelConversion. nested-checker/PCUICNativeTypingData.v and the
PCUICNativeTyping tests passed with no source change (the mirror is computed
from the quoted inductive).

Chain `chain.sh i71 i70`: tests `failures: 0`, `BINARY NEW`, `38 ACCEPT`,
`VERDICTS SAME`, `ASSUM SAME 60`, `FIX DIFF`. The fixture difference is the
known one against the old reference out/fix_rb.txt (fixtures MutualProp32
ACCEPT and QuotProp32 DECLINED added at i49); fixture verdicts of i71 and i70
are identical.

Remaining, in build order:
1. Set model (not built here). Known to be broken before any model work:
   guard/Replay/Model/ReplayWitness.v l.40
   (`@direct_recursive_keep_annotations cf gc Σ` needs wfΣ, hInj, hNorm),
   guard/Nested/Model/ScopedDescent.v l.325 (same lemma),
   setmodel/tests/Legacy/ModelNestedSourceTests.v l.135 (edited blind to pass
   the extra `eq_refl`), and the depth laws of the setmodel only guard
   instances (fields added, laws not written).
2. Model side: `uncn_lambdas` restated over the open judgments, and the
   argument that `def_depth` covers the depth the model reads.

Still hand argument only: the two points of item 2 and the setmodel only
laws. Everything in pcuic, template, export, safechecker, pipeline is
compiled.

## Set model stage, session two: design

Date 2026-12-28. Tip at start 5699e2ac3. No source file was edited and no
build was run: items (b) and (e) below are negative inside the files this
stage may touch, so the stage stopped after the design check, as asked.
Everything here is reading or hand argument unless marked "compiled"
(compiled means: an existing compiled scratch file of
`metalean-handoff-20261204/r188/prople/` or an existing lemma of a green
package).

Encoding plan that the check assumes. `Core/ModelSets.v` keeps the graph
`lam`/`app` under other names for the genuine graph clients
(`ModelAccess.node_rel`, `lfpP_acc`, `visit_support`, `ModelW.graph_app`,
`graph_ext`, ZFAcc, ZFNat: containers and W trees, not interpretations of
terms), and `lam`, `app`, `InformativeProducts.setPi` are redefined as
`alam`, `aapp`, `aPi`. The propositional side (`propPi`, the value ∅ for
propositional lambdas, applications, cases, projections) is untouched, and
it is shared by Prop and SProp through `Sort.is_propositional`, so the user
constraint holds by construction: no SProp definition or statement moves
and no `SProp <= Type` appears. The interface lemmas `app_lam` (with
`a ∈ A`), `lam_ext`, `lam_in_pi`, `app_in_pi`, `pi_funext`, `lam_app_eta`,
`in_setPi_iff`, `app_empty`, `app_elem`, `app_lam_dom` all have compiled
Aczel counterparts in `Aczel.v` (`aapp_alam`, `alam_ext`, `alam_in_aPi`,
`aapp_in_aPi`, `aPi_funext`, `aPi_eta`, the definition of `aPi`,
`aapp_empty`, `aapp_elem`, `aapp_alam_dom`); `aPi_propPi` (compiled) gives
the outward rule.

### (a) Graph specific facts: POSITIVE (hand argument over compiled Aczel lemmas)

| fact | where | status under Aczel | replacement |
|---|---|---|---|
| `in_lam`, `pair_in_lam`, `app_unique`, `ZFgraph` uses | `Core/ModelAccess.v` l.460-470, 800, 894; `Inductive/ModelW.v` l.69, 84 | genuine graphs | keep on the renamed graph operations |
| `unfold app` for smallness | `ModelDpi.v` l.337, `ModelNestedAuto.v` l.107, `ModelContainerFam.v` l.63, `ModelFixOk.v` l.479, `ModelContAuto.v` l.133 (`in_pi_range`) | proof scripts only | `aapp_elem`, `alam_in_univ`, `aPi_in_univ` (compiled) |
| `app_lam_dom`, `app_elem` | 8 setmodel files, 4 guard files | TRUE (`aapp_alam_dom`, `aapp_elem`) | unchanged statements |
| `pi_pair`, `lam_dom_pi`, `lam_node_dom` | `Core/ModelSound.v` l.335-440, case `conv_beta` l.3661 | FALSE (`AczelCheck.lam_dom_false`) | the four new premises of `conv_beta`; `AczelBeta.beta_sem` (compiled) |
| `spine_pi_lam` | `Core/ModelSound.v`, cases `conv_quot_lift`, `conv_quot_ind` | FALSE as stated | `spine_obligations` premises; `AczelQuot.quot_spine_sem`, `quot_ind_reduct_sem` (compiled) |
| `empty_not_pi`, `dead_node`, `dead_spine`, `dead_spine_some` | `Core/ModelSound.v` l.690-790, used l.3764-3820 | FALSE: `alam A (fun _ => ∅) ≡ ∅` (`alam_empty`), so ∅ is the zero function and `∅ ∈ aPi A B` when `∅ ∈ B a` (`empty_in_aPi`) | dropped. A uniform spine lemma replaces them: `spine_ok v γ (mkApps H l) -> ⟦mkApps H l⟧ ≡ sapps ⟦H⟧ (map ⟦arg⟧ l)`, because at a node annotated propositional `⟦f⟧ ∈ propPi A B` gives `⟦f⟧ ≡ ∅` and `aapp ∅ u ≡ ∅`. The case split "some node is propositional" disappears |
| `close_prop` | `Core/ModelSound.v` | not graph specific (uses `interp_sort_prop`, `oneS_unique`) | kept; its combination with `dead_spine` in the quotient cases goes |
| `lam_dom`, `empty_not_in_pi`, `uncn_lambdas` | `Inductive/ModelFix.v` l.396-430 | FALSE | item (d) |
| `setPi_pair`, `typed_singleton_unfold` | `guard/Nested/Model/ModelNestedFix.v` l.129-160 | FALSE | item (e) |
| `lam_dom`, `empty_not_in_pi` in `unc_elim_body_at` | `guard/Elimination/Instance/PCUICFixElimGuardSemanticsCorrect.v` l.399-432 | FALSE | item (b), no replacement found |

The binders of the `conv_beta`, `conv_quot_lift`, `conv_quot_ind` cases of
`ModelSound.v` still have the old arity, and `fix_prems` (l.2219) lacks the
domain obligations; both must be updated whatever the encoding.

### (b) Elimination guard at depth 0: NEGATIVE

What is true. The generated block has syntactically agreeing annotations:
`close_component` (pcuic `PCUICSyntacticPositivityEliminators.v` l.370)
takes `dtype := close_prods sg.(elim_inputs) ...` and
`dbody := close_lambdas (lift_context ninds 0 sg.(elim_inputs)) case`, so
each leading lambda of a generated body carries the domain of the facing
product, lifted over the fix context, with the same sorts. For the
generated block itself the model proof needs no obligation.

What fails. The guard does not accept only the generated block.
`check_fix` (`guard/Elimination/PCUIC/PCUICFixElimGuard.v` l.165) accepts
any `defs` such that
1. `nl (tFix (map skeleton_def defs) 0)` equals the skeleton of the
   generated block. `annotation_skeleton` replaces every sort annotation by
   `Sort.type0` and erases `tUp`, so this fixes the lambda domains only up
   to the sort flags the model reads inside them (`tProd` codomain sort,
   `tApp` sort, `psort`, projection sort);
2. `check_result_sorts`;
3. `check_component_model_view`: equal `model_sort_view` of `dtype`, of the
   entry let values and of the branch bodies. `eliminator_body_model_view`
   skips `tLambda _ _ _ _ _ tail` without looking at its domain or sorts.

So for an accepted block nothing syntactic relates the model reading of the
domain `AL` (and the sort `s2L`) of a leading lambda of the user's body to
the product it faces. The current proof gets `a ∈ ⟦A⟧ -> a ∈ ⟦AL⟧` and
"`s2L` not propositional" from the body membership by `lam_dom` and
`empty_not_in_pi`; under Aczel's encoding membership of
`alam ⟦AL⟧ F` in `aPi ⟦A⟧ B` says only that the function is ∅ outside
`⟦AL⟧`, so `aapp` at `a ∈ ⟦A⟧` cannot be computed, and the meta theory
is intuitionistic (no case split on `a ∈ ⟦AL⟧`). The facts are true (they
follow from the typing derivation of the body by inversion and product
injectivity), but a guard soundness proof is an input of model soundness
and cannot apply soundness to a derived conversion. `guard_depth = 0`
(pcuic field `eliminator_guard_no_depth` of `GuardAcceptsEliminators`)
means `type_Fix` supplies no domain obligation for these blocks.

The instance is public: `SetModelInstantiation.syntactic_elim` (l.155), so
it cannot be dropped silently. No repair exists inside setmodel and the
guard model files. Options, all outside this stage:

- B1 (smallest). Make the checker compare what the model reads:
  extend `check_component_model_view` with the `model_sort_view` of the
  leading lambda prefix of the body (domains and codomain sort flags)
  against the generated one. Generated eliminators pass by reflexivity
  (`check_component_model_view_refl`); the stability lemmas of
  `PCUICFixElimGuardCorrect.v` (l.1443, 1706, 1797, 1820, 1863) and the
  safechecker side that mirrors the check (`elim_model_views_agree`) must
  follow. Depth stays 0, no spec change, no interface change. The guard
  becomes stricter on hand written blocks whose lambda annotations differ
  from the generated ones in sort flags only. The file is built by the
  pcuic package (`pcuic/_RocqProject`), hence not allowed in this stage.
- B2. Nonzero depth for the elimination guard: needs the obligations typed
  for generated eliminators in `GuardAcceptsEliminators` and a field of
  `TemplateGuardObligations` (interface change, already identified as a
  stop condition in the guard_depth notes).
- B3. Drop or make conditional the model instance `syntactic_elim`.

### (c) Syntactic depth against the depth the model reads: POSITIVE

- Structural guard: `def_shape_depth`
  (`guard/Structural/Checker/PCUICStructuralGuardCorrect.v`, compiled,
  green) states that for a block passing the check `def_depth d` is
  `S rarg + nrest`, which is the `m` of `sf_body` (`ModelFixOk.v` l.110).
- Replay and nested guards (`m = S rarg`, nested list guard `m = 1`):
  the model guards have `strip_lambdas m body = Some inner` (syntactic
  `tLambda` only) and `relprods m dtype` (products through `strip_up`).
  `head_prod` reads through `tUp` exactly like `strip_up`
  (`head_prod_strip_up`, compiled), so these two give `dom_shape m body
  dtype`, and `PCUICGuardDepth.matched_depth_ge` (compiled) gives
  `m <= def_depth d`. Hand argument for the small bridging lemma; it is
  generic and belongs in `Inductive/ModelFix.v`.
- The obligations of depth `m` are a prefix of those of any larger depth
  with the same shape (the walk `dom_obligations` emits four obligations
  per level before recursing), so `m <= guard_depth` suffices. Hand.
- Finding: six setmodel only guard instances were given depth 0 in stage 3
  although their model proofs read lambdas: `Tests/Walk/ModelWalkGuard.v`
  l.832, `Tests/Global/ModelGlobalGuard.v` l.264,
  `Tests/Rose/ModelRoseGuard.v` l.269, `Replay/Semantics/ModelReplayGuard.v`
  l.1061 (`with_obs`), `Tests/Tree/ModelNestedListFixTests.v` l.194,
  `Nested/Model/ScopedDescent.v` l.278. They must become `def_depth`.
  This is inside guard model files. None of them instantiates
  `GuardObligationsCorrect` (only the structural and elimination checkers
  do, plus a negative test in `Tests/Global/ModelGlobalGuardTests.v`
  l.156), and `setmodel/theories` never mentions the class, so the
  "missing depth laws" of the setmodel only instances listed in the stage 3
  notes are not needed by the model.

### (d) `uncn_lambdas` over the open judgments: POSITIVE by hand, interp level not compiled

Restated hypothesis, replacing `interp g v E body ∈ interp g v γ t`:

```
Fixpoint dom_sem m t γ E body : SProp := match m with 0 => TrueS | S m =>
  match body, strip_up t with
  | tLambda _ _ s2L AL BL b', tProd _ _ _ A B =>
      forall a, a ∈ interp g v γ A ->
        a ∈ interp g v E AL
        ∧ (Sort.is_propositional s2L = true ->
             interp g v (scons a E) b' ∈ interp g v (scons a E) BL
             ∧ interp g v (scons a E) BL ⊂ oneS)
        ∧ dom_sem m B (scons a γ) (scons a E) b'
  | _, _ => FalseS end end.
```

`uncn_lambdas m t γ body inner E e : strip_lambdas m body = Some inner ->
relprods m t -> dom_sem m t γ E body -> e ∈ dsetn g v m t γ ->
uncn m t (interp g v E body) e ≡ interp g v (tenvn m E e) inner`.
This is `AczelFix.fix_read_sem` (compiled) with `sok` read off `dom_sem`:
at a non propositional lambda `aapp_alam` with `a ∈ ⟦AL⟧`; at a
propositional one the value is ∅, `⟦b'⟧ ≡ ∅` from the two facts under the
guard, and `sapps ∅ l ≡ ∅`. The four obligations of `dom_obligations` give
exactly the conjuncts (`tRel 0 : lift0 1 AL`, `b' : BL`, `BL : tSort s2L`
with `interp_sort_prop`) once `fix_prems` carries
`All (TPX ...) (domain_obligations Σ mfix)`, in the environment
`ctx_env #|mfix| (rev l) γ` of `hbody`, since the walk runs on
`lift0 #|mfix| dtype` under `fix_context mfix`. `FixRec` gains a
hypothesis `hdom` of the same shape as `hbody`; `finner_body` uses it and
`fix_sol_of_nodes` is unchanged below that.
Correction to session one: `finner_body` is not the sole caller. The
others are `guard/Tests/Rose/ModelClosedRecursor.v` l.69,
`guard/Nested/Instance/ScopedFold.v` l.45,
`guard/Nested/Instance/NestedMatchesDirect.v` l.521; the last has the
block's obligations at hand, the first two concern a declared constant and
fall under (e).
Not compiled at the level of `interp`: the scratch files only require
`ModelSets`; `ModelInterp` depends on pcuic and its object is stale, a
rebuild costs hours and was not started because of (b).

### (e) `typed_singleton_unfold`: NEGATIVE as stated, repair proposed inside setmodel (not compiled, two open checks)

Statement: `f := ⟦tFix [d] 0⟧`, `f ∈ setPi X Y`, `a ∈ X` give
`f ≡ ⟦dbody⟧ (ctx_env 1 [f] γ)`. The proof takes a graph entry of `f`;
`fix_val` is a union over witnesses of a unique solution, so an element is
a witness. Under Aczel the statement is false in general, not only
unprovable: without a unique solution `fix_val ≡ ∅`, and ∅ is the zero
function, a member of `aPi X Y` when `∅ ∈ Y a`. A junk value for "no
solution" cannot help: the meta theory is intuitionistic and ∅, a
legitimate value, carries no witness.

All callers concern a declared constant whose body is a singleton fix (the
fold or recursor used by a nested guard): `ModelWalkGuard.fold_unfold`,
`ScopedFold.helper_unfold` (through `valid_call`, produced by
`ScopedFoldInversion.declared_application` and
`ModelListCallback.fixed_valid`), `ModelClosedRecursor.unfold_at` (origin
of its fix not checked yet).

Repair: a field of `genv_fields` (`Inductive/ModelGlobal.v` l.838), surfaced
in `const_interp`/`guard_environment`: for a declared constant with body
`tFix mfix idx`, the instantiated block has a unique solution (boxed).
It is provable where `gm_type` is established for a new constant
(l.2503, 3116) from soundness on the prefix. `typed_singleton_unfold`
then takes the unique solution in place of membership. The record is
internal, the field makes guards easier to prove sound, and the public
theorems keep their text. Open: (1) that the construction of `genv_model`
under an abstract semantic guard can prove the field (it needs the
`type_Fix` premises of the constant body, by a small inversion on typing
derivations of a `tFix`); (2) `ModelClosedRecursor` l.149.

### Verdict

Stop. (a), (c), (d) positive; (e) repairable inside setmodel with two open
checks; (b) has no repair inside setmodel and guard model files. The
recommended way out is B1, a change to the elimination checker in the
pcuic package, to be decided by the user.

## Set model stage, session three: implementation, part one

State at the end: the Aczel encoding is in place and every file of
`setmodel/theories` outside `Legacy` compiles, including `ConsistencySpec`,
`CheckerConsistencySpec` and `ConsistencyDirect` (statements unchanged),
except `SetModelInstantiation` (waits for the elimination guard ruling).
Last full build: `FAILED setmodel (9 errors) 19:37:11`.

### Step 1: breakage of the spec changes alone (graphs in place)

Prerequisites found: `setmodel/metarocq-config` (untracked, generated) was
stale and lacked the guard checker load paths; it was regenerated by hand
the way `configure.sh` does (not by running it, which cleans). 34 orphan
compiled files of an older layout gave "matches several files"; moved away.

- `Core/ModelSound.v` l.138 `leq_sort_propositional` (false with Prop below
  Type); first red file of the core chain.
- `Inductive/FreshNameInvariance.v` l.423, `Legacy/NestedMvpNorm.v` l.387,
  `Legacy/NestedMvpBetaChain.v` l.277,
  `Legacy/NestedInductiveRenamingTyping.v` l.719,
  `Legacy/NestedMutualSyntax.v` l.67, `Legacy/NestedMvpInfer.v` l.501
  (the last two only in the first run, not seen again).
- `guard/Replay/Model/ReplayObligations.v` l.381,
  `guard/Replay/Model/ReplayWitness.v` l.40,
  `guard/Nested/Model/ScopedDescent.v` l.298,
  `guard/Nested/Model/RecursorView.v` l.280.

### Steps 2 to 4: done

See TO_REVIEW.md "Set model stage (session three)" for every restated
text. Summary: `Core/ModelSets.v` has the graph operations as `glam`,
`gapp` (used by ModelAccess, ModelW, ModelNestedGuardedW) and Aczel's
`lam`, `app`, `setPi`. `Core/ModelSound.v`: uniform spine lemma
`spine_sapps`, reading lemma `sapps_pi_lam`, `spine_obl_tele0` from the
`spine_obligations` premises, new cases for `conv_beta`, `conv_quot_lift`,
`conv_quot_ind`, `conv_up_Prod`, `conv_prod_up_out`; `fix_prems` carries
the domain obligations. `Inductive/ModelFix.v`: `dom_sem`, restated
`uncn_lambdas`, `hdom`, `dom_ok`, bridging lemmas `strip_rel_dom_shape`,
`strip_rel_depth`. `ModelFixSol`/`ModelFixType`/`ModelGlobal`: the domain
facts come from `fix_prems` through `typed_fix_dom_ok`.

Findings that were not in the plan:

1. `conv_case_up` crosses kinds when the motive sort is Prop and the
   target is Type (left a `case_val`, right ∅). Repaired by a new clause
   of `top_ok` for `tCase` (type of the match is in the interpretation of
   `psort`), proven at `type_Case` and transported by `type_Conv`.
2. Depth law. The model needs `def_depth d <= guard_depth Σ d` to read
   the domain obligations at the depth the fix proof uses. `GuardShape`
   said nothing about depth; it has a NEW field `gsh_depth`. This
   strengthens the class hypothesis of the generic lemmas of
   `ConsistencyDirect.v` (texts unchanged). To be checked by the user;
   alternative: explicit hypothesis.
3. Sort inclusion needs one more bullet in four proofs by cases on sorts.

### Step 5: not done; design simplified

`typed_singleton_unfold` is restated with the premise
`headok g v γ (tFix [d] 0)`, which IS the unique solution. So the new
field of `genv_fields` can be general: the instantiated body of a declared
constant is `headok`. It follows from `Pty` (a `Box2` of membership and
`headok`), with no inversion of `tFix` typing: open check (1) is positive
in principle, but not implemented: `decl_ok` (ModelGlobal l.2035, built in
ModelBlocks l.157, 244, 1100, 1181) must carry the `headok` component and
transports of `headok` are missing (instance substitution, change of
`genv`, closedness; only `headok_ext` exists in ModelFixType l.85). Open
check (2) (origin of the fix of ModelClosedRecursor l.149) not examined.
The three callers also call `uncn_lambdas` and so need a `dom_sem` premise.

### Step 6: partly done; OPEN DESIGN QUESTION

Done: ReplayObligations (beta), ReplayWitness and ScopedDescent
(`direct_recursive_keep_annotations`: wfΣ, hInj, hNorm were in scope in
both, no new hypothesis).

Open, needs a ruling: the guard tree derives `type_Fix` from boolean
certificates: `ReplayObligations.checked_fix` (callers ModelReplayGuard
l.1280, l.1421, ModelLeanGuardTests l.335, l.1009, tests ReplayClosedNat
l.301), `CandidateTyping.certificate_sound` l.418, and the other users of
`type_Fix` in guard/Nested/Model and guard/Replay. None of these
certificates checks the domain obligations of `type_Fix`. `checked_fix`
now takes them as a hypothesis; for the others the choice is (i) extend
each boolean certificate by
`forallb (fun ob => exactb (Γ ,,, fix_context mf ,,, ob_ctx ob) (ob_term ob) (ob_type ob)) (domain_obligations Σ mf)`
(changes what those guards accept; regressions must be rerun), or (ii) a
hypothesis on the soundness statements. Not decided here.

Also open: `guard/Nested/Model/RecursorView.v` `correct` (and probably
AutomaticNested, MultipleBlocks, RepresentativeReplay, ReplayFallback,
LookupReplay, ClosedReplay, ModelMutualGuard, AmbientMethods, which
already use `def_depth` and contain no depth law proof): the eight depth
laws of `GuardObligationsCorrect` must be proven; `guard_depth_inst` for
`def_depth` needs a shape argument per guard as in
`PCUICNestedMatchesCorrect.v` l.152 (`def_depth_inst_one`). The six
depth 0 instances are NOT yet switched: with depth 0 the laws hold by
`constant_depth_laws`, but the model side needs `def_depth <= guard_depth`.

### Legacy, not repaired

- `Legacy/NestedInductiveRenamingTyping.v` l.719, l.846: `guard_rename_stable`
  has no field for depth and no lemma says that `dom_obligations` commutes
  with the renaming of kernel names (162 dependents, all Legacy).
- `Legacy/NestedMvpConv.v` l.1175: the checker `mvp_cv_beta` does not
  compare the domain of the lambda with the domain of the application.
- `Legacy/NestedMvpBetaChain.v` l.277: raise case needs
  `conv_prod_up_out` when the sort is Prop and the target Type (174
  dependents, all Legacy).

### Red files at the end, in build order

`Legacy/NestedMvpBetaChain.v` l.277, `Legacy/NestedInductiveRenamingTyping.v`
l.719, `Legacy/NestedMvpConv.v` l.1175, `guard/Nested/Model/CandidateTyping.v`
l.418, `guard/Nested/Model/RecursorView.v` l.280,
`guard/Nested/Model/ModelGuardedCalls.v` l.195 (`fix_sol_nested` needs
`dom`), `guard/Nested/Instance/ScopedFold.v` l.42,
`guard/Replay/Semantics/ModelReplayGuard.v` l.1280,
`guard/Elimination/Instance/PCUICFixElimGuardSemanticsCorrect.v` l.325
(excluded, waits for the ruling B1/B2/B3) and its dependent
`theories/SetModelInstantiation.v`.

SProp: nothing on the SProp side was changed. `propPi` and the ∅
interpretation of propositional terms are untouched; `leq_sort_propositional`
is now one directional but SProp is still below nothing else.

## Set model stage, session four

State at the end: `FAILED setmodel`, 8 errors (was 9; ModelGuardedCalls is
green). Two commits on top of acf0a54b7. The session STOPPED on step 5:
the field was proven, but its use by the guard files needs rulings.

### Done

- Step 5, model side. `decl_ok` carries `headok` of the body of a constant
  (closed valuation, every valid universe valuation); `genv_fields` has the
  new field `gm_body_ok` (projection `em_body_ok`): the instantiated body of
  a declared constant is `headok` at every valuation and environment. The
  transports are `headok_genv` (change of genv under `genv_agree`),
  `headok_closed` (environments that agree below the bound of `wfm`) and
  `headok_subst_instance`. Proven in `env_model_cons`; builders adapted in
  ModelBlocks and NestedGuardDirect. All of setmodel/theories outside Legacy
  compiles as before.
- `fix_sol_guarded_calls` and `guarded_calls_of_typing` (ModelGuardedCalls)
  take `dom_ok`.
- Check (2): the fix at `guard/Tests/Rose/ModelClosedRecursor.v` l.149 is
  the body `tFix [d] 0` of a DECLARED CONSTANT (the list recursor `kn`). Its
  facts arrive through `rose_environment` (l.800), supplied by
  `rose_hfix`, and in `ModelRoseGuard.realized_with` from `Ls.em_body` and
  `Ls.em_type`.
- R3: no non-Legacy file of setmodel or guard requires a Legacy file
  (transitive closure of `.Makefile.rocq.d`: empty). No public theorem
  depends on Legacy. `tests/Legacy/ModelNestedSourceTests.v` compiles.

### New question R5: declared recursors seen through `guard_environment`

`typed_singleton_unfold` needs `headok (tFix [d] 0)` and `uncn_lambdas`
needs `dom_sem` of the body. In `ScopedFold.helper_unfold` and
`ModelClosedRecursor.unfold_at`/`closed_apply` the fix is the body of a
declared constant, known only through `guard_environment` (field
`ge_constants : const_interp Σ g`), the public guard interface record of
`SetModelGuardSpecification`. That record has neither fact. `dom_sem` is
not derivable from membership in the Aczel encoding (a function with empty
values does not determine its domain), so it has to come from the typed
domain obligations of the declaration.
Options: (a) add to `guard_environment` (or `const_interp`) a field giving
`headok` of the body of a declared constant, provable from `gm_body_ok`,
and a second field giving `dom_ok`/`dom_sem` for a body that is a fix; the
second one mentions `guard_depth` and its proof needs the domain
obligations to be kept by `decl_ok` (a further component), with transports
along environment extension and instantiation; (b) restate the fold lemmas
with the two facts as hypotheses up to their roots
(`ScopedFoldInversion.declared_application`, `ModelListCallback`,
`ScopedFoldTrace`), which only moves the question to the callers; (c)
where `wf Σ` and `sound_in` are in scope (ModelRoseGuard `Realization`),
derive them from the typing of the declaration by inversion of `type_Fix`.
`ModelWalkGuard.fold_unfold` only needs `headok` and can use
`Ls.em_body_ok`. Not implemented: (a) changes a public interface record.
Blocked by R5: ScopedFold and its dependents (ScopedCover, ScopedFields,
ScopedFoldInversion, ScopedFoldTrace, ScopedIteration, ScopedTransport,
NestedListSem, NestedListGuardDirect, and all the guard tests under
Tests/ and Nested/Tests).

### New question R6: `guard_depth_inst` is false for RecursorView

`RecursorView.checker` has `guard_depth := def_depth` and obligations
`Nonrecursive.obligations`. For an independent (non recursive) block
`Nonrecursive` accepts any body that avoids the binders of the block, with
the single obligation that the body has its type. Take a body that is a
context variable `tRel (n + x)` at a product type: `def_depth` is 0. The
substitution of `x` by an abstraction gives depth 1. So the law
`guard_depth_inst` (`map (guard_depth Σ) (inst_mfix mfix σ) = map
(guard_depth Σ) mfix`) fails, and `correct` (l.280, the open proof) cannot
be finished with this depth. No depth function of the definition alone
repairs it: after substitution the definition is an ordinary abstraction at
a product, whose depth must be at least 1 by `gsh_depth`. (By inspection;
no counterexample was formalised.)
Options: (a) `Nonrecursive.valid` refuses a body whose head under the
matched abstractions is a variable facing a product (executable change of
a setmodel-only guard); (b) the law in pcuic becomes an inequality or is
restricted (pcuic change); (c) depth 0 for RecursorView, closing the laws
with `constant_depth_laws`, at the price that its recursive blocks get no
`dom_ok` (then `structural_solution` with `hdepth` cannot be used for
them). The same question arises for every guard that includes the
`Nonrecursive` branch with `def_depth`: AutomaticNested, MultipleBlocks,
CertifiedCallbacks, AmbientMethods (not compiled yet, they are downstream
of red files).
Blocked by R6: RecursorView and its dependents (RecursorDirect,
RecursorStructural, ScopedIndependence, and with other causes the Readback
family, AutomaticNested, MultipleBlocks, AmbientMethods, ModelMutualGuard).

### R2 enumeration: `type_Fix` from a boolean certificate

None of the sites below has `wf Σ` together with normalization and
injectivity in scope, so `domain_obligations_typed` does not apply, no
typing of the fix is in scope to invert, and the depth of the guard is
`def_depth` (not 0). None can be closed without a ruling.
1. `guard/Nested/Model/CandidateTyping.v` l.418 `certificate_sound`
   (public; generic `gc`, only `accepted`).
2. `guard/Replay/Model/ReplayObligations.v` l.459 `checked_fix` (public,
   restated in session three with the obligations as a premise).
3. `guard/Replay/Semantics/ModelReplayGuard.v` l.1280 `staged_replay_fix`
   (public), l.1300 `staged_replay_fix_cases` (public), l.1421
   `erased_replay_fix` (public); guard `replay_guard`, depth `def_depth`.
4. `guard/Replay/Model/ReplaySelection.v` l.127 `selected_fix` (public).
5. `guard/Nested/Model/AmbientMethods.v` l.1109 `members`
   (`GuardCheckerCorrect` in scope, no wf).
6. `guard/Nested/Model/NestedCertificate.v` l.117 `members`.
7. `guard/Nested/Model/MultipleBlocks.v` l.822 `members` and l.1014
   `representative_iff` (here the certificate is the proposition `covers`,
   which could be extended with the domain obligations without any
   executable change; its forward direction `covers_of_typing` has them by
   inversion).
8. `guard/Nested/Model/AutomaticNested.v` l.177 `members`.
9. Tests calling `checked_fix`: `guard/Replay/Regressions/ModelLeanGuardTests.v`
   l.335 and l.1009, `setmodel/tests/Inductive/ReplayClosedNat.v` l.301
   (closed concrete blocks: the obligations can be proven by hand there).
10. Tests applying `type_Fix` to concrete blocks (obligations provable by
   hand or premises of test theorems): GuardNonrecursiveBranches l.897,
   925, 1053; LeanGuardBoundary l.302; ScopedDescentBoundary l.152, 165;
   ScopedFixBoundary l.180; AutomaticNestedTests l.214; ReadbackSolvesTests
   l.83, 110; NestedMethodTyping l.311, 331; ScopedFieldsTests l.83, 206;
   ModelRoseGuard l.306 `checker_type_Fix`, ModelWalkGuard l.902
   `callback_type_Fix`, ModelNestedListFixTests l.226 `tree_type_Fix`
   (these three have depth 0 today, so the list is empty; after the switch
   to `def_depth` they need the obligations as a premise).
Only sites 1 and 3 (l.1280) were reached by the compiler; the others are
downstream of red files and were read, not compiled.

### Remaining work, in build order (after the rulings)

1. R6, then `RecursorView.correct`; R5, then `ScopedFold.helper_unfold`;
   R2, then CandidateTyping and ModelReplayGuard (and l.1061 to
   `def_depth`). These three files gate 37 guard files and every guard test.
2. `fix_sol_nested` callers: ModelMutualGuard l.180/l.199 (patch
   `unverified-ModelMutualGuard.patch` in the handoff directory), ScopedCover
   l.73, RecursorDirect l.153, NestedListSem l.2091, then in the tests
   ModelWalkGuard l.692 and ModelClosedRecursor l.734; `fold_unfold` with
   `Ls.em_body_ok`; `fix_sol_guarded_calls` caller ModelWalkGuard l.675.
3. Depth laws of the `def_depth` guards (AutomaticNested, MultipleBlocks,
   RepresentativeReplay, ReplayFallback, LookupReplay, ClosedReplay,
   CertifiedCallbacks, AmbientMethods) with the pattern of
   PCUICNestedMatchesCorrect l.213; the six depth-0 instances.
4. Callers of the restated `structural_solution_of_environment`,
   `structural_solution`, `nested_fix_solution`, `nested_fix_ok`,
   `fix_ok_original`, `uncn_lambdas`.
5. R1 files, then `make guard-tests` (`Makefile.tests` was regenerated; it
   was stale) and `tests/Inductive/ReplayClosedNat.v`.

## Set model stage, session five

Start: tip 10f4b223c. Rulings applied: R6, R5, R2, R4 (kept). R1 (B1, the executable
elimination guard change) was NOT started. Legacy untouched.

### State at the end

- `setmodel` (theories and `guard` target): everything outside Legacy is green except
  `guard/Elimination/Instance/PCUICFixElimGuardSemanticsCorrect.v` l.325 (R1,
  `empty_not_in_pi`), which blocks `theories/SetModelInstantiation.v`.
- Guard tests (`Makefile.tests`): partly green. Red: the Rose, Walk, Tree and Global test
  instances (need the switch to `def_depth`, see below), `ScopedFixBoundary.environment`
  (two new `guard_environment` fields for a hand built environment), and
  `ScopedDescentBoundary.recursor_typed` (domain obligations through a delta alias, the replay
  aid cannot check them).

### R6

`Nonrecursive.valid` is now `shape_ok n d && settled 0 d.(dbody) d.(dtype)`. `settled` walks
the matched lambdas and products; at the residual it refuses a type that is a `tRel` under
`tUp`s, and a body that is a `tRel` not bound by the walked lambdas. This follows the ruling
literally and refuses slightly more than the depth law needs (an ambient variable body at a
type that is neither a product nor a variable; any body at a variable type). `settled_depth`
gives `Nonrecursive.depth_inst`; `RecursorView.view_depth`, `block_depth`, `depth_inst` close
the seven depth laws of `RecursorView.correct`.

### R5

All providers of the fold fact are declared constants, so the facts live on declared bodies:
`ge_body_ok` and `ge_body_dom` in `guard_environment`, backed by `gm_body_ok`, the new
`gm_body_dom`, and a second component of `decl_ok`. Two deviations from the letter of the
ruling, both forced:

1. The generic instance path (`env_model_wf_semantic`, public `ModelInstance`) has no
   `GuardShape`, so `def_depth d <= guard_depth Σ d` is unknown there. The domain fact is
   therefore CONDITIONAL on that property (a premise of `gm_body_dom`, `ge_body_dom` and of
   the `decl_ok` component). Every concrete consumer supplies it with `le_n`.
2. That premise mentions `guard_depth`, so `guard_environment`, `genv_fields`, `genv_model`,
   `env_model`, `TypingModel` gain an implicit checker parameter. Where the model checker and
   the typing checker differ, lemmas take two (`gc0`/`base` for the environment, `gc` for
   typing). A trap found on the way: a statement with only `{cf}` that mentions `env_model`
   silently resolves the checker to the imported `structural_guard_checker`.

### R2

`certificate_sound` takes `domains` (typed domain obligations for accepted blocks);
`staged_replay_fix`, `_cases`, `erased_replay_fix`, `selected_fix`, the `members` lemmas take
the typed domain obligations; `covers` and `NestedCertificate.certificate` carry them. The
readback pipeline runs the certificate in pruned environments that are not known well formed,
so `PCUICFixDomainTyping.domain_obligations_typed` cannot discharge the hypothesis there and
it propagates up to `ReadbackPipeline.main_sound` (new first premise
`CandidateTyping.domains_typed RecursorView.decision`). That theorem is now conditional and
needs a ruling: either accept it, or let the certificate replay the domain obligations
(`CandidateTyping.with_domains` is the proof side of that option; using it in the executable
certificate would be an executable change).

### Depth laws

Done: RecursorView, ClosedReplay, ReplayFallback, AutomaticNested, CertifiedCallbacks,
AmbientMethods, MultipleBlocks. Three needed more than a proof:

- `CertifiedCallbacks.registered` gained a conjunct (depth stable under substitution for every
  variant): the registered branch has no obligations and is closed under substitution.
- `AmbientMethods.correct` takes `steady = true` (every source body is `settled`);
  `MultipleBlocks.correct` and `environment` take `steady_blocks = true`.
- `ReadbackSolves.fix_only` (test wrapper) now has depth `def_depth`, and `required` only
  replays when `plain_block mf` (no leading let that exposes a new lambda).

STOP item: `ScopedDescent.policy` stays at depth 0. Its guard is a proposition closed under
arbitrary substitution with no obligations, so the substitution depth law needs a settled
style check in the predicate and in the executable Template test.

### Remaining work, in build order

1. Test instances at depth 0: Rose (`ModelRoseGuard.checker`, `rose_fix_headok` needs
   `dom_ok g v γ [outer]`; `rose_environment` must carry `headok (tFix [d] 0)` and
   `dom_ok [d]`, available from `em_body_ok`/`em_body_dom`), Walk (`callback_checker`,
   `guarded_walk_headok`), Tree (`tree_checker`, `tree_type_Fix` needs the domain argument),
   Global (`ModelGlobalGuard`), `with_obs`. Their `*_hfix` lemmas take only types and bodies;
   they must take the typed domain obligations, which requires depth `def_depth` and the depth
   laws (the Rose guard checks closedness, so substitution is the identity there).
2. `ScopedFixBoundary.environment`, `ScopedDescentBoundary.recursor_typed`; then the tests not
   yet reached (NestedMethodTyping, AutomaticNestedTests, AmbientMethodsTests,
   MultipleBlocksTests, NestedReadbackTests, RegistryBoundary, ReadbackEnvironmentTests):
   expect `domains`, `steady` and `steady_blocks` arguments.
3. `setmodel/tests/Inductive/ReplayClosedNat.v` (edited for `conv_beta`, not compiled).
4. R1 = B1, then `SetModelInstantiation.v`, then checker i72 and the regression chain.
5. Scan of guard tests against the new `valid`: no failure attributable to it in the files
   that compile; the scan is incomplete until the tests of item 2 compile.

## Set model stage, session six

Start: b96b27488. Ruling R1 = B1 (executable change of the elimination guard) implemented.

### Paper check (before editing), result positive

Design retained: the binder prefix of each accepted body is compared with the binder prefix of
the GENERATED body (as B1 was written in session two), not directly with the products of the
type. The tie to the products is then a theorem about the generator.

- (i) Completeness. `check_component_model_view d d` holds by reflexivity, so the generated
  block passes; `generated_block_model_view`, `generated_eliminator_passes_guard`,
  `GuardAcceptsEliminators` and the completeness theorems compile unchanged.
- (ii) Model. `close_component` builds the type with `it_mkProd_or_LetIn inputs` and the body
  with `it_mkLambda_or_LetIn (lift_context ninds 0 inputs)` over a `tCase`, so each generated
  lambda domain is `lift ninds k` of the facing product domain, with the same propositional
  flag of the codomain sort (`sort_of_product` has the flag of its second argument), and each
  let value likewise. This is `generated_prefix_tied` (compiled, PCUICFixElimGuardCorrect.v).
  Since the model view of a term has the interpretation of the term
  (`interp_model_view`), and `lift` is interpreted by the environment shift
  (`interp_rename`, `ctx_env`), the domain of each lambda of an accepted body has the
  interpretation of the product domain, so `app_lam` applies. No use of `lam_dom` or
  `empty_not_in_pi`.
- (iii) Template. `elim_model_views_agree` is textually unchanged (it calls
  `check_component_model_view`); only the proof of `check_component_from_views` changes.
  `template_elim_guard_sound`, `elim_guard_compatible_on`, `elim_guard_sound_on`,
  `elim_model_views_agree_of_check_fix` unchanged in statement. Depth stays 0
  (`eliminator_guard_no_depth` untouched).

### What was done

- `guard/Elimination/PCUIC/PCUICFixElimGuard.v`: new `eliminator_prefix_model_view`; fourth
  conjunct of `check_component_model_view`. `check_fix`, `elim_guard_checker` textually
  unchanged.
- `PCUICFixElimGuardCorrect.v`: stability of the new view (names, instantiation, universe
  instances, projection through `model_sort_view`); `prefix_tied`, `closed_prefix_tied`,
  `generated_prefix_tied`.
- `TemplateFixElimGuardCorrect.v`: one proof line.
- `guard/Elimination/Instance/PCUICFixElimGuardSemanticsCorrect.v`: `spine_proof_leaf`
  (false under Aczel) removed, `unc_cur_spine` reproved with the same statement; semantic
  predicate `dom_tied`; `unc_elim_body_at` and `unc_elim_body_at_spine` take it; Section
  FixSolution and `fix_solution_from_constructor_tuples` carry `body_tied`;
  `prefix_tied_dom_tied` and `accepted_block_prefix_tied` connect the check to it;
  `solve_eliminator_graph` takes the syntactic agreement. `elim_guard_semantic_model`
  unchanged. Ten `guard_environment` hypotheses got `(gc:=elim_guard_checker)` (session five
  leftover that the l.325 error was hiding).
- `SetModelInstantiation.v`, `ConsistencySpec.v`, `CheckerConsistencySpec.v`,
  `ConsistencyDirect.v` compile unedited.
- Checker i72: byte identical to i71 (pipeline does not depend on the elimination guard).
  Chain i72 vs i71: failures 0, BINARY SAME, 38 ACCEPT, VERDICTS SAME, ASSUM SAME 60,
  FIX DIFF only the known MutualProp32/QuotProp32 lines against fix_rb.txt (fixture columns
  equal to i71).

Newly rejected by `check_fix`: blocks with the generated skeleton whose leading lambdas (or
entry lets) differ from the generated ones in the model view of a domain (sort flags inside
the domain, since names, `tUp` and sort levels are erased by the view and the skeleton
already fixes the shape) or in the propositional flag of the lambda codomain sort. No test
or fixture is affected (PCUICFixElimGuardTests.v, TemplateFixElimGuardTests.v green; chain
verdicts same).

### Guard tests (task 2)

Green now: Rose (ModelClosedRecursor, ModelRoseGuard, ModelRosePlan,
ModelClosedRecursorTests), Walk (ModelWalkGuard), Tree (ModelNestedListFixTests),
ScopedFixBoundary, ScopedDescentBoundary. Test checkers `ModelRoseGuard.checker`,
`callback_checker`, `tree_checker` are at depth `def_depth`. Facts worth keeping:

- The tests over `Ls := ModelNestedMutualListTests` (Legacy) must not have a generic
  `{gc : GuardChecker}` in their sections: the Legacy lemmas are at
  `structural_guard_checker` (the implicit checker trap of session five).
- `typed_fix_dom_ok` (ModelFixSol) is not in the include chain of the Rose module
  (`ModelClosedRecursor` < `ModelRecursorFamily` < `ModelGuardedCalls` < `ModelNestedFix`
  < `ModelFix`), so `checker_hfix`, `checker_pty`, `checker_unfold` take `dom_ok` as an
  explicit hypothesis. Walk proves `dom_ok` by hand (`defs_dom`); Tree uses the proof valued
  route which needs none.
- `ScopedDescent.policy` untouched: `policy_environment` in the boundary test transports an
  environment to the policy (its `ge_body_dom` field is vacuous at depth 0).
- `ScopedDescentBoundary.recursor_typed`: `domains_check` computes to false there (delta step
  for `tRel 0 : T`), replaced by the hand lemma `domains_typed`.

Green later in the session: RegistryBoundary, ModelBlockNTests, ModelBlockGTests,
ModelFamTests, ReplayClosedNat, ModelLeanGuardTests (the out of memory bullet was
`captured_callback_typed`: `first [vm_compute; ...|destruct index ...]` ran `vm_compute`
with the free variable `index`; destructing first is enough, no hand proof needed),
NestedMethodTyping, AutomaticNestedTests, AmbientMethodsTests. The settled/steady
computations of the tests hold (`P.steady mutual`, no `settled` relaxed). Scan against
`Nonrecursive.valid`: no test mentions it directly; no test compiled so far fails on it.

### Remaining work (after session six)

1. `guard/Nested/Regressions/MultipleBlocksTests.v` (and `NestedReadbackTests.v`, which
   imports it): `B.correct` needs `B.steady_blocks` (true by computation for `[]` and
   `blocks`: put `eq_refl` and `ltac:(vm_compute; reflexivity)` at l.49 and l.145), but
   `B.witness`, `B.witness_inst`, `B.members` (about 50 call sites) take the universal
   hypothesis `domains` of MultipleBlocks.v l.846 (domain obligations of every verified
   block in every environment). The test must either assume it in a section (conditional
   tests) or the model must get a checked version (`domains_check` inside `verified`,
   an executable change of a test level checker: ruling needed).
2. `NestedMethodTyping`: `replaced_obs`, `replaced_typed`, `partial_typed` are conditional
   on `decide_domains` (plain `domains_check` cannot type a body with a local fixpoint).
3. Global tests (`guard/Tests/Global/ModelGlobalGuard.v`, `ModelGlobalGuardTests.v`,
   `ModelGuardEnvironment.v`): `nested_guard` (depth 0) accepts bodies with a head lift
   (`view` strips it), `def_depth` is 0 on such bodies, so the depth limited domain
   obligations give nothing and `dom_ok` is not derivable under Aczel. Needs a decision:
   reject head lifted bodies in this test checker, or make `view` keep the body.
   The sections there also have the generic `{gc}` over the Legacy `Ls` (l.587, 600, 728).
4. Rose: put `typed_fix_dom_ok` in reach of the Rose module (include `ModelFixSol` in the
   chain) so that `checker_hfix`, `checker_pty`, `checker_unfold` lose their `dom_ok`
   hypothesis.
5. `guard/Nested/Tests/RoseSizeGuardTests.v` is blocked by a stale Legacy object
   (`tests/Legacy/NestedMvpCompileTests.v`: NestedMvpTarget.vo inconsistent over
   MetaRocq.Utils.utils); Legacy was not touched.
6. `ScopedDescent.policy` still awaits its ruling (untouched).

## Set model stage, session seven

Verification pass (no edit) on tip ca793f0dc: utils, common, pcuic, template, export,
safechecker, pipeline and `setmodel guard` are green with nothing to recompile. The
`setmodel` build has 4 errors, all in Legacy (`NestedMvpBetaChain.v` l.277,
`Pipeline/ModelNestedConstructorObservations.v` l.270, `NestedInductiveRenamingTyping.v`
l.719, `NestedMvpConv.v` l.1175). The guard tests have 3 errors:
`tests/Legacy/NestedMvpCompileTests.v` l.6 (Legacy, stale object, blocks
`RoseSizeGuardTests`), `ModelGlobalGuard.v` l.591 (awaiting ruling, blocks
`ModelGlobalGuardTests` and `ModelGuardEnvironment`), `MultipleBlocksTests.v` l.190
(awaiting ruling, blocks `NestedReadbackTests`). No unexpected red file, and no `.vo`
without a `.v` source under setmodel, guard, pcuic, safechecker.

Changes, tests and READMEs only:

1. Rose (`guard/Tests/Rose/ModelRoseGuard.v`): `checker_hfix`, `checker_pty`,
   `checker_unfold` lose the `dom_ok` hypothesis of session six. `typed_fix_dom_ok`
   lives in `ModelFixSol`, outside the include chain of the Rose module, so its proof is
   reproduced locally (`Section TypedDomains`, then `checker_dom_ok`, which reads the
   seventh component of `fix_prems`). `local_hfix_at`, `local_hfix`, `local_pty`,
   `ordinary_pty` keep `dom_ok`: they have no domain obligation premise to derive it from.
2. `NestedMethodTyping.v`: the section hypothesis `decide_domains` is gone, so
   `replaced_obs`, `replaced_typed`, `partial_typed` are unconditional. The decision is
   paired with the executable domain test (`with_domains`), which holds for the inner
   blocks; for `replaced` itself the plain test is false and a variant using the inner
   certificate (`domains_with (tested 1)`) is true and proved sound locally. The
   `type_inst` route is closed because `pcuic_lean_guard` has no `GuardCheckerCorrect`.
3. `guard/README.md` and `safechecker/theories/README.md` describe the conditional
   `template_elim_guard_sound` and the binder prefix comparison.

After the changes the guard tests show the same three errors and nothing else.
Still open: items 1, 3, 5, 6 of session six (rulings and Legacy), and the four Rose
`local_*`/`ordinary_pty` lemmas above.

## Set model stage, session eight

Two user rulings applied; tests only, Legacy untouched.

1. `MultipleBlocksTests.v` and `NestedReadbackTests.v` are conditional on the typed
   domain obligations. `CombinedExample.typed_domains registry` restates the `domains`
   hypothesis of `MultipleBlocks.Certificates` for one registry, and a
   `Section TypedDomains` with `Hypothesis domains : forall registry, typed_domains
   registry` covers the tests from `laws` to the end of the module. `steady` is a named
   lemma (by computation). In `NestedReadbackTests.v`, `recovered` assumes
   `T.typed_domains T.blocks`, and `Section Compatible` of `HiddenField` assumes
   `CandidateTyping.domains_typed StagedReadback.decision` (new argument of
   `StagedReadback.prefix_sound`). No executable change. A concrete unconditional proof
   was not attempted further: the model hypotheses are universal over `Σ Γ mf`.
2. Global tests. The test checker `nested_guard` of `ModelGlobalGuard.v` now has
   `guard_depth := def_depth`, and its obligation side test `annotations` has the
   additional conjunct `forallb plain defs`: a definition is plain when its body does
   not have a lift (`tUp` or `tUpA`) at its head and the lifts at the head of its type
   are type lifts only. The guard proposition `dispatch` reads skeletons and is
   unchanged; a non-plain block on the nested path gets `annotation_mismatch`. The
   second condition (no `tUpA` at the head of the type) is slightly more than the
   ruling: `head_prod` and `strip_up` see through `tUp` only, so `def_depth` is 0 on
   such a type while its view may be a product. With this, `view_dom_ok` transports
   `dom_ok` from a plain definition to its view, and `nested_solutions` derives `dom_ok`
   from the seventh component of `fix_prems` (`typed_dom_ok`). `recognized_solution`
   has two new premises (plainness and `dom_ok`).
   Legacy trap: the generic `{gc : GuardChecker}` is removed from `initial_facts`,
   `Section Sound`, `Section Base` (and from `interpreted`, `facts_cons`,
   `Section Extension` of `ModelGuardEnvironment.v`); well-formedness of the base is
   stated at `structural_guard_checker`. `definition_cons` supplies the body component
   of `decl_ok` by `typed_fix_dom_depth`, as `NestedGuardDirect` does.
   No existing example is rejected: `ModelGlobalGuardTests.v` compiles unchanged.

Result: the guard test targets of `_RocqTests.in` (30 files, keep-going) have one
error, `tests/Legacy/NestedMvpCompileTests.v` l.6 (stale Legacy object), which blocks
`RoseSizeGuardTests`. `setmodel guard` is green with nothing to recompile. Note: the
default target of `Makefile.tests` also compiles `tests/Legacy`, where four more files
fail on stale Legacy objects (`ModelNestedSubstitutedPrefixTests`,
`ModelNestedCandidateObservationsTests`, `ModelNestedSourceTests`,
`ModelNestedObservationTests`); they are not guard tests. In zsh the target list must
be word split (`bash -c` or `${=T}`).
Still open: items 5 and 6 of session six (Legacy), and the four Rose
`local_*`/`ordinary_pty` lemmas that keep `dom_ok`.
