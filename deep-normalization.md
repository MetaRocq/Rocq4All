# Deep normalization and irrelevant matches

`pcuic/theories/Conversion/PCUICNormal.v` is the new presentation, following
section 4.1 and Figure 4 of [Consolidating Equality in a Proof Irrelevant
Universe](https://inria.hal.science/hal-05688985v1/document). The full metatheory
is deliberately a subsequent step.

For a typed irrelevant singleton match, `irrelevant_case_data` records the
declaration, its unique constructor and branch, and the two sorted types:

- the instantiated return predicate, lifted into the branch context;
- the type of the unique branch, in that same context.

It does **not** contain a conversion proof or a conversion decision. The
projection list and reduct use the existing `make_projections` and
`iota_red 0` conventions, including the reversal of the projection list.

`normal_derivation` defines weak-head reduction, neutral and normal forms,
deep normalization, and the normalization of spines, contexts, branches and
fixpoint definitions mutually. In particular:

- `dn_iota_irrel` reduces on equal deep normal forms of the two types.
- `dn_whne_case_irrel` is stuck on unequal deep normal forms.
- Neither rule reduces the proof scrutinee or requires it to be neutral.
- The ordinary case congruence and cofix-case rules require a relevant
  scrutinee. They cannot overlap the irrelevant test once relevance
  exclusivity has been established.
- Irrelevant terms normalize to a proof marker carrying their normalized
  proposition. Their proof bodies are not evaluated. The irrelevant stuck
  fixpoint rule likewise does not demand normalization of its proof argument.
- Empty elimination on an irrelevant proof remains neutral.
- Function and record normalization use eta expansion. Spines follow their
  declared telescope, including let entries and type reduction when a
  substituted codomain must compute before revealing the next product.

The comparison syntax in `PCUICNormalForms.v` retains normalized branch
types and the two normalized types inspected by a stuck irrelevant match.
Binder names are omitted but relevance is retained. Its recursive comparator
uses the existing universe decision procedure, so universe expressions are
compared modulo the ambient constraints rather than by their spelling.

`decide_irrelevant_case` takes the two deep-normalization witnesses and
computes a reducing or stuck outcome, with a derivation of that outcome.
`normalize_irrelevant_case` obtains those witnesses from `DeepNormalizationIn`.
This assumption asserts existence of finite normalization derivations only;
it does not assert their uniqueness or characterize declarative conversion.
These functions decide the **new operational test**. Identifying it with
the conversion premise of `cumul_iota_irrel` still requires soundness and
completeness of equi-normalization.

## Metatheory migration

The previous weak-head presentation and its proofs have moved unchanged
(apart from a status comment) to `PCUICNormalLegacy.v`. Existing algorithmic
conversion and injectivity developments import that module explicitly. They
are not proofs about the new relation. This keeps existing proofs available
without claiming that the corrected definition satisfies their old statements.

In particular, the next metatheory step must address:

1. Soundness of equi-normalization and of the new reduction rules.
2. Mutual determinism, uniqueness of deep normal forms, and the fact that a
   weak-head normal form does not step.
3. Stability under **injective** renamings: identifying variables may turn
   unequal normal forms into equal ones, so arbitrary-renaming stability is
   false for the stuck-match test.
4. Completeness relative to declarative conversion and the intended
   normalization/injectivity assumptions.
5. Migration of algorithmic conversion, its case-neutral rules, progress,
   and the existing injectivity consequences off the legacy presentation.

The old accessibility-based `NormalizationIn` remains attached to the legacy
development. No implication between it and `DeepNormalizationIn` is asserted.

## Validation

`PCUICNormalTests.v` contains twelve checked examples covering the two local
decision outcomes, computation on a proof variable, differences below a
product head, relevance, universe constraints, and proof erasure. The match
examples take typed singleton-case data and deep-normalization witnesses;
they do not construct a closed global environment or assume the deferred
conversion theorem.

The full repository build, including these examples, passes with:

```sh
opam exec --switch=rocq-dev -- make -j4 all
```
