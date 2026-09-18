# Shared legacy dependencies

These nine modules each define something an active PCUIC module uses:

- `PCUICNormalLegacy.v`: the previous weak-head presentation, still used by
  the construct-spine, injectivity and type-join proofs.
- `PCUICAlgoConv.v`: the shared spine and comparison relations.
- `PCUICAlgoConvProps.v`: inversion lemmas on those relations.
- `PCUICAlgoConvSound.v`: declarative reduction helpers.
- `PCUICAlgoConvSubst.v`: substitution lemmas for the specification.
- `PCUICAlgoConvSymFix.v`: fixpoint-context lemmas used by hybrid conversion.
- `PCUICOpenStatements.v`: the named statements the active proofs take as
  hypotheses.
- `PCUICNoBlock.v`: typing inversions, value shapes and elimination side
  conditions.
- `PCUICWhnfTypeShape.v`: type shapes of weak head normal forms.

Sixteen other legacy modules were removed in two passes, first by import
closure and then by tracing references lemma by lemma; the lemmas in the
retained modules that only served the removed ones went with them.
Historical explanations remain in [the archived proof notes](../../../../proof-commentary-legacy.md).

The active algorithm is defined in [PCUICAlgoConvHybrid.v](../PCUICAlgoConvHybrid.v);
its final soundness and completeness proofs are in
[PCUICAlgoConvHybridInversion.v](../PCUICAlgoConvHybridInversion.v).
