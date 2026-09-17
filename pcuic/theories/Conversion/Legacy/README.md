# Shared legacy dependencies

These modules remain in the transitive import closure of the active PCUIC
and safe-checker modules. For example:

- `PCUICAlgoConv.v` defines the shared spine and comparison relations.
- `PCUICAlgoConvSound.v` supplies declarative reduction helpers.
- `PCUICAlgoConvSymFix.v` supplies fixpoint-context lemmas used by hybrid conversion.

The other retained modules support these imports and shared metatheory.
Unused legacy assemblies, comparison proofs, audits and the normalization
bridge have been removed from both the source tree and the build manifest.
Historical explanations remain in [the archived proof notes](../../../../proof-commentary-legacy.md).

The active algorithm is defined in [PCUICAlgoConvHybrid.v](../PCUICAlgoConvHybrid.v);
its final soundness and completeness proofs are in
[PCUICAlgoConvHybridInversion.v](../PCUICAlgoConvHybridInversion.v).
