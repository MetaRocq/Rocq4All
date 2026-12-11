# ElimGuard

ElimGuard checks the syntax of a PCUIC eliminator with the uniform parameters,
motives, and methods bound inside each fixpoint. Each recursive call passes
those same binders before the non-uniform parameters, indices, and recursive
argument. After the telescope, the body matches directly on the structural
argument.

The checker generates the expected mutual block directly from the
inductive declaration's annotation skeleton. It uses the same component generator
as the public PCUIC eliminator, including the argument order for mutual calls. Acceptance requires equality of the entire
retained block after erasing annotations and binder names. This comparison
includes the declared types, structural argument positions, match predicates
and their indices, branches, and recursive calls. Typing separately checks
whether the declaration permits elimination into the requested sort.

The guard compares the result sorts and the parts of the annotated block
that the set model interprets. It generates an empty obligation list.

A future Template checker needs a soundness statement about the block it
actually reconstructs:

```text
template_guard input = true
reannotate input = Some defs
--------------------------------
ElimGuard.check_fix Σ Γ defs = true
```

This statement permits another reannotation of the same input to fail the
PCUIC guard if a sort annotation used by the set model differs.
