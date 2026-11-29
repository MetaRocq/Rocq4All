# Locally nameless checker: the first M0 proof slice

Work branch: `ln-checker-m0`, based on published `405b40a01`.
The original design and unverified OCaml prototype remain on
`ln-checker-design` at `bb2402b9c`. This branch starts a separate Rocq
implementation; it does not change the existing checker or its acceptance
path, build the prototype, or run CSLib.

## Implemented boundary

The new core has de Bruijn bound variables and positive free-variable names,
sorts, constants, inductive/constructor heads, natural literals, dependent
products, lambdas, lets and application spines. It has no casts, evars, cases,
projections, recursive blocks, native metadata or memo tables. Applications
are canonicalized when closing to Template syntax; the internal core does not
yet enforce a canonical-spine invariant by construction.

`TemplateLNSyntax.v` defines this syntax, scoping/freshness, simultaneous
instantiation, abstraction and closing. A closing assignment maps each free
name to its de Bruijn position in the outer context. The syntactic theorems
work for any assignment; the future typing development must relate it to an
actual well-formed immutable local context.

`TemplateLNClosing.v` proves:

* Closing accounts exactly for lifting a locally scoped term under binders.
* Bulk instantiation commutes with `Ast.subst`, including canonical application
  spines. Values must have no loose bound indices; they may contain free names.
* Source-spine argument order corresponds to the reversed, newest-first
  reference substitution list.
* Abstraction/instantiation are inverse under the stated scoping/freshness
  conditions; opening with a fresh name and closing in the extended assignment
  recovers the body under its binder.
* Closed images are unchanged by the reference's empty substitution.

`TemplateLNScopes.v` defines the ordinary recursive loose-bound-variable
range and proves its equivalence to scoping. Instantiation outside that range
is an identity. This proves the future skip condition, not the correctness of
a cached native range field.

`TemplateLNBeta.v` proves exact computational agreement with the existing
`TemplateBetaSpine.beta_spine`, including its accumulation order and empty
substitution of earlier arguments. The single-substitution corollary also
matches the reference operation used for zeta.

`TemplateLNM0Tests.v` covers capture avoidance, binder offsets in lets and
lambdas, argument order, removal of an entire binder prefix, free-name
distinction, canonicalized spines, inert sorts, actual reference beta-spine
agreement and a counterexample showing why the local-closure premise cannot
be dropped. Every example is a Rocq proof; no checker success is assumed.

## Validation

All five modules are registered in `safechecker/_RocqProject.in`. With the
repository's dependencies built under its configured Rocq toolchain:

```sh
make -C safechecker Makefile.safechecker
make -C safechecker -f Makefile.safechecker \
  theories/template-typechecker/TemplateLNM0Tests.vo
```

Use ordinary universe checking. This work needs neither `quick`/`vos` nor
extraction. The focused initial validation reuses compiled dependencies from
an existing checkout read-only and writes all five new objects in this
worktree; it does not rebuild or modify the CSLib agent's checkout.

The initial `Print Assumptions` audit covers eight range, closing and beta
theorems. The range theorems are closed under the global context; the closing
and reference-beta theorems mention only the existing primitive string,
integer and float *types* in Template syntax. No normalization, guard,
injectivity or additional axioms occur in these syntactic identities.

## Next proof boundary

This is **M0a**, not the complete M0 or a certified fast checker. In particular,
the closing target above is Template syntax, not a constructed annotated PCUIC
typing witness. The next slice should:

1. Define typed immutable free-variable declarations, their order/freshness
   invariant and the relation to closing assignments and reference contexts.
2. Prove the annotated-PCUIC beta/zeta `reaches` statements using the exact
   substitution boundary already established here, and the delta border.
3. Extend syntax and binder accounting for cases and recursive blocks before
   using them. Preserve the actual recursion guard and never evaluate SProp
   scrutinees/proofs as a computational shortcut.
4. Add the cache-free fuelled checker and positive constant-acceptance theorem;
   unsupported, negative and exhausted computations must defer to reference.
5. Only afterward add verified cache state/transport and explicit native
   interning/metadata invariants. The prototype's physical identity/node IDs
   cannot silently become trusted acceptance evidence.

The prototype's fail-open timeout/OOM continuation and failure-masking build
script are not used by this branch. Their hardening remains a separate task
before treating prototype runs as genuine complete-checking evidence. No
claim is made here to discharge the reference checker's existing guard,
normalization, injectivity, extraction or input-translation assumptions.
