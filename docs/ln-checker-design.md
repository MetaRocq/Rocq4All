# A locally nameless fast checker: design and evaluation

Status: design note and scratch measurements only. No production code, no Rocq
development, nothing in this note has been compiled as Rocq. Written at tip
`80dee35da` of `fully-annotated-syntax`.

Marks used throughout:

- **[read]**: read in the sources of this repository at that tip.
- **[measured]**: measured in this pass with the scratch prototype of section 7
  (unverified OCaml, scratch directory `/tmp/claude-1004/r160/`), or quoted from
  an earlier measured pass when said so.
- **[reasoned]**: an argument made here, not checked by a machine.
- **[knowledge]**: a statement about Lean's kernel made from memory. Lean's
  kernel sources are not on this machine, so none of these were checked.

## 0. Summary

Decision being designed (user, 2026-11-25): a whole alternative term-level
checker in the style of Lean's kernel (local hypotheses as free variables, a
loose bound variable range cached on nodes, instantiation of all arguments at
once, Lean-style caches), with one top-level soundness theorem and freedom
inside. It runs first; the reference checker runs on every outcome other than
"yes". The combined checker then has the reference's verdicts.

What this note proposes:

1. First scope: replace only the term-level work of a constant declaration
   (sort of the type, check of the body against the type, and the conversions
   these need). Everything at declaration and environment level stays the
   reference's.
2. One theorem, with the same conclusion as the reference's
   `direct_arithmetic_constant_check_correct`: an accepted constant has an
   annotated PCUIC witness. Proved directly against PCUIC typing and conversion,
   through a closing translation from locally nameless terms to de Bruijn terms.
3. Fuel-indexed total functions, as `OracleWhnfEvaluator.evaluator`. Fuel
   exhaustion, a missing rule and a negative comparison are all the same
   outcome: no answer, the reference decides.
4. Two stages: a cache-free checker first (the measurements say this already
   carries most of the gain), then caches as verified state threaded in Rocq.

What the measurements say [measured, section 7]: on the seven hard declarations
the prototype, replacing only the top-level conversion problems of the body
check, answers yes on every problem the reference answers yes on, and brings
`mul_helper` from 369 s to 0.65 s, sine from 5.9 s to 0.15 s, `link2._proof_40`
from 7.6 s to 0.9 s. One real disagreement was found and explained: the
prototype recognises Nat operations by name, and accepted a test whose
`Nat.add` has a wrong body. That is a faked part of the prototype, and it shows
that the registration check of the reference is load bearing.

Second pass (2026-11-26, sections 10 and 11): the design is extended from fast
conversion to the full term-level typechecker (inference and checking of every
constructor, section 10), and the prototype to a full term-level checker placed
at the constant check and run on a prefix of CSLib (section 11). In short
[measured]: on the first 73,520 declarations the fast path alone decides 98.95%
of the constants; in the cross-check of 60,898 constants against the reference
on the same build there is no fast-yes that the reference refuses, and the fast
path spends about 95 s (plus 202 s of a harness artifact) where the reference
spends 2,287 s. Sections 10 and 11 supersede sections 2.6, 4.2, 6 and 9 where
they differ.

## 1. Term representation

### 1.1 What exists

- Template `Ast.term` (`template/theories/Ast.v:298`) has `tRel`, `tVar (id :
  ident)`, `tEvar`, `tSort`, `tCast`, `tProd`, `tLambda`, `tLetIn`, `tApp f
  args` with a list of arguments, `tConst`, `tInd`, `tConstruct`, `tCase`,
  `tProj`, `tFix`, `tCoFix`, primitive literals and `tNat`. [read]
- `tVar` is not used by any accepted input: the support check
  (`pipeline/TemplateExportSupport.v:49`) returns false on `tVar`, no typing
  rule concludes on it, `UntypedConversion.v` answers `None` on it, and
  `TemplateConversionPartial.v:62` compares two `tVar` by `eqb`. Its key is a
  string (`ident`), and `tDummy := tVar ""` (`Ast.v:647`) is used as a filler.
  [read]
- The extracted `Ast.term` already carries two integer fields per node, a
  cached hash and a packed summary containing a bound on loose `tRel` indices,
  filled by `cached_Rocq_t*` smart constructors with a bounded intern table
  that is cleared at a size limit (extracted `Ast.ml`, about lines 274 to 433).
  Nodes have no stable unique identity. [read]
- The spec term type (`pcuic/theories/PCUICAst.v:272`) is fully annotated and
  has the lifts `tUp` and `tUpA`. `trans : PCUIC term -> Ast.term` erases
  annotations and lifts. [read]

### 1.2 Three options

**A. Reuse `Ast.term`, free variables are `tVar`.** No new syntax, no
translation at the border, constant bodies are used as stored, the existing
lemmas about `subst`, `lift`, `subst_instance` and `trans` apply, and the
extraction-level summary already gives the loose bound variable range. Costs:
the key is a string, so a free variable is a counter printed into a byte
string, and every map from free variables needs a decoding function;
`tDummy` occupies the name `""`, which the generator must never produce; every
reference function treats `tVar` as a failure, so nothing of the reference's
executable code can be called on open terms without care.

**B. Add a constructor `tFVar` to `Ast.term`.** Rejected: every match on
`Ast.term` in the repository changes. [reasoned]

**C. A new inductive `lterm` for the fast checker.** Free variables are
`positive`, `tCase` and `tFix` binders can be stored in the form the checker
wants, casts are gone, applications are spines by construction. Costs: a
translation `of_ast : Ast.term -> lterm` on constant bodies and declared types
(memoised per constant and universe instance), its inverse on closed terms for
the statement, and a second copy of the substitution lemmas.

**Proposal: C**, for three reasons. [reasoned]

1. The invariants of the fast checker (no cast, no `tEvar`, no `tVar ""`,
   applications flattened, free variables decodable) are then facts about a
   type instead of side conditions on every lemma.
2. The reference's functions and the fast checker's functions cannot be mixed
   by accident, so "no layer-by-layer correspondence" is enforced by typing.
3. The prototype is written this way (own node type, translation memoised on
   physical identity) and the translation cost is invisible in the
   measurements: 0.27 s of locally nameless work in total on `mul_helper`,
   translation included. [measured]

Option A stays a reasonable fallback if the duplicated substitution lemmas turn
out larger than estimated. The choice is listed as a user decision in section
9, because it fixes the shape of every statement.

### 1.3 Node metadata

Lean [knowledge] caches on each expression node a hash, the loose bound
variable range, and flags (has free variable, has universe parameter, has
metavariable). The fast checker needs two of these:

- `loose_range t : nat`, the least `k` such that no bound variable of `t`
  points outside `k` enclosing binders (0 means locally closed);
- a hash, for the caches of section 5.

Two ways to provide `loose_range`:

1. **Rocq field.** `lterm` nodes carry a `nat` field and are built only by
   smart constructors; a predicate `wf_meta t` says every field equals the
   recursive function. Nothing new is trusted. Cost: the field is visible in
   every match, `wf_meta` is a precondition of every lemma, and extracted `nat`
   is Peano in this pipeline [read], so the field needs an extraction mapping
   to a machine integer anyway.
2. **Extraction level.** In Rocq, `loose_range` is an ordinary recursive
   function, with the lemma `loose_range t <= k -> instantiate_at k s t = t`.
   At extraction it is replaced by a read of a field filled by the smart
   constructors, exactly as the existing hash and summary fields of `Ast.term`
   are. What is trusted: that the OCaml field equals the Rocq function. This is
   the same kind of trust as the existing cached summary, and of a smaller kind
   than a cache table: the field is a function of the node alone, computed once
   at construction, with no eviction and no key equality.

**Proposal: 2**, reusing the mechanism that exists. [reasoned] With option 1 a
wrong field can only lose performance or be rejected by `wf_meta`; with option 2
a wrong field can make `instantiate` skip a subterm that has a loose variable,
which is unsound. The mitigation is that the OCaml smart constructors are a few
lines each, mechanical, and can be tested against the Rocq function on every
node of a corpus.

### 1.4 The local context

In the statements, a local context is a list, newest first:

```coq
Record ldecl := { ld_name : fvar; ld_rel : relevance; ld_body : option lterm; ld_type : lterm }.
Definition lctx := list ldecl.

Inductive wf_lctx : lctx -> Prop :=
| wf_nil : wf_lctx []
| wf_cons Δ d :
    wf_lctx Δ -> ~ In d.(ld_name) (names Δ) ->
    lc_in Δ d.(ld_type) -> option_default (lc_in Δ) d.(ld_body) True ->
    wf_lctx (d :: Δ).
```

`lc_in Δ t` says `loose_range t = 0` and every free variable of `t` is in
`names Δ`. For execution the context is a `PositiveMap` from `fvar` to `ldecl`
plus the list; a lookup happens when weak head reduction reaches a free
variable (to unfold a let) and when inference reaches one. Both views are kept
in one record with the invariant that they agree. [reasoned]

Note that a declaration here is a `tLetIn` or a binder being traversed. The
binder annotations of the calculus (relevance on the name) are kept on the
declaration, because proof irrelevance in the reference reads them
(`template_relevance`, [read]) instead of inferring a type.

### 1.5 Fresh names, and why soundness does not depend on them

A free variable is a `positive` taken from a counter that only grows. The state
of the checker contains the counter `next`, with the invariant

```coq
Definition fresh_above (next : positive) (Δ : lctx) (ts : list lterm) : Prop :=
  (forall x, In x (names Δ) -> x < next) /\ (forall t x, In t ts -> fv t x -> x < next).
```

Soundness is stated for every counter value satisfying the invariant, and the
conclusion mentions only closed de Bruijn objects: the closing translation of
section 3.1 sends a term and a context to `Ast.term` and `Ast` contexts, in
which no name remains. The top-level theorem is about closed terms in the empty
context, where every counter value is fresh. Therefore no lemma of the form
"the result does not depend on the chosen name" (equivariance, cofinite
quantification) is needed for the cache-free checker: every function is proved
sound for the name it actually picked. [reasoned] Section 5 explains where name
independence would come back with caches, and how it is avoided.

## 2. Structure of the checker

All functions are `Fixpoint`s on a fuel argument and return an `option`, in a
state monad for the counter (and later the caches). `None` means no answer.

### 2.1 Scope of the first version

Replaced (run first, reference as fallback):

- for a constant with a body or without: inference of the sort of the declared
  type, the relevance check against that sort, the check of the body against
  the declared type; with all inference, weak head reduction and conversion
  these need.

Unchanged, the reference only: quotient declarations
(`direct_quot_declaration`), inductive declarations (positivity, constructor
and recursor checks), universe declarations and constraint checking, the guard
checker, the environment fold, the kernel view of declarations
(`direct_constant_view`, `direct_cast_view`), the certificates. [read: these
are separate entry points; `direct_constant_declaration`,
`TemplateDirectDeclarationCheck.v:180`, already splits quotients from ordinary
constants]

The fast checker is given the same parameters as the reference's constant
check: `declarations`, `universes : template_universe_comparison`,
`valid_sort`, `valid_instance`, `guard`. It calls `guard` on a closed-up
fixpoint (section 2.6), so the guard checker is reused as an oracle parameter,
not reimplemented.

### 2.2 `whnf_core`

No delta. Rules, each with its reference counterpart in
`TemplateConversionPartial.v` [read]:

| rule | fast checker | reference |
|---|---|---|
| beta | all leading lambdas of the head against the spine in one `instantiate` | one argument per step (line 303), `shared_subst0 [a]` |
| zeta | `tLetIn`: instantiate the body with the definition | same, `shared_subst0 [b]` |
| let variable | free variable with a body in the context: the body, no lifting | `tRel k` with a body: `lift (S k) 0 body` |
| iota | `tCase` on a relevant inductive: `whnf` of the scrutinee, constructor head or Nat literal, masked instance comparison against `puinst`, the fields instantiated into the branch at once | same checks, `shared_subst0 values` |
| fix | recursive argument `whnf` to a constructor (or literal), relevance of the fix not Irrelevant, unfold | same |
| projection | `tProj` of a constructor application | same |
| quotient | `Quot.lift` and `Quot.ind` on `Quot.mk`, with the relevance condition of the reference | `p_application_step` quotient rule |
| cast | absent from `lterm` | stripped |

Singleton elimination (a case on an Irrelevant inductive, the reference's
`p_singleton_finish`) needs a comparison request under the fields and a check
that the fields are proofs. First version: `whnf_core` answers "stuck" on it
only when that is correct for a conversion that then fails, and since a failed
conversion is "no answer", the first version simply does not reduce it, except
when the scrutinee reduces to a constructor, where the reference and Lean agree
that the branch is taken. [reasoned; the singleton transport divergence from
Lean recorded for this repository stays inside the reference]

Lifts: `tUp` and `tUpA` exist only in PCUIC terms and are erased by `trans`.
The fast checker never sees them. In proofs they appear as the existing
congruences `reaches_up` and `reaches_upA` (`OracleWhnfStatement.v`). [read]

### 2.3 `whnf`

`whnf_core`, then Nat literal acceleration, then delta, in a loop.

Nat acceleration reuses, unchanged, the registered operations of
`TemplateNatOracleRegistry.v` and their lemmas: the registration is computed
(`oracle_registration_sound`), and `nat_rule_sound ops depth : ops_registered
ops -> rule_sound (nat_rule ...)` gives soundness of the rule against
`reaches`. [read] The fast checker uses the same `nat_rule` on the closed
image, or a locally nameless copy proved equal to it on closed arguments. The
prototype's finding of section 7.4 is the reason the registration check must
not be replaced by anything cheaper.

### 2.4 `is_def_eq`

Order of attempts, following Lean [knowledge] and the reference [read]:

1. Syntactic equality (pointer or hash-consed identity at extraction).
2. Proof irrelevance from annotations: if the left term is Irrelevant by
   `template_relevance` read through the local context, answer yes. This is the
   reference's rule and its soundness argument (`is_proof` in
   `UntypedConversion.v`), not Lean's, which infers types [knowledge]. No
   inference is needed here because the calculus stores relevance.
3. `whnf_core` both sides; sorts, products, lambdas (binders opened with one
   fresh free variable per binder, consecutive binders opened together and the
   bodies instantiated once), literals.
4. Lazy delta: compare the heights of the two heads and unfold the higher one;
   at equal heights and equal heads try the arguments first, then unfold both.
   Heights are `cst_height` and `cst_abbrev` of the Template constant body
   [read], already used by `TemplateConversionDeltaHeights.v` and
   `UntypedRecursivePolicy`. For soundness the heights are irrelevant: any
   unfolding order is sound. They matter only for speed and for agreeing with
   the reference on what is answered quickly.
5. Structural comparison of stuck terms: constants, inductives and
   constructors (masked instance comparison), projections, application spines,
   `tCase` (the reference's `case_step`: predicate under its context, branches
   under the field contexts), `tFix` and `tCoFix` blocks.
6. Eta for functions; eta for records, including records with zero
   projections (the reference's `record_projections_of` route through the
   inferred type); Nat literal against constructor form.

What the first version leaves to the fallback: every step of the reference
that infers a type inside conversion (`head_default`: type-directed eta,
unit-like records). The measurements say that on the sampled corpus one top
level problem in 843 thousand needed something the prototype lacks (section
7.3). [measured]

Failure is "no answer". The fast checker never answers "not convertible" to
the outside, so no rule needs to be complete, and the injectivity-style
reasoning that the reference needs for negative answers is not needed.

### 2.5 Universes

Reused unchanged: `template_sort_compare`, `template_sort_leq`,
`template_instance_compare`, `template_masked_compare` of the
`template_universe_comparison` record, `valid_sort`, `valid_instance`, and
`subst_instance` on constant bodies and types. [read] The fast checker does no
universe reasoning of its own.

### 2.6 `infer` and `check`

Bidirectional, as the reference (`template_direct_infer`, `direct_check`,
`direct_check_lambda`, [read]), on locally nameless terms:

- free variable: its type in the context; constants, inductives, constructors:
  declared type, instance validated by `valid_instance`;
- application: infer the head, then for the spine keep the product type
  uninstantiated and instantiate with all pending arguments only when the type
  stops being a syntactic product (Lean's `infer_app` [knowledge]); each
  argument is checked against its domain by the cumulativity check (Lean's
  inference-only mode, which skips arguments, is not used: it would not be
  sound to accept on);
- lambda, product, let: open with a fresh free variable, recurse, close;
- `tCase`, `tProj`, `tFix`: the reference's premises (parameters, predicate,
  branches, relevance, guard). The guard is the parameter `guard`, called on
  the closed image of the context and the fixpoint. The rule for the
  eliminations is the largest part of inference; a first version can leave
  `tCase` and `tFix` in inference to the fallback and still be useful on proof
  terms that are mostly applications, to be confirmed by the milestone
  measurements of section 6.

The cumulativity check for `check` (the reference's `direct_backend_cumul`:
inferred type raised into the expected one) is the fast `is_def_eq` plus the
sort inequality, with the same "no answer" convention.

### 2.7 Caches

Listed here, designed in section 5: `whnf_core` results, `whnf` results,
inferred types, equality successes. Lean also caches failures within one
comparison [knowledge]. A failure cache is allowed here without any proof
obligation as long as failure means "no answer": a wrong negative entry can
only send a problem to the reference. That holds in OCaml tables as well as in
verified state, and it is the one cache that needs no invariant. [reasoned]

## 3. The soundness theorem

### 3.1 Closing translation

```coq
(* position of a free variable in the context, newest = 0 *)
Fixpoint close_at (Δ : lctx) (k : nat) (t : lterm) : Ast.term := ...
  (* fvar x  => tRel (k + index_of x Δ);  bvar i => tRel i;  binders increase k *)
Definition close Δ t := close_at Δ 0 t.
Fixpoint close_ctx (Δ : lctx) : Ast.Env.context := ...
  (* each declaration closed in the context below it *)
```

Key lemmas [reasoned, to be proved]:

```coq
Lemma close_instantiate Δ k s t :
  Forall (lc_in Δ) s -> loose_range t <= k + #|s| ->
  close_at Δ k (instantiate_at k s t)
  = subst (map (close Δ) (rev s)) k (close_at_shifted Δ k #|s| t).

Lemma close_open_fresh Δ d t :
  wf_lctx (d :: Δ) -> ~ fv t d.(ld_name) -> loose_range t <= 1 ->
  close (d :: Δ) (instantiate [fvar d.(ld_name)] t) = close_at Δ 1 t.
  (* opening a binder with a fresh variable and closing in the extended context
     is the body under the binder: no substitution, no lift *)

Lemma close_weaken Δ' Δ t : lc_in Δ t -> close (Δ' ++ Δ) t = lift0 #|Δ'| (close Δ t).

Lemma close_abstract Δ d t :  (* leaving a binder *)
  wf_lctx (d :: Δ) -> lc_in (d :: Δ) t ->
  close_at Δ 1 (abstract d.(ld_name) t) = close (d :: Δ) t.

Lemma close_of_ast t : closedn 0 t -> supported t -> close [] (of_ast t) = strip_casts t.
```

`close_open_fresh` is the lemma that makes the locally nameless discipline
cheap in proofs: entering a binder changes nothing in the closed image.
`close_instantiate` with `k = 0` and a body that is `n` lambdas deep is `n`
beta steps of the spec.

### 3.2 Top-level statement

Section context, the same as the reference's correctness sections [read]:
`cf`, `gc`, `pc`, `pst`, `gcc`, `Σ : global_env_ext`, `wfΣ : wf Σ`,
`RetroknowledgeWellformed Σ`, `hInj : DeepTypeCtorInjStatement Σ`,
`hHeads : DeclarativeNeutralInjectivity Σ`,
`hNorm : TypingCertificates.DeepNormalizationIn Σ`, `declarations` with
`translated : trans_global_decls Σ.1.(declarations) = Some declarations`,
`valid_sort`, `valid_instance` with their two specifications, `guard` with
`guard_valid : direct_recursive_guard_spec guard`.

```coq
Theorem ln_constant_check_sound fuel kn raw c :
  ln_constant_check declarations universes valid_sort valid_instance guard fuel kn raw = Some c ->
  c = direct_constant_view declarations valid_instance raw /\
  ∥ ∑ d, on_constant_decl (lift_typing typing) Σ kn d × (trans_constant_body d = c) ∥.
```

This is the conclusion of `direct_arithmetic_constant_check_correct`
(`TemplateNatContextStage.v:2429`) for an accepted constant [read], so the two
checkers are interchangeable where that lemma is used. `ln_constant_check`
returns `None` on quotient constants.

### 3.3 Invariants per function

All quantify over a well-formed local context and a PCUIC context that closes
to it:

```coq
Definition ctx_rel (Δ : lctx) (Γ : PCUIC.context) : Prop :=
  wf_lctx Δ /\ wf_local Σ Γ /\ trans_local Γ = close_ctx Δ.

(* reduction *)
Definition ln_reduces Δ (t r : lterm) : Prop :=
  forall Γ t0, ctx_rel Δ Γ -> trans t0 = close Δ t -> reaches Γ t0 (close Δ r).

Lemma ln_whnf_core_sound fuel st Δ t r st' :
  lc_in Δ t -> fresh_above st.(next) Δ [t] ->
  ln_whnf_core fuel Δ t st = (Some r, st') ->
  ln_reduces Δ t r /\ lc_in Δ r /\ fresh_above st'.(next) Δ [r].
(* same statement for ln_whnf *)

(* conversion *)
Lemma ln_is_def_eq_sound fuel st Δ t u st' :
  ln_is_def_eq fuel Δ t u st = (Some true, st') ->
  forall Γ t0 u0, ctx_rel Δ Γ -> trans t0 = close Δ t -> trans u0 = close Δ u ->
  untyped_convertible Γ t0 u0.

(* inference *)
Lemma ln_infer_sound fuel st Δ t A st' :
  ln_infer fuel Δ t st = (Some A, st') ->
  forall Γ, ctx_rel Δ Γ ->
  direct_inference_spec Γ (close Δ t) (Some (close Δ A)).
```

`reaches` is the relation of `OracleWhnfStatement.v`: for every type of `t0`
there is a PCUIC term whose erasure is the result and which is convertible to
`t0` at that type. `untyped_convertible` is the conclusion of the reference's
`untyped_checker_sound` (`UntypedConversionSoundness.v:85`).
`direct_inference_spec` is the reference's specification of inference
(`TemplateDirectCheck.v:423`): some PCUIC `t0 : T` with `trans t0` the raw term
and `trans T` the answer. [read] Reusing these three relations verbatim is what
lets the fast checker's lemmas feed the existing declaration-level lemmas.

### 3.4 Proof route

**Directly against PCUIC typing and conversion**, not against the reference's
Template-level request tree.

- The reference evaluator's soundness (`evaluator_sound`) is a proof about the
  reference's `whnf_step` tree, interpreted with fuel. The fast checker does
  different steps in a different order (multi-argument beta, lazy delta inside
  conversion), so simulating the reference's function would force the
  layer-by-layer correspondence the decision excludes. [reasoned]
- What is reusable is one level lower: the relation `reaches` with
  `reaches_refl`, `reaches_trans`, `reaches_conv`, `reaches_step` (one PCUIC
  weak head step), `reaches_up`, `reaches_upA`, and `whnf_sound_of_reaches`;
  the inversion lemmas that recover a PCUIC term from the shape of its erasure
  (in `OracleWhnfAtoms.v`, `OracleWhnfApp.v`, `UntypedConversionSoundness.v`:
  `trans_rel_inv`, `trans_const_inv`, `trans_proj_inv`, `strip_up_typing`,
  `spine_head_unlifted`, ...); the Nat rule lemmas; and for conversion the
  congruence lemmas of the reference's soundness
  (`application_spine_conversion`, `inductive_nodes_conversion`,
  `constructor_nodes_conversion`, and the files `UntypedNeutralSoundness.v`,
  `UntypedRecordSoundness.v`, `UntypedFixSoundness.v`, 3315 lines in total
  [read: sizes and statement heads; proofs not studied]).
- The new work is to restate the per-step facts as a Template-level one-step
  relation, once:

  ```coq
  Inductive tstep (Γ' : Ast.Env.context) : Ast.term -> Ast.term -> Prop := (* beta, zeta, let variable,
     delta, iota, fix, proj, quot, nat op; congruence in application head, case scrutinee,
     projection subject, fix recursive argument *)
  Lemma tstep_reaches Γ t0 w : tstep (trans_local Γ) (trans t0) w -> reaches Γ t0 w.
  ```

  and to prove each fast reduction function produces a `tstep` sequence on
  closed images, by `close_instantiate`. Whether `tstep_reaches` can be
  assembled from the existing per-step lemmas without reproving them is the
  first thing to establish (milestone M0 of section 6). The existing lemmas are
  stated about the reference's functions, not about a relation, so some
  restating is certain. [reasoned, not verified]

### 3.5 Which assumptions

- `reaches_step` uses `computation_step_sound`
  (`PCUICComputationalNormalCertification.v:153`), which is proved in a section
  assuming `wfΣ`, `hNorm`, `hInj`, `hHeads`. [read] So soundness of any
  reduction that goes through `reaches` needs `DeepNormalizationIn`,
  `DeepTypeCtorInjStatement` and `DeclarativeNeutralInjectivity` as
  hypotheses, exactly as the reference's soundness does. The reason is typing
  preservation of a weak head step in the annotated calculus, not termination.
- `DeclarativeComparisonInjectivity` is needed only if a reused comparison
  lemma takes it; to be determined lemma by lemma. [not verified]
- No file at this tip mentions `UpInjectivity` under that name. [read: grep]
- No completeness statement and no new assumption are needed. These hypotheses
  are already the content of `direct_kernel_assumptions`, carried by the
  certificate argument of the root checker, and `Print Assumptions` of the
  sound root lists only the primitive axioms and proof irrelevance (measured
  in an earlier pass, `r155`). The new root would have the same list.
  [reasoned]

Could the fast checker avoid `hNorm` altogether? Only with a proof of subject
reduction for weak head steps that does not go through normal derivations.
That is a separate question from this design and is not assumed.

### 3.6 Termination

Every function is structurally recursive on `fuel`, as
`OracleWhnfEvaluator.evaluator`. Fuel 0 returns `None`. Nested calls receive
the predecessor. There is no termination proof, no well-founded order and no
normalization argument in the executable code. The top-level fuel is a large
constant (the reference uses `Nat.tail_mul 1024 1024` for the arithmetic
oracle [read]); at extraction the Peano fuel must be a machine integer or a
lazily built numeral, as is done today.

An execution budget smaller than the fuel is useful in practice: when the fast
checker is slow on a problem the reference solves quickly, a budget bounds the
loss (section 7.5 has an example with the default budget).

## 4. How it plugs in

### 4.1 The combined check

```coq
Definition combined_constant_check ... retro kn raw : partial (option constant_body) :=
  match ln_constant_check declarations universes valid_sort valid_instance guard ln_fuel kn raw with
  | Some c => p_ret (Some c)
  | None => direct_arithmetic_constant_check declarations universes valid_sort valid_instance guard retro kn raw
  end.
```

Defined next to the staged constant check (`TemplateNatStagedContext.v`),
which is where the reference's constant check is given its guard and backend.
[read: the definitions; the path from the environment fold down to this
function was not traced in this pass]

### 4.2 Why the verdicts are the reference's

Both checkers return, when they accept, `direct_constant_view declarations
valid_instance raw`: the reference by definition
(`TemplateNatContextStage.v:433`), the fast one by the first conjunct of its
theorem. So the outputs agree whenever both accept, and only the accepted set
matters.

```coq
Lemma combined_constant_check_correct ... :   (* the reference's statement, unchanged *)
  exists result, combined_constant_check ... kn raw ↦ result /\
  match result with None => True | Some c =>
    c = direct_constant_view declarations valid_instance raw /\
    ∥ ∑ d, on_constant_decl (lift_typing typing) Σ kn d × trans_constant_body d = c ∥ end.

Lemma combined_accepts_of_reference ... c :   (* no assumption *)
  direct_arithmetic_constant_check ... kn raw ↦ Some c -> combined_constant_check ... kn raw ↦ Some c.

Lemma reference_accepts_of_combined ... c :   (* uses the reference's completeness *)
  combined_constant_check ... kn raw ↦ Some c -> direct_arithmetic_constant_check ... kn raw ↦ Some c.
```

The second is immediate from the definition and the equality of outputs. The
third is: the fast checker accepted, so by soundness there is a typed `d` with
`trans_constant_body d = direct_constant_view raw`; the reference's
completeness (`direct_arithmetic_constant_check_complete`,
`TemplateNatStagedContext.v:109`) then says the reference accepts
`trans_constant_body d`. Two things are owed here and not verified in this
pass: completeness is stated for the input `trans_constant_body d`, which is
the view of `raw` and not `raw` itself, so a lemma "the check on `raw` and on
its view agree" is needed (the view strips casts and expands unsaturated global
heads); and completeness has its own hypotheses (`direct_complete_settings`).
The honest statement is therefore: **equal verdicts under the hypotheses of
the reference's completeness, and soundness of the combined checker without
them.** [reasoned]

### 4.3 Roots

- Existing roots keep their statements and their proofs:
  `check_template_kernel_environment_sound`,
  `check_template_kernel_environment_complete`, `untyped_checker_sound`,
  `untyped_complete`, `isconv_template_iff`. They are about the reference.
- New: `check_template_kernel_environment_fast` defined as the reference's
  environment checker with `combined_constant_check` in place of the constant
  check, with

  ```coq
  Theorem check_template_kernel_environment_fast_sound sprop raw certificate checked :
    check_template_kernel_environment_fast sprop raw certificate = Some checked ->
    ∥ ∑ (cf : checker_flags) Σ, wf Σ * (trans_global_env Σ = Some checked) ∥.
  Theorem check_template_kernel_environment_fast_complete ... : (* statement of the reference's *)
  ```

  Soundness follows from `combined_constant_check_correct` wherever the
  reference's proof uses the constant check's correctness lemma; completeness
  follows from the reference's completeness and
  `combined_accepts_of_reference`. This requires the environment checker to be
  parameterised by its constant check, or duplicated at its top. How invasive
  that is was not measured. [not verified]

### 4.4 Extraction and existing memo tables

The existing tables (`whnf_memo.ml`, `argument_memo.ml`, `oracle_memo.ml`,
syntax sharing) are keyed on `Ast.term` and stay with the reference path,
untouched. The fast path has its own state (section 5) and does not read or
write them. Extraction adds: the `lterm` smart constructors with the cached
fields, the realisation of `fvar` and fuel as machine integers, and, if caches
are OCaml tables, their hooks.

## 5. Trusted base and caches

### 5.1 The problem specific to this design

Lean's caches are keyed on the expression alone and stay valid across local
contexts, because a free variable's identity determines its type [knowledge].
In a proof, an entry computed in context `Δ, x, y` for a term that mentions
only `x`, and reused in `Δ, x, z`, is a judgment transported between contexts
that are not extensions of one another. Stated as a typing or conversion
judgment it needs strengthening, which should not be assumed available for the
annotated calculus. [reasoned]

Three ways out:

1. **Scope-tagged entries.** Tag each entry with the context it was computed
   in (depth and newest name), and accept a hit only if that context is a
   prefix of the current one. Proof: weakening only (`close_weaken`). Loses
   reuse between sibling binders.
2. **Entries as traces.** The invariant of a table is not a judgment but the
   existence of a cache-free computation: "there is a fuel such that the
   cache-free function, on this key, returns this value". The cache-free
   functions are proved sound for every well-formed context containing the
   key's free variables, so a hit is sound wherever the term makes sense. No
   strengthening. The cost: the cache-free functions pick fresh names from the
   counter, so "the cache-free function returns this value" must be stated up
   to the names it creates internally. For `whnf` this is free: weak head
   reduction never opens a binder, so it creates no name. For `is_def_eq` the
   value is a boolean. For `infer` the internal names are abstracted before
   returning; the invariant is then stated with an inductive graph of the
   computation in which each binder is opened with some name outside an
   explicit finite set, and a hit is used in a context whose names are all
   older than the entry or newer than its last internal name (the counter only
   grows, so this holds by construction).
3. **No persistent caches**, only hash-consing and the per-call memo of
   `instantiate`.

**Proposal:** ship 3 first (milestones M1 to M3), then 2 for `whnf_core` and
`whnf` (no names involved), then equality successes, and decide on the `infer`
cache from measurements. The measurements of section 7.6 say option 3 already
gives 369 s to 1.2 s on `mul_helper`, and that persistent caches then gain a
further factor of 1.5 to 3. [measured]

### 5.2 Verified state versus OCaml tables

- **State-passing in Rocq**: the tables are fields of the state record
  (`PositiveMap` or a hash trie keyed on a node identifier), every function is
  in the state monad, and the invariants above are proved. Nothing is trusted
  beyond what extraction already trusts. Cost: a map lookup is logarithmic and
  allocates on insertion; the key must be a number, so nodes need identifiers,
  which means hash-consing must itself be part of the verified state (an
  interning table from node shapes to identifiers, with the invariant that
  equal identifiers mean equal terms). That is a real piece of work but it
  turns "pointer equality" into a proved fact.
- **OCaml tables behind identity hooks** (as `whnf_share` and `eval_share`
  today): in Rocq the hook is the identity function, so the proof is about the
  cache-free functions and is unaffected; the table is trusted to return only
  what the function would return. What is trusted is the key equality of each
  table, exactly as for `whnf_memo.ml` today [read: this is the stated trust of
  the existing tables]. With free variables the keys no longer need the
  context, which makes these tables simpler than the existing ones, not more
  delicate.

The verified option is feasible and is the only one that adds nothing to the
trusted base; its price is the verified interning table. The OCaml option adds
tables of the kind that already exist. This is a user decision (section 9).
Either way the Rocq functions are written in a state monad from the start, so
the choice can be made at M4 without rewriting them.

### 5.3 What is trusted in total, first version without persistent caches

Beyond the existing extraction hooks: the cached `loose_range` and hash fields
of `lterm` nodes (section 1.3), and the machine-integer realisation of `fvar`
and of fuel. Hash-consing is not needed for soundness and not trusted: without
it, `instantiate` and syntactic equality are merely slower.

## 6. Work breakdown

Sizes are lines of Rocq, estimated from the sizes of the corresponding
reference files [read] and not from experience with this proof.

| part | files | lines |
|---|---|---|
| `lterm`, `instantiate`, `abstract`, `loose_range`, `fv`, `of_ast`, their algebra | 3 | 900 to 1300 |
| `close`, `close_ctx`, the lemmas of 3.1, `ctx_rel` | 2 | 800 to 1200 |
| `tstep` and `tstep_reaches` (restating per-step soundness as a relation) | 2 | 700 to 1500 |
| `ln_whnf_core`, `ln_whnf` and their soundness, Nat rule glue | 3 | 900 to 1300 |
| `ln_is_def_eq` and soundness (binders, lazy delta, neutrals, case, fix, eta, record eta) | 4 | 1800 to 3000 |
| `ln_infer`, `ln_check` and soundness, applications and binders | 3 | 1200 to 1800 |
| the same for `tCase`, `tProj`, `tFix` | 2 | 1500 to 2500 |
| constant check, combined check, lemmas of 4.2, the fast root | 2 | 500 to 900 |
| extraction glue and OCaml smart constructors | 2 + OCaml | 200 + 300 |
| caches as verified state (interning table, three tables, invariants) | 4 | 2000 to 3500 |

Total without verified caches: 8500 to 14000 lines in about 23 files. With
verified caches: 10500 to 17500. For comparison the reference's term-level
stack is of the same order (inference files 1852 + 347 + 1752 lines, conversion
soundness 3315 lines, the oracle evaluator 1694 lines). [read]

Milestones, each testable on real declarations:

- **M0 (proof spike, no extraction).** `tstep_reaches` for beta, zeta and
  delta, and `close_instantiate`. Establishes whether the reuse of section 3.4
  works. If it does not, the estimate for reduction doubles. About 2 weeks.
- **M1 (fast conversion behind the reference's inference).** `ln_whnf`,
  `ln_is_def_eq` and their soundness, plugged as a first attempt in front of
  the reference's top-level conversion (the hook point the prototype uses:
  `infer_template_backend_conversion` in `TemplateDirectConversionModel.v`),
  with the border translation `of_ast` and context opening. Root: a variant of
  the conversion contract. This is exactly what the prototype measures, so the
  expected gains are those of section 7. Test: the seven declarations, the
  manifest, cslib.
- **M2 (inference without eliminations).** `ln_infer` for applications,
  binders, lets, constants; fallback on `tCase`, `tFix`, `tProj`. Test: how
  many declarations of a corpus are fully accepted by the fast path; balance,
  whose remaining 14 s are inference (section 7.2).
- **M3 (eliminations, constant check, fast root).** The theorem of 3.2.
- **M4 (caches).** Decision of 5.2, then `whnf` tables, equality successes,
  `infer`.

M1 alone is a complete, verified, useful deliverable. That is the main
structural recommendation of this note: the order makes the plan fail late and
cheaply instead of early and expensively.

Risks, and what would make the plan fail:

1. `tstep_reaches` cannot reuse the existing per-step lemmas and has to be
   reproved against PCUIC: the reduction part doubles; not fatal.
2. The inversion from an erased term to an annotated one under an opened
   binder: the reference's lemmas are stated with `trans_local Γ`; here the
   context is `close_ctx Δ`. If `ctx_rel` composes badly with them, every
   reused lemma needs a wrapper.
3. The `tCase` rule in inference is the largest single item and the least
   understood here. M2's fallback bounds the damage.
4. Verified caches for `infer` (section 5.1, option 2) may need the name
   bookkeeping to be heavier than sketched. The fallback is option 1 or OCaml
   tables.
5. Extraction: Peano numbers in keys or fuel, if any slips through, would
   erase the gain. The existing pipeline already handles this for the
   reference.
6. The gain may not survive real inference. The prototype replaces conversion
   only; where inference dominates (balance) it gains little. If inference in
   the fast style is not much faster than the reference's on such
   declarations, M2 and M3 buy less than M1.

### 6.1 Comparison with the alternatives

- **Cheap local fixes in the reference** (measured in pass `r159`):
  multi-argument beta takes `mul_helper` from 369 s to 78 s, variable interning
  to 198 s, both to 41 s, with the 105-entry manifest unchanged and the other
  reproducers 20 to 55 percent faster. They are small changes to verified code
  with existing statements. They do not give what the prototype gives: 0.65 s
  on `mul_helper`, and factors of 8 to 40 on sine, `exp_zero`, `o3`, `o4`,
  `link2._proof_40`. The remaining gap is, by the measurements of section 7.6,
  mostly not the persistent caches; it is the absence of lifting, the
  skipping of closed subterms, the comparison order (lazy delta with arguments
  first) and Nat acceleration inside conversion. [measured for the numbers,
  reasoned for the attribution]
- **Environment machine** (closures, de Bruijn, no free variables):
  substitution becomes delayed, which removes the cost measured on
  `mul_helper` as well. Soundness is against a readback, comparable in size to
  the closing translation. What it does not give is context-independent keys:
  a closure's meaning depends on its environment, so caches across problems
  need environment identity in the key, which is the weakness of the existing
  tables. Conversion under binders needs fresh neutral variables anyway
  (levels), which is locally nameless by another name. It is a sound
  alternative for reduction alone; for the Lean-style caches the decision asks
  for, free variables are the direct route. Not prototyped here. [reasoned]

## 7. Prototype and measurements

### 7.1 What it is

An unverified OCaml module (`/tmp/claude-1004/r160/src/r160ln.ml`, about 500
lines) linked into the extracted pipeline at tip `80dee35da`: a hash-consed
locally nameless term type with a cached loose bound variable range,
instantiation of all arguments at once with a cut-off on closed subterms,
`whnf_core`, `whnf` with delta and Nat operations on GMP integers, and
`is_def_eq` as in section 2.4 with caches for `whnf_core`, `whnf`, equality
successes and failures.

It is called at one place: the top-level conversion problems that the
reference's inference raises during the check of a declaration
(`infer_template_backend_conversion`, nesting depth 0). Each problem is
translated (terms memoised, the de Bruijn context opened into free variables,
equal contexts receiving equal variables), and then:

- mode `both`: the prototype runs, then the reference runs, both timed, the
  answers tallied; the reference's answer is used;
- mode `ln`: the prototype runs first and the reference only if the answer is
  not yes. This is the combined checker at the level of conversion problems,
  and gives an end-to-end body time.

### 7.2 What it covers and what it fakes

Covers: reduction and conversion on real terms of real declarations, with real
universe checks (the extracted `template_sort_compare`,
`template_instance_compare`, `template_masked_compare`) and real heights.

Fakes or omits:

- **No inference at all.** Inference stays the reference's. So the prototype
  says nothing about the speed of fast inference, and has no type-directed
  eta, no unit-like record eta, no singleton elimination.
- Nat operations are recognised **by name**, not by the registration check.
- The relevance condition of the quotient rule is skipped; `Quot.ind` is stuck.
- A case whose constructor has let-bound fields answers "unknown".
- Caches and hash-consing are plain OCaml tables; binder names are dropped.
- The border translation and the per-declaration construction of environment
  tables are costs the designed checker would not have in this form; the
  second is reported separately below.

### 7.3 Agreement

Tally of top-level problems, mode `both` [measured]:

| input | problems | both yes | both no | fast yes, reference no | fast not yes, reference yes |
|---|---|---|---|---|---|
| seven hard declarations | 3,858,182 | all | 0 | 0 | 0 |
| sample: 498 constants of the sine closure (every 40th with a body) | 843,511 | 843,509 | 0 | 0 | 1 (and 1 reference timeout) |
| manifest, 105 entries (86 accept, 19 reject) | 83,509 | 82,638 | 866 | **4** | 1 |

- The 4 disagreements are all in the manifest entry `native_add_wrong_body`,
  which declares a `Nat.add` whose body is not addition. The prototype matched
  the name and computed with GMP; the reference's registration check refused.
  In mode `ln` this entry is accepted where REJECT is expected. This is the
  faked part listed above, not a defect of the design, and it is the best
  argument in this note for reusing `oracle_registration_sound` unchanged. The
  one "fast no, reference yes" of the manifest is the companion entry
  `native_add_wrong_body_fallback`, same cause.
- The one "fast no, reference yes" of the sample is a comparison of two `Eq`
  types involving `Lean.Grind.Linarith.Poly.denote'.go`. Not diagnosed. It is
  an incompleteness of the prototype, harmless for the combined checker.
- With these two causes set aside there is no disagreement on 4.78 million
  problems.

### 7.4 Times

Body check of one declaration, seconds [measured; reference = the same binary
with the prototype off]:

| declaration | reference | combined (mode `ln`) | fast part alone (type and body problems) | top-level problems |
|---|---|---|---|---|
| `mul_helper` | 369 | 0.65 | 0.27 | 95,943 |
| sine | 5.90 | 0.145 | 0.12 | 34,666 |
| `exp_zero` | 0.75 | 0.063 | 0.07 | 14,930 |
| `link2._proof_40` | 7.59 | 0.89 | 0.25 | 219,181 |
| balance | 19.66 | 14.46 | 3.49 | 3,440,589 |
| `o3` | 0.516 | 0.054 | 0.033 | 8,394 |
| `o4` | 1.549 | 0.181 | 0.085 | 44,479 |

- On `mul_helper` the 18 problems that cost the reference 12 to 31 s each take
  0.001 to 0.03 s each.
- Balance barely moves: in mode `both` the reference spends 8.9 s in the
  top-level conversions and the rest in inference (3.4 million problems, most
  of them trivial). Conversion is not its bottleneck. Whether a fast inference
  fixes it is not measured.
- Sample of 498 ordinary constants: the reference accepts 497 in 21.6 s of
  body time and times out on one at 20 s
  (`Lean.Grind.CommRing.PPoly.natAbs_coeff_le._proof_1_3`); the combined mode
  accepts all 498 in 5.9 s of body time, the formerly timed-out one in 3.2 s.
  Over the sample the reference spends 38.4 s in top-level conversions and the
  prototype about 1.1 s, after subtracting 18.2 s spent rebuilding the
  prototype's environment tables for each declaration. That rebuild is a
  harness artifact (the designed checker reads the environment it is given),
  but it is real time in these runs and is why no overhead figure for easy
  declarations is claimed here beyond: the fast part proper is a small
  fraction of the reference's conversion time on them.
- Manifest: verdicts 105 of 105 in mode `both` (the reference decides), 104 of
  105 in mode `ln` (the entry above).

### 7.5 A fuel finding

Before Nat operations were recognised (a bug in the name matching of the first
build), the prototype unfolded Nat arithmetic in unary on one sine problem and
ran 112 s to exhaust a budget of 20 million steps on a problem the reference
answers in 0.11 s. With the default budget lowered to 2 million steps a
comparable miss costs about 5 s. The designed checker needs an execution
budget well below its logical fuel, and the budget should be small: the
fallback is always there.

### 7.6 Without persistent caches

Same build with the `whnf_core`, `whnf` and equality tables disabled
(hash-consing, pointer equality and the per-call memo of `instantiate` kept),
mode `ln`, body seconds [measured]:

| declaration | reference | with caches | without |
|---|---|---|---|
| `mul_helper` | 369 | 0.65 | 1.17 |
| sine | 5.90 | 0.145 | 0.39 |
| `exp_zero` | 0.75 | 0.063 | 0.10 |
| `link2._proof_40` | 7.59 | 0.89 | 2.67 |
| balance | 19.66 | 14.46 | 17.60 (one problem out of budget) |
| `o3` | 0.516 | 0.054 | 0.082 |
| `o4` | 1.549 | 0.181 | 0.54 |

So a cache-free verified checker (milestones M1 to M3) would already carry
most of the gain, under the caveat that hash-consing was still on in this run.
The effect of removing hash-consing as well was not measured.

## 8. What is not established

- Nothing was compiled in Rocq. Every lemma in sections 3 and 4 is a proposed
  statement.
- The reuse claimed in 3.4 rests on reading statement heads, not proofs.
- The plug point of 4.1 and the parameterisation of the environment checker in
  4.3 were not traced through the environment fold.
- The view lemma owed in 4.2 was not looked for.
- Fast inference was neither prototyped nor measured.
- The prototype's one unexplained incompleteness was not diagnosed.
- Statements about Lean's kernel are from memory.
- The seven hard declarations and the sample come from three dependency
  closures; the sample is every 40th constant of one of them, not a random
  sample of cslib.

## 9. Decisions for the user

1. **Representation**: a new `lterm` type (proposed) or `Ast.term` with `tVar`
   as free variable.
2. **Node metadata**: extraction-level cached fields for `loose_range` and
   hash (proposed, same mechanism as today's summary field, adds two trusted
   field readers) or Rocq fields with a well-formedness predicate.
3. **Caches**: verified state including a verified interning table (adds
   nothing trusted, 2000 to 3500 lines) or OCaml tables behind identity hooks
   (the kind of trust that exists today). Can be postponed to M4.
4. **Order**: accept M1 (fast conversion in front of the reference's top-level
   conversion, the reference's inference kept) as the first verified
   deliverable, before any fast inference. The measurements support it.
5. **Cheap fixes first or not**: multi-argument beta and variable interning in
   the reference are small, measured, and independent of this design; they
   also speed up the fallback path. Proposed: do them regardless.
6. **Verdict equality**: accept that "the combined checker has exactly the
   reference's verdicts" is a theorem under the hypotheses of the reference's
   completeness, while soundness of the combined checker holds without them.

Added by the second pass (sections 10 and 11):

7. **The fold takes the constant check as a parameter** (section 10.7): a
   `direct_constant_worker` next to the existing `check_ind`, so that the
   reference roots are instances and the fast root is another instance. This
   touches the statement of the fold, not of the roots. Needed before any
   milestone can be plugged in.
8. **Scope of the first verified inference**: leave `tCase`, `tFix`, `tCoFix`
   and the typed conversion rules (unit eta, singleton elimination,
   `Quot.ind`) to the fallback at first. Measured cost of doing so on the CSLib
   prefix: 1.05% of the constants and about 975 s of reference time in 4,652 s,
   of which 589 s are eight fuel cases that are a separate question.
9. **Verdict equality on raw input**: either prove the view lemma (the
   reference's verdict on `raw` and on its cast view agree), or add a
   view-normal precheck to the fast path, or accept the weaker proved statement
   `fast_accept_reference_accept` of section 10.7.
10. **Inductive declarations**: they are now the slowest ordinary declarations
    of the prefix (section 11.5). In or out of scope for this checker.

## 10. The full term-level typechecker (second pass, 2026-11-26)

Sections 2.6 and 3.3 gave inference in a few lines. This section spells it out
rule by rule, says how the PCUIC witness of the theorem is obtained although the
fast checker never builds an elaborated term, and settles the two items that
section 4 left owed. The marks are the same. Everything about Lean's kernel is
**[knowledge]**.

### 10.1 What the fast checker computes, and what it never computes

The reference's inference has the specification [read,
`TemplateDirectCheck.v:423` and `:518`]

```coq
Definition direct_inference_spec Γ raw result : Prop :=
  match result with None => True
  | Some A => ∥ ∑ t T, (Σ ⨾ Γ ⊢ t : T) * (trans t = raw) * (trans T = A) ∥ end.

Definition direct_check_contract Γ raw (checker : T.term -> partial (option unit)) : Prop :=
  forall A s, Σ ⨾ Γ ⊢ A : tSort s -> exists result, checker (trans A) ↦ result /\
    match result with None => True | Some _ => ∥ ∑ t, (Σ ⨾ Γ ⊢ t : A) * (trans t = raw) ∥ end.
```

So the reference does not compute an elaborated PCUIC term either. It computes
a Template type (and a yes), and its correctness lemma says that an annotated
PCUIC term with the right erasure EXISTS, inside a squash. The annotations of
PCUIC (binder sorts, the domain and codomain stored on `tApp`, the arguments
stored on `tInd` and `tConstruct`, the lifts `tUp` and `tUpA`) are all erased
by `trans`, and they are reconstructed in the proof, not in the program.

The fast checker is in the same position, and this answers the question "does
it only have to say yes". It returns `option lterm` for inference and
`option unit` for checking. It never produces the elaborated term. Its
soundness lemmas have the two statements above, read through the closing
translation of section 3.1:

```coq
Lemma ln_infer_sound fuel st Δ t A st' :
  ln_infer fuel Δ t st = (Some A, st') ->
  forall Γ, ctx_rel Δ Γ -> direct_inference_spec Γ (close Δ t) (Some (close Δ A)).

Lemma ln_check_sound fuel st Δ t E st' :
  ln_check fuel Δ t E st = (Some tt, st') ->
  forall Γ A s, ctx_rel Δ Γ -> Σ ⨾ Γ ⊢ A : tSort s -> trans A = close Δ E ->
  ∥ ∑ t0, (Σ ⨾ Γ ⊢ t0 : A) * (trans t0 = close Δ t) ∥.
```

**Where the lifts come from.** At a checked position the inferred type `B` is
compared with the expected `A` by cumulativity. The reference turns a positive
answer into `PCUICArityRaise.Raise Σ Γ B A` (three constructors: a conversion
chain; two sorts with `leq_sort`; two products with chained domains and raised
codomains) and then calls
`PCUICRaiseLift.raise_lift wfΣ hNorm hInj hComparison typed sorted raised`,
which returns a term `t'` of type `A` that is either `t` itself or `t` under a
`tUpA`, with the same erasure (`trans_up_at`). [read, proof of
`direct_check_correct`, `TemplateDirectCheck.v` around line 505] The fast
`ln_check` needs exactly this: its cumulativity function `ln_leq` must be shown
to produce a `Raise` (section 10.4), and then `raise_lift` is reused unchanged.
The lifts therefore exist only in the witness. The fast checker has no rule for
`tUp` or `tUpA` because its input, a Template term, cannot contain them.

**The returned view.** The theorem of section 3.2 promises
`c = direct_constant_view declarations valid_instance raw` and a typed `d` with
`trans_constant_body d = c`. The fast constant check is

```coq
Definition ln_constant_check ... fuel kn raw : option constant_body :=
  match raw.(cst_quot) with Some _ => None | None =>
  let A := of_ast (view raw.(cst_type)) in
  match ln_sort_of fuel empty A st0 with
  | (Some s, st1) =>
      if eqb (relevance_of_sort s) raw.(cst_relevance) then
        match option_map (fun b => of_ast (view b)) raw.(cst_body) with
        | None => Some (direct_constant_view declarations valid_instance raw)
        | Some b => match ln_check fuel empty b A st1 with
                    | (Some tt, _) => Some (direct_constant_view declarations valid_instance raw)
                    | _ => None end
        end
      else None
  | _ => None end end.
```

with `view := direct_cast_view declarations valid_instance`, the reference's
function, called once on the type and once on the body (two linear passes).
The first conjunct is then by computation. For the second: `ln_infer_sound` on
the type gives `T0 : tSort s0` with `trans T0 = view raw.(cst_type)` (the
closing translation of a term without free variables in the empty context is
the identity, lemma `close_of_ast`); `ln_check_sound` at `A := T0` gives
`b0 : T0` with `trans b0 = view b`; the PCUIC constant body `d` is built from
`T0`, `b0` and the fields that the view copies, and
`trans_constant_body d = direct_constant_view raw` holds field by field. This
is the last step of the reference's `direct_constant_declaration_correct`
(`TemplateDirectDeclarationCheck.v:584`) and can be shared with it by stating
that step as a lemma over any pair of procedures satisfying the two contracts.
[reasoned; the reference proof was read, the sharing was not attempted]

The prototype of section 11 does exactly this: it calls the extracted
`direct_cast_view`, runs on the views, and on yes returns the extracted
`direct_constant_view`. [measured: it is what ran on CSLib]

### 10.2 The mutual recursion and its fuel

Four functions call each other: `ln_whnf` (with `ln_whnf_core`), `ln_infer`,
`ln_is_def_eq`, `ln_check` (with `ln_leq`). Reduction calls conversion only in
the singleton rule (10.5) and inference only there and in the quotient rule;
conversion calls reduction everywhere and inference in the three typed rules of
10.5; inference calls both. Rocq will not accept this as a structural mutual
fixpoint on terms, since each call is on a term built by instantiation.

Proposed shape [reasoned]: one function on fuel over a request type, which is
how `OracleWhnfEvaluator.evaluator` already answers the nested requests of the
reference's `whnf_step` tree [read]:

```coq
Inductive ln_request :=
| req_whnf_core (Δ : lctx) (t : lterm) | req_whnf (Δ : lctx) (t : lterm)
| req_infer (Δ : lctx) (t : lterm)     | req_check (Δ : lctx) (t E : lterm)
| req_eq (Δ : lctx) (t u : lterm)      | req_leq (Δ : lctx) (B A : lterm).
Definition ln_answer (q : ln_request) : Type := (* lterm, lterm, lterm, unit, bool, bool *) ...
Fixpoint ln_run (fuel : nat) (q : ln_request) (st : ln_state) : option (ln_answer q) * ln_state :=
  match fuel with 0 => (None, st) | S fuel => ln_step (ln_run fuel) q st end.
```

`ln_step` is not recursive: it receives the recursive call as an argument.
Every nested call uses one unit of fuel, whatever the request, so totality is
by structure on `fuel` and there is no ordering to justify between the four
functions. The soundness proof is one induction on `fuel` of the conjunction of
the per-request statements (the `ln_whnf_core_sound`, `ln_is_def_eq_sound`,
`ln_infer_sound`, `ln_check_sound` above), with the induction hypothesis
available for every nested request at once. This is the shape of
`evaluator_sound` [read]. Structural helpers that do not reduce (`instantiate`,
`abstract`, `close`, traversals of spines) are ordinary structural fixpoints
and use no fuel.

Fuel is a step count shared by the whole declaration in the prototype
(2,000,000 nested requests). In Rocq a depth bound, as above, is simpler than a
threaded step counter and is what the evaluator uses; a declaration that needs
more depth than the bound gets no answer and goes to the reference.
[measured in section 11: how often]

### 10.3 Inference, rule by rule

`Δ` is the local context (free variable to relevance, type, optional body).
"Open" means: take a fresh name `x`, add it to `Δ`, instantiate the bound
variable by `x`. "Close" means `abstract x`. Universe checks are the
reference's parameters `valid_sort`, `valid_instance` and the three comparison
functions of `universes`, unchanged (section 2.5).

| term | fast rule | Lean counterpart [knowledge] | obligation and what is reused |
|---|---|---|---|
| free variable | type stored in `Δ` | `infer_fvar`: type in the local context | `ctx_rel` gives the `tRel` typing; needs `close_weaken` (the stored type was closed in a shorter context, the reference lifts instead [read]) |
| `tSort s` | `valid_sort s`, answer `Sort (super s)` | `infer_sort`, level well-formedness when checking | the reference's rule, same parameter `valid_sort` with `sorts : valid_sort s = true <-> wf_sort Σ s` [read] |
| `tProd na A B` | sort `sA` of `A`; `relevance_of_sort sA = na.relevance`; open; sort `sB` of the body; answer `Sort (sort_of_product sA sB)` | `infer_pi`: sorts of domain and codomain, `imax` | PCUIC `tProd` stores `sA`, `sB`: supplied by the two sort results; `close_open_fresh` for the binder |
| `tLambda na A t` | same relevance check; open; infer the body type `T`; answer `Prod na A (abstract x T)` | `infer_lambda`: opens all nested binders at once, then abstracts with `mk_pi` | witness `tLambda na sA sB A' t0`: `sB` exists because the body type of a typed term has a sort (validity, already used by the reference [read]); `close_abstract` |
| `tLetIn na b B t` | sort of `B`, relevance check, `ln_check b B`, open with body `b`, infer `T`, answer `instantiate [b] (abstract x T)` | `infer_let`: same, the result is instantiated (no `let` kept in the type) | same as the reference's `direct_let`, which substitutes `[b]` [read] |
| `tApp f args` | infer the head; walk the spine keeping the product uninstantiated; instantiate with all pending arguments only when the pending type is not a syntactic product, then `ln_whnf`; each argument is CHECKED against its domain | `infer_app`: same lazy instantiation; in inference-only mode Lean skips the argument checks | the spine lemma: `close (instantiate (rev args) B)` is the iterated one-argument `subst` of the reference's `direct_apply` [read]. PCUIC `tApp na sA sB A B u v` stores the product: taken from the head's type at each step. Not Lean's inference-only mode: a skipped argument check would be unsound to accept on |
| `tConst c u` | lookup, `valid_instance`, `subst_instance u (cst_type)` | `infer_constant`: number of levels and their well-formedness | the reference's `direct_constant` [read]; closed term, `close_of_ast` |
| `tInd`, `tConstruct` (heads) | the reference's `direct_global_head` on the node: validated instance and the type as an abstraction over the declared telescope | `infer_constant` on the inductive type or constructor constant (Lean has no fully applied nodes) | PCUIC inductive and constructor nodes are fully applied; the view has already eta-expanded unsaturated heads (`direct_cast_view`), so the spine rule only meets saturated ones. Reused as is: `direct_global_head` and its lemma, called at the border on a closed node |
| `tCase ci p c brs` | 10.3.1 | none: Lean has recursors as constants with computation rules; `casesOn` is defined from `rec` | the reference's `direct_case` premises |
| `tProj p c` | infer `c`, `ln_whnf` its type to `Ind ind u` applied to `proj_npars` parameters, `direct_projection_decl`, answer the declared projection type instantiated by `c :: rev params` at `u` | `infer_proj`: whnf the structure type, walk the constructor type instantiating earlier fields by projections of the structure; a field of a `Prop` structure must be a proof | the reference's `direct_projection` and `template_projection_type` [read], with instantiate in place of `subst` |
| `tFix mfix i`, `tCoFix` | 10.3.2 | none: Lean has no fixpoint node; structural recursion is compiled to recursors | the reference's `direct_recursive` premises with `guard` as a parameter |
| `tNat ind n` | `template_nat_literal_type declarations ind` | `infer_lit`: `Nat` | reused as is [read] |
| other literals | the reference's retroknowledge rules, or no answer in a first version | `infer_lit`: `String` | reused as is |
| `tCast` | removed by the view before the fast checker runs | none in the kernel | nothing |
| `tVar`, `tEvar` | no answer | rejected | nothing |

Quotient primitives have no typing rule of their own: `Quot`, `Quot.mk`,
`Quot.lift`, `Quot.ind` are constants (with `cst_quot` set), typed by the
constant rule, and their declarations stay with the reference
(`direct_quot_declaration`). Only their reduction is specific (2.2, and 10.5 for
the relevance premise). Lean does the same: `quot` is a declaration kind and
the two computation rules live in `whnf_core`.

#### 10.3.1 `tCase`

The reference's rule (`direct_case`, `TemplateDirectCheckEliminations.v`) has
these premises [read]: the predicate carries its inversion (`pinvert`);
`valid_instance` on `puinst`; the number of parameters; the relevances of the
predicate context; the parameters and indices checked as a spine against the
inductive's telescope (`template_inductive_telescope`); the motive is a type
under `template_predicate_context`, with sort `s`; `direct_case_shape`
(allowed elimination into `s` by `ind_kelim`, relevance of `s` equal to
`ci_relevance`, not coinductive, not an eta record); the scrutinee checked
against the inductive applied to parameters and inversion; each branch checked
against `template_branch_application` under its fields; the answer is
`template_motive_application`.

Fast version: the contexts involved (predicate context, each branch's fields)
are telescopes computed by the reference's helper functions from the
declaration and the node's parameters. They are computed at the border, on the
closed image of the node's parameters, and then opened with one fresh variable
per entry; the motive, the branch bodies and the expected branch types are
instantiated by these variables once. All the checks inside are `ln_check` and
`ln_sort_of`. The helper functions and `direct_case_shape` are reused
unchanged. The cost of the border calls is linear in the size of the node's
parameters and of the declared telescopes, and is paid once per `tCase` node
(with the inference cache, once per distinct node).

Obligation: the reference's lemma for `direct_case`, re-proved with the fast
procedures as premises. The proof of that lemma is the largest single piece of
the reference's inference (`TemplateDirectCheckEliminations.v` is 1,752 lines
[read]); its statement is over arbitrary premise contracts for some parts and
tied to the reference's own procedures for others, and how much can be shared
by generalising it was not measured.

#### 10.3.2 `tFix` and `tCoFix`

Reference (`direct_recursive`) [read]: each declared type is a type whose sort
has the relevance of its binder name; each body is checked against its lifted
type under `template_fix_context`; then `guard is_cofix Γ mfix`; the answer is
the type of the selected definition.

Fast version: one fresh variable per definition, typed by the definition's
type; bodies instantiated by these variables and checked. The guard is the
parameter `guard : bool -> context -> mfixpoint term -> bool`, called on
`close_ctx Δ` and the closed fixpoint: the closing translation is the border
through which the guard checker is reused without being reimplemented. Its
specification `guard_valid : direct_recursive_guard_spec guard` is the
reference's hypothesis, unchanged. Cost: closing the context and the fixpoint
once per `tFix` node.

In the Lean exports these two rules are rare for ordinary declarations: `tCase`
and `tFix` appear in the definitions of recursors and of the structural
auxiliary constants, and proofs refer to those by name. [measured in section
11: the share of constants whose check meets a `tCase` or `tFix` node]

### 10.4 Checking and cumulativity

`ln_check fuel Δ t E` is `ln_infer` followed by `ln_leq B E`, plus the two
bidirectional rules of the reference (`direct_check_lambda`, `direct_check_let`
[read]): a lambda checked against a syntactic product whose domain is equal to
the lambda's opens once and checks the body against the codomain, which avoids
abstracting the inferred body type and comparing two products. Lean's kernel
has no bidirectional mode; it infers and compares. The prototype does not
implement the bidirectional rules.

`ln_leq B A`, mirroring `template_cumul_policy_step` [read]: `ln_is_def_eq`
first; else `ln_whnf` both; two sorts: `template_sort_leq`; two products: equal
relevances, `ln_is_def_eq` on the domains, `ln_leq` on the codomains under one
fresh variable typed by the right domain; otherwise no.

```coq
Lemma ln_leq_sound fuel st Δ B A st' :
  ln_leq fuel Δ B A st = (Some true, st') ->
  forall Γ B0 A0 sB sA, ctx_rel Δ Γ -> trans B0 = close Δ B -> trans A0 = close Δ A ->
  Σ ⨾ Γ ⊢ B0 : tSort sB -> Σ ⨾ Γ ⊢ A0 : tSort sA -> ∥ PCUICArityRaise.Raise Σ Γ B0 A0 ∥.
```

This is the second component of the reference's `cumul_sound`
(`TemplateConversionCumulSound.v:120`). The three cases map to the three
constructors of `Raise`; the conversions inside become chains
(`PCUICConversionChain.Chain`) as in the reference's proof. Then `raise_lift`.

Lean's kernel compares the inferred and expected types by definitional
equality only, since Lean has no cumulativity. The sort and product cases of
`ln_leq` exist for this calculus's universe lifts. On Lean exports they should
fire rarely; they are needed where the translation to this calculus introduced
a lift (a type at universe `u` used at `max u v`).

### 10.5 Rules of conversion and reduction that need types

Three rules of the reference's conversion and one of its reduction call
inference. The first pass's prototype had none of them; they are where the
fast checker and the reference differ most in cost, because the reference's
inference there is the slow one-argument-at-a-time inference.

| rule | reference [read] | Lean [knowledge] | fast version |
|---|---|---|---|
| proof irrelevance | `is_proof`: reads relevance annotations (`template_relevance`), no inference | `is_def_eq_proof_irrel`: infers the type of `t`, then the type of that type, compares with `Prop`, then compares the two types | annotation-based as the reference, on free variables: the relevance stored in `Δ`. No inference. Soundness: the reference's lemma on closed images |
| function eta | `head_default`: infer one side, whnf its type; if a product, compare both sides applied to a fresh variable | `try_eta_expansion`: a lambda against a non lambda whose inferred type whnf is a product | lambda against a non lambda: untyped as the reference's first eta case; neither side a lambda and both stuck: `ln_infer`, `ln_whnf`, if a product apply both to a fresh variable |
| structure eta, unit | `record_projections_of` after the same inference: an eta record type (zero fields included) compares the projections of both sides | `try_eta_struct` (a constructor application against anything of the same structure type) and `is_def_eq_unit_like` (a structure with no fields: equal when the types are) | after `ln_infer` and `ln_whnf` of the type: an eta record compares projection by projection; with zero projections the answer is yes (record eta must cover zero projections, as decided for the reference) |
| singleton elimination in `whnf_core` | a case on an Irrelevant inductive with one constructor, `IntoAny`: builds the constructor's field types from the inversion and asks a COMPARE request on types under the fields, with `template_constructor_fields_are_proofs` | K-like reduction `to_cnstr_when_K`: infers the major's type, builds the nullary constructor application, checks the types are definitionally equal | same premises as the reference; the compare request is `req_eq` under the opened fields |
| quotient `lift` | relevance of the matched argument from the declared type; Irrelevant blocks | `quot_reduce_rec`: whnf the `Quot.mk` argument | as the reference |

Each typed rule's soundness is the reference's lemma for that rule
(`UntypedRecordSoundness.v`, `UntypedNeutralSoundness.v` and the singleton part
of the whnf soundness), re-proved over the fast procedures. Evidence that they
matter [measured, section 11]: the declarations on which the prototype says
"reject" while the reference accepts are of this kind (`PUnit.rec`,
`eq_of_heq`, equation lemmas of matchers over one-constructor types, lemmas
about `Multiset`, which is a quotient).

### 10.6 The inference cache

Key: the term (with its free variables). Value: its type. In Lean the cache is
keyed on the expression pointer, with a separate table for inference-only mode.

Validity argument [reasoned]: the type of a term depends on the environment,
on the universe parameters of the declaration, and on the types of the free
variables that occur in it. A free variable's name is generated once by the
monotone counter and its declaration never changes, so two occurrences of the
same term, anywhere in the same declaration, have the same answer. This is the
whole reason for the locally nameless representation: the reference cannot
cache inference across contexts because `tRel 3` means different things in
different contexts, and it measured 176 inferences per distinct node on
`balance` [measured, first pass]. The cache is cleared between declarations
(the universe parameters and `valid_instance` change), which the prototype
does.

For the proof this is the same question as section 5.1: an entry was produced
under some context `Δ1` and is used under `Δ2`. With monotone names and
entries that mention only names declared in both, `ln_infer_sound`'s statement
quantifies over every context containing the term's free variables with their
declarations, so an entry is usable wherever its key is well scoped. The
invariant on the table is then "every entry `(t, A)` satisfies: for every
well-formed `Δ` declaring the free variables of `t` as they were declared when
the entry was made, `direct_inference_spec` holds". The delicate case is a name
that left scope: after `abstract x`, no later term mentions `x`, and stale
entries about `x` are unreachable, not false. This needs the freshness
invariant `fresh_above` of 1.5 and nothing else.

### 10.7 The two owed items of section 4

**How the environment fold reaches the constant check.** [read] The fold is
`direct_global_declarations` in `TemplateDirectEnvCheck.v`. Its section already
takes the inductive check as a parameter (`check_ind : direct_inductive_worker`,
line 214), but the constant check is written in place at line 236:

```coq
direct_bind (direct_arithmetic_constant_check decls
               (template_prepared_universes prepared retro (template_summary_of decls))
               (direct_sortb sprop levels) valid_instance (guard Σ) retro kn c)
  (fun _ => p_ret (Some (Ast.Env.ConstantDecl (direct_constant_view decls valid_instance c))))
```

Two consequences. First, the fold DISCARDS the constant check's output and
recomputes the view, so only the accept or decline of the constant check
matters and the first conjunct of the fast theorem is not needed there.
Second, the plug is a second parameter next to `check_ind`: a
`direct_constant_worker` with a correctness property (the conclusion of
`direct_arithmetic_constant_check_correct`, used at line 397) and a
completeness property (the conclusion of
`direct_arithmetic_constant_check_complete`, used in
`TemplateDirectEnvCheckCompleteness.v:88`), mirroring `direct_inductive_worker`
and `direct_inductive_complete`. The existing roots instantiate it with the
reference's check and keep their statements; the fast roots instantiate it with
the combined check. This is a change to two production files' section headers
and two proof steps; it was read, not attempted.

**The view lemma.** Section 4.2 said that deriving "the reference accepts
`raw`" from "the combined checker accepts `raw`" needs a lemma relating the
check on `raw` and on its view. Reading the completeness statements settles
what can be said without it [read]:
`direct_arithmetic_constant_check_complete` concludes, for a typed `d`,
`direct_constant_view (trans_constant_body d) = trans_constant_body d` and that
the reference accepts `trans_constant_body d`; and the root
`check_template_kernel_environment_complete` is about an input
`raw = trans_global_env Σ`. So the reference's own completeness is stated on
erasures of well-formed environments, never on arbitrary raw input. The
statement that follows from the existing lemmas alone is:

```coq
Theorem fast_accept_reference_accept sprop raw certificate checked ... :
  check_template_kernel_environment_fast sprop raw certificate = Some checked ->
  check_template_kernel_environment sprop checked certificate = Some checked.
```

(under the hypotheses of the reference's completeness root: ordinary
positivity, retroknowledge, the assumptions record). In words: whatever the
combined checker accepts, the reference accepts in its kernel view, which is
the environment both return. This is exactly as strong as what the reference's
soundness and completeness roots say about the reference itself on a raw input
(it accepts `raw` with output `checked`, and it accepts `checked`). Equality of
verdicts on the raw input itself, "combined accepts `raw` iff reference accepts
`raw`", still needs the view lemma (the reference's check of `raw` and of
`view raw` agree). It is plausible, since the reference's inference is
specified against the view (`template_direct_infer_terms_view_correct`), but it
was not proved and not tested. Two ways to avoid it: run the fast path only on
inputs that are view-normal, decided by a boolean pass that implies
`view raw = raw` without any decidable equality on terms; or accept the
statement above as the meaning of "same verdicts". [reasoned]

### 10.8 Assumptions, revised

Section 3.5 said the fast soundness needs `hNorm`, `hInj`, `hHeads` through
`reaches_step`. With checking included it also needs `hComparison`
(`DeclarativeComparisonInjectivity`), because `raise_lift` takes it [read]. So
the full fast typechecker's soundness has the same four hypotheses as the
reference's term-level correctness, all carried by the certificate of the
environment check, and no new one. It needs no completeness statement and no
normalisation argument of its own.

### 10.9 Sizes and milestones, revised

The estimate of section 6 already counted inference. Split by part, with the
typed rules of 10.5 and the fold parameter added:

| part | lines of Rocq | files |
|---|---|---|
| `lterm`, `instantiate`, `abstract`, `close`, contexts, the open and close lemmas | 1,500 to 2,500 | 4 |
| `ln_step` reduction rules and their soundness against `reaches` | 1,800 to 3,000 | 4 |
| conversion: structural rules, lazy delta, untyped eta, and soundness | 2,000 to 3,300 | 4 |
| conversion and reduction rules that need types (function eta, record and unit eta, singleton) | 700 to 1,300 | 2 |
| inference without eliminations (sorts, binders, spines, constants, global heads, literals), `ln_check`, `ln_leq` to `Raise` | 1,500 to 2,500 | 3 |
| `tCase`, `tProj`, `tFix`, `tCoFix` with border calls to the reference's helpers and the guard | 1,500 to 2,700 | 3 |
| constant check, combined check, worker parameter in the fold, fast roots | 500 to 900 | 3 |
| total without verified caches | 9,500 to 16,200 | 23 |
| verified caches as threaded state, interning | 2,000 to 3,500 | 3 |

These are estimates by analogy with the sizes of the corresponding reference
files (conversion soundness 3,315 lines, inference 3,951 lines, the oracle
evaluator 1,694 lines [read]); none of it was written.

Milestones, each testable on real declarations through extraction:

- M0 proof spike: `lterm`, `instantiate`, `close`, the beta rule and
  `close_instantiate` against `reaches`. Decides whether the closing
  translation is workable. No measurement.
- M1 fast conversion in front of the reference's top-level conversion (first
  pass measurements, section 7).
- M2 inference without eliminations plus `ln_check`, cache-free, plugged at the
  constant check with fallback. Section 11 measures what this already decides
  on CSLib, since the prototype is this milestone plus caches.
- M3 typed conversion rules of 10.5.
- M4 `tProj` (already in the prototype), `tCase`, `tFix`; the fast roots.
- M5 caches as verified state.

The order of M3 and M4 should follow the fallback counts of section 11.

## 11. The full prototype on CSLib (second pass, 2026-11-26)

Everything in this section is [measured] unless marked otherwise. The
prototype is unverified OCaml in the scratch directory
`/tmp/claude-1004/r160` (sources `src/r160ln.ml`, `src/tc_tail.ml`, generator
`src/mk_tc.py`, patch `bin/patch.py`), linked into the extracted pipeline of
tip `80dee35da`. Nothing of it is in the repository.

### 11.1 What the prototype is

It wraps the constant check of the environment fold
(`TemplateNatStagedContext.direct_arithmetic_constant_check`, the call that
section 10.7 proposes to make a parameter). For a constant that is not a
quotient primitive it runs the fast checker on the cast views of the type and
of the body: sort of the type, declared relevance, check of the body against
the type. On "yes" the declaration is accepted with the reference's view and
the reference is not run. On anything else (no rule, fuel, a negative answer,
an exception) the reference's check runs and decides.

Implemented in the fast checker: hash-consed locally nameless terms with a
cached loose bound variable range and a cached maximal free variable; typed
free variables, fresh per binder; instantiation of all arguments at once;
`whnf_core`, `whnf` with delta, lazy delta by the stored heights, proof
irrelevance by annotations, function eta, structure eta on constructor
applications, iota for `tCase`, `tFix` unfolding, projections, quotient lift,
Nat literals with the ten binary operations; inference for sorts, products,
lambdas, lets, applications, constants, inductive and constructor heads,
projections and Nat literals; checking as inference followed by the
cumulativity test of section 10.4; whnf, conversion (successes and failures)
and inference caches keyed on node identity, cleared at every declaration.

Nat operations are no longer recognised by name. A constant is treated as an
operation only when the reference's registration check
(`TemplateNatOracleRegistry.oracle_registration`, run on the current
environment) says so, and the arithmetic function applied is the one that check
returns. The wrong acceptance of `native_add_wrong_body` reported in section
7.3 is gone: the manifest of 105 entries gives 105 of 105 expected verdicts in
the combined mode and in the cross-check mode, with no fast-yes on a
declaration the reference refuses.

What the prototype fakes or skips:

- **No inference for `tCase`, for `tFix` with free variables, for `tCoFix`
  and for primitive literals other than Nat.** These answer "no rule" and the
  declaration goes to the reference. A closed `tFix` rule exists in a later
  binary (it calls the reference's guard), but its bodies then reach `tCase`,
  so it changes little and the CSLib runs do not use it.
- **No rule that needs a type inside conversion**: no unit eta, no eta on a
  neutral of record type, no singleton elimination, no `Quot.ind`. Function
  eta is syntactic (lambda against anything).
- **No bidirectional checking** of lambdas and lets.
- **Borrowed from the extracted reference**: the cast view, the types of
  inductive and constructor heads (`direct_global_head`), projection
  declarations, `valid_sort`, `valid_instance`, the sort and instance
  comparisons, the Nat registration.
- **Quotient declarations and every inductive declaration** go to the
  reference.
- Caches and hash-consing are plain OCaml tables. Fuel is a step counter
  (2,000,000 steps per declaration).
- The environment tables of the prototype are rebuilt incrementally with a
  linear scan; that cost is reported separately below as "environment load"
  and is an artifact of the harness, not of the design.

### 11.2 The runs

Input: the first 900 MB (35% of the bytes) of the full CSLib export
`/dev/shm/cslib-downstream/exports/Cslib-adace974e353.ndjson`, cut at a line
boundary and piped to `checker.exe --incremental --lean /dev/stdin`. The
prefix is used because the checker copies its input to `/tmp` (2.56 GB for the
full export) and the root file system had about 1 GB free during this pass.
Per-declaration limit 600 s, 8 GB per process. Two detached runs:

- **combined** (`comb`): fast first, reference only as the fallback. This is
  the proposed checker.
- **cross-check** (`xcheck`): fast, then the reference on every constant,
  whatever the fast answer. When the fast answer is yes the reference is given
  120 s; beyond that the pair is recorded as not cross-checked.

Files (they keep growing while the runs go on):
`/dev/shm/r160-out/B1.comb.progress` and `B1.xcheck.progress` (one JSON event
per declaration), `/dev/shm/r160-out/cs_comb.tsv` and `cs_xcheck.tsv` (one line
per constant: sequence number, name, fast result, fast seconds, steps,
reference result, reference seconds, environment load seconds, translation
seconds), `B1.*.stderr` (disagreements would be printed there),
`B1.*.result.json` at the end. Analysis script:
`/tmp/claude-1004/r160/bin/an.py LABEL`.

### 11.3 Results at the time of writing

Combined run, at checked prefix 73,520 (4,652 s of wall time), 72,295 constants
seen by the constant check:

| outcome of the fast path | constants | fast seconds | reference seconds |
|---|---|---|---|
| yes, reference not run | 71,536 (98.95%) | 499 | 0 |
| no rule: `tFix` | 572 | 15 | 361 |
| no rule: `tCase` | 114 | 20 | 0.4 |
| negative answer, reference accepts | 65 | 0.2 | 24 |
| fuel exhausted, reference accepts | 8 | 92 | 589 |

Of the 499 fast seconds, 340 are the environment load artifact and 26 the
translation from de Bruijn terms. The slowest declaration decided by the fast
path alone takes 0.57 s.

The run has passed prefix 73,297, where the replay of an earlier tip
(`320c83982`, scratch r152) stopped on the 600 s limit after 16,114 s. That
comparison mixes two things, the fast path and the reference's own progress
between the two tips: the declaration that stopped the earlier replay,
`ByteArray.utf8DecodeChar?.assemble₂._proof_2`, takes 2.5 s in the reference
of the present tip. The comparison on one build is the cross-check run.

Cross-check run, at checked prefix 61,742, 60,898 constants, same build for
both sides:

| fast / reference | constants | fast seconds | reference seconds |
|---|---|---|---|
| yes / yes | 60,345 | 297 | 2,287 |
| yes / reference over 120 s | 4 | 0.9 | 480 (capped) |
| no rule `tFix` / yes | 416 | 3.7 | 133 |
| no rule `tCase` / yes | 77 | 3.6 | 0.2 |
| negative / yes | 56 | 0.1 | 7.9 |
| yes / no | 0 | | |

- **No disagreement.** On 60,345 constants the fast yes is confirmed by the
  reference. The 4 pairs not cross-checked are `mul_helper` (two universe
  variants, 0.34 s and 0.32 s fast) and `CommRing.orzechProperty` (two
  variants, 0.08 s and 0.11 s fast); an earlier replay of the reference
  accepted all four in 150 to 390 s.
- Of the 297 fast seconds, 202 are the environment load artifact. Without it
  the fast path spends about 95 s where the reference spends 2,287 s.
- The reference has 66 constants over 5 s in this prefix, 1,406 s in total; the
  fast path spends 4.2 s on the same 66. Examples: `natAbs_coeff_le._proof_1_3`
  36.6 s against 0.20 s, `kroneckerTMulLinearEquiv._proof_2` 36.1 s against
  0.07 s, `OfSemiring.left_distrib` 33.6 s against 0.07 s.
- The fast path is the slower side on 7,454 of the 60,345 agreeing constants,
  by more than 0.05 s on 1,108 of them. Not diagnosed one by one; the
  environment load is the suspected cause since it dominates the fast time.

### 11.4 Why the fallback is taken

- **`tFix` (572 in the combined run, 361 s of reference time).** 180 of the
  first 354 are string literal constants (`LeanDirectStringLiterals.*`), whose
  bodies the exporter produces with a fixpoint; two long literals cost 11.6 s
  and 11.4 s each in the reference. The four `balance!_eq_balanceₘ` variants
  cost 22 s each. Recursors (`LeanDirect.Rec.*`) are numerous and cheap.
  Consequence for the plan: milestone M3 (eliminations) is needed for these,
  and the string literal constants deserve their own look in the reference.
- **`tCase` (114).** Cheap in the reference here. The count is low because most
  case nodes sit under a fixpoint and are counted there.
- **Negative answer where the reference accepts (65).** By name: 27 around
  `Multiset` and other quotients, 10 `_proof_` lemmas such as
  `Equiv.prodPUnit._proof_1` and `Equiv.piUnique._proof_1`, 7 match equation
  lemmas, 4 recursors (`PUnit.rec`, `UsesSetNotationForOrder.rec`), 17 others
  (`eq_of_heq`, ...). [reasoned, from the names, not diagnosed one by one]
  These are the rules of section 10.5 the prototype lacks: unit eta, singleton
  elimination, `Quot.ind`. They cost 24 s of reference time in total, so
  leaving them to the fallback in a first verified version is affordable.
- **Fuel (8).** All in `ByteArray.utf8DecodeChar?.assemble₁` to `assemble₄`
  proofs. The fast path burns its 2,000,000 steps in 10 to 12 s each, then the
  reference accepts in 0.7 to 16.6 s for seven of them and in 550 s for
  `assemble₄._proof_4`. Not diagnosed. Two readings are possible: a rule the
  prototype lacks sends it into a long unfolding, or its lazy delta order is
  worse than the reference's on these terms. This is the one place where the
  fast path costs time (92 s) and gains nothing, and the one declaration of the
  prefix that stays near the limit.

### 11.5 Where the time goes now

In the combined run the constant check (fast path plus fallback) accounts for
about 1,600 s of the 4,652 s, of which 340 s are the environment load artifact
and 589 s the eight fuel cases. The remaining 3,000 s are outside the constant
check: parsing, the fold, freshness, and the reference's inductive checker.
Inductive declarations are now the slowest ordinary declarations: `RCLike` 40 s
and 27 s, `NonUnitalContinuousFunctionalCalculus` 32 s, `Std.DHashMap.Raw.WF`
22 s per variant, `DTreeMap.Internal.Impl.WF` 13 s. A fast term-level checker
does not touch them in the proposed scope; if they matter, the inductive
worker's term-level calls are the next place to plug the same checker.

### 11.6 What these measurements do not show

- The runs cover a prefix of the export (about 73,500 of roughly 409,500
  declarations at the time of writing), not CSLib. Later declarations are
  heavier Mathlib material.
- No rejection occurs in CSLib, so the cross-check only exercises "fast yes
  implies reference yes" on accepted declarations. The only negative inputs are
  the 19 rejecting entries of the manifest.
- The prototype borrows the reference's helpers at the border (section 11.1);
  a verified checker that reimplements them in locally nameless form may cost
  more or less.
- A cache-free variant of the full prototype was not measured (section 7.6
  measured it for conversion only).

## 12. Third pass: `tCase`, memory, and a run past the old stopping point (2026-11-27)

Everything here is [measured] unless marked otherwise. The prototype is still
unverified OCaml in scratch (`/tmp/claude-1004/r166`, `src/r160tc.ml`, binary
`t14.checker.exe`, notes in `NOTES.txt`), linked into the extracted pipeline
of tip `fbd7bd340`. Nothing of it is in the repository.

### 12.1 What changed in the prototype

- **Inference for `tCase`**, following the reference rule
  `TemplateDirectCheckEliminations.direct_case`: instance, parameter count,
  `direct_case_names` on the predicate context and on each branch context,
  parameters and indices against the inductive telescope, the predicate context
  and branch types built by the reference's helpers
  (`template_predicate_context`, `template_branch_application`) with
  placeholder parameters and then instantiated in locally nameless form,
  `direct_case_shape` for the eliminated sort, the scrutinee type, and the
  motive applied to the indices and the scrutinee as the result.
- **Two rules that need types inside conversion**: unit eta (a term of a
  record type with zero projections is convertible to anything of the same
  type), and the singleton reduction of the reference's `p_case_step` in its
  zero-field case (a case on an irrelevant inductive with one constructor and no
  fields reduces to its branch once the motive application and the branch type
  are convertible). These remove all 66 wrong negative answers of the previous
  pass (`PUnit.rec`, `eq_of_heq`, `cast_eq`, the `Multiset` lemmas, the Grind
  match equations, ...). The binders opened by conversion are now typed free
  variables.
- **Environment load is incremental.** The previous environment is found as a
  physical suffix of the new one and only the new declarations are added; a
  bug that dropped a constant whose name was first seen through a reference
  was fixed. Environment load went from 398 s to under 1 s on the run below.
- **Memory**: the translation memo is cleared per declaration, the node table
  is reset at 1.5 million nodes, a declaration that creates more than 4 million
  nodes answers "too big", and the heap is compacted at a reset when it exceeds
  1.2 times the live size of the last compaction (13 to 77 compactions per run,
  1 to 17 s each).
- **Measurement only**: a fallback that runs over 570 s, or whose process passes
  15 GB of virtual size, is stopped and the declaration accepted without check,
  marked `ASSUMED` (or `ASSUMED-OOM`) in the TSV.

Manifest: 105 of 105 expected verdicts in the combined and the cross-check
modes, no fast yes on a declaration the reference refuses.

### 12.2 Memory: what grows

- On a 500 MB prefix the process with the fast path and per-reset compaction
  is within 0.1 GB of the reference-only process at the same declaration
  (2.31 GB against 2.42 GB at constant 50,000). Without compaction the OCaml
  heap never shrinks after a node table reset and the fast path adds 1 to
  1.5 GB by constant 70,000.
- The remaining growth is the environment and the reference's state, not the
  constant checks: with every constant before 131,395 accepted without any
  check, the process holds 8.5 GB at that point, more than the run that checks
  them (7.4 GB).
- `RLIMIT_AS` limits virtual size, which exceeds the resident size by 2.5 to
  3 GB here. The previous "out of memory" stops (constant 78,605 in the
  previous pass, 98,150 to 98,552 in this one) all happened at about 5.8 GB
  resident under the 8 GB limit. The run below uses 16 GB.

### 12.3 The run

Full CSLib export, combined mode, 600 s per declaration, `RLIMIT_AS` 16 GB.
The run stops with "out of memory" (maximal resident size 15.3 GB) after
checked prefix 133,631, on the definition
`Batteries.BinomialHeap.Imp.HeapNode.WF.rank_eq._f`. That declaration never
reaches the constant check: a run with every constant before it accepted
without check and the reference alone from there stops in the same place with
14.9 GB, and so does the same run with the fast path. It is a blocker of the
pipeline, independent of both checkers, and stops the run at about a third of
the export.

Up to that point, 131,403 constants:

| fast / reference | constants | fast seconds | reference seconds |
|---|---|---|---|
| yes / not run | 131,339 (99.95%) | 801.9 | 0 |
| fuel / yes | 24 | 118.4 | 223.9 |
| fuel / ASSUMED (over 570 s) | 18 | 90.8 | 10,260 (capped) |
| no rule (`tFix` with free variables) / yes | 22 | 0.1 | 2.0 |
| no / yes | 0 | | |
| yes / no | 0 | | |

The 18 ASSUMED constants are NOT checked: the `_proof_1`, `_proof_2`,
`_proof_5`, `_proof_6`, `goUSize._unary._proof_5` and
`goUSize._unary._proof_9` lemmas of the private `Lean.findSortedByName?`
(universe variants `@0` and `@1`, 12 constants) and of the private
`Lean.containsSortedName` (`_proof_1`, `_proof_2`, `_proof_4`, `_proof_5`,
`goUSize._unary._proof_5`, `goUSize._unary._proof_9`, 6 constants), all in
`Lean.EnvExtension`. The reference does not finish any of them in 570 s and,
without the cap, ran out of memory on the first of them in earlier runs.

Fast time 1,011 s in total, of which 203 s compactions, 53 s translation and
under 1 s environment load. Wall time to checked prefix 71,041: 953 s, against
9,215 s for the reference alone on tip `c1ee66e5d` (same machine, under
concurrent load; the two tips differ only by the closed gcd decision, which
these declarations do not reach [reasoned]). Wall time to checked prefix
78,605, where the previous pass stopped after 6,445 s: 1,527 s. On the first
77,334 constants the fast path spends 463 s (previous pass 767 s) and the
fallback 218 s (previous pass 2,093 s).

### 12.4 Remaining gaps

- **Fuel (42 constants).** All are unary structural arithmetic: a proof term
  of `omega` reduces `Nat.sub 55296 x` with `x` a variable, which the binary
  operations cannot fire on, so the compiled `Nat.rec` runs 55,296 times. The
  reference gets through 24 of these in 0.4 to 140 s but not the 18 above.
  Raising fuel does not help (30 million steps end in a stack overflow after
  243 s); a rule that computes `Nat.sub` (or `Nat.rec`) on a literal against a
  neutral argument only as far as needed would.
- **`tFix` with free variables (22 constants)**, the recursors of nested
  inductives (`Lean.Syntax.rec`, `Json.rec`, `MessageData.rec`, ...). They need
  the guard checker on a context, which the prototype cannot read back to the
  Template side. The reference takes under 0.15 s on each.
- `tCoFix`, primitive literals other than Nat, and the singleton reduction with
  fields still answer "no rule"; none of them occurs before the stopping point.
- The pipeline blocker at `rank_eq._f` and the reference's memory growth
  (about 8 GB at constant 131,000 with no constant checked) are outside the
  fast checker and decide whether a full run is possible.

### 12.5 Fourth pass: mimicking the reference's evaluation order (tip `403dd0517`)

The 42 fuel constants were not an arithmetic gap. Logging the requests that the
reference's shortcut driver sees on `assemble₁._proof_2` shows that only three
oracle shortcuts fire there, all on closed literals. The reference avoids the
unary recursion through its order of evaluation. The fast checker met a
recursor application with the same head on both sides, such as
`Int.casesOn (Neg.neg (LinearCombo.const …)) …` against `Int.casesOn …`, and
compared the arguments, which pushed the comparison under the minor premises'
binders down to `Nat.sub 55296 x`. The reference instead evaluates the closed
scrutinee to a constructor (`Int.negSucc 55295`) and never compares the stuck
minors. Two rules port this:

- **Recursor iota on unfolding.** When the head of an application is a constant
  whose body is lambdas over a `tFix`, weak head reduction unfolds it, keeps the
  result only if it is no longer stuck on the fixpoint, and otherwise leaves
  the term unchanged.
- **Closed same-head evaluation.** In lazy delta, when both sides are closed and
  have the same head, and weak head normalization changes either side, the
  comparison continues on the normal forms before trying argument congruence.

On a dependency-closed sub-export with all 42 declarations, every one is
accepted in 0.006 to 0.17 s (1.2 s in total). Before, each ran out of fuel after
2.5 to 4.8 s and then fell back to the reference, which took 0.4 to 376 s
(4,183 s in total).

The 22 `tFix` terms with free variables now go to the reference guard. The
fixpoint and its free-variable context are read back from locally nameless to
Template: free variable `p` at binder depth `d` becomes `tRel (d + n - 1 - p)`,
the context is built from the free-variable types, and the guard parameter is
called on that context. The `Lean.Syntax.rec` cases are accepted in 3 ms. The
adaptive compaction threshold is raised from 1.2 to 1.5 times the live heap.

The manifest gives 105/105 with both `R160=both` and `R160=ln`, with no
disagreement; its five open fixpoints are now accepted.

Full CSLib export, f20 (`R160=ln`, 570 s cap, 600 s per declaration, address
space 16 GB): all 131,403 constants up to the pipeline blocker are accepted by
the fast checker. There are no fallbacks, no fuel, no open fixpoint and no
disagreement.

| | f15 (third pass, same tip) | f20 |
|---|---|---|
| fast time | 790 s | 607 s |
| fallback time | 4,183 s | 0 s |
| resets and compactions | 77 / 140 s | 56 / 107 s |
| wall time to checked prefix 98,000 | | 1,656 s |
| wall time to checked prefix 133,631 | about 7,500 s | 2,635 s |

The run still stops at `Batteries.BinomialHeap.Imp.HeapNode.WF.rank_eq._f`
inside the pipeline, before any constant hook runs. It ended with "projection
scrutinee is not an inductive" in f15 and with an out-of-memory in f20
(maxrss 14.7 GB). This blocker is outside both checkers.

### 12.6 Fifth pass: past the pipeline blockers (2026-11-28 and 2026-11-29)

The prototype source, its patches and drivers are now in `prototype/ln-checker/`.

- **Pipeline fixes upstream:** two translator fixes let full runs go further.
  - `e75d2ce04`: natural literals now reach iota in the translator's weak-head evaluation. This fixed the `rank_eq._f` rejection at checked declaration 133,631.
  - `2e0d4ee28`: nested recursor cycles are now closed at a recursive container. This fixed `Lean.Widget.MsgEmbed.rec`, which had a fixpoint tied on the eta record Array, at 196,738.
- **Full CSLib runs f22 and f23 on the fixed tip:**
  - 206,110 constants were accepted by the fast checker alone, with 0 rejects.
  - 0 cases where the fast checker accepts something the reference rejects.
  - 3 Int32 lemmas (`instRxcHasSize_eq`, `instRxiHasSize_eq`, `toISize_ne_minValue._proof_1_3`) ran out of fast-checker fuel. The reference fallback then hit its 570 s cap, so they are ASSUMED, which means not checked.
- **Memory:** resident memory grows about 6 GB per 100k declarations. It follows the number of constants loaded; the fast checker's node table stays between 0.1M and 3.9M nodes because it is reset.
- **Stall:** both runs stall after checked declaration 209,272 (`Std.Iter.take`), at full CPU, before the start event of `Char.toUpper._proof_1`.
  - It is not memory. With a 24 GB cap the process held 12.3 GB resident and 14.3 GB virtual.
  - The same declarations in a small export pass in 36 s.
  - Run f24 uses the stall stack sampler to locate it.

### 12.7 Sixth pass: Nat arithmetic over the Char and Int32 ranges (2026-11-29)

f25 ran out of fast-checker fuel on 11 declarations (Int32 and ISize `instRxcHasSize_eq` and
`instRxiHasSize_eq`, `Int32.toISize_ne_minValue._proof_1_3`, `Char.all._proof_1`,
`Char.any._proof_1`, and private proofs of `Char.of_all_eq_true_aux`, `Char.of_any_eq_false_aux`
and `Char.isLower_toUpper_eq_false`). The reference fallback then hit its cap on four of them and
ran out of memory on `isLower_toUpper_eq_false._proof_1_2`, which stopped the run.

- **Cause, confirmed by profiling:** each case was unary recursion over a literal near 2^31,
  2^32, 57,344 or 10^8 (`fixedVar`). The term was an addition, subtraction, `Nat.ble` or `Nat.beq`
  whose other operand was open (a bit-vector `toNat`, a reflected omega atom `x - 57344`), so
  literal evaluation did not apply and unfolding went one step per unit. A trace of the
  reference's certified shortcuts on `instRxiHasSize_eq` showed it never evaluates these terms:
  it decides the comparison by matching arguments first.
- **Changes in `r160tc.ml` (all only remove or shorten reductions, or use definitional equations):**
  - `Nat.succ` is folded only over a syntactic literal; binary operations read a bounded succ
    chain over a literal (`R160SUCCLAZY`). Before, folding evaluated the argument of
    `succ (x + n)` recursively.
  - A Nat operation whose second operand evaluates to a literal of at least `R160NATBIG` (4096)
    while the first does not stays neutral: no unfolding, no delta height. The reference's Nat
    operations recurse on the second argument, so a big first operand is left alone.
  - Peeling: a neutral `a + n` is compared to `succ y` as `a + (n-1)` against `y`, and to
    `a' + m` (0 < m < n) as `a + (n-m)` against `a'`. These are Nat.add's defining equations.
  - Nat operations evaluate whenever both operands evaluate to literals, even if open
    (`R160NATOPEN=0` restores the closed-only gate).
  - At equal heights, lazy delta compares same-head arguments before closed evaluation, under a
    step budget (`R160SPEC`, 20000). On exhaustion the comparison answers no and both sides are
    unfolded. This stops it from proving a false equation such as `x - 2^31` against
    `x - (2^31 - 1)` by unary descent, and avoids building `List.finRange 55296`.
  - Measurement knobs: `R160ONLY` (check only matching names, unsound), `R160FAILDBG`.
- **Results on a 5,311-constant dependency-closed slice, run in both mode:** 0 DISAGREE. With t25,
  7 declarations ran out of fuel and the run hit the declaration timeout. With t34, all 5,311 are
  accepted by the fast checker: 5,304 confirmed by the reference, and 7 where the reference needs
  more than 30 s. All 11 targets are accepted in 0.002 to 0.035 s. The reference stays slow (more
  than 30 s, 570 s in f25) on `of_all_eq_true_aux._proof_1_15/_18`,
  `of_any_eq_false_aux._proof_1_15/_18` and `isLower_toUpper_eq_false._proof_1_2`. Reference
  `toISize_ne_minValue._proof_1_3` takes 15 s.
- **Manifest:** 105/105 with `R160=ln` and `R160=both`.
- **Full run f26 (t34):** 346,130 constants, all accepted by the fast checker. 0 fallbacks,
  0 ASSUMED. Checked prefix 307,004 was reached at 7,062 s (f25: 9,543 s). The run stopped at
  9,046 s with checked prefix 350,321 on "projection structure name mismatch". That rejection is
  raised by the translator (`LeanTranslate.v`, the projection annotation) before any constant hook
  runs, just after `Lean.Meta.Grind.Arith.Linear.DiseqCnstr.ctorIdx`. A 284-declaration slice
  around `DiseqCnstr.h` reproduces it in 39 s. maxrss was 23.0 GB under the 24 GB cap, so memory
  is the next limit.

### 12.8 Seventh pass: full CSLib accepted, string literals, dropped bodies (2026-11-30)

Pipeline fixes pushed to `fully-annotated-syntax` during this pass: projections of non-first mutual
structure members (DiseqCnstr.h), nested recursor helpers closed in one global order
(MsgEmbed.brecOn.go), and stopping the incremental drain after a reject (no more silent hangs).

| run | checker | verdict | unchecked | wall | maxrss |
|---|---|---|---|---|---|
| f28 | t36 | ACCEPT | 1 ASSUMED (HTML entity table literal) | 21,869 s | 36.8 GB |
| s1 | t36 + string node (`R174STR=1`) | ACCEPT | 0 | 16,150 s | 34.7 GB |
| o1 | t36 + bodies of accepted irrelevant constants cleared | stopped at 584k entries, no reject | 0 | | 27.9 GB at 578k (f28: 32.5 GB) |

- f28 is the first full run of the CSLib export to finish with ACCEPT: 587,741 entries accepted by
  the fast checker, 2 fuel cases accepted by the reference, 1 entry assumed (the 24,494 character
  literal behind `Lean.Html.namedCharRefData`, reference capped at 570 s).
- The string node removes 36,655 generated Scalars, Chars and ByteLists constants; literal checks
  fall from 4,492 s to 1.4 s, fast checker total from 8,788 s to 4,155 s, reference fallback from
  649 s to 71 s. A full expansion was needed 11 times in the whole export. The verified version is
  being built in Template and PCUIC, mirroring `tNat`.
- Clearing proof bodies lowers RSS by 10 to 29 percent with equal or slightly better time. Most of
  the remaining growth (about 6 GB per 100k entries) is not proof bodies; a heap census against
  Lean's discipline (caches reset per declaration, parse indexes freed, one copy of each term) is
  under way.
- Late in the export, most of the wall time is translation between declarations (82 percent of a
  sampled window near entry 483k), not checking.

