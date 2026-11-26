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
