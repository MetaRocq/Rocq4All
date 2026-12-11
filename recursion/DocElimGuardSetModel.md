ElimGuard in the set model
==========================

This document explains how the set model interprets PCUIC fixpoints, how the existing StructuralGuard proof establishes that interpretation, and how the ElimGuard instance is proved from two local branch lemmas.

# 1. What a fixpoint denotes and what we must prove

## 1.1. How the set model gives meaning to terms

The set model interprets a PCUIC term `t` as the set `interp g v E t`, using three inputs.

- `g : genv` is the global interpretation. It is a record of four functions, shown below.
- `v : valuation` determines the sets used for universe levels. Its fields assign numbers to monomorphic level names and polymorphic level indices. [Universes.v](../common/theories/Universes.v)
- `E : nat -> ZFSet` assigns a set value to each local variable by its de Bruijn index.

```coq
interp : genv -> valuation -> (nat -> ZFSet) -> term -> ZFSet
```

In the set model, `genv` is `semantic_global_environment ZFSet`. Its fields have the following types, shown for a fixed `g`.

```coq
g.(g_const)  : kername   ->        Instance.t -> valuation -> ZFSet
g.(g_ind)    : inductive ->        Instance.t -> valuation -> list ZFSet -> ZFSet
g.(g_ctor)   : inductive -> nat -> Instance.t -> valuation -> list ZFSet -> ZFSet
g.(g_branch) : inductive -> nat -> Instance.t -> valuation -> list ZFSet -> ZFSet -> list ZFSet
```

- `g_const`, `g_ind` and `g_ctor` give the meanings of constants, inductive types and constructors. For `g_ctor`, the `nat` selects the constructor.
- `g_branch` takes the inductive, branch number, universe instance, valuation, interpreted parameters and scrutinee. It returns the values to bind in the selected branch. [ModelInterp.v](../setmodel/theories/ModelInterp.v)

Soundness of `Γ ⊢ t : A` means that for every valid choice of these inputs, `interp g v E t ∈ interp g v E A`.

Some cases of `interp` illustrate how this works.

- An ordinary function type denotes a set of function graphs.
- A lambda denotes a graph that sends each argument to the value of its body in the extended assignment.
- An application looks up the result in the function graph.
- A match selects the branch for the scrutinee's constructor and evaluates it with the decoded constructor arguments.
- A proof uses the distinguished value `∅`. [ModelInterp.v](../setmodel/theories/ModelInterp.v)

## 1.2. The model interprets a mutually recursive block by solving equations

A PCUIC term `tFix mfix idx` contains the whole block `mfix` and selects the function at position `idx`. The model asks for a list of set values for **the whole block**, because each function body can refer to any of the functions in that block. It uses the same definition for a single fixpoint, where the list has one entry.

### 1.2.1. Interpret the declared types, then interpret the bodies given recursive values

**Declared types.** In the implementation, `γ` is the outer assignment called `E` above. Each function's declared type is scoped in `γ`, before the recursive names come into scope. Interpreting the type therefore gives a set of allowed values for that function straight away. The `k`-th set in `fix_tys` is the one for the `k)-th definition.

```coq
Definition fix_tys g v γ (mfix : mfixpoint) : list ZFSet :=
  map (fun d => interp g v γ d.(dtype)) mfix.
```

**Bodies.** Each body is scoped in `γ` extended with all the recursive names. To evaluate it, supply a proposed value for each of those names. The `k`-th evaluator in `fix_bods` runs the `k`-th body with those values in scope. A recursive call looks up the proposed function value and applies it to its arguments.

```coq
Definition fix_bods g v γ (mfix : mfixpoint) : list (list ZFSet -> ZFSet) :=
  map (fun d vals => interp g v (ctx_env #|mfix| vals γ) d.(dbody)) mfix.
```

**Example with one function.** Use addition, recursing on its first argument.

```coq
Fixpoint add (n m : nat) {struct n} : nat :=
  match n with
  | O => m
  | S k => S (add k m)
  end.
```

- **Given.** The declared type and body of `add`, and an interpretation of the outer context.
- **Goal.** Find a unique value `F` in the interpretation of `nat -> nat -> nat` such that evaluating the body with `F` bound to the recursive name returns `F).
- **What this step does.** `fix_tys` computes the set that `F` must belong to. `fix_bods` builds the evaluator used to test a proposal `[F]`. When the body calls `add k m`, that evaluator looks up the proposed `F` and applies it to the interpreted arguments. The resulting equations specify the search for `F`, which §1.2.4 illustrates.

**Sharing the proposed list.** Each evaluator has its own formal parameter `vals`. For a given candidate solution `l`, `fix_sol` passes the **same** list `List.rev l` to every evaluator in the block. For two functions with candidate values `[F; G]` in declaration order, both evaluators therefore receive `[G; F]` in de Bruijn order. The first must return `F`, and the second must return `G`. A different mutual block has its own candidate list.

The universe valuation `v` is already fixed when `fix_bods g v γ mfix` builds the evaluators. It is shared by the declared types and bodies. The list `vals` is supplied later and contains proposed **function values** for the recursive names.

### 1.2.2. Equations for the proposed values of the recursive functions

The list `l : list ZFSet` proposes a whole function value for each definition in the mutual block. Its `k`-th entry is the proposed interpretation of the `k`-th function. For `add`, this list is `[F]`, where `F` takes two natural numbers. The list is stored in declaration order. `List.rev l` puts the same values in de Bruijn order for evaluating the bodies, with the innermost recursive binder first.

The notation `x ≡ y` means `eqS x y`, equality valued in Rocq's proof-irrelevant sort `SProp`. The same notation compares natural numbers in the length check and set values in the body equation. [SetLogic.v](../setmodel/theories/SetLogic.v)

```coq
Definition fix_sol (n : nat) (tys : list ZFSet) (bods : list (list ZFSet -> ZFSet))
    (l : list ZFSet) : SProp :=
  (#|l| ≡ n) ∧
  (forall k, k < n -> nth k l ∅ ∈ nth k tys ∅ ∧ nth k l ∅ ≡ nth k bods (fun _ => ∅) (List.rev l)).
```

- `#|l| ≡ n` requires one value per definition.
- `nth k l ∅ ∈ nth k tys ∅` requires the proposed value for function `k` to belong to its interpreted type.
- `nth k l ∅ ≡ nth k bods (fun _ => ∅) (List.rev l)` requires evaluating body `k` with the proposed recursive values to return the proposed value for function `k`. The right-hand side evaluates the **whole body**, which can itself be a function.

### 1.2.3. Select a function from the semantic fixed point

The model uses a fixed point of the **body evaluators**. Start with a proposed list of values for the recursive functions. Evaluate every body with those values in scope and collect the results in declaration order. A semantic fixed point is a list that this operation returns unchanged. The predicate `fix_sol` also requires each value to belong to its interpreted declared type.

For `add`, the proposal is `[F]`. Evaluating its body with the recursive name bound to `F` produces a function. If that function equals `F` and `F` belongs to the interpreted declared type, then `[F]` is a solution. Once this solution is proved unique, the interpretation of the fixpoint term is `F`.

The definition below expresses that selection using sets.

```coq
Definition fix_val (n : nat) (tys : list ZFSet) (bods : list (list ZFSet -> ZFSet)) (idx : nat) : ZFSet :=
  ⋃ (ZFcomp (nth idx tys ∅)
       (fun y => exS (list ZFSet) (fun l => uniqueS (fix_sol n tys bods) l ∧ y ≡ nth idx l ∅))).

Lemma interp_tFix g v γ mfix idx :
  interp g v γ (tFix mfix idx) = fix_val #|mfix| (fix_tys g v γ mfix) (fix_bods g v γ mfix) idx.
Proof. reflexivity. Qed.
```

The expression `fun y => ...` is the test that `ZFcomp` applies to each value `y` in the interpreted type of the selected function. To keep `y`, the test must establish two facts about the same list `l`.

- `uniqueS (fix_sol n tys bods) l` says that `l` is the unique solution for the whole block.
- `y ≡ nth idx l ∅` says that the value being tested is the entry for the selected function in that solution.

The first condition depends only on the block and its equations. If it were the whole test, the existence of a unique solution would let every value in the selected function's type through. The second condition makes the test select the actual function value from the solution.

Read `fix_val` from the inside out.

1. **`exS (list ZFSet) (fun l => ...)`** means “there exists a list `l` of set values satisfying the condition after the arrow.” It is the existential quantifier in Rocq's `SProp`. Here `l` contains one proposed function value per definition. [SetLogic.v](../setmodel/theories/SetLogic.v)
2. **`uniqueS (fix_sol n tys bods) l`** means that `l` solves the body equations and every other solution equals `l`. Here `n` is the number of definitions, `tys` lists their interpreted types, and `bods` lists their body evaluators. The `∧` also requires `y ≡ nth idx l ∅`, so the value `y` must be the entry chosen by `idx`. In `nth idx l ∅`, `∅` is the empty set used as a fallback for an out-of-range index. [SetLogic.v](../setmodel/theories/SetLogic.v) · [ModelInterp.v](../setmodel/theories/ModelInterp.v)
3. **`ZFcomp A P`** is set comprehension, the subset of `A` made of elements satisfying `P`. Here `A` is `nth idx tys ∅`, the interpreted type of the selected function when the index is in range. The predicate above keeps only the function value taken from the unique solution. In the example the resulting set is the singleton `{F}`. [SetTheory.v](../setmodel/theories/SetTheory.v)
4. **`⋃ X`** is the union of the members of the set `X`. An element belongs to `⋃ X` when it belongs to at least one member of `X`. The only member of `{F}` is `F`, so `⋃ {F} = F`. This is how `fix_val` returns the function itself. Without a unique solution, the comprehension is empty and `⋃ ∅ = ∅`. [SetTheory.v](../setmodel/theories/SetTheory.v)

To build the interpretation of function `idx`, the definition uses those operations in two steps.

1. **Build a set containing the desired function value.** Start with the interpreted type of function `idx`, which contains all values allowed by that type. Use set comprehension to keep a value only if it is entry `idx` of a list that solves the equations uniquely. For an in-range index, if the unique solution has value `F` at that entry, the result is `{F}`.
2. **Return the function value itself.** The interpretation of the term must be `F`. The singleton `{F}` still has an extra layer of set membership. Taking the union removes it, because the elements of `⋃ {F}` are exactly the elements of `F`.

The lemma `interp_tFix` connects this expression to PCUIC syntax. It says that interpreting `tFix mfix idx` calls `fix_val` with the types and body evaluators from §1.2.1. The lemma `fix_val_eq` identifies the result with entry `idx` of the unique solution for an in-range index. [ModelInterp.v](../setmodel/theories/ModelInterp.v)

The theorem in §1.3 must establish that an accepted block has a unique typed fixed point. Section 3 explains how the ElimGuard proof uses constructor recursion to build it and verify the equations. [ModelInterp.v](../setmodel/theories/ModelInterp.v)

The fixed-point equations do not prescribe the order of the arguments of a branch's typing obligation. StructuralGuard could use the generated eliminator's interleaved order, provided it builds and applies the obligation in that order. Section 2.1.3 shows the two layouts.

### 1.2.4. Worked example with addition

Interpreting the body of `add` from §1.2.1 with the proposed value `F` for the recursive name gives a new function. Its equations are written pointwise below.

```coq
body_add F O     m = m
body_add F (S k) m = S (F k m)
```

The generic definition `fix_val` specifies the solution by the equation `F = body_add F`. It has no initial candidate or sequence of approximations. The **proof that a solution exists** builds the result graph by recursion on the first input. For example, to determine the result at `(2, 3)`, start at that input and follow the first argument down to zero. Then compute the results in reverse order.

1. At `(0, 3)`, the zero branch gives `3` directly.
2. At `(1, 3)`, apply `S` to the result at `(0, 3)`, giving `4`.
3. At `(2, 3)`, apply `S` to the result at `(1, 3)`, giving `5`.

These are three entries of the **same** function graph. Zero is the base case for the input. The graph gives a result for every pair of naturals by the same construction. It satisfies the fixed-point equation because its zero and successor entries obey the body equations. It is unique because those equations force the zero entry for each second argument, then force every successor entry from its predecessor. The set comprehension in `fix_val` singles out that whole graph.

## 1.3. The ElimGuard theorem

The theorem assumes three things.

- A well-formed PCUIC environment with a valid global interpretation.
- An inductive model satisfying the required laws and restrictions.
- A well-typed, well-formed mutual block `mfix` accepted by ElimGuard.

For every universe valuation `v` satisfying the global constraints and every assignment `E` satisfying `Γ`, the equations in §1.2 must have exactly one solution. This is the conclusion of `guard_model_solution`.

```coq
exS (list ZFSet)
  (uniqueS (fix_sol #|mfix| (fix_tys g v E mfix) (fix_bods g v E mfix)))
```

- `fix_tys g v E mfix : list ZFSet` lists the interpreted declared types.
- `fix_bods g v E mfix : list (list ZFSet -> ZFSet)` lists the body evaluators. Each evaluator takes values for the recursive names and returns the interpreted body.
- `fix_sol #|mfix| (fix_tys g v E mfix) (fix_bods g v E mfix) : list ZFSet -> SProp` tests whether a proposed list satisfies the conditions in §1.2.

ElimGuard rejects cofixpoints and generates an empty list of typing obligations. The proof uses the inductive model, guard acceptance and the regular typing premises. [ModelGuardSpecification.v](theories/Specification/ModelGuardSpecification.v) · [PCUICFixElimGuard.v](theories/GuardCondition/ElimGuard/PCUICFixElimGuard.v)

# 2. How the existing StructuralGuard proof works

The existing instance `structural_semantic_guard_model` proves that every well-typed block accepted by StructuralGuard has a unique typed solution to the equations in §1.2, under the model assumptions in §1.3. The generic interpreter then uses `fix_val` to select the requested function from that solution. [PCUICStructuralGuardModel.v](theories/GuardCondition/StructuralGuard/PCUICStructuralGuardModel.v)

## 2.1. Derive the motive and turn each branch into a method

### 2.1.1. The original branch and the successor goal

The model must show that **each constructor step returns a value in the expected result type**. In the successor case of addition, the induction hypothesis gives it one typed value, the result of adding `k` and `m`. The next step is to turn that value into a typed result for `S k` and `m`.

The construction proceeds by well-founded recursion on the structural input. At zero it computes the value of the base branch, which is the interpreted value of `m`. At `S k`, the recursive construction has already produced a value at `(k, m)` and the proof knows that this value belongs to the interpretation of `nat`. The name `r` refers to that **set value**, an output of the graph under construction. For example, when constructing the entry for `add 1 3`, `r` is the set representing `3`, obtained from the base branch for `add 0 3`.

For this example, a direct proof can take the interpreted successor of `r`. The inductive model already gives the rule that the successor constructor sends a value in the interpretation of `nat` to another value in that set.

```coq
(* Given the result on the predecessor. *)
r ∈ ⟦nat⟧γ

(* Apply the semantic successor constructor. *)
S_in_the_model r ∈ ⟦nat⟧γ
```

Here `S_in_the_model` denotes the interpretation of the constructor `S`. StructuralGuard uses an obligation to make the same reasoning work for a branch containing an arbitrary expression around its recursive calls. The obligation types that expression with the smaller results supplied as variables. The model can then use its semantic typing induction hypothesis for the whole expression. For `add`, this general route gives the same result as the direct constructor argument above.

- **What the original branch typing gives.** PCUIC types `S (add k m)` with the whole recursive function in scope. To apply model soundness to this derivation, the proof would have to supply a value for that function and show that it belongs to its entire declared function type. That is part of what the fixpoint proof is trying to establish.
- **What the obligation gives.** PCUIC separately types `S IHk` with `IHk : nat` in scope. The model can use this typing derivation immediately, since the induction hypothesis on `k` supplies the value for `IHk` and its membership in the interpretation of `nat`.

The goal is to build a natural-number result for `add (S k) m` from the result already constructed for `add k m`. Below, `⟦t⟧ρ` means `interp g v ρ t` with `g` and `v` fixed. In the two lines involving applications of `add`, “value for” refers to the result we assign to that call while building the function graph. The original branch judgment omits the unused scrutinee binder `n`.

```coq
(* Original branch of add. *)
  Γ, add : nat -> nat -> nat, m : nat, k : nat ⊢ S (add k m) : nat

(* We know: the values of m and k, and the result for add k m. *)
  ρ(m) ∈ ⟦nat⟧γ
  ρ(k) ∈ ⟦nat⟧γ
  r := value for (add k m)
  r ∈ ⟦nat⟧γ

(* We must construct the next result and show that it belongs to nat. *)
  value for (add (S k) m) ∈ ⟦nat⟧γ
```

### 2.1.2. Build and type the successor method

The original branch already has a typing derivation. The difficulty is using the ordinary model soundness induction hypothesis for that derivation. The recursive function `f` appears in the typing context, so a satisfying assignment must give `f` a value at its **whole declared function type**.

```coq
(* Original branch typing, with C[ ] the expression around the call. *)
  Γ, f : A, n : nat ⊢ C[f n] : B

(* Before applying ordinary soundness to this derivation, we need: *)
  ρ(f) ∈ ⟦A⟧γ
```

At this point the proof has a typed result `r` for the one smaller call `f n`. To use the original derivation directly with that result, one could prove a soundness lemma for an evaluator that accepts typed values at recursive-call sites. StructuralGuard instead uses the ordinary soundness induction hypothesis on a rewritten branch. In that branch the context has a binder for the smaller result itself, so the proof can supply `r` as part of the assignment.

The interpreter's assignment binds variables. To evaluate `add k m` it would need the whole function bound to `add`. StructuralGuard's `abstract` pass replaces the call with a new variable `IHk`, which the model can bind directly to the result `r` already obtained at `(k, m)`.

For a general branch, StructuralGuard keeps the constructor arguments and adds induction hypotheses for the recursive ones. If a recursive constructor argument takes arguments of its own, its hypothesis can be a function. The rewrite then replaces the recursive call with an application of that hypothesis to the corresponding arguments. In the successor branch of `add`, `IHk` already denotes the result for the fixed `m`, so the rewritten branch uses it directly.

The motive gives the expected type of the rewritten branch at the constructor input. In the implementation, `p'` is the PCUIC match-predicate record built for computing that type. Its `preturn` comes from the **fixpoint's declared result type**, prepared by `motive_return`, and its `psort` records the sort of that result. The function `case_branch_type` uses that predicate to instantiate the motive at the particular constructor. For addition, applying `fun _ : nat => nat` to `S k` gives `nat`. The obligation therefore checks `S IHk` at `nat`. [PCUICFixShape.v](theories/GuardCondition/StructuralGuard/PCUICFixShape.v)

```coq
(* Rewritten successor branch. *)
  Γ, m : nat, k : nat, IHk : nat ⊢ S IHk : nat

(* Define ρ' by keeping the values of Γ, m and k, and binding IHk to r.
   The type of r makes ρ' satisfy the new declaration IHk : nat. *)
  ρ'(IHk) = r      and      r ∈ ⟦nat⟧γ

(* The rewritten method has a typing derivation among the premises of type_Fix.
   The semantic induction hypothesis for that derivation gives: *)
  ⟦S IHk⟧ρ' ∈ ⟦nat⟧ρ'

(* Use this typed value for the next input. *)
  value for (add (S k) m) := ⟦S IHk⟧ρ'
```

The typing induction hypothesis gives a conditional fact: whenever the method's inputs belong to their interpreted types, its result belongs to the interpreted result type. The smaller-input recursion supplies `r` and its type membership, so the proof can use that conditional fact here. Section 2.2 spells out what the typing obligation provides, and §2.3 explains why the constructed successor result agrees with the original branch.

### 2.1.3. Order the constructor arguments and induction hypotheses

The motive and the method have different arguments. For an unindexed tree, the motive has shape `P : tree -> Type`. For an indexed family, the motive also takes the indices before the scrutinee. The induction hypotheses are arguments of the **method**.

For a constructor `node : tree -> tree -> tree`, the StructuralGuard obligation has the following method type. The constructor arguments are bound first, then the induction hypotheses.

```coq
forall (n m : tree) (IHn : P n) (IHm : P m), P (node n m)
```

In the implementation the local context starts with `ih_context brctx ihs ++ brctx` because PCUIC stores contexts innermost binder first. When read as products or lambdas, the constructor context `brctx` is therefore outside the induction-hypothesis context. The generated eliminator uses the interleaved order `n, IHn, m, IHm` in its constructor method. [PCUICFixShape.v](theories/GuardCondition/StructuralGuard/PCUICFixShape.v)

StructuralGuard could instead generate the obligation in the eliminator's order.

```coq
forall (n : tree) (IHn : P n) (m : tree) (IHm : P m), P (node n m)
```

The order is a choice in the obligation generator. The typing rule in §2.2 checks the supplied method against the supplied type. With interleaving, each induction hypothesis must still come after the binders its type depends on. The generator would reindex the branch and its types, and the model would supply the constructor arguments and recursive results in the same order. The proof uses the resulting typed method in the same way. [PCUICFixObligation.v](../pcuic/theories/PCUICFixObligation.v) · [ModelFixType.v](theories/GuardCondition/StructuralGuard/ModelFixType.v)

## 2.2. Require the method to type-check in the outer context

Each transformed branch gives rise to a `fix_obligation`. Its four fields record the branch's local context, transformed term, expected result type and sort.

```coq
Record fix_obligation := mk_fix_obligation
  { ob_ctx : context; ob_term : term; ob_type : term; ob_sort : Sort.t }.

Definition ob_lambda (ob : fix_obligation) : term :=
  it_mkLambda_or_LetIn ob.(ob_ctx) ob.(ob_type) ob.(ob_sort) ob.(ob_term).

Definition ob_pi (ob : fix_obligation) : term :=
  it_mkProd_or_LetIn ob.(ob_ctx) ob.(ob_sort) ob.(ob_type).
```

- `ob_lambda` wraps the transformed branch in lambdas and lets for its local binders. The result is a term in the outer context `Γ`.
- `ob_pi` wraps the expected result type in the corresponding products and lets. It is the type the closed-over method should have in `Γ`.

The `type_Fix` rule requires the original bodies to type-check in the context extended with the recursive names. It also includes this premise for the obligations.

```coq
All (on_obligation (typing Σ) Γ) (guard_obligations Σ mfix) ->
```

This requires a separate derivation for each obligation in `Γ` itself. The following definition spells out the judgments.

```coq
Definition on_obligation (P : context -> term -> term -> Type) Γ (ob : fix_obligation) :=
  P Γ (ob_lambda ob) (ob_pi ob) × P Γ (ob_pi ob) (tSort (ob_pi_sort ob)).
```

With `P := typing Σ`, the first judgment types the method at `ob_pi`. The second types `ob_pi` itself at its declared sort. Both derivations become available to the model soundness induction. [PCUICFixObligation.v](../pcuic/theories/PCUICFixObligation.v) · [PCUICTyping.v](../pcuic/theories/PCUICTyping.v)

There are two distinct inductions here. The induction **on the typing derivation** gives semantic membership of the method at `ob_pi` in any valid assignment for `Γ`. The recursion **on smaller constructor inputs** constructs the value `r` to pass to that method. The method parameter `IHk` is where that smaller result goes. For addition, applying the typed method to the interpreted values of `m`, `k` and `r` gives the membership conclusion in the last block of §2.1.2.

Closing the successor branch from §2.1.2 over its local binders yields the following obligation in the outer context. It records that the transformed branch returns a natural number for every choice of arguments and every supplied predecessor result.

```coq
  Γ ⊢ (fun (m k IHk : nat) => S IHk)
      : (forall (m k IHk : nat), nat)
```

## 2.3. Use the typed method to construct the recursive values

At this point the model has an assignment `γ` satisfying `Γ`. The lemma `fix_prems_obligations` reads the semantic consequence of the first typing judgment. For each obligation, it gives the following membership under that assignment.

```coq
interp g v γ (ob_lambda ob) ∈ interp g v γ (ob_pi ob)
```

1. **Get the method value.** The model interprets `ob_lambda ob` in the assignment it already has for `Γ`. The recursive names of the block are outside that context.
2. **Compute a constructor step.** Decode the constructor arguments and obtain the induction hypothesis values from smaller inputs. Instantiate the method with those values to obtain the branch result at the interpreted motive. In the addition example, the successor method computes `S IHk` once the value `IHk` on the predecessor is available.
3. **Prove the original equations.** The proof uses the semantic meaning of the recursive-call replacement to relate the method result back to the original branch. It also uses the sorting judgment for the obligation type. These constructor equations give the typed solution, and the dependence on smaller inputs forces uniqueness.

Typing alone permits methods that ignore the predecessor result. For example, a successor method that always returns `0` would have the same type as the method above. It would fail the body equation for `add`. StructuralGuard gets the connection from `abstract`, which builds the obligation from the actual branch. The semantic proof `node_eq` uses the replacement property of that construction. It proves that the replaced calls give equal values in the two assignments and transfers the equality through the enclosing branch. For `add`, the candidate graph gives `r` at `(k, m)`, and the rewritten assignment binds `IHk` to that same `r`, so both branches compute the successor of `r`. [ModelFixType.v](theories/GuardCondition/StructuralGuard/ModelFixType.v)

The important input to step 2 is a **typing derivation for the transformed branch in the outer context**. ElimGuard has a method application directly in each original branch and contributes an empty list of typing obligations. Section 3 describes the candidate value obtained from that shape. Section 4 explains what remains to connect it to the original annotated branch. [ModelFixSol.v](theories/GuardCondition/StructuralGuard/ModelFixSol.v) · [ModelFixType.v](theories/GuardCondition/StructuralGuard/ModelFixType.v) · [ModelSound.v](../setmodel/theories/ModelSound.v)

# 3. How the ElimGuard proof builds a candidate solution

The generic interpreter defines the meaning of `tFix` through `fix_val`. The ElimGuard proof uses a separate construction to **exhibit the list of values** that `fix_val` is meant to select from. It builds those values by recursion on the interpreted inductive data, then must show that they solve the equations for the original PCUIC bodies.

## 3.1. Why guard acceptance gives a recursion on constructor data

ElimGuard compares the block with the generated eliminator for its inductive declaration after removing annotations and ignoring binder names. The comparison establishes the following layout.

1. The function takes the uniform parameters, motives and methods. A *motive* specifies the result type at each input. A *method* computes the result for a particular constructor.
2. The function takes the non-uniform parameters, indices and structural argument, then matches directly on the structural argument.
3. Each branch passes the constructor arguments and induction hypotheses to its method. The recursive calls that compute those hypotheses keep the uniform parameters, motives and methods fixed.

To see this layout on addition, specialize the natural-number eliminator with the following motive and methods. Here the result at each structural input is a function awaiting the second argument `m`.

```coq
Definition P (_ : nat) := nat -> nat.
Definition method_O (m : nat) := m.
Definition method_S (k : nat) (IHk : P k) (m : nat) := S (IHk m).
```

The eliminator's successor method receives `k` and `IHk`, the result of recursion on `k`. This illustrates the eliminator layout that ElimGuard recognizes. The original body that `fix_bods` evaluates retains its annotations. ElimGuard checks the result sorts and compares the annotated parts that the model interprets with the generated block. [PCUICFixElimGuard.v](theories/GuardCondition/ElimGuard/PCUICFixElimGuard.v) · [PCUICAnnotationSkeleton.v](../pcuic/theories/Syntax/PCUICAnnotationSkeleton.v)

## 3.2. How the graph computes the candidate

The auxiliary definition `interp_eliminator` uses `rval`, the model's well-founded graph construction. With the graph's parameters fixed, its type is `eliminator_input -> ZFSet`. The input record identifies the recursive call whose result the graph computes.

```coq
Record eliminator_input := {
  elim_component : nat;
  elim_parameters : list ZFSet;
  elim_indices : list ZFSet;
  elim_scrutinee : ZFSet
}.
```

Here `elim_component` selects a component of the mutual inductive block and `elim_parameters` holds the non-uniform parameters. The uniform parameters, motives and methods stay fixed across recursive calls.

On a constructor value, the graph performs the following steps.

1. Select the corresponding branch and decode the constructor arguments using the inductive model.
2. Keep the arguments the method receives directly. For each induction hypothesis, obtain the result on a smaller input from the graph. If the recursive argument takes its own arguments, build the hypothesis as a function over those arguments and evaluate any local lets without consuming an argument.
3. Apply the constructor's method to the decoded arguments and the induction hypotheses in branch order. For a propositional motive, the graph uses `∅` and the membership proof must still show that this value belongs to the interpreted proposition.

The value from this graph is the result at **one input**. Each entry of the candidate list in §1 is a **whole function value**. The assembly lemmas package the results over all arguments into those function values and use the same smaller-input recursion to establish uniqueness, given the branch equations and membership facts. [PCUICFixElimGuardSemantics.v](theories/GuardCondition/ElimGuard/PCUICFixElimGuardSemantics.v) · [PCUICFixElimGuardSemanticsCorrect.v](theories/GuardCondition/ElimGuard/PCUICFixElimGuardSemanticsCorrect.v)

## 3.3. Connecting the graph to the original bodies

The proof already has three pieces of evidence.

- **Branch shape.** The generator builds each method application directly in the fixpoint body. The proof reads the method position and the constructor argument or induction hypothesis at each slot from that application. Each recursive call names its component and forwards the shared parameters, motives and methods.
- **Constructor argument types.** The inductive model places each decoded argument in the interpretation of its declared constructor type.
- **Method domains.** Typing the fixpoint's declared type supplies the method's ordered binders and their types.

To show that the candidate satisfies the equations in §1, the proof must establish two facts.

1. The graph's constructor step agrees with the interpretation of the **original annotated branch**.
2. Its result belongs to the interpreted motive.

The immediate gap is at an ordinary argument of the method. The constructor decoder supplies membership at the declared constructor type. Applying the actual method requires membership at the method's corresponding domain. Section 4 explains why comparing these types is difficult.

The exported `GuardModelSpecification` instance uses the annotation agreement lemma described in §6 for these facts. Sections 4 and 5 explain why establishing that agreement is difficult. [PCUICFixElimGuardSemanticsCorrect.v](theories/GuardCondition/ElimGuard/PCUICFixElimGuardSemanticsCorrect.v)

# 4. The missing lemma

## 4.1. Ordinary constructor arguments must fit the actual method

At a constructor step, let `x` be the set value read from an ordinary constructor argument. The inductive model places it in the interpretation of the constructor's field type. To apply the actual method, the graph needs the same value in the method's corresponding domain. That domain is read after the preceding arguments and induction hypotheses have been assigned.

```text
Available     x ∈ ⟦field_type⟧(Efield)
Needed        x ∈ ⟦method_domain⟧(Emethod)

Syntactic evidence
  field_type, relocated to the method telescope,
  and method_domain have the same retained syntax.

Sufficient semantic bridge
  ⟦field_type⟧(Efield) ≡ ⟦method_domain⟧(Emethod)
```

Here `Efield` assigns values to the constructor telescope (the ordered list of binders, each of which can depend on earlier ones). `Emethod` also assigns values to the induction hypotheses inserted among the method arguments. PCUIC typing gives a derivation for each annotated type separately. To transfer membership of `x`, one must relate the two interpretations under these different assignments. A PCUIC `tProd` stores its codomain sort. The model consults that sort to decide whether to use the proof product or the set of function graphs. For informative products, separate sorting evidence can justify the universe bound used on each side. The proof first needs agreement on propositionality. `interp_sorted_product_compared` already packages the semantic comparison once codomain sort agreement and the component comparisons are available. [PCUICFixElimGuardSemanticsCorrect.v](theories/GuardCondition/ElimGuard/PCUICFixElimGuardSemanticsCorrect.v) · [ModelInterp.v](../setmodel/theories/ModelInterp.v)

## 4.2. The difficult case is a dependent application in the codomain

Take a product of the form `forall x : A, F a` in the field type and the corresponding annotated product in the actual method domain. Each application of `F` records a product type for its head. Write these caches as `forall y : D, B y` and `forall y : D', B' y`. In each PCUIC application, the typing derivation types the head at its cached product and the argument at the cached domain. Substituting that argument in the cached codomain gives the type of the application. Here the application itself occurs as a type, so the proof also has sorting evidence for it on each side.

```text
Left                         Right
F : ∀ y : D, B y             F' : ∀ y : D', B' y
a : D                        a' : D'

⟦B⟧(Efield, ⟦a⟧) = ⟦Sort s⟧
⟦B'⟧(Emethod, ⟦a'⟧) = ⟦Sort s'⟧

Needed for the surrounding products
  is_propositional s = is_propositional s'
```

Agreement of head and argument values gives a comparison of the application outputs. The output value alone does not determine its sort. For example, the empty set belongs to both an interpreted proof universe and an informative universe. A shared variable declaration can supply a typed conversion path from the variable's declared type to each cached product. The missing operation is reading corresponding codomains from those paths and substituting the paired arguments. [ModelSound.v](../setmodel/theories/ModelSound.v) · [PCUICAnnotatedTypingUnique.v](../pcuic/theories/PCUICAnnotatedTypingUnique.v)

A direct `cumul_Prod` step already gives a typed comparison of the open codomains. A general conversion path between products may pass through a constant, let, beta redex, or another type expression. Inversion supplies the typing of each product's components separately. The existing lemma that compares them across the full path is `property1_product_injective`, which requires `Property1 Σ`. `spine_step` uses that lemma and then substitutes the argument. The current model contract supplies no such product-injectivity result. [PCUICNormalInjectivity.v](../pcuic/theories/Conversion/PCUICNormalInjectivity.v) · [PCUICQuotReductRetyping.v](../pcuic/theories/Conversion/PCUICQuotReductRetyping.v)

## 4.3. Why the actual branch typing does not close this step

The actual branch already types the constructor variable at the method application's cached domain. `elim_spine_ordinary_argument_path` recovers the conversion from its branch declaration type to that cache. The branch context has the following form.

```text
Γ, fix_context mfix, leading_binders, constructor_binders
```

The inductive interpretation supplies a satisfying assignment for the constructor telescope itself. The actual conversion proof is under the full context above. The conversion case of model soundness gives `Pcm`: for every assignment satisfying the context, the left endpoint belongs to the interpreted comparison type and both endpoints have equal interpretations. To use it here, the assignment must give each recursive variable a value in its full declared function type. Those values are exactly what the graph construction is trying to build. The current induction gives recursive results on smaller inputs only.

An annotation with no recursive references gives a fact about the endpoint term. The conversion derivation may pass through intermediate terms using the recursive context. For example, even with both endpoint types equal to `nat`, a typed path may go through `(fun _ : nat -> nat => nat) f`. Lowering both endpoints leaves a separate conversion-strengthening problem. Substituting the original fixpoint for `f` also leaves a soundness problem if that fixpoint occurs in an intermediate derivation. [PCUICFixElimGuardSemanticsCorrect.v](theories/GuardCondition/ElimGuard/PCUICFixElimGuardSemanticsCorrect.v) · [ModelCase.v](../setmodel/theories/ModelCase.v) · [ModelSound.v](../setmodel/theories/ModelSound.v)

# 5. Examples and attempted routes

## 5.1. The ordinary argument of the successor method

In the eliminator used to express addition in §3.1, the successor branch is schematically `method_S k IHk`. The inductive model decodes the successor into a value `k` in the interpretation of `nat`. The method's first domain is also `nat`, so this comparison can use the shared inductive declaration directly. The second slot holds `IHk`, the result on the predecessor. It must inhabit `P k`, which is `nat -> nat` for this specialization.

This example is why the graph itself is straightforward. The general proof must handle the full range of legal constructor field types in the same ordinary slot.

## 5.2. A constructor field whose type applies a dependent function

Rocq checks the following declarations and explicitly written eliminator.

```coq
Definition parameter_family (A : Type) (p : A * bool) : Type :=
  if snd p then Prop else nat.

Inductive example_block
    (A : Type) (F : forall p : A * bool, parameter_family A p) : Type :=
| example_ctor : (forall x : A, F (x, true)) -> example_block A F.

Definition example_eliminator :
  forall (A : Type) (F : forall p : A * bool, parameter_family A p)
    (P : example_block A F -> Type),
    (forall f : (forall x : A, F (x, true)), P (example_ctor A F f)) ->
    forall value : example_block A F, P value :=
  fix eliminate A F P method value {struct value} :=
    match value as y return P y with
    | example_ctor _ _ f => method f
    end.
```

The ordinary argument has type `forall x : A, F (x, true)`. The application `F (x, true)` is a proposition. The same function applied to `(x, false)` yields a natural number. The cached product of `F` can therefore have a sort at the selected input even though the family does not present sorts at every input. An arbitrary `A` also provides no decision procedure for equality with `x`. This example illustrates the typed shape of the problem. Rocq checked the example as a Gallina definition. Acceptance by the separate PCUIC ElimGuard function `check_fix` was not tested.

One verified comparison recovers a fiber from equal inhabited products when equality with the selected input is decidable. For the sort flag alone, it is enough to find a decidable region containing the input where a separating value is valid. The boolean tag defines such a region in this example. The general typing rule supplies neither a point decision procedure nor such a region. A related checked special case handles `forall x : A, F x` when the cached family ignores the surrounding copy of `x` and the application spans the entire domain.

## 5.3. Why plain set equality does not give a general solution

Equality of interpreted products is equality of their sets of sections. A section is a function choosing an element of the specified output set at every input. A common section allows recovery of the input domain and evaluation of that section. It does not expose every possible output at the selected input.

This matters even for inhabited products. The following construction was checked in Rocq using the constructive set interface. Let `Dec(A,a)` say that equality with `a` is decidable at every point of `A`. Take two distinguishable set values `0` and `1`. Define two families over `A`.

```text
B(x)  allows 0 everywhere and allows 1 when x = a.
B'(x) allows 0 everywhere and allows 1 when x = a and Dec(A,a).
```

Every section of `B'` is a section of `B`. Conversely, if a section of `B` ever returns `1`, it returns `1` at `a`. Testing whether its output is `1` now decides equality to `a` on all of `A`. Thus every section of `B` is also a section of `B'`. Both products contain the constant zero graph. Equating the fibers at `a` transfers membership of `1` and gives `Dec(A,a)`. Making that conclusion a generic inhabited-product lemma would imply excluded middle by considering `{∅ | P}` and `{∅}` for arbitrary `P : SProp`.

A second Rocq check establishes a narrower obstruction specific to recovering the sort flag from set equality alone. Write `P₀ = 𝒫 {∅}` for the proof universe, `U` for a set universe containing it, and `D = Dec(A,a)`.

```text
C(x)  = P₀ ∪ { y ∈ U | x = a }
C'(x) = { y ∈ C(x) | (y ∉ P₀) → D }
```

The products of `C` and `C'` have the same sections. To see the key step, fix a section `h` of `C` and suppose one of its values lies outside `P₀`. By definition of `C`, that input equals `a`, so `h(a) ∉ P₀`. At any input `x`, membership of `h(x)` in `C(x)` gives two cases: either `h(x) ∈ P₀`, which implies `x ≠ a` because `h(a) ∉ P₀`, or `x = a`. Thus this particular section witnesses `D`, the extra condition imposed by `C'` on values outside `P₀`. Both products have the constant empty-set section. Under `¬D`, the two fibers at `a` are exactly `U` and `P₀`. For the second equality, membership in `C'(a)` gives double-negated membership in `P₀`. Membership in `P₀` is stable because every member of such a set must be empty. A generic principle recovering the flag from these semantic premises would imply double-negated point decidability and hence double-negated excluded middle for all `SProp` propositions, by taking `A = 𝒫 {∅}` and `a = {∅}`.

Both implications were checked in scratch Rocq files. Their premises concern arbitrary set families. The open question for ElimGuard is what the extra typed relationship supplies when both families come from PCUIC caches for applications whose heads refer to the same PCUIC declaration. [SetTheory.v](../setmodel/theories/SetTheory.v) · [ModelSets.v](../setmodel/theories/ModelSets.v)

# 6. The ElimGuard instance

The exported instance `ElimGuardSemanticModel.elim_guard_semantic_model` gives a unique semantic solution for a block accepted by ElimGuard. For informative motives, the graph uses the selected constructor's method and agrees with the original annotated body. For proof-valued motives, constructor induction gives membership of the empty proof value at each valid input. The result type at each such input is a subset of `oneS`, so those memberships also give uniqueness.

The proof establishes method membership directly in the model. The interpreted type of the parent fixpoint supplies the method's function type. The proof checks that the constructor arguments and recursive results fit that type's interleaved telescope and that applying the method returns a value in the parent motive. It also proves agreement with the original annotated branch. Both arguments use `accepted_eliminator_sort_agreement` to relate the annotations read by the model.

The graph now uses the original constructor declaration to compute each child input. It applies the recursive constructor argument to a tuple fitting that argument's local telescope and reads the resulting parameters, indices and scrutinee. Rocq checks that this input belongs to the inductive carrier and comes from a field of the selected constructor. The graph uses these coordinates to rebuild the whole application tuple with the parent's uniform parameters, motives and methods. [PCUICFixElimGuardSemanticsCorrect.v](theories/GuardCondition/ElimGuard/PCUICFixElimGuardSemanticsCorrect.v)

In a mutual block, the fixed arguments already fit the parent component's telescope. ElimGuard compares the shared telescope after removing annotations. This gives the order and retained syntax of the binders. The proof uses annotation agreement to show that the rebuilt tuple fits the child component's actual domains. The tuple reconstruction proves that decoding the child recovers the same fixed prefix and raw field input. That supplies the decrease evidence for constructor induction.

`Print Assumptions` on the exported instance lists `accepted_eliminator_sort_agreement` as its sole ElimGuard-specific admission alongside the model's set-theoretic parameters and Rocq's primitive assumptions. [PCUICFixElimGuardSemanticsCorrect.v](theories/GuardCondition/ElimGuard/PCUICFixElimGuardSemanticsCorrect.v)

## 6.1. Proving annotation agreement

1. **Keep the goal at the actual ordinary argument slot.** Continue from the actual branch descriptor and the two typing derivations from §3.3, one for the constructor argument type and one for the corresponding method domain. Prove a typed comparison for the selected instantiated codomain. Agreement of arbitrary dependent products would be a substantially stronger result than this application needs.
2. **Preserve the head's typed conversion evidence.** The current semantic conversion invariant `Pcm` stores membership and equality of interpretations. Additional evidence must explain what a conversion does to a product presentation. It must handle non-product intermediates introduced by transitivity as well as a direct `cumul_Prod` step.
3. **Test any candidate on separate conversion cases.** Start with a declared head at an explicit product and a direct product conversion. Then test a let or constant alias and a beta redex on a path between products. A scratch check rules out proof irrelevance and function eta as outer conversion rules at a sort in a satisfying environment, including through transitivity and conversion of the comparison type. This helps at the root. When comparing the heads of applications, function eta can still occur at a function type, so the comparison has to account for pending arguments.
4. **Prove the annotation agreement lemma.** Use the typed comparison at each ordinary argument slot and establish the corresponding annotation constraints for recursive calls and method results. The existing constructor-step proof uses these facts to prove membership and branch agreement.

The checked obstruction concerns the proposed comparison of arbitrary dependent products. The comparison with `Property1` identifies a typed fact that could establish annotation agreement.
