# WP-M-b packet (run 1): `red1a` under a mixed, reducing substitution

Branch `lv-Mb` (from `lazy-value` `63827c004`, lv-V2 `6d31104ea` merged).
File `lazy/theories/Red1aSubst.v`, which sits after `ValueRep.v` in
`_RocqProject.in`. `make lazy` is green. There is no Admitted and no new
Axiom.

## Statements (verbatim)

```coq
Fixpoint msubst (ss ts : list term) (k : nat) (u : term) : term.
  (* ss at erased occurrences (and inside tEvar/tPrim), ts at the
     annotations: tLambda's codomain, tApp's A/B, tLetIn's body type,
     tProj's pars *)
Lemma msubst_same ss k t : msubst ss ss k t = subst ss k t.
Lemma trans_msubst ss ts k t :
  trans (msubst ss ts k t) = Ast.subst (map trans ss) k (trans t).

Fixpoint ra_ready (Σ : global_env_ext) (t : term) : Type.
Lemma typing_ra_ready {cf Σ} (wfΣ : wf Σ) Γ t T : typing Σ Γ t T -> ra_ready Σ t.

Lemma reds_a_msubst_gen Σ Γ ss ts
  (hred : forall Δ, All2 (fun s t => reds_a Σ (Γ ,,, Δ) (lift0 #|Δ| s) (lift0 #|Δ| t)) ss ts)
  t : ra_ready Σ t -> forall Δ,
  reds_a Σ (Γ ,,, Δ) (msubst ss ts #|Δ| t) (subst ts #|Δ| t).

(* run 2: V3's typed weakening (Red1aMeta.red1a_weaken at Γ' = []) *)
Definition red1a_weakening {cf} Σ : Type :=
  forall Γ Δ t u T, typing Σ Γ t T -> red1a Σ Γ t u ->
  red1a Σ (Γ ,,, Δ) (lift0 #|Δ| t) (lift0 #|Δ| u).
(* Section Closed: wfΣ : wf Σ, hInj : Property1 Σ, Ma : red1a_weakening Σ *)
Theorem reds_a_msubst Γ ss ts t :
  All (fun s => ∑ A, typing Σ Γ s A) ss -> All2 (reds_a Σ Γ) ss ts -> ra_ready Σ t ->
  reds_a Σ Γ (msubst ss ts 0 t) (subst0 ts t).
Theorem reds_a_msubst_typed Γ Γ' ss ts t T :
  All (fun s => ∑ A, typing Σ Γ s A) ss -> All2 (reds_a Σ Γ) ss ts -> typing Σ Γ' t T ->
  reds_a Σ Γ (msubst ss ts 0 t) (subst0 ts t).
Corollary reds_a_msubst1 Γ na sa A B sB r R a :
  typing Σ Γ r R -> reds_a Σ Γ r a -> typing Σ (Γ ,, vass na sa A) B (tSort sB) ->
  reds_a Σ Γ (msubst [r] [a] 0 B) (B {0 := a}).

Lemma reds_a_lambda_codomain {Σ Γ na sA sB A B b u} :
  reds_a Σ Γ (tLambda na sA sB A B b) u -> ∑ A' b', u = tLambda na sA sB A' B b'.
Lemma uniform_subst_not_witness Σ Γ na s s' r t :
  reds_a Σ Γ (subst0 [r] (tLambda na s s' (tRel 0) (tRel 1) (tRel 0)))
             (subst0 [t] (tLambda na s s' (tRel 0) (tRel 1) (tRel 0))) ->
  lift0 1 r = lift0 1 t.
```

The file also has these helpers: `reds_map` (a one-step congruence lifts
to `reds_a`), `reds_list`/`reds_list0` (a list reduced position by
position, with an invariant), `reds_onone2_list`, and `reds_mfix` (a
(co)fixpoint block: the bodies under the block context first, then the
types).

## Print Assumptions

- `trans_msubst`, `msubst_same`, `reds_a_msubst_gen`, `reds_a_msubst`,
  `uniform_subst_not_witness`: the primitive types `string`/`int`/`float`
  only.
- `typing_ra_ready`, `reds_a_msubst_typed`, `reds_a_msubst1`: the same,
  plus `guard_checking`.

## How it works

The induction is on `t`, generalised over the binder context `Δ`, with
`k = #|Δ|`.
- A node's erased children are reduced in an order that keeps each
  binder context fixed. The binder context depends on the reduced
  siblings (the domain, the case parameters, the block's types).
  - λ/Π: the body first, under the msubst'ed domain, then the domain.
  - let: the body, then the definition and the type.
  - case: the return clause and the branches, under the contexts of the
    msubst'ed parameters, then the parameters, the indices and the
    scrutinee.
  - fix/cofix: the bodies, then the types.
- The lengths of the case contexts come from `wf_predicate`/`wf_branch`
  (`case_predicate_context_length`, `case_branch_context_length`), via
  `ra_ready`.
- A variable at depth `k` is `lift0 k s →*a lift0 k t` in `Γ ,,, Δ`,
  which is the weakening hypothesis.

## Findings

1. **V3's cheap route (`typing_subst_congr` + retyping) cannot give the
   witness.**
   - `red1a` never touches an annotation; `reds_a_lambda_codomain` is
     the λ instance.
   - The witness of `inject_holds`/`closure_subst_holds` has its erasure
     fixed by the environment's witnesses `rs` (through `tdec`), and its
     annotations fixed by the held term `subst0 ts t`.
   - So it is `msubst rs ts 0 t`, not `subst0 rs t`.
   - Concrete case: `uniform_subst_not_witness`. Take `Ξ = [x : s]`,
     `t = λ (y : x). y`, `r = (λ z. z) nat →*a nat = a`. Then
     `subst0 [r] t = λ (y : r) : r. y` never reaches `λ (y : nat) : nat. y`.
   - (iii), the typing of `msubst`, is therefore needed: it is the
     witness's typing in `rep_t`.
2. **M-a must be the general weakening.** It must hold for any `Δ`, not
   only assumption-only ones: the induction goes under `vdef` binders
   and let-bearing case contexts. V3's `M_a` definition already has
   this form.
3. **A possible extra lemma for `closure_subst_holds`: substitutivity of
   `red1a`.** If `holds_clos` keeps a body witness `w →*a b`, the
   instance needs
   `red1a (Γ ,,, Δ) w b -> red1a Γ (subst0 ts w) (subst0 ts b)`
   (for assumption-only `Δ`). This is not in the M wave; check it
   when `holds_clos` is defined.

## Run 2

### Adaptation to V3's finding

V3 found that premise-free M-a is false: `lift` leaves `bcontext`
alone, and `ra_iota` has no closedness premise. So `red1a_weakening`
now has V3's typed form, `reds_a_weaken` threads typing along the chain
(`red1a_cumul` + `cumul_typing`), and `reds_a_msubst*` take
`All (∑ A, typing Σ Γ s A) ss`, plus `wf Σ` and `Property1 Σ`.
`reds_a_msubst_gen` was unchanged; it only uses the weakening hypothesis
at the variables.

### BLOCKER for (iii): the guard of a mixed (co)fixpoint block

Typing `msubst rs ts 0 t` needs `fix_guard`/`cofix_guard` for every block
in it. Erased positions carry `rs` and annotations carry `ts`. None of the
`GuardCheckerCorrect` fields reaches such a block:
- `guard_inst` and `guard_rename` substitute uniformly.
- `guard_red1` uses `red1_guard`, which is `red1a` rule for rule: erased
  positions only, and forward only (`rs →* ts`; we would need the
  expansion `ts → rs`).
- `guard_eq_term` compares annotations syntactically (`eq_App` etc.).
- `guard_context_cumulativity` changes only the context.
- δ through let-bound copies can split erased positions from
  annotations, but the copies stay let-variables, and `usubst` forbids
  substituting them away.

`wf_fixpoint` is not the problem: it is syntactic, and every substitution
of a typed block preserves it.

So (iii), and with it `rep_t`'s typed witness for `inject_holds` and
`closure_subst_holds`, is not derivable when a block's annotations
mention a substituted variable. That case is routine (e.g. `list A` on
`tApp` nodes in a local `fix`).

Options (a spec or axiom decision):
1. A `GuardCheckerCorrect` field saying the guard depends only on the
   erasure, or is stable under annotation-only changes. This changes
   `guard_checking_correct`.
2. Witnesses over the environment as a let-extension of the context
   (`guard_inst` gives the block). `holds` would then have to be stated
   over let-extended contexts.
3. Restrict the clauses (too weak).

## Remaining

- (iii), once the guard question is decided. For the guard-free part:
  - generalise `typing_subst_congr_all` to the mixed instantiation
    (conclusion `cumulSpec0 Δ Conv (minst σ σ' t) t.[σ'] A.[σ']`; the
    target context is extended with the LEFT domains, related to the
    right ones by `cumul_ctx`);
  - or use the cheaper route: OriginTyped's congruence lemmas
    (`*_sound`: a component replaced by a convertible one), which need
    only conversion, applied position by position from `subst0 ts t`, in
    the same order as `reds_a_msubst_gen`.
- `red1a` substitutivity: needed only if `holds_clos` keeps a body
  witness, and `holds_clos` is not defined on lv-V2 yet. The cleanest
  form is `red1a_inst` (typed source; `usubst Γ σ Δ`), which also gives
  M-a. It reuses `inst_iota_red`/`inst_unfold_fix`/
  `inst_case_predicate_context` (PCUICInstConv).
- Discharge `red1a_weakening` by V3's `red1a_weaken` once it lands.

## Remaining (from run 1)

- **(iii) The replacement typing lemma.** Copy `typing_subst_congr_all`
  (`pcuic/theories/Typing/PCUICSubstCongr.v:453-998`, by
  `typing_cumulSpec0_ind`).
  - Add a mixed instantiation `minst σ σ' t` (σ at erased positions, σ'
    at annotations).
  - Conclude `cumulSpec0 Δ Conv (minst σ σ' t) t.[σ'] A.[σ']`, with the
    annotations compared by reflexivity. The left side's typing then
    comes from `cumul_typing`.
  - Then: the list form along `conv_subslet` (as `typing_subst_congr_list`),
    and `msubst ss ts 0 t = minst (ss ⋅n ids) (ts ⋅n ids) t`.
  - Target statement:
    `typing Σ (Γ ,,, Ξ) t T -> subslet Σ Γ ts Ξ -> conv_subslet Γ ss ts Ξ ->
    typing Σ Γ (msubst ss ts 0 t) (subst0 ts T)`.
- Discharge `red1a_weakening` once M-a lands.
