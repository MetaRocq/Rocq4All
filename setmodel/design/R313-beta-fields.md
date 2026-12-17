# R313: containers whose field is a β-redex (E2)

## Problem (from R311)

`mrtree_Σ`: `mrbox (P : Type0) := mrx (n m : nat) (p : (fun _ _ : nat => P) n m)`,
`Tree := leaf | node (b : mrbox Tree)`.  The old gate accepts it (capture
mode), `direct_okb mrtree_Σ = false`: `mrbox` is not registered by
`cs_ofA (valtC φ) (Some φ)`, so `nested_okcb` rejects `Tree`.

## Diagnosis (probe, run 313)

At `p1 = 0`, `nq = 0`, `s0 = Type0` (family arity `famm = 0`), on the
three fields of `mrx` at levels 0, 1, 2:
- `n`, `m`: block-free (`free_t`), accepted by `kind_okF`.
- `p = (λ _ _. #4) #1 #0`: no field view matches (`fview`, `rviewF`,
  `pviewF`, `qviewF` are `None`, `free_t` is false since it mentions the
  family parameter), and the container-field kind `cfb = regkb` is false.
- But `regk0 kn mdecl 0 2 p = true`: `regk0 = bkb ∨ βb bkb ∨ ζb bkb`
  already contains the β-redex kind over the family-parameter kind
  (run 269, `ModelContRedex.v`, with its soundness `β_ok` / `kp_red`).
  It is only reachable UNDER a registered container (`regk1 = regk0 ∨
  lkb regk0`, then `regkb = lkb regk1 ∨ βb (lkb ..) ∨ ζb (lkb ..)`): the
  top level of `regkb` has no case for a redex whose body is the family
  parameter itself.

So no new normalizer is needed: the β-redex reading of fields exists
already, as a field kind, and its interpretation lemma is the kind's
`ko_ag` (the redex denotes its body at the arguments restricted by the
domain guard, `q_app_lam_eq` / `lamsI_apps`; the guard holds because the
arguments' values lie in their domains, `βF_eq`).  The old gate's
normalizers (`mvp_nbeta`, `mvp_nbeta2`, NestedMvpNorm/NestedMvpBetaChain)
are typing-level (stated on `typing`), so they do not give a set-level
equation and are not reused.

## Decision: where to normalize

Nowhere syntactically.  The field stays as written; the registration
kind gets one more alternative at its top level:

    regkb (Some φ) = okb (old regkb) (regk0 kn mdecl m)

i.e. `regk0` (plain `bkb`, `βb bkb`, `ζb bkb`) is accepted at top level
after every existing alternative failed (lazy `if`, so the cost on fields
accepted before is nil; on a field where everything fails it is one more
`fview`/`q_bview` pass).  A plain `bkb` field is already accepted by
`fview` in `kind_okF` earlier, so in effect the addition is the β and ζ
redexes over the family parameter.

## Supported class

A constructor field of a family container may additionally be, after
`strip_up`, a β-redex `(λ (x1:D1) .. (xn:Dn). b) a1 .. an` with
`n = #|args| > 0`, non-propositional binder/stack sorts, block-free
domains (`no_ind_occ`, `lams_ft`) and arguments (`free_t`), whose body
`b` (at level `k + n`) is a full application of the family parameter to
`m` block-free arguments (`bkb`, i.e. `fview` with arity `famm`), or a
let `let x := b in t` with `t` of that shape (`ζb bkb`).  Not covered:
redexes whose body is a product, a recursive occurrence or another
redex; partial applications (`#|args| <> n`).

## Bridging lemma

None new: the kind's `fkind_ok` record (`kp_ok rk0`, i.e.
`ok_ok`/`β_ok`/`ζ_ok` over `bk_ok`) gives the access data and the
equation `ko_ag : kF w Z γ k t ≡ interp (gV ..) w γ' t` for the redex
field itself.  The only proof change is `rk_pack` (one more `kp_or` with
`rk0`); `reg_okb`, `famc_okgb`, `GenF`, `cs_env` and the use side are
unchanged as statements.

## Lemmas changing

ModelContRedex.v: `regkb` (definition), `rk_pack` (its type and term).
No public statement changes.

## Outcome (run 313)

- T2 (fe6c14e01): `regkb` gets the top-level alternative `regk0`
  (tried last); `rk_pack` is `kp_or (kp_red (kp_lift rk1)) rk0`, using
  the existing kinds `rk0 = kp_red kp_base` (soundness `bk_ok`, `β_ok`,
  `ζ_ok`, `ok_ok`, unchanged).  No other theory file changes.
- T3: no code change.  The use side (`nested_okcb` / `vblock_okb`)
  accepts `Tree` once `mrbox` is registered;
  `env_model_wf_nestedc` and `env_model_wf_nestedc_guard` build unchanged.
- tests/Nested/GateGapWitnesses.v: `mrtree_Σ_direct_gate`,
  `mrtree_Σ_nested_env` now `= true`, `mrtree_Σ_head` last component
  `true`, registered list `[mrbox; nm_target; nmc_list]`; old-gate facts
  kept; new `mrtree_Σ_axiom_free`, `mrtree_Σ_retro`, `mrtree_Σ_model`
  (via `direct_model`, under `wf_ext` only).
- `make -j8` rc 0, `make -f Makefile.rocq -q real-all` rc 0,
  `make -j8 tests` rc 0 (every other test fact unchanged).
- `long-test-envmodel` (OCAMLRUNPARAM=o=120) rc 0: 126.02 s base,
  125.52 s after.
- Compile time of Mutual/ModelContRedex.v (s, interleaved base/after):
  4.40/4.34, 4.36/4.30, 4.27/4.38 (no change).
- Print Assumptions (design/r313/PA.out.txt, script PA.v.txt): the first
  1263 lines are byte-identical to design/r312/PA.out.txt; the
  `mrtree_Σ_direct_gate` block is identical to the `pftree_Σ_direct_gate`
  block and the `mrtree_Σ_model` block to the `pftree_Σ_model` block; no
  new axiom.
- Not covered: a redex whose body is not the family parameter itself
  (product, recursive occurrence, nested redex), in particular the
  `mrfbox` variant `Π n m. (λ _ _. P) n m` (a product over a redex).
