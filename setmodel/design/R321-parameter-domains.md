# R321 — container fields whose product domain is another type parameter (D3)

Base `b99a1d580`, branch `setmodel-m6`.  Witnesses in `tests/Legacy/GateGapWitnesses.v`:
`pb1tree_Σ` (`pb1 (B A) := mk (f : B -> A)`), `pb2tree_Σ` (`B -> nat -> A`),
`wbtree_Σ` (`wb (B A) := wbl A | wbn (B -> wb B A)`), all used at `B := nat`.
Legend: [D] read from definitions, [C] computed (R316 tables).

**Judgement: NO-GO for this run.**  A sound route exists that leaves
`Core/ModelAccess.v` and every public statement untouched (§3), but it is a
rewrite of the container-registry interface (`cont_ok`) and all of its
clients, about 850-1000 lines over 8 files.  That is the size the brief sets
as its stop threshold.  No theory file was changed.

## 1. The refusing check, per witness [D]

All three containers have `p1 = 1` (`B` lies before the family slot `A`) and
`nq = 0`.  The family registration `famc_okgb` fails at `kind_okF` in
`Section GenF` (`theories/Inductive/ModelContainerFam.v`), so the container is
not registered and Tree's field `pb1 nat Tree` / `pb2 nat Tree` /
`wb nat Tree` is refused by `direct_okb` (R316 [C]).

* `pb1`: the field is `tProd _ (tRel 1) (tRel 1)` at level `k = 0`.  `tRel 1` is
  `B`.  `qviewF 0 t = qviewD 0 0 t` needs `wfm (fun _ => true) 0 (tRel 1)`.
  This is false, because R320 allows only the `k - nq = 0` earlier fields
  below the telescope.  `fview`, `rviewF` and `pviewF` do not apply,
  `free_t` is false and `cfb` is false.
* `pb2`: the same, at the outer layer of `qviewD`.
* `wb`: `wbn (f : tProd _ (tRel 1) (wb (tRel 2) (tRel 1)))`.  `pviewF 0 t` needs
  `wfm 0 (tRel 1)`, which is false.  `qviewD` does not apply either: its
  codomain is a recursive occurrence and not an `fview`.

Making these views accept a `q1` variable is easy.  The hard part is the
semantics behind them.

## 2. Why this is essential, and at which layer [D]

R316 placed the obstacle in `AC.AccC` / `mu_small_C`.  This run found that
the binding constraint is one layer higher, in the registry record that the
outer block consumes:

* `cont_ok.co_cc` (`ModelNestedAuto.v:126`) is a
  `ccompG Q n (g_ind ind u v) (mkfamN p1 Ds enc)`.  Its bound
  `cg_A : ZFSet` is **uniform over `idx`**, and `idx` contains `q1`
  (`cg_acc : Q -> forall idx, AccR n (fun F => C (mk F idx)) cg_A ..`).
* For `pb1`, the position set of `mk f` at `idx = [B]` is (a copy of) the set
  `B`.  `AccR` demands `B x ⊂ cg_A` and `cg_A ∈ 𝕍 n`, where `n = lvl s0` and
  `B : Type0 = s0`.  So `cg_A` would have to contain every set of `𝕍 n`, which
  is impossible.  **No uniform `ccompG` of `pb1` exists**, however
  `ModelAccess.v` is reorganised.
* Consequence: fibering `AccC` / `mu_small_C` (R316 D3) would not be enough
  either.  The registry interface itself must expose a bound that depends on
  `q1`, and every consumer must supply the instantiated `q1`.

At the use site the instantiation is concrete (`B := nat`, a closed and
`fs`-small term).  So a bound computed from the instantiated values
`q0 = map (interp g0 w (fun _ => ∅)) (firstn p1 args)` is
valuation-independent and small.  This is the brief's "cheaper route".  It
avoids `ModelAccess.v`, but not the registry.

## 3. Chosen design (for a later run), in three stages

**Stage A — registry interface, about 200 lines, mostly mechanical.**

* A computed flag `ce_unifb c` (no product domain of `c.(ce_md)` mentions a
  `q1` variable).  `centry` is unchanged.
* `co_cc` keeps its type, except that its guard becomes
  `G w /\ cleaf c w /\ ce_unifb c = true`.  Its data stay total (a
  non-uniform container gives `cg_A := ∅`, which is vacuous under the guard).
* New field `co_ccq : forall j u v q0, ccompG (G w /\ cleaf c w /\ #|q0| = p1 /\
  (forall i, nth i q0 ∅ ∈ 𝕍 n)) n (g_ind ..) (fun F idx' => mkfamN p1 Ds enc F (q0 ++ idx'))`.
  For uniform containers it follows from `co_cc` by a generic restriction
  lemma.
* Producers to update:
  - `reg_cont` (`ModelContRedex.v:578`, and `:614`);
  - the virtual registry (`ModelVirtualReg.v:517`);
  - `cont_ok_weak` and the transport at `ModelNestedAuto.v:144` and `:304`.
* Consumers of `co_cc`: `ModelContKind.v` (`lkA`/`lkB`/`lkg` and `:327`,
  `:342`), `ModelPairField.v:1146-1162` and `ModelNestedAuto.v:884-930`,
  `:1163`.  Each adds `ce_unifb c` to its lookup predicate (`lpred` etc.)
  and discharges the extra guard conjunct from it.

**Stage B — fibered family container, about 400 lines, high risk
(`ModelContainerFam.v`, `ModelContAuto.v`).**

* `Section ContInvF`: `Θ`, `AX`/`AY`, `BX`/`BY`, `gX`/`gY` take the
  prefix `q`.  `NwF w q Pv := AC.Nest (nw w) (Θ w q) (Fo Pv)` and `NFF` reads
  `q := firstn p1 args`.
  - `Nest_sub_lfpF` already works inside one fibre, so its proof stays.
  - `NFH_closed` moves between `NwF w (firstn p1 idx')` and
    `NwF w (firstn p1 idx)` by `transpS`, since `≡` transports.
  - `hAY` is required only under `Pok w q Pv`.
  - The old instantiation passes a `q`-constant `Θ`.
* `Section GenF`:
  - `ΦF` gets the guard `q1of idecl (psnd c) ≡ q0` inside `CFF`, next to
    `GqF`.  Off-fibre codes are then empty (`acc_guard`).
  - `FAF`/`QAF`/`QTF` read the domains in the local env glued to `q0`
    (variables `< k - nq` from ρ, `q2` and the family slot excluded, `q1`
    from `q0`).
  - `AU w q0` and `AUD w q0` follow.  `AU_small` holds for small `q0` (via
    `hPs` at a small env).
  - The views change `wfm (k - nq)` to "below `k - nq`, or in the `q1`
    range".  This applies to `qviewD` and to `pviewF` (for `wb`).
  - The proofs to redo are `QTF_eqD` (env agreement on the `q1` range as
    well), `FAF_ext`/`FAF_cl`/`cflag`, `TSF_acc`, `ΦF_acc`, and
    `fib_lfp_famF` plus a new `ccompG_famNq` at `mk_q0`.
* `ModelContAuto.v` / `ModelContRedex.v`: produce `co_ccq` from the fibered
  construction, and keep `co_cc` for `ce_unifb` containers.

**Stage C — use-site kind, about 200 lines (`ModelContKind.v` or a new
branch in `ModelNestedAuto.v`).**

* For a container with `ce_unifb c = false`, the lookup predicate demands
  that the `q1` arguments are closed (`wfm 0`) and `fs`-small.
* The bound is `cg_A (co_ccq .. q0)` with
  `q0 = map (interp g0 w ∅) (firstn p1 args)`.
* The access proof rewrites `idx = q0 ++ skipn p1 idx` by `interp_closed`.
* Other kinds keep refusing non-uniform containers.

**Soundness.**  It is unconditional by construction.  The new side conditions
are conjuncts of existing boolean checks: the lookup predicates and
`famc_okgb`.  `cont_ok` is internal, so no public statement changes.  The
added facts are `co_ccq` and the generic restriction lemma.

**Perf risk.**
* `ModelContainerFam.v` (9.5 s): two `ΦF`/`AU` variants.
* `ModelNestedAuto.v`: kind lookups get a longer predicate.
* `long-test-envmodel` is at about 138-141 s, against a ceiling of about
  129 s × 1.1.  It has essentially no headroom left for the extra predicate
  work in the kinds.

## 4. Why no-go now

* Size: Stages A+B+C come to about 800-1000 lines in 8 files
  (`ModelContainerFam`, `ModelContAuto`, `ModelContRedex`, `ModelVirtualReg`,
  `ModelNestedAuto`, `ModelContKind`, `ModelPairField`, plus tests).  This
  reaches the brief's ~800-line stop threshold.  It is the same kind of
  client-wide rewrite that the threshold targets, moved from `ModelAccess.v`
  to the registry.
* Stage B re-proves the most entangled lemmas of `GenF` (`TSF_acc`,
  `ΦF_acc`, `QTF_eqD`) for a second, fibered operator.
* None of the stages can be committed on its own as a witness flip.  Stage A
  alone is neutral; the flip needs A+B+C.  A partial wiring is forbidden by
  the stall rule.

Recommendation: if D3 is wanted, schedule it as its own run (or two: A+B,
then C) with the long-test budget renegotiated first.  `pb1`, `pb2` and `wb`
need the same mechanism: `wb` only adds the `pviewF` view change in Stage B.

## Outcome (run 321)

T1 only, no-go.  No theory or test file changed.  The witnesses stay
`direct = false` and their old-gate facts are unchanged.

## Outcome (run 322)

Stage A done (commit 63828a6dd), behaviour-preserving:

* `ModelContainerFam.v`: generic `ccompG_restr pre` (restrict a `ccompG`
  to the index suffix after a fixed prefix; same `cg_A`).
* `ModelNestedAuto.v`: computed flag `ce_unifb` (via `unif_fieldb` /
  `unif_dsb`): every `pviewF` domain is `wfm 0` and every `qviewF` layer
  domain is `wfm (k - nq)`, i.e. no q1 reference.  `co_cc` is now guarded by
  `G w /\ cleaf c w /\ ce_unifb c = true`.  A new field `co_ccq j u v q0` has
  guard `G w /\ cleaf c w /\ #|q0| = ce_p1 /\ forall i, Box (nth i q0 ∅ ∈ 𝕍 lvl)`
  and family `fun F idx' => mkfamN .. F (q0 ++ idx')`.  The smart constructor
  `mk_cont_ok` derives both fields from the old-guard `ccompG`, so producers
  (`reg_cont`, `vreg_cont`) only switched to it.  `contb_atP` also checks
  `ce_unifb c`.  On today's gate this is implied by `famc_okgb`, so no lookup
  changes.  `cfb_q` proves the new guard (lemma `cfb_unif`).
* Tests unchanged; long test 131.6 s (second run, design/r322/timings.txt).  `Print Assumptions` is identical
  to r320 (design/r322/PA.out.txt).

Stage B not started (context budget).  Findings for the next run:

* The views must not be relaxed in place.  `kind_okF` / `famc_okgb` use
  `pviewF` / `qviewD`, so relaxing them would make today's gate register new
  containers.  Parameterise the views by a flag `rq` ("q1 range allowed"),
  with the gate passing `false` until stage C.
* Fibering `ContInvF` (Θ/AX/AY/BX/BY/gX/gY taking `q`) needs a smallness
  predicate `Qs w q` guarding `hAX`/`hAY`/`hmaps`/`hacc`, with `Pok -> Qs`
  on `firstn p1`.  The current hypotheses are unconditional in `q`.
* The uniform `co_cc` must still come out of the fibered construction for
  `ce_unifb` containers, without a proof twin.  This needs either q-independent
  bounds (`AX w q ≡ AX w q'` when the kind has no q1 reference) or a separate
  uniform instantiation that passes a q-constant `Θ` (the brief's suggestion).
  The latter is cheaper: `ccompG_fam_gen` keeps its current instantiation and
  `co_ccq` for non-uniform containers comes from a new fibered instantiation.
  Only containers that stage C admits need the fibered one.
