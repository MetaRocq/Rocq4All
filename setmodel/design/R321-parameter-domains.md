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

## Outcome (run 323)

Stage B, partially done (all behaviour-preserving; no gate accepts anything new, all test facts unchanged,
`pb1tree_Σ`/`pb2tree_Σ`/`wbtree_Σ` still `direct = false`).

1. **Flagged views (done, `170af6917`).** `domq rq dp k A` = `wfm dp A`, or (when `rq`) `A` mentions only the
   binders below `dp` and the `p1` parameters before the family slot (checked by renaming with `qunren`/`qren`,
   `PCUICSigmaCalculus.rename`). `pviewR rq`, `qviewD rq dp k`, `qviewR rq k`; `pviewF := pviewR false`,
   `qviewF k := qviewD false (k - nq) k`, so the gate (`kind_okF`, `famc_okgb`, `cflag`) is unchanged.
   `interp_domq`: a flagged domain reads only the binders and the q1 range of the environment.
   `qviewF` now takes `p1` (call sites in ModelNestedAuto/ModelContAuto adjusted).
2. **Fibered `ContInvF` (done, `7fae1af91`).** Deviation from §3: instead of a q-indexed `Θ`, the section
   takes a fibre predicate `Qf w q` on prefixes (`hQf_inv`, `hQf_wa`); `hPokF`, `hag_in`, `hag_out` are
   only required on the fibre; `NFF` records the Nest membership under `Qf`; `fib_lfp_NestF`/`fib_lfp_ccF`
   take `Qf w (firstn p1 idx)`; `ccompG_famN` takes a prefix `pre` with `Qf` on `pre ++ idx` and
   produces `mk := fun F idx => mkfamN p1 (Ds w) pk F (pre ++ idx)` — exactly the `co_ccq` shape when
   `pre = q0`, `Qf w q := q ≡ q0`. The smallness guard `Qs` needs no hypothesis of its own: for a fixed `q0`
   it is folded into the guard set `H` (smallness of `q0` at `lvl w s0` is invariant under `vagree`/`wa`).
   The plain instantiation (`ccompG_fam_gen`, `fib_lfp_famF`, `fib_lfp_small_famF`) uses `Qf := TrueS`,
   `pre := []`, so `co_cc` is produced as before.
3. **Not done: the fibered `GenF` instantiation** (an operator for flagged containers whose field domains
   read q1, with bound `AU w q0`). What remains, in order:
   - in `GenF`, after `Q1 Q2`, add `Context (rq : bool) (q0 : list ZFSet)`; external positional calls
     (ModelContAuto.v `ccompG_fam_gen`/`fib_lfp_small_famF`/`ΘF_out`, ModelContOk.v, tests/ModelFamTests.v)
     get `false []` after `famQ1 famQ2`;
   - `FTF`/`FBF`/`FgF`: `pviewR rq`, `qviewR rq`, domain read in `γ` (equal to the closed reading when
     `rq = false`, by `interp_domq`); `FAF`/`FAFP`/`AU`: domain read in
     `pushl (repeat ∅ k) (scons ∅ (pushl q0 junk))`;
   - fibre guard in `ΦF` (`q1of idecl (psnd c) ≡ q0` when `rq`), so off-fibre codes are empty and `AU w q0`
     bounds every field on the fibre;
   - re-prove with `pviewR_inv rq`/`qviewD_inv rq` + `interp_domq` instead of `interp_closed`: `QAF_extD`,
     `FAF_ext`, `FAF_cl`, `TSF_acc`, `ΦF_acc`, `FTF_in/out`, `QTF_eqD`, `TSF_in/out`, `ΘF_in/out` (now
     only on the fibre, matching the relaxed `hag_in/out`), the `ValuationF` IR lemmas, `AU_small`;
   - `ccompG_fam_genq`: `ccompG_famN` with `Qf w q := q ≡ q0`, `pre := q0`, `H' w := H w ∧ q0 small`,
     then `co_ccq` for flagged containers (unused by any gate until stage C).
   Every lemma of `GenF` between `FTF` and `fib_lfp_famF` (~1100 lines) is touched; this did not fit the
   run's context budget and was not started (no partial patch).

## Outcome (run 324): stage B step 3 done

Commits `2e7aa9216` (sub-steps i-iv) and `8d7a9a182` (v), only `ModelContainerFam.v` (+452/-200 overall,
with the call sites), `ModelContAuto.v`, `tests/Inductive/ModelFamTests.v`. The gate instantiates
`rq := false`, `q0 := []`; nothing new is accepted, test facts unchanged.

* `GenF` has `Context (rq : bool) (q0 : list ZFSet)` after `Q1 Q2`. Gate predicates have `R` copies
  (`pdomR`, `kind_okR`, `ctel_okR`, `plainbR`, `cflagR`, `pref_okR`, `ctor_okR`, `body_okR rq`); the
  old `F` ones are unchanged; `body_okF_R : body_okF -> body_okR false` (the fixpoints are not
  convertible, hence `ctel_okR_false`/`pref_okR_false`). `hbodies`, `hPs` are stated with the `R`
  versions; `hfs` keeps `pviewF`/`qviewF` (bridged by `pviewR_none`/`qviewR_none`).
* `FTF/FBF/FgF/FAF` use `pviewR rq`/`qviewR rq`, the pview domain read in the environment.
  `ρqF mq := pushl (repeat ∅ mq) (scons ∅ (pushl q0 junk))`.
  Deviation: `q2of` of a code need not have length `nq` (`tsat` does not force lengths), so the q1 slots
  of `γF q1 q2` sit at `#|q2|`; hence `AU w` is a union over `mq <= nq` of `AU0 w mq` (bound read at
  `ρqF mq`), and `ΦF_acc` uses `ρqF #|q2of ..|` (`q2of_len`, `qag_γF`).
* q1-agreement: `qagF rb k ρ ρ' : SProp` (`rb = true ->` agreement on `[S k, S k + p1)`), threaded
  through `QAF_extD`, `FAF_ext`, `FAF_cl`, `TSF_acc`, `QTF_eqD`, `QTF_IRD`; `interp_domq` replaces
  `interp_closed` for domains. `qviewD_uniq` takes two flags.
* `ΦF` guard: `if rq then pfst c ≡ tag j ∧ q1of idecl (psnd c) ≡ q0 else pfst c ≡ tag j`
  (`guard_tag`, `guard_q1`, `guard_intro`); `acc_bodiesG` replaces `acc_bodies` in `ΦF_acc`.
  `QfF q := if rq then q ≡ q0 else TrueS`; `ΘF_out`, `fib_lfp_famF`, `fib_lfp_small_famF` take
  `QfF (firstn p1 idx)` (callers: `ttS`); `ccompG_fam_gen`/`ccomp_fam_gen` take `hpre` (callers:
  `fun _ _ => ttS`).
* Smallness of `q0`: `Context (hq0s : ∀ w, H w -> ∀ x, In x q0 -> x ∈ 𝕍 (nw w))` (callers at `[]`:
  `fun _ _ _ h => match h with end`); `AU_small` takes it, `AUD_smallq` packages it.
* `ccompG_fam_genq g ind j0 u v (hq0l : #|q0| = p1) heq : ccompG (GG w) (nw w) (g_ind ..)
  (fun F idx => mkfamN p1 (Ds w) pc F (q0 ++ idx))` (`QfF_q0`).

Stage C needs: instantiate `GenF` with `rq := true`, a fixed `q0` and `H' w := H w ∧ q0 small at
lvl s0` (discharging `hq0s`), with `GG` containing `#|q0| = p1`; prove `hbodies`/`hPs` for the `R`
gate at `true` (gate `famc_okgb` with flagged views); build `co_ccq` from `ccompG_fam_genq` in
`ModelContAuto.v`/`ModelNestedAuto.v`; then let the gate accept flagged containers and flip
`pb1tree_Σ`/`pb2tree_Σ`/`wbtree_Σ`. Timings: `design/r324/timings.txt` (ModelContainerFam +0.4 s,
~5%, from the added lemmas; ModelContAuto unchanged; long test 140.3/138.0 s); Print Assumptions
`design/r324/PA.out.txt` identical to run 323.

## Outcome (run 325): stage C not started (context budget); refined plan

No theory or test file changed; witnesses still `direct = false`.  Findings, to implement in order:

1. **`gclosed H` is too strong for `H' w := H w ∧ q0 small at lvl w s0`** (not closed under an
   arbitrary instance `u`).  In `ModelContainerFam.v`, `hH` is only used at `NFH_inv` (vagree) and
   `NFH_closed` (`proj2 hH _ w` at `wa w`).  Weaken the `ContInvF`/`GenF` context to
   "closed under `vagree` and `wa`" (callers pass the projection of `gclosed`); `H'` is then closed by
   `famc_hinv`/`famc_hwa`.
2. **`hfs` in `GenF`**: state it with `pviewR rq`/`qviewR rq = None` (its two uses, lines ~1985 and
   ~2103, pass `pviewR_none`; pass the hypothesis directly).  At `rq = false` it is `pviewF` by delta.
   The flagged gate's `skipK` then uses the `R true` views.
3. **Flagged gate** (`ModelContAuto.v`): `famc_okgb0R`/`pdomsbR` = `famc_okgb0`/`pdomsb` with
   `body_okR true`, `skipKR` (R views), `pdomR true`; require `ce_unifb c = false` so `co_cc` is vacuous
   (data `∅`, guard contradicts).  In `ModelContRedex.v` `reg_okb` becomes
   `if famc_okgb .. then .. else (flagged)` (flagged only evaluated on failure).
4. **`co_ccq`**: for each `q0`, decide `#|q0| =? p1` (else empty `ccompG` as in `ccompG_dec`), then
   `ccompG_fam_genq` with `rq := true`, `H' w := H w ∧ (∀ x ∈ q0, x ∈ 𝕍 (lvl w s0))`,
   `GG w := (H w ∧ leaf) ∧ #|q0| = p1 ∧ ∀ i, Box (nth i q0 ∅ ∈ 𝕍 ..)`, `hq0s` from `H'`.
5. **`co_small` is quantified over all `idx`** (used by the oracles `ce_ok_small`/`ce_oku_small` at
   arbitrary args) and is false for non-small `q1` unless the lfp is empty there.  Route: by
   `block_lfp_unfold_any` (ModelRecursive.v) every element of the fibre has
   `tsat (ptel mdecl) (firstn npars args)`, hence `firstn p1 idx` is small (famqb soundness, as in
   `famc_padF_small`); so `fib ≡ {x ϵ fib | q small}` and `comp_guard_small` (ModelContainerGen.v:775)
   reduces to `fib_lfp_small_famF` at `q0 := firstn p1 idx` under the guard.
6. **Use site**: consumers of `co_cc` are ModelContKind.v:179/190/204/327/342, ModelPairField.v:1146-1162,
   ModelNestedAuto.v:931-977 and `cfb_cc` (1217).  Plan: total accessors
   `cu_A co j uc w args := if ce_unifb c then cg_A (co_cc ..) else cg_A (co_ccq .. q0c)` with
   `q0c := map (interp g0 w (fun _ => ∅)) (firstn p1 args)` (γ-independent bound), `cu_B .. idx`
   (`skipn p1 idx` in the non-uniform branch), `cu_g`, `cu_compB/G`; replace the `co_cc` reads by them.
   Proofs: a pointwise `ccomp n C (fun F _ => mkfamN p1 Ds enc F idx0)` (constant `mk`, so `cc_acc`
   holds for all idx) fed to `ccomp_comp`; generalise `qacc_famP`/`qsmall_famP` (ModelNestedAuto.v ~415)
   to a `cc : ccomp n C mk` with `mk F idx' = mkfamN p Ds pk F (map interp (l1 ++ l2))` (Leibniz).
   `contb_atP`: replace `if ce_unifb c then cuseb .. else false` by
   `if (if ce_unifb c then true else q1okb l1) then cuseb .. else false`, `q1okb` = every `l1` term
   closed (`wfm 0`) and small by the section's sound oracle; `firstn p1 idx = q0c` via `interp_closed`
   (check whether it is Leibniz or `≡`; if `≡`, compute `idx` with the closed reading for the prefix).

## Outcome (run 326): stage C preparations P1–P3 done

Behaviour-preserving; no gate accepts anything new, witnesses still `direct = false`.

- **P1** (point 1), `00c928be8`: `gclosedA mdecl H` (ModelContainerFam.v, before `ContInvF`) =
  closure under `vagree` and under `subst_instance_valuation (abstract_ind_instance mdecl)`;
  `gclosedA_of : gclosed H -> gclosedA mdecl H`.  `ContInvF`/`GenF` take `hH : gclosedA mdecl H`;
  callers (ModelContAuto `fam_ccompG`/`fam_small`, tests ModelFamTests `al_cc`/`al_small_any`)
  pass `gclosedA_of`.
- **P2** (point 2), `e48d98fd0`: `GenF`'s `hfs` takes `pviewR rq`/`qviewR rq = None`; its two
  uses pass the hypotheses directly; callers at `rq := false` unchanged (delta).
- **P3** (point 4), `703c13c3f`, ModelContAuto.v (section `Hok`, after `fam_small`):
  `famc_guard_small` (a set all of whose elements force `P` is small if it is under `P`),
  `famc_tsat_app_l`, `famc_fib_prefix_small` (element of an lfp fibre ⇒ `npars ≤ #|args|` and
  `firstn p1 args` small, via `block_lfp_unfold_any` + `tagree_noocc`/`cont_hp` + `famqb_sound`),
  `famc_small_prefix w Pv j idx : H w -> ((∀ i, nth i (firstn p1 idx) ∅ ∈ 𝕍) -> fib .. ∈ 𝕍) -> fib .. ∈ 𝕍`,
  and `famc_gclosedA_q0 q0` (guard `H w ∧ Box (∀ x, In x q0 -> x ∈ 𝕍 (lvl w s0))` is `gclosedA`).

Next run (points 3, 5, and the use of P3): flagged gate (`famc_okgb0R`/`pdomsbR` with
`body_okR true`, `skipKR`, `pdomR true`, `ce_unifb c = false`); `co_ccq` via `ccompG_fam_genq`
with `rq := true`, `H := fun w => H w ∧ Box (..q0 small..)` (`famc_gclosedA_q0`); `co_small` by
`famc_small_prefix` whose premise is `fib_lfp_small_famF` at `rq := true`, `q0 := firstn p1 idx`
(`QfF` at `firstn p1 idx` is `≡`-reflexive, `hq0s` from the `Box` guard); then point 5 accessors.

Verification: `make -j8` rc 0 and `make -j8 tests` rc 0 at each commit; no Admitted/admit.
Timings (`OCAMLRUNPARAM=o=120`, base `447815273` vs after, interleaved, 3 runs, s):
ModelContainerFam.v 8.23/8.89/9.16 vs 8.95/9.15/9.08; ModelContAuto.v 6.08/6.04/6.04 vs
6.17/6.17/6.29 (+0.1 s, the five new lemmas).  `long-test-envmodel` rc 0, 131.4 s.
Print Assumptions skipped in this run (per brief).

## Outcome (run 327): stage C S1–S3 done, S4 not done

Behaviour-preserving; no test fact changed; witnesses still `direct = false`.

- **S1** `576fe95b2` (ModelContAuto.v, ModelContRedex.v).  Section `FamAuto` is generic in
  `(rq : bool) (hFP : famc_partsT rq)`; `famc_chain bo sk` is the 15-check chain, `famc_okgb0`
  (unchanged behaviour) and the flagged `famc_okgb0R := famc_chain (body_okR .. true) (skipKR true)`,
  `famc_okgbR := if famc_okgb0R then pdomsbR true else false`; `famc_parts : famc_okgb -> famc_partsT
  false`, `famc_partsR : famc_okgbR -> famc_partsT true`.  `fam_ccompG`/`fam_small`/`fam_ccomp` take
  `(e : rq = false)`.  New: `famHq q0 w := H w /\ Box (q0 small)`, `fam_ccompGq q0 (#|q0| = p1)`
  (from `ccompG_fam_genq` with `famc_gclosedA_q0`), `fam_smallq` (from `famc_small_prefix` +
  `fib_lfp_small_famF` at `q0 := firstn p1 idx`), env wrappers `fam_ccompGq_envg`/`fam_smallq_envg`.
  ModelContRedex: `reg_okbR` (requires `ce_unifb = false`, then `famc_okgbR`, then the doms check),
  `reg_partsR`, `reg_doms_agreeR`, `reg_contR : reg_okbR .. -> cont_ok G .. (mkCE ..)` (`co_cc` vacuous
  by `ccompG_dec`, `co_ccq` by `Nat.eq_dec #|q0| p1`).  Not called by `reg_okb`.
- **S2** `3edfe7716` (ModelNestedAuto.v, ModelContKind.v, ModelPairField.v).  `cq0 g w c args :=
  map (interp g w (fun _ => ∅)) (firstn p1 args)`; `cqok c w q0 idx := if ce_unifb c then True else
  #|q0| = p1 /\ (∀ i, Box (nth i q0 ∅ small)) /\ Box (firstn p1 idx ≡ q0)` (eqS, so the closed reading
  needs no Leibniz equality); accessors `cu_A/cu_B/cu_g/cu_compB/cu_compG` (branch on `ce_unifb`;
  non-uniform branch uses `co_ccq .. q0` at `skipn p1 idx`); `cu_cc .. (hG) (hq : cqok ..) : ccomp ..
  (fun F _ => mkfamN .. F idx)`.  `qacc_famP`/`qsmall_famP` take any `cc : ccomp n C mk` with a Leibniz
  `hmk`; `cfb_cc := cu_cc .. cfb_q cfb_qq`.  All `co_cc` reads at use sites are replaced.
- **S3** `ff7557e45` (ModelNestedAuto.v).  `contb_atP` ends with
  `if (if ce_unifb c then true else q1okb (firstn p1 args)) then cuseb .. else false`,
  `q1okb := forallb q1nb`; the use-site proof `cfb_qq` (non-uniform branch) uses only
  `q1nb_closed` (wfm 0, hence `q1okb_closed` by `interp_closed`) and `q1nb_any` (smallness).
  **`q1nb` is the constant `false` for now**: the natural oracle
  (`wfm 0 t && fsmall2b t`, sound by `fsmall2b_sound`) depends on the Block section variables
  `cs bf cdf` (via `ce_okub`, `bndb`, `constb`), which would change the signature of `contb_atP`
  and of every `cfb_*`/`cont_caseP` lemma called with explicit arguments from ModelContKind.v
  (`lpred`, `lk_ok`) and ModelPairField.v; those sections do not have `bf`/`cdf`/`hbf`/`hbsm` in scope.

Class supported by the new code (not yet reachable from the gate): a container block accepted by
the flagged registration `famc_okgbR` (product domains of family-slot fields may be type parameters
placed before the family slot, read through `pviewR true`/`qviewR true`), non-uniform
(`ce_unifb = false`), used at an instance whose first `p1` arguments are closed and accepted by `q1nb`.

Remaining (S4):
1. Real use-site oracle: make `q1nb` a section-dependent check (`wfm 0 t && fsmall2b t`), threading
   `cs bf cdf` (and `hbf hbsm hcf hcb` for `fsmall2b_sound`) to `contb_atP` and its lemma callers in
   ModelContKind.v/ModelPairField.v, or pass the oracle as an explicit argument with its two
   soundness facts as `ContFieldB` hypotheses (ContKind/PairField pass `fun _ => false`).  Without it
   the witnesses cannot flip even with the registration wired (B := nat is refused at the use site).
2. `reg_okb` (ModelContRedex.v): `if famc_okgb .. then (doms) else reg_okbR ..`; adapt `reg_find`,
   `reg_doms_agree`, `reg_parts`, line ~630 and `reg_cont` to branch (`reg_cont` vs `reg_contR`).
3. Flip `pb1tree_Σ`/`pb2tree_Σ` (`_direct_gate`, `pb1tree_Σ_reg_okb`, replace `pb1tree_Σ_not_reg`
   and `pb1tree_Σ_rejected_via_reg` by positive counterparts), `_axiom_free`/`_model` lemmas,
   `wbtree_Σ` per the `pviewR` side; PA in `design/r327/PA.out.txt`.

Timings (run 327, OCAMLRUNPARAM=o=120, shadow copy, 3 interleaved runs, seconds, base a414f9cbf vs after ff7557e45):
ModelContAuto 6.00/5.60/6.06 vs 6.54/5.93/6.68; ModelNestedAuto 6.61/6.58/6.65 vs 6.74/6.75/6.76;
ModelContKind 5.33/5.35/5.36 vs 5.38/5.90/5.74; ModelContRedex 5.80/5.88/5.83 vs 5.61/6.00/5.97;
ModelPairField 6.60/7.22/6.70 vs 6.66/7.30/6.72. long-test-envmodel: 138 s, 132 s (rc 0 both).

## Outcome (run 328): stage C S4 done (T1–T3); witnesses flipped

- **T1** `9451f85d7` (ModelNestedAuto.v, ModelContKind.v, ModelPairField.v, ModelTupleField.v,
  tests/Inductive/ModelContCompTests.v).  `q1nb t := if wfm (fun _ => true) 0 t then fsmall2b t
  else false` (Block section, depends on `cs bf cdf`); `q1nb_closed`, `q1nb_small` (`q1nb_any`
  removed); `cfb_q1_small` by `fsmall2b_sound .. (fun _ => ∅) .. (fun _ => empty_in_univ _)`.
  `bf cdf` are threaded to `contb_atP`/`contPb`/`blkb`/`cont_dataP`/`cont_caseP` and the `cfb_*`
  lemmas (`hbf hbsm hcf` where `fsmall2b_sound` is needed).  ModelContKind passes `nobf nocdf`
  (constant `None`, hypotheses by `discriminate`); ModelPairField/ModelTupleField pass their real
  `bf cdf hbf hbsm hcf`.  Test values unchanged.
- **T2** `dd598536d` (ModelContRedex.v, Instance/ModelNestedShapeC.v).  Old `reg_okb` renamed
  `reg_okbU`; `reg_okb := if famc_okgb .. then (doms check) else reg_okbR ..`; `reg_okb_wfm`
  (doms closedness, used at ModelNestedShapeC.v:404); `reg_doms_agreeU`, `reg_contU` (old proofs on
  `reg_okbU`); `reg_cont` dispatches on `famc_okgb` to `reg_contU` / `reg_contR`.  Public statement of
  `reg_cont` unchanged.  No test value changed (the witnesses still failed: see T3).
- **T3** `81b97e892` (ModelNestedAuto.v, tests/Legacy/GateGapWitnesses.v).  Diagnosis: `pb1` was
  never registered because `ce_unifb` read the fields with the unflagged views `pviewF`/`qviewF`,
  which reject a field whose domain is a parameter, so `unif_fieldb` returned `true` vacuously and
  `reg_okbR` (requires `ce_unifb = false`) refused.  Fix: `unif_fieldb` reads through
  `pviewR .. true` / `qviewR .. true`.  No proof unfolds `ce_unifb`/`unif_fieldb` (all proofs branch
  on its value), so this is a pure gate-precision change with no soundness obligation.
  Facts: `pb1tree_Σ_direct_gate`, `pb2tree_Σ_direct_gate`, `wbtree_Σ_direct_gate` are now `= true`,
  with `_axiom_free`/`_model` lemmas (pattern of `pctree_Σ_model`); old-gate facts kept.
  `pb1tree_Σ_reg_okb` is now `= true`; `pb1tree_Σ_not_reg` and `pb1tree_Σ_rejected_via_reg`
  (now false) are replaced by `pb1tree_Σ_reg : G.nested_reg_ok ..` and
  `pb1tree_Σ_direct_via_reg : G.D.direct_okb pb1tree_Σ = true` (via `G.mvp_env_okb_direct_okb`).
  `wbtree_Σ` flips as well.  Print Assumptions: `design/r328/PA.v.txt` (r320 list plus the new
  facts), output `design/r328/PA.out.txt`: no new axiom names (sorted line set identical to r320).

Class supported (now reachable from the gate): a container block accepted either by `famc_okgb`
(uniform reading, as before) or, failing that, by the flagged registration `famc_okgbR` (product
domains of family-slot fields may be type parameters placed before the family slot, read through
`pviewR true`/`qviewR true`), non-uniform (`ce_unifb = false`, computed with the flagged views),
used at an instance whose first `p1` arguments are closed (`wfm 0`) and accepted by `fsmall2b`
(`q1nb`).

Timings (run 328, OCAMLRUNPARAM=o=120, shadow copy, 3 interleaved runs, seconds, base e367baf92 vs
after 81b97e892): ModelNestedAuto 8.7/7.8/7.8 vs 8.2/7.8/7.0; ModelContRedex 5.7/6.5/6.5 vs
6.5/6.6/6.4; ModelContKind 6.3/6.4/6.1 vs 6.4/6.3/6.2; ModelPairField 7.9/7.8/8.0 vs 7.9/7.9/6.8;
ModelTupleField 6.8/8.1/6.8 vs 7.5/6.8/6.8; ModelNestedShapeC 8.4/8.3/7.2 vs 7.1/7.2/7.2.
long-test-envmodel (OCAMLRUNPARAM=o=120, wall time including make): 141 s, 142 s (rc 0 both), at the
upper end of the 131–141 s reference band (ceiling about 142 s).

Remaining: nothing of S4.  Possible follow-ups: a richer use-site oracle than `fsmall2b`
(e.g. parameters themselves at non-closed instances), and measuring whether the long-test
drift (141/142 s vs 138/132 s in run 327) is noise.
