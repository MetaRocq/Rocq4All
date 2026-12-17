# R286: virtual member of convSpec0, redexes at typed parameters, block identity, tagged join

Run 286 (2026-12-15/16), base 5790fd630, branch setmodel-m6.

## Landed (theories)

- `ModelVirtualMember.v`
  - `vt` contracts only full parameter spines (`n = m`). A partial spine
    stays the redex `(vlamp m []) a1..an`. `pok` and the false `hpart`
    are gone (b9978f7ff).
  - `vinst_bare` proves that the bare parameter is the graph of the
    virtual member. Its closedness hypothesis is semantic (closed domains
    interpret the same in every environment), not `forallb (closedn 0)`.
  - `vfld_sim` is the field-level simulation (bcc09d027).
  - `vmd` is rebuilt from ζ-expanded fields (`vctor`).
  - `vQTS`, `vQCT` and `vblock_id` give the block identity
    `QΦ[md] w X (fcode 0 l) ≡ QΦ[vmd kn p1 md] w X' (fcode 0 (setq p1 D l))`
    when `nth p1 l ≡ Fg`, the fields are `vsafe` and the indices avoid
    `p1` (5f7e617b4).
  - `hXF`/`hFb` (the virtP fibres) are now required only at full-length
    argument lists (0ed53271d).
- `ModelNestedGen.v`: the field hypothesis `hacc` of `QΦ_acc` is required
  only at guarded constructor environments
  `pushl bs (pushl pv junk)` with `Gp w pv` and `#|bs| = i`
  (`acc_guardP` in `ModelContainerInv.v`) (da6a0ea1d; tests 2f2babbe4).
- `ModelTupleField.v` (e5dc937c5):
  - the checker contracts β-redexes `(λx:T. b) (tRel r)` when `r` is a
    parameter whose type `T` is closed, block-free and
    instance-invariant (`bpar`, `ptyq`, `bpar_sound`);
  - fields are checked as `AFb`;
  - the parameter guard `vGp` = `qGp` ∧ the typed parameters are in
    their types (`vblock_hGp_in`, `vGp_v`, `vGp_wa`).
- `ModelNestJoin.v` (1f5e67322):
  - Section Join is generalized: the encodings are inverse and disjoint
    only on the occurrences the join produces (`DX`/`SY`), and `hJX`
    is domain-guarded.
  - New Section JoinTag: the tagged join
    `Jt X Y c = {x ∈ Y c | pfst c ≡ tag 0} ∪ {x ∈ X (psnd c) | c ≡ ⟨tag 1; psnd c⟩ ∧ DomC (psnd c)}`,
    with all join hypotheses discharged, and
    `nest_tag_acc : AccC n Ψ A B g → A ∈ 𝕍 n → Maps n Ψ → P ↦ μY. Ψ (Jt P Y)`,
    which is a container (AccC/Mono/Maps/small).

## Measurements [m]

| probe | result |
|---|---|
| `vblock_okb convSpec0` | true, 77.5 s (`design/r286/T0`) |
| `vmd kn 2 convSpec0` fields, before bpar | 4 of 650 fail (294, 376, 609, 610 = the `ctx_inst ((λΣ..) Σ)` redexes), 516 s (T1a) |
| the same fields, with bpar | `(650, [])` (all accepted), 520 s (T1b) |
| the same fields, vmd rebuilt with `vctor` | `(650, [])`, 710 s under load (T1c) |
| full `vblock_okb (vmd kn 2 convSpec0)` | **true**, 733 s under load (T1d) |

## Why the redex needs the parameter guard

`app (lam D h) a = {z ∈ h a | a ∈ D}`. Under the ∀γ field checker the
redex's value is `sep L_X (a ∈ D)`. Its AccR reconstruction needs a case
split on `a ∈ D`, and the model has no excluded middle (`ChoiceOp` only).
So the field hypothesis is restricted to typed parameter environments
(`Gp`). There `a ∈ D` holds and the redex contracts (`bpar`).

## Not landed (exact next steps)

1. **QNT ⊂ block_lfp.** This is the converse of `QB_closed`: from
   `x ∈ QΦ w (XR w R) (fcode j a)` derive `blockΨ R w j a x`, using
   `QTS` → `tsat` (the converse of `QTS_out`), `cind_eqQ` and `in_ind_sem_v`.
   With `mu_least` at `C := XR w R` this gives `block_lfp w ≡ QNT w`
   on `G`.
2. **Fibre transport.** Take `D := Fg` (so `setq` is the identity on the
   fibre) and `Θt F Y := QΦ[vmd] w (Jt F Y)` with
   `DomC e := ∃l, e ≡ enc l ∧ l ∈ Ds`. Then
   `μ(Θt F)(fcode 0 l) ≡ QNT[md](fcode 0 l)` when `nth p1 l ≡ lamN Ds (F∘enc)`,
   proved by two `mu_least` with `vblock_id`:
   - `hX` is from the fibre family;
   - `hXF` is `appN (lamN Ds f) l ≡ {z ∈ f l | DomC (enc l)}` at full length;
   - `hFb` is from `TSp` and `lvl s0 ≤ lvl famsL`.
   Lists of the wrong length give ∅ on both sides (`enc_inj_any`).
3. **AccC of `QΦ[vmd]`.** Export from Section NB (ModelTupleField) a
   `vblock_acc : vblock_okbT … = true → G w → AccC (nc w) (QΦ w) …` with
   Maps. Its checker premise `vblock_okb (vmd kn 2 convSpec0) = true` is measured (T1d).
4. **Registration.** Build `ccompG` for `g_ind convSpec0` at
   `mkfamN 2 famDs enc`: the value from (1)+(2), AccR from
   `nest_tag_acc` + `AccR_ext`, a decidable split on `#|idx|`.
   Then a `cont_ok` alternative in `reg_okb`/`reg_all` and `cs_envx`.
   Target `env_chk φ tyenv = (true,true,_)`. Expected cost: about the
   vmd check (about 520 s, more than the ~120 s target), so it needs
   reducing (cache the per-field verdicts shared with convSpec0).
5. **T2.** The env_model instance.

## End-of-run verification (2026-12-16) [m]

- make -j8 0, -q real-all 0, make tests 0.
- Coverage: no setmodel entries other than transient probe copies (`tests-long/R286T1c/T1d.v`, removed by probe.sh).
- PA10 identical, PANI identical, Root 1878 lines identical.
- coredep 18/0, mutualdep 54/0, pipelinedep 0 (`design/r286/verify-final.txt`).
- Perf over 3 interleaved rounds (`design/r286/perf-times.txt`): total 158.0 s base vs 139.1 s new. Base ran under a heavier
  background load, so this gap is noise. ModelVirtualMember grew +15.6% (7.7 to 8.9 s) because of the new proofs
  (vfld_sim, VBlock); every other file is within noise.
- Statement changes: `design/r286/stmts-T1.txt`.
- Long tests not run.
