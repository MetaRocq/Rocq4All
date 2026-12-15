# Run 281: `lamify` in the container checker

Base f1c03362e (run 280 docs). Brief: add a `lamify` normaliser to the
container checker (T1), handle the residual fields (T2), add the semantic
identity and registration to reach typing 229/229 (T3), the env_model
instance (T4), and docs (T5).
**Result:** T1 landed. T2, T3 and T4 did NOT land. Typing is still 228/229.

## T1 (fe4226501): `lamify` (ModelDpi, ModelNestedAuto)

ModelDpi:
- `dstk` reads through `tUpA` (`dstk (tUpA _ _ f) stk = dstk f stk`), and
  `dstk_sound` covers the new case.
- `dpig` takes a normaliser `lam : term -> option term`. At a product domain,
  the argument is read with `lamv lam a`: either `unupa a` is already a λ, or
  `lam a` must give a λ.
- `dpig_sound` takes
  `hlam : forall γ a a', lam a = Some a' -> interp a ≡ interp a'`
  and transports the argument along `lamv_sound`.
- `dbodyk_guard_ab`: the `dguard` of a `dbodyk ab` success, given that `ab`
  is sound (`ab D a -> interp a ∈ interp D`).

ModelNestedAuto (Section Block):
- `largb`: the `dpig` guard with `blkapp selfb dfreeb` (selfb rather than
  blkb, which avoids a cycle through contb).
- `lam1`: one δ/β step of a transparent kn-free head constant, through
  `dstk` (and so through tUpA) and `dbodyk largb`.
- `lamw c t l`: iterates `lam1` along the section variable `cwalk`
  (structural, the same pattern as `dwalk`; no fuel) until `unupa t` is a λ.
- `lamify t := lam1 t >>= lamw … cwalk`.
- `lstrip m t`: `strip_lams`, with `lamify` tried only at a non-λ (the lazy
  failure path).
- `lstep t`: a new `nstep` alternative, tried last. When the container's
  family argument `nth p1 args` fails the syntactic `strip_lams #|ce_doms|`
  but `lstrip` succeeds, it is rewritten to `lams bs b`. `contb_atP` itself
  is unchanged, and so is ModelContKind, which relies on its syntactic strip.
- `dargb` uses `dpig lamify …`.
- Soundness, all under `AC.TSp (lvl w s0) X`:
  - `largb_sound`, from `dpig_sound` with `self_small` and `dfreeb_small`.
  - `lam1_sem`, from `delta_headk`, `dbodyk_eq` and `dbodyk_guard_ab`.
  - `lamw_sem`, `lamify_sem`.
  - `lstrip_sem`, by induction on m with `lam_ext` (λ-extensionality).
  - `lstep_eq`, from `lstrip_sem` and `split_nth`; it is used in `nstep_in`.
- Arity: `dargb`/`deltab`/`dstep`/`nstep`/`stepP`/`field_okb` and the lemmas
  above them take the section variable `cwalk`; `darg_transp` takes `hcb`
  (`delta_headk` moved before it). The ModelTupleField call sites were
  updated mechanically. See design/r281/stmts-T1.txt.

Measured [m]:
- VCheck (design/r281/VCheck.v.txt, the r280 probe printing all bad fields):
  **26 → 16 / 661 rejected**. All_local_env(strip): 10 → 0. Still rejected:
  All(inner/doms) 8, case_side_conditions(args-occ) 4,
  unreg:case_branch_typing 4. The probe took 440 s, against 173 s in r280.
  This is a probe cost: the whole-661 virtual scan now walks more.
- env_chk φ tyenv = (true,false,28) in 110.7 s (base 110.9 s).
- Counts: typing 228/229, term 63/63, 28 registrations; unchanged.

## The residual wall (T2, not landed)

All 16 residual fields contain the family
`λ(context).UpA(lift_typing0 @ λλ.Up(convSpec0[…]))` at an *argument*
position, not as a container family:
- `All[…, λd.Up(on_def_type @ P2 @ #9 @ #0), mfix]` and the `on_def_body`
  variant: P2 is an argument of on_def_type, checked by `dargb`/`dpig`.
- `case_side_conditions[…, λΣ.λΓ.Up(All_local_env[P2,#0]), …]` and
  `case_branch_typing[…]`: P2 sits in a block-position slot.

The VDbg probe (design/r281/VDbg.v.txt, VDbg-T1.out.txt) gives [m]:
- `lamify` now turns P2's body into
  `λ(judgment).Up(prod[(option_default … (j_term … #0) …), sigT[t, …]])`.
- `dpig` therefore gets past the product domain. At the sort it needs
  `blk B` for this body B: `blkb B = false`, `dfreeb B = false`, while the
  full field checker gives `tfield_okb B = true`.

So the next step needs smallness of a *walked* field body inside `dargb`.
That has two problems [i]:
1. Recursion. `dargb` is called from within `field_okb` (δ steps), so using
   `field_okb` in its blk would need a stratified checker (for example a
   blk argument recursion over `cwalk`, like `lamw`).
2. Environment smallness. `field_small` needs `γ` small
   (`∀ m, γ m ∈ 𝕍 n`), while `dpig_sound`'s `hblk` is stated for all γ.
   Threading that hypothesis through `dpig_sound`, `darg_transp`,
   `delta_in` and `field_acc` changes their statements.

Attempts on the residual (each diagnosed on the first All field; the
verbatim field is in VCheck-T1.out.txt):
1. `lamify` in `dpig` (landed): the product case passes, and then the sort
   case fails with `blkb B = 0`.
2. `dfreeb` at the sort: `dfreeb B = 0`, because B mentions the block
   through convSpec0.
3. Full field check at the sort: `tfield_okb B = 1`, but this is not
   usable without (1) and (2). Not implemented.

T3 (Θ ≡ Ψ∘J, QNT↔μ, the cont_ok entry, the cs_ofx entry) and T4 (the
env_model instance) depend on 0 rejected fields and were not attempted.

## Decision needed

May the soundness statements on the `dargb` path (`dpig_sound`'s `hblk`,
`darg_transp`, `delta_in`, `field_acc`) gain a small-environment hypothesis?
And may `dargb` use a stratified field check at the sort? That is the
route to accepting B.

## Verification

All measured [m]:
- make -j8, `make -f Makefile.rocq -q real-all` and make tests: all 0.
  Coverage clean.
- PA10 and PANI byte-identical; Root Consistency Check+PA identical
  (1878 lines).
- coredep 18/0, mutualdep 53/0, pipelinedep 0.
- Compile times, 3 interleaved rounds at o=120 (design/r281/perf-times.txt): ModelNestedAuto 7.21 s → 8.07 s (**+11.9%**, the new lamify/lstrip/lstep soundness lemmas; above the ±3% band and the ~10% allowance). Every other file in the ModelDpi…ModelNestJoin chain is within ±3% (ModelDpi +0.6%, ModelTupleField +1.3%). env_chk is 110.7 s, against 110.9 s.
- Long tests: skipped by user request (design/r281/long.txt).
