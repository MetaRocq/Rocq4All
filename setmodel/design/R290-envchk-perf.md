# Run 290: `env_chk φ tyenv` from 1161 s to 107 s

Base d0a765034 (run 289).  Result unchanged: `env_chk φ tyenv` = (true, true, 29) with the
same registration list (printed value diffed against run 289 / each previous step: identical).
`typing_env_model` keeps its statement and is still proved (tests-long/TypingEnvModel.v).
Profiles and probe sources: design/r290/ (T0-profile.txt, P*.v.txt, P*.out).
Tags: [m] measured, [i] inferred.

## Where the time went (T0)

- [m] The strict `||` in `reg_allA` and the strict `&&` chains in `valtb`/`vregck` evaluated the
  virtual-member alternative (`vblock_okb md` and `vblock_okb (vmd ..)`) at every position of every
  single-body block, not only where the earlier conjuncts held.
- [m] At the only position where the alternative is needed (convSpec0, p1 = 2) the 114 fields of
  the virtual block that are not fields of the block cost ~3.7 s each (418 s); each field check
  scans the 4809-constraint closure many times and recomputes `upset` (0.37 s) at every `upleb`.

## Optimisations (one commit each)

| commit | change | env_chk before -> after |
|---|---|---|
| ca7f989f6 | lazy nested `if` for `reg_allA`'s test, `valtb`, `vregck` (`reg_allA_orb`, `valtb_andb`, `vregck_andb`: old forms by `reflexivity`) | [m] 1161 s -> 626 s |
| 6caa147b0 | `vblock_okbT` checks each distinct field once (`tdedup`, `forallb_tdedup`) | [m] 626 s -> 509 s |
| c351a596d | `clos_up`: the upward closure `u0 <= l` added once per block sort (`clos_up_sat`) | [m] 509 s -> 360 s |
| 57835a43b | `valtbP`: the closure is built only where the field checks run (`valtbP_eq`, convertible) | [m] 360 s -> 330 s |
| d34275550 | `clos_der`: the virtual-member checks read only the 162 derived constraints (`clos_der_sat`) | [m] 330 s -> 107 s |

`clos_der φ s0` = `{l <= u0 | l ∈ downset φ u0} ∪ {u0 <= l | l ∈ upset φ u0}` on an empty base;
every model of φ satisfies it (`clos_der_sat`), which is all `valt_cont` asks of its constraint set.
At convSpec0 p1 = 2 it takes `vblock_okb vmd` from 221 s to ~14 s and `vblock_okb md` from 19 s
to ~3.5 s [m] (P24), both still true.

## Residual profile (after the last commit, [i] from P22/P23/P24 by difference)

~30 s registrations (`reg_okb` over the tails), ~30 s `nested_okgb` (still on
`clos_up (clos_cs φ s)`), ~20 s for the two field checks at convSpec0 p1 = 2, a few s `vregck`.
Not attempted (target reached): `clos_der` for `nested_okgb`; sharing `subst_instance` in
`lam1`/`idelt`/`iargn`; an index on the constraint set.

## Statements

No statement of an existing Lemma/Theorem changed; `typing_env_model`, `env_model_wf_nestedc`,
`env_chk_spec` are textually unchanged.  Changed definition bodies and additions:
design/r290/stmts.txt.

## Verification [m]

- `make long-test-envmodel` rc 0; `tyenv_chk` Qed 107.3 s (was 1147 s); file compile ~114 s [i]
  (the make also rebuilt the tests, so the file was not timed alone) (design/r290/T3-envmodel.txt).
- design/r290/verify-final.txt: make -j8 / -q real-all / make tests 0, coverage clean, PA10 and PANI
  identical, Root identical (1878 lines), coredep 18/0, mutualdep 56/0, pipelinedep 0.
- Perf (design/r290/perf-times.txt, 3 rounds base d0a765034 / new, o=120): every edited or
  downstream file within ±3.1 % (6.0–7.4 s).
