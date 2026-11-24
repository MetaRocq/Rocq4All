# Recorder, run 120

Untrusted native recorder for the born acceptance on the real block of
`PCUICTyping.typing` (same layout as `../r119/README.md`, read it
first).  Only the files that changed since run 119 are stored here; every
other source (`head3.v`, `diag3.v` .. `diag19.v`, `diag21.v`, `diag22.v`,
`p21_tail.v`, `p22_tail.v`, `build4.sh`) is the one of `../r119/`.  All
scripts hard-code `<scratchpad>/r120/rec`, `/cert`, `/q`; adjust the
paths before reuse.  `cert/certify.sh` uses `../r117/parse.py`.

## Build
`gen.sh` assembles `Rec3.v` (`head3.v body3.v diag3.v .. diag19.v
diag21.v diag22.v diag23.v ext3.v`; `diag20.v` is dropped: option B is
now a mode of the theory); `zsh run_build5.sh` (Rocq part about 4 min,
OCaml part about 13 min, executable 76 MB).  Run as
`(ulimit -s unlimited; KB=0|1 [RECALL=1] [CUT=n] [DIAG=..] [L8=..] FALSEF=cert/false.txt ./rec4.exe cert/cert.txt <conjuncts or 99>)`,
or through `runr.sh OUTNAME KB [ENV=VAL ..] -- args`.  `KB=1` builds the
table in the mode of option B (`mvp_ftk = true`, the hybrid rule
`mvp_bixn_key_b` of NestedMvpBornNu.v), `KB=0` in the run 107 mode.
Conjunct 5 of `chku` (the old key check) does not terminate in reasonable
time: run `0,1,2,3,4,6,7,8,9,11`.

## New in run 120
- `body3.v`: `prep {orc} (kb : bool) (_ : unit)`; `ext3.v`: `prepfk`;
  `main3.ml`: the environment variable `KB`, and `DIAG=ents`.
- `diag23.v`: the acceptance with the extended raise check
  (`mvp_cv_d9`, NestedMvpConvRup2.v; `mvp_born_okb_gul10`,
  NestedMvpBornL10.v), conjunct by conjunct: `L8=` selectors `al10`
  (allb), `cap10`, `cfl10` (first failing cap sub-check), `ct10` (ctors
  lead), `keys10` / `keys10b` (key check, alternatives in `msh_mt` /
  `bsh_mt`).  `DIAG=ents`: one line per entry (old/born, number of
  captures, capture sorts, `okb_u`, body sort, copy sort, key).
- `tb.v`: the small-environment comparison of the two modes (test
  environments 0-8 of runs 56/57/84 and the wrappers WA-WD), section 10.2
  of `../../D118-1-copy-sort.md`.
- `cert/collect.sh TAG KB`: one measurement round (all boolean and
  string diagnostics with `RECALL=1`), writes the new uncertified pairs
  to `new_TAG.txt`; `cert/certify.sh TAG` certifies them in Rocq.

## Results before the projection annotation (`out/`, untrusted; lines cut at 700 characters)
- `cert/`: `cert.txt` 383 certified true pairs (377 of run 119 and the 6
  of round b1), `false.txt` 79 certified false pairs.  Rounds: b1
  (hybrid, 6 new pairs, 6 true: `new_b1.txt`, `r_b1.txt`), b2 (hybrid)
  and c2 (moving, control): no new pair, fixed point.
- `rc_*.out` (conjuncts of `chku`, old oracles), `rl8_*.out` (the
  `L8=` selectors), `rd8_*.out`, `rcfx_*.out`, `rents_*.out`
  (`DIAG=ents`): `_b2` hybrid B, `_c2` moving.  The table of section
  10.4 of the design document is read off `rl8_b2.out` / `rl8_c2.out`.
- `timing/`: `B0.txt` / `B1.txt`, isolated compile times of the 43 files
  downstream of `NestedMvpBornBeta2.v` (`cone.txt`) before and after
  option B (`iso.sh`).
