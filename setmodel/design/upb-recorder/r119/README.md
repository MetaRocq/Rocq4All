# Recorder, run 119

Untrusted native recorder for the born acceptance on the real block of
`PCUICTyping.typing` (same layout as `../r118/README.md` and
`../r117/README.md`, read them first).  All scripts hard-code
`<scratchpad>/r119/rec`, `/cert`, `/q`; adjust the paths before reuse.
`cert/certify.sh` uses `../r117/parse.py`.

## Build
`Rec3.v` = `cat head3.v body3.v diag3.v diag4.v diag5.v diag5b.v diag6.v
.. diag18.v diag19.v diag20.v diag21.v diag22.v ext3.v`;
`zsh run_build5.sh` (Rocq part about 4 min, OCaml part about 13 min,
executable 76 MB).  Run as
`(ulimit -s unlimited; [RECALL=1] [CUT=n] [DIAG=..] [L8=..] FALSEF=cert/false.txt ./rec4.exe cert/cert.txt <conjuncts or 99>)`.
An "index out of bounds" exception at the very end of every run is
harmless.  Conjuncts of `chku`: 0 closed, 1 allb, 2 ctors lead, 3 ctors
red, 4 cons, 5 key, 6 copies_valid, 7 cap, 8 recb, 9 origs, 11 args.

## New in run 119
- `diag19.v`, the run 119 acceptance `mvp_born_okb_gul9`
  (NestedMvpBornLp.v), conjunct by conjunct.  `DIAG=l8` with `L8=`:
  `cap9` (per-entry cap with the lead check `mvp_lead_xb` at
  `mvp_lic_p`), `cfl9` (first failing cap sub-check: 1 closedu, 2 args,
  3 rec_ctors, 4 rec_sorts, 5 lead, 6 indices, 7 full), `ct9` (ctors
  lead with the inferring late-field check `mvp_lsc_p`), `ctx9`
  (`mvp_born_ctorsb_n3x`), `keys9` (key check, alternatives read in
  `msh_mt`; failing sub-checks 1 icontainer, 2 npars, 3 order
  `mvp_order_gb`, 4 s2_key, 5 beta `mvp_beta_key_okb_wylx_g`), `keys9b`
  (same, born block `bsh_mt`), `keyshg` (`mvp_born_keyb_shg`), `gul9`.
  String diagnostics `DIAG=str:<mode>:<entries>`: `ld9` (lead, per
  failing conclusion index: argument, expected type, inferred type),
  `lf9` (late fields of ctors lead), `or9` (order test, old and new),
  `bk9` / `bkb` (beta key per field, `msh_mt` / `bsh_mt`), `ix9` (born
  field index instance of allb: key, indices, telescope, failing
  position), `vs9` (`str:vs9:0`; per old copy the sort in `mvp_copies`
  and in `bsh_cps`, capture sorts, body sorts: the `hcpsa` difference).
- `diag20.v`, `DIAG=optB` (env `OPTB=0|1`, `BPASS`, `BSTAT`, `CUT`): the
  table construction re-done in the recorder with the movability test as
  a parameter.  `OPTB=0` is the real construction (validation: it
  reproduces the 78 keys of the real table); `OPTB=1` does not move the
  argument of a parameter whose type is a sort (option B of
  `../../D118-1-copy-sort.md`).  Prints the passes, termination, closure
  and one line per entry (captures, capture sorts, `okb_u`, born fields,
  failing fields of the sort and capture tests).
- `diag21.v`, `DIAG=str:pj9:<entry>`: the conditions of the projection
  arm of `mvp_infer_cvp` on the projections of the conclusion indices.
- `diag22.v`, `DIAG=str:ru9:<entry>`: every condition of the nested
  raise `mvp_ru` / `mvp_rup_args` (NestedMvpConvRup.v) on the failing
  index instance of the born fields.
- `mkp20.sh CERT OUT.v` / `runp.sh P20`: the Rocq probe P20.

## Results (`out/`, recorder, untrusted; long lines are cut)
- `m1_l8.out`: first measurement under the run 118 table.
- `cert/`: `cert.txt` 377 certified true pairs, `false.txt` 79 certified
  false pairs.  Rounds: a1 (34 new pairs: 13 true, 21 false), a2 (none
  from the boolean modes), a3 (8 new pairs raised by the string
  diagnostics, which look past the first failing constructor: 8 true),
  a4 (none: fixed point).  `rl8_a4.out`, `rd8_a4.out`, `rc_a4.out`: the
  measurements at the fixed point.
- `s_lf9.out`, `c_lf9_15.out`, `s_ld9.out`, `s_or9.out`, `s_bk9.out`,
  `c_bkb_15.out`, `f_lf9_15.out`, `f_bkb_15.out` (entry 15 again at the
  certified fixed point), `s_ix9.out`, `s_vs9.out`, `c_pj9_15.out`,
  `c_ru9_15.out`: the string diagnostics quoted in the handoff.
- `optB0.out` (validation), `optB0s.out` (real construction, per entry),
  `optB1.out` (option B, per entry).
- `timing/`: isolated compile times (`iso.sh`), `before.txt`,
  `after*.txt`, `final.txt`, gate evaluation `gate_*.log`.
- `P20.out`: the Rocq probe under the certified table (the only
  Rocq-verified measurement of the run).
