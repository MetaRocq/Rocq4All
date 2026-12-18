# R329 — long-test time lost in run 320 (performance only)

## Where the time goes (T1)

`long-test-envmodel` (`tests-long/TypingEnvModel.v`) is dominated by the kernel
`vm_compute` of `env_chk` at the `Qed` of `tyenv_chk` (the proof is
`vm_cast_no_check`).  Probe `Time Eval vm_compute` of the same boolean at
eac3943dc (`OCAMLRUNPARAM=o=120`): 115.8 s (cold), 105.8 s, kernel `Qed` 103.2 s.
So the +10 s of run 320 is gate evaluation, not proof checking.

Probe: a walk over `tyenv` performing the registrations of `env_chk`
(`reg_allA` per inductive, as in `env_chk`) and, in addition, evaluating one
checker piece for every constructor at every family position `p1`
(467 (position, constructor) pairs), with the `cfb` of `reg_okbU`
(`regkb (Some φ) cs kn md p1 s0`):

| extra piece per (p1, constructor)          | vm_compute | delta  |
|--------------------------------------------|-----------:|-------:|
| none (registration walk only)              |   60.0 s   |   —    |
| `pref_okF … true nq (ctel c)` (run 320)    |   74.9 s   | +14.9 s |
| `ctel_okF … nq (ctel c)` (pre-existing)    |   75.1 s   | +15.1 s |
| `pref_okR … true true nq (ctel c)`         |   74.3 s   | +14.3 s |
| `pref_okF` with `cfb := fun _ _ => false`  |   62.7 s   |  +2.7 s |
| `forallb cflag` over the fields            |   59.5 s   |  ~0 s  |

(first walk, with VM warm-up: 73.1 s; the 60.0 s row is the second run.)

Findings:
* `pref_okF true` computes `plainb` on every field while the prefix is plain
  (true for all 467 pairs here), and `plainb`'s `negb (cfb k t)` calls the
  container-kind test `regkb` on every field: ~80% of the cost of `pref_okF`
  is `cfb`.  `vm_compute` is call-by-value, so the `&&` in `ctor_okF`
  (`ctel_okF … && pref_okF …`) does not short-circuit either: `pref_okF` runs
  even when `ctel_okF` is false.
* `pref_okF` can only be false if some field has `cflag … = false` (a `qviewF`
  telescope with a domain mentioning earlier fields); `cflag` on all fields
  costs nothing measurable.  On `tyenv` every field has `cflag = true`.

Remedy (T2): a cheap pre-test — `pref_okF` is skipped when every field has
`cflag = true` (then it is `true`); extensionally the same boolean.

## Change (T2, commit dd08e1a44)

`theories/Inductive/ModelContainerFam.v` only: new `cflags`/`prefF` (F side) and
`cflagsR`/`prefR` (R side); `ctor_okF`/`ctor_okR` use `prefF nq (ctel cdecl)` /
`prefR rq nq (ctel cdecl)` in place of `pref_okF true …` / `pref_okR rq true …`,
where `prefR rq k T := if cflagsR rq k T then true else pref_okR rq true k T`.
`prefR_eq : prefR rq k T = pref_okR rq true k T` (from `pref_okR_cflags`), so the
booleans are the same; `ctor_prefF` and `body_okF_R` re-proved through it.  No
other file changed; no statement outside these definitions changed; every
test fact (incl. `tests/Legacy/GateGapWitnesses.v`) rebuilt unchanged.
`make -j8` rc 0, `make -j8 tests` rc 0.

## Measurements (T3, `OCAMLRUNPARAM=o=120`)

`make -W tests-long/TypingAcceptanceDefs.v long-test-envmodel`, after dd08e1a44,
5 runs, first discarded (after the tests rebuild): 129.9 (discarded), 128.7,
125.0, 125.2, 132.0 s — mean 127.7 s (all rc 0).
Reference (brief): 954ba9396 126.8 s, eac3943dc 138.4 s.  So +0.7% over the
pre-run-320 time; -10.7 s (-7.7%) against eac3943dc.

`ModelContainerFam.v` compile time (`rocq compile -q -native-compiler no`,
interleaved, 3 runs): base eac3943dc 10.19 / 8.58 / 9.71 s (mean 9.50);
after 8.54 / 8.70 / 10.22 s (mean 9.16) — unchanged within noise.

Not done: the pre-existing eager `ft k t || cfb k t` in `kind_okF` (the
`ctel_okF` row above, +15 s in the probe) costs as much as `pref_okF` did; it
predates run 320 and is left as is (a convertible lazy `if` would be the cheap
fix if more time is wanted).

## Run 330 — lazy `ft k t || cfb k t` in `kind_okF`/`kind_okR` (reverted: does not pay)

Change tried (commit 731f42a08): in `kind_okF` and `kind_okR`
(`theories/Inductive/ModelContainerFam.v`) the last branch
`ft k t || cfb k t` was replaced by the convertible
`if ft k t then true else cfb k t`, so that `cfb` is only evaluated when
`ft k t` is false; the three proofs that did
`rewrite Bool.orb_false_r in hk` got a `change (ft k t || false = true) in hk`
first.  Same booleans, no statement change.  `make -j8` rc 0,
`make -j8 tests` rc 0.

Measurement (`OCAMLRUNPARAM=o=120`,
`make -W tests-long/TypingAcceptanceDefs.v long-test-envmodel`, 5 runs, first
discarded): 130.3 (discarded), 126.6, 126.4, 126.6, 128.0 s — mean 126.9 s
(all rc 0), against 127.7 s after run 329 (same method).  The -0.8 s is within
the run-to-run spread (125.0–132.0 s in run 329), far below the ~3 s
threshold of the brief, so the change was reverted (this commit restores the
run-329 sources exactly).  Compile-time comparison not done (no theory file
changed in the end).

Reading: the `+15 s` of the `ctel_okF` row of the run-329 probe is not spent
in the `cfb` of the last `kind_okF` branch on `tyenv`; either `ft k t` is
false on the fields reaching that branch (so `cfb` is needed anyway), or the
cost is in the views `fview`/`rviewF`/`pviewF`/`qviewF` evaluated before it.
Not probed further (the brief asks to stop when the change does not pay); a
probe splitting `ctel_okF` into the view calls and the last branch would
decide it.
