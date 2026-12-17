# R314: toward `mvp_env_okb Σ.(declarations) = true -> direct_okb Σ = true`

Goal: remove the hypotheses `cont_okbA` and `nested_gap_ok` from
`mvp_env_okb_direct_okb_restricted` (`theories/GateImplication.v`), keeping
only empty retroknowledge, `wf_ext` (production positivity, structural guard)
and `axiom_free`.

## T1: definitional comparison of the two gates

Old gate, per inductive block: `plain_blockb || mvp_nested_okb rest kn md ||
mvp_nested_cap_okb rest kn md` (constants are skipped).  Direct gate:
`cont_okbA (valtC φ) (Some φ) decls && nested_env_okcb φ decls`, per block
`supported_declb && sprop_elim_proofsb && (plain_positivityb || nested_okcb φ rest kn md)`.
Conjuncts other than the container registration are covered: `supported_declb`
from `rel_blockb` in `nested_okgb`, `sprop_elim_proofsb` from
`mvp_source_shapeb` (`mvp_source_shapeb_sprop_elim`), φ does not change the
verdict (R311 Q5).  The open question is which container shapes the old
modes accept and whether `cs_ofA (valtC φ)` registers each of them.

Method: the triple `(mvp_env_okb e, cont_okbA (valtC ∅) (Some ∅) e,
nested_env_okcb ∅ e)` was computed by `vm_compute` on
(a) all 68 old-gate-true environments of `tests/Nested/ModelNestedEnvTests.v`,
(b) all 37 resolvable per-block old-gate-true examples there, and
(c) new hand-built shapes (scratch probes 1, 4, 5).

| Old-gate container shape | Old mode | Direct view covering it |
|---|---|---|
| plain block (no nesting) | plain | `plain_positivityb` (`plain_env_nested_env_okcb`) |
| `list`/`nat`-style containers, recursive field `A` | closed / capture | `rviewF` |
| field with closed type, no parameter | closed / capture | `fview` |
| one product, closed domain, codomain `A` (`nat -> A`) | closed | `pviewF` |
| product over an applied family parameter (`pfbox`, `pf2box`) | closed | `qviewF` (R312) |
| β-redex field (`mrbox`) | capture | `βb bkb` at top of `regkb` (R313) |
| mutual container (`elist`/`olist`) | closed | covered (probe 1, P1) |
| `pair Tree Tree`, parametrised source `Tree X`, `nbox O Tree`, `nbox2 Tree O` | closed | covered (probe 1, P3–P5, P8) |
| captured index arguments (`node (n) (b : nbox n Tree)`, `nbox2`) | capture | covered (probe 1, P6–P7) |
| all ModelNestedEnvTests envs (pfbox, mrbox, ue3, e4, pdbox, c3box, p2fbox, kidx_*, vec/vlist/pall, ...) | both | covered (68/68 envs, 37/37 blocks) |
| let-in container fields (three placements, probe 4 L1–L3) | rejected by old gate | n/a |
| **two or more products with closed domains, codomain `A`** (`pp2box A := pp2 (f : nat -> nat -> A)`, also `nat -> nat -> nat -> A`) | **closed** | **not covered** |

## Uncovered shape (stop condition of T1)

`pp2tree_Σ` in `tests/Nested/GateGapWitnesses.v`:
`pp2box (A : Type0) : Type0 := pp2 (f : nat -> nat -> A)`,
`Tree := leaf | node (b : pp2box Tree)`.  By `vm_compute`:
`mvp_env_okb = true`, `mvp_nested_okb pp2box_env nm_source pp2tree_block = true`,
`direct_okb = false`; `cont_okbA` and `nested_env_okcb` on the rest are true;
at the head, `supported_declb`, `sprop_elim_proofsb` true,
`plain_positivityb` and `nested_okcb` false; `cs_ofA (valtC φ)` registers
only `nested_mutual` and `nmc_list`, not `pp2box`.  The Rocq kernel accepts
the source (`Native.pp2box`, `Native.P2Tree`).  So the unrestricted
implication is false as stated.

Size estimate of a fix: a `GenF` field view for an iterated product
telescope of closed domains (generalising `pviewF` from one product to a
list), in `theories/Mutual/ModelContainerFam.v` and `ModelContAuto.v`,
plus the `regkb` recognition.  R312's one-step `qviewF` cost about 130
lines; the telescope version needs an induction over the domain list for
the function-space model and the positivity/recarg facts, estimated at
300–600 lines.  After it, T2–T5 remain as planned.

Per the brief, T2–T5 were not started.
