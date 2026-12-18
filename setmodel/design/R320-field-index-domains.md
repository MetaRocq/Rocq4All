# R320 — container fields whose domain mentions earlier fields / indices

## Witnesses and the refusing check

Both witnesses live in `tests/Legacy/GateGapWitnesses.v`:

* (c) `pctree_Σ`: `pc (A) := pcmk (n : nat) (f : vec nat n -> A)`;
* (d) `pdtree_Σ`: `pd (A) : nat -> Type0 := pdmk (n) (f : vec nat n -> A) : pd A n`,
  used at `pd Tree 0`.

In both, field `f` has type `tProd _ type0 type0 (vec nat (tRel 0)) (tRel 2)`
at telescope level `k = nq + 1`.  The refusing check is the container-family
field classifier of `ModelContainerFam.v` (`Section GenF`):

* `qviewF k t := qviewD 0 k t` demands `wfm 0 A` of every Π-domain `A`
  (R319: the domain may only mention binders of the Π-telescope itself).
  `vec nat (tRel 0)` mentions the earlier field `n`, so `qviewF` is `None`
  (confirmed by `vm_compute`: `qviewD 0 1 f = None`, `qviewD 1 1 f = Some _`);
* `fview`, `rviewF`, `pviewF` are `None`, `free_t` is false and `cfb` is false,
  so `kind_okF` fails, hence `ctor_okF`/`body_okF`/`famc_okgb` are false,
  the container is not registered, and Tree's field `pc Tree` / `pd Tree 0`
  is refused by `direct_okb`.

(d) differs from (c) only by the index `n` in the constructor's result
(`cstr_indices [tRel 2; tRel 1]`), which `ctor_okF` already handles through
`forallb (ft ..) indices`; the field domain itself only mentions the earlier
field `n` (de Bruijn `tRel 0` at the domain), not the container's index
binder.  So one mechanism covers both witnesses.

## Class supported

A container field `t` at level `k` that is a Π-telescope over a family
parameter (`qviewD`) whose domains may mention **earlier fields of the same
constructor** (free variables `< (k - nq) + dp`, i.e. never the parameters
`q1/q2`), provided every earlier field such a dependent field depends on is
*plain* (`plainb`: no view applies, not a `cfb` field, `free_t`, and closed
over the constructor's own prefix), and fields whose domains are closed keep
the R319 treatment (`cflag`).  Checked by the new conjunct
`pref_okF true nq (ctel cdecl)` of `ctor_okF`.

## Lemmas to change

* `qviewF` (now `qviewD (k - nq) k`), `pdomF`, and the qview branches of
  `FTF`/`FBF`/`FgF` (domains read at `γ` instead of the empty env);
* `FAF` gains a local env `ρ`; `FTF_acc` bound is `FAF w γ k t`;
* `TSF_acc` generalised (env agreement, prefix condition) with a new
  membership-guarded `acc_sigma_P`; `AU`/`AU_sub` use the per-field bound
  `FAFP` (a replacement-union `PU` over the plain prefix when the domain is
  not closed); `ΦF_acc` takes `ctor_prefF` derived from `hbodies`;
* `QTF_eq`, `QTF_IR`, `TSF_small`, `FAF_small`, `AU_small` follow;
* `ModelContAuto.v`: only the `qviewF`/`pdomF` call sites (new `nq` argument).

No public statement changes: the new side condition is a conjunct of the
existing boolean check, and its consequence `ctor_prefF` is derived from the
existing `hbodies` hypothesis.

## Outcome (run 320)

* `pctree_Σ_direct_gate` and `pdtree_Σ_direct_gate` now read `= true`;
  `pctree_Σ_model` / `pdtree_Σ_model` follow from `D.direct_model`
  (`tests/Legacy/GateGapWitnesses.v`).  `pb1`/`pb2`/`wb` stay `false`.
* Soundness is unconditional: the new side condition is the `pref_okF`
  conjunct of `ctor_okF`; no public statement changed.
* Print Assumptions: `design/r320/PA.v.txt` / `PA.out.txt` — same 61
  axiom names as r319, no new axioms.
* Timings (`OCAMLRUNPARAM=o=120`, interleaved, 3 runs, `design/r320/timings.txt`):
  `ModelContainerFam.v` 9.02 s -> 9.46 s (+4.9%);
  `ModelContAuto.v` 6.66 s -> 6.70 s (+0.6%);
  `long-test-envmodel` 141.0 s (base reference ~133-135 s).
