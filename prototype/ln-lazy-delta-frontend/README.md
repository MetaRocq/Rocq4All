# Lazy-delta front end for the LN checker (untrusted prototype)

Experimental, unproved. It is NOT part of the checker build and nothing in the
proved development depends on it.

This is the comparison order of `prototype/fast-checker/fast_constant.ml`
(`whnf_core`, `whnf`, `deq`, `lazy_delta`, `finish`, with declaration-wide
caches) re-implemented over the locally nameless terms of the extracted
`--ln` checker. It intercepts plain comparison requests in the kernel runner
(`memo_kernel_step`, `hinted_kernel_step` of `TemplateLNNatShortcut`), returns
only positive answers, and leaves everything else to the kernel. Caches are
keyed by the term and the outer part of the local context the term can mention.

## Files

- `ld_wrap.ml`: the front end (module `L3` and `ld_wrap`).
- `extracted-code.patch`: patch against the extracted OCaml in `pipeline/_build`
  at commit be00007ac (hooks in `TemplateLNNatShortcut.ml`, small exports in the
  kernel modules, the declaration hook). `ld_wrap.ml` is the block between
  `exception Ld_fb` and `let dbg_lazy_wrap` in the patched `TemplateLNNatShortcut.ml`.
- `dbg.ml`, `prof.ml`: switches, counters, stack sampler (new files of the copy).
- `install.py`, `build.sh`, `run3.sh`: scratch scripts as used (they contain
  absolute scratch paths; adapt before use).

To rebuild: copy `pipeline/_build/*.ml{,i}` (without `*_tests.ml`) to a scratch
directory, apply `extracted-code.patch`, add `dbg.ml` and `prof.ml`, compile
with `ocamlfind ocamlopt -package rocq-runtime.kernel,unix,zarith` as in `build.sh`.

## Switches

`DBG_LD=1` enables it. `DBG_LD3KEY` (1 prefix key, 0 whole context),
`DBG_LD3RECIOTA`, `DBG_LD3FINISH`, `DBG_LD3CLOSEDEVAL`, `DBG_LD3IRR`,
`DBG_LD3BUD`, `DBG_LD3NATBIG`, `DBG_LD3SLOW`, `DBG_LD3CHECK=1` (run the kernel
as well on every positive answer and compare).

## Measurements (2026-12-11, same binary, switch off and on, wall seconds)

| Input | Off | On |
|---|---|---|
| nnrat slice (`instCommSemiringNNRat._proof_5`) | timeout (200) | 12.6 |
| html slice | 22.4 | 10.0 |
| dblL slice | 14.0 | 7.6 |
| realfield slice | timeout (300) | 31.7 |
| DTreeMap slice | 289.6 | 209.2 |
| 38 regress inputs | 38 accepted, 148 s | 38 accepted, 102 s |

Cross-check mode: 10,086 of 10,086 (html) and 8,122 of 8,122 (dblL) positive
answers agree with the kernel. Single runs, three at a time.

## Missing with respect to the fast checker

Typed eta and unit eta; congruence of two matches with different branches;
negative answers (it always falls back); exposure and neutral requests stay on
the kernel.

## Open: a proved version

Needs soundness of positive answers (a new proof, or transport to the proved
lazy-delta comparator of the reference checker), totality by fuel so that the
fallback keeps completeness, and a decision on the caches (extraction hooks or
threaded state). Not sized.
