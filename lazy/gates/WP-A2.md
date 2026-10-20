# WP-A2 (A2a + A2b) — FixRel in the IL calculus, the tree evaluator and its proofs (packet)

Branch `lp-A2a` (from `lazy-port` at `a7cac86ba`), reviewed as one with
WP-A2b.  Details in `LAZY_PORT_PLAN.md`, "WP-A2a notes" and "WP-A2b
notes".  Items 1-5 are A2a, item 6 is A2b.

## What was done

1. **Drop the eight files outside the lazy closure** (first commit; WP-A1
   review): `ILAcyc ILAcycBase ILGlobals ILRunEnd ILSim ILSimRows
   ILStepHeap ILStrong` removed from `lazy/il2/` and `_RocqProject.in`
   (only comments in the remaining files name them).  `-arg -w -arg
   -register-all` added to `_RocqProject.in`.
2. **The rule** (`ILRed.v`):

   ```coq
   Fixpoint itele_binder (k : nat) (t : il) : option aname :=
     match t with
     | Iprod na _ B => match k with 0 => Some na | S k => itele_binder k B end
     | Ilet _ _ _ b => itele_binder k b
     | Ithunk p | Iforce p => itele_binder k p
     | _ => None
     end.
   Definition rel_ok_binder (o : option aname) : bool :=      (* the non-telescope point *)
     match o with
     | Some na => match binder_relevance na with Relevant => true | Irrelevant => false end
     | None => false
     end.
   Definition fd_rel_ok d := rel_ok_binder (itele_binder (fd_rarg d) (fd_type d)).
   Definition fix_rel_ok mfix i := match nth_error mfix i with Some d => fd_rel_ok d | None => false end.

   | ih_fix mfix i args narg fn :
       f_fix F = true ->
       fix_rel_ok mfix i = true ->                              (* new *)
       iunfold_fix mfix i = Some (narg, fn) ->
       iis_constructor narg args = true ->
       ihead F (mkIApps (Ifix mfix i) args) (mkIApps fn args)
   (* redex_head, fix clause: *)
       f_fix F && fix_rel_ok mfix i && match iunfold_fix mfix i with … end
   ```

   Against `template_telescope_binder`/`template_fix_relevance`
   (`TemplateConversion.v:72-80`): same walk (`tProd` ↔ `Iprod`, `tLetIn`
   ↔ `Ilet`, else `None`), `Some Relevant` ↔ `true`; the IL additionally
   sees through `Ithunk`/`Iforce`, which the Template side does not have.
   The driver's `None` (no binder found) is an `option` failure; the IL
   blocks there (`rel_ok_binder None = false`).
3. **The machine** (`ILLazyMachine.v`): `enter_fix` and `grabrec` test
   `f_fix F && fd_rel_ok d && …` where they tested `f_fix F && …`.  A
   blocked component behaves as with fix off: no forcing of the recursive
   argument, a pap or a `TAfix` accumulator.  The heap machine
   (`ILMachine.v`) is unchanged (Phase V).
4. **Adapted**: `ILStepCalc.fix_rel_dec` (new) and `fix_red` (new premise
   `fd_rel_ok d = true`); `ILLazyInv.pap_ok` (skip clause gains
   `fd_rel_ok d = true`) and `twa_fix` (premise `f_fix F = true ->
   fd_rel_ok d = true -> tis_ctor r = false /\ is_thunk r = false`).
   `ILLazyDecode`, `ILDecode`, `ILInv`, `ILStepLemmas`: no change needed.
5. **New lemmas** (`ILRed.v`): `itele_binder_strip`, `itele_binder_isubst`,
   `itele_binder_dsubst`, `fd_rel_ok_dsubst` (code ⇒ decoding),
   `fd_rel_ok_dsubst_eq` (equality when the code's binder is found).

6. **WP-A2b: the five proof files re-proved and back in the build**
   (`ILLazySound ILLazyMono ILLazyTermBase ILLazyTerm ILLazyTermInst`).
   - Unfolding equations (definitional restatements, `reflexivity`):
     `ILLazySound.enter_fix_S`/`grabrec_S`,
     `ILLazyTermBase.uenter_fix_S`/`ugrabrec_S` test `f_fix F &&
     fd_rel_ok d && …` as the machine does.
   - Internal specifications (not headline statements) gain the FixRel
     premise where a fix step is taken: `ILLazySound.enter_fix_spec`
     (skip clause: `… nth_error mfix i = Some d /\ fd_rel_ok d = true /\
     …`), `grabrec_spec` (`f_fix F = true -> fd_rel_ok d = true -> forall
     a, … -> is_thunk a = false`), `fix_step_dec` (`fd_rel_ok d = true`);
     `ILLazyTerm.Henter` (skip clause, as `enter_fix_spec`),
     `fix_step_ok` (`fd_rel_ok d = true`).
   - Proof scripts: the `destruct (f_fix F && …)` case splits split the
     extra conjunct; `ILLazyMono` §11's `cex_mfix` gets the type `Iprod
     cex_na (Irel 0) (Irel 0)` (with `Irel 0` it is no telescope, so it
     is blocked and `cex_right` would not be `Tbot`).

## How relevance reaches the IL

Through the fixpoint type already stored in each `Ifix` component; no
new IL field, no table.  WP-B1's front end (branch `lp-B1`, `LazyFront.v`
`tr`) keeps `tProd na` as `Iprod na` and `tLetIn` as `Ilet` with the
same `aname`, strips casts, and puts no laziness marker on that spine.

## Statements (acceptance)

Unchanged in text (`ILRed.v`), re-proved under the new rule:

```coq
Theorem ihead_redex_head : forall rd glob F t u, ihead rd glob F t u -> redex_head rd F t = true.
Theorem cred_has_redex : forall rd glob F t u, cred rd glob F t u -> has_redex rd F t = true.
Corollary inormal_no_cred : forall rd glob F t u, inormal rd F t = true -> ~ cred rd glob F t u.
```

`ILLazyInv`: `twf`/`twf_atom`/`pap_ok`/`gtab_ok` unchanged in text
except the two `fd_rel_ok d = true` premises in item 4.

## Headline theorems (A2b acceptance): statements unchanged

`whnf_sound` (`ILLazySound.v:1665`), `eval_halts` (`ILLazyTerm.v:2665`),
`eval_mono` (`ILLazyMono.v:535`), `whnf_mono` (`:587`), `tlink_mono`
(`:608`), `eval_halts_c` (`ILLazyTermInst.v:80`), `halts_env_c` (`:90`):
**no statement changed**; `git diff lazy-port -- lazy/il2` touches none
of their lines (FixRel enters only through `twf`'s two premises, item 4,
and the machine's definitions).  The A2a-time deviation (the five files
out of the build) is resolved.

## Checks

- Build: `opam exec --switch=plazy-dev -- ./configure.sh local; opam exec
  --switch=plazy-dev -- make -C lazy clean; opam exec --switch=plazy-dev
  -- make -j8 lazy`: rc 0, 19 files (the 18 closure files + `EngineSpec`),
  44 s wall; warnings only.
- `grep -n "Admitted\|admit\." lazy/il2/*.v lazy/theories/*.v`: empty;
  no new `Axiom`/`Parameter`.
- `diff -r il2/theories lazy/il2` (excluding build products): differences
  in `ILRed.v`, `ILLazyMachine.v`, `ILLazyInv.v`, `ILStepCalc.v` (A2a),
  `ILLazySound.v`, `ILLazyTermBase.v`, `ILLazyTerm.v` (A2b) and
  `ILLazyMono.v` (WP-A1's split, A2b); `ILLazyTermInst.v` unchanged; `Only in il2/theories` for every
  file not moved or dropped.
- `Print Assumptions` (scratch file, `rocq c -R il2 IL2 -R
  ../utils/theories MetaRocq.Utils -R ../common/theories MetaRocq.Common`)
  of `ihead_redex_head`, `cred_has_redex`, `inormal_no_cred`,
  `fd_rel_ok_dsubst_eq`, `ILStepCalc.fix_red`, `ILStepCalc.fix_rel_dec`,
  `ILLazyInv.twf` (A2a) and `ILLazySound.whnf_sound`,
  `ILLazyTerm.eval_halts`, `ILLazyMono.eval_mono`, `whnf_mono`,
  `tlink_mono`, `eval_mono_loose_false`, `ILLazyTermInst.eval_halts_c`,
  `halts_env_c` (A2b): `Closed under the global context` (each).
- Probe (same scratch file, `vm_compute`, flags all on): `whnf` of
  `Iapp (Ifix [(_, Iprod (na r) A A, 0, Ilam (na r) A (Ictor 1))] 0)
  (Ictor 0)` is `Tblock 1 …` (unfolded) for `r = Relevant` and `Taccu
  (TAfix (Tblock 0 …) (Tpap (Tfix …) [] true)) []` (blocked) for
  `r = Irrelevant`; `redex_head` is `true`/`false` on the same terms;
  `fd_rel_ok` sees through `Ithunk (Ilet … (Iprod Relevant …))` (`true`)
  and is `false` on a type `Iatom 3`.

## For the reviewer

- The rule equals `template_fix_relevance`'s reading on B1's output
  (item 2); no other rule of `ihead`/`cred`/`redex_head`/`has_redex`
  changed (`git diff lazy-port -- lazy/il2/ILRed.v`).
- `rel_ok_binder` is the only definition that decides the non-telescope
  case; the proofs that read its `None` value are `fd_rel_ok_dsubst` and
  `fd_rel_ok_dsubst_eq`.
- The plan's A2b reviewer item "the blocked-fix case of the decoding
  lemma produces a `redex_head = false` term" has no object in the
  closure: `whnf_sound` claims a well-formed value decoding to an `ired`
  reduct, not normality (normality is WP-D3's new lemma on `tvalue`
  shapes).  What D3 needs for it is `fd_rel_ok_dsubst_eq` (A2a) plus
  `twa_fix`'s premise.
