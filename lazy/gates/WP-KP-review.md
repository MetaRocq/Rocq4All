# WP-KP review (kernel parity of the verified value engine, as integrated)

Reviewer: Fable, 2026-10-22.  Object: `lv-INT` @ 3be80e92f (branch
`lv-KP-review`, worktree `../Rocq4All-kprev`), against the plan
`WP-KP-plan.md` (1d52a545c), the packet `WP-KP.md` (A, B, C, integration
parts 1 and 2) and the base lv-V67 @ ac36bf976.  Everything below was
rebuilt and re-run here, not taken from the packet (§5).

## 1. Verdict

**Accept with changes** (none blocking).  The soundness surface is
intact: the final statements are byte-identical, the assumption lists are
the base's (36 / 40 / 41, same names), no `Admitted`, no new extraction
directive, the spec change v6.15 is nine module-type fields that are
equations (plus one implication, `decl_handle`) satisfied by both
instances with proofs, and every new operation is total and consumes no
fuel.  The plan's global acceptance (§4) is NOT fully met: `shared_let`
misses the run (12.6–12.8 vs ≤ 12) and total (17.7 vs ≤ 16) bounds, and
`mul100`/`A1` sit on their total bound (they flip over it under a
moderate load, §5.9).  The packet says so; the coordinator decides whether
that is accepted as is or carried into a follow-up.  The should-fix items
are a performance/design defect in `mkvprog` (§3.1), the missing item-7
documents (§3.2) and small things.

## 2. Blocking

None.

## 3. Should-fix

3.1 **`mkvprog` links the program three times; the cache's suspensions
run on their own δ table.**  `lazy/theories/VGInstance.v:92-96` (the
`mkvprog` notation; `ValueInstance.v` alike) passes `vlink … n P0` once
for `vp_Gon`, once for `vp_G`, and a THIRD time inside
`dc_build … (vsusp0 … (vlink … n P0))`.  The extraction keeps the three
calls (`lazy/bench/extracted/VGInstance.ml:78-83`): one extra `tlink`
per load (O(ng) slots), and, since `tlink_slot` (ILLazyMachine.v:568) is
a memoised δ thunk per constant, the declared types' suspensions unfold
constants in a table separate from `vp_G`: a constant reached both from a
cached declared type and from the goal is reduced twice, and the plan's
"one table per program" (D2, the kernel's one `Table`) does not hold for
the cache.  Pure, so no soundness issue; `vp_dc_eq` is `eq_refl` because
the expression is repeated syntactically.  Fix: bind the table once
(`let G := vlink … in mkvprog' … G eq_refl (dc_build … (vsusp0 … G))
eq_refl`, or a definition in place of the notation); `vload_eq`'s
`reflexivity` and `vp_G_vF` go through by conversion.  Measure after.

3.2 **Item 7's documents.**  The plan's item 7 lists a FINAL.md paragraph,
a VALUE_PLAN.md WP-KP note and a RESULTS-value.md section; only the GC
notes in `lazy/bench/README.md` and `RESULTS-value.md` were written.
Add them (the §4 table against the kernel and the acceptance status of
§1 belong in RESULTS-value.md; the two open items, vproj (B's item 3) and
the binary indices (A's step 0b decision), in FINAL.md).

3.3 **The acceptance misses, stated as such in one place.**  The packet
reports them but spread over three tables: shared_let run 1.58x / total
2.2x of the kernel (bounds 1.5x / 2x); type-directed overhead on mul100
1.08 ms (plan ≤ 0.3); names 48–59 % of the load (plan ≤ 25 %); A1's
load 2.94 ms (≤ 3, under a 3.0 load average; 2.93 here at 6.4).  One
paragraph at the top of the integration section should list them, with
what is planned for each (KP-L for the load, the binary-index WP for the
positive-map reads, nothing yet for the comparison layer's 2.0 ms vs the
kernel's 0.7 ms loop).

3.4 **`decl_of` forces a whole entry.**  `mk_entry` is one `Thunk`: the
first `vsame` on a handle (every head comparison reads `decl_of` on both
sides) computes the telescopes AND translates every position
(`dc_tel`), although `vsame` needs the number and `vdecl_of` the
declaration only.  Once per entry per program, so cheap on the rows
measured (11.8 % of mul100's run for the whole of VGDecl, packet C), but
on a big environment (A1: hundreds of atoms, `template_lookup` is a list
scan per entry) the entries touched only for a handle test pay the
translation.  Cheap fix without a spec change: a thunk per field
(`de_decl`, `de_tel`, `de_rec`, `de_ty`, `de_projs`) inside the entry,
`dentry_of_eq` unchanged in statement (`force_delay` per field).

## 4. Nits

4.1 `ValueDeclCache.dc_names_of` (:236) is an `EnvMap` (full kername
compares, the thing item 1 removed from the front end); A's note says it
can be `LazyIndex.index`; not visible in the profiles, left for later.

4.2 `VGDecl.vhandle_spine` (:94) is a `fix IH 1` tactic proof over
`vspine`'s structure; it mirrors `vspine` by hand (every `TA*` row).  A
later change to `vspine` must be mirrored here; a comment at `vspine`
(VGView.v:259) saying so would help.

4.3 `ValueSpec.v` header: "v6.15 (WP-KP item 2; equational only …)" —
`decl_handle` is an implication, not an equation (the Part C text says
so correctly; the header should too).

4.4 `WP-KP.md` branch B says "Base … is not the plan's merged base":
true and handled by integration, but B's measurement table (fact8 load
~5300 ms) is then only historical; a line marking the table as
superseded by part 2's would prevent misreading.

4.5 `pipeline/main.ml:44`: `set_gc_policy` reads `OCAMLRUNPARAM` only; Rocq's
`init_gc` also honours `CAMLRUNPARAM`.  Harmless (the user's runtime
parameters win either way, as Rocq's comment says, for the documented
variable).

## 5. Verified myself (all on this worktree, switch plazy-dev, -j8, shared machine)

5.1 **Build.**  `lazy/` against `../Rocq4All-v7`'s built MetaRocq (the
WP-V6a §9 recipe, absolute `-R` lines, `Makefile.rocq` regenerated):
exit 0, **3:07 wall, 3.09 GB** max RSS (base per WP-V6a: 3:00).  Pipeline
(`make -C pipeline clean all` with the same `RFLAGS`): exit 0, 1:04, 2.31
GB.  No `Admitted`/`admit` in `lazy/`, `pipeline/`, `safechecker/`.

5.2 **Statements.**  `git diff ac36bf976..HEAD -- ValueDriverLazy.v
ValueDriverEager.v safechecker/ EngineSpec.v ValueElaboration.v`: empty;
`pipeline/Driver.v`: the six comment lines of item 0 only.

5.3 **Assumptions.**  The WP-V7 §11.4/§14 probe (the executors'
`Probe.v`, re-run on my build with my `Driver.vo`): 18 lists, **36 ×8,
40 ×4, 41 ×6**; the 36 are exactly WP-V7 §2's names, the 40 = 36 + the
four `assumed_*` (prop: three `assumed_prop_*` + `assumed_guarded`), the
41 = 40 + `Driver.infinite_fuel`; every block byte-identical to the
executors' part-1 and part-2 outputs (which they diffed against
ac36bf976's).  No new axiom reaches any final theorem.

5.4 **Spec v6.15** (ValueSpec.v diff read in full): Part A adds `dref`,
`head_name`, `hkey`, `vhead_key`, `decl_term` (outside the module types);
`VALUE_OPS` gains `lookup`, `decl_of`, `tele`, `dinject`; `VALUE_ENGINE`'s
`Section Spec` gains nine `Axiom`s: `lookup_eq`, `decl_of_eq`,
`tele_ctor/ind/rec`, `dinject_tele/const/proj` are equations with
`template_lookup`/`template_*_telescope`/`inject`; `decl_handle` is the
one implication (equal handles ⇒ equal `vhead_key`, name and
constructor index only).  Nothing mentions `holds`/`decode`; no clause
is a hypothesis of a final theorem (5.2, 5.3).  Both instances export the
nine as `Theorem`s (`ValueLazy.v`/`ValueEager.v`, identical modulo module
names; `ValueDecl.v` is `VGDecl.v` under the three renames, diffed).
The driver keeps the instance comparison separate from the handle
shortcut: `template_instance_compare u u'` follows `vsame` in the
`HConst`/`HInd`/`HConstruct` rows and `vkey_same` keys constants by name
only (ValueDriverBlock.v:111-124, :646-673); `vsame_key`/`vsame_or`/
`vkey_same_eq` (ValueDriverSound.v:286-318) derive the shortcut from
`decl_handle` alone.  Sound.

5.5 **Cache at load** (ValueDeclCache.v, VGDecl.v read in full).
`vp_dc_eq` pins `vp_dc` to `dc_build` (erased Prop field; the extraction
confirms, VGInstance.ml:77-83).  `tr_nohyp_agree` (ValueDeclCache.v:95):
tables agreeing off the hypotheses (`tb_at_agree2`) give the same
`trans_at` when the leaves have no `AHyp`; branch contexts are covered
through `case_leaves`/`ctx_leaves_in`.  `dc_use_mk` (VGDecl.v:205):
in every case `dc_use P (dc_mk … k t) d env = vinject P d env t`, the
shared suspension for `env = []` being `vsusp P c []` itself
(`destruct env; reflexivity`).  So the shared thunk is the same term
`inject` would build; the only difference is OCaml's memoisation across
calls, which is pure (same fuel: the program's).  `memb0_at` re-proved
over A's `memb_at P0` via `memb_at_eq`.

5.6 **Handles.**  `vhandle` (VGDecl.v:68) follows `vspine`'s path;
`vhandle_spine`: `Some h` ⇒ the view's head is `hhead h` (so equal
handles give equal heads, universe instance included), `None` ⇒ the head
has no name.  `hnum` is injective (`2r` / `2g+1`).  Used only as the
fast path: `if vsame … then true else <old test>` at the three head
rows and in `vkey_same`; `decl_of` is also used for the declaration
(`vdecl_ind`, `HConst`'s `cb`), by the equation `decl_of_eq`.

5.7 **Item 1** (LazyIndex.v, LazyFront.v, LazyFrontFacts.v, VGInject.v
diffs read): `index`/`aset` keyed by `snd (key x)` in `IdentMap`;
`idx_find_of`'s statement unchanged; `bucket_*`/`bfind_filter` internal.
`eqb_dirpath/modpath/kn/ind` with `_iff` lemmas; `eqb_latom_iff`,
`eq_ctor_iff`, `eq_ind_iff`, `eq_proj_iff` re-proved, statements
unchanged.  `st_fold_eq` via `memo_ok` (the memo entries are members,
`st_leaf` monotone).  `lp_ix_eq` erased; `memb_at_eq`, `ix_has_of`,
`memb_at_sound` with the old conclusion.  `EnvMap` no longer in the
front end (`idx_empty`/`aset_empty` at the five sites).

5.8 **il2 diff** (ac36bf976..HEAD -- lazy/il2): ILLazyMachine.v (3a:
`tblock_pars` with `tblock_pars_eq`; 4: `mr_shape` read once in the
`Iapp` and `Ictor` rows), ILMachine.v (`mr_shape`; `mr_npars`/`mr_arity`
notations), ILLazyMono.v (one record literal), ILLazySound.v (4
`rewrite tblock_pars_eq`), ILLazyTerm.v (2).  Nothing else.

5.9 **Measurements.**  Medians recomputed from
`results/kp-int2-main.tsv` (awk, by binary × row × side, n = 5 each):
equal to the packet's §4 table to the last digit (e.g. A/mul100/vlazy
2.49 / 5.47 / 7.96; A/shared_let/vlazy 4.92 / 12.64 / 17.71;
A/A1/vlazy 2.94 / 7.02 / 9.95).  The verdict sweeps
(`kp-int2-allrows-{int1,after}.tsv`): 88 true / 10 false / 7 none /
1 timeout each, identical (row, side, verdict).  Own re-extraction:
`make -C lazy/bench coq` reproduced `extracted/` byte for byte (git
clean), `./build_harness.sh` produced a binary **identical** to the
committed `_build/harness` (`cmp`), so the packet's numbers are these
sources'.  Own run (that binary, default GC, `harness run ROW SIDE 5`,
load average 6.4; ms load / run / total): mul100 vlazy 2.48 / 5.77 /
8.25, veager 2.49 / 5.38 / 7.86; shared_let vlazy 5.18 / 13.68 / 19.07,
veager 5.01 / 14.43 / 19.45; A1 vlazy 2.93 / 7.13 / 10.05, veager 3.25 /
6.75 / 9.90.  `ROCQGC=0` mul100 vlazy: 3.55 / 17.24 / 20.81 (the GC
default is in effect).  Kernel side, the report's recipe (`change (v =
v)` after `Optimize Heap`, CONV − REFL, three pairs each, same session):
mul100 ≈ 5, shared_let ≈ 10, A1 ≈ 5 ms (report: 4, 8, 5): consistent at
`Time`'s resolution; shared_let's ratio is then 1.3–1.6x on the run.

5.10 **Tests.**  `make -C pipeline test` × 3 for `R4A_ENGINE=`, `lazy`,
`eager`: 0 failures ×9, 11.8–12.2 s each; the nine outputs with
`/usr/bin/time`'s "Ns,MKB" stripped are identical (one md5) and identical
to the executors' part-2 outputs.

5.11 **GC policy.**  `Gc.set` occurs in `pipeline/main.ml:44-48`
(skipped when `OCAMLRUNPARAM` is set) and `lazy/bench/harness.ml:222`
(default; `ROCQGC=0` opts out) only; the harness's other `Gc.` calls are
its measurement.  Driver.v's paragraph is accurate.

5.12 **vload.**  `goal_codes_eq` (VGInstance.v:176) read: `il_spine` of
`lp_code`'s spine, `undelay` by `lazy_policy`, equal to `map (vcode P0 d)
ts` by `trans_at`'s `tApp` equation; `vload_eq`/`vload_inv` statements
unchanged.

5.13 **Deviations** (plan §2 vs built), all justified in the packet and
checked: ident KEY instead of ident-first ORDER (measured: the order
alone 0.94–1.23x, the key 0.41x); 1b(i) replaced by the memo (same
runs); 1c indexes pinned by `lp_ix_eq` instead of the lstate's sets (no
closure invariant needed); `tele_*` as equations; `dinject_const/proj`
under `ctx_ok`; `decl_handle` key-only (instances compared separately,
5.4); `HConst`'s current value from `L.head P w1` (the kernel's `FFlex`
itself; `view_holds` gives it, no clause needed) instead of an `inject`;
item 3's `vproj` not done because it needs a v6.16 operation (stopped
per the rules, written up as the next spec change); item 6 deferred by
the coordinator after step 0b's measurement (1.3–2.1x unary/int on the
type-heavy rows).

5.14 **Rules.**  Fuel: `vtelescope` matches the same fuel, the new
functions are structural (`vhandle`, `st_leaves`, `il_spine`,
`eqb_*`), `dc_*` are definitions; no bound, no search.  No `Extract`
line added (grep of the diff).  `dref` outside the module types; the new
`Parameter`/`Axiom`s are inside `VALUE_OPS`/`VALUE_ENGINE` only.
