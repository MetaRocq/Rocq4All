# Where the prototype lazy value engine (evalue-on) loses against Rocq's kernel conversion

perf attribution, 2026-10-22.  Read-only on the repos.  Our side: Rocq4All-v7f1 (2592fbeb6, fix 1), lazy/bench/_build.
Rocq side: switch plazy-dev (Rocq 9.4+alpha, OCaml 4.14.2 flambda, the same compiler as the harness).
Kernel line numbers below are from the installed sources that actually ran
(`~/.opam/plazy-dev/lib/rocq-runtime/kernel/{cClosure,conversion}.ml`; /home/yannick/research/coq/kernel differs from them by a small diff, e.g. the `subs_content` type).
The machine was shared the whole time (1-min load average 6.3–9.7 on 32 threads); single runs, no perf jobs in parallel.

## 0. Bottom line

The reported "3–8x" (RESULTS-value.md: evalue-on total vs Rocq `eval lazy`) breaks down as follows (mul100, ms; the other rows have the same shape, table in §2):

| component | ours | Rocq kernel conv | measured? |
|---|---|---|---|
| total, harness default GC (the RESULTS setting) | 26.2 | – | measured |
| GC policy: OCaml default (256 KB minor heap) vs Rocq's (32 Mword minor heap, `sysinit/coqinit.ml:23`) | −11 | – | measured (ROCQGC=1) |
| load: translation + δ closure + tables (Rocq: none) | 7.1 | 0 | measured |
| run: type-directed comparison work the kernel does not do (decl lookups, telescopes, run-time injection, whnf of the type) | 2.7 | 0 | measured (call-stack attribution) |
| run: rest of the comparison layer (view/spine, vsplit, fast test) vs kernel's compare loop | 1.7 | 0.7 | measured |
| run: weak-head machine (incl. δ) vs CClosure+Esubst | 3.5 | 2.4 | measured |
| **run, Rocq GC policy / Rocq conversion** | **7.9** | **3.9** | measured |

So: about half of the gap on the bench is the harness's GC setting, then the load, which the kernel does not need at all, then the
type-directed driver.  The weak-head machine itself is within 0.9–1.8x of CClosure.  With Rocq's GC policy the run phase alone is 1.2–2.2x the kernel conversion.

## 1. Method

* **Ours.** `harness run ROW SIDE 9` (median, Gc.full_major before each run), both GC policies (`ROCQGC=1` = Rocq's).  To split load and run
  time and allocation I linked a probe against the harness's `_build/*.cmx` without changing them
  (`probe/probe.ml`; it calls the same `BenchAll.value_pre / v4_load_p / v4_run_p` as `harness`'s `v4_timed`, with Gc.full_major before each iteration
  and `Gc.quick_stat` around each phase).  perf: `perf record -F 4000 --call-graph dwarf,32768` on the probe (ROCQGC=1, mode 2 = evalue-on, 20–80 iterations).
  Samples are split into run/load by the frames on their stack (`tools/attr.py`); run samples are further attributed to the driver operation they serve
  (nearest `BenchV4Block.v*0` frame and what lies between it and the leaf: `tools/driverops.py`, `tools/tcsplit.py`, `tools/machleaf.py`).
  The perf run-phase time (samples / iterations / 4 kHz) matches the probe's wall time (mul100 8.0 vs 7.9 ms), so the stacks are not truncated in the run phase.
  Deep load stacks are partly truncated; those samples land in "other".
* **Rocq kernel conversion.** `Goal ltac:(let v := eval vm_compute in (LHS) in exact (LHS = v)). Optimize Heap. change (v = v).`
  `change` calls `Reductionops.infer_conv`, which calls `Conversion.generic_conv` (the kernel's conversion.ml on CClosure, with an evar handler; pretyping/reductionops.ml:1372).
  Same orientation and literal as the bench row: the numeral is a real `S^n O` from vm_compute (a parsed `10000` would be `Nat.of_num_uint …`, the abstract-large-number warning).
  `Optimize Heap` before each goal plays the role of the harness's Gc.full_major: with Rocq's 256 MB minor heap there is then no GC inside the conversion (perf: <4% GC in the conv phase).
  The baseline `REFL` (the same `change` on a goal `v = v`) gives the tactic overhead; kernel conv = CONV − REFL.  This agrees with the perf conv-phase time
  (samples under `Conversion.*`/`CClosure.*` / goals / 4 kHz): 3.9 / 20.4 / 18.2 / 8.4 / 4.7 ms.
  `Lemma … Qed` (kernel typechecking of the proof) was tried and dropped: its time is dominated by typechecking/hashconsing the big literal (the baseline `v = v` Qed is as slow as the real one: mul100 50 ms, fact8 300 ms).
  `eval lazy` (run_rocq.sh's measurement) was also re-measured, with `Optimize Heap` before each (column LAZYH).
* Allocation: ours from `Gc.quick_stat` per phase; Rocq's conversion = (CONV file − REFL file)/10 of `OCAMLRUNPARAM=v=0x400` totals (minor + major − promoted).

## 2. Wall times (ms, medians)

| row | evalue-on total, default GC (load / run) | evalue-eager total, default GC | evalue-on, ROCQGC=1: load / run | evalue-eager ROCQGC=1 run | Rocq kernel conv (CONV−REFL; CONV raw) | Rocq eval lazy | run ratio (ROCQGC) vs kernel | total ratio (ROCQGC) vs kernel |
|---|---|---|---|---|---|---|---|---|
| mul100 | 26.2 (10.0 / 16.1) | 25.5 | 7.1 / 7.9 | 7.2 | 4 (5) | 4 | 2.0x | 3.8x |
| fact8 | 120 (42 / 78) | 118 | 28.4 / 34.0 | 35.7 | 20 (28) | 17 | 1.7x | 3.1x |
| church_exp | 61 (16 / 45) | 56 | 13.2 / 21.9 | 18.8 | 18 (20) | 17 | 1.2x | 1.9x |
| shared_let | 55 (19 / 36) | 49 | 14.8 / 17.2 | 16.9 | 8 (11) | 8 | 2.2x | 4.0x |
| A1_fin_proofs | 26 (9 / 17) | 27 | 4.8 / 10.2 | 9.9 | 5 (6) | 3 | 2.0x | 3.0x |

Allocation (MB per run): ours run / load vs Rocq conversion: mul100 54.5 / 6.5 vs 29.5; fact8 223 / 25.6 vs 123; church_exp 108 / 10.5 vs 139;
shared_let 115 / 12.8 vs 57; A1 60 / 11.6 vs 31.  So the run allocates 1.8–2.0x the kernel's (church_exp 0.8x).  Under ROCQGC=1 the run does **0 minor GCs**
(the harness's full_major leaves a 256 MB nursery).  Under the default GC: mul100 27 minor GCs, 4.1 MB promoted; fact8 112 minor GCs, 18 MB promoted, 1 major.

evalue-eager ≈ evalue-on everywhere except church_exp/shared_let (eager −10–15% on the run; on church_exp 21% of evalue-on's run is in `unfold1`'s δ-on weak head).

## 3. Top symbols (self %, of the phase)

### Ours, run phase (probe, ROCQGC=1: no GC in the run)
* mul100: eval0 10.0, Kernames.compare 7.0, vspine 6.8, FMapPositive.find 5.7, Bytestring.cmp 3.7, mkthunks 3.0, ValueEngineView.view 2.7, vtelescope0 2.2, spec_head 2.1, template_inductive 1.7
* fact8: eval0 9.2, vspine 6.8, Kernames.compare 6.5, FMapPositive.find 5.9, mkthunks 3.1, Bytestring.cmp 3.1, vtelescope0 3.0, view 2.9, spec_head 2.6, template_inductive 2.4
* church_exp: eval0 12.6, Kernames.compare 6.3, apply0 5.1, vspine 4.7, Bytestring.cmp 4.6, FMapPositive.find 4.5, ILMachine.inth 3.1, bind_nest 2.7, enter_fix 2.4, spec_head 2.3
* shared_let: eval0 11.6, FMapPositive.find 7.3, Kernames.compare 6.4, vspine 6.2, mkthunks 3.3, vtelescope0 2.8, Bytestring.cmp 2.2, spec_head 2.2, template_inductive 2.1, LazyFront anon_fn:631 (mr_npars) 2.0
* A1: Kernames.compare 10.0, FMapPositive.find 8.9, Bytestring.cmp 5.9, eval0 5.9, vspine 4.9, Kernames.eqb 3.8, template_lookup 3.4, view 2.8, il_eqb 2.1, spec_head 1.8

Buckets (leaf symbol, run phase, ROCQGC=1):

| row | value driver/compare | IL machine | names compare | run-time translation | δ/array positive maps | Lazy.force | GC |
|---|---|---|---|---|---|---|---|
| mul100 | 33.6 | 25.9 | 13.2 | 10.5 | 5.7 | 1.7 | ~1 |
| fact8 | 35.8 | 25.6 | 12.6 | 11.2 | 5.9 | 1.4 | ~1 |
| church_exp | 26.8 | 37.9 | 13.9 | 7.3 | 4.5 | 1.7 | ~1 |
| shared_let | 31.3 | 29.7 | 11.3 | 10.7 | 7.3 | 1.5 | ~1 |
| A1 | 31.9 | 20.2 | 21.2 | 8.0 | 8.9 | 1.0 | ~1 |

Same row with the **default GC** (harness prof mul100 evalue-on, `data/ours_mul100_on.txt`): run phase GC = 46.8% (major mark/sweep/free-list 28.0, minor promotion/roots 18.4;
`caml_oldify_local_roots` alone 7.7: stack scanning, our compare/eval recursion is deep), allocating sites: mkthunks 7.8, IL.spine_acc 6.3, view 4.7, spec_head 4.1, List.rev 4.0, vspine 3.2.

### Ours, load phase (60–75% kernel-name string compares)
mul100: Bytestring.cmp 55.5, Kernames.compare 14.0, st_leaf 5.6, eq_inductive_def 4.6, iter_until 3.5, vclosure_step 3.4, Kernames.find 3.2 (fact8/church/shared_let: the same shape, Bytestring.cmp 56–58).
A1: Kernames.compare 23.2, Bytestring.cmp 9.8, IL.atoms_of 8.7, eq_inductive_def 8.0, st_leaf 7.7, Kernames.find 6.2.
Callers: `LazyFront.st_leaf ← ValueEngine.vclosure` 31–37%, `eq_ind`/`eq_ctor ← st_leaf` 19–25%, `eqb_latom ← vclosure_step` 11%.  The truncated deep stacks ("other") of the load are
`LazyFront.tr/lv/map` (translation of the 10^4–4·10^4-deep numerals) and `BenchProblems.quote_nat`.

### Rocq, kernel conversion phase (no GC in it)
* mul100: knr 9.4, knh 6.4, knht 6.0, strip_rec 5.7, caml_array_gather 4.9, clos_rel 4.3, append_stack 3.9, eqwhnf 3.7, cmp_rec 3.5, Esubst.expand_rel 3.4
* fact8: knr 10.0, array_gather 7.5, contract_fix_vect 6.8, knh 6.2, knht 5.5, [unknown] 5.5, caml_alloc_small 3.8, strip_rec 3.3, cmp_rec 3.3, clos_rel 3.1
* church_exp: knh 10.9, knr 10.9, clos_rel 7.9, knht 7.4, expand_rel 5.4, array_gather 4.0, tree_get 3.8, mk_clos 3.7, strip_rec 3.7, Esubst.get 3.5
* shared_let: knr 8.9, knht 6.7, knh 5.4, array_gather 5.0, strip_rec 4.8, eqwhnf 4.2, clos_rel 3.6, tree_get 3.1, cmp_rec 2.9, mk_clos 2.7
* A1: knr 9.1, knh 6.7, eqwhnf 4.9, strip_rec 3.7, compare_under 3.6, knht 3.5, tree_get 3.4, pure_rec 3.3, mk_clos 3.3, compare_rec 3.0

Buckets: CClosure machine 44–63%, Esubst 8–16%, conversion.ml loop 8.5–26%, names 1–6% (`caml_string_equal`/`Names.equal`), GC <4%.

## 4. Attribution side by side (run phase, ms, ROCQGC=1 vs Rocq kernel conv)

Ours by driver operation (`driverops.py`), Rocq by bucket × conv time:

| row | ours machine (whnf of terms + δ) | Rocq CClosure+Esubst | ours type-directed overhead (lookup+telescope / inject / whnf of the type) | ours rest of driver | Rocq conversion.ml loop |
|---|---|---|---|---|---|
| mul100 | 3.5 | 2.4 | 2.7 (1.2 / 1.0 / 0.6) | 1.7 | 0.7 |
| fact8 | 14.9 | 11.3 | 11.3 (5.6 / 4.0 / 1.7) | 7.8 | 2.8 |
| church_exp | 12.1 | 14.1 | 6.2 (3.5 / 1.9 / 0.9) | 3.5 | 1.5 |
| shared_let | 8.4 | 4.7 | 5.3 (2.3 / 2.1 / 1.0) | 3.5 | 1.4 |
| A1 | 3.6 | 2.7 | 4.3 (2.6 / 1.2 / 0.6) | 2.3 | 1.3 |

The machine is at 0.9–1.8x the kernel's.  The comparison layer (type-directed overhead + the rest of the driver) costs 5–7x the kernel's compare loop.

## 5. Hypotheses, ranked by size (M = measured share, G = guessed mechanism or projection)

1. **GC policy of the harness (M: ~50% of the run on the bench, 25–40% of the load).**  Default GC vs ROCQGC=1: run 16.1→7.9 (mul100), 78→34 (fact8), 45→22, 36→17, 17→10;
   load 10→7, 42→28.  With the default 256 KB nursery the memoised thunks reachable from the deep recursion get promoted, and every minor GC rescans the
   deep OCaml stack (`caml_oldify_local_roots` 5–8%; G: stack depth ~ numeral depth, through the non-tail recursion in vtelescope0/vcompare0 and eval0).  Rocq always runs under
   `Gc.minor_heap_size = 32M words; space_overhead = 120` (sysinit/coqinit.ml:23–24).  The kernel's own recursion is deep too (ccnv → convert_stacks), but it seldom meets a minor GC.
   This is not an engine problem: compare under ROCQGC=1, or run the checker inside the rocq process, where it inherits the policy.
   It also amplifies the allocation excess (#4).
2. **Load: translation + δ closure, which the kernel does not do (M: 7 / 28 / 13 / 15 / 5 ms under ROCQGC, i.e. as large as the run).**  60–75% of it compares kernel
   names as strings: `LazyFront.st_leaf` (lazy/theories/LazyFront.v:394), which keeps the leaf sets as `EnvMap` keyed by kername with `eq_ind`/`eq_ctor`/`eqb_latom` buckets,
   called for every leaf occurrence in `ValueEngine.vclosure`/`vclosure_step` (lazy/theories/ValueEngine.v:154,170).  Every `S` of a 40320-layer numeral costs a
   full `Kernames.compare` → `Bytestring.cmp` of `Corelib.Init.Datatypes.nat`.  The rest is the eager term→il translation of the goal (`LazyFront.tr`/`lv`) and building positive-map tables.
   Kernel: no load.  A constant's body is turned into an fconstr on first δ, in O(1) (`Table.lookup` cClosure.ml:459, then `mk_clos` cClosure.ml:332 on the constr itself),
   and names compare by hash/pointer (`Ind.CanOrd.equal`, conversion.ml:706).  The goal is interpreted straight from `constr` (knht, cClosure.ml:1488).
   (G) Interning kernames to ints once (or comparing hashes first), and deduplicating leaves per distinct (kername, univs) rather than per occurrence, would remove most of it.
   The numeral translation is inherent to a translating design unless done lazily.
3. **Type-directed comparison: per constructor layer, a declaration lookup, a term-level telescope and a run-time injection (M: 28–43% of the run = 2.7 / 11.3 / 6.2 / 5.3 / 4.3 ms).**
   The V4 block, and the verified `ValueDriverBlock.v` (same structure, so this carries over to vlazy), compares at a type, at every `S` layer:
   * `vcompare` (lazy/theories/ValueDriverBlock.v:413–433): `vreduce` of the type `A`, `L.view` twice (`vplain`, then the match), then on `HInd` a `template_inductive declarations i` to test for an η-record.
   * `vneutral` HConstruct (ValueDriverBlock.v:597–603): `template_constructor declarations i k`, then `template_constructor_telescope` (safechecker/theories/TemplateConversion.v:364:
     `subst` of `template_inductive_subst` + `subst_instance` on the constructor's type, term-level, rebuilt every time).
   * `vtelescope` (ValueDriverBlock.v:455–470): `L.inject` of each declaration's type, i.e. `ValueEngine.vinject` (ValueEngine.v:248), which reruns `leaves_acc` + `forallb leaf_in` (string-compared
     table lookups, ValueEngine.v:234) + `trans_at` (term→il translation) + `mkthunk`; then `vcompare` of each argument at that injected type (which reduces it again).
   * `template_lookup` (TemplateConversion.v:52) is a **linear scan of the global environment comparing kernames as strings**, done 2x per constructor layer.
     It is 21% of A1's run (bigger environment: Vector/Fin/…), and 10% of mul100's.
   Split for mul100 (% of run): template_constructor 5.5, template_inductive (η check) 4.7, constructor_telescope 4.6, inject leaves+leaf_in 4.6, inject trans_at 4.2, inject mkthunk 3.2, whnf of the type 7.1.
   Kernel: untyped.  For FConstruct vs FConstruct it checks `Int.equal j1 j2 && Ind.CanOrd.equal`, `UVars.Instance.is_empty` and goes straight to `convert_stacks` on the argument arrays
   (conversion.ml:700–709); η for records only on a head mismatch (`eta_expand_ind_stack`, conversion.ml:656/674/727); `lookup_mind` only for polymorphic instances (conversion.ml:710).
   (G) Projection: if the telescope and type work were cached per constructor (the telescope injected once per program, as ValueEngine already memoises the declared types) and the lookups
   were O(1), the run would drop to roughly mul100 5.2, fact8 23, church 16, shared_let 12, A1 6 ms, i.e. 1.0–1.5x the kernel.
4. **Kernel names compared as strings everywhere (M: 11–21% of the run, 60–75% of the load).**  This overlaps #2 and #3; in the run it also covers the table accessors
   `tb_atom` (LazyFront.v:425, extracted LazyFront.ml:586: `EnvMap` lookup + bucket scan with `eqb_latom` = `reflect_kername` + universe-list equality) called from `vinject`/`tr` at run time.
   Kernel: `KerName` carries a precomputed hash and compares by pointer first; `caml_string_equal` is 2–3% of its conversion.
5. **The comparison layer's view/spine and list plumbing (M: driver's own work 16–23% of the run = 1.7–7.8 ms vs the kernel's whole loop 0.7–2.8 ms).**
   `ValueEngine.vspine` (ValueEngine.v:487) flattens the accumulator into a fresh `vfr` list on every inspection.  For a `Tblock` it **re-allocates thunks for the ghost
   parameters** (`mkthunks … (tblock_pars np bt)`, which re-walks `spine bt`), then `++ fs`.  `ValueEngineView.view`/`spec_head`/`map` rebuild a view on each `L.view`; `vsplit_args (vnorm K)`.
   Kernel: `knh` returns `(fconstr, stack)` and a constructor's arguments are already an array (`FConstruct of pconstructor * fconstr array`, cClosure.ml:88; `strip_update_shift_absorb_app`).
   These are also the largest allocating sites under the default GC (view 4.7, spec_head 4.1, vspine 3.2, List.rev 4.0, IL.spine_acc 6.3 % of the run).
6. **Machine: per-step metadata lookups through positive maps and closures (M: 4.5–8.9% `FMapPositive.find` + 1–2% `pt_get` + 1–3% table-closure frames).**
   * At every constructor application `eval` (lazy/il2/ILLazyMachine.v:301–307) runs `ctor_head` (spine walk), then `spine_len t` (second walk), then `mr_npars r` and `mr_arity r` twice.  These are closures
     (`lazy_mreadings`, LazyFront.v:461; extracted LazyFront.ml:630–631) over `arr = PositiveMap.t` (lazy/theories/LazyIndex.v:36–46): O(log n) tree walks with `Pos.of_succ_nat`.
   * At every case: `iota_br` (ILLazyMachine.v:260) does `cr_ind`/`cr_c` (positive maps again) and `has_let ctx` (ILLazyMachine.v:347), scanning the branch context every time.
   * At δ: `gget` = `pt_get` on a positive trie (ILLazyMachine.v:173–201).
   Kernel: constructor arity is in `ci_cstr_nargs`/the fconstr array; δ is `Table.lookup` (a Hashtbl on table_key, cClosure.ml:374–461) and is memoised in place.
   (G) Arrays indexed by int (or stored in the il node at translation) would make these O(1).
7. **Allocation per suspension (M: run allocation 1.8–2.0x the kernel's; G: per-thunk words).**  `mkthunk` (ILLazyMachine.v:413) builds `Tthunk (((None,p),e), lazy (fun _ -> …))`:
   the Tthunk block, two tuples, a closure capturing n,G,p,e, and the Lazy block, ~17 words.  The kernel's `mk_clos` (cClosure.ml:332) is `{mark; term = FCLOS(t,e)}`, ~6 words, updated in place via
   `Zupdate`/`update` (cClosure.ml:123, 282).  `Lazy.force` itself is cheap (`CamlinternalLazy.force_lazy_block` 1.0–1.7% self).  So "Lazy.t vs mutable fterm" costs space
   (and GC under the default policy), not force time.  Also `apply` on `Taccu a old` does `old ++ args` (ILLazyMachine.v:464): quadratic on long spines (G: not hot on these rows).
8. **Fixpoint entry re-derives static facts (M: 0.7–2%).**  `enter_fix`/`grabrec` (ILLazyMachine.v:509–540) evaluate `fd_rel_ok d` (lazy/il2/ILRed.v:138: walks the fix type's telescope) twice
   per entry, plus `nth_error mfix i`, `length all` (several times), `treplace`, and a fresh `tfix_env_from` list (ILLazyMachine.v:128).
   Kernel: `contract_fix_vect` (cClosure.ml:1075) also builds the substitution per unfolding (1–7% of its time), but relevance is precomputed.
9. **Not a cause.**  List-based environments: `ILMachine.inth` + `nth_error` are 1–4% of the run, while the kernel spends 8–16% in Esubst (`expand_rel`/`tree_get`).
   Numerals: unary = int (already measured).  Extraction artefacts: `caml_apply2/3` ~2% (indirect calls through the functor parameter `L` and the record-of-closures tables);
   fuel tests and `Obj.magic` are free.  The mutual block `eval/mkthunk/mkthunks/apply` is extracted four times (ILLazyMachine.ml:251, 526, 801, 1076: four copies of eval0), which costs code size only (G: icache, not visible).

## 6. Files
* Rocq inputs: `K_*.v` (Qed, dropped), `C_*.v`/`H_*.v` (change; H = with Optimize Heap, CONV/REFL/LAZY/LAZYH), `P_*.v` (perf), `A_*_{conv,refl}.v` (allocation), `hdr.v`, `BenchDefs.v` (copy of lazy/bench/BenchDefs.v).
* Ours: `probe/probe.ml` (+ binary).
* attributions (raw perf.data, ~16 GB, deleted after analysis; rerun with the commands of §1): `data/{probe,rocq}_<row>.txt`, `data/ours_<row>_on_rgc.txt` (harness prof, ROCQGC=1), `data/ours_mul100_on.txt` (harness prof, default GC).
* Tools: `tools/attr.py`, `tools/driverops.py`, `tools/tcsplit.py`, `tools/machleaf.py`, `tools/callers.py`.
