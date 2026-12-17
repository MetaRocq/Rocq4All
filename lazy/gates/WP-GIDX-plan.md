# WP-GIDX plan: binary table indices in the verified value engine (WP-V7 step 7, re-planned on lv-INT + A)

Planner: Fable, 2026-10-22.  Base for execution: **lv-INT after the merge of lv-KP-A**
(this plan was written against lv-INT 1270a34b4 = V7 + V6a + fixes + declared-types closure + HLevel
fix + KP-C + KP-B + vload, read together with lv-KP-A 5f2097b4d; line numbers below are lv-INT's unless
marked "(A)").  Executors: Opus (two, §7).  Reviewer: Fable.  Switch plazy-dev.  Nothing pushed.
Inputs: WP-V7-plan.md step 7 and §0 F5; WP-V7.md §8, §12–§14; WP-KP-plan.md step 0b / item 6;
WP-KP.md (A) "step 0b"; the WIP `lv-V7-gidx-wip` 7f2414056.

User rules (binding): no OCaml `int`, no zarith/bignum, no new extraction directive; the indices become
a proved binary type in Rocq; fuel stays `nat`, consumed by matching only; no fixed bounds; the final
statements and the assumption counts (36/40/41) unchanged; close to the kernel / il2; proofs over
hypotheses.  De Bruijn indices, depths, levels, arities stay `nat` (§1 F4 says what the measurement
must show before that is revisited).

## 0. Verdict in one paragraph

Do it, as ONE index type for ALL FIVE tables (atoms, constructors, inductives, instances,
projections), not atoms only as the WIP did: the probe (§1 F1) shows that on the type-heavy rows the
unary cost sits in `Pos.of_succ_nat` + `Pos.succ` (31 % of D_pfilter's run) called from the
CONSTRUCTOR readings (`cr_ind`/`cr_c` in `iota_br`, `mr_shape` at every constructor spine) as much
as from `gget`/`tb_atom_of`, and in `Nat.eqb` on inductive-table indices (`iota_br`, 7 %).  The type
is `gidx := positive` (`lazy/il2/GIdx.v` of the WIP, reused verbatim, §2).  The WIP's il2 part is
reused through a 3-way apply and extended to the other four kinds; its lazy/theories part is redone
by hand with the WIP as reference (A rewrote LazyIndex/LazyFront; 20 of its 29 theory hunks no longer
apply).  One spec touch: the handle type of `decl_of` (`nat` → `positive`, ValueSpec.v:493, §2.6);
no clause changes.  5–7 executor-days, 3–4 days wall with two executors (§7, §8).

## 1. Findings the plan rests on

F1. **Probe (this plan, 2026-10-22): where the unary run goes.**  `perf record -e cpu-clock` on the
step-0b binaries (`../Rocq4All-kpA/lazy/bench/_build-unary/harness`, built 17:06 at 6bdaeca89 =
lv-V67 + item 0, i.e. before A/B/C; copies run from the scratchpad, `prof ROW vlazy N`, flat
`--no-children -g none`; the lv-INT run phase has since gained C's `mr_shape` read per constructor
spine and the declaration cache, both `arr_get`s, so the attribution holds a fortiori):

| row (unary) | BinPos.succ | BinPos.of_succ_nat | PeanoNat.eqb | FMapPositive.find | eval0 | inth |
|---|---|---|---|---|---|---|
| D_pfilter | 19.0 % | 11.7 % | 6.9 % | 6.5 % | 15.1 % | 3.4 % |
| E2_tauto | 14.5 % | 7.9 % | 4.3 % | 5.7 % | 13.3 % | 2.6 % |
| A1_fin_proofs | 7.4 % | 6.0 % | 1.3 % | 4.6 % | 2.3+1.6 % | — |
| A2_fin_proj | 7.3 % | 5.6 % | 1.7 % | 5.0 % | 3.4+1.8 % | 1.2 % |
| D_pfilter (int) | — | — | — | 13.5 % | 21.7 % | 6.2 % |

Callers (`--call-graph dwarf`, D_pfilter): `of_succ_nat` ← the `get_or` closures of `lazy_readings`
(`cr_ind`/`cr_c`, LazyFront.v:448-449, from `ILLazyMachine.iota_br` :268-275) and of
`lazy_mreadings` (`mr_shape`, :462-463, from `eval`'s `Iapp`/`Ictor` rows :314, :338), `gget` (:209,
from `eval`'s `Iatom` row :298) and `tb_atom_of` (:437); `PeanoNat.eqb` ← `iota_br` :270
(`Nat.eqb (cr_ind trd (tctor_r sc)) (ci_ind_i ci)`: two TABLE indices compared in unary).  `succ`
is `of_succ_nat`'s own loop (a binary `Pos.succ` per unary step).  Together 31–38 % of the unary run
on D_pfilter/E2, 13–15 % on A1/A2 (where names, item 1's object, were the rest).  So: the indices of
the constructor, inductive and atom tables are the cost; the atom indices alone (the WIP's scope)
would leave `iota_br`/`mr_shape` as they are.

F2. **What the int yardstick measures.**  `BenchExtract.v:71-77` maps `nat`, `positive`, `N`, `Z` to
`int` (plus the `Nat.*`/`Pos.*` constants :40-110); `gen_unary.py` strips exactly those for the unary
build.  So the int build also has O(1) de Bruijn / arity / level arithmetic that this WP does not
touch.  After step 7 the expected residual (F1 arithmetic: `eval0`'s inlined `Nat.eqb (spine_len t)
(np + ar)` :317, `tctor_n`'s `np + length fs` :117, `iassum`, `itele_binder`, `fd_rel_ok`, `length`,
`app`, `inth`) is 10–25 % of the run on D_pfilter/E2 by F1's numbers: estimated run ratios after the
indices alone ≈ 1.3x D_pfilter, 1.3x E2, 1.15–1.2x A1/A2.  The ~1.1x goal therefore needs step 6
(§6), which stays inside il2's machine rows and does not change any representation.

F3. **The sites on lv-INT (re-grepped; counts are textual hits of the index words per file).**
il2 (46 `Iatom`/`TAid`, ~330 constructor/projection-index hits): IL.v (22), ILLazyMachine.v (29+23),
ILRed.v (40), ILMachine.v (22), ILDecode.v (16+20), ILLazySound.v (63+57), ILLazyTerm.v (51+61),
ILLazyTermBase.v (29+35), ILLazyInv.v, ILLazyMono.v, ILStepLemmas.v, ILStepCalc.v, ILInv.v,
ILLazyOrd.v, ILLazyDecode.v, ILLazyTermInst.v; ILHeap.v and Thunk.v untouched.
lazy/theories (220 `Iatom`/`TAid` hits in 37 files, 129 `lp_ng`): the front end (LazyIndex,
LazyFront, LazyFrontFacts 79, LazyFrontTotal 33, LazyFrontOk 9, LazyReflect 44, LazyReadback 12,
LazyReadbackTrans 18, LazyReadbackFacts 8, LazyReadbackWhnf 21, LazyEngineFrag 24,
LazyEngineProofs 10), the shared value files (ValueDepth 24, ValueOrigin 19, ValueCofix 24,
ValueUnfold 19), the two engine mirrors (VG* 13.0 kloc, Value* 10.4 kloc: Instance, Ops, View,
Steps, Whnf, Inject, Unfold1/Unfold, Decl, ClosHolds, Frozen, ViewHolds 88 each, LoadTotal,
PlugHolds, HeadFixed, Idem), ValueDeclCache (7), the driver block (ValueDriverBlock.v:112-116
`vsame`), the prototype (ValueEngine 49, ValueEngineView 11, ValueDriver 20, EngineDriver*).
Not touched: ValueSpec.v's clauses, ValueDriverSound*/Complete*/Verdict (0 hits; the `Nat.eqb r r'`
at ValueDriverSoundB.v:779 / CompleteC.v:326 is a fixpoint `rarg`), ValueElaboration.v (0),
safechecker/, pipeline/ (no numeral directive, Driver.v:80-115), the bench rows (Template terms).
The exact definition-level list is §3.

F4. **De Bruijn stays `nat`.**  `Irel i`/`inth` (ILLazyMachine.v:297; 3.4 % unary vs 6.2 % int =
the same absolute time), `enough`/`rev_firstn`/`treplace` (:158-176, list walks already), the
driver's `HLevel l` keys (ValueDriverBlock.v:73-75, :641), depths `d - #|vp_ctx P|`: unchanged, as
the V7 plan said.  The measurement that would reopen it: after step 7 + 6, a row still ≥ 1.15x with
`inth`/`Nat.*` on levels ≥ 5 % of its run (§6 step 7's gate).

F5. **The spec's one index.**  `VALUE_OPS.decl_of : prog -> value -> option (nat * global_decl)`
(ValueSpec.v:493): the `nat` is the HANDLE (ValueSpec.v:480-485: "a number equal for two values
only if their heads have equal keys", `decl_handle` :1200-1203).  The instances compute it as
`hnum h` (VGDecl.v:45, ValueDecl.v:45: `HdCtor r => 2*r | HdAtom g => S (2*g)`), the driver compares
with `Nat.eqb` (`vsame`, ValueDriverBlock.v:112-116) on every constant/inductive/constructor head
pair.  With `gidx` handles, keeping `nat` here would cost `gidx_to_nat` (O(r)) per comparison.  The
type becomes `positive` (`hnum h := HdCtor r => xO r | HdAtom g => xI g`, injective in one `congruence`
step); the two axioms' texts are unchanged (the type of `r` is inferred).  This is the only line of
ValueSpec.v that changes (plus its comment); it is listed for the review as a spec delta.

F6. **The WIP (7f2414056, on bfb10786b).**  il2: 16 files, +213/−92, atoms only, "building on its
own"; `git apply --check` of its il2 diff on lv-INT: 12 of 17 files apply, conflicts in ILLazyInv.v,
ILLazySound.v, ILLazyTerm.v, ILLazyTermBase.v, ILLazyTermInst.v (C's 3a/4 touched them: `mr_shape`).
lazy/theories: 29 files, +403/−227; 10 fail on lv-INT (LazyEngineProofs, LazyFrontTotal,
LazyReadbackFacts, VGFrozen, VGIdem, VGWhnf, ValueFrozen, ValueIdem, ValueUnfold, ValueWhnf) and
its LazyIndex/LazyFront hunks are against the pre-A EnvMap version; it added `gindex`/`garr` as COPIES
next to `index`/`arr` (atoms only) — not wanted now that all tables move (§2.3).  Reuse: §4.

F7. **Build facts.**  Full `lazy/` build 2 min 15 s (-j8) per WP-KP.md "Build notes"; the bench's
`make coq` 3–4.5 min, `./build_harness.sh` (int) and `UNARY=1 ./build_harness.sh` (unary, after
`make -C lazy/bench unary`, Makefile:35-41); `ulimit -s unlimited` before any harness run; perf
needs `-e cpu-clock` here (`perf_event_paranoid = 2`, the default event fails).

## 2. Design

### 2.1 The type and its library: `lazy/il2/GIdx.v` (the WIP's file, verbatim, +3 lemmas)

`gidx : Set := positive`; `gidx_first = xH`; `gidx_succ = Pos.succ`; `gidx_eqb/ltb/leb = Pos.eqb/ltb/leb`;
`gidx_of_nat n := Pos.of_succ_nat n` (construction only); `gidx_to_nat g := Nat.pred (Pos.to_nat g)`
(proofs only); `gidx_seq n` (the first `n` indices, by `gidx_succ`, no conversion); `gidx_add_nat g k`
(walks `k`: binder levels past the table, `k` a depth); `gidx_diff g h : nat` (binary `N.sub`, then
`N.to_nat` of a depth-sized number).  Lemmas: `gidx_to_of`, `gidx_of_to`, `gidx_to_nat_inj`,
`gidx_to_nat_succ`, `gidx_to_nat_first`, `gidx_eqb_spec`/`ltb_spec`/`leb_spec` (as `Nat.*` on
`gidx_to_nat`), `gidx_of_nat_succ`, `gidx_seq_spec` (= `map gidx_of_nat (seq 0 n)`), `gidx_to_nat_add`,
`gidx_diff_spec`, `gidx_ltb_of_nat` (move it here from the WIP's IL.v:727).  Add: `gidx_eqb_refl`,
`gidx_eqb_eq : gidx_eqb g g' = true <-> g = g'`, `gidx_seq_length`, `In_gidx_seq : In g (gidx_seq n) <->
gidx_to_nat g < n`.  Extraction: `positive` is Rocq's inductive in the pipeline (Driver.v:80 imports
no numeral directive); in the bench's int build it is `int` (BenchExtract.v:73), which is the
yardstick.  Lookups: `pt_get G g` directly (ILLazyMachine.v:186), `PositiveMap.find g` directly
(LazyIndex); comparisons O(log).  Conventions (the WIP's, kept): **ranges are stated in `nat`
through `gidx_to_nat`** (`gidx_to_nat g < k`, so `lia` keeps working: no `positive` arithmetic in
statements); `gidx_of_nat` appears in definitions only where a table is built (once per entry or
once per load); `gidx_to_nat` never in a definition.

### 2.2 il2: the IL, the machine, the calculus

- `IL.v`: `Iatom : gidx -> il` (:39), `Ictor : gidx -> il` (:44), `Iproj : gidx -> il -> il` (:47),
  `cinfo.ci_ind_i : gidx`, `ci_inst_i : gidx` (:30, :33; `ci_npar_i : nat` stays), `atoms_of : il ->
  list gidx` (:610), `iscoped (ng : gidx) (n : nat)` (:722: `gidx_ltb g ng`), `Hatom` (:65); the
  comment :17.
- `ILRed.v`: `readings` (:38-44): `cr_ind : gidx -> gidx`, `cr_c : gidx -> nat` (constructor NUMBER,
  `nth_error brs`: stays `nat`), `pr_ind : gidx -> gidx`, `pr_npars/pr_arg : gidx -> nat`; `flags`'s
  `f_delta : gidx -> bool`, `f_proj : gidx -> bool` (:46 ff.); `glob_below (glob : gidx -> il)` (:503)
  stated as `gidx_to_nat g' < gidx_to_nat g`; the calculus's `Ictor r`/`Iproj p` rules (40 hits).
- `ILMachine.v` (the heap machine; proofs and `mr_rd` readings only): `Oblock : gidx -> …` (:112),
  `mreadings.mr_shape : gidx -> nat * nat` (:202), `ctor_view` (:337), `Ictor r` rows (:502, :508).
  Its `il_rt_fuel` (:439, `Pos.to_nat (ih_next h)`) is not on the value engine's path: untouched.
- `ILLazyMachine.v`: `Tthunk`'s ghost `option gidx` (:74), `Tblock : gidx -> nat -> …`, `TAid : gidx`
  (:94), `TActor : gidx` (:95), `TAproj : gidx -> tvalue` (:99), `tctor_r : tvalue -> gidx` (:114,
  default `gidx_first`), `tctor_n` (:116-117), `tctor_view : option (gidx * nat)` (:119), `gget/gset` keyed directly
  (:209-210), `ctor_head : il -> option gidx` (:221), `iota_br` (:268-275: `gidx_eqb (cr_ind trd
  (tctor_r sc)) (ci_ind_i ci)`), `proj_fires (p : gidx)` (:278-279: `gidx_eqb … (pr_ind trd p)`),
  `eval`'s rows (:298 `Iatom`, :312-338 `mr_shape mr r`, :338 `Ictor r`), `tlink_slot (gcode : gidx ->
  il) … (g : gidx)` and `tlink … := fold_left … (gidx_seq ng) PLeaf` (:568-574; `ng : nat` stays a
  count).  No arithmetic on `g`/`r` remains in the machine.
- Proof files: statements `g < k` become `gidx_to_nat g < k` (`acode`, ILLazyTermBase.v:208;
  `gget_tlink_lt/some/prefix` :252-259; `tlink_slot_ok`, ILLazySound.v:1713; the `Gk`/`HB`/`HH`
  family of ILLazyTerm.v, as the WIP did); `gget_gset` (ILLazyInv.v:157) by `gidx_eqb_spec`;
  `Nat.eqb_spec` on indices becomes `gidx_eqb_eq`; inductions over `seq 0 k` on the linker become
  inductions on `k` with `gidx_seq`'s unfolding (`gidx_seq (S k)` is not a snoc: the WIP's
  `tlink_ok` proof uses `gidx_seq_from` and `gidx_to_nat_succ`; reuse it).  `ILDecode`/`ILLazyDecode`
  (the decoders read `Ictor r` through `cr_*`): type changes only.

### 2.3 LazyIndex: `arr` and `index` move to `gidx` IN PLACE (no copies)

- `arr_fill m (i : gidx) l` (A: :61-72) with `PositiveMap.add i`, `gidx_succ i`; `arr_of l :=
  arr_fill … gidx_first l`; `arr_get a (g : gidx) := PositiveMap.find g a`; `arr_get_of : arr_get
  (arr_of l) g = nth_error l (gidx_to_nat g)` (the WIP's `garr_get_of` proof, :49-60 of its
  LazyIndex, with `garr` renamed back to `arr`).
- `index` (A: IdentMap-keyed, :98-170): buckets `list (A * gidx)`, `idx_fill m (i : gidx) l`,
  `bfind : … -> option gidx`, `idx_find : index -> A -> option gidx`, `enum (i : gidx) l`;
  `idx_find_of : idx_find (idx_of l) x = if existsb (eqa x) l then Some (gidx_of_nat (index_of eqa x
  l)) else None` (the WIP's `gbfind_enum` proof, `gidx_of_nat_succ`).  `aset`/`ladd`/`linv`/`msort`
  (A: :170-270): membership only, untouched.  `ix_has` (A, LazyFront.v:487) ignores the position:
  untouched.
- Every array in the tree is one of these: `lazy_tables`' five `arr_of`/`idx_of` (LazyFront.v:425-441),
  `lazy_readings`' `ci`/`pi` (:444-452), `lazy_mreadings`' `mi` (:458-463), `mk_lazy_prog`'s
  `bodies`/`gcodes` (:840-844), `dc_build`'s `dc_ctors`/`dc_atoms` (ValueDeclCache.v:242-248: `map …
  (gidx_seq #|l_ctors …|)`, `(gidx_seq (lp_ng P0))`), `dc_entry`'s two `arr_get` (:251-255).

### 2.4 LazyFront: tables, program, checks, translation

- `tables` (:356-367): `tb_atom : latom -> gidx`, `tb_ctor : … -> gidx`, `tb_ind : … -> gidx`,
  `tb_inst : … -> gidx`, `tb_proj : … -> gidx`, `tb_*_of : gidx -> …`.  `lazy_tables` (:425-441):
  `n := gidx_of_nat (length (l_atoms Ls))` (the off-table atom, once per load; `iscoped` then fails
  as before), the other defaults `gidx_first` (was `0`), `find_or … (d : gidx)`, `get_or (g : gidx)`.
- `lazy_readings` (:444-452), `lazy_mreadings` (:458-463): `get_or` over `gidx`; defaults `(gidx_first,
  0)` / `(gidx_first, 0, 0)`.  `cinfo` built at :486 (`tb_ind`, `tb_inst`).
- `trans_at` (:539-572): `Iatom (tb_atom …)`, `Ictor (tb_ctor …)`, `Iproj (tb_proj …)`; the declined
  `Iatom 0` (:540) becomes `Iatom gidx_first` (the WIP; it is any index: `lazy_checks` already
  refuses a declined leaf through `st_bad`).  `tRel k`/`AHyp (k - d)` (:539, :241, :294): `nat`.
- `lazy_prog` (:796-808; A: :871-884): `lp_ng : nat` KEPT (129 proof mentions stay), plus `lp_ngi :
  gidx` and the erased field `lp_ngi_eq : lp_ngi = gidx_of_nat lp_ng` (A's `lp_ix_eq` pattern, :883);
  `lp_body/lp_gcode/lp_glob : gidx -> …` (:803-805).  `mk_lazy_prog` (:834-848) fills `(gidx_of_nat
  ng) … eq_refl`.  Decision over the WIP: the equation field, so consumers never unfold the
  construction to relate the two.
- `lazy_checks` (:819-826): `iscoped ngi 0 code`, `go (g : gidx)` with `gidx_succ`, `forallb (fun g'
  => gidx_ltb g' g) (atoms_of c)` (the WIP :616-623).  `lazy_flags (body : gidx -> …)` (:811-812).
- Facts (LazyFrontFacts.v): `tb_atom_mem a : In a l -> tb_atom tb a = gidx_of_nat (index_of …)`
  (:184), `tb_atom_lt : gidx_to_nat (tb_atom tb a) < length l` (:187), `tb_atom_notmem` (:190),
  `tb_*_of_nth g : … = match nth_error l (gidx_to_nat g) …` (:193-199), `po_atom_of/lt/idx` (:808,
  :864, :867), `po_body_eq g : lp_body P g = if Nat.ltb (gidx_to_nat g) (lp_ng P) …` (:881) — all by
  `arr_get_of`/`idx_find_of` + `gidx_to_of`.  LazyFrontTotal/Ok/Env/Raw/Wf: signatures (`glob : gidx
  -> il`, `body : gidx -> option term`) and the same rewrites.

### 2.5 The engines (both mirrors, same edits)

- Levels past the table (the machine's fresh variables): `vfresh P d := Taccu (TAid (gidx_add_nat
  (lp_ngi P0) (d - #|vp_ctx P|))) []` (VGInstance.v:229-230; ValueInstance.v); `vfresh_args` unchanged
  (VGInject.v:260).  `atom_view` (VGView.v:192-204): `if gidx_leb ngi g then (HLevel (nctx + gidx_diff
  g ngi), …)`; `vhead_val` (VGSteps.v:261-283): `if gidx_leb ngi g`; `tb_at T (ng : gidx) k`
  (ValueDepth.v:238-247: `gidx_add_nat ng (k - 1 - j)`, `gidx_ltb g ng`, `gidx_diff g ng`; its lemmas
  :265-275 as in the WIP's ValueDepth hunk; `Hng/Hbody` :302-305 via `gidx_to_nat`); ValueOrigin.v's
  `tbd` (:546), `Hng/Hbody` (:542-543, :1032-1033), `ifl_atom` (:790); ValueCofix.v:353.
- `case_info_of` (VGView.v:209-210), `hhead` (VGDecl.v:56-65), the readback (LazyReadback.v:126-127
  `TAid g => Iatom g`, `TActor r => Ictor r`; `decode`'s `Nat.ltb g ng` → `gidx_ltb g ngi`):
  type changes.
- Handles: `hdl := HdCtor (r : gidx) | HdAtom (g : gidx)` (ValueDeclCache.v:135); `hnum : hdl ->
  positive := HdCtor r => xO r | HdAtom g => xI g` (VGDecl.v:45, ValueDecl.v:45; `hnum_inj` by
  `congruence`); `vdecl_of : … option (positive * global_decl)` (:166).  `dcache` (ValueDeclCache.v:
  225-255): §2.3.
- The `ng` abbreviations (VGView.v:141, :605; VGSteps.v:255; VGDecl.v:53) get a sibling `ngi`;
  hypotheses `tb_atom T a < ng` (VGView.v:608, ValueOrigin.v:542) become `gidx_to_nat (tb_atom T a) <
  ng`.  Section variables `glob/body : gidx -> …` (VGInstance.v:298-301, VGOps.v:91-94, and the Value*
  mirrors).  `memb_at` (VGInject.v:43-56; A: through `ix_has`): unchanged.
- The spec and the driver: ValueSpec.v:493 `decl_of : prog -> value -> option (positive *
  Ast.Env.global_decl)` (F5; comment :480-485 adds "a `positive`"); `vsame` (ValueDriverBlock.v:112-116)
  `Pos.eqb r r'`.  `VALUE_OPS`'s other types, every clause, `vhead`/`vframe` (:281, :322), `dref`
  (:367-369; `DProjTy w (p : nat)` is the projection NUMBER), `HLevel (l : nat)` (:295): unchanged.

### 2.6 What is deliberately not changed

De Bruijn/depth/level/arity `nat`s (F4); `cr_c`, `pr_npars`, `pr_arg`, `ci_npar_i`, `fd_rarg`,
`Ifix _ i`, `Tblock _ np`, `TAproj`'s value; fuel (ILLazyMachine.v:291-296, `{struct fuel}`;
`front_bound`'s chunks, LazyFront.v); `lp_ng : nat`; the spec's clauses; every extraction
directive (BenchExtract.v's `positive → int` stays: it IS the yardstick; `gen_unary.py` strips it);
`ILHeap.v`, `Thunk.v`; safechecker/, pipeline/.

## 3. The site list (definitions; proofs follow their files)

il2: IL.v:30,:33,:39,:44,:47,:65,:610,:722-723 · ILRed.v:38-44, flags (:46 ff.), :503, the `Ictor`/
`Iproj` rules · ILMachine.v:112,:200-203,:337,:502,:508 · ILLazyMachine.v:74,:94-95,:99,:112-119,:186,
:209-210,:221,:268-279,:298,:312-338,:568-574 · ILDecode.v / ILLazyDecode.v (ctor/proj readers) ·
ILInv.v, ILLazyInv.v:34,:157 · ILStepCalc.v, ILStepLemmas.v · ILLazyTermBase.v:208,:252-259 ·
ILLazyTerm.v:51,:55 · ILLazyTermInst.v:62-69 · ILLazySound.v:1713 · ILLazyMono.v, ILLazyOrd.v, ILLazyTermInst.v.
front end: LazyIndex.v (A) :61-72,:98-170 · LazyFront.v:356-367,:396-411 (keys: unchanged),
:417-421,:425-441,:444-452,:458-463,:486,:539-572,:796-848 (A: tables :383, `ix_has` :487, lazy_prog :869-884, lazy_checks :894, mk_lazy_prog :906) ·
LazyFrontFacts.v:184-199,:808-881 · LazyFrontTotal.v, LazyFrontOk.v (signatures) · LazyReflect.v:489
(`trv`) + 43 · LazyReadback.v:126-127 and `decode` · LazyReadbackTrans/Facts/Whnf · LazyEngine.v (1),
LazyEngineProofs.v, LazyEngineFrag.v (the prototype's atom table).
shared: ValueDepth.v:238-247,:265-275,:302-305 · ValueOrigin.v:542-546,:790,:1032-1033 ·
ValueCofix.v:353 · ValueUnfold.v (signatures) · ValueDeclCache.v:135,:225-255.
engines: VGInstance.v:229-230,:298-301 / ValueInstance.v · VGOps.v:91-94 / ValueOps.v · VGView.v:141,
:192-210,:263,:605-608 / ValueView.v · VGSteps.v:255-283 / ValueSteps.v · VGDecl.v:45-65,:166 /
ValueDecl.v · VGWhnf, VGUnfold1 / ValueWhnf, ValueUnfold · VGInject.v / ValueInject.v (signatures) ·
VGClosHolds, VGViewHolds (88), VGPlugHolds, VGFrozen, VGHeadFixed, VGIdem, VGLoadTotal and the Value*
mirrors (types in statements) · ValueLazy.v, ValueEager.v (functor applications, 0 hits: should be
untouched).
driver/spec: ValueSpec.v:493 (+ comment) · ValueDriverBlock.v:112-116.
prototype: ValueEngine.v (49), ValueEngineView.v, ValueDriver.v, EngineDriver*.v (keep building; the
WIP converted ValueEngine/EngineView/Driver — reuse those hunks).
bench/pipeline: nothing in sources; regenerate `lazy/bench/extracted`, `_build`, `extracted-unary`,
`_build-unary`; pipeline rebuilt.  `lazy/_RocqProject.in`: `il2/GIdx.v` first (the WIP's line).

## 4. Reuse of the WIP (7f2414056)

1. `git checkout lv-V7-gidx-wip -- lazy/il2/GIdx.v` (then §2.1's additions).
2. `git diff bfb10786b lv-V7-gidx-wip -- lazy/il2 | git apply --3way`: 12 files apply, 5 conflict
   (F6) — resolve by hand (C's `mr_shape` hunks are small).  Then the second pass over the same files
   for `Ictor`/`Iproj`/`cinfo`/`readings`/`mreadings`/`Tblock`/`TActor`/`TAproj` (§2.2), which the WIP
   did not do.
3. lazy/theories: do NOT apply the WIP's LazyIndex/LazyFront hunks (pre-A, and `garr`/`gindex`
   copies); take its ValueDepth.v, ValueOrigin.v, ValueCofix.v, LazyReadback*.v, LazyReflect.v,
   LazyEngineProofs/Frag.v, ValueEngine*/ValueDriver.v hunks as a reference (`git diff bfb10786b
   lv-V7-gidx-wip -- <file>`), re-applying by hand where `git apply --3way` rejects; its proofs of
   `tb_at_level`/`front_ok_at` (ValueDepth hunk) carry over verbatim.
4. The WIP's commit message and WP-V7.md §8 list what it reached; everything in VG*/Value* is new work.

## 5. Proof impact per file group

- il2 definitions (IL, ILRed, ILMachine, ILLazyMachine): types; two comparisons become `gidx_eqb`;
  `tlink` over `gidx_seq`.  0.5 d.
- il2 proofs: `Nat.eqb_spec`/`Nat.ltb_spec` on indices → `gidx_eqb_eq`/`gidx_ltb_spec`; range
  statements through `gidx_to_nat` (mechanical, `lia` after `rewrite gidx_to_nat_succ`); the linker
  inductions (ILLazyTermBase.v:252-259, ILLazySound.v:1713, ILLazyTerm.v's `Gk`); the decoders.
  ILLazyTerm.v (2.7 kloc) and ILLazySound.v (1.75 kloc) dominate.  1–1.5 d.
- front end: `arr_get_of`/`idx_find_of` restated (done in the WIP), then LazyFrontFacts' table lemmas
  and `po_*`, LazyFrontTotal/Ok, LazyReflect's `trv`/`tr` reflection lemmas (44 hits), the readbacks.
  1 d.
- shared value files: ValueDepth (`tb_at`, done in the WIP), ValueOrigin, ValueCofix, ValueUnfold.
  0.5 d.
- engines: mostly signatures and the `ng`/`ngi` split; `atom_view`/`vhead_val` proofs (VGView.v:
  856-899 `destruct (Nat.leb_spec ng …)` → `gidx_leb_spec` + `gidx_to_nat_add`/`gidx_diff_spec`);
  `hnum_inj`; the view-holds files (88 hits each: statements).  Two mirrors in parallel, 1–1.5 d
  each.
- driver/spec: 2 lines.  Prototype: types.  0.25 d.

## 6. Executor steps (each with acceptance; `make -C lazy` = the full build, -j8)

**Step 0 — base.**  Branch `lv-GIDX` from lv-INT AFTER lv-KP-A is merged (the coordinator says
when; do not start on 1270a34b4).  Record the before-numbers: int and unary harness
(`make -C lazy/bench coq && ./build_harness.sh && make -C lazy/bench unary && UNARY=1
./build_harness.sh`), `harness run ROW vlazy|veager 9` interleaved int/unary ×3 for the rows
D_pfilter, E2_tauto, A2_fin_proj, A1_fin_proofs, fold10_delta, map200, mul100, fact8, church_exp,
shared_let, mul30, kchain20k, B1_search_proofs (`results/gidx-before-{int,unary}.tsv`), 1-min load
logged; the pipeline timings (WP-V7 §5's method) for old/lazy/eager.  Accept: the tables exist; the
unary/int run ratios reproduce step 0b's within noise (D_pfilter ≈ 2.1x, E2 ≈ 1.8x, A2 ≈ 1.5x, A1 ≈
1.4–1.6x).  0.25 d.

**Step 1 — GIdx + il2 definitions (E1).**  §4.1-2, §2.2's definition files, `lazy/_RocqProject.in`.
Accept: `make -C lazy` reaches the il2 proof files (IL, ILRed, ILMachine, ILLazyMachine, ILHeap,
Thunk `.vo`); `grep -n "Pos.of_succ_nat\|Pos.to_nat\|N.of_nat\|gidx_of_nat\|gidx_to_nat"
lazy/il2/ILLazyMachine.v lazy/il2/IL.v lazy/il2/ILRed.v` → no hit in a definition.  0.5 d.

**Step 2 — il2 proofs (E2, from step 1's tree) ‖ step 3 — front-end definitions (E1).**
E2: ILInv, ILLazyInv, ILStepCalc, ILStepLemmas, ILDecode, ILLazyDecode, ILLazyOrd, ILLazyMono,
ILLazyTermBase, ILLazySound, ILLazyTerm, ILLazyTermInst (§2.2 proof conventions).  Accept: all of
`lazy/il2` builds; no `Admitted`; `git diff --stat lv-INT -- lazy/il2` listed in the packet.  1–1.5 d.
E1: LazyIndex (§2.3), LazyFront (§2.4), then LazyFrontFacts, LazyFrontTotal/Ok/Env/Raw/Wf,
ValueDepth, LazyReflect, LazyReadback*, LazyEngine*, ValueOrigin/Unfold/Cofix/Rep, ValueDeclCache.
Accept: `make -C lazy` up to and including ValueDeclCache.v and the LazyEngine* prototype; the grep of
step 1 extended to `lazy/theories/LazyFront.v lazy/theories/LazyIndex.v` hits only `lazy_tables`'
`n` and `mk_lazy_prog`'s `lp_ngi` (and proofs); `arr_get_of`, `idx_find_of`, `tb_*_of_nth`,
`po_body_eq` restated as §2.4.  1.5 d.  (E2 joins E1's queue when il2 is done: LazyReflect and the
LazyReadback* files depend on LazyFront only.)

**Step 4 — the engines, in parallel.**  E1: VG* (§2.5), VGDecl, ValueLazy, ValueDriverBlock's
`vsame`, ValueSpec.v:493, ValueDriverLazy; E2: Value* mirror, ValueDecl, ValueEager, ValueDriverEager,
the prototype ValueEngine/ValueEngineView/ValueDriver/EngineDriver*.  File ownership is disjoint by
construction (the mirrors do not import each other; ValueDriverLazy/Eager are the last two files).
Accept: `make -C lazy` exit 0; no `Admitted`; `git diff lv-INT -- lazy/theories/ValueSpec.v` is
exactly the `decl_of` line and its comment; `Print Assumptions` probe (WP-V7 §11.4 / WP-KP.md
"Acceptance": checkers, theorems, `*_comparator_answer`, `template_direct_verdict_block_*`,
`run_checker_*`) **byte-identical** to lv-INT's (36 ×8, 40 ×4, 41 ×6); the step-1 grep over
`lazy/theories/VG*.v lazy/theories/Value*.v lazy/theories/ValueDriver*.v` → hits only in proofs
(`gidx_to_nat` in statements is fine) and `dc_build` (`gidx_seq`).  1–1.5 d each.

**Step 5 — pipeline, tests, bench, measurement (E1).**  `make -C pipeline clean all`; `make -C
pipeline test` with `R4A_ENGINE=` (old), `lazy`, `eager`: 0 failures, outputs with timings stripped
identical across engines and to lv-INT's (×3); the fallback counts with WP-V7 §13.3's instrumented
`ValueElaboration.ml` (outside the tree; lv-INT: 161 accepted / 0 rejected / 0 fallbacks / 0
`declsT = None`, per-input counts identical).  Bench: regenerate `extracted/`, `_build/`,
`extracted-unary/`, `_build-unary/` (commit the first two as item 7 did); step 0's table again
(`results/gidx-after-{int,unary}.tsv`); `perf record -e cpu-clock` + `--no-children -g none` on the
unary `prof` of D_pfilter, E2_tauto, A1, A2 (`results/gidx-perf-*.txt`, top 30).  Pipeline timings
after.  Accept (the WP's gate): run phase unary/int **≤ 1.10x on D_pfilter, E2_tauto, A2_fin_proj,
A1_fin_proofs** (medians of 9, ×3 interleaved; vlazy and veager), and no `BinPos.*`/`BinNat.*`/
`PeanoNat.*`/`Nat.*` symbol ≥ 1 % in the unary profiles; the int build's own run numbers within noise
of lv-INT's (`kp-int-rocqgc.tsv`; the `positive → int` mapping must not slow the yardstick).  If a row
is in 1.10–1.15x, step 6; above 1.15x after step 6, step 7.  0.5–1 d.

**Step 6 — the arity arithmetic of the machine rows (E1; conditional on step 5, expected by F2).**
Allocation-free comparisons in il2, no representation change: `Nat.eqb (spine_len t) (np + ar)`
(ILLazyMachine.v:317) → `spine_len_is t np ar` (walks the spine against `np` then `ar`, no `+`, no
`S`-chain); `tctor_n`'s `np + length fs` (:117) and `iota_br`'s `Nat.eqb (tctor_n sc) (ci_npar_i ci +
iassum (fst br))` (:272) → `ctor_n_is sc n` (walks `fs` against the number); `tctor_view`'s pair kept
for the readers that need the number.  Each with a one-line spec lemma (`spine_len_is_spec : spine_len_is
t np ar = Nat.eqb (spine_len t) (np + ar)`) so the proofs rewrite and stay.  Accept: the step-5 gate at
1.10x; `make -C lazy`, assumptions, tests as step 4/5.  0.5 d.

**Step 7 — only if a row is still > 1.15x: name it, stop.**  Report the residual's top symbols; if
they are `inth`/`Nat.*` on de Bruijn levels ≥ 5 % of the run, the plan's de Bruijn decision (F4) is
reopened by the coordinator, not here.

**Packet `lazy/gates/WP-GIDX.md`:** commits; design as built (deviations from §2 with reasons); the
file list (il2 diff expected; name every file); the grep outputs of steps 1/3/4; assumptions probe;
tests; fallback counts; the before/after tables (int, unary, pipeline) and the perf tops; the spec
delta (one line) for the reviewer.

## 7. Parallelisation

Two executors from step 2 on: E1 owns the "spine" (il2 definitions → LazyIndex/LazyFront → front-end
facts → shared value files → VG* → driver/spec → bench), E2 owns the proof-heavy leaves (il2 proof
files → LazyReflect/LazyReadback* → Value* mirror → prototype).  Dependencies: step 2 needs step 1's
tree (E2 starts after E1's first half-day); step 4's mirrors need step 3 complete; E2 is idle for at
most a few hours between il2 and LazyReflect (it can take LazyReflect/LazyReadback* as soon as
LazyFront.vo exists).  Disjoint files at every step; E1 merges E2's commits (`git merge` on lv-GIDX,
or E2 commits on lv-GIDX-E2 and E1 merges).  A single executor: the same order, 5–7 d.

## 8. Estimate

Step 0: 0.25 d · 1: 0.5 · 2: 1–1.5 (E2) · 3: 1.5 (E1) · 4: 1–1.5 + 1–1.5 (parallel) · 5: 0.5–1 ·
6: 0.5 · packet 0.25.  Two executors: **3–4 days wall, 5–7 executor-days**; review 0.5–1 d.  The
builds dominate the feedback loop (2 min 15 s full; use `make -C lazy -f Makefile.rocq <file>.vo` per
file and `vos` for the prefix while editing proofs).

## 9. Risks

- il2 proof churn (ILLazyTerm/ILLazySound: the `Gk`/`tlink` inductions over `seq`): the WIP adapted
  the linker's termination proof; reuse it rather than re-derive.  Mitigation: statements in `nat` via
  `gidx_to_nat` (§2.1), so only the index-typed variables change.
- The KP-A merge landing while this runs: start AFTER it (step 0).  A's `lp_ix`/`ix_has`/`memb_at`
  are membership-only and survive §2.3 untouched; A's `idx_find` proofs (`bucket_fill`, `bfind_enum`,
  `idx_find_of`) are the ones restated.
- The int yardstick: `positive → int` makes `gidx` an `int` in the int build (good: it IS the number
  that was there); `Pos.of_succ_nat` as an int function is already in BenchExtract.v:80 ff.; if the
  int run moves by more than noise after step 4, the yardstick (not the WP) is re-examined.
- `gidx_diff`/`gidx_add_nat` at levels: `N.to_nat` of a depth-sized number per `atom_view` of a
  level, `gidx_add_nat` per `vfresh`: O(depth), as before (`nctx + (g - ng)` was unary too).
- The residual (F2): the goal (1.10x) may need step 6; the gate is explicit, the fallback is named
  (step 7), the de Bruijn representation is not touched here.
- `hnum`'s type change is a spec signature change (F5); the reviewer sees exactly one line.
- `ILMachine.v`'s heap machine and `ILDecode.v` are proof-only here; a type error there does not
  block the engine but blocks the build — they are in step 2's list.
- Two executors on one worktree: no.  E2 works in its own worktree on a branch off lv-GIDX; merges by
  E1 only.

## 10. Decisions taken (so the executor does not ask)

D1. One type `gidx := positive` for all five table kinds (atoms, ctors, inds, insts, projs) and for
the handle; 1-based, `pt_get`/`PositiveMap.find` directly.  Not `N`.
D2. `lp_ng : nat` stays; `lp_ngi : gidx` + erased `lp_ngi_eq` (A's pattern), not a replacement.
D3. `arr`/`index` converted in place (no `garr`/`gindex` copies); `aset` untouched.
D4. The spec's handle type becomes `positive` (F5); no other spec edit; reported as the spec delta.
D5. De Bruijn, depths, levels, arities, `cr_c`, `pr_npars/arg`, `ci_npar_i`: `nat` (F4); step 6
removes their allocating arithmetic in the machine rows without changing their type.
D6. Ranges in proofs stated via `gidx_to_nat` (not `%positive`); `gidx_of_nat` only at construction.
D7. The WIP is a quarry, not a base: il2 by 3-way apply + second pass; theories by hand (§4).
D8. Redo the step-0b rows plus the report's five as the measurement; the gate is the run phase at
1.10x with the perf criterion; the pipeline timings are reported, not gated.
D9. The bench's `positive → int` directive stays (the yardstick); the pipeline gets no directive.
