# Run 295 resume note (nested list guard: tasks 3-6 still open)

Landed: 61cf4891b (list_model_spine, cons_argsb, spine/ListRec -> Core/ModelSpine),
d7987cccf (inner_fix_value + helpers). `nested_list_semantics` is still a hypothesis.

Next lemma: N3 `nested_wf` in theories/Mutual/Instance/NestedListSem.v.
- First add to `outer_okb` the check `T == tInd ci_ind u args` (T is the matched
  inductive; not checked today) and re-run tests/Guard/RoseSizeGuardTests.v.
- Statement: for t ∈ g_ind ind u v pv of the outer block, induction principle whose IH
  covers every element `a` of `spine l` where `spine l` is a field of t whose type is
  `tInd list _ [T]`. Proof: split Σ.declarations at the unique occurrence
  (single_declb), unfold genv_of to `fib (bbnd ..) (block_lfp ..)`, apply
  `block_lfp_ind_on` (Mutual/ModelLfpOn.v:66), and use `list_model_spine` on the
  list field to get elements in the fibre.
Then N4 `nested_list_semantics_holds` via `fix_sol_rec` (Mutual/ModelFix.v:596) with
`m := fun _ => 1`, `inner 0 := tCase ..`, child = elements of list fields;
hwf from N3; hloc from calls_only_interp/repl_interp + run_local;
hmem from obligations (`obligation_at`, now in ModelFix) + `inner_fix_value`
(nil_ok/cons_ok come from inner_obligations; hpi from lam_prod_inst_box);
hrel/hstrip/hok/hbody from fix_prems as in ModelGuardedCalls.ordinary_fix_*.
T2: drop `hsem` in Mutual/Instance/NestedListGuardDirect.v and
tests/Guard/RoseSizeGuardTests.v; Print Assumptions into design/r295/.
Probe kit: scratch r295/{ph.v,pt.v,run.sh,flags}. Note `dbody` is shadowed in this
chain (ModelConstSmall): write `d.(BasicAst.dbody)`; ModelCaseAcc lemmas need the
`case_sel_at2` re-wrapper (instance mismatch). Never use `[..]` ssreflect intro
patterns in SProp goals: wrap with `enough (Box ..)`.
