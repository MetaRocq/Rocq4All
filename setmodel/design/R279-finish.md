# Run 279: convSpec0 as a container. Three more block-check attempts and ModelCaseAcc

Base e5f81676a (run 278 docs). **T1 did not land, so T2 (the env_model capstone) was not reachable.**
Counts are unchanged [m, by construction: no checker file changed; env_chk re-timed below]:
typing 228/229, convSpec0 661/661, term 63/63, 28 registrations.

## Commit (T1 infrastructure): 2a569e8ae

New file `theories/Mutual/ModelCaseAcc.v`. It needs only Core and ModelParamAcc, is listed after
ModelNestJoin, and nothing imports it yet. It gives the semantic half of a block-check class for a
match on a scrutinee that does not depend on the family:
- `ctor_guard_uniq`: two guards on the same scrutinee pick the same constructor.
- `case_sel_at`: when guard k holds, `case_sel cv vals ≡ nth k vals ∅`.
- `in_case_sel`: any element of a `case_sel` lies in the branch whose guard holds.
- `acc_case_sel`: `AccR n (λX. sel (λk. F k X)) A (λx. sel (λk. B k x)) (λx b. sel (λk. g k x b))`
  when every branch is `AccR`. Here `sel f := case_sel cv (map f (seq 0 m))`; the supports are
  selected by the same scrutinee.
- `small_case_sel`, `small_case_sel_gen`: a match whose branches are all small is small.
- `mapi_rec_seq`, `acc_case_mapi`: the same in the `mapi` form that `interp`/`case_val` produces
  for `tCase`.
No existing statement changed (design/r279/stmts-T1.txt).

## The three attempts (probes in design/r279, one compile each, all under `timeout 900`)

The virtual-member construction is the one from run 278 (`vmd`: P ↦ λ^4. virtP[..], with the
self slot kept). Run 278 measured 32/661 fields rejected by `tfield_okb`.

1. **P2: β-normalising the substituted virtual lambda.** `vnf` β-reduces the virtP redexes and
   drops `UpA` around a λ. Result: **26/661** rejected (174 s). This fixes ctx_inst (4) and
   primitive_typing_hyps (2). Remaining: All_local_env(strip) 10, All(inner/doms) 8,
   case_side_conditions(args-occ) 4, unreg:case_branch_typing 4. First failing field, verbatim:
   `All_local_env[λ(context).UpA((lift_typing0 @ λ(term[]).λ(term[]).Up(…))),#7]`.
2. **P4: δ/η normalisation.** P2 plus `nrm 60`, which does δ on lift_typing0, lift_sorting,
   option_default, on_def_type and on_def_body, general β, η-expansion of `UpA(Π…) f`, and descent
   into match branches. Result: **36/661** rejected (141 s). Top-level δ adds 10 regressions
   ("other"), and All_local_env moves from strip to inner/doms. Failing field, verbatim:
   `All_local_env[λ(context).λ(judgment).Up(prod[case{1}<Up(term[])|1:Up(S)>((((j_term @ Up(t)) @ Up(term[])) @ #0))[1=>Up(convSpec0[#11,#2,#0,(((… @ …) @ Up(…)) @ #1)]) | 0=>Up(unit[])],sigT[t,λ(t).prod[Up(Up(convSpec0[…,…,…,…])),Box[and[case{1}<…|1:…>(…)[1=>… | 0=>…],case{1}<…|1:…>(…)[1=>… | 0=>…]]]]]]),#7]`.
   The wall is a **match on `j_term j`** (option_default unfolded) with a virtP occurrence in one
   branch. The block check has no match class.
3. **ModelCaseAcc plus probe P5 (match class).** The semantic lemma for that class is proved
   (`acc_case_sel` / `acc_case_mapi` above, landed). As a measurement only, P5 then collapses every
   match whose scrutinee is free of the block and which has exactly one branch mentioning the block
   to that branch. This is what a syntactic match class backed by `acc_case_mapi` would accept.
   Result: **8/661** rejected (255 s). All_local_env (10), All/on_def_type (8) and the δ regressions
   all pass. Remaining fields, verbatim:
   - `case_side_conditions[#25,λ(global_env_ext).λ(list[context_decl[Up(t),Up(term[])]]).Up(All_local_env[λ(context).λ(judgment).Up(prod[Up(convSpec0[…,…,…,…]),sigT[t,λ(…).…]]),#0]),λ(global_env_ext).λ(context).λ(term[]).λ(term[]).Up(convSpec0[#3,#2,#1,#0]),#22,#21,#20,#19,#17,#8,#7,#10,#6]` (args-occ, 4 fields)
   - `case_branch_typing[#26,λ(global_env_ext).λ(list[context_decl[Up(t),Up(term[])]]).Up(All_local_env[…]),λ(global_env_ext).λ(context).λ(term[]).λ(term[]).convSpec0[#3,#2,#1,#0],#23,…]` (unregistered, 4 fields)

   P6 (45 s) shows the registry entries for these heads: `[("All_local_env", p1 0, nq 0, doms 2);
   ("case_side_conditions", p1 1, nq 10, doms 2)]`. case_side_conditions is registered only at its
   slot 1, and case_branch_typing is not registered. Both fields mention the virtual member in TWO
   parameter slots (slot 1 through All_local_env, slot 2 directly). A one-slot container entry
   (`contb_atP` requires the other arguments to be free of the block) cannot accept them.

## What is missing for T1 [i]

(a) The block check:
- a syntactic match class in ModelPairField/ModelTupleField (scrutinee free of the block, each
  branch accepted), whose soundness is `acc_case_mapi`;
- δ restricted to inner positions (not the top level);
- a two-slot container class for case_side_conditions/case_branch_typing (registration of both
  at p1 ∈ {1,2} jointly, or an entry with two family slots).

(b) The semantic side, unchanged from run 278:
- soundness of the vsub/β/δ normalisation under Gp-guarded parameters;
- the fibre-restricted identity Θ P Y ≡ Ψ (J P Y);
- the QNT ↔ Nest/μ transport;
- a `cont_ok` entry from `nest_join_acc`;
- the `cs_ofx` / `env_chk` registration.

T2 depends on all of this.

## Verification [m] (design/r279/verify-T1.txt, envchk-T1.out.txt)

- `make -j8` 0, `real-all -q` 0, `make tests` 0.
- Coverage lists no setmodel file (only the pre-existing pipeline/ entries).
- PA10, PANI and Root Consistency Check+PA are identical.
- Layer checks: coredep 18/0, mutualdep 53/0, pipelinedep 0.
- `env_chk φ rest` = (true, false, 28 entries) in 69.7 s.
- `env_chk φ tyenv` = (true, false, 28) in 114.8 s (run 277 measured 110.3 s; no checker file
  changed, so this is load noise [i]).
- ModelCaseAcc compiles in about 4.3 s. Perf of existing files is unchanged by construction [i]:
  no existing .v file changed, and the new file is imported by nothing.
- Long tests (`make -j8 long-test-typing long-test-cs` after `rm -f tests-long/*.vo`): rc 0 in 1936 s (run 277: about 1932 s).
