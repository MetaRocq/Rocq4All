# Resuming the locally nameless termination proof

The proof checkpoint is `acf2b7f45` on the local branch `integrate-ln-fully-annotated-syntax` in `/home/rocq4lean/wt-ln-fas-integration`. General `SProp` termination is open. The completion criterion is a kernel-checked `check_environment_complete_accepts` whose caller supplies the existing mathematical assumptions and no `encoded_prefix_comparison`. Keep the optimized, fuel-free LN runtime and verified cache. The reference checker supplies proof evidence. Keep changes local and skip CSLib benchmarking.

## What to pick up

The checker opens both case branches in the telescope instantiated with the left parameters. A right operand can expose a different weak head and encounter a singleton guard there. In the checked count regression the split comparison takes 15 reference steps, the target head 51, and its guard 41. The guard count decreases from the target head, while the enclosing source count cannot justify entry into that head. Use the actual target context and its retained certificates. [Conversion regressions](../safechecker/theories/template-typechecker/TemplateLNConversionTests.v)

`case_definition_operand_decreases` reconstructs a target operand from a certified prefix ending at a relevant local definition. The source allowance pays for the prefix, and the left telescope certificate pays for unfolding the selected definition. The branch provider now also inspects the actual retained target trace. The regression `stored_function_branch_discharges_the_definition_residual` proves that *every* stopped trace for its stored-function application finds the selected variable within the original right certificate’s allowance. Two executable regressions check the complete LN case comparison, the opened branch’s reduction through the selected telescope, and the exact sorted guard verdict. For dependent motives, `sorted_value_carrier_form` derives the stripped carrier’s sort from typing. [Kernel proof](../safechecker/theories/template-typechecker/TemplateLNKernelConversion.v)

## Next proof steps

1. **Make retained-trace lookup available for dependent motives.** Start at `runtime_ranked_case_definition_motives`. Its lookup currently follows syntactic beta/zeta prefixes and function frames. Reuse `retained_case_definition_prefix` from the branch provider when this lookup misses. Transport motive typing into the selected telescope, obtain its type certificate and retained head there, and inspect its trace with the *original* right motive certificate’s allowance. Thread the allowance and failed-inspection evidence through `ranked_case_definition_motive_pending` and its case consumer. First acceptance test: port the stored-function example to a predicate telescope and prove its actual pending obligation impossible for a rankable sorted endpoint. Check whole-case execution as well.
2. **Bound the cost of a complex neutral motive.** In `ranked_sort_value_endpoint`, converting a neutral value to a type requires an additional `whne` stopping witness. The current proof can charge a one-node witness for variables and constants. Work one non-atomic neutral application first. State the needed inequality on the *complete child request* (extended context, left child and rebuilt right child). Account explicitly for the stopping witness, including any guard evidence. Check it against the enclosing case budget. If the bound fails, identify the duplicated or missing certificate and retain it once in the induction measure. The sort-carrier shape is already proved by `sorted_value_carrier_form`.
3. **Prove the general changed-telescope descent.** Retain the common declaration, both parameter instantiations and their comparison evidence together with the left extension certificate. Establish progress under a telescope extension by an assumption and by a definition, including target traces that never reach a selected variable. Test substitution under an application and under a binder. If a rebuilt certificate grows past every proposed source bound, formulate accessibility of the actual LN request under typed instantiation. Prove the case-to-child edge for the guarded example before changing the general induction. The existing nested-guard induction covers descent *after* entering the target head and handles accepted and rejected guard decisions.
4. **Close the remaining request families.** Check `runtime_ranked_case_requirements`, `runtime_ranked_neutral_requirements` and `runtime_ranked_value_requirements` against their consumers. Supply the actual carrier inference/exposure and eta-body edges, movable argument and arity edges, and remaining constructor and value comparisons. Use `coupled_certified_head_progress_from_runtime_rank` once those premises are discharged. `coupled_progress_from_certificates` then reuses reference well-founded induction on the left normal form.
5. **Remove the public premise and verify.** Construct `encoded_prefix_comparison` internally at each translated well-formed prefix and update `check_environment_complete_accepts` and its callers. Check the printed theorem type, the general-`SProp` regressions, and the assumptions of the final public theorem. [Environment acceptance](../safechecker/theories/template-typechecker/TemplateLNEnvironment.v)

## Validation after restart

The local harness in `/home/rocq4lean/ln-fas-validation` copies the worktree sources into a shared compilation overlay. Run one integration build at a time. The checkpoint's latest run is recorded in `runtime-case-stored-function-final.log`. Look for exit status zero on both the `TemplateLNConversionTests` and `Driver` lines. If shutdown interrupted the run, restart from the harness directory:

```sh
cd /home/rocq4lean/ln-fas-validation
python3 build.py TemplateLNConversionTests Driver > runtime-case-stored-function-resumed.log 2>&1
```

The focused checks `CaseDefinitionMotiveCarrier.v` and `StoredFunctionRetainedTest.v` passed. At handoff the full kernel, environment, sealed and incremental checkers, and Driver had passed. The kernel compiled in 402.1 seconds and Driver in 5.23 seconds. The rebuilt runtime-rank axiom report matched baseline exactly. The final conversion suite was still running. The preceding full conversion run passed in 347.37 seconds and predates the final carrier lemma and residual regression. For an assumptions audit against the rebuilt object:

```sh
python3 top.py -batch -l RuntimeBridgeAxioms.v > runtime-resumed-axioms.log 2>&1
diff -u <(sed -n '/^Axioms:/,$p' runtime-bridge-axioms-before.log | sed '/^Chars /d') \
        <(sed -n '/^Axioms:/,$p' runtime-resumed-axioms.log | sed '/^Chars /d')
```

Run the audit commands in Bash or Zsh. The fixture prints the assumptions of the conditional runtime-rank theorem. Once the public premise is removed, also audit the public theorem itself.
