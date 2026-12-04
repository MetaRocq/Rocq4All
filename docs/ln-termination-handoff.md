# Resuming the locally nameless termination proof

The proof is on the local branch `integrate-ln-fully-annotated-syntax` in `/home/rocq4lean/wt-ln-fas-integration`. General `SProp` termination is open. The completion criterion is a kernel-checked `check_environment_complete_accepts` whose caller supplies the existing mathematical assumptions and no `encoded_prefix_comparison`. Keep the optimized, fuel-free LN runtime and verified cache. The reference checker supplies proof evidence. Keep changes local and skip CSLib benchmarking.

## What to pick up

The checker opens both case branches in the telescope instantiated with the left parameters. A right operand can expose a different weak head and encounter a singleton guard there. In the checked count regression the split comparison takes 15 reference steps, the target head 51, and its guard 41. The guard count decreases from the target head, while the enclosing source count cannot justify entry into that head. Use the actual target context and its retained certificates. [Conversion regressions](../safechecker/theories/template-typechecker/TemplateLNConversionTests.v)

`case_definition_operand_decreases` reconstructs a target operand from a certified prefix ending at a relevant local definition. The source allowance pays for the prefix, and the left telescope certificate pays for unfolding the selected definition. The branch provider now also inspects the actual retained target trace. The regression `stored_function_branch_discharges_the_definition_residual` proves that *every* stopped trace for its stored-function application finds the selected variable within the original right certificate’s allowance. Two executable regressions check the complete LN case comparison, the opened branch’s reduction through the selected telescope, and the exact sorted guard verdict. For dependent motives, `sorted_value_carrier_form` derives the stripped carrier’s sort from typing. [Kernel proof](../safechecker/theories/template-typechecker/TemplateLNKernelConversion.v)

For dependent motives, `runtime_ranked_case_definition_motives` also inspects a stopped reduction in the selected telescope. It charges every step and its guard evidence to the original right motive certificate until it reaches a stored definition. `runtime_ranked_case_motive_paths` splits a pair of syntactic products, preserving the original right domain and codomain certificates. Agreement of the domains transports the right codomain under the left binder. A remaining `case_motive_path_pending` identifies a leaf and retains the actual child certificate size at each split. The stored-function regressions rule out this residual for a selected body with a certified canonical head and a carrier reducing to a sort, including when the application occurs under a product binder.

`ranked_sorted_neutral_stop` bounds the stopping witness for an application headed by a local variable at two nodes. Converting its value endpoint to a type can cost one extra node. The discarded carrier-reduction certificate pays for that node in `ranked_sort_value_smaller`, which preserves strict decrease for the entire type request.

## Next proof steps

1. **Handle the remaining motive leaves.** Start with `case_motive_leaf` and `ranked_case_definition_motive_pending`. A target trace can exhaust the right allowance before reaching a relevant local definition, miss every definition, or reach a definition whose resulting neutral form still has an unbounded stopping witness. The existing product proof covers syntactic product pairs. Products exposed only after reduction still go through `case_product_children_fit`.
2. **Extend the neutral stopping bound.** For a longer application spine or a neutral singleton case, include the full stopping witness in the cost inequality. The regression `neutral_sort_rebuild_cost` computes the exact threshold for reusing a neutral certificate and its inferred carrier with a stationary sort carrier. Strict decrease holds exactly when the extra stopping witness costs fewer than four nodes. `rejected_singleton_stop_cost` proves that a rejected singleton stop costs at least twelve. Its two type certificates each cost at least five nodes. A proof for this case must account for additional budget elsewhere or avoid duplicating its guard evidence.
3. **Prove the general changed-telescope descent.** Retain the common declaration, both parameter instantiations and their comparison evidence together with the left extension certificate. Establish progress under a telescope extension by an assumption and by a definition, including target traces that never reach a selected variable. Test substitution under an application and under a binder. If a rebuilt certificate grows past every proposed source bound, formulate accessibility of the actual LN request under typed instantiation. Prove the case-to-child edge for the guarded example before changing the general induction. The existing nested-guard induction covers descent *after* entering the target head and handles accepted and rejected guard decisions.
4. **Close the remaining request families.** Check `runtime_ranked_case_requirements`, `runtime_ranked_neutral_requirements` and `runtime_ranked_value_requirements` against their consumers. Supply the actual carrier inference/exposure and eta-body edges, movable argument and arity edges, and remaining constructor and value comparisons. Use `coupled_certified_head_progress_from_runtime_rank` once those premises are discharged. `coupled_progress_from_certificates` then reuses reference well-founded induction on the left normal form.
5. **Remove the public premise and verify.** Construct `encoded_prefix_comparison` internally at each translated well-formed prefix and update `check_environment_complete_accepts` and its callers. Check the printed theorem type, the general-`SProp` regressions, and the assumptions of the final public theorem. [Environment acceptance](../safechecker/theories/template-typechecker/TemplateLNEnvironment.v)

## Validation after restart

The local harness in `/home/rocq4lean/ln-fas-validation` copies the worktree sources into a shared compilation overlay. Run one integration build at a time. The kernel conversion proof, full `TemplateLNConversionTests` suite, and `Driver` passed in `resume-product-motives-final.log`. To repeat the integration build:

```sh
cd /home/rocq4lean/ln-fas-validation
python3 build.py TemplateLNConversionTests Driver
```

The runtime bridge assumptions in `resume-product-motive-axioms.log` match the baseline. The printed public theorem type in `resume-public-acceptance-type.log` still takes `encoded_prefix_comparison`. For an assumptions audit against the rebuilt object:

```sh
python3 top.py -batch -l RuntimeBridgeAxioms.v > runtime-resumed-axioms.log 2>&1
diff -u <(sed -n '/^Axioms:/,$p' runtime-bridge-axioms-before.log | sed '/^Chars /d') \
        <(sed -n '/^Axioms:/,$p' runtime-resumed-axioms.log | sed '/^Chars /d')
```

Run the audit commands in Bash or Zsh. The fixture prints the assumptions of the conditional runtime-rank theorem. Once the public premise is removed, also audit the public theorem itself.
