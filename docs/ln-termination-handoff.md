# Resuming the locally nameless termination proof

The proof is on the local branch `integrate-ln-fully-annotated-syntax` in `/home/rocq4lean/wt-ln-fas-integration`. General `SProp` termination is open. The completion criterion is a kernel-checked `check_environment_complete_accepts` whose caller supplies the existing mathematical assumptions and no `encoded_prefix_comparison`. Keep the optimized, fuel-free LN runtime and verified cache. The reference checker supplies proof evidence. Keep changes local and skip CSLib benchmarking.

## What to pick up

The checker opens both case branches in the telescope instantiated with the left parameters. A right operand can expose a different weak head and encounter a singleton guard there. In the checked count regression the split comparison takes 15 reference steps, the target head 51, and its guard 41. The guard count decreases from the target head, while the enclosing source count cannot justify entry into that head. Use the actual target context and its retained certificates. [Conversion regressions](../safechecker/theories/template-typechecker/TemplateLNConversionTests.v)

`case_definition_operand_decreases` reconstructs a target operand from a certified prefix ending at a relevant local definition. The source allowance pays for the prefix, and the left telescope certificate pays for unfolding the selected definition. The branch provider now also inspects the actual retained target trace. The regression `stored_function_branch_discharges_the_definition_residual` proves that *every* stopped trace for its stored-function application finds the selected variable within the original right certificate’s allowance. Two executable regressions check the complete LN case comparison, the opened branch’s reduction through the selected telescope, and the exact sorted guard verdict. For dependent motives, `sorted_value_carrier_form` derives the stripped carrier’s sort from typing. [Kernel proof](../safechecker/theories/template-typechecker/TemplateLNKernelConversion.v)

For dependent motives, `runtime_ranked_case_definition_motives` also inspects a stopped reduction in the selected telescope. It charges every step and its guard evidence to the original right motive certificate until it reaches a stored definition. `runtime_ranked_case_motive_paths` splits a pair of syntactic products, preserving the original right domain and codomain certificates. Agreement of the domains transports the right codomain under the left binder. A remaining `case_motive_path_pending` identifies a leaf and retains the actual child certificate size at each split. The stored-function regressions rule out this residual for a selected body with a certified canonical head and a carrier reducing to a sort, including when the application occurs under a product binder.

`ranked_sorted_neutral_stop` bounds the stopping witness for an application headed by a local variable at two nodes. Converting its value endpoint to a type can cost one extra node. The discarded carrier-reduction certificate pays for that node in `ranked_sort_value_smaller`, which preserves strict decrease for the entire type request.

## Next proof steps

1. **Supply semantic induction at the runtime case dispatch.** After the parameter and index comparisons succeed, `case_motive_semantic_descent` normalizes both motives in the selected left telescope. Each form has strictly smaller `nf_core_size` than its own enclosing neutral case. The right-hand proof uses the context conversion induced by parameter agreement and normal-form comparison across that conversion. The bound also holds when the target head sees additional singleton guards or never unfolds a definition. In `ranked_case_step_from_children`, the semantic alternative of `ranked_case_children_when` invokes `coupled_type_child_progress` on this decrease. The existing runtime induction on context rank plus certificate size does not itself supply progress for every smaller semantic task. Thread that hypothesis through the head and value progress induction, checking each recursive edge before using it.
2. **Handle guards inside receiver frames.** For an unframed singleton case typed by a sort, `sorted_singleton_left_core_size` proves that its left guard form has size one. `sorted_case_guard_exposure_below` applies semantic induction to the actual sorted comparison, observes a stationary head on rejection, and composes an accepted contraction with exposure of its reduct. A singleton tested inside an application, projection, or other receiver frame can have a nonsort carrier. For any typed receiver, `singleton_guard_carrier_core_size` identifies the guard task size with the core size of the receiver’s carrier. For a stopped neutral application whose function is a rejected singleton, `stopped_application_guard_core_bound` bounds both guard forms by the application form. Advancing receiver frames still require a bound on the carrier or a different decrease. The regression `selected_motive_rejects_a_root_guard_without_unfolding_a_local` opens different telescopes, checks the rejecting guard, and verifies the stationary LN exposure.
3. **Keep the certificate-size fallback for other calls.** The stored-definition and syntactic-product providers above still give strict decreases in their original runtime budget. For complex neutral endpoints, `SortedNeutralRebuild` proves the extra stopping witness must cost fewer than four nodes for the stationary-sort reconstruction to decrease. A rejected singleton stop costs at least twelve. The semantic motive bound avoids that reconstruction. Changed-telescope branch comparisons still require their own descent argument.
4. **Close the remaining request families.** Check `runtime_ranked_case_requirements`, `runtime_ranked_neutral_requirements` and `runtime_ranked_value_requirements` against their consumers. Supply the actual carrier inference/exposure and eta-body edges, movable argument and arity edges, and remaining constructor and value comparisons. Use `coupled_certified_head_progress_from_runtime_rank` once those premises are discharged. `coupled_progress_from_certificates` then reuses reference well-founded induction on the left normal form.
5. **Remove the public premise and verify.** Construct `encoded_prefix_comparison` internally at each translated well-formed prefix and update `check_environment_complete_accepts` and its callers. Check the printed theorem type, the general-`SProp` regressions, and the assumptions of the final public theorem. [Environment acceptance](../safechecker/theories/template-typechecker/TemplateLNEnvironment.v)

## Validation after restart

The local harness in `/home/rocq4lean/ln-fas-validation` copies the worktree sources into a shared compilation overlay. Run one integration build at a time. The kernel conversion proof, full `TemplateLNConversionTests` suite, and `Driver` passed in `resume-semantic-motive-build.log`. To repeat the integration build:

```sh
cd /home/rocq4lean/ln-fas-validation
python3 build.py TemplateLNConversionTests Driver
```

The runtime bridge assumptions in `resume-semantic-motive-axioms.log` match the baseline. The individual assumptions reports for the motive descent, receiver carrier size, and sorted singleton exposure in `resume-semantic-local-axioms.log` use only assumptions from that baseline. The printed public theorem type in `resume-semantic-public-acceptance-type.log` still takes `encoded_prefix_comparison`. For an assumptions audit against the rebuilt object:

```sh
python3 top.py -batch -l RuntimeBridgeAxioms.v > runtime-resumed-axioms.log 2>&1
diff -u <(sed -n '/^Axioms:/,$p' runtime-bridge-axioms-before.log | sed '/^Chars /d') \
        <(sed -n '/^Axioms:/,$p' runtime-resumed-axioms.log | sed '/^Chars /d')
```

Run the audit commands in Bash or Zsh. The fixture prints the assumptions of the conditional runtime-rank theorem. Once the public premise is removed, also audit the public theorem itself.
