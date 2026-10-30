(* Distributed under the terms of the MIT license. *)
(** * PROTOTYPE (lazy port, WP-B2; WP-V1): every row, and the drivers to compare

    Not part of any proof.  The drivers over one problem:
    - [run_old] (WP-U5): the checker's conversion on this base,
      [TemplateConversionTwoContexts.isconv_template_split], the split step
      run by [computational_pfix]: partial, no fuel; the harness takes its
      [value] with the erased definedness proof, as pipeline/'s
      [unified_main] does with [import_env];
    - [run_fuelold]: the fuelled Template block of lv-lazy-pr's base,
      [TemplateConversionFuel.template_compare] (MetaRocq.LazyLegacy; the
      side [old] of every results/*.tsv before WP-U5);
    - [run_engine_old]: the engine-parameterised block
      ([TemplateConversionEngine.engine_compare]) with the old reducer;
    - [run_engine_lazy]: the same block with [LazyEngine.reduce];
    - [run_value]: the value-level driver ([ValueDriver.value_compare],
      WP-V1), lazy δ ([eager = false], the kernel's) or eager δ.
    WP-V1: pointed at E1's [engine_compare reduce Σ universes fuel …]
    (the E1 review), [old_engine := fun n Σ => template_whnf Σ universes n].
    The harness (harness.ml) calls the extracted [engine_compare] with its
    own instrumented engine closures; these definitions are what it
    extracts and what the in-Rocq checks below run. *)
From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Template Require Import Ast AstUtils TemplateBasicAst.
From Partial Require Import Partial.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts.
From MetaRocq.LazyLegacy Require Import TemplateConversionFuel TemplateConversionEngine.
From MetaRocq.Lazy Require Import LazyEngine ValueEngine ValueEngineView ValueDriver.
From MetaRocq.Lazy Require ValueLazy ValueEager ValueDriverLazy ValueDriverEager TemplateSyntacticShortcut.
From MetaRocq.Lazy Require PartialLazy ValueCall ValueDriverTree ValueTreeEngine ValueDirectModel.
From MetaRocq.LazyBench Require Import BenchProblems BenchFamilies BenchRows BenchV4Block.
Import ListNotations.

Definition universes := template_exact_universes.

Definition lazy_engine : nat -> E.global_declarations -> E.context -> T.term -> option T.term :=
  fun n Σ Γ t => LazyEngine.reduce n Σ Γ t.
Definition old_engine : nat -> E.global_declarations -> E.context -> T.term -> option T.term :=
  fun n Σ => template_whnf Σ universes n.

Definition run_old (p : problem) : partial (option bool) :=
  isconv_template_split (pb_env p) universes (pb_ctx p) (pb_type p) (pb_sort p) (pb_left p) (pb_right p).
Definition run_fuelold (p : problem) (fuel : nat) : option bool :=
  template_compare (pb_env p) universes fuel (pb_ctx p) (pb_type p) (pb_sort p) (pb_left p) (pb_right p).
Definition run_engine (engine : nat -> E.global_declarations -> E.context -> T.term -> option T.term)
    (p : problem) (fuel : nat) : option bool :=
  engine_compare engine (pb_env p) universes fuel (pb_ctx p) (pb_type p) (pb_sort p) (pb_left p) (pb_right p).
Definition run_engine_old (p : problem) := run_engine old_engine p.
Definition run_engine_lazy (p : problem) := run_engine lazy_engine p.

(** WP-V1: the value-level driver, and its two stages for the split
    timing ([value_compare] = [value_pre], then [value_load]; [value_run]). *)
Definition run_value (eager : bool) (p : problem) (fuel : nat) : option bool :=
  value_compare eager (pb_env p) universes fuel (pb_ctx p) (pb_type p) (pb_sort p) (pb_left p) (pb_right p).
(** WP-V1 (spec v6.1): lv-V4's verified block, the functor
    [ValueDriverSound] applied to the engine's operations
    ([BenchV4Inst]: lazy δ [VL], eager δ [VE], the prototype extension
    [VO] with δ-on full weak heads), the kernel's default oracle; its two
    stages for the split timing.  [mode]: 0 lazy, 1 eager, 2 lazy-on; WP-V6a S0: 3 δ-off loop, 4 δ-off
    zipper loop, 5 δ-on loop. *)
Definition run_v4 (mode : nat) (p : problem) (fuel : nat) : option bool :=
  (match mode with 0 => VL.value_compare | 1 => VE.value_compare | 2 => VO.value_compare
   | 3 => VOL.value_compare | 4 => VOZ.value_compare | _ => VNL.value_compare end)
    (pb_env p) universes v4_kernel_oracle fuel (pb_ctx p) (pb_type p) (pb_sort p) (pb_left p) (pb_right p).
Definition v4_load_p (mode : nat) (p : problem) (fuel : nat) : option (vprog * list ILLazyMachine.tvalue) :=
  (match mode with 1 => EagerValueOps.load | _ => LazyValueOps.load end)
    fuel (pb_env p) (pb_ctx p) (VL.value_goals (pb_ctx p) (pb_type p) (pb_left p) (pb_right p)).
Definition v4_run_p (mode : nat) (p : problem) (fuel : nat) (L : vprog * list ILLazyMachine.tvalue) : option bool :=
  match L with
  | (P, vA :: vt :: vu :: hyps) =>
      (match mode with 0 => VL.vcompare | 1 => VE.vcompare | 2 => VO.vcompare
       | 3 => VOL.vcompare | 4 => VOZ.vcompare | _ => VNL.vcompare end)
        (pb_env p) universes v4_kernel_oracle P fuel hyps vA (pb_sort p) vt vu
  | _ => None
  end.
(** WP-V7: the verified block itself, extracted ([ValueDriverLazy.BL] /
    [ValueDriverEager.BE], the functor [ValueDriverBlock] applied to the
    proved engines' operations, [ValueLazy.LazyValueOperations] /
    [ValueEager.EagerValueOperations]); the oracle is [kernel_oracle]
    below, lv-lazy-pr's [kernel_oracle] (that file is
    retired on this base, WP-U1), the same as [v4_kernel_oracle].
    [mode]: 0 lazy, 1 eager.  Its two stages for the split timing, one pair
    per engine (their programs have different types). *)
(** Rocq's [Conv_oracle] default at [l2r = false]: unfold the variable
    first, otherwise the right side. *)
Definition kernel_oracle (k1 k2 : kername + nat) : bool :=
  match k1, k2 with inr _, inl _ => true | _, _ => false end.
Definition run_vb (mode : nat) (p : problem) (fuel : nat) : option bool :=
  (match mode with 0 => ValueDriverLazy.BL.value_compare | _ => ValueDriverEager.BE.value_compare end)
    (pb_env p) universes kernel_oracle fuel (pb_ctx p) (pb_type p) (pb_sort p)
    (pb_left p) (pb_right p).
Definition vb_goals (p : problem) : list T.term :=
  ValueDriverLazy.BL.value_goals (pb_ctx p) (pb_type p) (pb_left p) (pb_right p).
Definition vb_load_lazy (p : problem) (fuel : nat) :=
  ValueLazy.LazyValueOperations.load fuel (pb_env p) (pb_ctx p) (vb_goals p).
Definition vb_run_lazy (p : problem) (fuel : nat) L : option bool :=
  match L with
  | (P, vA :: vt :: vu :: hyps) =>
      ValueDriverLazy.BL.vcompare universes kernel_oracle P fuel hyps vA
        (pb_sort p) vt vu
  | _ => None
  end.
Definition vb_load_eager (p : problem) (fuel : nat) :=
  ValueEager.EagerValueOperations.load fuel (pb_env p) (pb_ctx p) (vb_goals p).
Definition vb_run_eager (p : problem) (fuel : nat) L : option bool :=
  match L with
  | (P, vA :: vt :: vu :: hyps) =>
      ValueDriverEager.BE.vcompare universes kernel_oracle P fuel hyps vA
        (pb_sort p) vt vu
  | _ => None
  end.
(** WP-U7i: the fuel-free engines as extracted for the checker
    ([ValueTreeEngine.value_compare_p_lazy] / [_eager], the drivers of
    [ValueEngines.lazy_engine] / [eager_engine]: [computational_pfix] over
    [ValueTreeEngine.ebody], no fuel); [run_vt] is the comparator itself,
    [vt_pre]/[vt_load]/[vt_run] its three stages for the split timing
    (literally [value_compare_pw]'s body: the syntactic shortcut and the
    SProp test, the load run [Cload], the comparison run [Cdr … Dcompare]). *)
Definition run_vt (eager : bool) (p : problem) : partial (option bool) :=
  (if eager then ValueTreeEngine.value_compare_p_eager else ValueTreeEngine.value_compare_p_lazy)
    (pb_env p) universes (pb_ctx p) (pb_type p) (pb_sort p) (pb_left p) (pb_right p).
Definition vt_pre (p : problem) : option bool :=
  if TemplateSyntacticShortcut.TemplateSyntacticComparisonS.template_syntax_equal_s (pb_left p) (pb_right p)
  then Some true else
  if Sort.is_sprop (pb_sort p) then Some true else None.
Definition vt_load (eager : bool) (p : problem) : partial (option (ValueCall.pprog * list ILLazyMachine.tvalue)) :=
  PartialLazy.computational_pfix_fast ValueTreeEngine.ebody ValueTreeEngine.ev_sel ValueTreeEngine.ev_fast
    (ValueCall.Cload eager (pb_env p) (pb_ctx p)
       (ValueDriverTree.value_goals (pb_ctx p) (pb_type p) (pb_left p) (pb_right p))).
Definition vt_run (p : problem) (L : ValueCall.pprog * list ILLazyMachine.tvalue) : partial (option bool) :=
  match L with
  | (P, vA :: vt :: vu :: hyps) =>
      PartialLazy.computational_pfix_fast ValueTreeEngine.ebody ValueTreeEngine.ev_sel ValueTreeEngine.ev_fast
        (ValueCall.Cdr universes ValueDirectModel.kernel_oracle true P
           (ValueCall.Dcompare hyps vA (pb_sort p) vt vu))
  | _ => p_ret None
  end.
Definition value_pre (p : problem) (fuel : nat) : option bool :=
  if TemplateSyntacticShortcut.TemplateSyntacticComparison.template_syntax_equal fuel (pb_left p) (pb_right p) then Some true else
  if Sort.is_sprop (pb_sort p) then Some true else None.
Definition value_load_p (eager : bool) (p : problem) (fuel : nat) : option (vprog * list ILLazyMachine.tvalue) :=
  value_load eager fuel (pb_env p) (pb_ctx p) (pb_type p) (pb_left p) (pb_right p).
Definition value_run_p (p : problem) (fuel : nat) (L : vprog * list ILLazyMachine.tvalue) : option bool :=
  value_run universes fuel (pb_sort p) L.

(** A prototype knob, not part of the plan's design: answer a term whose
    shape is already weak-head normal (a constructor, inductive or sort
    head, an unapplied binder, an assumption head) without calling the
    engine.  The old reducer does this implicitly (it looks at the head
    only); the lazy engine translates the whole term first.  Harness side
    [elazyskip]. *)
Definition whnf_shape (Γ : E.context) (t : T.term) : bool :=
  let '(h, args) := AstUtils.decompose_app t in
  match h with
  | T.tConstruct _ _ _ | T.tInd _ _ | T.tSort _ => true
  | T.tProd _ _ _ | T.tLambda _ _ _ => match args with [] => true | _ => false end
  | T.tRel k => match nth_error Γ k with
    | Some d => match d.(TemplateBasicAst.decl_body) with None => true | Some _ => false end
    | None => false end
  | _ => false
  end.
Definition skip_engine (engine : nat -> E.global_declarations -> E.context -> T.term -> option T.term)
  : nat -> E.global_declarations -> E.context -> T.term -> option T.term :=
  fun n Σ Γ t => if whnf_shape Γ t then Some t else engine n Σ Γ t.

(** The undecided pairs: both drivers must answer [None]. *)
Definition var_pair : problem :=
  {| pb_env := pb_env row_mul30; pb_ctx := []; pb_type := pb_type row_mul30; pb_sort := Sort.type0;
     pb_left := T.tVar "x"%bs; pb_right := T.tVar "y"%bs; pb_expect := None; pb_fuel := None |}.
Definition fuel_exhausted : problem :=
  {| pb_env := pb_env row_mul100; pb_ctx := []; pb_type := pb_type row_mul100; pb_sort := Sort.type0;
     pb_left := pb_left row_mul100; pb_right := pb_right row_mul100; pb_expect := None; pb_fuel := Some 50 |}.

Definition all_rows : list (String.t * problem) :=
  family_rows ++ quoted_rows ++ [("undecided_var"%bs, var_pair); ("undecided_fuel"%bs, fuel_exhausted)].

(** In-Rocq sanity checks (small rows, [vm_compute], unary fuel). *)
Example beta_8_fuelold : run_fuelold (beta_chain 8) 1000 = Some true. Proof. vm_compute. reflexivity. Qed.
Example beta_8_engine_old : run_engine_old (beta_chain 8) 1000 = Some true. Proof. vm_compute. reflexivity. Qed.
Example beta_8_lazy : run_engine_lazy (beta_chain 8) 1000 = Some true. Proof. vm_compute. reflexivity. Qed.
Example mul30_lazy : run_engine_lazy row_mul30 5000 = Some true. Proof. vm_compute. reflexivity. Qed.
Example mul30_neq_lazy : run_engine_lazy row_mul30_neq 5000 = Some false. Proof. vm_compute. reflexivity. Qed.
Example beta_8_value : run_value false (beta_chain 8) 1000 = Some true. Proof. vm_compute. reflexivity. Qed.
Example mul30_v4 : run_v4 0 row_mul30 20000 = Some true. Proof. vm_compute. reflexivity. Qed.
Example mul30_v4_eager : run_v4 1 row_mul30 20000 = Some true. Proof. vm_compute. reflexivity. Qed.
Example mul30_v4_on : run_v4 2 row_mul30 20000 = Some true. Proof. vm_compute. reflexivity. Qed.
Example mul30_neq_v4 : run_v4 0 row_mul30_neq 20000 = Some false. Proof. vm_compute. reflexivity. Qed.
Example mul30_value : run_value false row_mul30 20000 = Some true. Proof. vm_compute. reflexivity. Qed.
Example mul30_value_eager : run_value true row_mul30 20000 = Some true. Proof. vm_compute. reflexivity. Qed.
Example mul30_neq_value : run_value false row_mul30_neq 20000 = Some false. Proof. vm_compute. reflexivity. Qed.
Example mul30_neq_value_eager : run_value true row_mul30_neq 20000 = Some false. Proof. vm_compute. reflexivity. Qed.
(* The row_mul30 instances of run_vb need more than 20G in vm_compute (NF-0, RESULTS-nf0.md); the
   value-driver sanity checks use beta_chain 8 instead, as the other small checks above. *)
Example beta_8_vb : run_vb 0 (beta_chain 8) 1000 = Some true. Proof. vm_compute. reflexivity. Qed.
Example beta_8_vb_eager : run_vb 1 (beta_chain 8) 1000 = Some true. Proof. vm_compute. reflexivity. Qed.
