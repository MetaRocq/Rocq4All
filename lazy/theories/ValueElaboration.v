(* Distributed under the terms of the MIT license. *)
(** * ValueElaboration.v — the verified value engines as the elaborator's conversion (WP-V7)

    The checker's elaborator asks ONE conversion function, the field
    [compare_annotated] of its engine record ([TemplateAnnotationSearch]),
    which the resources supply as [res_compare] (the kernel's shape:
    [Typeops] asks [conv]).  The old checker's is the certified comparator
    [isconv_term_view] ([principal_resources]).  Here: the value-level driver
    ([ValueDriverBlock], extracted as [ValueDriverLazy.BL] /
    [ValueDriverEager.BE]) on the lazy and the eager engine.

    - An acceptance ([Some true]) is justified by
      [template_direct_verdict_block_lazy]/[_eager] (V4, FINAL.md), a
      rejection ([Some false]) likewise (its [rejections] premise is V5's
      rejection soundness): the engine's rejection is FINAL (decision D4).
    - [None] (the driver's LIMITs, FINAL.md §6; at the checker's cyclic
      fuel never fuel exhaustion) falls back to the resources' own
      comparator, the old one for [quoted_resources].
    - The engine runs on the Template translation of the environment the
      walk maintains ([declsT], step 3b); [None] there (a declaration with
      no translation) falls back as well.
    - [fuel] is the checker's: [lazy_resources fuel res] is applied to the
      executable's [infinite_fuel] in [pipeline/Driver.v], the same value the
      elaborator runs at.  The engine only matches on it (WP-V7 §0 F4).
    - [kernel_oracle] is Rocq's [Conv_oracle] default at [l2r = false]
      (unfold the variable first, otherwise the right side); the theorems
      hold for every oracle.

    No new assumption: the verdict theorems' 36 are among the checker's 40
    ([lazy/gates/WP-V7.md]). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICGuardCondition.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import PCUICSafeConversion PCUICSafeConversionComplete
  TemplateConversion TemplateAnnotationSearch TemplateEnvCheck.
From MetaRocq.Lazy Require Import ValueDriverLazy ValueDriverEager.

Set Default Goal Selector "!".

(** Rocq's [Conv_oracle.dep_order] at [l2r = false]: a variable ([inr],
    a de Bruijn level) is unfolded before a constant, otherwise the right
    side ([lazy/bench/BenchV4Block.v]). *)
Definition kernel_oracle (k1 k2 : kername + nat) : bool :=
  match k1, k2 with inr _, inl _ => true | _, _ => false end.

(** Every comparator's answer is the same: a verdict carries the
    cumulativity or its refutation. *)
Lemma verdict_answer_unique {P : Type} (v w : conversion_verdict P) :
  verdict_answer v = verdict_answer w.
Proof. destruct v as [p|n], w as [p'|n']; try reflexivity; exfalso; auto. Qed.

Section Comparators.
Context {cf : checker_flags}
  (inj : forall Σ : global_env_ext, ∥ wf Σ ∥ -> ∥ Property1 Σ ∥)
  (norm : forall Σ : global_env_ext, ∥ wf Σ ∥ -> ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (cmp : forall Σ : global_env_ext, ∥ wf Σ ∥ -> ∥ DeclarativeComparisonInjectivity Σ ∥)
  (guard_dec : forall (Σ : global_env_ext) kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
  (fallback : environment_comparator)
  (fuel : nat).

(** The lazy engine as an [environment_comparator]. *)
Definition lazy_comparator : environment_comparator.
Proof.
  intros Σ wfΣ declsT htrans Γ t u A s ht hu hAs.
  destruct declsT as [decls|]; [|exact (fallback Σ wfΣ None htrans Γ t u A s ht hu hAs)].
  destruct (BL.value_compare decls (template_constraint_universes (global_ext_constraints Σ))
    kernel_oracle fuel (trans_local Γ) (trans A) s (trans t) (trans u)) as [[|]|] eqn:computed.
  - apply ConvAccepted.
    destruct wfΣ as [w]. destruct (inj Σ (sq w)) as [i], (norm Σ (sq w)) as [n], (cmp Σ (sq w)) as [c].
    destruct htrans as [tr], ht as [ht], hu as [hu], hAs as [hAs].
    exact (proj1 (template_direct_verdict_block_lazy w i n c (guard_dec Σ) (@guard_checking_correct cf)
      (tr decls eq_refl) kernel_oracle fuel hAs ht hu computed) eq_refl).
  - apply ConvRejected. intros conv.
    destruct wfΣ as [w]. destruct (inj Σ (sq w)) as [i], (norm Σ (sq w)) as [n], (cmp Σ (sq w)) as [c].
    destruct htrans as [tr], ht as [ht], hu as [hu], hAs as [hAs].
    discriminate (proj2 (template_direct_verdict_block_lazy w i n c (guard_dec Σ) (@guard_checking_correct cf)
      (tr decls eq_refl) kernel_oracle fuel hAs ht hu computed) conv).
  - exact (fallback Σ wfΣ (Some decls) htrans Γ t u A s ht hu hAs).
Defined.

(** The eager engine, likewise. *)
Definition eager_comparator : environment_comparator.
Proof.
  intros Σ wfΣ declsT htrans Γ t u A s ht hu hAs.
  destruct declsT as [decls|]; [|exact (fallback Σ wfΣ None htrans Γ t u A s ht hu hAs)].
  destruct (BE.value_compare decls (template_constraint_universes (global_ext_constraints Σ))
    kernel_oracle fuel (trans_local Γ) (trans A) s (trans t) (trans u)) as [[|]|] eqn:computed.
  - apply ConvAccepted.
    destruct wfΣ as [w]. destruct (inj Σ (sq w)) as [i], (norm Σ (sq w)) as [n], (cmp Σ (sq w)) as [c].
    destruct htrans as [tr], ht as [ht], hu as [hu], hAs as [hAs].
    exact (proj1 (template_direct_verdict_block_eager w i n c (guard_dec Σ) (@guard_checking_correct cf)
      (tr decls eq_refl) kernel_oracle fuel hAs ht hu computed) eq_refl).
  - apply ConvRejected. intros conv.
    destruct wfΣ as [w]. destruct (inj Σ (sq w)) as [i], (norm Σ (sq w)) as [n], (cmp Σ (sq w)) as [c].
    destruct htrans as [tr], ht as [ht], hu as [hu], hAs as [hAs].
    discriminate (proj2 (template_direct_verdict_block_eager w i n c (guard_dec Σ) (@guard_checking_correct cf)
      (tr decls eq_refl) kernel_oracle fuel hAs ht hu computed) conv).
  - exact (fallback Σ wfΣ (Some decls) htrans Γ t u A s ht hu hAs).
Defined.

(** The transfer lemmas: the engines answer as the certified comparator
    (hence the checker with the engine accepts exactly what the old one
    accepts; the completeness theorems, generic in the comparator, apply). *)
Lemma lazy_comparator_answer Σ wfΣ declsT htrans Γ t u A s ht hu hAs :
  verdict_answer (lazy_comparator Σ wfΣ declsT htrans Γ t u A s ht hu hAs) =
  conversion_answer (isconv_term_view wfΣ (inj Σ wfΣ) (norm Σ wfΣ) (cmp Σ wfΣ) ht hu hAs).
Proof. rewrite <- verdict_answer_of. apply verdict_answer_unique. Qed.

Lemma eager_comparator_answer Σ wfΣ declsT htrans Γ t u A s ht hu hAs :
  verdict_answer (eager_comparator Σ wfΣ declsT htrans Γ t u A s ht hu hAs) =
  conversion_answer (isconv_term_view wfΣ (inj Σ wfΣ) (norm Σ wfΣ) (cmp Σ wfΣ) ht hu hAs).
Proof. rewrite <- verdict_answer_of. apply verdict_answer_unique. Qed.
End Comparators.

(** The resources with the engine as conversion: only [res_compare]
    changes; the old comparator stays the fallback. *)
Definition lazy_resources {cf : checker_flags} (fuel : nat) (res : elaboration_resources cf) :
    elaboration_resources cf :=
  {| res_inj := res_inj res; res_norm := res_norm res;
     res_comparison_injectivity := res_comparison_injectivity res;
     res_guard := res_guard res;
     res_compare := lazy_comparator (res_inj res) (res_norm res) (res_comparison_injectivity res)
       (res_guard res) (res_compare res) fuel;
     res_fuel := res_fuel res |}.

Definition eager_resources {cf : checker_flags} (fuel : nat) (res : elaboration_resources cf) :
    elaboration_resources cf :=
  {| res_inj := res_inj res; res_norm := res_norm res;
     res_comparison_injectivity := res_comparison_injectivity res;
     res_guard := res_guard res;
     res_compare := eager_comparator (res_inj res) (res_norm res) (res_comparison_injectivity res)
       (res_guard res) (res_compare res) fuel;
     res_fuel := res_fuel res |}.
