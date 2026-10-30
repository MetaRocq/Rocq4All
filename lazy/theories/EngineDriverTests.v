(* Distributed under the terms of the MIT license. *)
(** * The engine-driven block run by [vm_compute] (WP-E1)

    [TemplateConversionEngine]'s block with [reduce := LazyEngine.reduce]
    (the definition of [LazyEngine.reduce]), on [LazyEngineTests]'
    environment, against the old block: β, the cofixpoint under a
    projection (declined by the engine since C0), the singleton elimination (driver step),
    a singleton under a relevant case (driver step under a frame), and two
    conversions. *)
From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Template Require Import Ast AstUtils TemplateBasicAst.
From MetaRocq.Lazy Require Import LazyEngine LazyEngineTests.
From MetaRocq.SafeChecker Require Import TemplateConversion.
From MetaRocq.LazyLegacy Require Import TemplateConversionFuel TemplateConversionEngine.
Import ListNotations.

Definition ew t := engine_whnf reduce env template_exact_universes 10 [] t.
Definition ow t := template_whnf env template_exact_universes 10 [] t.

Example ed_beta : ew (R.mkApps id_ [tru]) = Some tru /\ ow (R.mkApps id_ [tru]) = Some tru.
Proof. vm_compute. split; reflexivity. Qed.
(* C0 (W-PLAN §14): the lazy front declines cofixpoints; the old block unfolds. *)
Example ed_cofix_proj :
  ew (R.tProj head (R.tCoFix (stream_block tru) 0)) = None /\
  ow (R.tProj head (R.tCoFix (stream_block tru) 0)) = Some tru.
Proof. vm_compute. split; reflexivity. Qed.
Example ed_singleton :
  ew (proof_case (R.tConstruct proof_ind 0 [])) = Some tru /\
  ow (proof_case (R.tConstruct proof_ind 0 [])) = Some tru.
Proof. vm_compute. split; reflexivity. Qed.
Example ed_singleton_under_case :
  ew (case_ (proof_case (R.tConstruct proof_ind 0 [])) fls) = Some fls /\
  ow (case_ (proof_case (R.tConstruct proof_ind 0 [])) fls) = Some fls.
Proof. vm_compute. split; reflexivity. Qed.
Example ed_conv_true :
  isconv_template_direct_engine reduce env template_exact_universes 20 [] B Sort.type0 (R.mkApps id_ [tru]) tru = Some true.
Proof. vm_compute. reflexivity. Qed.
Example ed_conv_false :
  isconv_template_direct_engine reduce env template_exact_universes 20 [] B Sort.type0 (R.mkApps id_ [tru]) fls = Some false.
Proof. vm_compute. reflexivity. Qed.
