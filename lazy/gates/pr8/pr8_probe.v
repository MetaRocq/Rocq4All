(* PR8-BASELINE probe: the final statements of PR #8 (old_engine) and their
   engine versions at the lazy and eager engines, with Print Assumptions.
   Compile with the lazy load path (lazy/_RocqProject's -R flags). *)
From MetaRocq.SafeChecker Require Import TemplateDirectKernelEnvironment TemplateDirectKernelCompleteness
  TemplateExportPipeline TemplateDirectConversionModel.
From MetaRocq.Lazy Require Import ValueEngines.
Set Printing All.
Set Printing Width 100000.
Check @unified_main_sound.
Check @unified_main_accepted.
Check @unified_roundtrip.
Check @unified_roundtrip_rocq.
Check @unified_roundtrip_lean.
Check @check_template_kernel_environment_sound.
Check @check_template_kernel_environment_complete.
Check @unified_main.
Check @check_template_kernel_environment.
Check @direct_kernel_environment_certificate.
Unset Printing All.
Print Assumptions unified_main_sound.
Print Assumptions unified_main_accepted.
Print Assumptions unified_roundtrip.
Print Assumptions unified_roundtrip_rocq.
Print Assumptions unified_roundtrip_lean.
Print Assumptions check_template_kernel_environment_sound.
Print Assumptions check_template_kernel_environment_complete.
(* The engine versions (pipeline/Driver.v's unified_*_lazy/_eager are these). *)
Definition lazy_main_sound {gc tgc} := @unified_main_with_sound gc tgc lazy_engine.
Definition lazy_main_accepted {gc tgc} := @unified_main_with_accepted gc tgc lazy_engine.
Definition lazy_roundtrip {gc tgc} := @unified_roundtrip_with gc tgc lazy_engine.
Definition lazy_roundtrip_rocq {gc tgc} := @unified_roundtrip_with_rocq gc tgc lazy_engine.
Definition lazy_roundtrip_lean {gc tgc} := @unified_roundtrip_with_lean gc tgc lazy_engine.
Definition eager_main_sound {gc tgc} := @unified_main_with_sound gc tgc eager_engine.
Definition eager_roundtrip {gc tgc} := @unified_roundtrip_with gc tgc eager_engine.
Definition eager_roundtrip_rocq {gc tgc} := @unified_roundtrip_with_rocq gc tgc eager_engine.
Definition eager_roundtrip_lean {gc tgc} := @unified_roundtrip_with_lean gc tgc eager_engine.
Set Printing All.
Set Printing Width 100000.
Check @certify_lazy_engine.
Check @certify_eager_engine.
Check @ValueTreeRoot.lazy_engine_assumptions.
Check @PCUICRed1Guard.guard_red1_stable.
Unset Printing All.
Print ValueTreeRoot.lazy_engine_assumptions.
Print guard_resources.
Print sn_resources.
Print Assumptions lazy_main_sound.
Print Assumptions lazy_main_accepted.
Print Assumptions lazy_roundtrip.
Print Assumptions lazy_roundtrip_rocq.
Print Assumptions lazy_roundtrip_lean.
Print Assumptions eager_main_sound.
Print Assumptions eager_roundtrip.
Print Assumptions eager_roundtrip_rocq.
Print Assumptions eager_roundtrip_lean.
Print Assumptions certify_lazy_engine.
Print Assumptions certify_eager_engine.
