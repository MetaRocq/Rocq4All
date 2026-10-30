From MetaRocq.Lazy Require Import ValueEngines.
Print Assumptions ValueEngines.lazy_engine.
Print Assumptions ValueEngines.eager_engine.
Print Assumptions ValueEngines.certify_lazy_engine.
Print Assumptions ValueEngines.certify_eager_engine.
Print Assumptions ValueTreeRoot.lazy_verdicts_agree.
Print Assumptions ValueTreeRoot.eager_verdicts_agree.
Print Assumptions ValueTreeRoot.staged_lazy_verdicts.
Print Assumptions ValueTreeRoot.staged_eager_verdicts.
Print Assumptions ValueTreeRoot.lazy_verdicts.
Print Assumptions ValueTreeRoot.eager_verdicts.
Print Assumptions ValueDirectModel.agree_staged_verdicts.
Print Assumptions StagedAgree.staged_engine_view_agree.
(* the staged entries of the plugged engines are the engine's entries on the view (LIM-9/10) *)
Example lazy_staged : TemplateDirectConversionModel.engine_staged_model ValueEngines.lazy_engine =
  ValueDirectEntries.staged_entries_model (ValueDirectEntries.staged_view_entries ValueTreeEntries.lazy_entries).
Proof. reflexivity. Qed.
Example eager_staged : TemplateDirectConversionModel.engine_staged_model ValueEngines.eager_engine =
  ValueDirectEntries.staged_entries_model (ValueDirectEntries.staged_view_entries ValueTreeEntries.eager_entries).
Proof. reflexivity. Qed.
(* the quotient decline (PR8's quot_declining, quot_free_sound) was removed by Q4 (8f398a846) *)
Print Assumptions ValueDirectModel.lazy_agree_verdicts.
Print Assumptions ValueEngines.accept_all_guard_red1_stable.
