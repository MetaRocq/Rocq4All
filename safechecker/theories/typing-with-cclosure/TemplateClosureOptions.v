(* Distributed under the terms of the MIT license. *)
(** A native execution-mode input. Both Boolean choices have the same proved
    reference execution semantics (TemplateClosureEvaluator.backend_mode).
    The source default remains the original reference-scheduled executor. *)
Definition closure_execution_enabled (_:unit):bool := false.
