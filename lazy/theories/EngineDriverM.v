(* Distributed under the terms of the MIT license. *)
(** * WP-E1: the direct Template driver on the verified lazy engine

    [EngineDriver] instantiated with [LazyEngineImpl.LazyEngineM] (milestone
    M2): the driver of [safechecker/theories/TemplateConversionEngine.v]
    with [reduce := LazyEngineM.reduce], and its verdict theorems
    [EngineDriverM.template_direct_verdict_engine],
    [EngineDriverM.template_direct_certified_agreement_engine],
    [EngineDriverM.template_direct_fuel_consistent_engine].

    Nothing here converts over [reduce]; the front end's search bound is
    kept opaque anyway (the reviewer's warning on [LazyEngineM.reduce]). *)
From MetaRocq.Lazy Require LazyFront LazyEngineImpl EngineDriver.

Local Opaque LazyFront.closure LazyFront.closure_iter.

Module EngineDriverM := EngineDriver.EngineDriver LazyEngineImpl.LazyEngineM.
