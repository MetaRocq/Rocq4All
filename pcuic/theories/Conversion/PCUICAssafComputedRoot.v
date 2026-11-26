(* Distributed under the terms of the MIT license. *)
(** Compatibility names retained for the initial investigation. The proved
    rule now lives in the production conversion support library. *)
From MetaRocq.PCUIC Require Export PCUICProductReflection.
Definition assaf_domain_sorted := @PCUICProductReflection.product_domain_sorted.
Definition computed_codomain_reflection := @PCUICProductReflection.computed_codomain_reflection.
