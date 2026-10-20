(* Distributed under the terms of the MIT license. *)
(** * Extraction of the export, check, print pipeline

    The executable runs [checker_main_bounded executable_resources
    infinite_fuel]; [checker_main_bounded_sound] is its specification.  What
    it trusts beyond the Rocq theorem:

    - [executable_resources]: the metatheoretic hypotheses of
      [TemplateQuoteCheck] (injectivity, normalization, comparison
      injectivity), which are squashed and erased, and the guard checker
      [unchecked_guard_checker assumed_guarded], which accepts every
      recursive block: the guard condition is not checked;
    - [infinite_fuel], a parameter realized by the cyclic natural
      [let rec f = S f in f].  The checker only consumes fuel by matching on
      it, so a terminating run peels finitely many [S] and agrees with
      [checker_main_bounded] at that finite fuel, where the theorem applies;
    - Rocq's extraction, the OCaml realizations of [bool], [list], [option],
      [byte] (as [char]) and of the primitive integers, floats and strings,
      and the shell [main.ml], which converts OCaml strings to bytestrings.

    [Inputs.v] holds the test inputs and the extraction command. *)
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import config.
From MetaRocq.SafeChecker Require Import TemplateQuoteCheck
  TemplateUnboundedChecker TemplateExportPipeline.
From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlChar ExtrOCamlInt63
  ExtrOCamlFloats ExtrOCamlPString.

(** ** The executable *)

(** The guard condition is not checked: [unchecked_guard_checker]. *)
Definition executable_resources : environment_resources sprop_checker_flags :=
  resources_without_fuel quoted_resources.

Parameter infinite_fuel : nat.
Extract Constant infinite_fuel => "let rec f = Datatypes.S f in f".

Definition run_checker (s : string) : checker_outcome :=
  checker_main_bounded executable_resources infinite_fuel s.
