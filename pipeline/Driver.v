(* Distributed under the terms of the MIT license. *)
(** * Extraction of the export, check, print pipeline

    The fork selects exactly one propositional sort per [checker_flags]
    ([config]): [sprop_checker_flags] has [SProp] and no [Prop],
    [prop_checker_flags] has [Prop] and no [SProp].  The executable checks
    with either, chosen per run ([main.ml]: [--sprop], the default, or
    [--prop]):

    - [--sprop] runs [run_checker_sprop], that is [checker_main_bounded
      (cf := sprop_checker_flags) executable_sprop_resources infinite_fuel];
    - [--prop] runs [run_checker_prop], that is [checker_main_bounded
      (cf := prop_checker_flags) executable_prop_resources infinite_fuel].

    [checker_main_bounded_sound], generic in the flags and the resources, is
    the specification of both.  What they trust beyond the Rocq theorem:

    - [executable_sprop_resources] and [executable_prop_resources]: the
      metatheoretic hypotheses of [TemplateQuoteCheck] (injectivity,
      normalization, comparison injectivity) at the respective flags,
      [assumed_*] and [assumed_prop_*], which are squashed and erased, and
      the guard checker [unchecked_guard_checker assumed_guarded], which
      accepts every recursive block: the guard condition is not checked;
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
Definition executable_sprop_resources : environment_resources sprop_checker_flags :=
  resources_without_fuel quoted_resources.
Definition executable_prop_resources : environment_resources prop_checker_flags :=
  resources_without_fuel quoted_prop_resources.

Parameter infinite_fuel : nat.
Extract Constant infinite_fuel => "let rec f = Datatypes.S f in f".

Definition run_checker_sprop (s : string) : checker_outcome :=
  checker_main_bounded executable_sprop_resources infinite_fuel s.
Definition run_checker_prop (s : string) : checker_outcome :=
  checker_main_bounded executable_prop_resources infinite_fuel s.
