(* Distributed under the terms of the MIT license. *)
(** * Extraction of the import, check, print pipeline

    The fork selects exactly one propositional sort per [checker_flags]
    ([config]): [sprop_checker_flags] has [SProp] and no [Prop],
    [prop_checker_flags] has [Prop] and no [SProp].  The executable checks
    with either, chosen per run ([main.ml]: [--sprop], the default, or
    [--prop]):

    - [--sprop] runs [run_checker_sprop], that is [unified_main_bounded
      (cf := sprop_checker_flags) executable_sprop_resources infinite_fuel];
    - [--prop] runs [run_checker_prop], that is [unified_main_bounded
      (cf := prop_checker_flags) executable_prop_resources infinite_fuel];
    - [--engine=lazy|eager] (WP-V7; the default is [--engine=old], the
      above) runs [run_checker_{sprop,prop}_{lazy,eager}], that is
      [unified_main_bounded] at [executable_*_resources_{lazy,eager}],
      whose only difference from [executable_*_resources] is the
      elaborator's conversion ([res_compare]): the verified value engine
      ([ValueElaboration.lazy_resources]/[eager_resources], the value-level
      driver [ValueDriverBlock] on [ValueLazy.LazyValueOperations]/
      [ValueEager.EagerValueOperations], the proved operations) at the
      same [infinite_fuel], falling back to the certified comparator where
      the engine answers nothing (its LIMITs).  The specification is the
      same theorem at the same assumptions.

    Both read either dialect ([ImportUnified.import_env]: a [rocq4all]
    file or a Lean export, detected by its meta line).
    [unified_main_bounded_sound], generic in the flags and the resources,
    is the specification of both.  Their last argument is the definedness
    of [import_env s] (partial because the translation of a Lean export may
    not terminate); it is a proof, and extraction erases it: the extracted
    [unified_main_bounded] evaluates [(import_env s).value __], and a run
    that does not terminate gives no verdict.  What
    they trust beyond the Rocq theorem:

    - [executable_sprop_resources] and [executable_prop_resources]: the
      metatheoretic hypotheses of [TemplateQuoteCheck] (injectivity,
      normalization, comparison injectivity) at the respective flags,
      [assumed_*] and [assumed_prop_*], which are squashed and erased, and
      the guard checker [unchecked_guard_checker assumed_guarded], which
      accepts every recursive block: the guard condition is not checked;
    - [infinite_fuel], a parameter realized by the cyclic natural
      [let rec f = S f in f].  The checker and the value engine only
      consume fuel by matching on it, so a terminating run peels finitely
      many [S] and agrees with [unified_main_bounded] at that finite fuel,
      where the theorem applies;
    - for [--engine=lazy|eager]: [Thunk] (il2's sealed suspensions,
      [lazy/il2/Thunk.v]) realized as OCaml's [Lazy.t] (the four directives
      below, il2's [extract/Extract.v]): the carrier [Thunk.Thunk.thunk_] as
      ['a Lazy.t], [delay] as [lazy (f ())], [force] as [Lazy.force], [pure]
      as [Lazy.from_val].  The Rocq model is call by name ([force (delay f)
      = f tt]); [Lazy] computes the same function with memoisation;
      [#[private(matching)]] seals the carrier, so no term outside Thunk.v
      matches on it, the extracted types agree and no [Obj.magic] bridges
      them; [Lazy.Undefined] is unreachable (no cyclic value is built: the
      global slots are filled by dependency prefix).  The default engine
      does not use it;
    - Rocq's extraction, the OCaml realizations of [bool], [list], [option],
      [byte] (as [char]) and of the primitive integers, floats and strings,
      and the shell [main.ml], which converts OCaml strings to bytestrings.

    The shell also sets the OCaml GC policy before the run (WP-KP item 0):
    Rocq's own ([sysinit/coqinit.ml]: a 32 Mword minor heap, space_overhead
    120; kept as the runtime's if [OCAMLRUNPARAM] is set), the same for every
    engine.  It is a runtime setting only: no value the extracted code
    computes depends on it, and it adds nothing to the trusted base.

    The other entry points have no theorem and cannot accept: [reprint]
    prints a file back in its dialect ([ImportUnified.reprint]),
    [detect_dialect] serves the shell's [--rocq]/[--lean], and
    [bisect_sprop]/[bisect_prop] locate the first declaration whose prefix
    the checker rejects.

    [Inputs.v] holds the test inputs and the extraction command. *)
From Partial Require Import Util Partial.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import config Kernames.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateQuoteCheck TemplateEnvCheck
  TemplateIndCheck TemplateUnboundedChecker TemplateExportPipeline.
From MetaRocq.Export Require LeanTranslate ImportUnified.
From MetaRocq.Lazy Require ValueElaboration.
From IL2 Require Thunk.
Import LeanTranslate(import_result(..)).
Import ImportUnified(dialect(..), detect_dialect, import_env, reprint).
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

(** [--engine=lazy|eager]: the same resources with the value engine as the
    elaborator's conversion, at the same fuel. *)
Definition executable_sprop_resources_lazy : environment_resources sprop_checker_flags :=
  resources_without_fuel (ValueElaboration.lazy_resources infinite_fuel quoted_resources).
Definition executable_prop_resources_lazy : environment_resources prop_checker_flags :=
  resources_without_fuel (ValueElaboration.lazy_resources infinite_fuel quoted_prop_resources).
Definition executable_sprop_resources_eager : environment_resources sprop_checker_flags :=
  resources_without_fuel (ValueElaboration.eager_resources infinite_fuel quoted_resources).
Definition executable_prop_resources_eager : environment_resources prop_checker_flags :=
  resources_without_fuel (ValueElaboration.eager_resources infinite_fuel quoted_prop_resources).

(* il2 extract/Extract.v (thunks, M2b R7b C41, R8b C75): the sealed
   suspensions as OCaml's [Lazy.t]; see the header.  Not [Extraction
   Implicit ILLazyMachine.Tthunk [1]] (il2's R7c): the weak-head readback
   reads a thunk's ghost, so it is kept (as lazy/bench/BenchExtract.v). *)
Extract Inductive Thunk.Thunk.thunk_ => "Lazy.t" ["Lazy.from_fun"] "(fun k t -> k (fun () -> Lazy.force t))".
Extract Inlined Constant Thunk.Thunk.delay => "(fun f -> lazy (f ()))".
Extract Inlined Constant Thunk.Thunk.force => "Lazy.force".
Extract Inlined Constant Thunk.Thunk.pure => "Lazy.from_val".

Definition run_checker_sprop (s : string) : defined (import_env s) -> checker_outcome :=
  unified_main_bounded executable_sprop_resources infinite_fuel s.
Definition run_checker_prop (s : string) : defined (import_env s) -> checker_outcome :=
  unified_main_bounded executable_prop_resources infinite_fuel s.
Definition run_checker_sprop_lazy (s : string) : defined (import_env s) -> checker_outcome :=
  unified_main_bounded executable_sprop_resources_lazy infinite_fuel s.
Definition run_checker_prop_lazy (s : string) : defined (import_env s) -> checker_outcome :=
  unified_main_bounded executable_prop_resources_lazy infinite_fuel s.
Definition run_checker_sprop_eager (s : string) : defined (import_env s) -> checker_outcome :=
  unified_main_bounded executable_sprop_resources_eager infinite_fuel s.
Definition run_checker_prop_eager (s : string) : defined (import_env s) -> checker_outcome :=
  unified_main_bounded executable_prop_resources_eager infinite_fuel s.

(** ** Bisection (diagnostics only)

    The declarations of [Σ] are newest first; [prefix Σ k] keeps the [k]
    oldest.  The binary search keeps a [lo] whose prefix is accepted (the
    empty one, at first) and a [hi] whose prefix is rejected (the whole
    environment), and returns the first rejected prefix length [k] with
    the name of its newest declaration. *)
Definition prefix (Σ : Ast.Env.global_env) (k : nat) : Ast.Env.global_env :=
  let ds := Σ.(Ast.Env.declarations) in
  {| Ast.Env.universes := Σ.(Ast.Env.universes);
     Ast.Env.declarations := skipn (#|ds| - k) ds;
     Ast.Env.retroknowledge := Σ.(Ast.Env.retroknowledge) |}.

Definition accepts {cf : checker_flags} (res : elaboration_resources cf)
    (Σ : Ast.Env.global_env) : bool :=
  match check_template_environment_bounded res Σ with
  | Some _ => true
  | None => false
  end.

Fixpoint bisect_search {cf : checker_flags} (res : elaboration_resources cf)
    (Σ : Ast.Env.global_env) (steps lo hi : nat) : nat :=
  match steps with
  | 0 => hi
  | S steps =>
    if hi - lo <=? 1 then hi
    else
      let mid := Nat.div (lo + hi) 2 in
      if accepts res (prefix Σ mid) then bisect_search res Σ steps mid hi
      else bisect_search res Σ steps lo mid
  end.

Definition bisect {cf : checker_flags} (res : environment_resources cf) (s : string)
    (h : defined (import_env s)) : option (nat * string) :=
  match value (import_env s) h with
  | ImportOk Σ =>
    let res := resources_at_fuel res infinite_fuel in
    let ds := Σ.(Ast.Env.declarations) in
    if accepts res Σ then None
    else
      let k := bisect_search res Σ #|ds| 0 #|ds| in
      match nth_error ds (#|ds| - k) with
      | Some (kn, _) => Some (k, string_of_kername kn)
      | None => None
      end
  | _ => None
  end.

Definition bisect_sprop (s : string) : defined (import_env s) -> option (nat * string) :=
  bisect executable_sprop_resources s.
Definition bisect_prop (s : string) : defined (import_env s) -> option (nat * string) :=
  bisect executable_prop_resources s.
Definition bisect_sprop_lazy (s : string) : defined (import_env s) -> option (nat * string) :=
  bisect executable_sprop_resources_lazy s.
Definition bisect_prop_lazy (s : string) : defined (import_env s) -> option (nat * string) :=
  bisect executable_prop_resources_lazy s.
Definition bisect_sprop_eager (s : string) : defined (import_env s) -> option (nat * string) :=
  bisect executable_sprop_resources_eager s.
Definition bisect_prop_eager (s : string) : defined (import_env s) -> option (nat * string) :=
  bisect executable_prop_resources_eager s.
