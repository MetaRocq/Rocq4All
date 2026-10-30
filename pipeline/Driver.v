(* Distributed under the terms of the MIT license. *)
(** Extraction of the partial import, nested-check, print pipeline.

    [streamed_main] is equal to [run_unified_main]. Acceptance soundness and
    the admissible round trip are proved under a kernel certificate; no
    certificate or global termination assumption is a runtime argument.
    A completed refusal is CheckRejected. Nontermination has no verdict.

    The executable checks recursive-block shape, but not
    termination or productivity. Soundness still assumes guard correctness,
    coincidence and obligations, and the normalization/injectivity kernel
    contract. No closed certificate for the unguarded executable is claimed.
    The set-model consistency theorems apply to [structural_guard_checker],
    not to these unguarded executable verdicts.
    Rocq extraction, OCaml primitive realizations and the shell are trusted.
    Diagnostics do not change the verdict.

    The conversion the checker runs is chosen by the shell's [--engine]:
    [--engine=old] (the default) runs [streamed_main], that is
    [run_unified_main_with old_engine] (the split step,
    [TemplateDirectConversionModel.old_engine]); [--engine=lazy] and
    [--engine=eager] run [streamed_main_lazy] / [streamed_main_eager], that
    is [run_unified_main_with] at [engine_lazy := lazy_engine] /
    [engine_eager := eager_engine]: the verified value engines (il2's
    machine on Rocq's conversion structure, lazy or eager,
    [MetaRocq.Lazy.ValueEngines]) as a [conversion_engine], fuel-free
    partial fixpoints ([computational_pfix]) whose conversion falls back
    to the split step where the engine answers nothing, and whose contract
    is a field of the engine.  Their theorems are the statements of
    [run_unified_main_sound] and [streamed_roundtrip] with the engine's
    checker; the certificate is [direct_kernel_environment_certificate_with
    engine sprop], which also carries the engine's assumptions of every
    well-formed environment ([engine_resources engine]; [True] for
    [old_engine]).  For the value engines it is
    [ValueEngines.certify_lazy_engine] / [certify_eager_engine] of
    [direct_kernel_assumptions] and [ValueEngines.sn_resources] (strong
    normalisation of every well-formed environment): like the kernel
    assumptions, a hypothesis of the certificate, not an axiom.

    For [--engine=lazy|eager] the executable also trusts [Thunk] (il2's
    sealed suspensions, [lazy/il2/Thunk.v]) realized as OCaml's [Lazy.t]
    (the four directives of the ENGINE PLUG, il2's [extract/Extract.v]):
    the carrier [Thunk.Thunk.thunk_] as ['a Lazy.t], [delay] as
    [lazy (f ())], [force] as [Lazy.force], [pure] as [Lazy.from_val].
    The Rocq model is call by name ([force (delay f) = f tt]); [Lazy]
    computes the same function with memoisation; [#[private(matching)]]
    seals the carrier, so no term outside Thunk.v matches on it, the
    extracted types agree and no [Obj.magic] bridges them; [Lazy.Undefined]
    is unreachable (no cyclic value is built: the global slots are filled
    by dependency prefix).  The default engine does not use it.

    The shell also sets the OCaml GC policy before the run: Rocq's own
    ([sysinit/coqinit.ml]: a 32 Mword minor heap, space_overhead 120; kept
    as the runtime's if [OCAMLRUNPARAM] is set), the same for every engine.
    It is a runtime setting only: no value the extracted code computes
    depends on it, and it adds nothing to the trusted base.  [bisect] and
    [explain] run the engine of the run. *)
From Partial Require Import Util Partial.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import config Kernames.
From MetaRocq.PCUIC Require Import PCUICGuard.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateDirectConversionModel TemplateDirectKernelEnvironment
  TemplateExportPipeline TemplateNestedExportPipeline TemplateNestedKernelEnvironment TemplateKernelViewErase TemplateRocqRoundtrip.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateDirectUnguardedGuard.
From MetaRocq.Export Require ExportJsonEnv LeanFormat LeanTranslate ImportUnified DialectSpec LeanStream LeanAdmissible.
Import LeanTranslate(import_result(..)).
Import ImportUnified(dialect(..), detect_dialect, import_env, reprint).
From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlChar ExtrOCamlInt63
  ExtrOCamlFloats ExtrOCamlPString.

(** Compact trusted representation, preserving the two string constructors
    and their eliminator. The parser itself remains extracted Rocq code. *)
Extract Inductive bytestring.String.t => "Byte_string.t"
  [ "Byte_string.empty" "Byte_string.cons" ] "Byte_string.case".
Extract Constant bytestring.String.append => "Byte_string.append".
Extract Constant bytestring.String.eqb => "Byte_string.eqb".
Extract Constant bytestring.String.compare =>
  "(fun a b -> match Byte_string.compare a b with 0 -> Eq | n -> if n < 0 then Lt else Gt)".

(** ** The executable *)

(** The same Template guard as the arena extraction. Recursive-block shape is
    checked; termination and productivity remain unchecked. *)
Definition executable_template_guard : TemplateGuardChecker :=
  direct_unguarded_template_guard.

(** The fused reader and original reader give the same partial pipeline. *)
Definition streamed_main {tgc : TemplateGuardChecker} sprop s : partial checker_outcome :=
  p_bind (LeanStream.import_env_stream s) (run_outcome_of_import sprop s).

Theorem streamed_main_equiv {tgc : TemplateGuardChecker} sprop s :
  streamed_main sprop s = run_unified_main sprop s.
Proof.
  unfold streamed_main, run_unified_main. now rewrite LeanStream.import_env_stream_spec.
Qed.

Import DialectSpec(F, spec_of, parse_d, back_d, norm_d, back_equiv_d, equiv_d).
Import ExportJsonEnv(print_env, parse_env, canon_env).
Import TemplateKernelView(kernel_env_view).
Corollary streamed_roundtrip {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop (certificate : direct_kernel_environment_certificate sprop) s out :
  streamed_main sprop s ↦ CheckAccepted out ->
  exists d (f : F (spec_of d)) raw Σt,
    detect_dialect s = Some d /\ parse_d (spec_of d) s = Some f /\
    import_env s ↦ ImportOk raw /\
    run_template_nested_kernel_environment sprop raw ↦ Some Σt /\
    kernel_checked Σt /\
    Σt = kernel_env_view raw /\
    out = print_env Σt /\ parse_env out = Some (canon_env Σt) /\ reprint out = Some out /\
    (admitted d f = true ->
      back_d (spec_of d) f Σt = Some (norm_d (spec_of d) f) /\
      (forall Σ', back_d (spec_of d) f Σ' = Some (norm_d (spec_of d) f) -> back_equiv_d (spec_of d) Σt Σ') /\
      equiv_d (spec_of d) f (norm_d (spec_of d) f) /\
      decls_in_d d f Σt /\
      decls_cover_d d f Σt).
Proof.
  rewrite streamed_main_equiv. apply (run_unified_roundtrip sprop certificate).
Qed.

(** ** The engines ([--engine])

    The fuel-free value engines ([MetaRocq.Lazy.ValueEngines], see the
    header) and il2's sealed suspensions realized as OCaml's [Lazy.t]. *)

(* ===================== ENGINE PLUG (BEGIN) ===================== *)
From MetaRocq.Lazy Require ValueEngines.
From IL2 Require Thunk.
Definition lazy_engine : conversion_engine := ValueEngines.lazy_engine.
Definition eager_engine : conversion_engine := ValueEngines.eager_engine.
Extract Inductive Thunk.Thunk.thunk_ => "Lazy.t" ["Lazy.from_fun"] "(fun k t -> k (fun () -> Lazy.force t))".
Extract Inlined Constant Thunk.Thunk.delay => "(fun f -> lazy (f ()))".
Extract Inlined Constant Thunk.Thunk.force => "Lazy.force".
Extract Inlined Constant Thunk.Thunk.pure => "Lazy.from_val".
(* ====================== ENGINE PLUG (END) ====================== *)

Definition engine_lazy : conversion_engine := lazy_engine.
Definition engine_eager : conversion_engine := eager_engine.

(** The entry points of [--engine=lazy|eager]: [run_unified_main_with] at
    the engine, on the fused reader; [--engine=old] runs [streamed_main]. *)
Definition streamed_main_lazy {tgc : TemplateGuardChecker} sprop s : partial checker_outcome :=
  p_bind (LeanStream.import_env_stream s) (run_outcome_of_import_with engine_lazy sprop s).
Definition streamed_main_eager {tgc : TemplateGuardChecker} sprop s : partial checker_outcome :=
  p_bind (LeanStream.import_env_stream s) (run_outcome_of_import_with engine_eager sprop s).

(** The same on the original reader, for [legacy_checker.exe]. *)
Definition unified_main_lazy {tgc : TemplateGuardChecker} sprop s : partial checker_outcome :=
  run_unified_main_with engine_lazy sprop s.
Definition unified_main_eager {tgc : TemplateGuardChecker} sprop s : partial checker_outcome :=
  run_unified_main_with engine_eager sprop s.

Theorem streamed_main_lazy_equiv {tgc : TemplateGuardChecker} sprop s :
  streamed_main_lazy sprop s = run_unified_main_with engine_lazy sprop s.
Proof.
  unfold streamed_main_lazy, run_unified_main_with. now rewrite LeanStream.import_env_stream_spec.
Qed.
Theorem streamed_main_eager_equiv {tgc : TemplateGuardChecker} sprop s :
  streamed_main_eager sprop s = run_unified_main_with engine_eager sprop s.
Proof.
  unfold streamed_main_eager, run_unified_main_with. now rewrite LeanStream.import_env_stream_spec.
Qed.

(** Their specification: [run_unified_main_with_sound] and
    [run_unified_roundtrip_with] at the engine, that is the statements of
    [run_unified_main_sound] and [streamed_roundtrip] with the engine's
    checker; the certificate also carries the engine's assumptions. *)
Theorem streamed_main_lazy_sound {gc : GuardChecker} {tgc : TemplateGuardChecker}
    sprop (certificate : direct_kernel_environment_certificate_with engine_lazy sprop) s out :
  streamed_main_lazy sprop s ↦ CheckAccepted out ->
  exists raw Σt, import_env s ↦ ImportOk raw /\
    run_template_nested_kernel_environment_with engine_lazy sprop raw ↦ Some Σt /\
    exported_check s Σt out.
Proof. rewrite streamed_main_lazy_equiv. exact (run_unified_main_with_sound engine_lazy sprop certificate s out). Qed.
Theorem streamed_main_eager_sound {gc : GuardChecker} {tgc : TemplateGuardChecker}
    sprop (certificate : direct_kernel_environment_certificate_with engine_eager sprop) s out :
  streamed_main_eager sprop s ↦ CheckAccepted out ->
  exists raw Σt, import_env s ↦ ImportOk raw /\
    run_template_nested_kernel_environment_with engine_eager sprop raw ↦ Some Σt /\
    exported_check s Σt out.
Proof. rewrite streamed_main_eager_equiv. exact (run_unified_main_with_sound engine_eager sprop certificate s out). Qed.

Corollary streamed_roundtrip_lazy {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop
    (certificate : direct_kernel_environment_certificate_with engine_lazy sprop) s out :
  streamed_main_lazy sprop s ↦ CheckAccepted out ->
  exists d (f : F (spec_of d)) raw Σt,
    detect_dialect s = Some d /\ parse_d (spec_of d) s = Some f /\
    import_env s ↦ ImportOk raw /\
    run_template_nested_kernel_environment_with engine_lazy sprop raw ↦ Some Σt /\
    kernel_checked Σt /\
    Σt = kernel_env_view raw /\
    out = print_env Σt /\ parse_env out = Some (canon_env Σt) /\ reprint out = Some out /\
    (admitted d f = true ->
      back_d (spec_of d) f Σt = Some (norm_d (spec_of d) f) /\
      (forall Σ', back_d (spec_of d) f Σ' = Some (norm_d (spec_of d) f) -> back_equiv_d (spec_of d) Σt Σ') /\
      equiv_d (spec_of d) f (norm_d (spec_of d) f) /\
      decls_in_d d f Σt /\
      decls_cover_d d f Σt).
Proof.
  rewrite streamed_main_lazy_equiv. apply (run_unified_roundtrip_with engine_lazy sprop certificate).
Qed.

Corollary streamed_roundtrip_eager {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop
    (certificate : direct_kernel_environment_certificate_with engine_eager sprop) s out :
  streamed_main_eager sprop s ↦ CheckAccepted out ->
  exists d (f : F (spec_of d)) raw Σt,
    detect_dialect s = Some d /\ parse_d (spec_of d) s = Some f /\
    import_env s ↦ ImportOk raw /\
    run_template_nested_kernel_environment_with engine_eager sprop raw ↦ Some Σt /\
    kernel_checked Σt /\
    Σt = kernel_env_view raw /\
    out = print_env Σt /\ parse_env out = Some (canon_env Σt) /\ reprint out = Some out /\
    (admitted d f = true ->
      back_d (spec_of d) f Σt = Some (norm_d (spec_of d) f) /\
      (forall Σ', back_d (spec_of d) f Σ' = Some (norm_d (spec_of d) f) -> back_equiv_d (spec_of d) Σt Σ') /\
      equiv_d (spec_of d) f (norm_d (spec_of d) f) /\
      decls_in_d d f Σt /\
      decls_cover_d d f Σt).
Proof.
  rewrite streamed_main_eager_equiv. apply (run_unified_roundtrip_with engine_eager sprop certificate).
Qed.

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

Section Diagnostics.
Context {tgc : TemplateGuardChecker} (engine : conversion_engine) (sprop : bool).

Definition accepts (Σ : Ast.Env.global_env) : partial bool :=
  p_bind (run_template_nested_kernel_environment_with engine sprop Σ)
    (fun result => p_ret (match result with Some _ => true | None => false end)).

Fixpoint bisect_search (Σ : Ast.Env.global_env) (steps lo hi : nat) : partial nat :=
  match steps with
  | 0 => p_ret hi
  | S steps =>
    if hi - lo <=? 1 then p_ret hi else
    let mid := Nat.div (lo + hi) 2 in
    p_bind (accepts (prefix Σ mid)) (fun accepted =>
      if accepted then bisect_search Σ steps mid hi else bisect_search Σ steps lo mid)
  end.

Definition bisect (s : string) : partial (option (nat * string)) :=
  p_bind (import_env s) (fun imported => match imported with
  | ImportOk Σ =>
    let ds := Σ.(Ast.Env.declarations) in
    p_bind (accepts Σ) (fun accepted => if accepted then p_ret None else
      p_bind (bisect_search Σ #|ds| 0 #|ds|) (fun k => p_ret (
        match nth_error ds (#|ds| - k) with
        | Some (kn, _) => Some (k, string_of_kername kn) | None => None end)))
  | _ => p_ret None
  end).

Definition explain (s : string) : partial (option (string * string * string)) :=
  p_bind (import_env s) (fun imported => match imported with
  | ImportOk Σ => p_bind (run_template_nested_kernel_environment_with engine sprop Σ) (fun checked => p_ret (
    match checked with
    | Some Σt => match ExportJsonEnv.parse_env s, LeanFormat.parse_lean s with
      | Some f, _ => DialectSpec.first_mismatch_rocq f Σt
      | None, Some f => DialectSpec.first_mismatch_lean f Σt
      | _, _ => None end
    | None => None end))
  | _ => p_ret None
  end).
End Diagnostics.

(** ** The back-translation of an accepted file (diagnostics only)

    [back_of s out]: the read-back ([DialectSpec.back_d]) of the output
    [out] of an accepted input [s], printed in the dialect of [s] (for a
    Lean input, a lean4export 3.1 file).  [out] parses to the canonical
    form of the environment [Σt] the checker returned, and the read-back
    does not see the canonical form ([DialectSpec.back_d_canon]): this is
    the read-back of [Σt]. *)
Definition back_of (s out : string) : option string :=
  match ImportUnified.detect_dialect s, ExportJsonEnv.parse_env out with
  | Some d, Some Σ =>
    let D := DialectSpec.spec_of d in
    match DialectSpec.parse_d D s with
    | Some f => option_map (DialectSpec.print_d D) (DialectSpec.back_d D f Σ)
    | None => None
    end
  | _, _ => None
  end.

(** ** What an accepted [rocq4all] file is (reported, not a verdict)

    [plain_report s]: for a [rocq4all] file [s] that parses to [f],
    [Some (types_plain f, rocq_admissible f)]: whether the checked
    environment has the declarations of [f] with their types
    ([TemplateRocqRoundtrip.rocq_decls_verbatim]), and whether it is [f]
    up to the erasure ([rocq_decls_in], [rocq_roundtrip_proved]); both are
    computed from [f] alone. *)
Definition plain_report (s : string) : option (bool * bool) :=
  match ImportUnified.detect_dialect s, ExportJsonEnv.parse_env s with
  | Some ImportUnified.DRocq, Some f => Some (types_plain f, rocq_admissible f)
  | _, _ => None
  end.

(** ** What an accepted Lean export is (reported, not a verdict)

    [lean_report s]: for a Lean export [s] that parses to [f],
    [Some (lean_admissible f)]: whether its round trip is proved
    ([TemplateLeanRoundtrip.lean_roundtrip_proved]); computed from [f]
    alone. *)
Definition lean_report (s : string) : option bool :=
  match ImportUnified.detect_dialect s, LeanFormat.parse_lean s with
  | Some ImportUnified.DLean, Some f => Some (LeanAdmissible.lean_admissible f)
  | _, _ => None
  end.
