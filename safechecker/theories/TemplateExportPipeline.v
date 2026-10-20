(* Distributed under the terms of the MIT license. *)
(** * Import, check, print

    The end-to-end pipeline: import an environment file, of the [rocq4all]
    dialect ([ExportJsonEnv], specified in [export/FORMAT.md]) or a Lean
    export of lean4export 3.1 ([LeanFormat], translated by the unverified
    [LeanTranslate]), with [ImportUnified.import_env], which detects the
    dialect; check the Template environment it denotes; translate the
    checked PCUIC environment back to Template syntax and print it in the
    [rocq4all] dialect.

    - [unified_main_bounded] runs the bounded checker at one fuel; this is
      what the extracted executable runs, at an unbounded fuel.  It takes
      the definedness of the import ([import_env] is partial because the
      translation of a Lean export may not terminate);
    - [unified_main] searches for fuel with the unbounded checker;
    - [unified_main_bounded_sound] and [unified_main_sound] state what an
      accepted file means: the input imports, the checker returns a
      well-formed PCUIC environment related to the import by readback, its
      translation is printed, and the printed file is of the [rocq4all]
      dialect and imports back to the canonical form of that translation.
      Nothing is claimed about the translation of a Lean export: the
      theorems speak about the environment it produced;
    - [unified_main_run] and [unified_main_defined_bounded] relate the two
      runs.  A bounded success makes the unbounded run defined, but not
      necessarily with the same output: an earlier fuel may return a
      different certificate (see [FuelSearch]). *)

From Partial Require Import Util Partial.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateBidirectional TemplateEnvWalk TemplateEnvCheck
  TemplateIndCheck TemplateUnboundedChecker TemplateExportSupport.
From MetaRocq.Template Require Ast.
From MetaRocq.Export Require ExportJsonEnv LeanTranslate ImportUnified.
Import ExportJsonEnv(exportable_env, print_env, parse_env,
  canon_env, env_equiv, parse_print_env_canon, env_equiv_canon).
Import LeanTranslate(import_result(..)).
Import ImportUnified(dialect(..), detect_dialect, import_env, detect_rocq,
  import_env_rocq).
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** ** The pipeline *)

(** What a run reports.  [CheckParseError]: the file parses in neither
    dialect; [CheckDeclined]: the translation of a Lean export refuses the
    input (unsupported); [CheckImportRejected]: the translation finds the
    Lean export ill-formed; [CheckRejected] covers both a rejection by the
    checker and, for the bounded run, fuel exhaustion; the bounded checker
    does not tell them apart. *)
Inductive checker_outcome :=
| CheckParseError
| CheckDeclined (msg : string)
| CheckImportRejected (msg : string)
| CheckRejected
| CheckAccepted (out : string).

(** Print the translation of a checked environment.  The translation always
    exists ([checked_trans_global_env]); the [None] branch is unreachable. *)
Definition export_checked {cf : checker_flags} {raw : Ast.Env.global_env}
    (result : checked_global_env template_adaptation block_readback raw) :
    checker_outcome :=
  match trans_global_env result.π1 with
  | Some Σt => CheckAccepted (print_env Σt)
  | None => CheckRejected
  end.

Definition outcome_of_import {cf : checker_flags} (res : elaboration_resources cf)
    (r : import_result) : checker_outcome :=
  match r with
  | ImportOk raw =>
    match check_template_environment_bounded res raw with
    | Some result => export_checked result
    | None => CheckRejected
    end
  | ImportParseError => CheckParseError
  | ImportDeclined m => CheckDeclined m
  | ImportRejected m => CheckImportRejected m
  end.

(** The extracted entry.  [h] is erased by extraction; the shell passes a
    dummy. *)
Definition unified_main_bounded {cf : checker_flags}
    (res : environment_resources cf) (fuel : nat) (s : string)
    (h : defined (import_env s)) : checker_outcome :=
  outcome_of_import (resources_at_fuel res fuel) (value (import_env s) h).

(** The unbounded run has no rejection by the checker: invalid input has no
    value. *)
Definition unified_main {cf : checker_flags} (res : environment_resources cf)
    (s : string) : partial checker_outcome :=
  p_bind (import_env s) (fun r =>
    match r with
    | ImportOk raw =>
      p_bind (check_template_environment res raw)
        (fun result => p_ret (export_checked result))
    | ImportParseError => p_ret CheckParseError
    | ImportDeclined m => p_ret (CheckDeclined m)
    | ImportRejected m => p_ret (CheckImportRejected m)
    end).

(** ** What acceptance means

    [exported_check raw result Σt out]: [result] certifies [raw] (it is
    well-formed, keeps the input's universes and retroknowledge, and reads
    back to the input declarations), [Σt] is its Template translation, [out]
    prints [Σt], [out] parses back to the canonical form of [Σt], which
    is equivalent to [Σt], and [out] is detected as the [rocq4all] dialect
    and imported back to that canonical form. *)
Definition exported_check {cf : checker_flags} (raw : Ast.Env.global_env)
    (result : checked_global_env template_adaptation block_readback raw)
    (Σt : Ast.Env.global_env) (out : string) : Prop :=
  ∥ wf result.π1 ∥ /\
  result.π1.(universes) = raw.(Ast.Env.universes) /\
  result.π1.(retroknowledge) = raw.(Ast.Env.retroknowledge) /\
  ∥ All2 (kn_decl_adaptation template_adaptation block_readback)
      raw.(Ast.Env.declarations) result.π1.(declarations) ∥ /\
  trans_global_env result.π1 = Some Σt /\
  Σt.(Ast.Env.universes) = raw.(Ast.Env.universes) /\
  Σt.(Ast.Env.retroknowledge) = raw.(Ast.Env.retroknowledge) /\
  Forall2 exported_decl_readback raw.(Ast.Env.declarations) Σt.(Ast.Env.declarations) /\
  exportable_env Σt /\
  out = print_env Σt /\
  parse_env out = Some (canon_env Σt) /\
  env_equiv Σt (canon_env Σt) /\
  detect_dialect out = Some DRocq /\
  import_env out ↦ ImportOk (canon_env Σt).

Lemma export_checked_accepted {cf : checker_flags} {raw}
    (result : checked_global_env template_adaptation block_readback raw) :
  exists Σt, export_checked result = CheckAccepted (print_env Σt) /\
    exported_check raw result Σt (print_env Σt).
Proof.
  destruct (checked_trans_global_env result) as [Σt [tr [huniv [hretro hdecls]]]].
  destruct (checked_trans_supported result) as [Σt' [tr' hex]].
  rw tr in tr'. injection tr' as <-.
  exists Σt. unfold export_checked. rw tr. split; [reflexivity|].
  pose proof (parse_print_env_canon Σt hex) as hparse.
  destruct result as [Σ [[[hwf hu] hr] hall]]; cbn in *.
  refine (conj hwf (conj hu (conj hr (conj (sq hall) (conj tr (conj huniv
    (conj hretro (conj hdecls (conj hex (conj eq_refl (conj hparse
    (conj _ (conj _ _))))))))))))).
  - exact (env_equiv_canon Σt).
  - exact (detect_rocq _ _ hparse).
  - exact (import_env_rocq _ _ hparse).
Qed.

Lemma export_checked_spec {cf : checker_flags} {raw}
    (result : checked_global_env template_adaptation block_readback raw) out :
  export_checked result = CheckAccepted out ->
  exists Σt, exported_check raw result Σt out.
Proof.
  destruct (export_checked_accepted result) as [Σt [e spec]].
  rw e. intros [= <-]. now exists Σt.
Qed.

Lemma export_checked_not_parse_error {cf : checker_flags} {raw}
    (result : checked_global_env template_adaptation block_readback raw) :
  export_checked result <> CheckParseError.
Proof. unfold export_checked. now destruct trans_global_env. Qed.

(** ** Soundness of the bounded run

    This is the statement about the extracted executable, which runs
    [unified_main_bounded] at a fuel no run exhausts. *)

Lemma import_value {s} (h : defined (import_env s)) : import_env s ↦ value (import_env s) h.
Proof. now apply (hasdef_equiv _ _ h). Qed.

Theorem unified_main_bounded_sound {cf : checker_flags}
    (res : environment_resources cf) fuel s h out :
  unified_main_bounded res fuel s h = CheckAccepted out ->
  exists raw (result : checked_global_env template_adaptation block_readback raw) Σt,
    import_env s ↦ ImportOk raw /\
    check_template_environment_bounded (resources_at_fuel res fuel) raw = Some result /\
    exported_check raw result Σt out.
Proof.
  unfold unified_main_bounded, outcome_of_import.
  pose proof (import_value h) as himp.
  destruct (value (import_env s) h) as [raw| | |]; try discriminate.
  destruct check_template_environment_bounded as [result|] eqn:hcheck; [|discriminate].
  intros acc. destruct (export_checked_spec result out acc) as [Σt spec].
  now exists raw, result, Σt.
Qed.

Lemma unified_main_bounded_parse_error {cf : checker_flags}
    (res : environment_resources cf) fuel s h :
  unified_main_bounded res fuel s h = CheckParseError <-> import_env s ↦ ImportParseError.
Proof.
  unfold unified_main_bounded, outcome_of_import. rw (hasdef_equiv _ ImportParseError h).
  destruct (value (import_env s) h) as [raw| | |]; split; try easy.
  destruct check_template_environment_bounded as [result|]; [|discriminate].
  now intros e%export_checked_not_parse_error.
Qed.

Lemma unified_main_bounded_rocq {cf : checker_flags}
    (res : environment_resources cf) fuel s Σ h :
  parse_env s = Some Σ ->
  unified_main_bounded res fuel s h = outcome_of_import (resources_at_fuel res fuel) (ImportOk Σ).
Proof.
  intros hp. unfold unified_main_bounded.
  now rw (proj1 (hasdef_equiv _ _ h) (import_env_rocq s Σ hp)).
Qed.

(** ** Soundness of the unbounded run *)

Lemma hasdef_bind_inv {A B} (a : partial A) (f : A -> partial B) v :
  p_bind a f ↦ v -> exists w, a ↦ w /\ f w ↦ v.
Proof.
  destruct a as [da va]. intros [[p hp] e]. exists (va p). split.
  - split; [exact p|]. intros q. exact (unique_value (guarded da va) q p).
  - split; [exact hp|]. intros q.
    transitivity (value (f (va p)) hp); [apply unique_value|].
    exact (e (ex_intro _ p hp)).
Qed.

Lemma hasdef_ret_inv {A} (a v : A) : p_ret a ↦ v -> a = v.
Proof. intros [d e]. exact (e d). Qed.

Lemma unified_main_inv {cf : checker_flags} (res : environment_resources cf) s out :
  unified_main res s ↦ CheckAccepted out ->
  exists raw (result : checked_global_env template_adaptation block_readback raw),
    import_env s ↦ ImportOk raw /\ check_template_environment res raw ↦ result /\
    export_checked result = CheckAccepted out.
Proof.
  unfold unified_main. intros h. apply hasdef_bind_inv in h as [r [himp h]].
  destruct r as [raw| | |]; try now apply hasdef_ret_inv in h.
  apply hasdef_bind_inv in h as [result [hcheck hret]].
  apply hasdef_ret_inv in hret. now exists raw, result.
Qed.

Theorem unified_main_sound {cf : checker_flags} (res : environment_resources cf) s out :
  unified_main res s ↦ CheckAccepted out ->
  exists raw (result : checked_global_env template_adaptation block_readback raw) Σt,
    import_env s ↦ ImportOk raw /\
    check_template_environment res raw ↦ result /\
    exported_check raw result Σt out.
Proof.
  intros h. destruct (unified_main_inv res s out h) as [raw [result [himp [hcheck acc]]]].
  destruct (export_checked_spec result out acc) as [Σt spec].
  now exists raw, result, Σt.
Qed.

(** ** The two runs *)

(** A bounded success makes the unbounded run defined, and accepted (with
    the output of the certificate the fuel search finds, which may differ). *)
Theorem unified_main_run {cf : checker_flags}
    (res : environment_resources cf) fuel s h out :
  unified_main_bounded res fuel s h = CheckAccepted out ->
  defined (unified_main res s) /\ exists out', unified_main res s ↦ CheckAccepted out'.
Proof.
  intros e. destruct (unified_main_bounded_sound res fuel s h out e)
    as [raw [result [Σt [himp [hcheck _]]]]].
  pose proof (check_template_environment_defined res raw fuel result hcheck) as hdef.
  set (found := value (check_template_environment res raw) hdef).
  destruct (export_checked_accepted found) as [Σt' [acc _]].
  assert (hm : unified_main res s ↦ CheckAccepted (print_env Σt')).
  { unfold unified_main. eapply hasdef_bind; [exact himp|]. cbn.
    eapply hasdef_bind; [now apply (hasdef_equiv _ _ hdef)|].
    rw acc. apply hasdef_ret. }
  split; [exact (proj1 hm)|]. now exists (print_env Σt').
Qed.

(** Every outcome of the unbounded run is the outcome of the bounded run
    at some fuel. *)
Theorem unified_main_defined_bounded {cf : checker_flags}
    (res : environment_resources cf) s (h : defined (unified_main res s)) :
  exists fuel (h' : defined (import_env s)),
    unified_main_bounded res fuel s h' = value (unified_main res s) h.
Proof.
  pose proof (proj2 (hasdef_equiv _ _ h) eq_refl) as hm.
  set (v := value (unified_main res s) h) in *. clearbody v.
  unfold unified_main in hm. apply hasdef_bind_inv in hm as [r [himp hk]].
  pose proof (proj1 himp) as h'.
  assert (hv : value (import_env s) h' = r) by exact (proj2 himp h').
  unfold unified_main_bounded. destruct r as [raw| | |].
  - apply hasdef_bind_inv in hk as [result [hcheck hret]].
    apply hasdef_ret_inv in hret. destruct hcheck as [hdef hval].
    destruct (check_template_environment_run res raw hdef) as [fuel found].
    exists fuel, h'. rw hv. cbn. now rw found hval.
  - apply hasdef_ret_inv in hk. exists 0, h'. now rw hv.
  - apply hasdef_ret_inv in hk. exists 0, h'. now rw hv.
  - apply hasdef_ret_inv in hk. exists 0, h'. now rw hv.
Qed.
