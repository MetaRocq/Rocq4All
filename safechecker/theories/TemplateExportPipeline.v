(* Distributed under the terms of the MIT license. *)
(** * Export, check, print

    The end-to-end pipeline: parse an environment file of the export format,
    check the Template environment it denotes, translate the checked PCUIC
    environment back to Template syntax and print it.

    - [checker_main_bounded] runs the bounded checker at one fuel; this is
      what the extracted executable runs, at an unbounded fuel;
    - [checker_main] searches for fuel with the unbounded checker;
    - [checker_main_bounded_sound] and [checker_main_sound] state what an
      accepted file means: the input parses, the checker returns a
      well-formed PCUIC environment related to the input by readback, its
      translation is printed, and the printed file parses back to the
      canonical form of that translation;
    - [checker_main_run] and [checker_main_bounded_defined] relate the two
      runs.  A bounded success makes the unbounded run defined, but not
      necessarily with the same output: an earlier fuel may return a different
      certificate (see [FuelSearch]). *)

From Partial Require Import Util Partial.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateBidirectional TemplateEnvWalk
  TemplateIndCheck TemplateUnboundedChecker TemplateExportSupport.
From MetaRocq.Template Require Ast.
From MetaRocq.Export Require ExportEnv ExportJsonEnv.
Import ExportTerm(exportable) ExportEnv(exportable_env, print_env, parse_env,
  canon_env, env_equiv, parse_print_env_canon, env_equiv_canon).
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** ** The pipeline *)

(** What a run reports.  [CheckRejected] covers both a rejection and, for
    the bounded run, fuel exhaustion; the bounded checker does not tell them
    apart. *)
Inductive checker_outcome :=
| CheckParseError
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

Definition checker_main_bounded {cf : checker_flags}
    (res : environment_resources cf) (fuel : nat) (s : string) :
    checker_outcome :=
  match parse_env s with
  | None => CheckParseError
  | Some raw =>
      match check_template_environment_bounded (resources_at_fuel res fuel) raw with
      | Some result => export_checked result
      | None => CheckRejected
      end
  end.

(** The unbounded run has no rejection: invalid input has no value. *)
Definition checker_main {cf : checker_flags} (res : environment_resources cf)
    (s : string) : partial checker_outcome :=
  match parse_env s with
  | None => p_ret CheckParseError
  | Some raw =>
      p_bind (check_template_environment res raw)
        (fun result => p_ret (export_checked result))
  end.

(** ** What acceptance means

    [exported_check raw result Σt out]: [result] certifies [raw] (it is
    well-formed, keeps the input's universes and retroknowledge, and reads
    back to the input declarations), [Σt] is its Template translation, [out]
    prints [Σt], and [out] parses back to the canonical form of [Σt], which
    is equivalent to [Σt]. *)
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
  env_equiv Σt (canon_env Σt).

(** The pipeline still prints the token format, whose [exportable] is
    weaker than that of the JSON format, which [checked_trans_supported]
    provides.  Until the pipeline switches to the JSON format (WP6). *)
Lemma exportable_json_token t : ExportJsonTerm.exportable t -> exportable t.
Proof.
  induction t using template_term_ind; cbn; intros h; rtoProp; try easy.
  all: try solve [repeat split; eauto].
  - split; [eauto|]. PCUICAstUtils.solve_all.
  - destruct X as [hpar [hret hinv]]. repeat split; eauto.
    + PCUICAstUtils.solve_all.
    + destruct (Ast.pinvert p); cbn in *; [PCUICAstUtils.solve_all|reflexivity].
    + PCUICAstUtils.solve_all.
  - PCUICAstUtils.solve_all.
  - PCUICAstUtils.solve_all.
Qed.

Lemma exportable_ctx_json_token Γ : ExportJsonEnv.exportable_ctx Γ -> ExportEnv.exportable_ctx Γ.
Proof.
  apply forallb_impl. intros [na [b|] ty] _; unfold ExportJsonEnv.exportable_cdecl, ExportEnv.exportable_cdecl;
    cbn; intros h; rtoProp; repeat split; now apply exportable_json_token.
Qed.

Lemma exportable_ibody_json_token b : ExportJsonEnv.exportable_ibody b -> ExportEnv.exportable_ibody b.
Proof.
  unfold ExportJsonEnv.exportable_ibody, ExportEnv.exportable_ibody. intros h; rtoProp. repeat split.
  - now apply exportable_ctx_json_token.
  - now apply exportable_json_token.
  - eapply forallb_impl; [|eassumption]. intros c _.
    unfold ExportJsonEnv.exportable_cbody, ExportEnv.exportable_cbody. intros h'; rtoProp. repeat split.
    + now apply exportable_ctx_json_token.
    + eapply forallb_impl; [|eassumption]. intros t _. apply exportable_json_token.
    + now apply exportable_json_token.
  - eapply forallb_impl; [|eassumption]. intros p _. apply exportable_json_token.
Qed.

Lemma exportable_env_json_token Σ : ExportJsonEnv.exportable_env Σ -> exportable_env Σ.
Proof.
  apply forallb_impl. intros [kn [c|m]] _; cbn; intros h; rtoProp.
  - destruct (Ast.Env.cst_body c); cbn in *; repeat split; now apply exportable_json_token.
  - split; [now apply exportable_ctx_json_token|].
    eapply forallb_impl; [|eassumption]. intros b _. apply exportable_ibody_json_token.
Qed.

Lemma export_checked_accepted {cf : checker_flags} {raw}
    (result : checked_global_env template_adaptation block_readback raw) :
  exists Σt, export_checked result = CheckAccepted (print_env Σt) /\
    exported_check raw result Σt (print_env Σt).
Proof.
  destruct (checked_trans_global_env result) as [Σt [tr [huniv [hretro hdecls]]]].
  destruct (checked_trans_supported result) as [Σt' [tr' hex]].
  rw tr in tr'. injection tr' as <-. apply exportable_env_json_token in hex.
  exists Σt. unfold export_checked. rw tr. split; [reflexivity|].
  destruct result as [Σ [[[hwf hu] hr] hall]]; cbn in *.
  refine (conj hwf (conj hu (conj hr (conj (sq hall) (conj tr (conj huniv
    (conj hretro (conj hdecls (conj hex (conj eq_refl (conj _ _))))))))))).
  - exact (parse_print_env_canon Σt hex).
  - exact (env_equiv_canon Σt).
Qed.

Lemma export_checked_spec {cf : checker_flags} {raw}
    (result : checked_global_env template_adaptation block_readback raw) out :
  export_checked result = CheckAccepted out ->
  exists Σt, exported_check raw result Σt out.
Proof.
  destruct (export_checked_accepted result) as [Σt [e spec]].
  rw e. intros [= <-]. now exists Σt.
Qed.

(** ** Soundness of the bounded run

    This is the statement about the extracted executable, which runs
    [checker_main_bounded] at a fuel no run exhausts. *)
Theorem checker_main_bounded_sound {cf : checker_flags}
    (res : environment_resources cf) fuel s out :
  checker_main_bounded res fuel s = CheckAccepted out ->
  exists raw (result : checked_global_env template_adaptation block_readback raw) Σt,
    parse_env s = Some raw /\
    check_template_environment_bounded (resources_at_fuel res fuel) raw = Some result /\
    exported_check raw result Σt out.
Proof.
  unfold checker_main_bounded.
  destruct (parse_env s) as [raw|] eqn:hparse; [|discriminate].
  destruct check_template_environment_bounded as [result|] eqn:hcheck; [|discriminate].
  intros acc. destruct (export_checked_spec result out acc) as [Σt spec].
  now exists raw, result, Σt.
Qed.

Lemma checker_main_bounded_parse_error {cf : checker_flags}
    (res : environment_resources cf) fuel s :
  checker_main_bounded res fuel s = CheckParseError <-> parse_env s = None.
Proof.
  unfold checker_main_bounded. destruct (parse_env s) as [raw|]; [|easy].
  split; [|discriminate]. destruct check_template_environment_bounded as [result|];
    [|discriminate]. unfold export_checked. now destruct trans_global_env.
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

Lemma checker_main_inv {cf : checker_flags} (res : environment_resources cf) s out :
  checker_main res s ↦ CheckAccepted out ->
  exists raw (result : checked_global_env template_adaptation block_readback raw),
    parse_env s = Some raw /\ check_template_environment res raw ↦ result /\
    export_checked result = CheckAccepted out.
Proof.
  unfold checker_main. destruct (parse_env s) as [raw|]; intros h.
  - apply hasdef_bind_inv in h as [result [hcheck hret]].
    apply hasdef_ret_inv in hret. now exists raw, result.
  - now apply hasdef_ret_inv in h.
Qed.

Theorem checker_main_sound {cf : checker_flags} (res : environment_resources cf) s out :
  checker_main res s ↦ CheckAccepted out ->
  exists raw (result : checked_global_env template_adaptation block_readback raw) Σt,
    parse_env s = Some raw /\
    check_template_environment res raw ↦ result /\
    exported_check raw result Σt out.
Proof.
  intros h. destruct (checker_main_inv res s out h) as [raw [result [hparse [hcheck acc]]]].
  destruct (export_checked_spec result out acc) as [Σt spec].
  now exists raw, result, Σt.
Qed.

(** ** The two runs *)

(** Every output of the unbounded run is the output of the bounded run at
    some fuel. *)
Theorem checker_main_run {cf : checker_flags} (res : environment_resources cf) s out :
  checker_main res s ↦ CheckAccepted out ->
  exists fuel, checker_main_bounded res fuel s = CheckAccepted out.
Proof.
  intros h. destruct (checker_main_inv res s out h) as [raw [result [hparse [hcheck acc]]]].
  destruct hcheck as [hdef hval].
  destruct (check_template_environment_run res raw hdef) as [fuel found].
  exists fuel. unfold checker_main_bounded. now rw hparse found hval.
Qed.

(** A bounded success makes the unbounded run defined, and accepted. *)
Theorem checker_main_bounded_defined {cf : checker_flags}
    (res : environment_resources cf) fuel s out :
  checker_main_bounded res fuel s = CheckAccepted out ->
  exists out', checker_main res s ↦ CheckAccepted out'.
Proof.
  intros h. destruct (checker_main_bounded_sound res fuel s out h)
    as [raw [result [Σt [hparse [hcheck _]]]]].
  pose proof (check_template_environment_defined res raw fuel result hcheck) as hdef.
  set (found := value (check_template_environment res raw) hdef).
  destruct (export_checked_accepted found) as [Σt' [acc _]].
  exists (print_env Σt'). unfold checker_main. rw hparse.
  eapply hasdef_bind; [now apply (hasdef_equiv _ _ hdef)|].
  rw acc. apply hasdef_ret.
Qed.
