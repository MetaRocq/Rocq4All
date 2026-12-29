(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect Bool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification
  PCUICInstDef
  PCUICPositivityDefault PCUICGuardCorrectSpec PCUICFixObligation.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateDirectCheckEliminations.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations.
From MetaRocq.SetModel Require Import SetTheory AutomaticNestedTests AmbientMethods
  NestedCertificate ReplayCases ReplayDepth.
Import AmbientMethods TemplateConversionContexts.
Set Default Goal Selector "!".

Module AmbientExample (Z : IZFU) (C : ChoiceOp Z).
Module U := MutualCalls Z C.
Module P := MethodInstances Z C.
Module M := U.M.
Module R := U.R.
Local Existing Instance sprop_checker_flags.
Local Abbreviation E := M.local_env.

(** The checker locates the method in the successor arm of the unary
    member. No block-specific decoder or semantic proof is supplied. *)
Definition found (o : option family) := match o with Some _ => true | _ => false end.
Definition require_family (o : option family) (h : found o = true) : family.
Proof. destruct o as [p|]; [exact p|discriminate]. Defined.

Lemma located : found (prepare 8 U.captured) = true.
Proof. vm_compute. reflexivity. Qed.
Definition mutual := require_family (prepare 8 U.captured) located.

Example source_ok : P.source_ready mutual R.ambient E = true.
Proof. vm_compute. reflexivity. Qed.

Local Instance policy : GuardChecker := P.checker mutual R.ambient.
Local Instance laws : GuardCheckerCorrect := P.correct mutual R.ambient _ ltac:(vm_compute; reflexivity).
Local Abbreviation run := (NestedCertificate.run E M.staged_numbers).

Example checked : P.check mutual R.ambient E R.ambient U.captured = true.
Proof. vm_compute. reflexivity. Qed.

Lemma captured_domains :
  All (fun ob => E ⨾ R.ambient ,,, fix_context U.captured ,,, ob_ctx ob ⊢ ob_term ob : ob_type ob)
    (domain_obligations E U.captured).
Proof.
  apply CandidateTyping.CandidateTyping.domains_check_sound;
    [exact (CandidateTyping.CandidateTyping.bodies_context E R.ambient U.captured
       U.T.ambient_wf U.open_bodies)|vm_compute; reflexivity].
Qed.

Theorem captured_witness :
  direct_recursive_witness_at (Σ:=E) run R.ambient false U.raw.
Proof. exact (P.witness mutual R.ambient E M.staged_numbers R.ambient U.captured
  U.open_types U.open_bodies checked captured_domains). Qed.

Theorem substituted {pst : PositivityStable} Δ σ :
  E ⨾ Δ ⊢s σ : R.ambient ->
  direct_recursive_witness_at (Σ:=E) run Δ false
    (map template_erased_definition (inst_mfix U.captured σ)).
Proof.
  intro sub. exact (P.witness_inst mutual R.ambient ltac:(vm_compute; reflexivity) E (wfΣ:=M.prefix_wf)
    M.staged_numbers R.ambient Δ σ U.captured U.T.ambient_wf sub
    U.open_types U.open_bodies checked captured_domains).
Qed.

(** Re-running the descent decision on the open source also rejects
    a block whose call reuses the initial major. *)
Definition bad := U.calls (R.apply_nat (tRel 4)) 1.
Example bad_source :
  match prepare 8 bad with
  | Some p => P.source_ready p R.ambient E = false
  | None => False
  end.
Proof. vm_compute. reflexivity. Qed.

Example method_changes :
  P.check mutual R.ambient E [] (inst_mfix U.captured M.replace_method) = true /\
  P.check mutual R.ambient E [] (inst_mfix U.captured M.replace_returned) = true /\
  P.check mutual R.ambient E [] (inst_mfix U.captured M.replace_let) = true /\
  P.check mutual R.ambient E [M.number] (inst_mfix U.captured M.replace_capture) = true /\
  P.check mutual R.ambient E R.ambient (U.calls (R.apply_nat (tRel 4)) 1) = false.
Proof. vm_compute. repeat split; reflexivity. Qed.
End AmbientExample.
