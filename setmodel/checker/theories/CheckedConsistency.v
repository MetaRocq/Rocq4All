(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.SafeChecker Require Import TemplateBidirectional TemplateEnvWalk TemplateEnvCheck
  TemplateIndCheck.
From MetaRocq.Template Require Ast.
From MetaRocq.SetModel Require Import SetTheory ConsistencySpec SupportedDec CheckerConsistency.

(** * Consistency of the environments the Template checker accepts

    [check_template_environment_bounded res raw] returns, on success, a PCUIC
    environment [Σ] with a proof of [wf Σ], related to [raw] declaration by
    declaration.  When [Σ]'s inductive types are supported and its axioms
    are safe, which [only_supportedb] and [safe_axiomsb] decide, no constant
    of [Σ] proves [forall P : s, P] or inhabits an empty inductive type.
    This holds for every [res], at every checker mode and fuel, for the
    recursor-shaped guard ([guard_mode = GuardStructural], which
    [checked_consistentb] tests): the metatheoretic hypotheses of [res] are
    not used.  In every model of
    [IZFU_EM], the same holds with excluded middle among the axioms
    ([classical_safe_axiomsb], [CheckedConsistencyEM]).

    [checked_global_env_consistent] is about any value of the checker's
    result type and assumes only [IZFU] and the primitive types' axioms.
    The statements that mention [check_template_environment_bounded] also
    list [ProofIrrelevance.proof_irrelevance], which the checker's own
    definition uses (the decidable equality of universe sets, in
    [Common.Reflect] and [Utils.MRMSets]); the proofs here do not. *)

(** What is proved of an environment. *)
Definition env_consistent (Σ : global_env) : Prop :=
  (forall kn cb na sA sB s, In (kn, ConstantDecl cb) Σ.(declarations) ->
     Sort.is_propositional s = true -> cb.(cst_type) = tProd na sA sB (tSort s) (tRel 0) -> False) /\
  (forall kn cb ind u args mdecl idecl, In (kn, ConstantDecl cb) Σ.(declarations) ->
     declared_inductive Σ ind mdecl idecl -> idecl.(ind_ctors) = [] ->
     cb.(cst_type) = tInd ind u args -> False).

(** Whether the checker's kernel has the recursor-shaped guard, the one the
    consistency theorem is about; without a guard ([GuardNone]) it accepts
    non-terminating fixpoints. *)
Definition structural_guardb {cf : checker_flags} : bool :=
  match guard_mode with GuardStructural => true | GuardNone => false end.

Lemma structural_guardb_spec {cf : checker_flags} :
  structural_guardb -> guard_mode = GuardStructural.
Proof. unfold structural_guardb. destruct guard_mode; [reflexivity|discriminate]. Qed.

(** The decision a user runs on the checker's answer. *)
Definition checked_consistentb {cf : checker_flags} (res : elaboration_resources cf)
    (raw : Ast.Env.global_env) : bool :=
  match check_template_environment_bounded res raw with
  | Some result => structural_guardb && only_supportedb result.π1 && safe_axiomsb result.π1
  | None => false
  end.

(** The same, excluded middle admitted. *)
Definition checked_classical_consistentb {cf : checker_flags} (res : elaboration_resources cf)
    (raw : Ast.Env.global_env) : bool :=
  match check_template_environment_bounded res raw with
  | Some result => structural_guardb && only_supportedb result.π1 && classical_safe_axiomsb result.π1
  | None => false
  end.

Module CheckedConsistency (Z : IZFU).
Module Import C := CheckerConsistency.CheckerConsistency Z.

Lemma wf_env_consistent {cf : checker_flags} (Σ : global_env) :
  guard_mode = GuardStructural -> wf Σ -> only_supported Σ -> safe_axioms Σ -> env_consistent Σ.
Proof.
  intros hgs hwf hov hna. split.
  - exact (wf_env_no_forall_P_P Σ hgs hwf hov hna).
  - exact (wf_env_no_empty_constant Σ hgs hwf hov hna).
Qed.

(** Any result of the checker's type, which carries [wf]. *)
Theorem checked_global_env_consistent {cf : checker_flags} adapt ind_read raw
    (result : checked_global_env adapt ind_read raw) :
  guard_mode = GuardStructural -> only_supportedb result.π1 -> safe_axiomsb result.π1 -> env_consistent result.π1.
Proof.
  intros hgs hov hna.
  destruct result as [Σ h]; cbn in *. destruct h as [[[[hwf] _] _] _].
  exact (wf_env_consistent Σ hgs hwf (proj1 (only_supportedb_spec Σ) hov) (proj1 (safe_axiomsb_spec Σ) hna)).
Qed.

Theorem checked_env_consistent {cf : checker_flags} (res : elaboration_resources cf) raw result :
  guard_mode = GuardStructural ->
  check_template_environment_bounded res raw = Some result ->
  only_supportedb result.π1 -> safe_axiomsb result.π1 -> env_consistent result.π1.
Proof. intros hgs _. exact (checked_global_env_consistent _ _ raw result hgs). Qed.

Corollary checked_consistentb_sound {cf : checker_flags} (res : elaboration_resources cf) raw :
  checked_consistentb res raw ->
  exists result, check_template_environment_bounded res raw = Some result /\ env_consistent result.π1.
Proof.
  unfold checked_consistentb.
  destruct (check_template_environment_bounded res raw) as [result|] eqn:hc; [|discriminate].
  intros h. apply andb_and in h as [h hna]. apply andb_and in h as [hgs hov]. exists result. split; [reflexivity|].
  exact (checked_env_consistent res raw result (structural_guardb_spec hgs) hc hov hna).
Qed.

(** The two checker modes, at their own impredicative sort. *)
Corollary checked_env_no_forall_P_P_prop (res : elaboration_resources prop_checker_flags) raw result :
  check_template_environment_bounded res raw = Some result ->
  only_supportedb result.π1 -> safe_axiomsb result.π1 ->
  forall kn cb na sA sB, In (kn, ConstantDecl cb) result.π1.(declarations) ->
  cb.(cst_type) = tProd na sA sB (tSort sProp) (tRel 0) -> False.
Proof.
  intros hc hov hna kn cb na sA sB hin hty.
  exact (proj1 (checked_env_consistent res raw result eq_refl hc hov hna) kn cb na sA sB sProp hin eq_refl hty).
Qed.

Corollary checked_env_no_forall_P_P_sprop (res : elaboration_resources sprop_checker_flags) raw result :
  check_template_environment_bounded res raw = Some result ->
  only_supportedb result.π1 -> safe_axiomsb result.π1 ->
  forall kn cb na sA sB, In (kn, ConstantDecl cb) result.π1.(declarations) ->
  cb.(cst_type) = tProd na sA sB (tSort sSProp) (tRel 0) -> False.
Proof.
  intros hc hov hna kn cb na sA sB hin hty.
  exact (proj1 (checked_env_consistent res raw result eq_refl hc hov hna) kn cb na sA sB sSProp hin eq_refl hty).
Qed.

End CheckedConsistency.

(** In a model of [IZFU_EM], with excluded middle among the axioms. *)
Module CheckedConsistencyEM (Z : IZFU_EM).
Module Import C := CheckerConsistency.CheckerConsistencyEM Z.

Lemma wf_env_consistent {cf : checker_flags} (Σ : global_env) :
  guard_mode = GuardStructural -> wf Σ -> only_supported Σ -> classical_safe_axioms Σ -> env_consistent Σ.
Proof.
  intros hgs hwf hov hna. split.
  - exact (wf_env_no_forall_P_P Σ hgs hwf hov hna).
  - exact (wf_env_no_empty_constant Σ hgs hwf hov hna).
Qed.

Theorem checked_global_env_consistent {cf : checker_flags} adapt ind_read raw
    (result : checked_global_env adapt ind_read raw) :
  guard_mode = GuardStructural -> only_supportedb result.π1 -> classical_safe_axiomsb result.π1 -> env_consistent result.π1.
Proof.
  intros hgs hov hna.
  destruct result as [Σ h]; cbn in *. destruct h as [[[[hwf] _] _] _].
  exact (wf_env_consistent Σ hgs hwf (proj1 (only_supportedb_spec Σ) hov)
           (proj1 (classical_safe_axiomsb_spec Σ) hna)).
Qed.

Corollary checked_classical_consistentb_sound {cf : checker_flags} (res : elaboration_resources cf) raw :
  checked_classical_consistentb res raw ->
  exists result, check_template_environment_bounded res raw = Some result /\ env_consistent result.π1.
Proof.
  unfold checked_classical_consistentb.
  destruct (check_template_environment_bounded res raw) as [result|] eqn:hc; [|discriminate].
  intros h. apply andb_and in h as [h hna]. apply andb_and in h as [hgs hov]. exists result. split; [reflexivity|].
  exact (checked_global_env_consistent _ _ raw result (structural_guardb_spec hgs) hov hna).
Qed.

End CheckedConsistencyEM.
