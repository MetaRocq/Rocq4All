(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.SetModel Require Import SetLogic SetTheory ConsistencySpec ModelAxioms NestedDirectConsistency.
From MetaRocq.SetModel Require Import GuardInst PositivityInst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICGuardSpecification.
From MetaRocq.SetModel Require Import GuardShape PositivityShape.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard.

(** * Direct consistency for ordinary and nested mutual inductives

    [direct_okb] accepts every [only_supported] environment. The original
    statements in [Consistency.v] specialize the proofs below via this
    implication. Both use the same model and safe-axiom interpretation. *)

(** An environment without axioms has only safe axioms. *)
Lemma axiom_free_safe_axioms_decls em ac (Σ : global_env) :
  axiom_free Σ -> safe_axioms_decls em ac Σ.(declarations).
Proof.
  destruct Σ as [univs decls retro]; unfold axiom_free; cbn.
  induction 1 as [|[kn [cb|mdecl]] decls hd _ IH]; cbn in *; [exact I| |exact IH].
  split; [intros e q; exfalso; exact (hd q e)|exact IH].
Qed.

Module ConsistencyDirectCore (Z : IZFU) (C : ChoiceOp Z).
Import Z.
Module Import M := NestedDirectConsistency.NestedDirectConsistencyCore Z C.
Import L.

Section Direct.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
    {pst : PositivityStable} {gcc : GuardCheckerCorrect}
    {gsh : GuardShape} {psh : PositivityShape}.

Lemma direct_model_safe em ac (hem : em = true -> em_hyp) (hac : ac = true -> ac_hyp)
    (Σ : global_env) :
  Σ.(retroknowledge) = Retroknowledge.empty ->
  wf Σ -> direct_okb Σ = true -> safe_axioms_decls em ac Σ.(declarations) ->
  env_model Σ.
Proof.
  intros hretro hwf hok hsa.
  refine (direct_model_ax (fun rest T => safe_axiom_type em ac rest T) Σ hretro _ hwf hok (safe_axioms_ok _ _ _ hsa)).
  intros Σr φ T s hm wfr hT hty. exact (safe_axiom_ok Σr hm wfr em ac hem hac φ T s hT hty).
Qed.

Lemma direct_consistency_gen em ac (hem : em = true -> em_hyp) (hac : ac = true -> ac_hyp)
    (Σ : global_env_ext) na s t :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  wf_ext Σ -> direct_okb Σ.1 = true -> safe_axioms_decls em ac Σ.1.(declarations) ->
  Sort.is_propositional s = true ->
  Σ ⨾ [] ⊢ t : tProd na (Sort.super s) s (tSort s) (tRel 0) -> False.
Proof.
  intros hr hw hok ha.
  exact (consistency_of_typing_model Σ hw
    (direct_typing_model Σ hw (direct_model_safe em ac hem hac Σ.1 hr hw.1 hok ha)) na s t).
Qed.

Lemma direct_empty_inductive_gen em ac (hem : em = true -> em_hyp) (hac : ac = true -> ac_hyp)
    (Σ : global_env_ext) ind u args t mdecl idecl :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  wf_ext Σ -> direct_okb Σ.1 = true -> safe_axioms_decls em ac Σ.1.(declarations) ->
  declared_inductive Σ.1 ind mdecl idecl -> idecl.(ind_ctors) = [] ->
  Σ ⨾ [] ⊢ t : tInd ind u args -> False.
Proof.
  intros hr hw hok ha.
  exact (empty_inductive_of_typing_model Σ hw
    (direct_typing_model Σ hw (direct_model_safe em ac hem hac Σ.1 hr hw.1 hok ha)) ind u args t mdecl idecl).
Qed.

End Direct.

Definition structural_consistency {cf : checker_flags} :=
  direct_consistency_gen (cf:=cf) (gc:=structural_guard_checker)
    (pc:=@pcuic_positivity_criterion cf structural_guard_checker).
Definition structural_empty_inductive {cf : checker_flags} :=
  direct_empty_inductive_gen (cf:=cf) (gc:=structural_guard_checker)
    (pc:=@pcuic_positivity_criterion cf structural_guard_checker).

End ConsistencyDirectCore.

(** With safe axioms, no excluded middle and no choice. *)
Module ConsistencyDirectAxioms (Z : IZFU).
Module ZC := NoChoice Z.
Module Import C := ConsistencyDirectCore Z ZC.

Definition no_em : false = true -> M.em_hyp := fun e => match diff_false_true e with end.
Definition no_ac : false = true -> M.ac_hyp := fun e => match diff_false_true e with end.

Definition direct_sprop_consistency Σ na t hretro hwf hok hna ht :=
  structural_consistency (cf:=sprop_checker_flags) false false no_em no_ac Σ na sSProp t hretro hwf hok hna eq_refl ht.

Definition direct_prop_consistency Σ na t hretro hwf hok hna ht :=
  structural_consistency (cf:=prop_checker_flags) false false no_em no_ac Σ na sProp t hretro hwf hok hna eq_refl ht.

Definition direct_empty_inductive {cf : checker_flags} Σ ind u args t mdecl idecl :=
  structural_empty_inductive (cf:=cf) false false no_em no_ac Σ ind u args t mdecl idecl.

End ConsistencyDirectAxioms.

(** Without axioms. *)
Module ConsistencyDirect (Z : IZFU).
Module A := ConsistencyDirectAxioms Z.

Definition direct_sprop_consistency Σ na t hretro hwf hok haf :=
  A.direct_sprop_consistency Σ na t hretro hwf hok (axiom_free_safe_axioms_decls false false Σ.1 haf).

Definition direct_prop_consistency Σ na t hretro hwf hok haf :=
  A.direct_prop_consistency Σ na t hretro hwf hok (axiom_free_safe_axioms_decls false false Σ.1 haf).

Definition direct_empty_inductive {cf : checker_flags} Σ ind u args t mdecl idecl hretro hwf hok haf :=
  @A.direct_empty_inductive cf Σ ind u args t mdecl idecl hretro hwf hok (axiom_free_safe_axioms_decls false false Σ.1 haf).

End ConsistencyDirect.

(** In a model of [IZFU_EM], with excluded middle among the axioms. *)
Module ConsistencyDirectEM (Z : IZFU_EM).
Module ZC := NoChoice Z.
Module Import C := ConsistencyDirectCore Z ZC.

Definition no_ac : false = true -> M.ac_hyp := fun e => match diff_false_true e with end.

Definition direct_sprop_consistency Σ na t hretro hwf hok hna ht :=
  structural_consistency (cf:=sprop_checker_flags) true false (fun _ => Z.ZFem) no_ac Σ na sSProp t hretro hwf hok hna eq_refl ht.

Definition direct_prop_consistency Σ na t hretro hwf hok hna ht :=
  structural_consistency (cf:=prop_checker_flags) true false (fun _ => Z.ZFem) no_ac Σ na sProp t hretro hwf hok hna eq_refl ht.

Definition direct_empty_inductive {cf : checker_flags} Σ ind u args t mdecl idecl :=
  structural_empty_inductive (cf:=cf) true false (fun _ => Z.ZFem) no_ac Σ ind u args t mdecl idecl.

End ConsistencyDirectEM.

(** In a model of [IZFU_AC], with excluded middle and the axiom of choice
    among the axioms. *)
Module ConsistencyDirectAC (Z : IZFU_AC).
Module ZC := ChoiceOf Z.
Module Import C := ConsistencyDirectCore Z ZC.

Definition direct_sprop_consistency Σ na t hretro hwf hok hna ht :=
  structural_consistency (cf:=sprop_checker_flags) true true (fun _ => Z.ZFem) (fun _ => Z.ZFchoice_spec)
    Σ na sSProp t hretro hwf hok hna eq_refl ht.

Definition direct_prop_consistency Σ na t hretro hwf hok hna ht :=
  structural_consistency (cf:=prop_checker_flags) true true (fun _ => Z.ZFem) (fun _ => Z.ZFchoice_spec)
    Σ na sProp t hretro hwf hok hna eq_refl ht.

Definition direct_empty_inductive {cf : checker_flags} Σ ind u args t mdecl idecl :=
  structural_empty_inductive (cf:=cf) true true (fun _ => Z.ZFem) (fun _ => Z.ZFchoice_spec) Σ ind u args t mdecl idecl.

End ConsistencyDirectAC.
