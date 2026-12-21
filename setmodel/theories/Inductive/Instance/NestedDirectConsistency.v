(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification PCUICPositivityDefault.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ConsistencySpec.
From MetaRocq.SetModel Require Import GuardShape PositivityShape ModelAxioms ModelNestedShapeC.
From MetaRocq.SetModel Require Import GuardInst PositivityInst SetModelInstanceSpecification.

(** * Direct consistency for plain and nested mutual inductives

    The second component of [env_chk] validates the whole environment.
    [direct_okb_spec] relates it to the recursive per-block criterion.
    The model is [env_model_wf_nestedc], with no nested-to-mutual encoding. *)

Module NestedDirectConsistencyCore (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedShapeC.ModelNestedShapeC Z C.
Include ModelConsequences Z C.
Import L.

(** The direct check of an environment, at the constraints of its universes. *)
Definition direct_okb (Σ : global_env) : bool :=
  (env_chk Σ.(universes).2 Σ.(declarations)).1.2.

Lemma direct_okb_spec Σ :
  direct_okb Σ = nested_env_okcb Σ.(universes).2 Σ.(declarations).
Proof. by rw /direct_okb env_chk_spec. Qed.

Lemma only_supported_direct_okb Σ : only_supported Σ -> direct_okb Σ = true.
Proof. rw direct_okb_spec. exact (only_supported_nested_env_okcb _ _). Qed.

Lemma nested_env_okcb_tail φ d rest : nested_env_okcb φ (d :: rest) -> nested_env_okcb φ rest.
Proof. destruct d as [kn [cb|mdecl]]; cbn [nested_env_okcb]; [exact id|move/andP => [_ h]; exact h]. Qed.

Lemma direct_okb_suffix univs retro pre d decls :
  direct_okb (mk_global_env univs (pre ++ d :: decls) retro) = true ->
  direct_okb (mk_global_env univs decls retro) = true.
Proof.
  rw !direct_okb_spec. induction pre as [|a pre IH]; intros h.
  - exact (nested_env_okcb_tail _ _ _ h).
  - exact (IH (nested_env_okcb_tail _ _ _ h)).
Qed.

(** An environment without axioms satisfies [axioms_ok] for every [P]. *)
Lemma axiom_free_axioms_ok P (Σ : global_env) : axiom_free Σ -> axioms_ok P Σ.(declarations).
Proof.
  destruct Σ as [univs decls retro]; unfold axiom_free; cbn.
  induction 1 as [|[kn [cb|mdecl]] decls hd _ IH]; cbn in *; [exact I| |exact IH].
  split; [intros e q; exfalso; exact (hd q e)|exact IH].
Qed.

(** [env_chk] computes the direct check. *)
Lemma direct_okb_of_chk univs decls retro co cs :
  env_chk univs.2 decls = (co, true, cs) -> direct_okb (mk_global_env univs decls retro) = true.
Proof. intros h. by rw /direct_okb /= h. Qed.

(** The model, for any guard and positivity criterion with the shape laws,
    and any axioms valid in the model ([env_model_wf_nestedc]). *)
Theorem direct_model_ax {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
    {gcc : GuardCheckerCorrect} {gsh : GuardShape} {psh : PositivityShape} (P : global_declarations -> term -> Prop)
    (Σ : global_env) :
  Σ.(retroknowledge) = Retroknowledge.empty ->
  (forall Σr φ T s, env_model Σr -> wf Σr -> P Σr.(declarations) T ->
     (Σr, φ) ⨾ [] ⊢ T : tSort s -> axiom_ok Σr φ T) ->
  wf Σ -> direct_okb Σ = true -> axioms_ok P Σ.(declarations) ->
  env_model Σ.
Proof.
  rw direct_okb_spec. destruct Σ as [univs decls retro]; cbn. intros hretro hval [[hu] hdecls] hn hax.
  exact (env_model_wf_nestedc P univs retro decls hretro hval hu hdecls hn hax).
Qed.

(** Any guard and positivity criterion satisfying the direct construction's
    shape laws yield the same interface as the plain construction. *)
Definition direct_typing_model {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect}
    {gsh : GuardShape} (Σ : global_env_ext) (hw : wf_ext Σ) (hm : env_model Σ.1) :
    TypingModel Σ.
Proof.
  destruct Σ as [Σ φ].
  exact {| interpretation := hm; typing_sound := fst (sound_in Σ φ Σ hm hw.1 eq_refl) |}.
Defined.

Section AxiomFree.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
    {pst : PositivityStable} {gcc : GuardCheckerCorrect}
    {gsh : GuardShape} {psh : PositivityShape}.

(** The set model of a checked environment. *)
Theorem direct_model (Σ : global_env_ext) :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  wf_ext Σ ->
  axiom_free Σ.1 -> direct_okb Σ.1 = true ->
  env_model Σ.1.
Proof.
  intros hretro [hwf _] haf hok.
  refine (direct_model_ax (fun _ _ => False) Σ.1 hretro _ hwf hok (axiom_free_axioms_ok _ _ haf)).
  intros ????? _ [].
Qed.

Theorem direct_consistency_gen (Σ : global_env_ext) na s t :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  wf_ext Σ ->
  axiom_free Σ.1 -> direct_okb Σ.1 = true ->
  Sort.is_propositional s = true ->
  @typing cf gc Σ [] t (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False.
Proof.
  intros hr hw ha hok.
  exact (consistency_of_typing_model Σ hw
    (direct_typing_model Σ hw (direct_model Σ hr hw ha hok)) na s t).
Qed.

Theorem direct_empty_inductive (Σ : global_env_ext) ind u args t mdecl idecl :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  wf_ext Σ ->
  axiom_free Σ.1 -> direct_okb Σ.1 = true ->
  declared_inductive Σ.1 ind mdecl idecl -> idecl.(ind_ctors) = [] ->
  @typing cf gc Σ [] t (tInd ind u args) -> False.
Proof.
  intros hr hw ha hok.
  exact (empty_inductive_of_typing_model Σ hw
    (direct_typing_model Σ hw (direct_model Σ hr hw ha hok)) ind u args t mdecl idecl).
Qed.

End AxiomFree.
End NestedDirectConsistencyCore.

(** The public statements, in any model [Z] of [IZFU]. *)
Module NestedDirectConsistency (Z : IZFU).
Module ZC := NoChoice Z.
Module Import N := NestedDirectConsistencyCore Z ZC.

Definition direct_sprop_consistency Σ na t hretro hwf haf hok ht :=
  direct_consistency_gen (cf:=sprop_checker_flags) (gc:=structural_guard_checker)
    (pc:=@pcuic_positivity_criterion sprop_checker_flags structural_guard_checker)
    Σ na sSProp t hretro hwf haf hok eq_refl ht.
Definition direct_prop_consistency Σ na t hretro hwf haf hok ht :=
  direct_consistency_gen (cf:=prop_checker_flags) (gc:=structural_guard_checker)
    (pc:=@pcuic_positivity_criterion prop_checker_flags structural_guard_checker)
    Σ na sProp t hretro hwf haf hok eq_refl ht.
Definition direct_empty_inductive {cf : checker_flags} Σ ind u args t mdecl idecl :=
  N.direct_empty_inductive (cf:=cf) (gc:=structural_guard_checker)
    (pc:=@pcuic_positivity_criterion cf structural_guard_checker) Σ ind u args t mdecl idecl.
End NestedDirectConsistency.
