(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.SetModel Require Import SetLogic SetTheory ConsistencySpec ConsistencyDirect.
From MetaRocq.SetModel Require Import SupportedSpec SupportedTyped.
From MetaRocq.SetModel Require Import GuardInst PositivityInst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.

(** * Consistency, in every model of [IZFU]

    A closed proof of [forall P, P] would denote an element of the
    interpretation of its type, which holds only if [∅], the proof of every
    true proposition, belongs to every proposition, [∅] included.  A safe
    axiom denotes the element [ZFchoice] chooses in its type, which
    contains it ([safe_axiom_ok]): [∅] for the propositions, a choice
    function for the axiom of choice.  For excluded middle, this needs
    excluded middle on membership, so the classical statement is proved in
    every model of [IZFU_EM]; for the axiom of choice, a global choice
    operator, so that statement is proved in every model of [IZFU_AC].
    The model is built with a [ChoiceOp], which [NoChoice] and
    [ChoiceOf] provide. *)

Definition axiom_free_safe_axioms_decls := ConsistencyDirect.axiom_free_safe_axioms_decls.

Module ConsistencyCore (Z : IZFU) (C : ChoiceOp Z).
Import Z.
Module Import D := ConsistencyDirect.ConsistencyDirectCore Z C.
Module Import M := D.M.

Lemma consistency_gen {cf : checker_flags} em ac (hem : em = true -> em_hyp) (hac : ac = true -> ac_hyp)
    (Σ : global_env_ext) na s t :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  wf_ext Σ -> only_supported Σ.1 -> safe_axioms_decls em ac Σ.1.(declarations) ->
  Sort.is_propositional s = true ->
  Σ ⨾ [] ⊢ t : tProd na (Sort.super s) s (tSort s) (tRel 0) -> False.
Proof.
  intros hretro hwf hov.
  exact (D.direct_consistency_gen em ac hem hac Σ na s t hretro hwf (only_supported_direct_okb _ hov)).
Qed.

(** A closed inhabitant of an inductive type without constructors would
    denote an element of the type's interpretation, which has none. *)
Lemma empty_inductive_gen {cf : checker_flags} em ac (hem : em = true -> em_hyp) (hac : ac = true -> ac_hyp)
    (Σ : global_env_ext) ind u args t mdecl idecl :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  wf_ext Σ -> only_supported Σ.1 -> safe_axioms_decls em ac Σ.1.(declarations) ->
  declared_inductive Σ.1 ind mdecl idecl -> idecl.(ind_ctors) = [] ->
  Σ ⨾ [] ⊢ t : tInd ind u args -> False.
Proof.
  intros hretro hwf hov.
  exact (D.direct_empty_inductive_gen em ac hem hac Σ ind u args t mdecl idecl hretro hwf (only_supported_direct_okb _ hov)).
Qed.

(** The same two statements with the part of [only_supported] that typing
    does not give ([SupportedTyped.v]): [plain_decl], and
    [rec_args_annot_ok], the independence of the earlier recursive
    arguments with annotations included. *)
Lemma consistency_gen_typed {cf : checker_flags} em ac (hem : em = true -> em_hyp) (hac : ac = true -> ac_hyp)
    (Σ : global_env_ext) na s t :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  wf_ext Σ ->
  ind_decls_all (fun kn mdecl => plain_decl kn mdecl /\ rec_args_annot_ok kn mdecl) Σ.1.(declarations) ->
  safe_axioms_decls em ac Σ.1.(declarations) ->
  Sort.is_propositional s = true ->
  Σ ⨾ [] ⊢ t : tProd na (Sort.super s) s (tSort s) (tRel 0) -> False.
Proof.
  intros hretro hwf hov.
  exact (consistency_gen em ac hem hac Σ na s t hretro hwf (only_supported_of_wf Σ.1 hwf.1 hov)).
Qed.

Lemma empty_inductive_gen_typed {cf : checker_flags} em ac (hem : em = true -> em_hyp) (hac : ac = true -> ac_hyp)
    (Σ : global_env_ext) ind u args t mdecl idecl :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  wf_ext Σ ->
  ind_decls_all (fun kn mdecl => plain_decl kn mdecl /\ rec_args_annot_ok kn mdecl) Σ.1.(declarations) ->
  safe_axioms_decls em ac Σ.1.(declarations) ->
  declared_inductive Σ.1 ind mdecl idecl -> idecl.(ind_ctors) = [] ->
  Σ ⨾ [] ⊢ t : tInd ind u args -> False.
Proof.
  intros hretro hwf hov.
  exact (empty_inductive_gen em ac hem hac Σ ind u args t mdecl idecl hretro hwf (only_supported_of_wf Σ.1 hwf.1 hov)).
Qed.

End ConsistencyCore.

Module ConsistencyAxioms (Z : IZFU) : ConsistencyAxiomsSig.
Module ZC := NoChoice Z.
Module Import C := ConsistencyCore Z ZC.

Definition no_em : false = true -> M.em_hyp := fun e => match diff_false_true e with end.
Definition no_ac : false = true -> M.ac_hyp := fun e => match diff_false_true e with end.

Definition sprop_consistency Σ na t hretro hwf hni hna ht :=
  @consistency_gen sprop_checker_flags false false no_em no_ac Σ na sSProp t hretro hwf hni hna eq_refl ht.

Definition prop_consistency Σ na t hretro hwf hni hna ht :=
  @consistency_gen prop_checker_flags false false no_em no_ac Σ na sProp t hretro hwf hni hna eq_refl ht.

Definition empty_inductive {cf : checker_flags} Σ ind u args t mdecl idecl :=
  @empty_inductive_gen cf false false no_em no_ac Σ ind u args t mdecl idecl.

End ConsistencyAxioms.

(** Without axioms. *)
Module Consistency (Z : IZFU) : ConsistencySig.
Module A := ConsistencyAxioms Z.

Definition sprop_consistency Σ na t hretro hwf hni haf :=
  A.sprop_consistency Σ na t hretro hwf hni (axiom_free_safe_axioms_decls false false Σ.1 haf).

Definition prop_consistency Σ na t hretro hwf hni haf :=
  A.prop_consistency Σ na t hretro hwf hni (axiom_free_safe_axioms_decls false false Σ.1 haf).

Definition empty_inductive {cf : checker_flags} Σ ind u args t mdecl idecl hretro hwf hni haf :=
  @A.empty_inductive cf Σ ind u args t mdecl idecl hretro hwf hni (axiom_free_safe_axioms_decls false false Σ.1 haf).

End Consistency.

(** In a model of [IZFU_EM], with excluded middle among the axioms. *)
Module ConsistencyEM (Z : IZFU_EM) : ConsistencyEMSig.
Module ZC := NoChoice Z.
Module Import C := ConsistencyCore Z ZC.

Definition no_ac : false = true -> M.ac_hyp := fun e => match diff_false_true e with end.

Definition sprop_consistency Σ na t hretro hwf hni hna ht :=
  @consistency_gen sprop_checker_flags true false (fun _ => Z.ZFem) no_ac Σ na sSProp t hretro hwf hni hna eq_refl ht.

Definition prop_consistency Σ na t hretro hwf hni hna ht :=
  @consistency_gen prop_checker_flags true false (fun _ => Z.ZFem) no_ac Σ na sProp t hretro hwf hni hna eq_refl ht.

Definition empty_inductive {cf : checker_flags} Σ ind u args t mdecl idecl :=
  @empty_inductive_gen cf true false (fun _ => Z.ZFem) no_ac Σ ind u args t mdecl idecl.

End ConsistencyEM.

(** In a model of [IZFU_AC], with excluded middle and the axiom of choice
    among the axioms. *)
Module ConsistencyAC (Z : IZFU_AC) : ConsistencyACSig.
Module ZC := ChoiceOf Z.
Module Import C := ConsistencyCore Z ZC.

Definition sprop_consistency Σ na t hretro hwf hni hna ht :=
  @consistency_gen sprop_checker_flags true true (fun _ => Z.ZFem) (fun _ => Z.ZFchoice_spec)
    Σ na sSProp t hretro hwf hni hna eq_refl ht.

Definition prop_consistency Σ na t hretro hwf hni hna ht :=
  @consistency_gen prop_checker_flags true true (fun _ => Z.ZFem) (fun _ => Z.ZFchoice_spec)
    Σ na sProp t hretro hwf hni hna eq_refl ht.

Definition empty_inductive {cf : checker_flags} Σ ind u args t mdecl idecl :=
  @empty_inductive_gen cf true true (fun _ => Z.ZFem) (fun _ => Z.ZFchoice_spec) Σ ind u args t mdecl idecl.

End ConsistencyAC.
