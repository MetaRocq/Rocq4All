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
From MetaRocq.SetModel Require Import SupportedTyped NestedDirectConsistency NestedGuardDirect.

(** * A guard-independent interface: "the guard guarantees the unique solution"

    Design probe for R334 (see [design/R334-guard-interface.md]).  [GuardSolves gc pc spines] is the
    only property of the guard the set model needs: every fixpoint block accepted by [gc] (with its
    typing premises) has a unique solution in every model whose constants and inductives satisfy
    [guard_environment], and [gc] accepts no cofixpoint.  The direct consistency theorem below is
    proved for ANY guard with this interface, through the existing guard-generic lemmas
    [env_model_wf_semantic], [model_positivity_sound] and [gm_sound_in_semantic]; [GuardShape] is
    only one way to obtain an instance. *)

Module GuardInterfaceCore (Import Z : IZFU) (Import C : ChoiceOp Z).
Include NestedGuardDirect.NestedGuardDirectCore Z C.
Import L.

Class GuardSolves {cf : checker_flags} (gc : GuardChecker) (pc : PositivityCriterion) (spines : bool) :=
  guard_solves : semantic_guard_sound_with_induction cf gc pc spines.

(** The structural (shape) guard is one instance, at every [spines]. *)
#[export] Instance shape_guard_solves {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
    {gsh : GuardShape} {spines : bool} : GuardSolves gc pc spines :=
  shape_semantic_guard_sound.

Section Generic.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
    {pst : PositivityStable} {mpsh : ModelPositivityShape}
    {spines : bool} {GS : GuardSolves gc pc spines}.

(** The fields side condition, vacuous for [spines = false]. *)
Definition fields_when (decls : global_declarations) : Prop :=
  spines = true -> Forall (fun d => declaration_constructor_fields d.1 d.2) decls.

(** [env_model_wf_nestedc] with [GuardShape] replaced by the interface. *)
Theorem env_model_wf_solves (P : global_declarations -> term -> Prop) univs retro decls :
  retro = Retroknowledge.empty ->
  (forall Σr φ T s, env_model Σr -> wf Σr -> P Σr.(declarations) T ->
     (Σr, φ) ⨾ [] ⊢ T : tSort s -> axiom_ok Σr φ T) ->
  on_global_univs univs ->
  on_global_decls (lift_typing typing) univs retro decls ->
  nested_env_okcb (snd univs) decls ->
  axioms_ok P decls ->
  fields_when decls ->
  (env_model (mk_global_env univs decls retro) ×
   spine_induction_when spines (fun _ _ _ => True) (mk_global_env univs decls retro) (genv_of decls))%type.
Proof.
  intros hretro hval hu hdecls hn hax hf.
  have hc := Fresh.cont_okbA_typed _ (Some (snd univs)) _ _ _ hu hdecls (Fresh.valtC_wfm (snd univs)).
  exact (env_model_wf_semantic GS univs retro decls
    (model_positivity_sound GS) hretro hu hdecls
    (shape_env_autoc univs retro decls (on_decls_supported _ _ _ hdecls) hc hn)
    (axioms_valid_of P (mk_global_env univs decls retro) (fun Σr φ T s hm hw _ => hval Σr φ T s hm hw) hax)
    hf).
Qed.

(** [direct_model_ax] with [GuardShape] replaced by the interface. *)
Theorem solves_model_ax (P : global_declarations -> term -> Prop) (Σ : global_env) :
  Σ.(retroknowledge) = Retroknowledge.empty ->
  (forall Σr φ T s, env_model Σr -> wf Σr -> P Σr.(declarations) T ->
     (Σr, φ) ⨾ [] ⊢ T : tSort s -> axiom_ok Σr φ T) ->
  wf Σ -> direct_okb Σ = true -> axioms_ok P Σ.(declarations) -> fields_when Σ.(declarations) ->
  (env_model Σ × spine_induction_when spines (fun _ _ _ => True) Σ (genv_of Σ.(declarations)))%type.
Proof.
  rw direct_okb_spec. destruct Σ as [univs decls retro]; cbn. intros hretro hval [[hu] hdecls] hn hax hf.
  exact (env_model_wf_solves P univs retro decls hretro hval hu hdecls hn hax hf).
Qed.

(** The typing model, from the interface instead of [sound_in]. *)
Definition solves_typing_model (Σ : global_env_ext) (hw : wf_ext Σ) (hm : env_model Σ.1)
    (hsp : spine_induction_when spines (fun _ _ _ => True) Σ.1 (genv_of Σ.1.(declarations))) : TypingModel Σ.
Proof.
  destruct Σ as [Σ φ].
  exact {| interpretation := hm;
           typing_sound := fst (gm_sound_in_semantic _ (fun _ _ _ _ => I) GS Σ (genv_of Σ.(declarations)) φ Σ
             (env_gm _ hm) hw.1 eq_refl hw.1 hsp) |}.
Defined.

(** Target theorem: consistency for any guard providing the interface. *)
Theorem guard_solves_consistency (Σ : global_env_ext) na s t :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  wf_ext Σ ->
  axiom_free Σ.1 -> direct_okb Σ.1 = true ->
  fields_when Σ.1.(declarations) ->
  Sort.is_propositional s = true ->
  @typing cf gc Σ [] t (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False.
Proof.
  intros hr hw ha hok hf.
  have [hm hsp] : (env_model Σ.1 × spine_induction_when spines (fun _ _ _ => True) Σ.1 (genv_of Σ.1.(declarations)))%type.
  { refine (solves_model_ax (fun _ _ => False) Σ.1 hr _ hw.1 hok (axiom_free_axioms_ok _ _ ha) hf).
    intros ????? _ []. }
  exact (consistency_of_typing_model Σ hw (solves_typing_model Σ hw hm hsp) na s t).
Qed.

(** One-guard environment model: the direct hypotheses at a single guard with the
    interface, without a [base]/[top] split. *)
Theorem guard_solves_env_model (Σ : global_env) :
  Σ.(retroknowledge) = Retroknowledge.empty ->
  wf Σ ->
  axiom_free Σ -> direct_okb Σ = true ->
  fields_when Σ.(declarations) ->
  env_model Σ.
Proof.
  intros hr hw ha hok hf.
  refine (fst (solves_model_ax (fun _ _ => False) Σ hr _ hw hok (axiom_free_axioms_ok _ _ ha) hf)).
  intros ????? _ [].
Qed.

(** The typing model of a one-guard environment. *)
Definition guard_solves_typing_model (Σ : global_env_ext)
    (hr : Σ.1.(retroknowledge) = Retroknowledge.empty) (hw : wf_ext Σ)
    (ha : axiom_free Σ.1) (hok : direct_okb Σ.1 = true)
    (hf : fields_when Σ.1.(declarations)) : TypingModel Σ.
Proof.
  have [hm hsp] : (env_model Σ.1 × spine_induction_when spines (fun _ _ _ => True) Σ.1 (genv_of Σ.1.(declarations)))%type.
  { refine (solves_model_ax (fun _ _ => False) Σ.1 hr _ hw.1 hok (axiom_free_axioms_ok _ _ ha) hf).
    intros ????? _ []. }
  exact (solves_typing_model Σ hw hm hsp).
Defined.

(** Empty inductives are uninhabited, for any guard with the interface. *)
Theorem guard_solves_empty_inductive (Σ : global_env_ext) ind u args t md id :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  wf_ext Σ ->
  axiom_free Σ.1 -> direct_okb Σ.1 = true ->
  fields_when Σ.1.(declarations) ->
  declared_inductive Σ.1 ind md id -> id.(ind_ctors) = [] ->
  @typing cf gc Σ [] t (tInd ind u args) -> False.
Proof.
  intros hr hw ha hok hf.
  exact (empty_inductive_of_typing_model Σ hw (guard_solves_typing_model Σ hr hw ha hok hf) ind u args t md id).
Qed.

End Generic.

(** The sealed statement is a corollary with an unchanged statement. *)
Lemma direct_consistency_gen_from_solves {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
    {pst : PositivityStable} {gsh : GuardShape} {psh : PositivityShape}
    (Σ : global_env_ext) na s t :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  wf_ext Σ ->
  axiom_free Σ.1 -> direct_okb Σ.1 = true ->
  Sort.is_propositional s = true ->
  @typing cf gc Σ [] t (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False.
Proof. exact (fun hr hw ha hok => guard_solves_consistency (spines:=false) Σ na s t hr hw ha hok ltac:(discriminate)). Qed.

End GuardInterfaceCore.
