(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelBlocks ConsistencySpec.

From MetaRocq.SetModel Require Import ModelNestedGlobal SupportedTyped GuardShape.

(** The last step of consistency needs only sound typing in the chosen
    interpretation. Both the plain and nested constructions supply it. *)
Module ModelConsequences (Import Z : IZFU) (Import C : ChoiceOp Z)
    (Import M : GlobalT Z C).
Import L.

Record TypingModel {cf : checker_flags} {base : GuardChecker} {gc : GuardChecker}
    (Σ : global_env_ext) : Type := {
  interpretation : env_model (gc:=base) Σ.1;
  typing_sound : forall Γ t T, Σ ⨾ Γ ⊢ t : T ->
    Pty Σ (genv_of Σ.1.(declarations)) Γ t T
}.

Section Consequences.
Context {cf : checker_flags} {base : GuardChecker} {gc : GuardChecker} {pc : PositivityCriterion}
    (Σ : global_env_ext) (hwfe : wf_ext Σ) (model : TypingModel (base:=base) Σ).

Lemma consistency_of_typing_model na s t :
  Sort.is_propositional s = true ->
  Σ ⨾ [] ⊢ t : tProd na (Sort.super s) s (tSort s) (tRel 0) -> False.
Proof.
  intros hs ht. destruct model as [hm snd].
  destruct hwfe as [_ hud].
  destruct (snd [] _ _ ht) as [_ [hsem]].
  destruct hud as [[_ [_ [v hv]]]].
  pose proof (hsem v (fun _ => ∅) hv ttS) as h.
  cbn in h. rewrite hs in h.
  assert (hempty : ∅ ∈ interp_sort v s).
  { rewrite (interp_sort_prop v s hs). apply empty_in_power. }
  pose proof (propPi_app _ _ _ ∅ h hempty) as hcontra.
  cbn in hcontra. destruct (ZFinempty _ hcontra).
Qed.

Lemma empty_inductive_of_typing_model ind u args t mdecl idecl :
  declared_inductive Σ.1 ind mdecl idecl ->
  idecl.(ind_ctors) = [] ->
  Σ ⨾ [] ⊢ t : tInd ind u args -> False.
Proof.
  intros hd hc ht. destruct model as [hm snd].
  destruct hwfe as [_ hud].
  destruct (snd [] _ _ ht) as [_ [hsem]].
  destruct hud as [[_ [_ [v hv]]]].
  pose proof (hsem v (fun _ => ∅) hv ttS) as h. cbn in h.
  destruct (em_noctors _ hm ind mdecl idecl u v _ _ hd hc h) as [hfalse].
  destruct hfalse.
Qed.

End Consequences.

End ModelConsequences.

Module SemanticInstances (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelBlocks.ModelBlocks Z C.
Include ModelConsequences Z C.
Import L.

(** The PCUIC laws and semantic evidence for one positivity and guard pair. *)
Record ModelInstance (cf : checker_flags) (pc : PositivityCriterion)
    (gc : GuardChecker) : Type := {
  positivity_stable : @PositivityStable pc;
  guard_correct : @GuardCheckerCorrect cf gc;
  positivity_shape : @ModelPositivityShape cf gc pc;
  instance_guard_sound : semantic_guard_sound cf gc pc
}.

Arguments instance_guard_sound {_ _ _} _.

(** Construct the existing plain-block interpretation from a positivity
    certificate and an interpretation of the guard. *)
Local Lemma model_with_induction {cf : checker_flags} {pc : PositivityCriterion}
    {gc : GuardChecker} (inst : ModelInstance cf pc gc)
    (Σ : global_env_ext) :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  wf_ext Σ -> only_plain Σ.1 -> all_axioms_semantically_valid Σ.1 ->
  (env_model Σ.1 × spine_induction_when true (fun _ _ _ => True) Σ.1
    (genv_of Σ.1.(declarations)))%type.
Proof.
  destruct inst as [pst gcc psh GS].
  intros hr hw hp. pose proof (only_supported_of_wf Σ.1 hw.1 hp) as hshape.
  revert hr hw hshape.
  destruct Σ as [[univs decls retro] φ]; cbn.
  intros hretro [[[hu] hdecls] _] hshape hax.
  refine (env_model_wf_semantic GS univs retro decls
    (model_positivity_sound GS) hretro hu hdecls
    (shape_env_of_supported univs retro decls hshape) hax
    (fun _ => constructor_fields_of_supported _ hshape)).
Qed.

(** A plain environment has a model in which typing and conversion are sound. *)
Theorem soundness_of_semantic_instance {cf : checker_flags} {pc : PositivityCriterion}
    {gc : GuardChecker} (inst : ModelInstance cf pc gc)
    (Σ : global_env_ext) :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  wf_ext Σ ->
  only_plain Σ.1 ->
  all_axioms_semantically_valid Σ.1 ->
  let g := genv_of Σ.1.(declarations) in
  (env_model Σ.1 ×
    ((forall Γ t T, Σ ⨾ Γ ⊢ t : T -> Pty Σ g Γ t T) ×
     (forall Γ t u A, Σ ⨾ Γ ⊢ t ≡ u : A -> Pcm Σ g Γ t u A)))%type.
Proof.
  pose proof inst as [pst gcc psh GS].
  intros hr hw hs ha.
  destruct (model_with_induction inst Σ hr hw hs ha) as [hm hsp].
  destruct Σ as [Σ φ]. destruct hw as [hwf _]. cbn in *.
  exact (hm, gm_sound_in_semantic _ (fun _ _ _ _ => I) (instance_guard_sound inst)
    Σ _ φ Σ (env_gm _ hm) hwf eq_refl hwf hsp).
Qed.

(** Every plain environment with valid axioms checked with this pair has a model. *)
Theorem model_of_semantic_instance {cf : checker_flags} {pc : PositivityCriterion}
    {gc : GuardChecker} (inst : ModelInstance cf pc gc)
    (Σ : global_env_ext) :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  wf_ext Σ ->
  only_plain Σ.1 ->
  all_axioms_semantically_valid Σ.1 ->
  env_model Σ.1.
Proof.
  intros hr hw hs ha. exact (fst (soundness_of_semantic_instance inst Σ hr hw hs ha)).
Qed.

Definition typing_model_of_semantic_instance {cf : checker_flags} {pc : PositivityCriterion}
    {gc : GuardChecker} (inst : ModelInstance cf pc gc) (Σ : global_env_ext)
    (hr : Σ.1.(retroknowledge) = Retroknowledge.empty)
    (hw : wf_ext Σ) (hp : only_plain Σ.1) (ha : all_axioms_semantically_valid Σ.1) :
    TypingModel Σ :=
  let '(hm, (snd, _)) := soundness_of_semantic_instance inst Σ hr hw hp ha in
  {| interpretation := hm; typing_sound := snd |}.

(** A closed proof of every proposition would inhabit the empty set. *)
Theorem consistency_of_semantic_instance {cf : checker_flags} {pc : PositivityCriterion}
    {gc : GuardChecker} (inst : ModelInstance cf pc gc)
    (Σ : global_env_ext) na s t :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  wf_ext Σ ->
  only_plain Σ.1 ->
  all_axioms_semantically_valid Σ.1 ->
  Sort.is_propositional s = true ->
  Σ ⨾ [] ⊢ t : tProd na (Sort.super s) s (tSort s) (tRel 0) ->
  False.
Proof.
  intros hr hw hp ha.
  exact (consistency_of_typing_model Σ hw
    (typing_model_of_semantic_instance inst Σ hr hw hp ha) na s t).
Qed.

(** The same interface establishes that constructor-free types are empty. *)
Theorem empty_inductive_of_semantic_instance {cf : checker_flags} {pc : PositivityCriterion}
    {gc : GuardChecker} (inst : ModelInstance cf pc gc)
    (Σ : global_env_ext) ind u args t mdecl idecl :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  wf_ext Σ ->
  only_plain Σ.1 ->
  all_axioms_semantically_valid Σ.1 ->
  declared_inductive Σ.1 ind mdecl idecl ->
  idecl.(ind_ctors) = [] ->
  Σ ⨾ [] ⊢ t : tInd ind u args ->
  False.
Proof.
  intros hr hw hp ha.
  exact (empty_inductive_of_typing_model Σ hw
    (typing_model_of_semantic_instance inst Σ hr hw hp ha) ind u args t mdecl idecl).
Qed.

(** Any subset of the recognized axioms is allowed. Only the last two
    lemmas require stronger assumptions on the underlying set theory. *)
Section Validation.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}.

(** No ordinary axiom declarations need interpretation. *)
Lemma axiom_free_valid Σ :
  axiom_free Σ -> all_axioms_semantically_valid Σ.
Proof.
  intros h newer older kn cb e hb hq.
  unfold axiom_free in h. rewrite e in h.
  apply Forall_app in h as [_ h].
  destruct (Forall_inv h hq hb).
Qed.

Local Lemma recognized_axioms_valid em ac
    (hem : em = true -> em_hyp) (hac : ac = true -> ac_hyp) Σ :
  safe_axioms_decls em ac Σ.(declarations) -> all_axioms_semantically_valid Σ.
Proof.
  intros h. refine (axioms_valid_of _ Σ _ (safe_axioms_ok _ _ _ h)).
  intros Σr φ T s hm hw snd.
  exact (safe_axiom_ok_semantic Σr hm snd em ac hem hac φ T s).
Qed.

(** Includes function and proposition extensionality, UIP and K. *)
Lemma safe_axioms_valid Σ :
  safe_axioms Σ -> all_axioms_semantically_valid Σ.
Proof. exact (recognized_axioms_valid false false ltac:(discriminate) ltac:(discriminate) Σ). Qed.

(** Excluded middle on membership validates excluded middle in PCUIC. *)
Lemma classical_safe_axioms_valid Σ :
  em_hyp -> classical_safe_axioms Σ -> all_axioms_semantically_valid Σ.
Proof.
  intros hem. exact (recognized_axioms_valid true false (fun _ => hem) ltac:(discriminate) Σ).
Qed.

(** Global choice also supplies excluded middle by Diaconescu's argument. *)
Lemma choice_safe_axioms_valid Σ :
  ac_hyp -> choice_safe_axioms Σ -> all_axioms_semantically_valid Σ.
Proof.
  intros hac. exact (recognized_axioms_valid true true (fun _ => ac_em hac) (fun _ => hac) Σ).
Qed.
End Validation.

End SemanticInstances.
