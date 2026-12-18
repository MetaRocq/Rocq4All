(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification PCUICPositivityDefault.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingData.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets NestedDirectConsistency
  NestedMvpElab NestedMvpInfer.
Require Import TypingTransparent TypingTransparentDirect.

#[local] Existing Instance NestedMvpInfer.mvp_orc_none.
#[local] Existing Instance NestedMvpInfer.mvp_up_none_sound.

(** No primitive operations are postulated. With empty retroknowledge the
    remaining declarations are abstract types. Check that the *types*
    of the missing bodies are sorts, independently of the name check. *)
Definition abstract_typeb (d : kername * NT.Env.global_decl) :=
  match d.2 with
  | NT.Env.ConstantDecl cb =>
    match cb.(NT.Env.cst_body), cb.(NT.Env.cst_quot) with
    | None, None => match cb.(NT.Env.cst_type) with NT.tSort _ => true | _ => false end
    | _, _ => true
    end
  | _ => true
  end.

Lemma transparent_types : forallb abstract_typeb Input.decls = true.
Proof. vm_compute. reflexivity. Qed.

Module Model (Import Z : IZFU) (Import C : ChoiceOp Z).
Module D := NestedDirectConsistency.NestedDirectConsistencyCore Z C.
Import D.
Import L.

Definition abstract_type (_ : global_declarations) (T : term) : Prop :=
  exists s, T = tSort s.

Lemma abstract_types_elab (ds : NT.Env.global_declarations) :
  forallb abstract_typeb ds = true ->
  axioms_ok abstract_type (mvp_elab_env_b (map Annotation.annotate_global_uncached ds)).
Proof.
  induction ds as [|[kn [cb|md]] ds IH]; [exact (fun _ => I)| |].
  - cbn [forallb]. intros h. apply andb_prop in h as [h hd].
    split; [|exact (IH hd)].
    destruct cb as [ty body univs rel quot height abbrev opaque].
    destruct body; [discriminate|]. destruct quot; [discriminate|].
    destruct ty; try discriminate. intros _ _. eexists. reflexivity.
  - exact IH.
Qed.

Lemma transparent_axioms : axioms_ok abstract_type tyenv.
Proof. exact (abstract_types_elab _ transparent_types). Qed.

Lemma abstract_type_ok {cf : checker_flags} Σr φ T :
  abstract_type Σr.(declarations) T -> axiom_ok Σr φ T.
Proof.
  intros [s ->]. apply axiom_valid_ok. intros v _.
  change (∅ ∈ interp_sort v s). unfold interp_sort.
  destruct Sort.to_csort; first [apply empty_in_univ|apply empty_in_power].
Qed.

(** This criterion applies to any corrected elaboration that satisfies the
    two checks. [TypingTransparentGuard] rules out well-formedness of the
    present elaboration, so there is no consistency claim for [tyΣ]. *)
Section AbstractTypes.
Context (Σ : global_env)
        (hretro : Σ.(retroknowledge) = Retroknowledge.empty)
        (hdirect : direct_okb Σ = true)
        (haxioms : axioms_ok abstract_type Σ.(declarations)).

Theorem abstract_types_model {cf : checker_flags} :
  @wf (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ ->
  env_model Σ.
Proof.
  intros hwf.
  refine (direct_model_ax abstract_type Σ hretro _ hwf hdirect haxioms).
  intros Σr φ T s _ _ ht _. exact (abstract_type_ok _ _ _ ht).
Qed.

Theorem abstract_types_consistency {cf : checker_flags} (φ : universes_decl) na s t :
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker (Σ, φ) ->
  Sort.is_propositional s = true ->
  @typing cf structural_guard_checker (Σ, φ) [] t (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False.
Proof.
  intros [hwf hud] hs ht.
  pose proof (abstract_types_model hwf) as hm.
  destruct (sound_in Σ φ Σ hm hwf eq_refl) as [snd _].
  destruct (snd [] _ _ ht) as [_ [hsem]].
  destruct hud as [[_ [_ [v hv]]]].
  pose proof (hsem v (fun _ => ∅) hv ttS) as h. cbn in h. rw hs in h.
  assert (hempty : ∅ ∈ interp_sort v s).
  { rw interp_sort_prop; [exact hs|]. apply empty_in_power. }
  pose proof (propPi_app _ _ _ ∅ h hempty) as hcontra. cbn in hcontra.
  destruct (ZFinempty _ hcontra).
Qed.

Theorem abstract_types_empty_inductive {cf : checker_flags} (φ : universes_decl) ind u args t md body :
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker (Σ, φ) ->
  declared_inductive Σ ind md body -> body.(ind_ctors) = [] ->
  @typing cf structural_guard_checker (Σ, φ) [] t (tInd ind u args) -> False.
Proof.
  intros [hwf hud] hd hc ht.
  pose proof (abstract_types_model hwf) as hm.
  destruct (sound_in Σ φ Σ hm hwf eq_refl) as [snd _].
  destruct (snd [] _ _ ht) as [_ [hsem]].
  destruct hud as [[_ [_ [v hv]]]].
  enough (hF : FalseS) by destruct hF.
  pose proof (hsem v (fun _ => ∅) hv ttS) as h. cbn in h.
  destruct (em_noctors _ hm ind md body u v _ _ hd hc h) as [hF]. exact hF.
Qed.
End AbstractTypes.
End Model.
