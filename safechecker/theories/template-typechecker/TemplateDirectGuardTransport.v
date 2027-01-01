(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateDirectConversionModel
  TemplateDirectCheckEliminations TemplateDirectReconstruction TemplateAnnotationTransport.


(** A checked prefix can run either the completed or the staged term
    checker. Both reconstruct the same original recursive block. *)
Lemma staged_guard_soundness_completed {cf : checker_flags} {gc : GuardChecker}
    {Σ : global_env_ext} declarations valid_instance guard :
  @DirectReconstruction.guard_spec cf gc Σ
    (staged_completed_view (stage_completed declarations))
    (staged_direct_signatures (stage_completed declarations)) valid_instance guard ->
  @DirectReconstruction.guard_spec cf gc Σ declarations
    (completed_direct_signatures declarations) valid_instance guard.
Proof.
  intros staged co Γ src defs domain wfΓ types bodies derived erased accepted.
  eapply (staged co Γ src defs domain wfΓ types bodies); [| |exact accepted].
  - exact (annotation_derivation_completed declarations valid_instance _ derived).
  - assert (view_eq : forall raw,
      @direct_cast_view (staged_completed_view (stage_completed declarations))
        (staged_direct_signatures (stage_completed declarations)) valid_instance raw =
      @direct_cast_view declarations (completed_direct_signatures declarations) valid_instance raw).
    { intro raw. apply annotation_cast_view_environment_ext.
      - apply staged_completed_view_completed.
      - intro ind. symmetry. apply completed_direct_signature_lookup. }
    rewrite <- erased. apply map_ext. intro d.
    unfold TemplateBasicAst.map_def. now rewrite !view_eq.
Qed.
