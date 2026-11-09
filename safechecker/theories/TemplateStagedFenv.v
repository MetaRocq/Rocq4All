(* Distributed under the terms of the MIT license. *)
(** * Readers of the indexed staged environment

    [TemplateFenv.sfenv] is the staged environment of an inductive block
    over the indexed environment: the completed declarations as an [fenv]
    and at most one pending signature. This file gives the inductive
    checker its readers over [sfenv] and states each against the list
    reader on [se_list se] (the staged declarations [se] stands for), under
    [fenv_built (se_env se)]:
    - [se_view_lookup], the completed view (pending names hidden), is
      [template_lookup (staged_completed_view (se_list se))];
    - [se_fast_signature] reads completed signatures from the cells and is
      [staged_signature (se_list se)];
    - [se_direct_signatures se] is the signature backend of the constructor
      checks; its contract is transported from
      [staged_direct_environment_contract].

    Deviation from the kernel: none in substance. Rocq's kernel adds the
    block's arities to the environment ([Environ.push_rel_context] of the
    arities plus [add_mind] after checking) and reads globals through its
    maps; here the pending block is one extra slot in front of the map. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateStagedEnvironment TemplateFenv
  TemplateDirectConversionModel.
Set Default Goal Selector "!".

(** ** The completed view *)

(** The completed declarations with the pending name hidden. *)
Definition se_view_lookup (se : sfenv) (kn : kername) : option Ast.Env.global_decl :=
  match se.(se_pending) with
  | Some (k, _) => if eqb kn k then None else fe_lookup se.(se_env) kn
  | None => fe_lookup se.(se_env) kn
  end.

Lemma se_view_lookup_completed se kn : se_view_lookup se kn = se_completed_lookup se kn.
Proof.
  unfold se_view_lookup, se_completed_lookup, se_lookup.
  destruct se.(se_pending) as [[k s]|].
  - destruct (eqb kn k); [reflexivity|]. destruct (fe_lookup _ kn); reflexivity.
  - destruct (fe_lookup _ kn); reflexivity.
Qed.

Lemma se_view_lookup_spec se kn : fenv_built se.(se_env) ->
  se_view_lookup se kn = template_lookup (staged_completed_view (se_list se)) kn.
Proof.
  intros built. rewrite se_view_lookup_completed, staged_completed_view_lookup.
  now apply se_completed_lookup_spec.
Qed.

(** ** Signatures from the cells *)

Definition se_fast_signature (se : sfenv) ind
  : option (template_mutual_signature * template_inductive_signature) :=
  match se.(se_pending) with
  | Some (k, s) =>
      if eqb ind.(inductive_mind) k
      then option_map (fun b => (s,b)) (nth_error s.(signature_bodies) ind.(inductive_ind))
      else fe_signature se.(se_env) ind
  | None => fe_signature se.(se_env) ind
  end.

Lemma se_fast_signature_of Σ p ind :
  se_fast_signature {| se_env := fenv_of Σ; se_pending := p |} ind =
  se_signature {| se_env := fenv_of Σ; se_pending := p |} ind.
Proof.
  assert (completed : fe_signature (fenv_of Σ) ind = se_signature (se_of (fenv_of Σ)) ind).
  { rewrite fe_signature_of, se_signature_spec by apply fenv_built_of.
    rewrite se_list_of. exact (completed_direct_signature_lookup Σ ind). }
  destruct p as [[k s]|]; [|exact completed].
  unfold se_fast_signature, se_signature, se_lookup; cbn [se_pending se_env].
  destruct (eqb_spec (inductive_mind ind) k) as [same|different]; [reflexivity|].
  rewrite completed. reflexivity.
Qed.

Lemma se_fast_signature_spec se ind : fenv_built se.(se_env) ->
  se_fast_signature se ind = staged_signature (se_list se) ind.
Proof.
  destruct se as [fe p]; cbn [se_env]. intros built.
  rewrite (fenv_built_pin fe built), se_fast_signature_of.
  apply se_signature_spec, fenv_built_of.
Qed.

(** ** The signature backend of the constructor checks *)

Definition se_direct_signatures (se : sfenv)
  : direct_signature_backend (staged_completed_view (se_list se)) := {|
  direct_signature_lookup := se_fast_signature se;
  direct_signature_read := se_view_lookup se
|}.

Definition se_direct_environment_contract {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    (wfΣ : wf Σ) (se : sfenv) (built : fenv_built se.(se_env))
    (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) (se_list se)) :
  direct_environment_contract Σ (staged_completed_view (se_list se)) (se_direct_signatures se).
Proof.
  destruct (staged_direct_environment_contract wfΣ (se_list se) translated)
    as [view reflection forward backward _].
  constructor.
  - exact view.
  - exact reflection.
  - intros ind md id declared. cbn [direct_signature_lookup se_direct_signatures].
    rewrite se_fast_signature_spec by exact built. exact (forward ind md id declared).
  - intros ind sm sb found. cbn [direct_signature_lookup se_direct_signatures] in found.
    rewrite se_fast_signature_spec in found by exact built. exact (backward ind sm sb found).
  - intros kn. cbn [direct_signature_read se_direct_signatures].
    now apply se_view_lookup_spec.
Qed.

(** [staged_direct_check_model] over an arbitrary signature backend of the
    staged view, given its contract (for instance [se_direct_signatures]). *)
Definition staged_check_model_with {cf : checker_flags} {gc : GuardChecker}
    {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {retro : RetroknowledgeWellformed Σ}
    (wfΣ : wf Σ) (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    (hComparison : DeclarativeComparisonInjectivity Σ) ds
    (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) ds)
    (signatures : direct_signature_backend (staged_completed_view ds))
    (contract : direct_environment_contract Σ (staged_completed_view ds) signatures) : direct_check_model Σ := {|
  direct_model_environment := wfΣ;
  direct_model_injectivity := hInj;
  direct_model_retro := retro;
  direct_model_normalization := hNorm;
  direct_model_comparison := hComparison;
  direct_model_declarations := staged_completed_view ds;
  direct_model_signatures := signatures;
  direct_model_backend := staged_split_model ds (template_universes Σ);
  direct_model_translation := contract;
  direct_model_conversion := staged_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison ds translated
|}.
