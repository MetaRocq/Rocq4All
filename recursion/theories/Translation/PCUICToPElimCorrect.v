(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import Lia.
From MetaRocq.Utils Require Import utils MROption monad_utils.
Local Notation "'let*' x ':=' a 'in' b" :=
  (match a with Some x => b | None => None end)
  (at level 10, x pattern, a at level 100, b at level 200).
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTranslationLemmas.
From MetaRocq.PCUIC Require PCUICGuard PCUICTyping PCUICCumulSize PCUICCases PCUICNatLiteralShape PCUICSigmaCalculus PCUICEquality.
From MetaRocq.PElim Require Import PElimTyping.
From MetaRocq.PElim Require PElimEliminators.
From MetaRocq.Recursion.Translation Require Import PCUICToPElim PCUICToPElimLemmas.

Module DeclarationLemmas := EnvironmentTranslationLemmas
  PCUICAst.PCUICTerm PCUICAst.PCUICEnvironment PElimTerm PElimEnvironment.

Section EnvironmentMetadata.
Context {cf : checker_flags}.
Context (translate_declaration : PElimEnvironment.global_env_ext -> kername ->
  PCUICAst.PCUICEnvironment.global_decl -> option PElimEnvironment.global_decl).

Lemma translation_universe_constraints Σ ΣE :
  DeclarationTranslation.translate_environment translate_declaration Σ = Some ΣE ->
  PCUICAst.PCUICLookup.global_ext_constraints Σ = PElimLookup.global_ext_constraints ΣE.
Proof.
  intro translated.
  destruct (DeclarationLemmas.translate_environment_metadata _ _ _ translated)
    as [universes [_ extension]].
  unfold PCUICAst.PCUICLookup.global_ext_constraints, PElimLookup.global_ext_constraints,
    PCUICAst.PCUICLookup.global_constraints, PElimLookup.global_constraints.
  now rewrite <- universes, <- extension.
Qed.

Lemma translation_wf_sort Σ ΣE s :
  DeclarationTranslation.translate_environment translate_declaration Σ = Some ΣE ->
  PCUICAst.PCUICLookup.wf_sort Σ s -> PElimLookup.wf_sort ΣE s.
Proof.
  intros translated.
  destruct (DeclarationLemmas.translate_environment_metadata _ _ _ translated)
    as [universes [_ extension]].
  unfold PCUICAst.PCUICLookup.wf_sort, PElimLookup.wf_sort.
  destruct s; try exact (fun h => h).
  unfold PCUICAst.PCUICLookup.wf_universe, PElimLookup.wf_universe,
    PCUICAst.PCUICLookup.global_ext_levels, PElimLookup.global_ext_levels.
  now rewrite <- universes, <- extension.
Qed.

Lemma translation_consistent_instance Σ ΣE univs u :
  DeclarationTranslation.translate_environment translate_declaration Σ = Some ΣE ->
  PCUICAst.PCUICLookup.consistent_instance_ext Σ univs u ->
  PElimLookup.consistent_instance_ext ΣE univs u.
Proof.
  intros translated.
  destruct (DeclarationLemmas.translate_environment_metadata _ _ _ translated)
    as [universes [_ extension]].
  unfold PCUICAst.PCUICLookup.consistent_instance_ext, PElimLookup.consistent_instance_ext,
    PCUICAst.PCUICLookup.consistent_instance, PElimLookup.consistent_instance,
    PCUICAst.PCUICLookup.global_ext_levels, PElimLookup.global_ext_levels,
    PCUICAst.PCUICLookup.global_ext_constraints, PElimLookup.global_ext_constraints,
    PCUICAst.PCUICLookup.global_constraints, PElimLookup.global_constraints.
  now rewrite <- universes, <- extension.
Qed.

(** Replay a declaration translation in the completed target environment.
    Each handler supplies the stability statement for its use of the prefix. *)
Lemma translate_declaration_lookup Σ ΣE kn decl :
  DeclarationTranslation.translate_environment translate_declaration Σ = Some ΣE ->
  PCUICAst.PCUICEnvironment.lookup_env Σ.1 kn = Some decl ->
  (forall declE prefix newer,
    ΣE.1.(PElimEnvironment.declarations) = newer ++ ((kn, declE) :: prefix) ->
    translate_declaration
      (PElimEnvironment.mk_global_env Σ.1.(PCUICAst.PCUICEnvironment.universes) prefix
        Σ.1.(PCUICAst.PCUICEnvironment.retroknowledge), DeclarationTranslation.declaration_universes decl)
      kn decl = Some declE ->
    translate_declaration ΣE kn decl = Some declE) ->
  ∑ declE, PElimEnvironment.lookup_env ΣE.1 kn = Some declE ×
    translate_declaration ΣE kn decl = Some declE.
Proof.
  unfold DeclarationTranslation.translate_environment, DeclarationTranslation.translate_global_env.
  destruct (DeclarationTranslation.translate_global_declarations translate_declaration
    Σ.1.(PCUICAst.PCUICEnvironment.universes) Σ.1.(PCUICAst.PCUICEnvironment.retroknowledge)
    Σ.1.(PCUICAst.PCUICEnvironment.declarations)) as [declsE|] eqn:translated; [|discriminate].
  intros environment_at source_at stable. inversion environment_at; subst ΣE.
  destruct (DeclarationLemmas.translate_global_declarations_lookup
    _ _ _ _ _ _ _ translated source_at) as [declE [lookup [prefix [newer [shape step]]]]].
  exists declE. split; [exact lookup|].
  eapply stable; eassumption.
Qed.

End EnvironmentMetadata.

Section LocalPreservation.
Context {cf : checker_flags} {gc : PCUICGuard.GuardChecker}.
Context (scheme : PElimEliminators.induction_hypothesis_scheme).
Context (translate_case : PElimEnvironment.global_env_ext ->
  case_info -> translated_predicate -> PElimAst.term ->
  list (list aname * PElimAst.term) -> option PElimAst.term).
Context (translate_fix translate_cofix : PElimEnvironment.global_env_ext ->
  BasicAst.mfixpoint sort PCUICAst.term -> nat -> option PElimAst.term).

(** The translation witnesses for a local judgment share one target context. *)
Definition translated_typing (ΣE : PElimEnvironment.global_env_ext)
    (Γ : PCUICAst.PCUICEnvironment.context) (t A : PCUICAst.term) : Type :=
  ∑ ΓE tE AE,
    (translate_context translate_case translate_fix translate_cofix ΣE Γ = Some ΓE) ×
    (translate_term translate_case translate_fix translate_cofix ΣE t = Some tE) ×
    (translate_term translate_case translate_fix translate_cofix ΣE A = Some AE) ×
    typing scheme ΣE ΓE tE AE.

(** The comparison induction also produces translations of both endpoints
    and their common type, including intermediate terms in transitivity. *)
Definition translated_comparison (ΣE : PElimEnvironment.global_env_ext)
    (Γ : PCUICAst.PCUICEnvironment.context) (t u A : PCUICAst.term) : Type :=
  ∑ ΓE tE uE AE,
    (translate_context translate_case translate_fix translate_cofix ΣE Γ = Some ΓE) ×
    (translate_term translate_case translate_fix translate_cofix ΣE t = Some tE) ×
    (translate_term translate_case translate_fix translate_cofix ΣE u = Some uE) ×
    (translate_term translate_case translate_fix translate_cofix ΣE A = Some AE) ×
    PElimCumulativitySpec.convSpec0 scheme
      (typing scheme) ΣE ΓE tE uE AE.

Lemma translation_sort_typing ΣE Γ ΓE s :
  translate_context translate_case translate_fix translate_cofix ΣE Γ = Some ΓE ->
  PElimEnvTyping.All_local_env
    (PElimEnvTyping.lift_typing1 (typing scheme ΣE)) ΓE ->
  PElimLookup.wf_sort ΣE s ->
  translated_typing ΣE Γ (PCUICAst.tSort s) (PCUICAst.tSort (Sort.super s)).
Proof.
  intros context_translation local sorted.
  exists ΓE, (PElimAst.tSort s), (PElimAst.tSort (Sort.super s)).
  split; [exact context_translation|].
  split; [reflexivity|]. split; [reflexivity|].
  now apply type_Sort.
Qed.

(** Resolve the source variable along the translated context. The lifting
    premise is supplied by the syntax lemma for the chosen handlers. *)
Lemma translation_rel_typing ΣE Γ ΓE n declaration :
  translate_context translate_case translate_fix translate_cofix ΣE Γ = Some ΓE ->
  PElimEnvTyping.All_local_env
    (PElimEnvTyping.lift_typing1 (typing scheme ΣE)) ΓE ->
  nth_error Γ n = Some declaration ->
  (forall A AE,
    translate_term translate_case translate_fix translate_cofix ΣE A = Some AE ->
    translate_term translate_case translate_fix translate_cofix ΣE (PCUICAst.lift (S n) 0 A) =
      Some (PElimAst.lift (S n) 0 AE)) ->
  translated_typing ΣE Γ (PCUICAst.tRel n) (PCUICAst.lift (S n) 0 declaration.(decl_type)).
Proof.
  intros context_at local selected lift_at.
  destruct (DeclarationLemmas.translate_context_nth_error _ 0 _ _ _ _
    context_at selected) as [declarationE [selectedE translated]].
  assert (type_at : translate_term translate_case translate_fix translate_cofix ΣE
    declaration.(decl_type) = Some declarationE.(decl_type)).
  { unfold DeclarationLemmas.Translation.translate_decl in translated. cbn beta in translated.
    destruct (translate_term translate_case translate_fix translate_cofix ΣE
      declaration.(decl_type)); [| discriminate].
    destruct declaration as [na [value|] A s]; cbn in *.
    - destruct (translate_term translate_case translate_fix translate_cofix ΣE value);
        inversion translated. reflexivity.
    - inversion translated. reflexivity. }
  exists ΓE, (PElimAst.tRel n), (PElimAst.lift (S n) 0 declarationE.(decl_type)).
  split; [exact context_at|]. split; [reflexivity|].
  split; [now apply lift_at|].
  eapply type_Rel; eassumption.
Qed.

Lemma translation_constant_typing ΣE Γ ΓE kn u declaration declarationE :
  translate_context translate_case translate_fix translate_cofix ΣE Γ = Some ΓE ->
  PElimEnvTyping.All_local_env
    (PElimEnvTyping.lift_typing1 (typing scheme ΣE)) ΓE ->
  PElimLookup.declared_constant ΣE.1 kn declarationE ->
  PElimLookup.consistent_instance_ext ΣE declarationE.(cst_universes) u ->
  translate_term translate_case translate_fix translate_cofix ΣE
    (subst_instance u declaration.(PCUICAst.PCUICEnvironment.cst_type)) =
      Some (subst_instance u declarationE.(cst_type)) ->
  translated_typing ΣE Γ (PCUICAst.tConst kn u)
    (subst_instance u declaration.(PCUICAst.PCUICEnvironment.cst_type)).
Proof.
  intros context_at local declared instance translated.
  exists ΓE, (PElimAst.tConst kn u), (subst_instance u declarationE.(cst_type)).
  split; [exact context_at|]. split; [reflexivity|]. split; [exact translated|].
  eapply type_Const; eassumption.
Qed.

(** With the target argument walk in hand, the inductive rule yields
    the translated fully applied head at the recorded sort. *)
Lemma translation_inductive_typing ΣE Γ ΓE ind u args argsE mib idecl s :
  translate_context translate_case translate_fix translate_cofix ΣE Γ = Some ΓE ->
  PElimEnvTyping.All_local_env
    (PElimEnvTyping.lift_typing1 (typing scheme ΣE)) ΓE ->
  PElimLookup.declared_inductive ΣE.1 ind mib idecl ->
  PElimLookup.consistent_instance_ext ΣE mib.(ind_universes) u ->
  subst_instance_sort u idecl.(ind_sort) = s ->
  map_option_out (map (translate_term translate_case translate_fix translate_cofix ΣE) args) =
    Some argsE ->
  PElimEnvTyping.ctx_inst (typing scheme ΣE) ΓE argsE
    (List.rev (ind_telescope mib idecl u)) ->
  translated_typing ΣE Γ (PCUICAst.tInd ind u args) (PCUICAst.tSort s).
Proof.
  intros context_at local declared instance <- arguments walk.
  eexists ΓE, (PElimAst.tInd ind u argsE), _.
  split; [exact context_at|]. split.
  - cbn. now rewrite arguments.
  - split; [reflexivity|]. eapply type_Ind; eassumption.
Qed.

Lemma translation_comparison_refl ΣE Γ t A :
  translated_typing ΣE Γ t A -> translated_comparison ΣE Γ t t A.
Proof.
  intros [ΓE [tE [AE [context_at [term_at [type_at typed]]]]]].
  exists ΓE, tE, tE, AE. repeat split; try assumption.
  now apply PElimCumulativitySpec.conv_Refl.
Qed.

Lemma translation_comparison_sym ΣE Γ t u A :
  translated_comparison ΣE Γ t u A -> translated_comparison ΣE Γ u t A.
Proof.
  intros [ΓE [tE [uE [AE [context_at [left_at [right_at [type_at compared]]]]]]]].
  exists ΓE, uE, tE, AE. repeat split; try assumption.
  now apply PElimCumulativitySpec.conv_Sym.
Qed.

Lemma translation_comparison_trans ΣE Γ ΓE t u v A :
  translate_context translate_case translate_fix translate_cofix ΣE Γ = Some ΓE ->
  PElimEnvTyping.All_local_env
    (PElimEnvTyping.lift_typing1 (typing scheme ΣE)) ΓE ->
  translated_comparison ΣE Γ t u A ->
  translated_comparison ΣE Γ u v A ->
  translated_comparison ΣE Γ t v A.
Proof.
  intros context_at local
    [ΓE' [tE [uE [AE [context_at' [left_at [middle_at [type_at left]]]]]]]]
    [ΓE'' [uE' [vE [AE' [context_at'' [middle_at' [right_at [type_at' right]]]]]]]].
  rewrite context_at in context_at', context_at''.
  rewrite middle_at in middle_at'. rewrite type_at in type_at'.
  inversion context_at'; inversion context_at''; inversion middle_at'; inversion type_at'; subst.
  do 4 eexists. split; [exact context_at|].
  split; [exact left_at|]. split; [exact right_at|]. split; [exact type_at|].
  eapply PElimCumulativitySpec.conv_Trans; eassumption.
Qed.

Lemma translation_type_cumul ΣE Γ t A B s :
  translated_typing ΣE Γ t A ->
  translated_typing ΣE Γ B (PCUICAst.tSort s) ->
  translated_comparison ΣE Γ A B (PCUICAst.tSort s) ->
  translated_typing ΣE Γ t B.
Proof.
  intros [ΓE [tE [AE [context_at [term_at [type_at typed]]]]]]
    [ΓE' [BE [sE [context_at' [result_at [sort_at result_sorted]]]]]]
    [ΓE'' [AE' [BE' [sE' [context_at'' [type_at' [result_at' [sort_at' compared]]]]]]]].
  rewrite context_at in context_at', context_at''.
  inversion context_at'; inversion context_at''; subst.
  rewrite type_at in type_at'. inversion type_at'; subst.
  rewrite result_at in result_at'. inversion result_at'; subst.
  cbn in sort_at, sort_at'. inversion sort_at; inversion sort_at'; subst.
  do 3 eexists. split; [exact context_at|].
  split; [exact term_at|]. split; [exact result_at|].
  eapply type_Conv; eassumption.
Qed.

(** Relevance and the stored sort are copied, while the domain's sorting is
    supplied by the recursive typing argument. *)
Lemma translation_assumption_sorting Σ Γ ΣE ΓE (na : aname) A AE s :
  PCUICAst.PCUICEnvTyping.lift_typing
    PCUICTyping.typing Σ Γ
    (j_vass_s na A s) ->
  PElimTyping.typing scheme ΣE ΓE AE (PElimAst.tSort s) ->
  PElimEnvTyping.lift_typing (PElimTyping.typing scheme) ΣE ΓE
    (j_vass_s na AE s).
Proof.
  intros [_ [q [domain_typing [[recorded relevance]]]]] translated_sorting.
  cbn in recorded. subst q.
  split; [exact tt|]. exists s. split; [exact translated_sorting|].
  constructor. split; [reflexivity|exact relevance].
Qed.

(** Rebuild products from the translated domain and codomain derivations. *)
Lemma translation_product_typing Σ Γ ΣE ΓE na A AE B BE sA sB :
  translate_term translate_case translate_fix translate_cofix ΣE A = Some AE ->
  translate_term translate_case translate_fix translate_cofix ΣE B = Some BE ->
  PCUICAst.PCUICEnvTyping.lift_typing
    PCUICTyping.typing Σ Γ
    (j_vass_s na A sA) ->
  PElimTyping.typing scheme ΣE ΓE AE (PElimAst.tSort sA) ->
  PElimTyping.typing scheme ΣE (PElimEnvironment.vass na sA AE :: ΓE)
    BE (PElimAst.tSort sB) ->
  (translate_term translate_case translate_fix translate_cofix ΣE (PCUICAst.tProd na sA sB A B) =
    Some (PElimAst.tProd na sA sB AE BE)) ×
  PElimTyping.typing scheme ΣE ΓE (PElimAst.tProd na sA sB AE BE)
    (PElimAst.tSort (Sort.sort_of_product sA sB)).
Proof.
  intros domain_translation codomain_translation domain_sorting
    translated_domain_sorting translated_codomain_sorting.
  split.
  - cbn. now rewrite domain_translation, codomain_translation.
  - apply PElimTyping.type_Prod.
    + eapply translation_assumption_sorting with (Σ := Σ) (Γ := Γ) (A := A); eassumption.
    + exact translated_codomain_sorting.
Qed.

(** Lambda reconstruction uses the same translated declaration for the body
    and its annotated codomain. *)
Lemma translation_lambda_typing Σ Γ ΣE ΓE na A AE B BE body bodyE sA sB :
  translate_term translate_case translate_fix translate_cofix ΣE A = Some AE ->
  translate_term translate_case translate_fix translate_cofix ΣE B = Some BE ->
  translate_term translate_case translate_fix translate_cofix ΣE body = Some bodyE ->
  PCUICAst.PCUICEnvTyping.lift_typing
    PCUICTyping.typing Σ Γ
    (j_vass_s na A sA) ->
  PElimTyping.typing scheme ΣE ΓE AE (PElimAst.tSort sA) ->
  PElimTyping.typing scheme ΣE (PElimEnvironment.vass na sA AE :: ΓE)
    BE (PElimAst.tSort sB) ->
  PElimTyping.typing scheme ΣE (PElimEnvironment.vass na sA AE :: ΓE)
    bodyE BE ->
  (translate_term translate_case translate_fix translate_cofix ΣE
    (PCUICAst.tLambda na sA sB A B body) =
    Some (PElimAst.tLambda na sA sB AE BE bodyE)) ×
  PElimTyping.typing scheme ΣE ΓE (PElimAst.tLambda na sA sB AE BE bodyE)
    (PElimAst.tProd na sA sB AE BE).
Proof.
  intros domain_translation codomain_translation body_translation domain_sorting
    translated_domain_sorting translated_codomain_sorting translated_body_typing.
  split.
  - cbn. now rewrite domain_translation, codomain_translation, body_translation.
  - apply PElimTyping.type_Lambda.
    + eapply translation_assumption_sorting with (Σ := Σ) (Γ := Γ) (A := A); eassumption.
    + exact translated_codomain_sorting.
    + exact translated_body_typing.
Qed.

(** Use the translated substitution equation for the application's result type. *)
Lemma translation_application_typing Σ Γ ΣE ΓE na A AE B BE f fE arg argE sA sB :
  translate_term translate_case translate_fix translate_cofix ΣE A = Some AE ->
  translate_term translate_case translate_fix translate_cofix ΣE B = Some BE ->
  translate_term translate_case translate_fix translate_cofix ΣE f = Some fE ->
  translate_term translate_case translate_fix translate_cofix ΣE arg = Some argE ->
  PCUICAst.PCUICEnvTyping.lift_typing
    PCUICTyping.typing Σ Γ
    (j_vass_s na A sA) ->
  PElimTyping.typing scheme ΣE ΓE AE (PElimAst.tSort sA) ->
  PElimTyping.typing scheme ΣE (PElimEnvironment.vass na sA AE :: ΓE)
    BE (PElimAst.tSort sB) ->
  PElimTyping.typing scheme ΣE ΓE fE (PElimAst.tProd na sA sB AE BE) ->
  PElimTyping.typing scheme ΣE ΓE argE AE ->
  translate_term translate_case translate_fix translate_cofix ΣE (PCUICAst.subst [arg] 0 B) =
    Some (PElimAst.subst [argE] 0 BE) ->
  (translate_term translate_case translate_fix translate_cofix ΣE
    (PCUICAst.tApp na sA sB A B f arg) =
    Some (PElimAst.tApp na sA sB AE BE fE argE)) ×
  (translate_term translate_case translate_fix translate_cofix ΣE (PCUICAst.subst [arg] 0 B) =
    Some (PElimAst.subst [argE] 0 BE)) ×
  PElimTyping.typing scheme ΣE ΓE (PElimAst.tApp na sA sB AE BE fE argE)
    (PElimAst.subst [argE] 0 BE).
Proof.
  intros domain_translation codomain_translation function_translation
    argument_translation domain_sorting translated_domain_sorting
    translated_codomain_sorting function_typing argument_typing substituted.
  split.
  - cbn. now rewrite domain_translation, codomain_translation,
      function_translation, argument_translation.
  - split.
    + exact substituted.
    + eapply PElimTyping.type_App.
      * eapply translation_assumption_sorting with (Σ := Σ) (Γ := Γ) (A := A); eassumption.
      * exact translated_codomain_sorting.
      * exact function_typing.
      * exact argument_typing.
Qed.

(** A local definition keeps the stored sort/relevance evidence and uses
    the translated value and type derivations. *)
Lemma translation_definition_sorting Σ Γ ΣE ΓE (na : aname) value ty valueE tyE s :
  PCUICAst.PCUICEnvTyping.lift_typing
    PCUICTyping.typing Σ Γ
    (Judge (Some value) ty (Some s) (Some na.(binder_relevance))) ->
  PElimTyping.typing scheme ΣE ΓE valueE tyE ->
  PElimTyping.typing scheme ΣE ΓE tyE (PElimAst.tSort s) ->
  PElimEnvTyping.lift_typing (PElimTyping.typing scheme) ΣE ΓE
    (Judge (Some valueE) tyE (Some s) (Some na.(binder_relevance))).
Proof.
  intros [_ [q [type_sorting [[recorded relevance]]]]]
    translated_value_typing translated_type_sorting.
  cbn in recorded. subst q.
  split; [exact translated_value_typing|].
  exists s. split; [exact translated_type_sorting|].
  constructor. split; [reflexivity|exact relevance].
Qed.

(** A let is checked by the same source rule after translation. Its displayed
    result is obtained by commuting translation with the one substitution. *)
Lemma translation_let_typing Σ Γ ΣE ΓE na value valueE ty tyE
    body bodyE result resultE s sResult :
  translate_term translate_case translate_fix translate_cofix ΣE value = Some valueE ->
  translate_term translate_case translate_fix translate_cofix ΣE ty = Some tyE ->
  translate_term translate_case translate_fix translate_cofix ΣE body = Some bodyE ->
  translate_term translate_case translate_fix translate_cofix ΣE result = Some resultE ->
  PCUICAst.PCUICEnvTyping.lift_typing
    PCUICTyping.typing Σ Γ
    (Judge (Some value) ty (Some s) (Some na.(binder_relevance))) ->
  PElimTyping.typing scheme ΣE ΓE valueE tyE ->
  PElimTyping.typing scheme ΣE ΓE tyE (PElimAst.tSort s) ->
  PElimTyping.typing scheme ΣE (PElimEnvironment.vdef na s valueE tyE :: ΓE)
    resultE (PElimAst.tSort sResult) ->
  PElimTyping.typing scheme ΣE (PElimEnvironment.vdef na s valueE tyE :: ΓE)
    bodyE resultE ->
  translate_term translate_case translate_fix translate_cofix ΣE (PCUICAst.subst [value] 0 result) =
    Some (PElimAst.subst [valueE] 0 resultE) ->
  (translate_term translate_case translate_fix translate_cofix ΣE
    (PCUICAst.tLetIn na s value ty body result) =
    Some (PElimAst.tLetIn na s valueE tyE bodyE resultE)) ×
  (translate_term translate_case translate_fix translate_cofix ΣE (PCUICAst.subst [value] 0 result) =
    Some (PElimAst.subst [valueE] 0 resultE)) ×
  PElimTyping.typing scheme ΣE ΓE (PElimAst.tLetIn na s valueE tyE bodyE resultE)
    (PElimAst.subst [valueE] 0 resultE).
Proof.
  intros value_translation type_translation body_translation
    result_translation value_sorting translated_value_typing translated_type_sorting
    translated_result_sorting translated_body_typing substituted.
  split.
  - cbn. now rewrite value_translation, type_translation,
      body_translation, result_translation.
  - split.
    + exact substituted.
    + eapply PElimTyping.type_LetIn.
      * eapply translation_definition_sorting with
          (Σ := Σ) (Γ := Γ) (value := value) (ty := ty); eassumption.
      * exact translated_result_sorting.
      * exact translated_body_typing.
Qed.

(** Reconstruct the ordinary beta comparison using translation of the
    displayed substitution, which is also used by application typing. *)
Lemma translation_beta ΣE Γ ΓE na A B body arg AE BE bodyE argE sA sB :
  translate_context translate_case translate_fix translate_cofix ΣE Γ = Some ΓE ->
  translate_term translate_case translate_fix translate_cofix ΣE A = Some AE ->
  translate_term translate_case translate_fix translate_cofix ΣE B = Some BE ->
  translate_term translate_case translate_fix translate_cofix ΣE body = Some bodyE ->
  translate_term translate_case translate_fix translate_cofix ΣE arg = Some argE ->
  translate_term translate_case translate_fix translate_cofix ΣE (PCUICAst.subst [arg] 0 body) =
    Some (PElimAst.subst [argE] 0 bodyE) ->
  translate_term translate_case translate_fix translate_cofix ΣE (PCUICAst.subst [arg] 0 B) =
    Some (PElimAst.subst [argE] 0 BE) ->
  PElimEnvTyping.lift_typing (typing scheme) ΣE ΓE
    (j_vass_s na AE sA) ->
  typing scheme ΣE (vass na sA AE :: ΓE) BE (tSort sB) ->
  typing scheme ΣE (vass na sA AE :: ΓE) bodyE BE ->
  typing scheme ΣE ΓE argE AE ->
  translated_comparison ΣE Γ
    (PCUICAst.tApp na sA sB A B (PCUICAst.tLambda na sA sB A B body) arg)
    (PCUICAst.subst [arg] 0 body) (PCUICAst.subst [arg] 0 B).
Proof.
  intros context_at domain_at codomain_at body_at arg_at reduced_at type_at
    binder sorted body_typed arg_typed.
  exists ΓE, (PElimAst.tApp na sA sB AE BE (PElimAst.tLambda na sA sB AE BE bodyE) argE),
    (PElimAst.subst [argE] 0 bodyE), (PElimAst.subst [argE] 0 BE).
  split; [exact context_at|]. split.
  - cbn. now rewrite domain_at, codomain_at, body_at, arg_at.
  - split; [exact reduced_at|]. split; [exact type_at|].
    eapply PElimCumulativitySpec.conv_beta; try eassumption. now constructor.
Qed.

(** Local let computation translates using the same singleton substitution
    as the let's result type. *)
Lemma translation_zeta ΣE Γ ΓE na A B body value AE BE bodyE valueE sA sB :
  translate_context translate_case translate_fix translate_cofix ΣE Γ = Some ΓE ->
  translate_term translate_case translate_fix translate_cofix ΣE A = Some AE ->
  translate_term translate_case translate_fix translate_cofix ΣE B = Some BE ->
  translate_term translate_case translate_fix translate_cofix ΣE body = Some bodyE ->
  translate_term translate_case translate_fix translate_cofix ΣE value = Some valueE ->
  translate_term translate_case translate_fix translate_cofix ΣE (PCUICAst.subst [value] 0 body) =
    Some (PElimAst.subst [valueE] 0 bodyE) ->
  translate_term translate_case translate_fix translate_cofix ΣE (PCUICAst.subst [value] 0 B) =
    Some (PElimAst.subst [valueE] 0 BE) ->
  PElimEnvTyping.lift_typing (typing scheme) ΣE ΓE
    (Judge (Some valueE) AE (Some sA) (Some na.(binder_relevance))) ->
  typing scheme ΣE (vdef na sA valueE AE :: ΓE)
    BE (tSort sB) ->
  typing scheme ΣE (vdef na sA valueE AE :: ΓE) bodyE BE ->
  translated_comparison ΣE Γ (PCUICAst.tLetIn na sA value A body B)
    (PCUICAst.subst [value] 0 body) (PCUICAst.subst [value] 0 B).
Proof.
  intros context_at domain_at codomain_at body_at value_at reduced_at type_at
    binder sorted body_typed.
  exists ΓE, (PElimAst.tLetIn na sA valueE AE bodyE BE),
    (PElimAst.subst [valueE] 0 bodyE), (PElimAst.subst [valueE] 0 BE).
  split; [exact context_at|]. split.
  - cbn. now rewrite domain_at, codomain_at, body_at, value_at.
  - split; [exact reduced_at|]. split; [exact type_at|].
    eapply PElimCumulativitySpec.conv_zeta; eassumption.
Qed.

(** Fold the induction hypotheses stored in a source local context. This
    reconstructs formation independently of the rule using that context. *)
Lemma translation_local_context Σ ΣE Γ :
  PCUICAst.PCUICEnvTyping.All_local_env
    (PCUICAst.PCUICEnvTyping.lift_typing_conj
      (PCUICTyping.typing Σ)
      (translated_typing ΣE)) Γ ->
  ∑ ΓE,
    (translate_context translate_case translate_fix translate_cofix ΣE Γ = Some ΓE) ×
    PElimEnvTyping.All_local_env
      (PElimEnvTyping.lift_typing1 (typing scheme ΣE)) ΓE.
Proof.
  intros formed. induction formed as
    [|Γ na s A formed [ΓE [context_translation context_formed]] domain
     |Γ na s value A formed [ΓE [context_translation context_formed]] definition].
  - exists []. split; [reflexivity|constructor].
  - destruct domain as [_ [q [[source_sorting translated_domain] [[recorded relevance]]]]].
    cbn in recorded. subst q.
    destruct translated_domain
      as [ΓE' [AE [sortE [context_translation' [type_translation [sort_at type_sorted]]]]]].
    cbn in sort_at. inversion sort_at; subst sortE.
    cbn in type_translation.
    rewrite context_translation in context_translation'.
    inversion context_translation'; subst ΓE'.
    exists (PElimEnvironment.vass na s AE :: ΓE). split.
    + change ((let* ΔE := translate_context translate_case translate_fix translate_cofix ΣE Γ in
        let* declarationE := DeclarationTranslation.translate_decl
          (fun _ => translate_term translate_case translate_fix translate_cofix ΣE) (0 + #|Γ|)
          (PCUICAst.PCUICEnvironment.vass na s A) in
        Some (declarationE :: ΔE)) =
        Some (PElimEnvironment.vass na s AE :: ΓE)).
      rewrite context_translation. unfold DeclarationTranslation.translate_decl.
      cbn.
      now rewrite type_translation.
    + constructor; [exact context_formed|].
      split; [exact tt|]. exists s. split; [exact type_sorted|].
      constructor. split; [reflexivity|exact relevance].
  - destruct definition as [[source_value translated_value]
      [q [[source_sorting translated_domain] [[recorded relevance]]]]].
    cbn in recorded. subst q.
    destruct translated_domain
      as [ΓE' [AE [sortE [context_translation' [type_translation [sort_at type_sorted]]]]]].
    cbn in sort_at. inversion sort_at; subst sortE.
    destruct translated_value as [ΓE'' [valueE [AE'
      [context_translation'' [value_translation [type_translation' value_typed]]]]]].
    cbn in type_translation, value_translation, type_translation'.
    rewrite context_translation in context_translation', context_translation''.
    inversion context_translation'; subst ΓE'.
    inversion context_translation''; subst ΓE''.
    rewrite type_translation in type_translation'. inversion type_translation'; subst AE'.
    exists (PElimEnvironment.vdef na s valueE AE :: ΓE). split.
    + change ((let* ΔE := translate_context translate_case translate_fix translate_cofix ΣE Γ in
        let* declarationE := DeclarationTranslation.translate_decl
          (fun _ => translate_term translate_case translate_fix translate_cofix ΣE) (0 + #|Γ|)
          (PCUICAst.PCUICEnvironment.vdef na s value A) in
        Some (declarationE :: ΔE)) =
        Some (PElimEnvironment.vdef na s valueE AE :: ΓE)).
      rewrite context_translation. unfold DeclarationTranslation.translate_decl.
      cbn.
      now rewrite type_translation, value_translation.
    + constructor; [exact context_formed|].
      split; [exact value_typed|]. exists s. split; [exact type_sorted|].
      constructor. split; [reflexivity|exact relevance].
Qed.

Section TelescopeInstantiation.
Context (ΣE : PElimEnvironment.global_env_ext).
Context (typing_source : PCUICAst.PCUICEnvironment.context -> PCUICAst.term -> PCUICAst.term -> Type)
  (typing_target : PElimEnvironment.context -> PElimAst.term -> PElimAst.term -> Type).
Context (Γ : PCUICAst.PCUICEnvironment.context)
  (ΓE : PElimEnvironment.context).
Hypothesis translate_argument_typing : forall arg ty,
  typing_source Γ arg ty ->
  ∑ argE tyE,
    (translate_term translate_case translate_fix translate_cofix ΣE arg = Some argE) ×
    (translate_term translate_case translate_fix translate_cofix ΣE ty = Some tyE) × typing_target ΓE argE tyE.

Hypothesis translated_telescope_subst : forall value valueE Δ ΔE,
  translate_term translate_case translate_fix translate_cofix ΣE value = Some valueE ->
  translate_context translate_case translate_fix translate_cofix ΣE Δ = Some ΔE ->
  translate_context translate_case translate_fix translate_cofix ΣE
    (PCUICAst.PCUICEnvironment.subst_telescope [value] 0 Δ) =
  Some (PElimEnvironment.subst_telescope [valueE] 0 ΔE).

(** Telescope instantiation transports using only the individual argument
    typing results and the substitution law, independently of a typing rule. *)
Lemma translate_ctx_inst args Δ ΔE :
  PCUICAst.PCUICEnvTyping.ctx_inst typing_source Γ args Δ ->
  translate_context translate_case translate_fix translate_cofix ΣE Δ = Some ΔE ->
  ∑ argsE,
    (map_option_out (map (translate_term translate_case translate_fix translate_cofix ΣE) args) = Some argsE) ×
    PElimEnvTyping.ctx_inst typing_target ΓE argsE ΔE.
Proof.
  intros instantiation. induction instantiation as
    [|na s ty arg inst Δ typed_arg rest IH|na s value ty inst Δ rest IH] in ΔE |- *.
  - cbn [translate_context DeclarationTranslation.translate_context].
    intros h. inversion h; subst ΔE. exists []. split; [reflexivity|constructor].
  - intros h. unfold translate_context in h.
    cbn [DeclarationTranslation.translate_context DeclarationTranslation.translate_decl] in h.
    destruct (DeclarationTranslation.translate_context
      (fun _ => translate_term translate_case translate_fix translate_cofix ΣE) 0 Δ) as [tailE|] eqn:htail;
      [|discriminate].
    unfold DeclarationTranslation.translate_decl in h. cbn in h.
    destruct (translate_term translate_case translate_fix translate_cofix ΣE ty) as [tyE|] eqn:htype;
      [|discriminate].
    cbn in h. inversion h; subst ΔE.
    destruct (translate_argument_typing _ _ typed_arg)
      as [argE [typeE [harg [htypeE typing_argE]]]].
    rewrite htype in htypeE. injection htypeE as <-.
    pose proof (translated_telescope_subst _ _ _ _ harg htail) as translated_tail.
    destruct (IH _ translated_tail) as [instE [translated_inst typed_inst]].
    exists (argE :: instE). split.
    + cbn. now rewrite harg, translated_inst.
    + constructor; assumption.
  - intros h. unfold translate_context in h.
    cbn [DeclarationTranslation.translate_context DeclarationTranslation.translate_decl] in h.
    destruct (DeclarationTranslation.translate_context
      (fun _ => translate_term translate_case translate_fix translate_cofix ΣE) 0 Δ) as [tailE|] eqn:htail;
      [|discriminate].
    unfold DeclarationTranslation.translate_decl in h. cbn in h.
    destruct (translate_term translate_case translate_fix translate_cofix ΣE ty) as [tyE|] eqn:htype;
      [|discriminate].
    destruct (translate_term translate_case translate_fix translate_cofix ΣE value) as [valueE|] eqn:hvalue;
      [|discriminate].
    cbn in h. inversion h; subst ΔE.
    pose proof (translated_telescope_subst _ _ _ _ hvalue htail) as translated_tail.
    destruct (IH _ translated_tail) as [instE [translated_inst typed_inst]].
    exists instE. split; [exact translated_inst|constructor; exact typed_inst].
Qed.
End TelescopeInstantiation.

End LocalPreservation.

Section EnvironmentFormation.
Context {cf : checker_flags} {pc : PCUICAst.PositivityCriterion} {gc : PCUICGuard.GuardChecker}.
Context (pelim_positivity : PElimEnvironmentTyping.PElimGlobalMaps.PositivityCriterion).
Context (scheme : PElimEliminators.induction_hypothesis_scheme).
Context (translate_declaration : PElimEnvironment.global_env_ext -> kername ->
  PCUICAst.PCUICEnvironment.global_decl -> option PElimEnvironment.global_decl).

Local Abbreviation source_judgment :=
  (PCUICAst.PCUICEnvTyping.lift_typing PCUICTyping.typing).
Local Abbreviation target_judgment :=
  (PElimEnvTyping.lift_typing (typing scheme)).
Local Abbreviation target_positivity := pelim_positivity.

(** Assemble a global formation certificate from the certified declaration
    step, using the shared induction over translated prefixes. *)
Lemma translate_formed_declarations univs retro decls :
  (forall kn decl decls decls',
    PCUICAst.PCUICGlobalMaps.on_global_decls source_judgment univs retro ((kn, decl) :: decls) ->
    DeclarationTranslation.translate_global_declarations translate_declaration univs retro decls =
      Some decls' ->
    PElimGlobalMaps.on_global_decls (pc := target_positivity) target_judgment univs retro decls' ->
    ∑ decl', translate_declaration
      (PElimEnvironment.mk_global_env univs decls' retro, DeclarationTranslation.declaration_universes decl)
      kn decl = Some decl' ×
      PElimGlobalMaps.on_global_decls_data (pc := target_positivity)
        target_judgment univs retro decls' kn decl') ->
  PCUICAst.PCUICGlobalMaps.on_global_decls source_judgment univs retro decls ->
  ∑ decls', DeclarationTranslation.translate_global_declarations translate_declaration
      univs retro decls = Some decls' ×
    PElimGlobalMaps.on_global_decls (pc := target_positivity) target_judgment univs retro decls'.
Proof.
  intro head.
  eapply DeclarationLemmas.translate_global_declarations_ind
    with (source_ok := PCUICAst.PCUICGlobalMaps.on_global_decls source_judgment univs retro).
  - constructor.
  - intros kn decl tail formed. inversion formed; assumption.
  - intros kn decl tail tail' formed translated target_formed.
    destruct (head kn decl tail tail' formed translated target_formed) as
      [decl' [found certificate]].
    exists decl'. split; [exact found|].
    now constructor.
Qed.

End EnvironmentFormation.

From Stdlib Require Import ssreflect.

(** All quotient schemas use only constructors common to the two syntaxes. *)
Lemma translate_quot_schema translate_case translate_fix translate_cofix ΣE retro kind :
  match PCUICAst.PCUICEnvironment.quot_schema retro kind with
  | Some ty => translate_term translate_case translate_fix translate_cofix ΣE ty
  | None => None
  end = quot_schema retro kind.
Proof.
  unfold PCUICAst.PCUICEnvironment.quot_schema, quot_schema.
  destruct (Retroknowledge.retro_quot retro), (Retroknowledge.retro_quot_mk retro),
    (Retroknowledge.retro_eq retro); try reflexivity.
  destruct kind; reflexivity.
Qed.

Section Quotient.
Context (Σ : PCUICAst.PCUICEnvironment.global_env_ext) (ΣE : global_env_ext).
Context (same_retro : ΣE.1.(retroknowledge) = Σ.1.(PCUICAst.PCUICEnvironment.retroknowledge)).
Context (constant_tags : forall name constant,
  PCUICAst.PCUICEnvironment.lookup_env Σ.1 name = Some (PCUICAst.PCUICEnvironment.ConstantDecl constant) ->
  ∑ constantE, lookup_env ΣE.1 name = Some (ConstantDecl constantE) ×
    constantE.(cst_quot) = constant.(PCUICAst.PCUICEnvironment.cst_quot)).
Context (no_quot_eq : forall name, PCUICAst.PCUICGlobalMaps.quot_eq_shape Σ.1 name -> False).

(** Copied constant tags preserve quotient name certification. *)
Lemma translate_quot_name_kind name kind :
  PCUICAst.PCUICGlobalMaps.quot_name_kind Σ.1 name kind ->
  PElimGlobalMaps.quot_name_kind ΣE.1 name kind.
Proof.
  unfold PCUICAst.PCUICGlobalMaps.quot_name_kind, PElimGlobalMaps.quot_name_kind.
  destruct name as [kn|]; [|exact (fun h => h)].
  destruct (PCUICAst.PCUICEnvironment.lookup_env Σ.1 kn) as [[constant|mib]|] eqn:found; try contradiction.
  intros tag. destruct (constant_tags kn constant found) as [constantE [lookup same_tag]].
  now rw lookup same_tag.
Qed.

Lemma translate_quot_names_kinds kn kind :
  PCUICAst.PCUICGlobalMaps.quot_names_kinds Σ.1 kn kind ->
  PElimGlobalMaps.quot_names_kinds ΣE.1 kn kind.
Proof.
  unfold PCUICAst.PCUICGlobalMaps.quot_names_kinds, PElimGlobalMaps.quot_names_kinds.
  rw same_retro. destruct kind.
  - exact (fun h => h).
  - intros [name kind]. split; [exact name|now apply translate_quot_name_kind].
  - intros [_ [_ equality]]. exact (False_rect _ (no_quot_eq _ equality)).
  - intros [quot constructor]. split; now apply translate_quot_name_kind.
Qed.

(** Translate quotient formation using copied structural metadata and the
    preserved schema and reference tags. *)
Lemma translate_quot_decl translate_case translate_fix translate_cofix kn constant constantE :
  DeclarationTranslation.translate_constant_body
    (fun _ => translate_term translate_case translate_fix translate_cofix ΣE)
    constant = Some constantE ->
  PCUICAst.PCUICGlobalMaps.on_quot_decl Σ kn constant ->
  PElimGlobalMaps.on_quot_decl ΣE kn constantE.
Proof.
  unfold PCUICAst.PCUICGlobalMaps.on_quot_decl.
  destruct constant.(PCUICAst.PCUICEnvironment.cst_quot) as [kind|] eqn:tag.
  - intros translated [axiom [universes [schema names]]].
    unfold DeclarationTranslation.translate_constant_body in translated.
    rw axiom in translated.
    destruct (translate_term translate_case translate_fix translate_cofix ΣE constant.(PCUICAst.PCUICEnvironment.cst_type))
      as [tyE|] eqn:typed; [|discriminate].
    injection translated as <-. unfold PElimGlobalMaps.on_quot_decl.
    cbn [cst_quot cst_body cst_universes cst_type]. rw tag.
    split; [reflexivity|]. split; [exact universes|]. split.
    + rw same_retro.
      pose proof (translate_quot_schema translate_case translate_fix translate_cofix ΣE
        Σ.1.(PCUICAst.PCUICEnvironment.retroknowledge) kind) as schemaE.
      rw schema typed in schemaE. symmetry. exact schemaE.
    + now apply translate_quot_names_kinds.
  - unfold DeclarationTranslation.translate_constant_body.
    destruct (translate_term translate_case translate_fix translate_cofix ΣE constant.(PCUICAst.PCUICEnvironment.cst_type));
      [|discriminate].
    destruct constant.(PCUICAst.PCUICEnvironment.cst_body) as [body|].
    + cbn. destruct (translate_term translate_case translate_fix translate_cofix ΣE body);
        [|discriminate]. intros h. injection h as <-.
      unfold PElimGlobalMaps.on_quot_decl. cbn. now rw tag.
    + intros h. injection h as <-.
      unfold PElimGlobalMaps.on_quot_decl. cbn. now rw tag.
Qed.

End Quotient.

From MetaRocq.PCUIC Require Import PCUICPrimitive.

Section OrdinaryComparison.
Context {cf : checker_flags}.
Context (scheme : PElimEliminators.induction_hypothesis_scheme).
Context (translate_case : PElimEnvironment.global_env_ext ->
  case_info -> translated_predicate -> PElimAst.term ->
  list (list aname * PElimAst.term) -> option PElimAst.term).
Context (translate_fix translate_cofix : PElimEnvironment.global_env_ext ->
  BasicAst.mfixpoint sort PCUICAst.term -> nat -> option PElimAst.term).
Context (ΣE : PElimEnvironment.global_env_ext).

Local Abbreviation trans := (translate_term translate_case translate_fix translate_cofix ΣE).
Local Abbreviation trans_context := (translate_context translate_case translate_fix translate_cofix ΣE).
Local Abbreviation typed := (PElimTyping.typing scheme).
Local Abbreviation comparison := (PElimCumulativitySpec.convSpec0 scheme typed).
Local Abbreviation witnesses := (translated_typing scheme
  translate_case translate_fix translate_cofix ΣE).
Local Abbreviation comp_witnesses := (translated_comparison scheme
  translate_case translate_fix translate_cofix ΣE).

(** Recover the translated body and type from a successful constant translation. *)
Lemma translate_constant_body_parts constant constantE body :
  DeclarationTranslation.translate_constant_body (fun _ => trans) constant = Some constantE ->
  constant.(PCUICAst.PCUICEnvironment.cst_body) = Some body ->
  ∑ bodyE, constantE.(cst_body) = Some bodyE ×
    trans body = Some bodyE ×
    trans constant.(PCUICAst.PCUICEnvironment.cst_type) = Some constantE.(cst_type).
Proof.
  unfold DeclarationTranslation.translate_constant_body.
  intros translated has_body. rw has_body in translated.
  destruct (trans _) as [typeE|] eqn:type_at; [|discriminate].
  destruct (trans body) as [bodyE|] eqn:body_at; [|discriminate].
  injection translated as <-. exists bodyE. repeat split; reflexivity.
Qed.

(** Delta conversion uses the same declaration correspondence as constant
    typing and commutation of the term translation with universe instantiation. *)
Lemma translation_delta Γ ΓE kn u constant constantE body AE :
  (forall t, trans (PCUICAst.subst_instance_constr u t) =
    option_map (PElimAst.subst_instance_constr u) (trans t)) ->
  trans_context Γ = Some ΓE ->
  PElimLookup.declared_constant ΣE.1 kn constantE ->
  DeclarationTranslation.translate_constant_body (fun _ => trans) constant = Some constantE ->
  constant.(PCUICAst.PCUICEnvironment.cst_body) = Some body ->
  trans (PCUICAst.subst_instance_constr u constant.(PCUICAst.PCUICEnvironment.cst_type)) = Some AE ->
  typed ΣE ΓE (tConst kn u) AE ->
  comp_witnesses Γ (PCUICAst.tConst kn u)
    (PCUICAst.subst_instance_constr u body)
    (PCUICAst.subst_instance_constr u constant.(PCUICAst.PCUICEnvironment.cst_type)).
Proof.
  intros naturality context_at declared translated has_body type_at constant_typed.
  destruct (translate_constant_body_parts _ _ _ translated has_body)
    as [bodyE [stored [body_at declaration_type]]].
  rw naturality declaration_type in type_at. injection type_at as <-.
  exists ΓE, (tConst kn u), (subst_instance u bodyE), (subst_instance u constantE.(cst_type)).
  split; [exact context_at|]. split; [reflexivity|].
  split; [now rw naturality body_at|].
  split; [now rw naturality declaration_type|].
  eapply PElimCumulativitySpec.conv_delta; eassumption.
Qed.

Lemma translated_typing_at_context Γ ΓE t A :
  trans_context Γ = Some ΓE -> witnesses Γ t A ->
  ∑ tE AE, trans t = Some tE × trans A = Some AE × typed ΣE ΓE tE AE.
Proof.
  intros target [Δ [tE [AE [translated [term_at [type_at typing]]]]]].
  rw target in translated. injection translated as <-.
  exists tE, AE. now repeat split.
Qed.

Lemma translated_comparison_at_context Γ ΓE t u A :
  trans_context Γ = Some ΓE -> comp_witnesses Γ t u A ->
  ∑ tE uE AE, trans t = Some tE × trans u = Some uE × trans A = Some AE ×
    comparison ΣE ΓE tE uE AE.
Proof.
  intros target [Δ [tE [uE [AE [translated [left_at [right_at [type_at compared]]]]]]]].
  rw target in translated. injection translated as <-.
  exists tE, uE, AE. now repeat split.
Qed.

Section Primitive.
Context (Σ : PCUICAst.PCUICEnvironment.global_env_ext).
Context (Γ : PCUICAst.PCUICEnvironment.context) (ΓE : PElimEnvironment.context).
Context (sorts : forall s, PCUICAst.PCUICLookup.wf_sort Σ s -> PElimLookup.wf_sort ΣE s).

(** The primitive registration is determined solely by copied retroknowledge. *)
Lemma translation_primitive_registration tag kn :
  ΣE.1.(retroknowledge) = Σ.1.(PCUICAst.PCUICEnvironment.retroknowledge) ->
  PCUICAst.PCUICEnvironment.primitive_constant Σ.1 tag = Some kn ->
  primitive_constant ΣE.1 tag = Some kn.
Proof.
  intros same_retro registered.
  unfold PCUICAst.PCUICEnvironment.primitive_constant, primitive_constant in *.
  destruct tag; cbn in *; now rw same_retro.
Qed.

(** The fixed primitive type schemas use ordinary syntax, so every successful
    translation of a primitive's type declaration retains its invariants. *)
Lemma translation_primitive_invariants tag constant constantE :
  PCUICAst.PCUICEnvironment.primitive_invariants tag constant ->
  DeclarationTranslation.translate_constant_body (fun _ => trans) constant = Some constantE ->
  primitive_invariants tag constantE.
Proof.
  unfold DeclarationTranslation.translate_constant_body.
  destruct tag; cbn [PCUICAst.PCUICEnvironment.primitive_invariants];
    intros [type_shape body_shape universe_shape] translated;
    rw type_shape body_shape in translated;
    cbn [PCUICAst.PCUICEnvironment.tImpl PCUICAst.lift translate_term] in translated;
    inversion translated; subst constantE; constructor; try reflexivity; exact universe_shape.
Qed.

(** Rebuild the primitive payload from translations of its embedded terms. *)
Lemma translate_primitive_payload primitive prim_ty :
  trans_context Γ = Some ΓE ->
  PCUICCumulativitySpec.primitive_typing_hyps
    (fun _ => witnesses) Σ Γ primitive ->
  ∑ primitiveE : PElimAst.prim_val,
    prim_val_tag primitiveE = prim_val_tag primitive ×
    trans (PCUICAst.tPrim primitive) = Some (PElimAst.tPrim primitiveE) ×
    trans (PCUICCumulativitySpec.prim_type primitive prim_ty) =
      Some (PElimCumulativitySpec.prim_type primitiveE prim_ty) ×
    PElimCumulativitySpec.primitive_typing_hyps typed ΣE ΓE primitiveE.
Proof.
  intros context_translation payload.
  destruct payload as [integer|floating|string_value|
    array universe_valid translated_type translated_default values].
  - exists (primInt; primIntModel integer). repeat split; try reflexivity. constructor.
  - exists (primFloat; primFloatModel floating). repeat split; try reflexivity. constructor.
  - exists (primString; primStringModel string_value).
    repeat split; try reflexivity. constructor.
  - destruct (translated_typing_at_context _ _ _ _ context_translation translated_type)
      as [typeP [sortP [type_translation [sort_translation type_sorted]]]].
    cbn [translate_term bind option_monad] in sort_translation. injection sort_translation as <-.
    destruct (translated_typing_at_context _ _ _ _ context_translation translated_default)
      as [defaultP [default_typeP [default_translation
        [default_type_translation default_typed]]]].
    rw type_translation in default_type_translation.
    inversion default_type_translation; subst default_typeP.
    assert (valuesP : ∑ valuesP,
      (map_option_out (map (trans)
        array.(array_value)) = Some valuesP) ×
      All (fun value => typed ΣE ΓE value typeP) valuesP).
    { induction values as [|value remaining translated_value rest
        [remainingP [remaining_translation remaining_typed]]].
      - exists []. split; [reflexivity|constructor].
      - destruct (translated_typing_at_context _ _ _ _
          context_translation translated_value)
          as [valueP [value_typeP [value_translation [value_type_translation value_typed]]]].
        rw type_translation in value_type_translation.
        inversion value_type_translation; subst value_typeP.
        exists (valueP :: remainingP). split.
        + cbn. now rw value_translation remaining_translation.
        + constructor; assumption. }
    destruct valuesP as [valuesP [values_translation values_typed]].
    exists (primArray; primArrayModel
      {| array_universe := array.(array_universe); array_type := typeP;
         array_default := defaultP; array_value := valuesP |}).
    split; [reflexivity|]. split.
    + cbn. now rw values_translation default_translation type_translation.
    + split.
      * rw PElimCumulativitySpec.prim_type_equation_4
          PCUICCumulativitySpec.prim_type_equation_4.
        cbn [translate_term bind option_monad]. now rw type_translation.
      * constructor.
        -- change (PElimLookup.wf_sort ΣE (sType array.(array_universe))).
           now apply sorts.
        -- exact type_sorted.
        -- exact default_typed.
        -- exact values_typed.
Qed.

(** Compare all embedded array terms using the same local comparison theorem. *)
Lemma translate_cumul_prims primitive primitive' :
  trans_context Γ = Some ΓE ->
  (forall u u', compare_universe (PCUICAst.PCUICLookup.global_ext_constraints Σ) Conv u u' ->
    compare_universe (PElimLookup.global_ext_constraints ΣE) Conv u u') ->
  PCUICCumulativitySpec.conv_prims (fun Δ => comp_witnesses Δ)
    (compare_universe (PCUICAst.PCUICLookup.global_ext_constraints Σ) Conv)
    Γ primitive primitive' ->
  ∑ primitiveE primitiveE',
    trans (PCUICAst.tPrim primitive) = Some (PElimAst.tPrim primitiveE) ×
    trans (PCUICAst.tPrim primitive') = Some (PElimAst.tPrim primitiveE') ×
    PElimCumulativitySpec.conv_prims (fun Δ => comparison ΣE Δ)
      (compare_universe (PElimLookup.global_ext_constraints ΣE) Conv)
      ΓE primitiveE primitiveE'.
Proof.
  intros context_at universes_transfer source_comparison. destruct source_comparison as
    [integer|float|string|array array' universes compared_type compared_default compared_values].
  1-3: eexists _, _; split; [reflexivity|]; split; [reflexivity|constructor].
  destruct (translated_comparison_at_context _ _ _ _ _ context_at compared_type)
    as [typeP [typeP' [sortP [translated_type [translated_type' [translated_sort type_comparison]]]]]].
  cbn [translate_term bind option_monad] in translated_sort. injection translated_sort as <-.
  destruct (translated_comparison_at_context _ _ _ _ _ context_at compared_default)
    as [defaultP [defaultP' [default_typeP
      [translated_default [translated_default' [translated_default_type default_comparison]]]]]].
  rw translated_type in translated_default_type. injection translated_default_type as <-.
  assert (values_translation : ∑ valuesP valuesP',
    (map_option_out (map (trans) array.(array_value)) = Some valuesP) ×
    (map_option_out (map (trans) array'.(array_value)) = Some valuesP') ×
    All2 (fun valueP valueP' => comparison ΣE ΓE valueP valueP' typeP) valuesP valuesP').
  { induction compared_values as [|value value' values values' compared_value tail ih].
    - exists [], []. split; [reflexivity|]. split; [reflexivity|constructor].
    - destruct (translated_comparison_at_context _ _ _ _ _ context_at compared_value)
        as [valueP [valueP' [value_typeP
          [translated_value [translated_value' [translated_value_type value_comparison]]]]]].
      rw translated_type in translated_value_type. injection translated_value_type as <-.
      destruct ih as [valuesP [valuesP' [translated_values [translated_values' values_comparison]]]].
      exists (valueP :: valuesP), (valueP' :: valuesP'). split.
      + cbn. now rw translated_value translated_values.
      + split; [cbn; now rw translated_value' translated_values'|constructor; assumption]. }
  destruct values_translation as [valuesP [valuesP'
    [translated_values [translated_values' values_comparison]]]].
  exists (primArray; primArrayModel
    {| array_universe := array.(array_universe); array_type := typeP;
       array_default := defaultP; array_value := valuesP |}),
    (primArray; primArrayModel
    {| array_universe := array'.(array_universe); array_type := typeP';
       array_default := defaultP'; array_value := valuesP' |}).
  split.
  - cbn. now rw translated_type translated_default translated_values.
  - split.
    + cbn. now rw translated_type' translated_default' translated_values'.
    + constructor; try assumption. now apply universes_transfer.
Qed.

(** Type a translated primitive after transporting its declaration certificate. *)
Lemma translation_primitive_typing primitive prim_ty declE :
  trans_context Γ = Some ΓE ->
  PElimEnvTyping.All_local_env (PElimEnvTyping.lift_typing1 (typed ΣE)) ΓE ->
  primitive_constant ΣE.1 (prim_val_tag primitive) = Some prim_ty ->
  PElimLookup.declared_constant ΣE.1 prim_ty declE ->
  primitive_invariants (prim_val_tag primitive) declE ->
  PCUICCumulativitySpec.primitive_typing_hyps (fun _ => witnesses) Σ Γ primitive ->
  witnesses Γ (PCUICAst.tPrim primitive) (PCUICCumulativitySpec.prim_type primitive prim_ty).
Proof.
  intros context_at target_local registered declared invariants payload.
  destruct (translate_primitive_payload _ prim_ty context_at payload)
    as [primitiveE [tag [translated [translated_type payloadE]]]].
  exists ΓE, (PElimAst.tPrim primitiveE), (PElimCumulativitySpec.prim_type primitiveE prim_ty).
  repeat split; try assumption.
  eapply PElimTyping.type_Prim; try eassumption; now rw tag.
Qed.

(** Primitive comparison combines typing of both payloads with comparison of
    their translated components. *)
Lemma translation_primitive_comparison primitive primitive' prim_ty declE :
  trans_context Γ = Some ΓE ->
  PElimEnvTyping.All_local_env (PElimEnvTyping.lift_typing1 (typed ΣE)) ΓE ->
  primitive_constant ΣE.1 (prim_val_tag primitive) = Some prim_ty ->
  PElimLookup.declared_constant ΣE.1 prim_ty declE ->
  primitive_invariants (prim_val_tag primitive) declE ->
  (forall u u', compare_universe (PCUICAst.PCUICLookup.global_ext_constraints Σ) Conv u u' ->
    compare_universe (PElimLookup.global_ext_constraints ΣE) Conv u u') ->
  PCUICCumulativitySpec.primitive_typing_hyps (fun _ => witnesses) Σ Γ primitive ->
  PCUICCumulativitySpec.primitive_typing_hyps (fun _ => witnesses) Σ Γ primitive' ->
  PCUICCumulativitySpec.conv_prims (fun Δ => comp_witnesses Δ)
    (compare_universe (PCUICAst.PCUICLookup.global_ext_constraints Σ) Conv)
    Γ primitive primitive' ->
  comp_witnesses Γ (PCUICAst.tPrim primitive) (PCUICAst.tPrim primitive')
    (PCUICCumulativitySpec.prim_type primitive prim_ty).
Proof.
  intros context_at target_local registered declared invariants universe_at payload payload' compared.
  destruct (translate_primitive_payload _ prim_ty context_at payload)
    as [primitiveE [tag [translated [translated_type payloadE]]]].
  destruct (translate_primitive_payload _ prim_ty context_at payload')
    as [primitiveE' [tag' [translated' [_ payloadE']]]].
  destruct (translate_cumul_prims _ _ context_at universe_at compared)
    as [leftE [rightE [left_translation [right_translation comparedE]]]].
  rw translated in left_translation. injection left_translation as <-.
  rw translated' in right_translation. injection right_translation as <-.
  exists ΓE, (PElimAst.tPrim primitiveE), (PElimAst.tPrim primitiveE'),
    (PElimCumulativitySpec.prim_type primitiveE prim_ty).
  repeat split; try assumption.
  eapply PElimCumulativitySpec.conv_Prim; try eassumption; now rw tag.
Qed.

End Primitive.
End OrdinaryComparison.

Section LookupComparison.
Context {cf : checker_flags}.
Context (scheme : PElimEliminators.induction_hypothesis_scheme).
Context (translate_case : PElimEnvironment.global_env_ext ->
  case_info -> translated_predicate -> PElimAst.term ->
  list (list aname * PElimAst.term) -> option PElimAst.term).
Context (translate_fix translate_cofix : PElimEnvironment.global_env_ext ->
  BasicAst.mfixpoint sort PCUICAst.term -> nat -> option PElimAst.term).
Context (ΣE : PElimEnvironment.global_env_ext).

Local Abbreviation trans := (translate_term translate_case translate_fix translate_cofix ΣE).
Local Abbreviation trans_context := (translate_context translate_case translate_fix translate_cofix ΣE).
Local Abbreviation typed := (PElimTyping.typing scheme).
Local Abbreviation comp_witnesses := (translated_comparison scheme
  translate_case translate_fix translate_cofix ΣE).

(** Local unfolding follows the same translated declaration as variable typing. *)
Lemma translation_rel_conversion Γ ΓE n declaration body :
  trans_context Γ = Some ΓE ->
  PElimEnvTyping.All_local_env (PElimEnvTyping.lift_typing1 (typed ΣE)) ΓE ->
  nth_error Γ n = Some declaration ->
  declaration.(decl_body) = Some body ->
  (forall t tE, trans t = Some tE ->
    trans (PCUICAst.lift (S n) 0 t) = Some (PElimAst.lift (S n) 0 tE)) ->
  comp_witnesses Γ (PCUICAst.tRel n) (PCUICAst.lift (S n) 0 body)
    (PCUICAst.lift (S n) 0 declaration.(decl_type)).
Proof.
  intros context_at local selected has_body lift_at.
  destruct (DeclarationLemmas.translate_context_nth_error _ 0 _ _ _ _
    context_at selected) as [declarationE [selectedE translated]].
  unfold DeclarationLemmas.Translation.translate_decl in translated.
  cbn beta in translated. rw has_body in translated.
  destruct (trans declaration.(decl_type)) as [typeE|] eqn:type_at; [|discriminate].
  destruct (trans body) as [bodyE|] eqn:body_at; [|discriminate].
  injection translated as <-.
  exists ΓE, (PElimAst.tRel n), (PElimAst.lift (S n) 0 bodyE), (PElimAst.lift (S n) 0 typeE).
  split; [exact context_at|]. split; [reflexivity|].
  split; [now apply lift_at|]. split; [now apply lift_at|].
  eapply PElimCumulativitySpec.conv_rel with
    (decl := PElimEnvironment.vdef (decl_name declaration) (decl_sort declaration) bodyE typeE);
    try eassumption. reflexivity.
Qed.

(** The reverse constant rule uses the instantiated target type and the
    comparison of the two instances in the target universe constraints. *)
Lemma translation_constant_comparison Γ ΓE kn u u' constant constantE :
  trans_context Γ = Some ΓE ->
  PElimEnvTyping.All_local_env (PElimEnvTyping.lift_typing1 (typed ΣE)) ΓE ->
  PElimLookup.declared_constant ΣE.1 kn constantE ->
  PElimLookup.consistent_instance_ext ΣE constantE.(cst_universes) u ->
  PElimLookup.consistent_instance_ext ΣE constantE.(cst_universes) u' ->
  PElimCumulativitySpec.cmp_universe_instance
    (compare_universe (PElimLookup.global_ext_constraints ΣE) Conv) u u' ->
  trans (subst_instance u constant.(PCUICAst.PCUICEnvironment.cst_type)) =
    Some (subst_instance u constantE.(cst_type)) ->
  comp_witnesses Γ (PCUICAst.tConst kn u) (PCUICAst.tConst kn u')
    (subst_instance u constant.(PCUICAst.PCUICEnvironment.cst_type)).
Proof.
  intros context_at local declared left_instance right_instance compared type_at.
  exists ΓE, (tConst kn u), (tConst kn u'), (subst_instance u constantE.(cst_type)).
  split; [exact context_at|]. split; [reflexivity|].
  split; [reflexivity|]. split; [exact type_at|].
  eapply PElimCumulativitySpec.conv_Const; eassumption.
Qed.

Context (admit_inductive : PCUICAst.PCUICEnvironment.mutual_inductive_body -> bool).
Context (translate_inductive_metadata : PElimEnvironment.mutual_inductive_body ->
  PElimEnvironment.mutual_inductive_body).

(** Replay of a constant declaration exposes the corresponding declaration,
    its translated type, and the non-term metadata needed for typing. *)
Lemma translated_constant_lookup_inv kn constant declE :
  lookup_env ΣE.1 kn = Some declE ->
  translate_global_decl translate_case translate_fix translate_cofix admit_inductive
    translate_inductive_metadata ΣE kn (PCUICAst.PCUICEnvironment.ConstantDecl constant) = Some declE ->
  ∑ constantE, declE = ConstantDecl constantE × PElimLookup.declared_constant ΣE.1 kn constantE ×
    DeclarationTranslation.translate_constant_body (fun _ => trans) constant = Some constantE ×
    trans constant.(PCUICAst.PCUICEnvironment.cst_type) = Some constantE.(cst_type) ×
    constantE.(cst_universes) = constant.(PCUICAst.PCUICEnvironment.cst_universes) ×
    constantE.(cst_relevance) = constant.(PCUICAst.PCUICEnvironment.cst_relevance) ×
    constantE.(cst_quot) = constant.(PCUICAst.PCUICEnvironment.cst_quot).
Proof.
  intros found replay.
  cbn [translate_global_decl DeclarationTranslation.translate_global_decl] in replay.
  destruct (DeclarationTranslation.translate_constant_body (fun _ => trans) constant)
    as [constantE|] eqn:translated; [|discriminate].
  injection replay as <-. exists constantE. split; [reflexivity|].
  split; [apply lookup_global_Some_if_In; exact found|]. split; [reflexivity|].
  unfold DeclarationTranslation.translate_constant_body in translated.
  destruct (trans constant.(PCUICAst.PCUICEnvironment.cst_type)) as [typeE|] eqn:type_at;
    [|discriminate].
  destruct constant.(PCUICAst.PCUICEnvironment.cst_body) as [body|].
  - cbn in translated. destruct (trans body); [|discriminate].
    injection translated as <-. now repeat split.
  - injection translated as <-. now repeat split.
Qed.

End LookupComparison.

Section InductiveComparison.
Context {cf : checker_flags}.
Context (scheme : PElimEliminators.induction_hypothesis_scheme).
Context (translate_case : PElimEnvironment.global_env_ext ->
  case_info -> translated_predicate -> PElimAst.term ->
  list (list aname * PElimAst.term) -> option PElimAst.term).
Context (translate_fix translate_cofix : PElimEnvironment.global_env_ext ->
  BasicAst.mfixpoint sort PCUICAst.term -> nat -> option PElimAst.term).
Context (ΣE : PElimEnvironment.global_env_ext).

Local Abbreviation trans := (translate_term translate_case translate_fix translate_cofix ΣE).
Local Abbreviation trans_context := (translate_context translate_case translate_fix translate_cofix ΣE).
Local Abbreviation typed := (PElimTyping.typing scheme).
Local Abbreviation comparison := (PElimCumulativitySpec.convSpec0 scheme typed).
Local Abbreviation comp_witnesses := (translated_comparison scheme
  translate_case translate_fix translate_cofix ΣE).
Section Arguments.
Context (comparison_source : PCUICAst.PCUICEnvironment.context ->
  PCUICAst.term -> PCUICAst.term -> PCUICAst.term -> Type).
Context (comparison_target : context -> term -> term -> term -> Type).
Context (Γ : PCUICAst.PCUICEnvironment.context) (ΓE : context).
Context (argument_comparison : forall left right ty,
  comparison_source Γ left right ty ->
  ∑ leftE rightE tyE, trans left = Some leftE × trans right = Some rightE ×
    trans ty = Some tyE × comparison_target ΓE leftE rightE tyE).
Context (telescope_substitution : forall value valueE Δ ΔE,
  trans value = Some valueE -> trans_context Δ = Some ΔE ->
  trans_context (PCUICAst.PCUICEnvironment.subst_telescope [value] 0 Δ) =
  Some (subst_telescope [valueE] 0 ΔE)).

(** The two-sided argument walk translates by following the same telescope
    and substituting the translated left argument at every step. *)
Lemma translate_cumul_ctx_inst args args' Δ ΔE :
  PCUICCumulativitySpec.conv_ctx_inst comparison_source Γ args args' Δ ->
  trans_context Δ = Some ΔE ->
  ∑ argsE argsE',
    map_option_out (map trans args) = Some argsE ×
    map_option_out (map trans args') = Some argsE' ×
    PElimCumulativitySpec.conv_ctx_inst comparison_target ΓE argsE argsE' ΔE.
Proof.
  intros instantiated.
  induction instantiated as
    [|na s ty left right args args' Δ compared tail ih|na s value ty args args' Δ tail ih] in ΔE |- *.
  - intros h. change (Some [] = Some ΔE) in h. injection h as <-.
    exists [], []. repeat split. constructor.
  - unfold translate_context. cbn [DeclarationTranslation.translate_context].
    destruct (DeclarationTranslation.translate_context (fun _ => trans) 0 Δ)
      as [tailE|] eqn:tail_at; [|discriminate].
    unfold DeclarationTranslation.translate_decl. cbn.
    destruct (trans ty) as [tyE|] eqn:type_at; [|discriminate].
    intros h. injection h as <-.
    destruct (argument_comparison _ _ _ compared)
      as [leftE [rightE [typeE [left_at [right_at [typeE_at comparedE]]]]]].
    rw type_at in typeE_at. injection typeE_at as <-.
    destruct (ih _ (telescope_substitution _ _ _ _ left_at tail_at))
      as [argsE [argsE' [args_at [args_at' compared_tail]]]].
    exists (leftE :: argsE), (rightE :: argsE'). split.
    + cbn. now rw left_at args_at.
    + split.
      * cbn. now rw right_at args_at'.
      * constructor; assumption.
  - unfold translate_context. cbn [DeclarationTranslation.translate_context].
    destruct (DeclarationTranslation.translate_context (fun _ => trans) 0 Δ)
      as [tailE|] eqn:tail_at; [|discriminate].
    unfold DeclarationTranslation.translate_decl. cbn.
    destruct (trans ty) as [tyE|] eqn:type_at; [|discriminate].
    destruct (trans value) as [valueE|] eqn:value_at; [|discriminate].
    intros h. injection h as <-.
    destruct (ih _ (telescope_substitution _ _ _ _ value_at tail_at))
      as [argsE [argsE' [args_at [args_at' compared_tail]]]].
    exists argsE, argsE'. split; [exact args_at|].
    split; [exact args_at'|]. now constructor.
Qed.
End Arguments.

(** An inductive comparison is reconstructed from its translated declaration
    certificate and the translated two-sided walk along its arguments. *)
Lemma translation_inductive_comparison Γ ΓE ind u u' args args' argsE argsE' mib idecl s :
  trans_context Γ = Some ΓE ->
  PElimEnvTyping.All_local_env (PElimEnvTyping.lift_typing1 (typed ΣE)) ΓE ->
  PElimLookup.declared_inductive ΣE.1 ind mib idecl ->
  PElimLookup.consistent_instance_ext ΣE mib.(ind_universes) u ->
  PElimLookup.consistent_instance_ext ΣE mib.(ind_universes) u' ->
  PElimCumulativitySpec.cmp_universe_instance
    (compare_universe (PElimLookup.global_ext_constraints ΣE) Conv) u u' ->
  map_option_out (map trans args) = Some argsE ->
  map_option_out (map trans args') = Some argsE' ->
  PElimCumulativitySpec.conv_ctx_inst (fun Δ => comparison ΣE Δ)
    ΓE argsE argsE' (List.rev (ind_telescope mib idecl u)) ->
  subst_instance_sort u idecl.(ind_sort) = s ->
  comp_witnesses Γ (PCUICAst.tInd ind u args) (PCUICAst.tInd ind u' args')
    (PCUICAst.tSort s).
Proof.
  intros context_at local declared left_instance right_instance universes left_at right_at compared <-.
  exists ΓE, (tInd ind u argsE), (tInd ind u' argsE'), (tSort (subst_instance_sort u idecl.(ind_sort))).
  split; [exact context_at|].
  split; [cbn [translate_term bind option_monad]; now rw left_at|].
  split; [cbn [translate_term bind option_monad]; now rw right_at|]. split; [reflexivity|].
  eapply PElimCumulativitySpec.conv_Ind; eassumption.
Qed.

End InductiveComparison.
Section CongruenceComparison.

Context {cf : checker_flags} {gc : PCUICGuard.GuardChecker}.
Context (scheme : PElimEliminators.induction_hypothesis_scheme).
Context (translate_case : PElimEnvironment.global_env_ext ->
  case_info -> translated_predicate -> PElimAst.term ->
  list (list aname * PElimAst.term) -> option PElimAst.term).
Context (translate_fix translate_cofix : PElimEnvironment.global_env_ext ->
  BasicAst.mfixpoint sort PCUICAst.term -> nat -> option PElimAst.term).
Context (Σ : PCUICAst.PCUICEnvironment.global_env_ext) (ΣE : global_env_ext).
Local Abbreviation trans := (translate_term translate_case translate_fix translate_cofix ΣE).
Local Abbreviation trans_context := (translate_context translate_case translate_fix translate_cofix ΣE).
Local Abbreviation typing_witness := (translated_typing scheme
  translate_case translate_fix translate_cofix ΣE).
Local Abbreviation comp_witness := (translated_comparison scheme
  translate_case translate_fix translate_cofix ΣE).

Lemma translation_comparison_cumul Γ t u A B s :
  comp_witness Γ t u A ->
  typing_witness Γ B (PCUICAst.tSort s) ->
  comp_witness Γ A B (PCUICAst.tSort s) ->
  comp_witness Γ t u B.
Proof.
  intros [ΓE [tE [uE [AE [context_at [left_at [right_at [type_at compared]]]]]]]]
    [ΓE' [BE [sortE [context_at' [result_at [sort_at result_sorted]]]]]]
    [ΓE'' [AE' [BE' [sortE' [context_at'' [type_at' [result_at' [sort_at' compared_types]]]]]]]].
  rw context_at in context_at' context_at''.
  rw type_at in type_at'. rw result_at in result_at'.
  cbn in sort_at, sort_at'.
  injection context_at' as <-. injection context_at'' as <-.
  injection type_at' as <-. injection result_at' as <-.
  injection sort_at as <-. injection sort_at' as <-.
  exists ΓE, tE, uE, BE. repeat split; try assumption.
  eapply PElimCumulativitySpec.conv_Conv; eassumption.
Qed.

Lemma translation_comparison_assumption Γ na A s :
  PCUICAst.PCUICEnvTyping.lift_typing PCUICTyping.typing Σ Γ (j_vass_s na A s) ->
  typing_witness Γ A (PCUICAst.tSort s) ->
  ∑ ΓE AE,
    trans_context Γ = Some ΓE × trans A = Some AE ×
    trans_context (PCUICAst.PCUICEnvironment.vass na s A :: Γ) =
      Some (vass na s AE :: ΓE) ×
    PElimEnvTyping.lift_typing (PElimTyping.typing scheme)
      ΣE ΓE (j_vass_s na AE s).
Proof.
  intros binder [ΓE [AE [sortE [context_at [type_at [sort_at sorted]]]]]].
  cbn in sort_at. injection sort_at as <-.
  exists ΓE, AE. split; [exact context_at|]. split; [exact type_at|]. split.
  - change ((let* ΔE := trans_context Γ in
      let* declarationE := DeclarationTranslation.translate_decl
        (fun _ => trans) (0 + #|Γ|) (PCUICAst.PCUICEnvironment.vass na s A) in
      Some (declarationE :: ΔE)) = Some (vass na s AE :: ΓE)).
    rw context_at. unfold DeclarationTranslation.translate_decl. cbn. now rw type_at.
  - eapply translation_assumption_sorting with (Σ := Σ) (Γ := Γ) (A := A); eassumption.
Qed.

Lemma translation_product_comparison Γ na na' A A' B B' sA sA' sB sB' :
  eq_binder_annot na na' ->
  compare_sort (PElimLookup.global_ext_constraints ΣE) Conv sA sA' ->
  PElimLookup.wf_sort ΣE sA' ->
  compare_sort (PElimLookup.global_ext_constraints ΣE) Conv sB sB' ->
  PElimLookup.wf_sort ΣE sB' ->
  PCUICAst.PCUICEnvTyping.lift_typing PCUICTyping.typing Σ Γ (j_vass_s na A sA) ->
  typing_witness Γ A (PCUICAst.tSort sA) ->
  comp_witness Γ A A' (PCUICAst.tSort sA) ->
  comp_witness (PCUICAst.PCUICEnvironment.vass na sA A :: Γ) B B' (PCUICAst.tSort sB) ->
  comp_witness Γ (PCUICAst.tProd na sA sB A B)
    (PCUICAst.tProd na' sA' sB' A' B') (PCUICAst.tSort (Sort.sort_of_product sA sB)).
Proof.
  intros names sortsA validA sortsB validB binder typed domains codomains.
  destruct (translation_comparison_assumption _ _ _ _ binder typed)
    as [ΓE [AE [context_at [domain_at [extended_at binderE]]]]].
  destruct (translated_comparison_at_context _ _ _ _ _ _ _ _ _ _ context_at domains)
    as [AE0 [AE' [sE [domain_at0 [domain_at' [sort_at domainsE]]]]]].
  destruct (translated_comparison_at_context _ _ _ _ _ _ _ _ _ _ extended_at codomains)
    as [BE [BE' [sE' [codomain_at [codomain_at' [sort_at' codomainsE]]]]]].
  rw domain_at in domain_at0. injection domain_at0 as <-.
  cbn in sort_at, sort_at'. injection sort_at as <-. injection sort_at' as <-.
  exists ΓE, (tProd na sA sB AE BE), (tProd na' sA' sB' AE' BE'),
    (tSort (Sort.sort_of_product sA sB)).
  repeat split; try assumption; try reflexivity.
  - cbn. now rw domain_at codomain_at.
  - cbn. now rw domain_at' codomain_at'.
  - eapply PElimCumulativitySpec.conv_Prod; eassumption.
Qed.

Lemma translation_lambda_comparison Γ na na' A A' B B' sA sA' sB sB' t t' :
  eq_binder_annot na na' ->
  compare_sort (PElimLookup.global_ext_constraints ΣE) Conv sA sA' ->
  PElimLookup.wf_sort ΣE sA' ->
  compare_sort (PElimLookup.global_ext_constraints ΣE) Conv sB sB' ->
  PElimLookup.wf_sort ΣE sB' ->
  PCUICAst.PCUICEnvTyping.lift_typing PCUICTyping.typing Σ Γ (j_vass_s na A sA) ->
  typing_witness Γ A (PCUICAst.tSort sA) ->
  comp_witness Γ A A' (PCUICAst.tSort sA) ->
  comp_witness (PCUICAst.PCUICEnvironment.vass na sA A :: Γ) B B' (PCUICAst.tSort sB) ->
  comp_witness (PCUICAst.PCUICEnvironment.vass na sA A :: Γ) t t' B ->
  comp_witness Γ (PCUICAst.tLambda na sA sB A B t)
    (PCUICAst.tLambda na' sA' sB' A' B' t') (PCUICAst.tProd na sA sB A B).
Proof.
  intros names sortsA validA sortsB validB binder typed domains codomains bodies.
  destruct (translation_comparison_assumption _ _ _ _ binder typed)
    as [ΓE [AE [context_at [domain_at [extended_at binderE]]]]].
  destruct (translated_comparison_at_context _ _ _ _ _ _ _ _ _ _ context_at domains)
    as [AE0 [AE' [sE [domain_at0 [domain_at' [sort_at domainsE]]]]]].
  destruct (translated_comparison_at_context _ _ _ _ _ _ _ _ _ _ extended_at codomains)
    as [BE [BE' [sE' [codomain_at [codomain_at' [sort_at' codomainsE]]]]]].
  destruct (translated_comparison_at_context _ _ _ _ _ _ _ _ _ _ extended_at bodies)
    as [tE [tE' [BE0 [body_at [body_at' [codomain_at0 bodiesE]]]]]].
  rw domain_at in domain_at0. injection domain_at0 as <-.
  rw codomain_at in codomain_at0. injection codomain_at0 as <-.
  cbn in sort_at, sort_at'. injection sort_at as <-. injection sort_at' as <-.
  exists ΓE, (tLambda na sA sB AE BE tE), (tLambda na' sA' sB' AE' BE' tE'),
    (tProd na sA sB AE BE).
  repeat split; try assumption.
  - cbn. now rw domain_at codomain_at body_at.
  - cbn. now rw domain_at' codomain_at' body_at'.
  - cbn. now rw domain_at codomain_at.
  - eapply PElimCumulativitySpec.conv_Lambda; eassumption.
Qed.

Lemma translation_application_comparison Γ na na' A A' B B' sA sA' sB sB' t t' u u' :
  eq_binder_annot na na' ->
  compare_sort (PElimLookup.global_ext_constraints ΣE) Conv sA sA' ->
  PElimLookup.wf_sort ΣE sA' ->
  compare_sort (PElimLookup.global_ext_constraints ΣE) Conv sB sB' ->
  PElimLookup.wf_sort ΣE sB' ->
  PCUICAst.PCUICEnvTyping.lift_typing PCUICTyping.typing Σ Γ (j_vass_s na A sA) ->
  typing_witness Γ A (PCUICAst.tSort sA) ->
  comp_witness Γ A A' (PCUICAst.tSort sA) ->
  comp_witness (PCUICAst.PCUICEnvironment.vass na sA A :: Γ) B B' (PCUICAst.tSort sB) ->
  comp_witness Γ t t' (PCUICAst.tProd na sA sB A B) ->
  comp_witness Γ u u' A ->
  (forall uE BE, trans u = Some uE -> trans B = Some BE ->
    trans (PCUICAst.subst [u] 0 B) = Some (subst [uE] 0 BE)) ->
  comp_witness Γ (PCUICAst.tApp na sA sB A B t u)
    (PCUICAst.tApp na' sA' sB' A' B' t' u') (PCUICAst.subst [u] 0 B).
Proof.
  intros names sortsA validA sortsB validB binder typed domains codomains functions args substituted.
  destruct (translation_comparison_assumption _ _ _ _ binder typed)
    as [ΓE [AE [context_at [domain_at [extended_at binderE]]]]].
  destruct (translated_comparison_at_context _ _ _ _ _ _ _ _ _ _ context_at domains)
    as [AE0 [AE' [sE [domain_at0 [domain_at' [sort_at domainsE]]]]]].
  destruct (translated_comparison_at_context _ _ _ _ _ _ _ _ _ _ extended_at codomains)
    as [BE [BE' [sE' [codomain_at [codomain_at' [sort_at' codomainsE]]]]]].
  destruct (translated_comparison_at_context _ _ _ _ _ _ _ _ _ _ context_at functions)
    as [tE [tE' [prodE [function_at [function_at' [prod_at functionsE]]]]]].
  destruct (translated_comparison_at_context _ _ _ _ _ _ _ _ _ _ context_at args)
    as [uE [uE' [AE1 [arg_at [arg_at' [domain_at1 argsE]]]]]].
  rw domain_at in domain_at0 domain_at1. injection domain_at0 as <-. injection domain_at1 as <-.
  cbn in sort_at, sort_at', prod_at. injection sort_at as <-. injection sort_at' as <-.
  rw domain_at codomain_at in prod_at. injection prod_at as <-.
  exists ΓE, (tApp na sA sB AE BE tE uE), (tApp na' sA' sB' AE' BE' tE' uE'),
    (subst [uE] 0 BE).
  repeat split; try assumption.
  - cbn. now rw domain_at codomain_at function_at arg_at.
  - cbn. now rw domain_at' codomain_at' function_at' arg_at'.
  - now apply substituted.
  - eapply PElimCumulativitySpec.conv_App; eassumption.
Qed.

Lemma translation_let_comparison Γ na na' value value' A A' B B' s s' sB t t' :
  eq_binder_annot na na' ->
  compare_sort (PElimLookup.global_ext_constraints ΣE) Conv s s' ->
  PElimLookup.wf_sort ΣE s' ->
  PCUICAst.PCUICEnvTyping.lift_typing PCUICTyping.typing Σ Γ
    (Judge (Some value) A (Some s) (Some na.(binder_relevance))) ->
  typing_witness Γ value A ->
  typing_witness Γ A (PCUICAst.tSort s) ->
  comp_witness Γ value value' A ->
  comp_witness Γ A A' (PCUICAst.tSort s) ->
  comp_witness (PCUICAst.PCUICEnvironment.vdef na s value A :: Γ) B B' (PCUICAst.tSort sB) ->
  comp_witness (PCUICAst.PCUICEnvironment.vdef na s value A :: Γ) t t' B ->
  (forall valueE BE, trans value = Some valueE -> trans B = Some BE ->
    trans (PCUICAst.subst [value] 0 B) = Some (subst [valueE] 0 BE)) ->
  comp_witness Γ (PCUICAst.tLetIn na s value A t B)
    (PCUICAst.tLetIn na' s' value' A' t' B') (PCUICAst.subst [value] 0 B).
Proof.
  intros names sorts valid binder typed sorted values domains codomains bodies substituted.
  destruct sorted as [ΓE [AE [sE [context_at [domain_at [sort_at sorted]]]]]].
  cbn in sort_at. injection sort_at as <-.
  destruct (translated_typing_at_context _ _ _ _ _ _ _ _ _ context_at typed)
    as [valueE [AE0 [value_at [domain_at0 typedE]]]].
  rw domain_at in domain_at0. injection domain_at0 as <-.
  assert (extended_at : trans_context (PCUICAst.PCUICEnvironment.vdef na s value A :: Γ) =
    Some (vdef na s valueE AE :: ΓE)).
  { change ((let* ΔE := trans_context Γ in
      let* declarationE := DeclarationTranslation.translate_decl
        (fun _ => trans) (0 + #|Γ|) (PCUICAst.PCUICEnvironment.vdef na s value A) in
      Some (declarationE :: ΔE)) = Some (vdef na s valueE AE :: ΓE)).
    rw context_at. unfold DeclarationTranslation.translate_decl. cbn. now rw domain_at value_at. }
  destruct (translated_comparison_at_context _ _ _ _ _ _ _ _ _ _ context_at values)
    as [valueE0 [valueE' [AE0 [value_at0 [value_at' [domain_at0 valuesE]]]]]].
  destruct (translated_comparison_at_context _ _ _ _ _ _ _ _ _ _ context_at domains)
    as [AE1 [AE' [sE0 [domain_at1 [domain_at' [sort_at0 domainsE]]]]]].
  destruct (translated_comparison_at_context _ _ _ _ _ _ _ _ _ _ extended_at codomains)
    as [BE [BE' [sE' [codomain_at [codomain_at' [sort_at' codomainsE]]]]]].
  destruct (translated_comparison_at_context _ _ _ _ _ _ _ _ _ _ extended_at bodies)
    as [tE [tE' [BE0 [body_at [body_at' [codomain_at0 bodiesE]]]]]].
  rw domain_at in domain_at0 domain_at1. injection domain_at0 as <-. injection domain_at1 as <-.
  rw value_at in value_at0. injection value_at0 as <-.
  rw codomain_at in codomain_at0. injection codomain_at0 as <-.
  cbn in sort_at0, sort_at'. injection sort_at0 as <-. injection sort_at' as <-.
  exists ΓE, (tLetIn na s valueE AE tE BE), (tLetIn na' s' valueE' AE' tE' BE'),
    (subst [valueE] 0 BE).
  repeat split; try assumption.
  - cbn. now rw domain_at value_at codomain_at body_at.
  - cbn. now rw domain_at' value_at' codomain_at' body_at'.
  - now apply substituted.
  - eapply PElimCumulativitySpec.conv_LetIn; try eassumption.
    eapply translation_definition_sorting with (Σ := Σ) (Γ := Γ) (value := value) (ty := A);
      eassumption.
Qed.

Lemma translation_proof_irrelevance Γ t u A s :
  typing_witness Γ t A ->
  typing_witness Γ u A ->
  typing_witness Γ A (PCUICAst.tSort s) ->
  isSortRel s Irrelevant ->
  comp_witness Γ t u A.
Proof.
  intros [ΓE [tE [AE [context_at [left_at [type_at typedE]]]]]] typed' sorted relevance.
  destruct (translated_typing_at_context _ _ _ _ _ _ _ _ _ context_at typed')
    as [uE [AE' [right_at [type_at' typedE']]]].
  destruct (translated_typing_at_context _ _ _ _ _ _ _ _ _ context_at sorted)
    as [AE0 [sE [type_at0 [sort_at sortedE]]]].
  rw type_at in type_at' type_at0. injection type_at' as <-. injection type_at0 as <-.
  cbn in sort_at. injection sort_at as <-.
  exists ΓE, tE, uE, AE. repeat split; try assumption.
  eapply PElimCumulativitySpec.conv_PI; [exact typedE|exact typedE'|].
  exists s. now split.
Qed.

Lemma translation_function_eta Γ na t u A B sA sB :
  PCUICAst.PCUICEnvTyping.lift_typing PCUICTyping.typing Σ Γ (j_vass_s na A sA) ->
  typing_witness Γ A (PCUICAst.tSort sA) ->
  typing_witness (PCUICAst.PCUICEnvironment.vass na sA A :: Γ) B (PCUICAst.tSort sB) ->
  typing_witness Γ t (PCUICAst.tProd na sA sB A B) ->
  typing_witness Γ u (PCUICAst.tProd na sA sB A B) ->
  comp_witness (PCUICAst.PCUICEnvironment.vass na sA A :: Γ)
    (PCUICAst.tApp na sA sB (PCUICAst.lift0 1 A) (PCUICAst.lift 1 1 B)
      (PCUICAst.lift0 1 t) (PCUICAst.tRel 0))
    (PCUICAst.tApp na sA sB (PCUICAst.lift0 1 A) (PCUICAst.lift 1 1 B)
      (PCUICAst.lift0 1 u) (PCUICAst.tRel 0)) B ->
  (forall v vE k, trans v = Some vE ->
    trans (PCUICAst.lift 1 k v) = Some (lift 1 k vE)) ->
  comp_witness Γ t u (PCUICAst.tProd na sA sB A B).
Proof.
  intros binder sortedA sortedB typed typed' compared translated_lift.
  destruct (translation_comparison_assumption _ _ _ _ binder sortedA)
    as [ΓE [AE [context_at [domain_at [extended_at binderE]]]]].
  destruct (translated_typing_at_context _ _ _ _ _ _ _ _ _ extended_at sortedB)
    as [BE [sE [codomain_at [sort_at sortedBE]]]].
  destruct (translated_typing_at_context _ _ _ _ _ _ _ _ _ context_at typed)
    as [tE [prodE [left_at [prod_at typedE]]]].
  destruct (translated_typing_at_context _ _ _ _ _ _ _ _ _ context_at typed')
    as [uE [prodE' [right_at [prod_at' typedE']]]].
  destruct (translated_comparison_at_context _ _ _ _ _ _ _ _ _ _ extended_at compared)
    as [appE [appE' [BE0 [app_at [app_at' [codomain_at0 comparedE]]]]]].
  rw codomain_at in codomain_at0. injection codomain_at0 as <-.
  cbn in sort_at, prod_at, prod_at'. injection sort_at as <-.
  rw domain_at codomain_at in prod_at prod_at'.
  injection prod_at as <-. injection prod_at' as <-.
  cbn [translate_term bind option_monad] in app_at, app_at'.
  rw (translated_lift _ _ _ domain_at) (translated_lift _ _ _ codomain_at) in app_at app_at'.
  rw (translated_lift _ _ _ left_at) in app_at.
  rw (translated_lift _ _ _ right_at) in app_at'.
  injection app_at as <-. injection app_at' as <-.
  exists ΓE, tE, uE, (tProd na sA sB AE BE). repeat split; try assumption.
  - cbn. now rw domain_at codomain_at.
  - eapply PElimCumulativitySpec.conv_η_fun; eassumption.
Qed.
End CongruenceComparison.

Section QuotientComparison.

Context {cf : checker_flags} {gc : PCUICGuard.GuardChecker}.
Context (scheme : PElimEliminators.induction_hypothesis_scheme).
Context (translate_case : PElimEnvironment.global_env_ext ->
  case_info -> translated_predicate -> PElimAst.term ->
  list (list aname * PElimAst.term) -> option PElimAst.term).
Context (translate_fix translate_cofix : PElimEnvironment.global_env_ext ->
  BasicAst.mfixpoint sort PCUICAst.term -> nat -> option PElimAst.term).
Context (Σ : PCUICAst.PCUICEnvironment.global_env_ext) (ΣE : global_env_ext).
Local Abbreviation trans := (translate_term translate_case translate_fix translate_cofix ΣE).
Local Abbreviation trans_context := (translate_context translate_case translate_fix translate_cofix ΣE).
Local Abbreviation typing_witness := (translated_typing scheme
  translate_case translate_fix translate_cofix ΣE).
Local Abbreviation comp_witness := (translated_comparison scheme
  translate_case translate_fix translate_cofix ΣE).

Local Abbreviation annot := (translate_app_annot translate_case translate_fix translate_cofix ΣE).
Lemma translation_quot_lift_comparison Γ lift u constant mk u' constructor
    n1 n2 n3 n4 n5 n6 m1 m2 m3 fa args Tq T sq :
  PElimLookup.declared_constant ΣE.1 lift constant ->
  constant.(cst_quot) = Some QuotLift ->
  PElimLookup.declared_constant ΣE.1 mk constructor ->
  constructor.(cst_quot) = Some QuotMk ->
  n6.(PCUICAst.aa_arg) = PCUICAst.mkApps (PCUICAst.tConst mk u') [m1; m2; m3] ->
  fa.(PCUICAst.aa_arg) = m3.(PCUICAst.aa_arg) ->
  Sort.is_propositional m3.(PCUICAst.aa_scod) = false ->
  typing_witness Γ n6.(PCUICAst.aa_arg) Tq ->
  typing_witness Γ Tq (PCUICAst.tSort sq) ->
  Box (isSortRel sq Relevant) ->
  typing_witness Γ
    (PCUICAst.mkApps (PCUICAst.tConst lift u) (n1 :: n2 :: n3 :: n4 :: n5 :: n6 :: args)) T ->
  typing_witness Γ
    (PCUICAst.mkApps n4.(PCUICAst.aa_arg) (fa :: args)) T ->
  comp_witness Γ
    (PCUICAst.mkApps (PCUICAst.tConst lift u) (n1 :: n2 :: n3 :: n4 :: n5 :: n6 :: args))
    (PCUICAst.mkApps n4.(PCUICAst.aa_arg) (fa :: args)) T.
Proof.
  intros declaredE tagE declared_mkE tag_mkE redex_payload reduct_argument
    argument_relevant payload_typed translated_sort relevant_sort
    [ΓE [leftE [TE [context_translation [left_translation [type_translation left_typed]]]]]]
    right_typing.
  destruct (translated_typing_at_context _ _ _ _ _ _ _ _ _ context_translation right_typing)
    as [rightE [TE' [right_translation [type_translation' right_typed]]]].
  rw type_translation in type_translation'. injection type_translation' as <-.
  destruct (translated_typing_at_context _ _ _ _ _ _ _ _ _ context_translation payload_typed)
    as [payloadE [TqE [payload_translation [payload_type_translation payload_typedE]]]].
  destruct (translated_typing_at_context _ _ _ _ _ _ _ _ _ context_translation translated_sort)
    as [sortedTqE [sortE [sorted_type_translation [sort_translation sortingE]]]].
  cbn in sort_translation. injection sort_translation as <-.
  rw payload_type_translation in sorted_type_translation. injection sorted_type_translation as <-.
  assert (relevantE : PElimCumulativitySpec.is_relevant
    (PElimTyping.typing scheme) ΣE ΓE TqE).
  { exists sq. split; assumption. }
  destruct (translate_mkApps_inv _ _ _ _ _ _ _ left_translation)
    as [spineE [headE [spine_translation [head_translation left_shape]]]].
  cbn in head_translation. injection head_translation as <-.
  cbn [map map_option_out] in spine_translation.
  destruct (annot n1) as [n1E|] eqn:n1_at; [|discriminate].
  destruct (annot n2) as [n2E|] eqn:n2_at; [|discriminate].
  destruct (annot n3) as [n3E|] eqn:n3_at; [|discriminate].
  destruct (annot n4) as [n4E|] eqn:n4_at; [|discriminate].
  destruct (annot n5) as [n5E|] eqn:n5_at; [|discriminate].
  destruct (annot n6) as [n6E|] eqn:n6_at; [|discriminate].
  destruct (map_option_out (map (annot) args))
    as [argsE|] eqn:args_at; [|discriminate].
  cbn in spine_translation. injection spine_translation as <-.
  destruct (translate_app_annot_argument _ _ _ _ _ _ n6_at)
    as [_ n6_argument_at].
  rw n6_argument_at in payload_translation. injection payload_translation as <-.
  rw redex_payload in n6_argument_at.
  destruct (translate_mkApps_inv _ _ _ _ _ _ _ n6_argument_at)
    as [constructor_spineE [constructor_headE [constructor_spine_at [constructor_head_at constructor_shape]]]].
  cbn in constructor_head_at. injection constructor_head_at as <-.
  cbn [map map_option_out] in constructor_spine_at.
  destruct (annot m1) as [m1E|] eqn:m1_at; [|discriminate].
  destruct (annot m2) as [m2E|] eqn:m2_at; [|discriminate].
  destruct (annot m3) as [m3E|] eqn:m3_at; [|discriminate].
  cbn in constructor_spine_at. injection constructor_spine_at as <-.
  destruct (translate_mkApps_inv _ _ _ _ _ _ _ right_translation)
    as [right_spineE [right_headE [right_spine_at [right_head_at right_shape]]]].
  cbn [map map_option_out] in right_spine_at.
  destruct (annot fa) as [faE|] eqn:fa_at; [|discriminate].
  rw args_at in right_spine_at. cbn in right_spine_at. injection right_spine_at as <-.
  destruct (translate_app_annot_argument _ _ _ _ _ _ n4_at)
    as [_ n4_argument_at].
  rw n4_argument_at in right_head_at. injection right_head_at as <-.
  destruct (translate_app_annot_argument _ _ _ _ _ _ fa_at)
    as [_ fa_argument_at].
  destruct (translate_app_annot_argument _ _ _ _ _ _ m3_at)
    as [m3_codomain_sort m3_argument_at].
  assert (reduct_argumentE : faE.(PElimAst.aa_arg) = m3E.(PElimAst.aa_arg)).
  { rw reduct_argument m3_argument_at in fa_argument_at. now injection fa_argument_at. }
  exists ΓE, leftE, rightE, TE. repeat split; try assumption.
  rw left_shape right_shape. rw left_shape in left_typed. rw right_shape in right_typed.
  eapply PElimCumulativitySpec.conv_quot_lift
    with (decl := constant) (decl' := constructor) (m1 := m1E) (m2 := m2E) (m3 := m3E).
  all: try eassumption.
  - now rw m3_codomain_sort.
Qed.

Lemma translation_quot_ind_comparison Γ ind u constant mk u' constructor
    n1 n2 n3 n4 n5 m1 m2 m3 fa args Tq T sq :
  PElimLookup.declared_constant ΣE.1 ind constant ->
  constant.(cst_quot) = Some QuotInd ->
  PElimLookup.declared_constant ΣE.1 mk constructor ->
  constructor.(cst_quot) = Some QuotMk ->
  n5.(PCUICAst.aa_arg) = PCUICAst.mkApps (PCUICAst.tConst mk u') [m1; m2; m3] ->
  fa.(PCUICAst.aa_arg) = m3.(PCUICAst.aa_arg) ->
  typing_witness Γ n5.(PCUICAst.aa_arg) Tq ->
  typing_witness Γ Tq (PCUICAst.tSort sq) ->
  Box (isSortRel sq Relevant) ->
  typing_witness Γ
    (PCUICAst.mkApps (PCUICAst.tConst ind u) (n1 :: n2 :: n3 :: n4 :: n5 :: args)) T ->
  typing_witness Γ
    (PCUICAst.mkApps n4.(PCUICAst.aa_arg) (fa :: args)) T ->
  comp_witness Γ
    (PCUICAst.mkApps (PCUICAst.tConst ind u) (n1 :: n2 :: n3 :: n4 :: n5 :: args))
    (PCUICAst.mkApps n4.(PCUICAst.aa_arg) (fa :: args)) T.
Proof.
  intros declaredE tagE declared_mkE tag_mkE redex_payload reduct_argument
    payload_typed translated_sort relevant_sort
    [ΓE [leftE [TE [context_translation [left_translation [type_translation left_typed]]]]]]
    right_typing.
  destruct (translated_typing_at_context _ _ _ _ _ _ _ _ _ context_translation right_typing)
    as [rightE [TE' [right_translation [type_translation' right_typed]]]].
  rw type_translation in type_translation'. injection type_translation' as <-.
  destruct (translated_typing_at_context _ _ _ _ _ _ _ _ _ context_translation payload_typed)
    as [payloadE [TqE [payload_translation [payload_type_translation payload_typedE]]]].
  destruct (translated_typing_at_context _ _ _ _ _ _ _ _ _ context_translation translated_sort)
    as [sortedTqE [sortE [sorted_type_translation [sort_translation sortingE]]]].
  cbn in sort_translation. injection sort_translation as <-.
  rw payload_type_translation in sorted_type_translation. injection sorted_type_translation as <-.
  assert (relevantE : PElimCumulativitySpec.is_relevant
    (PElimTyping.typing scheme) ΣE ΓE TqE).
  { exists sq. split; assumption. }
  destruct (translate_mkApps_inv _ _ _ _ _ _ _ left_translation)
    as [spineE [headE [spine_translation [head_translation left_shape]]]].
  cbn in head_translation. injection head_translation as <-.
  cbn [map map_option_out] in spine_translation.
  destruct (annot n1) as [n1E|] eqn:n1_at; [|discriminate].
  destruct (annot n2) as [n2E|] eqn:n2_at; [|discriminate].
  destruct (annot n3) as [n3E|] eqn:n3_at; [|discriminate].
  destruct (annot n4) as [n4E|] eqn:n4_at; [|discriminate].
  destruct (annot n5) as [n5E|] eqn:n5_at; [|discriminate].
  destruct (map_option_out (map (annot) args))
    as [argsE|] eqn:args_at; [|discriminate].
  cbn in spine_translation. injection spine_translation as <-.
  destruct (translate_app_annot_argument _ _ _ _ _ _ n5_at)
    as [_ n5_argument_at].
  rw n5_argument_at in payload_translation. injection payload_translation as <-.
  rw redex_payload in n5_argument_at.
  destruct (translate_mkApps_inv _ _ _ _ _ _ _ n5_argument_at)
    as [constructor_spineE [constructor_headE [constructor_spine_at [constructor_head_at constructor_shape]]]].
  cbn in constructor_head_at. injection constructor_head_at as <-.
  cbn [map map_option_out] in constructor_spine_at.
  destruct (annot m1) as [m1E|] eqn:m1_at; [|discriminate].
  destruct (annot m2) as [m2E|] eqn:m2_at; [|discriminate].
  destruct (annot m3) as [m3E|] eqn:m3_at; [|discriminate].
  cbn in constructor_spine_at. injection constructor_spine_at as <-.
  destruct (translate_mkApps_inv _ _ _ _ _ _ _ right_translation)
    as [right_spineE [right_headE [right_spine_at [right_head_at right_shape]]]].
  cbn [map map_option_out] in right_spine_at.
  destruct (annot fa) as [faE|] eqn:fa_at; [|discriminate].
  rw args_at in right_spine_at. cbn in right_spine_at. injection right_spine_at as <-.
  destruct (translate_app_annot_argument _ _ _ _ _ _ n4_at)
    as [_ n4_argument_at].
  rw n4_argument_at in right_head_at. injection right_head_at as <-.
  destruct (translate_app_annot_argument _ _ _ _ _ _ fa_at)
    as [_ fa_argument_at].
  destruct (translate_app_annot_argument _ _ _ _ _ _ m3_at)
    as [m3_codomain_sort m3_argument_at].
  assert (reduct_argumentE : faE.(PElimAst.aa_arg) = m3E.(PElimAst.aa_arg)).
  { rw reduct_argument m3_argument_at in fa_argument_at. now injection fa_argument_at. }
  exists ΓE, leftE, rightE, TE. repeat split; try assumption.
  rw left_shape right_shape. rw left_shape in left_typed. rw right_shape in right_typed.
  eapply PElimCumulativitySpec.conv_quot_ind
    with (decl := constant) (decl' := constructor) (m1 := m1E) (m2 := m2E) (m3 := m3E).
  all: try eassumption.
Qed.

End QuotientComparison.

Section LiftComparison.

Context {cf : checker_flags} {gc : PCUICGuard.GuardChecker}.
Context (scheme : PElimEliminators.induction_hypothesis_scheme).
Context (translate_case : PElimEnvironment.global_env_ext ->
  case_info -> translated_predicate -> PElimAst.term ->
  list (list aname * PElimAst.term) -> option PElimAst.term).
Context (translate_fix translate_cofix : PElimEnvironment.global_env_ext ->
  BasicAst.mfixpoint sort PCUICAst.term -> nat -> option PElimAst.term).
Context (Σ : PCUICAst.PCUICEnvironment.global_env_ext) (ΣE : global_env_ext).
Local Abbreviation trans := (translate_term translate_case translate_fix translate_cofix ΣE).
Local Abbreviation trans_context := (translate_context translate_case translate_fix translate_cofix ΣE).
Local Abbreviation typing_witness := (translated_typing scheme
  translate_case translate_fix translate_cofix ΣE).
Local Abbreviation comp_witness := (translated_comparison scheme
  translate_case translate_fix translate_cofix ΣE).


Context (same_constraints :
  PCUICAst.PCUICLookup.global_ext_constraints Σ = PElimLookup.global_ext_constraints ΣE).
Context (sort_well_formed : forall s, PCUICAst.PCUICLookup.wf_sort Σ s -> wf_sort ΣE s).

Local Lemma lifting_sorting Γ A s :
  typing_witness Γ A (PCUICAst.tSort s) ->
  ∑ ΓE AE, trans_context Γ = Some ΓE ×
    trans A = Some AE × PElimTyping.typing scheme ΣE ΓE AE (tSort s).
Proof.
  intros [ΓE [AE [sortE [context_at [term_at [sort_at sorted]]]]]].
  cbn in sort_at. injection sort_at as <-.
  exists ΓE, AE. repeat split; assumption.
Qed.

Local Lemma lifting_sorting_at_context Γ ΓE A s :
  trans_context Γ = Some ΓE ->
  typing_witness Γ A (PCUICAst.tSort s) ->
  ∑ AE, trans A = Some AE × PElimTyping.typing scheme ΣE ΓE AE (tSort s).
Proof.
  intros context_at witness.
  destruct (lifting_sorting _ _ _ witness) as [ΔE [AE [context_at' rest]]].
  rw context_at in context_at'. injection context_at' as <-.
  now exists AE.
Qed.

Lemma translation_comparison_raise Γ t u A s s' :
  comp_witness Γ t u A ->
  typing_witness Γ A (PCUICAst.tSort s) ->
  PCUICAst.PCUICLookup.wf_sort Σ s' ->
  leq_sort (PCUICAst.PCUICLookup.global_ext_constraints Σ) s s' ->
  comp_witness Γ t u (PCUICAst.tUp s s' A).
Proof.
  intros compared sorted upper leq.
  destruct (compared)
    as [ΓE [tE [uE [AE [contextE [translated_t [translated_u [translated_A comparedE]]]]]]]].
  destruct (lifting_sorting_at_context _ _ _ _ contextE sorted) as [AE' [translated_A' sortedE]].
  rewrite translated_A in translated_A'. injection translated_A' as <-.
  exists ΓE, tE, uE, (tUp s s' AE).
  split; [exact contextE|]. split; [exact translated_t|]. split; [exact translated_u|].
  split; [cbn [translate_term bind option_monad]; now rewrite translated_A|].
  apply PElimCumulativitySpec.conv_Raise; [exact comparedE|exact sortedE| |].
  + apply sort_well_formed; assumption.
  + now rw -same_constraints.
Qed.

Lemma translation_comparison_lower Γ t u A s s' :
  comp_witness Γ t u (PCUICAst.tUp s s' A) ->
  typing_witness Γ A (PCUICAst.tSort s) ->
  PCUICAst.PCUICLookup.wf_sort Σ s' ->
  leq_sort (PCUICAst.PCUICLookup.global_ext_constraints Σ) s s' ->
  comp_witness Γ t u A.
Proof.
  intros compared sorted upper leq.
  destruct (compared)
    as [ΓE [tE [uE [raisedE [contextE [translated_t [translated_u [translated_raised comparedE]]]]]]]].
  destruct (lifting_sorting_at_context _ _ _ _ contextE sorted) as [AE [translated_A sortedE]].
  cbn [translate_term bind option_monad] in translated_raised.
  rewrite translated_A in translated_raised. injection translated_raised as <-.
  exists ΓE, tE, uE, AE.
  split; [exact contextE|]. split; [exact translated_t|]. split; [exact translated_u|].
  split; [exact translated_A|].
  eapply PElimCumulativitySpec.conv_Lower; [exact comparedE|exact sortedE| |].
  + apply sort_well_formed; assumption.
  + now rw -same_constraints.
Qed.

Lemma translation_comparison_up Γ A A' s s' t t' :
  PCUICAst.PCUICLookup.wf_sort Σ s ->
  PCUICAst.PCUICLookup.wf_sort Σ s' ->
  PCUICAst.PCUICLookup.wf_sort Σ t ->
  PCUICAst.PCUICLookup.wf_sort Σ t' ->
  compare_sort (PCUICAst.PCUICLookup.global_ext_constraints Σ) Conv s t ->
  compare_sort (PCUICAst.PCUICLookup.global_ext_constraints Σ) Conv s' t' ->
  leq_sort (PCUICAst.PCUICLookup.global_ext_constraints Σ) s s' ->
  leq_sort (PCUICAst.PCUICLookup.global_ext_constraints Σ) t t' ->
  comp_witness Γ A A' (PCUICAst.tSort s) ->
  comp_witness Γ (PCUICAst.tUp s s' A) (PCUICAst.tUp t t' A') (PCUICAst.tSort s').
Proof.
  intros lower upper lower' upper' same_lower same_upper leq leq' compared.
  destruct (compared)
    as [ΓE [AE [AE' [sortE [contextE [translated_A [translated_A' [translated_sort comparedE]]]]]]]].
  cbn in translated_sort. injection translated_sort as <-.
  exists ΓE, (tUp s s' AE), (tUp t t' AE'), (tSort s').
  split; [exact contextE|].
  split; [cbn [translate_term bind option_monad]; now rewrite translated_A|].
  split; [cbn [translate_term bind option_monad]; now rewrite translated_A'|].
  split; [reflexivity|].
  apply PElimCumulativitySpec.conv_Up; try (apply sort_well_formed; assumption);
    try now rw -same_constraints.
  exact comparedE.
Qed.

Lemma translation_comparison_up_refl Γ A s s' :
  typing_witness Γ A (PCUICAst.tSort s) ->
  PCUICAst.PCUICLookup.wf_sort Σ s' ->
  compare_sort (PCUICAst.PCUICLookup.global_ext_constraints Σ) Conv s s' ->
  comp_witness Γ (PCUICAst.tUp s s' A) A (PCUICAst.tSort s').
Proof.
  intros sorted upper same_sort.
  destruct (lifting_sorting _ _ _ sorted)
    as [ΓE [AE [contextE [translated_A sortedE]]]].
  exists ΓE, (tUp s s' AE), AE, (tSort s').
  split; [exact contextE|].
  split; [cbn [translate_term bind option_monad]; now rewrite translated_A|].
  split; [exact translated_A|]. split; [reflexivity|].
  apply PElimCumulativitySpec.conv_up_refl; [exact sortedE| |].
  + apply sort_well_formed; assumption.
  + now rw -same_constraints.
Qed.

Lemma translation_comparison_up_up Γ A s s' s'' :
  typing_witness Γ A (PCUICAst.tSort s) ->
  PCUICAst.PCUICLookup.wf_sort Σ s' ->
  PCUICAst.PCUICLookup.wf_sort Σ s'' ->
  leq_sort (PCUICAst.PCUICLookup.global_ext_constraints Σ) s s' ->
  leq_sort (PCUICAst.PCUICLookup.global_ext_constraints Σ) s' s'' ->
  comp_witness Γ (PCUICAst.tUp s' s'' (PCUICAst.tUp s s' A))
    (PCUICAst.tUp s s'' A) (PCUICAst.tSort s'').
Proof.
  intros sorted middle upper leq leq'.
  destruct (lifting_sorting _ _ _ sorted)
    as [ΓE [AE [contextE [translated_A sortedE]]]].
  exists ΓE, (tUp s' s'' (tUp s s' AE)),
    (tUp s s'' AE), (tSort s'').
  split; [exact contextE|].
  split; [cbn [translate_term bind option_monad]; now rewrite translated_A|].
  split; [cbn [translate_term bind option_monad]; now rewrite translated_A|].
  split; [reflexivity|].
  eapply PElimCumulativitySpec.conv_up_up; [exact sortedE| | | |].
  all: try (apply sort_well_formed; assumption);
    now rw -same_constraints.
Qed.

Lemma translation_comparison_up_prod Γ na A B sA sB s' :
  PCUICAst.PCUICEnvTyping.lift_typing PCUICTyping.typing Σ Γ (j_vass_s na A sA) ->
  typing_witness Γ A (PCUICAst.tSort sA) ->
  typing_witness (PCUICAst.PCUICEnvironment.vass na sA A :: Γ) B (PCUICAst.tSort sB) ->
  PCUICAst.PCUICLookup.wf_sort Σ s' ->
  leq_sort (PCUICAst.PCUICLookup.global_ext_constraints Σ) (Sort.sort_of_product sA sB) s' ->
  comp_witness Γ (PCUICAst.tUp (Sort.sort_of_product sA sB) s' (PCUICAst.tProd na sA sB A B))
    (PCUICAst.tProd na sA s' A (PCUICAst.tUp sB s' B)) (PCUICAst.tSort s').
Proof.
  intros binder domain codomain upper leq.
  destruct (translation_comparison_assumption scheme
    translate_case translate_fix translate_cofix Σ ΣE _ _ _ _ binder domain)
    as [ΓE [AE [context_at [domain_at [extended_at binderE]]]]].
  destruct (lifting_sorting_at_context _ _ _ _ extended_at codomain) as [BE [codomain_at sortedE]].
  exists ΓE, (tUp (Sort.sort_of_product sA sB) s' (tProd na sA sB AE BE)),
    (tProd na sA s' AE (tUp sB s' BE)), (tSort s').
  split; [exact context_at|].
  split; [cbn [translate_term bind option_monad]; now rw domain_at codomain_at|].
  split; [cbn [translate_term bind option_monad]; now rw domain_at codomain_at|].
  split; [reflexivity|].
  apply PElimCumulativitySpec.conv_up_Prod; [exact binderE|exact sortedE| |].
  - exact (sort_well_formed _ upper).
  - now rw -same_constraints.
Qed.

Lemma translation_comparison_up_dom Γ na A B s1 s1' s2 :
  PCUICAst.PCUICEnvTyping.lift_typing PCUICTyping.typing Σ Γ (j_vass_s na A s1) ->
  typing_witness Γ A (PCUICAst.tSort s1) ->
  typing_witness (PCUICAst.PCUICEnvironment.vass na s1 A :: Γ) B (PCUICAst.tSort s2) ->
  typing_witness (PCUICAst.PCUICEnvironment.vass na s1' (PCUICAst.tUp s1 s1' A) :: Γ)
    B (PCUICAst.tSort s2) ->
  PCUICAst.PCUICLookup.wf_sort Σ s1' ->
  PCUICAst.PCUICLookup.wf_sort Σ (Sort.sort_of_product s1' s2) ->
  leq_sort (PCUICAst.PCUICLookup.global_ext_constraints Σ) s1 s1' ->
  comp_witness Γ (PCUICAst.tProd na s1' s2 (PCUICAst.tUp s1 s1' A) B)
    (PCUICAst.tUp (Sort.sort_of_product s1 s2) (Sort.sort_of_product s1' s2)
      (PCUICAst.tProd na s1 s2 A B)) (PCUICAst.tSort (Sort.sort_of_product s1' s2)).
Proof.
  intros binder domain codomain raised_codomain upper product_sort leq.
  destruct (translation_comparison_assumption scheme
    translate_case translate_fix translate_cofix Σ ΣE _ _ _ _ binder domain)
    as [ΓE [AE [context_at [domain_at [extended_at binderE]]]]].
  destruct (lifting_sorting_at_context _ _ _ _ extended_at codomain) as [BE [codomain_at sortedE]].
  assert (raised_domain : trans (PCUICAst.tUp s1 s1' A) = Some (tUp s1 s1' AE)).
  { cbn [translate_term bind option_monad]. now rw domain_at. }
  pose proof (translate_context_vass _ _ _ _ _ _ na s1' _ _ context_at raised_domain) as raised_at.
  destruct (lifting_sorting_at_context _ _ _ _ raised_at raised_codomain)
    as [BE' [codomain_at' raised_sortedE]].
  rw codomain_at in codomain_at'. injection codomain_at' as <-.
  exists ΓE, (tProd na s1' s2 (tUp s1 s1' AE) BE),
    (tUp (Sort.sort_of_product s1 s2) (Sort.sort_of_product s1' s2) (tProd na s1 s2 AE BE)),
    (tSort (Sort.sort_of_product s1' s2)).
  split; [exact context_at|].
  split; [cbn [translate_term bind option_monad]; now rw domain_at codomain_at|].
  split; [cbn [translate_term bind option_monad]; now rw domain_at codomain_at|].
  split; [reflexivity|].
  apply PElimCumulativitySpec.conv_up_dom; [exact binderE|exact sortedE|exact raised_sortedE| | |].
  all: try (apply sort_well_formed; assumption); now rw -same_constraints.
Qed.

Lemma translate_arity_lift T TE s s' :
  PCUICAst.arity_concl T = Some s -> trans T = Some TE ->
  arity_concl TE = Some s × PCUICAst.arity_relevant T = arity_relevant TE ×
  PCUICAst.arity_up_sort T s' = arity_up_sort TE s' ×
  trans (PCUICAst.arity_up T s') = Some (arity_up TE s').
Proof.
  induction T in TE |- *; cbn [PCUICAst.arity_concl]; try discriminate.
  - intros at_sort translated. injection translated as <-.
    repeat split; try assumption; reflexivity.
  - cbn [translate_term bind option_monad].
    destruct (trans T1) as [domain|] eqn:domain_at; [|discriminate].
    destruct (trans T2) as [codomain|] eqn:codomain_at; [|discriminate].
    intros at_sort translated. injection translated as <-.
    destruct (IHT2 _ at_sort eq_refl) as [conclusion [relevant [sort_at up_at]]].
    cbn [arity_concl arity_relevant arity_up_sort arity_up
      PCUICAst.arity_relevant PCUICAst.arity_up_sort PCUICAst.arity_up translate_term].
    repeat split; try assumption.
    + now rw relevant.
    + now rw sort_at.
    + now rw domain_at up_at sort_at.
Qed.

Local Lemma translate_arity_up_at T TE f fE s s' :
  PCUICAst.arity_concl T = Some s -> trans T = Some TE -> trans f = Some fE ->
  trans (PCUICAst.up_at T s' f) = Some (up_at TE s' fE).
Proof.
  destruct T; cbn [PCUICAst.arity_concl]; try discriminate.
  - intros _ translated term_at. injection translated as <-.
    cbn [PCUICAst.up_at up_at translate_term bind option_monad]. now rw term_at.
  - intros _ translated term_at.
    assert (product : ∑ domain codomain, TE = tProd na sA sB domain codomain).
    { cbn [translate_term bind option_monad] in translated.
      destruct (trans T1), (trans T2); try discriminate.
      injection translated as <-. eauto. }
    destruct product as [domain [codomain ->]].
    change ((let* ty := trans (PCUICAst.tProd na sA sB T1 T2) in
      let* term := trans f in Some (tUpA ty s' term)) =
      Some (tUpA (tProd na sA sB domain codomain) s' fE)).
    now rw translated term_at.
Qed.

Lemma translation_comparison_arity_lift Γ T T' s' t' f f' sU :
  PCUICTyping.typing Σ Γ (PCUICAst.tUpA T s' f) (PCUICAst.arity_up T s') ->
  typing_witness Γ (PCUICAst.tUpA T s' f) (PCUICAst.arity_up T s') ->
  typing_witness Γ (PCUICAst.tUpA T' t' f') (PCUICAst.arity_up T s') ->
  comp_witness Γ T T' (PCUICAst.tSort sU) ->
  compare_sort (PCUICAst.PCUICLookup.global_ext_constraints Σ) Conv s' t' ->
  comp_witness Γ f f' T ->
  comp_witness Γ (PCUICAst.tUpA T s' f) (PCUICAst.tUpA T' t' f') (PCUICAst.arity_up T s').
Proof.
  intros typed witness witness' arities target_sort compared.
  destruct (PCUICTyping.typing_tUpA_arity typed) as [s conclusion].
  destruct arities
    as [ΓE [TE [TE' [sortE [contextE [translated_T [translated_T' [translated_sort aritiesE]]]]]]]].
  cbn in translated_sort. injection translated_sort as <-.
  destruct (translated_comparison_at_context _ _ _ _ _ _ _ _ _ _ contextE
    compared)
    as [fE [fE' [TE0 [translated_f [translated_f' [translated_T0 comparedE]]]]]].
  rewrite translated_T in translated_T0. injection translated_T0 as <-.
  destruct (translate_arity_lift _ _ s s' conclusion translated_T) as [_ [_ [_ translated_U]]].
  assert (translated_left : trans (PCUICAst.tUpA T s' f) =
    Some (tUpA TE s' fE)).
  { cbn [translate_term bind option_monad]. now rw translated_T translated_f. }
  assert (translated_right : trans (PCUICAst.tUpA T' t' f') =
    Some (tUpA TE' t' fE')).
  { cbn [translate_term bind option_monad]. now rw translated_T' translated_f'. }
  destruct (translated_typing_at_context _ _ _ _ _ _ _ _ _ contextE witness)
    as [leftE [UE [translated_left' [translated_U0 typedE]]]].
  destruct (translated_typing_at_context _ _ _ _ _ _ _ _ _ contextE witness')
    as [rightE [UE' [translated_right' [translated_U1 typedE']]]].
  rewrite translated_left in translated_left'. injection translated_left' as same. subst leftE.
  rewrite translated_right in translated_right'. injection translated_right' as same. subst rightE.
  rw translated_U in translated_U0 translated_U1.
  injection translated_U0 as same. subst UE. injection translated_U1 as same. subst UE'.
  exists ΓE, (tUpA TE s' fE), (tUpA TE' t' fE'),
    (arity_up TE s').
  repeat split; try assumption.
  eapply PElimCumulativitySpec.conv_UpA; try eassumption.
  now rw -same_constraints.
Qed.

Lemma translation_comparison_arity_beta Γ na sA sB A B na' sA' sB' A' B' s s' f a :
  (forall b bE t tE, trans b = Some bE -> trans t = Some tE ->
    trans (PCUICAst.subst [b] 0 t) = Some (subst [bE] 0 tE)) ->
  PCUICAst.PCUICEnvTyping.lift_typing PCUICTyping.typing Σ Γ (j_vass_s na A sA) ->
  typing_witness Γ A (PCUICAst.tSort sA) ->
  typing_witness (PCUICAst.PCUICEnvironment.vass na sA A :: Γ) B (PCUICAst.tSort sB) ->
  typing_witness Γ a A ->
  PCUICAst.arity_concl B' = Some s ->
  typing_witness Γ (PCUICAst.tUpA (PCUICAst.tProd na' sA' sB' A' B') s' f)
    (PCUICAst.tProd na sA sB A B) ->
  typing_witness Γ (PCUICAst.up_at (PCUICAst.subst [a] 0 B') s'
    (PCUICAst.tApp na' sA' sB' A' B' f a)) (PCUICAst.subst [a] 0 B) ->
  comp_witness Γ (PCUICAst.tApp na sA sB A B
    (PCUICAst.tUpA (PCUICAst.tProd na' sA' sB' A' B') s' f) a)
    (PCUICAst.up_at (PCUICAst.subst [a] 0 B') s' (PCUICAst.tApp na' sA' sB' A' B' f a))
    (PCUICAst.subst [a] 0 B).
Proof.
  intros trans_subst_one binder domain codomain argument conclusion lifted contracted.
  destruct (translation_comparison_assumption scheme
  translate_case translate_fix translate_cofix Σ ΣE _ _ _ _ binder domain)
  as [ΓE [AE [contextE [translated_A [extended binderE]]]]].
  destruct (lifting_sorting_at_context _ _ _ _ extended codomain) as [BE [translated_B sortedE]].
  destruct (translated_typing_at_context _ _ _ _ _ _ _ _ _ contextE
    argument) as [aE [AE0 [translated_a [translated_A0 typed_a]]]].
  rewrite translated_A in translated_A0. injection translated_A0 as <-.
  destruct (translated_typing_at_context _ _ _ _ _ _ _ _ _ contextE
    lifted) as [liftedE [TE [translated_lifted [translated_T typed_lift]]]].
  cbn [translate_term bind option_monad] in translated_T.
  rw translated_A translated_B in translated_T. injection translated_T as <-.
  cbn [translate_term bind option_monad] in translated_lifted.
  destruct (trans A') as [AE'|] eqn:translated_A'; [|discriminate].
  destruct (trans B') as [BE'|] eqn:translated_B'; [|discriminate].
  destruct (trans f) as [fE|] eqn:translated_f; [|discriminate].
  injection translated_lifted as <-.
  destruct (translated_typing_at_context _ _ _ _ _ _ _ _ _ contextE
    contracted) as [contractedE [UE [translated_contracted [translated_U typed_contraction]]]].
  pose proof (trans_subst_one a aE B BE translated_a translated_B) as substituted_B.
  pose proof (trans_subst_one a aE B' BE' translated_a translated_B') as substituted_B'.
  change (trans (PCUICAst.subst [a] 0 B) = Some UE)
    in translated_U.
  rewrite substituted_B in translated_U. injection translated_U as same_U. subst UE.
  assert (translated_app :
    trans (PCUICAst.tApp na' sA' sB' A' B' f a) =
    Some (tApp na' sA' sB' AE' BE' fE aE)).
  { cbn [translate_term bind option_monad]. now rw translated_A' translated_B' translated_f translated_a. }
  pose proof (PCUICSigmaCalculus.subst_arity_concl [a] 0 B' s conclusion) as source_arity.
  pose proof (translate_arity_up_at _ _ _ _ s s' source_arity substituted_B' translated_app)
    as translated_right.
  change (trans
    (PCUICAst.up_at (PCUICAst.subst [a] 0 B') s' (PCUICAst.tApp na' sA' sB' A' B' f a)) =
      Some contractedE) in translated_contracted.
  rewrite translated_right in translated_contracted. injection translated_contracted as same_contraction.
  subst contractedE.
  pose proof (translate_arity_lift _ _ s s' conclusion translated_B')
    as [conclusionE _].
  exists ΓE,
    (tApp na sA sB AE BE (tUpA (tProd na' sA' sB' AE' BE') s' fE) aE),
    (up_at (subst [aE] 0 BE') s' (tApp na' sA' sB' AE' BE' fE aE)),
    (subst [aE] 0 BE).
  split; [exact contextE|].
  split; [cbn [translate_term bind option_monad];
    now rw translated_A translated_B translated_A' translated_B' translated_f translated_a|].
  split; [exact translated_right|]. split; [exact substituted_B|].
  eapply PElimCumulativitySpec.conv_upA_beta; eassumption.
Qed.

(** Translate a lift into a movable inductive node once the two instances of
    the declaration telescope have been translated. *)
Lemma translation_comparison_up_ind Γ ΓE ind u u' args args' argsE argsE'
    mib idecl mibE ideclE variance upper :
  trans_context Γ = Some ΓE ->
  PElimEnvTyping.All_local_env (PElimEnvTyping.lift_typing1 (PElimTyping.typing scheme ΣE)) ΓE ->
  PElimLookup.declared_inductive ΣE.1 ind mibE ideclE ->
  mibE.(ind_variance) = Some variance ->
  PCUICCumulativitySpec.ind_movable ind mib idecl = true ->
  trans_context (List.rev (idecl.(PCUICAst.PCUICEnvironment.ind_indices) ++
    mib.(PCUICAst.PCUICEnvironment.ind_params))) =
    Some (List.rev (ideclE.(ind_indices) ++ mibE.(ind_params))) ->
  #|idecl.(PCUICAst.PCUICEnvironment.ind_indices)| = #|ideclE.(ind_indices)| ->
  mib.(PCUICAst.PCUICEnvironment.ind_finite) = mibE.(ind_finite) ->
  idecl.(PCUICAst.PCUICEnvironment.ind_ctors) = [] ->
  ideclE.(ind_ctors) = [] ->
  ideclE.(ind_projs) = [] ->
  ideclE.(ind_sort) = idecl.(PCUICAst.PCUICEnvironment.ind_sort) ->
  PElimLookup.consistent_instance_ext ΣE mibE.(ind_universes) u ->
  PElimLookup.consistent_instance_ext ΣE mibE.(ind_universes) u' ->
  PCUICEquality.cmp_universe_instance_variance
    (compare_universe (PCUICAst.PCUICLookup.global_ext_constraints Σ) Conv) variance u u' ->
  PElimEnvTyping.ctx_inst (PElimTyping.typing scheme ΣE) ΓE argsE (List.rev (ind_telescope mibE ideclE u)) ->
  PElimEnvTyping.ctx_inst (PElimTyping.typing scheme ΣE) ΓE argsE' (List.rev (ind_telescope mibE ideclE u')) ->
  All2 PCUICCumulativitySpec.up_shape args args' ->
  map_option_out (map trans args) = Some argsE ->
  map_option_out (map trans args') = Some argsE' ->
  PCUICAst.PCUICLookup.wf_sort Σ upper ->
  leq_sort (PCUICAst.PCUICLookup.global_ext_constraints Σ)
    (subst_instance_sort u idecl.(PCUICAst.PCUICEnvironment.ind_sort)) upper ->
  compare_sort (PCUICAst.PCUICLookup.global_ext_constraints Σ) Conv
    (subst_instance_sort u' idecl.(PCUICAst.PCUICEnvironment.ind_sort)) upper ->
  comp_witness Γ
    (PCUICAst.tUp (subst_instance_sort u idecl.(PCUICAst.PCUICEnvironment.ind_sort))
      upper (PCUICAst.tInd ind u args))
    (PCUICAst.tInd ind u' args') (PCUICAst.tSort upper).
Proof.
  intros context_at local declared variance_at movable telescope index_count finite empty emptyE
    projectionsE sort_at instance instance' instances instantiated instantiated' shape
    arguments_at arguments_at' wf_upper leq equal.
  pose proof (translate_empty_ind_movable _ _ _ _ _ _ _ _ _ telescope index_count
    finite empty emptyE projectionsE movable) as movableE.
  pose proof (translate_argument_lifts _ _ _ _ _ _ _ _ shape arguments_at arguments_at') as shapeE.
  exists ΓE,
    (tUp (subst_instance_sort u idecl.(PCUICAst.PCUICEnvironment.ind_sort)) upper (tInd ind u argsE)),
    (tInd ind u' argsE'), (tSort upper).
  split; [exact context_at|].
  split; [cbn [translate_term bind option_monad]; now rw arguments_at|].
  split; [cbn [translate_term bind option_monad]; now rw arguments_at'|].
  split; [reflexivity|].
  rw -sort_at. eapply PElimCumulativitySpec.conv_up_Ind with (v := variance); try eassumption.
  - change (PElimCumulativitySpec.cmp_universe_instance_variance
      (compare_universe (PElimLookup.global_ext_constraints ΣE) Conv) variance u u').
    rw -same_constraints.
    unfold PCUICEquality.cmp_universe_instance_variance in instances.
    unfold PElimCumulativitySpec.cmp_universe_instance_variance.
    clear -instances. induction instances; constructor; trivial.
    destruct x; assumption.
  - now apply sort_well_formed.
  - now rw sort_at -same_constraints.
  - now rw sort_at -same_constraints.
Qed.

End LiftComparison.

Section BoundedTyping.
Import PCUICCumulSize.
Context {cf : checker_flags} {gc : PCUICGuard.GuardChecker}.
Context (scheme : PElimEliminators.induction_hypothesis_scheme).
Context (translate_case : PElimEnvironment.global_env_ext ->
  case_info -> translated_predicate -> PElimAst.term ->
  list (list aname * PElimAst.term) -> option PElimAst.term).
Context (translate_fix translate_cofix : PElimEnvironment.global_env_ext ->
  BasicAst.mfixpoint sort PCUICAst.term -> nat -> option PElimAst.term).
Context (Σ : PCUICAst.PCUICEnvironment.global_env_ext) (ΣE : global_env_ext).

Local Abbreviation trans := (translate_term translate_case translate_fix translate_cofix ΣE).
Local Abbreviation trans_context := (translate_context translate_case translate_fix translate_cofix ΣE).
Local Abbreviation typing_witness := (translated_typing scheme
  translate_case translate_fix translate_cofix ΣE).

Local Abbreviation source_typing := (PCUICTyping.typing Σ).
Local Abbreviation source_comparison := (PCUICCumulativitySpec.convSpec0 PCUICTyping.typing Σ).

Context (same_constraints :
  PCUICAst.PCUICLookup.global_ext_constraints Σ = PElimLookup.global_ext_constraints ΣE).
Context (sort_well_formed : forall s, PCUICAst.PCUICLookup.wf_sort Σ s -> wf_sort ΣE s).
Context (trans_lift : forall n k t tE, trans t = Some tE ->
  trans (PCUICAst.lift n k t) = Some (lift n k tE)).
Context (trans_subst_one : forall b bE t tE, trans b = Some bE -> trans t = Some tE ->
  trans (PCUICAst.subst [b] 0 t) = Some (subst [bE] 0 tE)).

Context (trans_instance : forall u t tE, trans t = Some tE ->
  trans (PCUICAst.subst_instance_constr u t) = Some (subst_instance u tE)).
Context (instance_consistent : forall univs u,
  PCUICAst.PCUICLookup.consistent_instance_ext Σ univs u ->
  PElimLookup.consistent_instance_ext ΣE univs u).
Context (same_retroknowledge :
  ΣE.1.(retroknowledge) = Σ.1.(PCUICAst.PCUICEnvironment.retroknowledge)).
Context (constant_declaration : forall kn constant,
  PCUICAst.PCUICLookup.declared_constant Σ.1 kn constant ->
  ∑ constantE, PElimLookup.declared_constant ΣE.1 kn constantE ×
    constantE.(cst_universes) = constant.(PCUICAst.PCUICEnvironment.cst_universes) ×
    DeclarationTranslation.translate_constant_body (fun _ => trans) constant = Some constantE ×
    trans constant.(PCUICAst.PCUICEnvironment.cst_type) = Some constantE.(cst_type)).
Context (inductive_declaration : forall ind u mib idecl,
  PCUICAst.PCUICLookup.declared_inductive Σ.1 ind mib idecl ->
  ∑ mibE ideclE, PElimLookup.declared_inductive ΣE.1 ind mibE ideclE ×
    mibE.(ind_universes) = mib.(PCUICAst.PCUICEnvironment.ind_universes) ×
    ideclE.(ind_sort) = idecl.(PCUICAst.PCUICEnvironment.ind_sort) ×
    trans_context (List.rev (PCUICCumulativitySpec.ind_telescope mib idecl u)) =
      Some (List.rev (ind_telescope mibE ideclE u))).
Context (trans_telescope_subst : forall b bE Δ ΔE,
  trans b = Some bE -> trans_context Δ = Some ΔE ->
  trans_context (PCUICAst.PCUICEnvironment.subst_telescope [b] 0 Δ) =
    Some (subst_telescope [bE] 0 ΔE)).

Local Abbreviation smaller_typing bound := (forall Γ t A
    (derivation : source_typing Γ t A),
  typing_size' derivation < bound -> typing_witness Γ t A).
(** The typing rule supplies translations of both types before asking the
    conversion argument to compare them. *)
Definition bounded_conversion_translation (bound : nat) := forall Γ ΓE left leftE right rightE A AE,
  trans_context Γ = Some ΓE ->
  trans left = Some leftE -> trans right = Some rightE -> trans A = Some AE ->
  forall (comparison : source_comparison Γ left right A),
  conv_size comparison < bound ->
  PElimCumulativitySpec.convSpec0 scheme
    (PElimTyping.typing scheme) ΣE ΓE leftE rightE AE.

Local Abbreviation comparison_unused := (fun (_ : PCUICAst.PCUICEnvironment.context)
  (_ _ _ : PCUICAst.term) => unit).
Local Abbreviation comparison_unused_IH := (fun _ _ _ _ _ _ => tt).

Context (constructor_absent : forall pair mib idecl cdecl,
  PCUICAst.PCUICLookup.declared_constructor Σ.1 pair mib idecl cdecl -> False).
Context (fix_rejected : forall Γ mfix, PCUICGuard.fix_guard Σ Γ mfix -> False).
Context (cofix_rejected : forall Γ mfix, PCUICGuard.cofix_guard Σ Γ mfix -> False).

Local Abbreviation conjoined_typing :=
  (fun (_ : PCUICAst.PCUICEnvironment.global_env_ext) Γ t A =>
    source_typing Γ t A × typing_witness Γ t A).
Local Abbreviation conjoined_context :=
  (fun (_ : PCUICAst.PCUICEnvironment.global_env_ext) Γ =>
    PCUICAst.PCUICEnvTyping.All_local_env
      (PCUICAst.PCUICEnvTyping.lift_typing1
        (conjoined_typing Σ)) Γ).

(** The nested source checks retain their syntax side conditions and carry a
    translated judgment for every typing premise the case handler may use. *)
Context (case_translation_typing : forall Γ ci p scrutinee branches indices ps mib idecl,
  let predctx := PCUICCases.case_predicate_context ci.(ci_ind) mib idecl p in
  let motive := PCUICCumulativitySpec.case_motive predctx p in
  PCUICAst.PCUICLookup.declared_inductive Σ.1 ci.(ci_ind) mib idecl ->
  typing_witness (app_context Γ predctx)
    p.(PCUICAst.preturn) (PCUICAst.tSort ps) ->
  typing_witness Γ scrutinee
    (PCUICAst.tInd ci.(ci_ind) p.(PCUICAst.puinst) (p.(PCUICAst.pparams) ++ indices)) ->
  PCUICCumulativitySpec.case_side_conditions conjoined_context conjoined_typing
    Σ Γ ci p ps mib idecl indices predctx ->
  PCUICCumulativitySpec.case_branch_typing conjoined_context conjoined_typing
    Σ Γ ci p ps mib idecl motive branches ->
  conjoined_typing Σ Γ (PCUICCumulativitySpec.case_type predctx p indices scrutinee)
    (PCUICAst.tSort ps) ->
  typing_witness Γ (PCUICAst.tCase ci p scrutinee branches)
    (PCUICCumulativitySpec.case_type predctx p indices scrutinee)).

Lemma translation_typing_step Γ t A (derivation : source_typing Γ t A) :
  bounded_conversion_translation (typing_size' derivation) ->
  smaller_typing (typing_size' derivation) ->
  typing_witness Γ t A.
Proof.
  intros conversion_translation typingIH.
  revert conversion_translation.
  unfold bounded_conversion_translation.
  destruct derivation as
    [Σ Γ n declaration local selected
    |Σ Γ s local valid
    |Σ Γ na A B sA sB binder sortedB
    |Σ Γ na A t B sA sB binder sortedB typed
    |Σ Γ na value A body B s sB binder sortedB typed
    |Σ Γ f na A B sA sB arg binder sortedB typedF typedArg
    |Σ Γ kn u constant local declared valid
    |Σ Γ ind u args mib idecl local declared valid arguments
    |Σ Γ ind i u args mib idecl cdecl local declared valid arguments
    |Σ Γ ci p scrutinee branches indices ps mib idecl predctx motive declared sorted_motive
      typed_scrutinee side branch_checks sorted_result
    |Σ Γ projection scrutinee u mib idecl cdecl pdecl args s declared valid typed_scrutinee
      parameters arguments sorted compares
    |Σ Γ mfix focus declaration local accepted selected types bodies syntax obligations
    |Σ Γ mfix focus declaration local accepted selected types bodies syntax
    |Σ Γ primitive prim_ty constant local registered declared invariants payload
    |Σ Γ t A B s typed sorted compared
    |Σ Γ A s s' sorted valid related
    |Σ Γ t A s s' typed sorted valid related
    |Σ Γ t A s s' typed sorted valid related
    |Σ Γ na sA sB A B s s' sT sU f typed sorted conclusion relevant valid related raised
    |Σ Γ key value md view local found].
  all: intros conversion_translation; cbn [typing_size'] in typingIH, conversion_translation.
  - edestruct (translation_local_context scheme
      translate_case translate_fix translate_cofix Σ ΣE Γ) as [ΓE [context_at formed]].
    { eapply (wfl_conj Σ typing_witness comparison_unused _ typingIH comparison_unused_IH local). lia. }
    eapply translation_rel_typing; try eassumption. apply trans_lift.
  - edestruct (translation_local_context scheme
      translate_case translate_fix translate_cofix Σ ΣE Γ) as [ΓE [context_at formed]].
    { eapply (wfl_conj Σ typing_witness comparison_unused _ typingIH comparison_unused_IH local). lia. }
    eapply translation_sort_typing; try eassumption. now apply sort_well_formed.
  - assert (witness : typing_witness Γ A (PCUICAst.tSort sA)).
    { destruct binder as [binder_unit [q [sortedA [[recorded relevance]]]]].
      cbn in recorded. subst q. apply (typingIH _ _ _ sortedA). cbn. lia. }
    destruct (translation_comparison_assumption _ _ _ _ _ _ _ _ _ _ binder witness)
      as [ΓE [AE [context_at [domain_at [extended_at binderE]]]]].
    destruct (translated_typing_at_context _ _ _ _ _ _ _ _ _ extended_at
      (typingIH _ _ _ sortedB ltac:(lia))) as [BE [sortE [codomain_at [sort_at sortedBE]]]].
    cbn in sort_at. injection sort_at as <-.
    exists ΓE, (tProd na sA sB AE BE), (tSort (Sort.sort_of_product sA sB)).
    split; [exact context_at|]. split; [cbn; now rw domain_at codomain_at|].
    split; [reflexivity|]. now apply PElimTyping.type_Prod.
  - assert (witness : typing_witness Γ A (PCUICAst.tSort sA)).
    { destruct binder as [binder_unit [q [sortedA [[recorded relevance]]]]].
      cbn in recorded. subst q. apply (typingIH _ _ _ sortedA). cbn. lia. }
    destruct (translation_comparison_assumption _ _ _ _ _ _ _ _ _ _ binder witness)
      as [ΓE [AE [context_at [domain_at [extended_at binderE]]]]].
    destruct (translated_typing_at_context _ _ _ _ _ _ _ _ _ extended_at
      (typingIH _ _ _ sortedB ltac:(lia))) as [BE [sortE [codomain_at [sort_at sortedBE]]]].
    destruct (translated_typing_at_context _ _ _ _ _ _ _ _ _ extended_at
      (typingIH _ _ _ typed ltac:(lia))) as [tE [BE' [body_at [codomain_at' typedE]]]].
    cbn in sort_at. injection sort_at as <-.
    rw codomain_at in codomain_at'. injection codomain_at' as <-.
    exists ΓE, (tLambda na sA sB AE BE tE), (tProd na sA sB AE BE).
    split; [exact context_at|]. split; [cbn; now rw domain_at codomain_at body_at|].
    split; [cbn; now rw domain_at codomain_at|]. now apply PElimTyping.type_Lambda.
  - assert (value_witness : typing_witness Γ value A).
    { destruct binder as [typed_value [q [sortedA [[recorded relevance]]]]].
      apply (typingIH _ _ _ typed_value). cbn. lia. }
    assert (domain_witness : typing_witness Γ A (PCUICAst.tSort s)).
    { destruct binder as [typed_value [q [sortedA [[recorded relevance]]]]].
      cbn in recorded. subst q. apply (typingIH _ _ _ sortedA). cbn. lia. }
    destruct domain_witness as [ΓE [AE [sortE [context_at [domain_at [sort_at sortedAE]]]]]].
    cbn in sort_at. injection sort_at as <-.
    destruct (translated_typing_at_context _ _ _ _ _ _ _ _ _ context_at value_witness)
      as [valueE [AE' [value_at [domain_at' typed_valueE]]]].
    rw domain_at in domain_at'. injection domain_at' as <-.
    assert (extended_at : trans_context (PCUICAst.PCUICEnvironment.vdef na s value A :: Γ) =
      Some (vdef na s valueE AE :: ΓE)).
    { change ((let* ΔE := trans_context Γ in
        let* declarationE := DeclarationTranslation.translate_decl
          (fun _ => trans) (0 + #|Γ|) (PCUICAst.PCUICEnvironment.vdef na s value A) in
        Some (declarationE :: ΔE)) = Some (vdef na s valueE AE :: ΓE)).
      rw context_at. unfold DeclarationTranslation.translate_decl. cbn. now rw domain_at value_at. }
    destruct (translated_typing_at_context _ _ _ _ _ _ _ _ _ extended_at
      (typingIH _ _ _ sortedB ltac:(lia))) as [BE [sE [codomain_at [sort_at sortedBE]]]].
    destruct (translated_typing_at_context _ _ _ _ _ _ _ _ _ extended_at
      (typingIH _ _ _ typed ltac:(lia))) as [bodyE [BE' [body_at [codomain_at' typedE]]]].
    cbn in sort_at. injection sort_at as <-.
    rw codomain_at in codomain_at'. injection codomain_at' as <-.
    exists ΓE, (tLetIn na s valueE AE bodyE BE), (subst [valueE] 0 BE).
    split; [exact context_at|]. split; [cbn; now rw domain_at value_at codomain_at body_at|].
    split; [now apply trans_subst_one|].
    eapply PElimTyping.type_LetIn; try eassumption.
    eapply translation_definition_sorting with (Σ := Σ) (Γ := Γ) (value := value) (ty := A);
      eassumption.
  - assert (witness : typing_witness Γ A (PCUICAst.tSort sA)).
    { destruct binder as [binder_unit [q [sortedA [[recorded relevance]]]]].
      cbn in recorded. subst q. apply (typingIH _ _ _ sortedA). cbn. lia. }
    destruct (translation_comparison_assumption _ _ _ _ _ _ _ _ _ _ binder witness)
      as [ΓE [AE [context_at [domain_at [extended_at binderE]]]]].
    destruct (translated_typing_at_context _ _ _ _ _ _ _ _ _ extended_at
      (typingIH _ _ _ sortedB ltac:(lia))) as [BE [sortE [codomain_at [sort_at sortedBE]]]].
    destruct (translated_typing_at_context _ _ _ _ _ _ _ _ _ context_at
      (typingIH _ _ _ typedF ltac:(lia))) as [fE [prodE [fn_at [prod_at typedFE]]]].
    destruct (translated_typing_at_context _ _ _ _ _ _ _ _ _ context_at
      (typingIH _ _ _ typedArg ltac:(lia))) as [argE [AE' [arg_at [domain_at' typedArgE]]]].
    cbn in sort_at, prod_at. injection sort_at as <-.
    rw domain_at codomain_at in prod_at. injection prod_at as <-.
    rw domain_at in domain_at'. injection domain_at' as <-.
    exists ΓE, (tApp na sA sB AE BE fE argE), (subst [argE] 0 BE).
    split; [exact context_at|]. split; [cbn; now rw domain_at codomain_at fn_at arg_at|].
    split; [now apply trans_subst_one|]. now apply PElimTyping.type_App.
  - edestruct (translation_local_context scheme
      translate_case translate_fix translate_cofix Σ ΣE Γ) as [ΓE [context_at formed]].
    { eapply (wfl_conj Σ typing_witness comparison_unused _ typingIH comparison_unused_IH local). lia. }
    destruct (constant_declaration _ _ declared)
      as [constantE [declaredE [univs [constant_at type_at]]]].
    eapply translation_constant_typing; try eassumption.
    + rw univs. now apply instance_consistent.
    + now apply trans_instance.
  - edestruct (translation_local_context scheme
      translate_case translate_fix translate_cofix Σ ΣE Γ) as [ΓE [context_at formed]].
    { eapply (wfl_conj Σ typing_witness comparison_unused _ typingIH comparison_unused_IH local). lia. }
    destruct (inductive_declaration _ u _ _ declared)
      as [mibE [ideclE [declaredE [univs [same_sort telescope_at]]]]].
    assert (arguments_with_translation : PCUICAst.PCUICEnvTyping.ctx_inst
      (fun Δ t ty => source_typing Δ t ty × typing_witness Δ t ty)
      Γ args (List.rev (PCUICCumulativitySpec.ind_telescope mib idecl u))).
    { eapply (ctx_inst_conj Σ typing_witness comparison_unused _ typingIH comparison_unused_IH arguments). lia. }
    assert (argument_translation : forall t ty,
      (source_typing Γ t ty × typing_witness Γ t ty) ->
      ∑ tE tyE, trans t = Some tE × trans ty = Some tyE ×
        PElimTyping.typing scheme ΣE ΓE tE tyE).
    { intros t ty [_ translated]. eapply translated_typing_at_context; eassumption. }
    destruct (translate_ctx_inst translate_case translate_fix translate_cofix ΣE _ _ Γ ΓE
      argument_translation trans_telescope_subst _ _ _ arguments_with_translation telescope_at)
      as [argsE [args_at instantiated]].
    eapply translation_inductive_typing; try eassumption.
    + rw univs. now apply instance_consistent.
    + now rw same_sort.
  - exfalso. eapply constructor_absent; exact declared.
  - eapply case_translation_typing with (mib := mib) (idecl := idecl) (ps := ps).
    + exact declared.
    + apply (typingIH _ _ _ sorted_motive). apply Nat.lt_succ_r.
      do 2 (eapply Nat.le_trans; [|apply Nat.le_max_r]).
      apply Nat.le_max_l.
    + apply (typingIH _ _ _ typed_scrutinee). apply Nat.lt_succ_r.
      do 3 (eapply Nat.le_trans; [|apply Nat.le_max_r]).
      apply Nat.le_max_l.
    + eapply (csc_conj Σ typing_witness comparison_unused _ typingIH comparison_unused_IH side). apply Nat.lt_succ_r.
      apply Nat.le_max_l.
    + eapply (cbt_conj Σ typing_witness comparison_unused _ typingIH comparison_unused_IH branch_checks). apply Nat.lt_succ_r.
      do 1 (eapply Nat.le_trans; [|apply Nat.le_max_r]).
      apply Nat.le_max_l.
    + split; [exact sorted_result|].
      apply (typingIH _ _ _ sorted_result). apply Nat.lt_succ_r.
      do 3 (eapply Nat.le_trans; [|apply Nat.le_max_r]).
      apply Nat.le_max_r.
  - exfalso. eapply constructor_absent. exact (proj1 declared).
  - exfalso. eapply fix_rejected; exact accepted.
  - exfalso. eapply cofix_rejected; exact accepted.
  - edestruct (translation_local_context scheme
      translate_case translate_fix translate_cofix Σ ΣE Γ) as [ΓE [context_at formed]].
    { eapply (wfl_conj Σ typing_witness comparison_unused _ typingIH comparison_unused_IH local). lia. }
    destruct (constant_declaration _ _ declared)
      as [constantE [declaredE [univs [constant_at type_at]]]].
    assert (payload_and_translation : PCUICCumulativitySpec.primitive_typing_hyps
      (fun _ Δ t ty => source_typing Δ t ty × typing_witness Δ t ty) Σ Γ primitive).
    { eapply (prim_hyps_conj Σ typing_witness comparison_unused _ typingIH comparison_unused_IH payload). lia. }
    assert (payload_translation : PCUICCumulativitySpec.primitive_typing_hyps
      (fun _ => typing_witness) Σ Γ primitive).
    { eapply (prim_hyps_conj_impl Σ typing_witness payload_and_translation); eauto. }
    eapply translation_primitive_typing; try eassumption.
    + eapply translation_primitive_registration; eassumption.
    + eapply translation_primitive_invariants; eassumption.
  - destruct (typingIH _ _ _ typed ltac:(lia))
      as [ΓE [tE [AE [context_at [term_at [left_at typedE]]]]]].
    destruct (translated_typing_at_context _ _ _ _ _ _ _ _ _ context_at
      (typingIH _ _ _ sorted ltac:(lia))) as [BE [sE [right_at [sort_at sortedE]]]].
    cbn in sort_at. injection sort_at as <-.
    exists ΓE, tE, BE. split; [exact context_at|]. split; [exact term_at|].
    split; [exact right_at|]. eapply PElimTyping.type_Conv; try eassumption.
    exact (conversion_translation Γ ΓE A AE B BE (PCUICAst.tSort s) (tSort s)
      context_at left_at right_at eq_refl compared ltac:(lia)).
  - destruct (typingIH _ _ _ sorted ltac:(lia))
      as [ΓE [AE [sortE [context_at [term_at [sort_at typedE]]]]]].
    cbn in sort_at. injection sort_at as <-.
    exists ΓE, (tUp s s' AE), (tSort s'). split; [exact context_at|].
    cbn [translate_term bind option_monad]. rewrite term_at.
    split; [reflexivity|]. split; [reflexivity|].
    eapply type_Up; [exact typedE|now apply sort_well_formed|now rewrite <- same_constraints].
  - destruct (typingIH _ _ _ typed ltac:(lia))
      as [ΓE [tE [AE [context_at [term_at [type_at typedE]]]]]].
    destruct (translated_typing_at_context _ _ _ _ _ _ _ _ _ context_at
      (typingIH _ _ _ sorted ltac:(lia))) as [AE' [sortE [type_at' [sort_at sortedE]]]].
    rewrite type_at in type_at'. injection type_at' as <-.
    cbn in sort_at. injection sort_at as <-.
    exists ΓE, tE, (tUp s s' AE). split; [exact context_at|].
    split; [exact term_at|]. split.
    + cbn [translate_term bind option_monad]. now rewrite type_at.
    + eapply type_Raise; try eassumption; [now apply sort_well_formed|now rewrite <- same_constraints].
  - destruct (typingIH _ _ _ sorted ltac:(lia))
      as [ΓE [AE [sortE [context_at [type_at [sort_at sortedE]]]]]].
    cbn in sort_at. injection sort_at as <-.
    destruct (translated_typing_at_context _ _ _ _ _ _ _ _ _ context_at
      (typingIH _ _ _ typed ltac:(lia))) as [tE [liftE [term_at [lift_at typedE]]]].
    cbn [translate_term bind option_monad] in lift_at.
    rewrite type_at in lift_at. injection lift_at as <-.
    exists ΓE, tE, AE. split; [exact context_at|].
    split; [exact term_at|]. split; [exact type_at|].
    eapply type_Lower; try eassumption; [now apply sort_well_formed|now rewrite <- same_constraints].
  - destruct (typingIH _ _ _ typed ltac:(lia))
      as [ΓE [fE [TE [context_at [term_at [type_at typedE]]]]]].
    destruct (translated_typing_at_context _ _ _ _ _ _ _ _ _ context_at
      (typingIH _ _ _ sorted ltac:(lia))) as [TE' [sortE [type_at' [sort_at sortedE]]]].
    rewrite type_at in type_at'. injection type_at' as <-.
    cbn in sort_at. injection sort_at as <-.
    destruct (translated_typing_at_context _ _ _ _ _ _ _ _ _ context_at
      (typingIH _ _ _ raised ltac:(lia))) as [raisedE [sortE [raised_at [sort_at raised_typed]]]].
    cbn in sort_at. injection sort_at as <-.
    cbn [translate_term bind option_monad] in type_at.
    destruct (trans A) as [AE|] eqn:domain_at; [|discriminate].
    destruct (trans B) as [BE|] eqn:codomain_at; [|discriminate].
    injection type_at as <-.
    destruct (translate_arity_lift _ _ _ _ _ _ s s' conclusion codomain_at)
      as [end_sort [rel [prod_sort lift_at]]].
    cbn [PCUICAst.arity_up translate_term bind option_monad] in raised_at.
    rw domain_at lift_at prod_sort in raised_at. injection raised_at as <-.
    exists ΓE, (tUpA (tProd na sA sB AE BE) s' fE),
      (arity_up (tProd na sA sB AE BE) s').
    split; [exact context_at|]. split.
    + cbn [translate_term bind option_monad]. now rw domain_at codomain_at term_at.
    + split.
      * cbn [PCUICAst.arity_up arity_up translate_term bind option_monad].
        now rw domain_at lift_at prod_sort.
      * eapply type_UpA; try eassumption.
        -- cbn [PCUICAst.arity_relevant arity_relevant] in *. now rewrite <- rel.
        -- now apply sort_well_formed.
        -- now rewrite <- same_constraints.
  - exfalso. destruct view as [idecl zero next body_at header ctors_at zero_empty next_view].
    apply (constructor_absent (mkInd key 0, 0) md idecl zero).
    split; [split|].
    + eapply PCUICTyping.declared_minductive_from_gen; exact found.
    + exact body_at.
    + cbn. now rewrite ctors_at.

Qed.
End BoundedTyping.

Section Reduction.
Context {cf : checker_flags} {gc : PCUICGuard.GuardChecker}.
Context (scheme : PElimEliminators.induction_hypothesis_scheme).
Context (translate_case : PElimEnvironment.global_env_ext ->
  case_info -> translated_predicate -> PElimAst.term ->
  list (list aname * PElimAst.term) -> option PElimAst.term).
Context (translate_fix translate_cofix : PElimEnvironment.global_env_ext ->
  BasicAst.mfixpoint sort PCUICAst.term -> nat -> option PElimAst.term).
Context (Σ : PCUICAst.PCUICEnvironment.global_env_ext) (ΣE : global_env_ext).

Local Abbreviation trans := (translate_term translate_case translate_fix translate_cofix ΣE).
Local Abbreviation trans_context := (translate_context translate_case translate_fix translate_cofix ΣE).
Local Abbreviation typing_witness := (translated_typing scheme
  translate_case translate_fix translate_cofix ΣE).
Local Abbreviation comparison_witness := (translated_comparison scheme
  translate_case translate_fix translate_cofix ΣE).

Context (trans_subst_one : forall b bE t tE, trans b = Some bE -> trans t = Some tE ->
  trans (PCUICAst.subst [b] 0 t) = Some (subst [bE] 0 tE)).

Lemma translation_beta_step Γ na A t a B sA sB na' A' B' sA' sB' :
  PCUICAst.PCUICEnvTyping.lift_typing PCUICTyping.typing Σ Γ (j_vass_s na A sA) ->
  typing_witness Γ A (PCUICAst.tSort sA) ->
  typing_witness (PCUICAst.PCUICEnvironment.vass na sA A :: Γ) B (PCUICAst.tSort sB) ->
  typing_witness (PCUICAst.PCUICEnvironment.vass na sA A :: Γ) t B ->
  typing_witness Γ a A ->
  typing_witness Γ (PCUICAst.tLambda na' sA' sB' A' B' t) (PCUICAst.tProd na sA sB A B) ->
  comparison_witness Γ
    (PCUICAst.tApp na sA sB A B (PCUICAst.tLambda na' sA' sB' A' B' t) a)
    (PCUICAst.subst [a] 0 t) (PCUICAst.subst [a] 0 B).
Proof.
  intros binder [ΓE [AE [sE [context_at [domain_at [sort_at sortedAE]]]]]]
    sorted_body typed_body typed_argument typed_lambda.
  cbn in sort_at. injection sort_at as <-.
  destruct (translated_typing_at_context _ _ _ _ _ _ _ _ _ context_at typed_argument)
    as [argE [AE' [arg_at [domain_at' typed_argE]]]].
  rw domain_at in domain_at'. injection domain_at' as <-.
  assert (extended_at : trans_context (PCUICAst.PCUICEnvironment.vass na sA A :: Γ) =
    Some (vass na sA AE :: ΓE)).
  { change ((let* ΔE := trans_context Γ in
      let* declarationE := DeclarationTranslation.translate_decl
        (fun _ => trans) (0 + #|Γ|) (PCUICAst.PCUICEnvironment.vass na sA A) in
      Some (declarationE :: ΔE)) = Some (vass na sA AE :: ΓE)).
    rw context_at. unfold DeclarationTranslation.translate_decl. cbn. now rw domain_at. }
  destruct (translated_typing_at_context _ _ _ _ _ _ _ _ _ extended_at sorted_body)
    as [BE [sE [codomain_at [sort_at sortedBE]]]].
  cbn in sort_at. injection sort_at as <-.
  destruct (translated_typing_at_context _ _ _ _ _ _ _ _ _ extended_at typed_body)
    as [bodyE [BE' [body_at [codomain_at' typed_bodyE]]]].
  rw codomain_at in codomain_at'. injection codomain_at' as <-.
  destruct (translated_typing_at_context _ _ _ _ _ _ _ _ _ context_at typed_lambda)
    as [lambdaE [productE [lambda_at [product_at typed_lambdaE]]]].
  cbn [translate_term bind option_monad] in lambda_at, product_at.
  rw domain_at codomain_at in product_at. injection product_at as <-.
  destruct (trans A') as [AE'|] eqn:lambda_domain; [|discriminate].
  destruct (trans B') as [BE'|] eqn:lambda_codomain; [|discriminate].
  rw body_at in lambda_at. injection lambda_at as <-.
  exists ΓE, (tApp na sA sB AE BE (tLambda na' sA' sB' AE' BE' bodyE) argE),
    (subst [argE] 0 bodyE), (subst [argE] 0 BE).
  split; [exact context_at|].
  split; [cbn [translate_term bind option_monad];
    now rw domain_at codomain_at lambda_domain lambda_codomain body_at arg_at|].
  split; [now apply trans_subst_one|].
  split; [now apply trans_subst_one|].
  apply PElimCumulativitySpec.conv_beta; try assumption.
  eapply translation_assumption_sorting with (Σ := Σ) (Γ := Γ) (A := A); eassumption.
Qed.

Lemma translation_zeta_step Γ na A t a B sA sB :
  PCUICAst.PCUICEnvTyping.lift_typing PCUICTyping.typing Σ Γ
    (Judge (Some a) A (Some sA) (Some na.(binder_relevance))) ->
  typing_witness Γ A (PCUICAst.tSort sA) ->
  typing_witness Γ a A ->
  typing_witness (PCUICAst.PCUICEnvironment.vdef na sA a A :: Γ) t B ->
  typing_witness (PCUICAst.PCUICEnvironment.vdef na sA a A :: Γ) B (PCUICAst.tSort sB) ->
  comparison_witness Γ (PCUICAst.tLetIn na sA a A t B)
    (PCUICAst.subst [a] 0 t) (PCUICAst.subst [a] 0 B).
Proof.
  intros binder [ΓE [AE [sE [context_at [domain_at [sort_at sortedAE]]]]]]
    typed_value typed_body sorted_body.
  cbn in sort_at. injection sort_at as <-.
  destruct (translated_typing_at_context _ _ _ _ _ _ _ _ _ context_at typed_value)
    as [valueE [AE' [value_at [domain_at' typed_valueE]]]].
  rw domain_at in domain_at'. injection domain_at' as <-.
  assert (extended_at : trans_context (PCUICAst.PCUICEnvironment.vdef na sA a A :: Γ) =
    Some (vdef na sA valueE AE :: ΓE)).
  { change ((let* ΔE := trans_context Γ in
      let* declarationE := DeclarationTranslation.translate_decl
        (fun _ => trans) (0 + #|Γ|) (PCUICAst.PCUICEnvironment.vdef na sA a A) in
      Some (declarationE :: ΔE)) = Some (vdef na sA valueE AE :: ΓE)).
    rw context_at. unfold DeclarationTranslation.translate_decl. cbn. now rw domain_at value_at. }
  destruct (translated_typing_at_context _ _ _ _ _ _ _ _ _ extended_at sorted_body)
    as [BE [sE [codomain_at [sort_at sortedBE]]]].
  cbn in sort_at. injection sort_at as <-.
  destruct (translated_typing_at_context _ _ _ _ _ _ _ _ _ extended_at typed_body)
    as [bodyE [BE' [body_at [codomain_at' typed_bodyE]]]].
  rw codomain_at in codomain_at'. injection codomain_at' as <-.
  eapply translation_zeta; try eassumption.
  - now eapply trans_subst_one.
  - now eapply trans_subst_one.
  - eapply translation_definition_sorting with (Σ := Σ) (Γ := Γ) (value := a) (ty := A);
      eassumption.
Qed.

Lemma translation_delta_step Γ kn u constant constantE body :
  (forall t, trans (PCUICAst.subst_instance_constr u t) =
    option_map (PElimAst.subst_instance_constr u) (trans t)) ->
  PElimLookup.declared_constant ΣE.1 kn constantE ->
  DeclarationTranslation.translate_constant_body (fun _ => trans) constant = Some constantE ->
  constant.(PCUICAst.PCUICEnvironment.cst_body) = Some body ->
  typing_witness Γ (PCUICAst.tConst kn u)
    (PCUICAst.subst_instance_constr u constant.(PCUICAst.PCUICEnvironment.cst_type)) ->
  comparison_witness Γ (PCUICAst.tConst kn u)
    (PCUICAst.subst_instance_constr u body)
    (PCUICAst.subst_instance_constr u constant.(PCUICAst.PCUICEnvironment.cst_type)).
Proof.
  intros naturality declared translated has_body
    [ΓE [constant_termE [AE [context_at [constant_at [type_at typed]]]]]].
  change (Some (PElimAst.tConst kn u) = Some constant_termE) in constant_at.
  injection constant_at as <-.
  eapply translation_delta; eassumption.
Qed.

Lemma translated_constant_quotient_tag constant constantE :
  DeclarationTranslation.translate_constant_body (fun _ => trans) constant = Some constantE ->
  constantE.(cst_quot) = constant.(PCUICAst.PCUICEnvironment.cst_quot).
Proof.
  unfold DeclarationTranslation.translate_constant_body.
  destruct (trans constant.(PCUICAst.PCUICEnvironment.cst_type)); [|discriminate].
  destruct constant.(PCUICAst.PCUICEnvironment.cst_body) as [body|].
  - cbn. destruct (trans body); [|discriminate]. intro translated.
    injection translated as <-. reflexivity.
  - intro translated. injection translated as <-. reflexivity.
Qed.
End Reduction.

Section JointPreservation.
Import PCUICCumulSize.
Context {cf : checker_flags} {gc : PCUICGuard.GuardChecker}.
Context (scheme : PElimEliminators.induction_hypothesis_scheme).
Context (translate_case : PElimEnvironment.global_env_ext ->
  case_info -> translated_predicate -> PElimAst.term ->
  list (list aname * PElimAst.term) -> option PElimAst.term).
Context (translate_fix translate_cofix : PElimEnvironment.global_env_ext ->
  BasicAst.mfixpoint sort PCUICAst.term -> nat -> option PElimAst.term).
Context (Σ : PCUICAst.PCUICEnvironment.global_env_ext) (ΣE : global_env_ext).

Local Abbreviation trans := (translate_term translate_case translate_fix translate_cofix ΣE).
Local Abbreviation trans_context := (translate_context translate_case translate_fix translate_cofix ΣE).
Local Abbreviation typing_witness := (translated_typing scheme
  translate_case translate_fix translate_cofix ΣE).
Local Abbreviation comparison_witness := (translated_comparison scheme
  translate_case translate_fix translate_cofix ΣE).
Local Abbreviation source_typing := (PCUICTyping.typing Σ).
Local Abbreviation source_comparison := (PCUICCumulativitySpec.convSpec0 PCUICTyping.typing Σ).
Local Abbreviation smaller_typing bound := (forall Γ t A
    (derivation : source_typing Γ t A),
  typing_size' derivation < bound -> typing_witness Γ t A).
Local Abbreviation smaller_comparison bound := (forall Γ t u A
    (derivation : source_comparison Γ t u A),
  conv_size derivation < bound -> comparison_witness Γ t u A).

(** Identify the translations fixed by the caller with those in a comparison witness. *)
Lemma translated_comparison_at_terms Γ ΓE t tE u uE A AE :
  trans_context Γ = Some ΓE ->
  trans t = Some tE -> trans u = Some uE -> trans A = Some AE ->
  comparison_witness Γ t u A ->
  PElimCumulativitySpec.convSpec0 scheme
    (typing scheme) ΣE ΓE tE uE AE.
Proof.
  intros context_at left_at right_at type_at
    [ΓE' [tE' [uE' [AE' [context_at' [left_at' [right_at' [type_at' compared]]]]]]]].
  rewrite context_at in context_at'. injection context_at' as <-.
  rewrite left_at in left_at'. injection left_at' as <-.
  rewrite right_at in right_at'. injection right_at' as <-.
  rewrite type_at in type_at'. injection type_at' as <-.
  exact compared.
Qed.

(** The typing step uses the comparison witness of its smaller conversion premise. *)
Lemma translation_typing_comparison
    (typing_step : forall Γ t A (derivation : source_typing Γ t A),
      bounded_conversion_translation scheme
        translate_case translate_fix translate_cofix Σ ΣE (typing_size' derivation) ->
      smaller_typing (typing_size' derivation) -> typing_witness Γ t A)
    (comparison_step : forall Γ t u A (derivation : source_comparison Γ t u A),
      smaller_typing (conv_size derivation) ->
      smaller_comparison (conv_size derivation) -> comparison_witness Γ t u A) :
  (forall Γ t A, source_typing Γ t A -> typing_witness Γ t A) ×
  (forall Γ t u A, source_comparison Γ t u A -> comparison_witness Γ t u A).
Proof.
  apply typing_convSpec0_size_ind.
  - intros Γ t A derivation typingIH comparisonIH.
    apply (typing_step Γ t A derivation); [|exact typingIH].
    intros Δ ΔE left leftE right rightE ty tyE context_at left_at right_at type_at compared smaller.
    eapply translated_comparison_at_terms; try eassumption.
    exact (comparisonIH _ _ _ _ compared smaller).
  - exact comparison_step.
Qed.
End JointPreservation.
