(* Distributed under the terms of the MIT license. *)
(** Structural facts shared by PElim-to-PCUIC translations. No particular
    positivity criterion, target guard or eliminator implementation is selected. *)
From Stdlib Require Import ssrbool.
From MetaRocq.Utils Require Import utils MROption.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTranslationLemmas.
From MetaRocq.PCUIC Require Import PCUICLiftSubst PCUICClosed PCUICCumulativitySpec PCUICEraseAnnotations.
From MetaRocq.PElim Require Import PElimTyping PElimInduction PElimTypingProperties PElimEliminators.
From MetaRocq.Recursion.Translation Require Import PElimToPCUIC.
From MetaRocq.Utils Require Import monad_utils.
Import MRMonadNotation.
Local Open Scope monad_scope.

Module DeclarationTranslationLemmas := EnvironmentTranslationLemmas
  PElimAst.PElimTerm PElimAst.PElimEnvironment
  PCUICAst.PCUICTerm PCUICAst.PCUICEnvironment.

Section Translation.
Context (translate_eliminator : PCUICAst.PCUICEnvironment.global_env_ext ->
  inductive -> Instance.t -> sort -> option PCUICAst.term).

(** A translated declaration keeps its annotations and translates its terms. *)
Definition translated_decl (Σ : PCUICAst.PCUICEnvironment.global_env_ext)
    (decl : PElimAst.PElimEnvironment.context_decl)
    (translated : PCUICAst.PCUICEnvironment.context_decl) : Prop :=
  decl_name translated = decl_name decl /\
  decl_sort translated = decl_sort decl /\
  translate_term translate_eliminator Σ (decl_type decl) = Some (decl_type translated) /\
  match decl_body decl, decl_body translated with
  | None, None => True
  | Some value, Some translated_value =>
      translate_term translate_eliminator Σ value = Some translated_value
  | _, _ => False
  end.

(** Recover the source/target relation from successful declaration traversal. *)
Lemma translate_decl_inv Σ depth decl translated :
  DeclarationTranslation.translate_decl
    (fun _ => translate_term translate_eliminator Σ) depth decl = Some translated ->
  translated_decl Σ decl translated.
Proof.
  unfold DeclarationTranslation.translate_decl.
  destruct (translate_term translate_eliminator Σ (decl_type decl)) as [ty|] eqn:hty;
    [|discriminate].
  destruct (decl_body decl) as [value|] eqn:hbody.
  - destruct (translate_term translate_eliminator Σ value) as [body|] eqn:hvalue;
      [|discriminate].
    intros h. inversion h; subst translated. unfold translated_decl; cbn.
    rewrite hbody. repeat split; assumption || reflexivity.
  - intros h. inversion h; subst translated. unfold translated_decl; cbn.
    rewrite hbody. repeat split; assumption || reflexivity.
Qed.

(** The term translator does not depend on the ambient binder count. *)
Lemma translate_context_depth Σ depth depth' Γ :
  DeclarationTranslation.translate_context
    (fun _ => translate_term translate_eliminator Σ) depth Γ =
  DeclarationTranslation.translate_context
    (fun _ => translate_term translate_eliminator Σ) depth' Γ.
Proof.
  induction Γ as [|decl Γ IH]; cbn [DeclarationTranslation.translate_context].
  - reflexivity.
  - rewrite IH. reflexivity.
Qed.

(** Successful context traversal relates declarations in the same order. *)
Lemma translate_context_all2 Σ depth Γ ΓP :
  DeclarationTranslation.translate_context
    (fun _ => translate_term translate_eliminator Σ) depth Γ = Some ΓP ->
  All2 (translated_decl Σ) Γ ΓP.
Proof.
  induction Γ as [|decl Γ IH] in ΓP |- *;
    cbn [DeclarationTranslation.translate_context].
  - intros h. inversion h; constructor.
  - destruct (DeclarationTranslation.translate_context
      (fun _ => translate_term translate_eliminator Σ) depth Γ) as [tail|] eqn:htail;
      [|discriminate].
    destruct (DeclarationTranslation.translate_decl
      (fun _ => translate_term translate_eliminator Σ) (depth + #|Γ|) decl)
      as [head|] eqn:hhead; [|discriminate].
    intros h. inversion h; subst ΓP. constructor.
    + exact (translate_decl_inv _ _ _ _ hhead).
    + exact (IH _ eq_refl).
Qed.

(** Translation preserves the number of local binders, including lets. *)
Lemma translate_context_length Σ Γ ΓP :
  translate_context translate_eliminator Σ Γ = Some ΓP -> #|Γ| = #|ΓP|.
Proof.
  intros h. pose proof (translate_context_all2 Σ 0 Γ ΓP h) as related.
  exact (All2_length related).
Qed.

(** Lookup in a translated context returns the translation of the same entry. *)
Lemma translate_context_nth_error Σ Γ ΓP n decl :
  translate_context translate_eliminator Σ Γ = Some ΓP ->
  nth_error Γ n = Some decl ->
  ∑ translated, nth_error ΓP n = Some translated × translated_decl Σ decl translated.
Proof.
  intros translated selected.
  destruct (DeclarationTranslationLemmas.translate_context_nth_error
    (fun _ => translate_term translate_eliminator Σ) 0 Γ ΓP n decl translated selected)
    as [d [found translated_declared]].
  exists d. split; [exact found|].
  exact (translate_decl_inv _ _ _ _ translated_declared).
Qed.

(** A translated context retains declaration names and recorded sorts. *)
Lemma translate_context_annotations Σ Γ ΓP :
  translate_context translate_eliminator Σ Γ = Some ΓP ->
  map decl_name ΓP = map decl_name Γ /\ map decl_sort ΓP = map decl_sort Γ.
Proof.
  intros h. pose proof (translate_context_all2 Σ 0 Γ ΓP h) as related. clear h.
  induction related as [|d dP tail tailP [name [recorded_sort rest]] related [names sorts]].
  - split; reflexivity.
  - cbn. split; congruence.
Qed.

(** The global traversal preserves declaration names, independently of the
    term translation and of the declaration callback's implementation. *)
Lemma translate_global_declarations_names
    (translate_declaration : PCUICAst.PCUICEnvironment.global_env_ext -> kername ->
      PElimAst.PElimEnvironment.global_decl -> option PCUICAst.PCUICEnvironment.global_decl)
    univs retro decls translated :
  DeclarationTranslation.translate_global_declarations translate_declaration univs retro decls = Some translated ->
  map fst translated = map fst decls.
Proof.
  apply DeclarationTranslationLemmas.translate_global_declarations_names.
Qed.

(** Successful environment translation retains global universe information,
    retroknowledge and the external universe declaration. *)
Lemma translate_environment_metadata Σ ΣP :
  translate_environment translate_eliminator Σ = Some ΣP ->
  ΣP.1.(PCUICAst.PCUICEnvironment.universes) = Σ.1.(PElimAst.PElimEnvironment.universes) /\
  ΣP.1.(PCUICAst.PCUICEnvironment.retroknowledge) = Σ.1.(PElimAst.PElimEnvironment.retroknowledge) /\
  ΣP.2 = Σ.2.
Proof.
  apply DeclarationTranslationLemmas.translate_environment_metadata.
Qed.
End Translation.

(** Sequencing a list of partial computations commutes with a successful-value
    map. The pointwise hypothesis only concerns entries of this list. *)
Lemma translate_sequence_map {A B C : Type} (f : A -> option B)
    (g : A -> option C) (h : C -> B) args :
  All (fun arg => f arg = option_map h (g arg)) args ->
  map_option_out (map f args) = option_map (map h) (map_option_out (map g args)).
Proof.
  intros related. induction related as [|arg args head tail IH]; cbn.
  - reflexivity.
  - rewrite head, IH. destruct (g arg), (map_option_out (map g args)); reflexivity.
Qed.

Section ArityTranslation.
Context (translate_eliminator : PCUICAst.PCUICEnvironment.global_env_ext ->
  inductive -> Instance.t -> sort -> option PCUICAst.term).
Context (Σ : PCUICAst.PCUICEnvironment.global_env_ext).

(** Translating a syntactic arity preserves its result sort and commutes with
    lifting that result sort. *)
Lemma translate_term_arity t tP s s' :
  PElimAst.arity_concl t = Some s ->
  translate_term translate_eliminator Σ t = Some tP ->
  (PCUICAst.arity_concl tP = Some s) ×
  (PElimAst.arity_relevant t = PCUICAst.arity_relevant tP) ×
  (PElimAst.arity_up_sort t s' = PCUICAst.arity_up_sort tP s') ×
  (translate_term translate_eliminator Σ (PElimAst.arity_up t s') =
    Some (PCUICAst.arity_up tP s')).
Proof.
  induction t in tP |- *; cbn [PElimAst.arity_concl]; try discriminate.
  - cbn [translate_term]. intros result translated. injection translated as <-.
    repeat split; assumption || reflexivity.
  - cbn [translate_term bind option_monad].
    destruct (translate_term translate_eliminator Σ t1) as [domain|] eqn:domain_translation;
      [|discriminate].
    destruct (translate_term translate_eliminator Σ t2) as [codomain|] eqn:codomain_translation;
      [|discriminate].
    intros result translated. injection translated as <-.
    destruct (IHt2 _ result eq_refl) as [conclusion [relevance [sort lifted]]].
    cbn [PCUICAst.arity_concl PElimAst.arity_relevant PCUICAst.arity_relevant
      PElimAst.arity_up_sort PCUICAst.arity_up_sort PElimAst.arity_up PCUICAst.arity_up
      translate_term].
    rewrite relevance, sort, domain_translation, lifted. repeat split; assumption || reflexivity.
Qed.
(** A translated syntactic arity selects the same lift constructor. *)
Lemma translate_term_up_at T TP f fP s s' :
  PElimAst.arity_concl T = Some s ->
  translate_term translate_eliminator Σ T = Some TP ->
  translate_term translate_eliminator Σ f = Some fP ->
  translate_term translate_eliminator Σ (PElimAst.up_at T s' f) =
    Some (PCUICAst.up_at TP s' fP).
Proof.
  destruct T; cbn [PElimAst.arity_concl]; try discriminate;
    cbn [translate_term bind option_monad]; intros conclusion translated_T translated_f.
  - injection translated_T as <-. cbn [PElimAst.up_at PCUICAst.up_at translate_term bind option_monad].
    now rewrite translated_f.
  - destruct (translate_term translate_eliminator Σ T1) as [AP|] eqn:translated_A; [|discriminate].
    destruct (translate_term translate_eliminator Σ T2) as [BP|] eqn:translated_B; [|discriminate].
    injection translated_T as <-. cbn [PElimAst.up_at PCUICAst.up_at translate_term bind option_monad].
    now rewrite translated_A, translated_B, translated_f.
Qed.

End ArityTranslation.

Section TermAlgebra.
Context (translate_eliminator : PCUICAst.PCUICEnvironment.global_env_ext ->
  inductive -> Instance.t -> sort -> option PCUICAst.term).
Context (Σ : PCUICAst.PCUICEnvironment.global_env_ext).
Hypothesis expansions_closed : forall ind u s body,
  translate_eliminator Σ ind u s = Some body -> PCUICAst.closedn 0 body = true.

(** A closed eliminator expansion is unaffected by insertion of local binders. *)
Lemma translate_term_lift t n k :
  translate_term translate_eliminator Σ (PElimAst.lift n k t) =
  option_map (PCUICAst.lift n k) (translate_term translate_eliminator Σ t).
Proof.
  assert (translate_list_lift : forall args,
    All (fun arg => forall n k,
      translate_term translate_eliminator Σ (PElimAst.lift n k arg) =
      option_map (PCUICAst.lift n k) (translate_term translate_eliminator Σ arg)) args ->
    forall n k,
    map_option_out (map (translate_term translate_eliminator Σ) (map (PElimAst.lift n k) args)) =
    option_map (map (PCUICAst.lift n k))
      (map_option_out (map (translate_term translate_eliminator Σ) args))).
  { intros args related n' k'. rewrite map_map. apply translate_sequence_map.
    eapply All_impl; [exact related|]. intros arg IH. exact (IH n' k'). }
  induction t as
    [i|name|i args IHargs|s|s s' A IHA
    |na sA sB A IHA B IHB
    |na sA sB A IHA B IHB body IHbody
    |na s value IHvalue A IHA body IHbody B IHB
    |na sA sB A IHA B IHB f arg IHf IHarg
    |kn u|ind u args IHargs|ind constructor u args IHargs
    |projection u params s value IHparams IHvalue
    |ind u s|primitive IHprimitive|T IHT s f IHf|ind value]
    using PElimInduction.term_nested_ind in n, k |- *;
    cbn [PElimAst.lift translate_term]; try reflexivity.
  all: try rewrite ?IHA, ?IHT, ?IHB, ?IHbody, ?IHvalue, ?IHf, ?IHarg.
  all: try rewrite (translate_list_lift _ IHargs n k).
  all: try rewrite (translate_list_lift _ IHparams n k).
  all: try solve [repeat match goal with
    | |- context [translate_term ?callback ?environment ?arg] =>
      destruct (translate_term callback environment arg)
    | |- context [map_option_out ?choices] => destruct (map_option_out choices)
    end; reflexivity].
  - destruct (translate_eliminator Σ ind u s) as [body|] eqn:hexpansion; cbn; [|reflexivity].
    f_equal. symmetry. apply PCUICLiftSubst.lift_closed.
    eapply PCUICLiftSubst.closed_upwards; [eapply expansions_closed; exact hexpansion|lia].
  - destruct primitive as [tag primitive]. destruct primitive; try reflexivity.
    destruct a. cbn in *.
    destruct IHprimitive as [IHtype [IHdefault IHvalues]].
    cbn in IHtype, IHdefault.
    rewrite IHtype, IHdefault, (translate_list_lift _ IHvalues n k).
    destruct (translate_term translate_eliminator Σ array_type),
      (translate_term translate_eliminator Σ array_default),
      (map_option_out (map (translate_term translate_eliminator Σ) array_value)); reflexivity.
Qed.
End TermAlgebra.

(** Successful simultaneous translation preserves entries of a substitution. *)
Lemma translate_terms_all2 translate_eliminator Σ args argsP :
  map_option_out (map (translate_term translate_eliminator Σ) args) = Some argsP ->
  All2 (fun arg argP => translate_term translate_eliminator Σ arg = Some argP) args argsP.
Proof.
  induction args as [|arg args IH] in argsP |- *; cbn.
  - intros h. inversion h; constructor.
  - destruct (translate_term translate_eliminator Σ arg) as [argP|] eqn:harg;
      [|discriminate].
    destruct (map_option_out (map (translate_term translate_eliminator Σ) args))
      as [tailP|] eqn:htail; [|discriminate].
    intros h. inversion h; subst argsP. constructor; [exact harg|exact (IH _ eq_refl)].
Qed.

Section Substitution.
Context (translate_eliminator : PCUICAst.PCUICEnvironment.global_env_ext ->
  inductive -> Instance.t -> sort -> option PCUICAst.term).
Context (Σ : PCUICAst.PCUICEnvironment.global_env_ext).
Hypothesis expansions_closed : forall ind u s body,
  translate_eliminator Σ ind u s = Some body -> PCUICAst.closedn 0 body = true.

(** Closed expansions are independent of substitution for ambient local names. *)
Lemma translate_term_subst args argsP t k :
  map_option_out (map (translate_term translate_eliminator Σ) args) = Some argsP ->
  translate_term translate_eliminator Σ (PElimAst.subst args k t) =
  option_map (PCUICAst.subst argsP k) (translate_term translate_eliminator Σ t).
Proof.
  intros hargs. pose proof (translate_terms_all2 _ _ _ _ hargs) as related.
  assert (translate_list_subst : forall terms,
    All (fun term => forall k,
      translate_term translate_eliminator Σ (PElimAst.subst args k term) =
      option_map (PCUICAst.subst argsP k) (translate_term translate_eliminator Σ term)) terms ->
    forall k,
    map_option_out (map (translate_term translate_eliminator Σ) (map (PElimAst.subst args k) terms)) =
    option_map (map (PCUICAst.subst argsP k))
      (map_option_out (map (translate_term translate_eliminator Σ) terms))).
  { intros terms IH k'. rewrite map_map. apply translate_sequence_map.
    eapply All_impl; [exact IH|]. intros term IHterm. exact (IHterm k'). }
  induction t as
    [i|name|i terms IHterms|s|s s' A IHA
    |na sA sB A IHA B IHB
    |na sA sB A IHA B IHB body IHbody
    |na s value IHvalue A IHA body IHbody B IHB
    |na sA sB A IHA B IHB f arg IHf IHarg
    |kn u|ind u terms IHterms|ind constructor u terms IHterms
    |projection u params s value IHparams IHvalue
    |ind u s|primitive IHprimitive|T IHT s f IHf|ind value]
    using PElimInduction.term_nested_ind in k |- *;
    cbn [PElimAst.subst translate_term]; try reflexivity.
  all: try rewrite ?IHA, ?IHT, ?IHB, ?IHbody, ?IHvalue, ?IHf, ?IHarg.
  all: try rewrite (translate_list_subst _ IHterms k).
  all: try rewrite (translate_list_subst _ IHparams k).
  all: try solve [repeat match goal with
    | |- context [translate_term ?callback ?environment ?arg] =>
      destruct (translate_term callback environment arg)
    | |- context [map_option_out ?choices] => destruct (map_option_out choices)
    end; reflexivity].
  - destruct (Nat.leb k i) eqn:hle; cbn; rewrite hle; [|reflexivity].
    destruct (nth_error args (i - k)) as [arg|] eqn:harg.
    + destruct (All2_nth_error_Some (i - k) arg related harg)
        as [argP [hargP translation]].
      rewrite hargP. rewrite (translate_term_lift _ _ expansions_closed).
      rewrite translation. reflexivity.
    + pose proof (All2_nth_error_None (i - k) related) as same.
      apply same in harg. rewrite harg, (All2_length related). reflexivity.
  - destruct (translate_eliminator Σ ind u s) as [body|] eqn:hexpansion; cbn; [|reflexivity].
    f_equal. symmetry. apply PCUICClosed.subst_closedn.
    eapply PCUICLiftSubst.closed_upwards; [eapply expansions_closed; exact hexpansion|lia].
  - destruct primitive as [tag primitive]. destruct primitive; try reflexivity.
    destruct a. cbn in *.
    destruct IHprimitive as [IHtype [IHdefault IHvalues]].
    rewrite IHtype, IHdefault, (translate_list_subst _ IHvalues k).
    destruct (translate_term translate_eliminator Σ array_type),
      (translate_term translate_eliminator Σ array_default),
      (map_option_out (map (translate_term translate_eliminator Σ) array_value)); reflexivity.
Qed.
End Substitution.

(** Universe instantiation commutes with translation when the callback obeys
    that law at the heads present in this particular term. *)
Lemma translate_term_universes translate_eliminator Σ v t :
  on_eliminator_heads (fun ind u s =>
    translate_eliminator Σ ind (subst_instance_instance v u) (subst_instance_sort v s) =
    option_map (PCUICAst.subst_instance_constr v) (translate_eliminator Σ ind u s)) t ->
  translate_term translate_eliminator Σ (PElimAst.subst_instance_constr v t) =
  option_map (PCUICAst.subst_instance_constr v) (translate_term translate_eliminator Σ t).
Proof.
  set (head_law := fun ind u s =>
    translate_eliminator Σ ind (subst_instance_instance v u) (subst_instance_sort v s) =
    option_map (PCUICAst.subst_instance_constr v) (translate_eliminator Σ ind u s)).
  assert (translate_list_universes : forall args,
    All (fun arg => on_eliminator_heads head_law arg ->
      translate_term translate_eliminator Σ (PElimAst.subst_instance_constr v arg) =
      option_map (PCUICAst.subst_instance_constr v) (translate_term translate_eliminator Σ arg)) args ->
    fold_right (fun arg rest => on_eliminator_heads head_law arg /\ rest) True args ->
    map_option_out (map (translate_term translate_eliminator Σ)
      (map (PElimAst.subst_instance_constr v) args)) =
    option_map (map (PCUICAst.subst_instance_constr v))
      (map_option_out (map (translate_term translate_eliminator Σ) args))).
  { intros args IH heads. rewrite map_map. apply translate_sequence_map.
    exact (All_impl_All (folded_heads_all _ _ heads) IH). }
  change (on_eliminator_heads head_law t ->
    translate_term translate_eliminator Σ (PElimAst.subst_instance_constr v t) =
    option_map (PCUICAst.subst_instance_constr v) (translate_term translate_eliminator Σ t)).
  induction t as
    [i|name|i args IHargs|s|s s' A IHA
    |na sA sB A IHA B IHB
    |na sA sB A IHA B IHB body IHbody
    |na s value IHvalue A IHA body IHbody B IHB
    |na sA sB A IHA B IHB f arg IHf IHarg
    |kn u|ind u args IHargs|ind constructor u args IHargs
    |projection u params s value IHparams IHvalue
    |ind u s|primitive IHprimitive|T IHT s f IHf|ind value]
    using PElimInduction.term_nested_ind;
    cbn [on_eliminator_heads PElimAst.subst_instance_constr translate_term];
    intros heads; try reflexivity.
  all: repeat match goal with h : _ /\ _ |- _ => destruct h end.
  all: repeat match goal with
    | IH : ?P -> ?lhs = ?rhs |- context [?lhs] =>
      let hp := fresh in assert (hp : P) by tauto; rewrite (IH hp)
    end.
  all: try rewrite (translate_list_universes _ IHargs heads).
  all: try match goal with h : fold_right _ _ ?params |- _ =>
    rewrite (translate_list_universes _ IHparams h) end.
  all: try solve [repeat match goal with
    | |- context [translate_term ?callback ?environment ?arg] =>
      destruct (translate_term callback environment arg)
    | |- context [map_option_out ?choices] => destruct (map_option_out choices)
    end; reflexivity].
  - exact heads.
  - destruct primitive as [tag primitive]. destruct primitive; try reflexivity.
    destruct a. cbn in *.
    destruct IHprimitive as [IHtype [IHdefault IHvalues]].
    destruct heads as [type_heads [default_heads argument_heads]].
    rewrite (IHtype type_heads), (IHdefault default_heads),
      (translate_list_universes _ IHvalues argument_heads).
    destruct (translate_term translate_eliminator Σ array_type),
      (translate_term translate_eliminator Σ array_default),
      (map_option_out (map (translate_term translate_eliminator Σ) array_value)); reflexivity.
Qed.

Section TelescopeTranslation.
Context (translate_eliminator : PCUICAst.PCUICEnvironment.global_env_ext ->
  inductive -> Instance.t -> sort -> option PCUICAst.term).
Context (Σ : PCUICAst.PCUICEnvironment.global_env_ext).

(** The declaration relation also reconstructs the partial traversal result. *)
Lemma translate_decl_of_relation depth decl declP :
  translated_decl translate_eliminator Σ decl declP ->
  DeclarationTranslation.translate_decl
    (fun _ => translate_term translate_eliminator Σ) depth decl = Some declP.
Proof.
  destruct decl as [name body ty recorded_sort], declP as [nameP bodyP tyP sortP].
  unfold translated_decl; cbn. intros [names [sorts [types bodies]]].
  subst nameP sortP. unfold DeclarationTranslation.translate_decl; cbn.
  rewrite types. destruct body, bodyP; cbn in bodies; try contradiction;
    [rewrite bodies|]; reflexivity.
Qed.

(** A pointwise declaration relation suffices to rebuild context translation. *)
Lemma translate_context_of_all2 Γ ΓP :
  All2 (translated_decl translate_eliminator Σ) Γ ΓP ->
  translate_context translate_eliminator Σ Γ = Some ΓP.
Proof.
  intros related. unfold translate_context.
  induction related as [|decl declP tail tailP head rest IH];
    cbn [DeclarationTranslation.translate_context Nat.add].
  - reflexivity.
  - rewrite IH. cbn [bind option_monad].
    rewrite (translate_decl_of_relation #|tail| _ _ head). reflexivity.
Qed.

Hypothesis expansions_closed : forall ind u s body,
  translate_eliminator Σ ind u s = Some body -> PCUICAst.closedn 0 body = true.

(** Parallel substitution translates every declaration term while preserving
    its binder annotations and its optional body. *)
Lemma translated_decl_subst args argsP decl declP k :
  map_option_out (map (translate_term translate_eliminator Σ) args) = Some argsP ->
  translated_decl translate_eliminator Σ decl declP ->
  translated_decl translate_eliminator Σ
    (PElimAst.PElimEnvironment.subst_decl args k decl)
    (PCUICAst.PCUICEnvironment.subst_decl argsP k declP).
Proof.
  intros translated_args [names [sorts [types bodies]]].
  unfold translated_decl, PElimAst.PElimEnvironment.subst_decl,
    PCUICAst.PCUICEnvironment.subst_decl; cbn.
  repeat split; try assumption.
  - rewrite (translate_term_subst _ _ expansions_closed _ _ _ _ translated_args), types.
    reflexivity.
  - destruct (decl_body decl), (decl_body declP); cbn in bodies |- *;
      try contradiction; [|exact I].
    rewrite (translate_term_subst _ _ expansions_closed _ _ _ _ translated_args), bodies.
    reflexivity.
Qed.

(** Telescope substitution uses each declaration's position as its local
    cutoff, and translation preserves these positions. *)
Lemma translate_subst_telescope args argsP Δ ΔP k :
  map_option_out (map (translate_term translate_eliminator Σ) args) = Some argsP ->
  translate_context translate_eliminator Σ Δ = Some ΔP ->
  translate_context translate_eliminator Σ (PElimAst.PElimEnvironment.subst_telescope args k Δ) =
    Some (PCUICAst.PCUICEnvironment.subst_telescope argsP k ΔP).
Proof.
  intros translated_args translated_telescope. apply translate_context_of_all2.
  unfold PElimAst.PElimEnvironment.subst_telescope,
    PCUICAst.PCUICEnvironment.subst_telescope.
  apply All2_mapi. eapply All2_impl.
  - exact (translate_context_all2 _ _ 0 _ _ translated_telescope).
  - intros decl declP related i.
    exact (translated_decl_subst _ _ _ _ _ translated_args related).
Qed.
End TelescopeTranslation.

Section TelescopeInstantiation.
Context (translate_eliminator : PCUICAst.PCUICEnvironment.global_env_ext ->
  inductive -> Instance.t -> sort -> option PCUICAst.term).
Context (Σ : PCUICAst.PCUICEnvironment.global_env_ext).
Hypothesis expansions_closed : forall ind u s body,
  translate_eliminator Σ ind u s = Some body -> PCUICAst.closedn 0 body = true.
Context (typing_source : PElimAst.PElimEnvironment.context -> PElimAst.term -> PElimAst.term -> Type)
  (typing_target : PCUICAst.PCUICEnvironment.context -> PCUICAst.term -> PCUICAst.term -> Type).
Context (Γ : PElimAst.PElimEnvironment.context)
  (ΓP : PCUICAst.PCUICEnvironment.context).
Hypothesis translate_argument_typing : forall arg ty,
  typing_source Γ arg ty ->
  ∑ argP tyP,
    (translate_term translate_eliminator Σ arg = Some argP) ×
    (translate_term translate_eliminator Σ ty = Some tyP) × typing_target ΓP argP tyP.

(** Telescope instantiation transports using only the individual argument
    typing results and the substitution law, independently of a typing rule. *)
Lemma translate_ctx_inst args Δ ΔP :
  PElimEnvironmentTyping.PElimEnvTyping.ctx_inst typing_source Γ args Δ ->
  translate_context translate_eliminator Σ Δ = Some ΔP ->
  ∑ argsP,
    (map_option_out (map (translate_term translate_eliminator Σ) args) = Some argsP) ×
    PCUICAst.PCUICEnvTyping.ctx_inst typing_target ΓP argsP ΔP.
Proof.
  intros instantiation. induction instantiation as
    [|na s ty arg inst Δ typed_arg rest IH|na s value ty inst Δ rest IH] in ΔP |- *.
  - cbn [translate_context DeclarationTranslation.translate_context].
    intros h. inversion h; subst ΔP. exists []. split; [reflexivity|constructor].
  - intros h. unfold translate_context in h.
    cbn [DeclarationTranslation.translate_context DeclarationTranslation.translate_decl] in h.
    destruct (DeclarationTranslation.translate_context
      (fun _ => translate_term translate_eliminator Σ) 0 Δ) as [tailP|] eqn:htail;
      [|discriminate].
    unfold DeclarationTranslation.translate_decl in h. cbn in h.
    destruct (translate_term translate_eliminator Σ ty) as [tyP|] eqn:htype;
      [|discriminate].
    cbn in h. inversion h; subst ΔP.
    destruct (translate_argument_typing _ _ typed_arg)
      as [argP [typeP [harg [htypeP typing_argP]]]].
    rewrite htype in htypeP. injection htypeP as <-.
    assert (translated_substitution :
      map_option_out (map (translate_term translate_eliminator Σ) [arg]) = Some [argP]).
    { cbn. now rewrite harg. }
    pose proof (translate_subst_telescope _ _ expansions_closed _ _ _ _ 0
      translated_substitution htail) as translated_tail.
    destruct (IH _ translated_tail) as [instP [translated_inst typed_inst]].
    exists (argP :: instP). split.
    + cbn. now rewrite harg, translated_inst.
    + constructor; assumption.
  - intros h. unfold translate_context in h.
    cbn [DeclarationTranslation.translate_context DeclarationTranslation.translate_decl] in h.
    destruct (DeclarationTranslation.translate_context
      (fun _ => translate_term translate_eliminator Σ) 0 Δ) as [tailP|] eqn:htail;
      [|discriminate].
    unfold DeclarationTranslation.translate_decl in h. cbn in h.
    destruct (translate_term translate_eliminator Σ ty) as [tyP|] eqn:htype;
      [|discriminate].
    destruct (translate_term translate_eliminator Σ value) as [valueP|] eqn:hvalue;
      [|discriminate].
    cbn in h. inversion h; subst ΔP.
    assert (translated_substitution :
      map_option_out (map (translate_term translate_eliminator Σ) [value]) = Some [valueP]).
    { cbn. now rewrite hvalue. }
    pose proof (translate_subst_telescope _ _ expansions_closed _ _ _ _ 0
      translated_substitution htail) as translated_tail.
    destruct (IH _ translated_tail) as [instP [translated_inst typed_inst]].
    exists instP. split; [exact translated_inst|constructor; exact typed_inst].
Qed.
End TelescopeInstantiation.

Section TelescopeFolds.
Context (translate_eliminator : PCUICAst.PCUICEnvironment.global_env_ext ->
  inductive -> Instance.t -> sort -> option PCUICAst.term).
Context (Σ : PCUICAst.PCUICEnvironment.global_env_ext).

(** Context concatenation only concatenates the corresponding declarations. *)
Lemma translate_context_app Γ ΓP Δ ΔP :
  translate_context translate_eliminator Σ Γ = Some ΓP ->
  translate_context translate_eliminator Σ Δ = Some ΔP ->
  translate_context translate_eliminator Σ (Γ ++ Δ) = Some (ΓP ++ ΔP).
Proof.
  intros hΓ hΔ. apply translate_context_of_all2. apply All2_app;
    eapply translate_context_all2; eassumption.
Qed.

(** A translated declaration makes the same choice between product and let,
    and records the same sort for that choice. *)
Lemma translated_sort_of_prod_or_LetIn decl declP s :
  translated_decl translate_eliminator Σ decl declP ->
  PElimAst.PElimEnvironment.sort_of_prod_or_LetIn decl s =
    PCUICAst.PCUICEnvironment.sort_of_prod_or_LetIn declP s.
Proof.
  intros [names [sorts [types bodies]]].
  unfold PElimAst.PElimEnvironment.sort_of_prod_or_LetIn,
    PCUICAst.PCUICEnvironment.sort_of_prod_or_LetIn.
  destruct (decl_body decl), (decl_body declP); cbn in bodies;
    try contradiction; [reflexivity|now rewrite sorts].
Qed.

(** Translation commutes with adding one product or local definition. *)
Lemma translate_mkProd_or_LetIn decl declP t tP s :
  translated_decl translate_eliminator Σ decl declP ->
  translate_term translate_eliminator Σ t = Some tP ->
  translate_term translate_eliminator Σ (PElimAst.PElimEnvironment.mkProd_or_LetIn decl s t) =
    Some (PCUICAst.PCUICEnvironment.mkProd_or_LetIn declP s tP).
Proof.
  destruct decl as [name body ty recorded_sort], declP as [nameP bodyP tyP sortP].
  unfold translated_decl; cbn. intros [names [sorts [types bodies]]] translated_body.
  subst nameP sortP. destruct body, bodyP; cbn in bodies; try contradiction;
    cbn [PElimAst.PElimEnvironment.mkProd_or_LetIn
      PCUICAst.PCUICEnvironment.mkProd_or_LetIn translate_term]; cbn;
    rewrite types, translated_body; [rewrite bodies|]; reflexivity.
Qed.

(** Iterated products and lets are transported by folding the declaration
    relation; no property of the generated eliminator is involved. *)
Lemma translate_it_mkProd_or_LetIn Γ ΓP t tP s :
  translate_context translate_eliminator Σ Γ = Some ΓP ->
  translate_term translate_eliminator Σ t = Some tP ->
  translate_term translate_eliminator Σ
    (PElimAst.PElimEnvironment.it_mkProd_or_LetIn Γ s t) =
    Some (PCUICAst.PCUICEnvironment.it_mkProd_or_LetIn ΓP s tP).
Proof.
  intros translated_context translated_body.
  pose proof (translate_context_all2 _ _ 0 _ _ translated_context) as related.
  clear translated_context. induction related as
    [|decl declP tail tailP head rest IH] in t, tP, s, translated_body |- *.
  - exact translated_body.
  - change (translate_term translate_eliminator Σ
      (PElimAst.PElimEnvironment.it_mkProd_or_LetIn tail
        (PElimAst.PElimEnvironment.sort_of_prod_or_LetIn decl s)
        (PElimAst.PElimEnvironment.mkProd_or_LetIn decl s t)) =
      Some (PCUICAst.PCUICEnvironment.it_mkProd_or_LetIn tailP
        (PCUICAst.PCUICEnvironment.sort_of_prod_or_LetIn declP s)
        (PCUICAst.PCUICEnvironment.mkProd_or_LetIn declP s tP))).
    rewrite (translated_sort_of_prod_or_LetIn _ _ _ head).
    apply IH. exact (translate_mkProd_or_LetIn _ _ _ _ _ head translated_body).
Qed.
End TelescopeFolds.

(** An unconditional callback universe law gives unconditional term traversal
    commutation; implementations may instead use the occurrence-wise version. *)
Lemma translate_term_universes_all translate_eliminator Σ v :
  (forall ind u s,
    translate_eliminator Σ ind (subst_instance_instance v u) (subst_instance_sort v s) =
    option_map (PCUICAst.subst_instance_constr v) (translate_eliminator Σ ind u s)) ->
  forall t,
    translate_term translate_eliminator Σ (PElimAst.subst_instance_constr v t) =
    option_map (PCUICAst.subst_instance_constr v) (translate_term translate_eliminator Σ t).
Proof.
  intros head_law t. apply translate_term_universes.
  apply on_eliminator_heads_all. exact head_law.
Qed.

Section TelescopeVariables.
Context (translate_eliminator : PCUICAst.PCUICEnvironment.global_env_ext ->
  inductive -> Instance.t -> sort -> option PCUICAst.term).
Context (Σ : PCUICAst.PCUICEnvironment.global_env_ext).

(** [reln] only inspects whether each declaration is an assumption; successful
    translation preserves that choice and introduces the same variables. *)
Lemma translate_reln Γ ΓP :
  All2 (translated_decl translate_eliminator Σ) Γ ΓP ->
  forall args argsP k,
  map_option_out (map (translate_term translate_eliminator Σ) args) = Some argsP ->
  map_option_out (map (translate_term translate_eliminator Σ)
    (PElimAst.PElimEnvironment.reln args k Γ)) =
  Some (PCUICAst.PCUICEnvironment.reln argsP k ΓP).
Proof.
  intros related. induction related as [|decl declP tail tailP head rest IH];
    intros args argsP k translated_args.
  - exact translated_args.
  - destruct decl as [name body ty recorded_sort], declP as [nameP bodyP tyP sortP].
    destruct head as [names [sorts [types bodies]]]. cbn in bodies.
    destruct body, bodyP; cbn in bodies; try contradiction;
      cbn [PElimAst.PElimEnvironment.reln PCUICAst.PCUICEnvironment.reln].
    + exact (IH _ _ _ translated_args).
    + apply IH. cbn. now rewrite translated_args.
Qed.

(** Extended variable lists translate to the corresponding target lists. *)
Lemma translate_to_extended_list_k Γ ΓP k :
  translate_context translate_eliminator Σ Γ = Some ΓP ->
  map_option_out (map (translate_term translate_eliminator Σ)
    (PElimAst.PElimEnvironment.to_extended_list_k Γ k)) =
  Some (PCUICAst.PCUICEnvironment.to_extended_list_k ΓP k).
Proof.
  intros translated_context. apply translate_reln.
  - exact (translate_context_all2 _ _ 0 _ _ translated_context).
  - reflexivity.
Qed.

Hypothesis expansions_closed : forall ind u s body,
  translate_eliminator Σ ind u s = Some body -> PCUICAst.closedn 0 body = true.

(** Lifting preserves the relation between individual declarations. *)
Lemma translated_decl_lift decl declP n k :
  translated_decl translate_eliminator Σ decl declP ->
  translated_decl translate_eliminator Σ
    (PElimAst.PElimEnvironment.lift_decl n k decl)
    (PCUICAst.PCUICEnvironment.lift_decl n k declP).
Proof.
  intros [names [sorts [types bodies]]].
  unfold translated_decl, PElimAst.PElimEnvironment.lift_decl,
    PCUICAst.PCUICEnvironment.lift_decl; cbn.
  repeat split; try assumption.
  - rewrite (translate_term_lift _ _ expansions_closed), types. reflexivity.
  - destruct (decl_body decl), (decl_body declP); cbn in bodies |- *;
      try contradiction; [|exact I].
    rewrite (translate_term_lift _ _ expansions_closed), bodies. reflexivity.
Qed.

(** Context lifting uses the same declaration cutoffs on both sides because
    context translation preserves length. *)
Lemma translate_lift_context Γ ΓP n k :
  translate_context translate_eliminator Σ Γ = Some ΓP ->
  translate_context translate_eliminator Σ (PElimAst.PElimEnvironment.lift_context n k Γ) =
    Some (PCUICAst.PCUICEnvironment.lift_context n k ΓP).
Proof.
  intros translated_context. apply translate_context_of_all2.
  rewrite PElimAst.PElimEnvironment.lift_context_alt,
    PCUICAst.PCUICEnvironment.lift_context_alt.
  rewrite (translate_context_length _ _ _ _ translated_context).
  apply All2_mapi. eapply All2_impl.
  - exact (translate_context_all2 _ _ 0 _ _ translated_context).
  - intros decl declP related i. apply translated_decl_lift. exact related.
Qed.
End TelescopeVariables.

(** A successful list traversal is preserved when each successful entry is. *)
Lemma translate_sequence_preserves_success {A B : Type} (f g : A -> option B) args :
  All (fun arg => forall value, f arg = Some value -> g arg = Some value) args ->
  forall values,
  map_option_out (map f args) = Some values ->
  map_option_out (map g args) = Some values.
Proof.
  intros related. induction related as [|arg args head tail IH]; intros values; cbn.
  - exact (fun h => h).
  - destruct (f arg) as [value|] eqn:hvalue; [|discriminate].
    destruct (map_option_out (map f args)) as [rest|] eqn:hrest; [|discriminate].
    intros h. inversion h; subst values.
    rewrite (head _ eq_refl), (IH _ eq_refl). reflexivity.
Qed.

Section CallbackExtension.
Context (translate_eliminator translate_eliminator' :
  PCUICAst.PCUICEnvironment.global_env_ext ->
    inductive -> Instance.t -> sort -> option PCUICAst.term).
Context (Σ Σ' : PCUICAst.PCUICEnvironment.global_env_ext).
Hypothesis preserve_expansions : forall ind u s value,
  translate_eliminator Σ ind u s = Some value ->
  translate_eliminator' Σ' ind u s = Some value.

(** Extending a callback preserves successful term translations. Failure need
    not be preserved: a previously unavailable declaration may become visible. *)
Lemma translate_term_preserves_success t value :
  translate_term translate_eliminator Σ t = Some value ->
  translate_term translate_eliminator' Σ' t = Some value.
Proof.
  assert (list_success : forall args,
    All (fun arg => forall value,
      translate_term translate_eliminator Σ arg = Some value ->
      translate_term translate_eliminator' Σ' arg = Some value) args ->
    forall values,
    map_option_out (map (translate_term translate_eliminator Σ) args) = Some values ->
    map_option_out (map (translate_term translate_eliminator' Σ') args) = Some values).
  { intros args related. exact (translate_sequence_preserves_success _ _ _ related). }
  induction t as
    [i|name|i args IHargs|s|s s' A IHA
    |na sA sB A IHA B IHB
    |na sA sB A IHA B IHB body IHbody
    |na s value0 IHvalue A IHA body IHbody B IHB
    |na sA sB A IHA B IHB f arg IHf IHarg
    |kn u|ind u args IHargs|ind constructor u args IHargs
    |projection u params s value0 IHparams IHvalue
    |ind u s|primitive IHprimitive|T IHT s f IHf|ind literal]
    using PElimInduction.term_nested_ind in value |- *;
    cbn [translate_term]; try exact (fun h => h).
  all: try solve [
    repeat match goal with
    | |- context [translate_term translate_eliminator Σ ?arg] =>
      destruct (translate_term translate_eliminator Σ arg) eqn:?
    | |- context [map_option_out (map (translate_term translate_eliminator Σ) ?args)] =>
      destruct (map_option_out (map (translate_term translate_eliminator Σ) args)) eqn:?
    end; try discriminate; intro h; inversion h; subst value;
    repeat match goal with
    | IH : forall value, Some ?result = Some value ->
        translate_term translate_eliminator' Σ' ?arg = Some value |- _ =>
      rewrite (IH result eq_refl)
    | IH : forall value, translate_term translate_eliminator Σ ?arg = Some value ->
        translate_term translate_eliminator' Σ' ?arg = Some value,
      success : translate_term translate_eliminator Σ ?arg = Some ?result |- _ =>
      rewrite (IH result success)
    | IH : All _ ?args,
      success : map_option_out (map (translate_term translate_eliminator Σ) ?args) = Some ?results |- _ =>
      rewrite (list_success args IH results success)
    end; reflexivity].
  - apply preserve_expansions.
  - destruct primitive as [tag primitive]. destruct primitive; try exact (fun h => h).
    destruct a. cbn in *. destruct IHprimitive as [IHtype [IHdefault IHvalues]].
    destruct (map_option_out (map (translate_term translate_eliminator Σ) array_value)) as [values|] eqn:hvalues;
      [|discriminate].
    destruct (translate_term translate_eliminator Σ array_default) as [defaultP|] eqn:hdefault;
      [|discriminate].
    destruct (translate_term translate_eliminator Σ array_type) as [typeP|] eqn:htype;
      [|discriminate].
    intros h. inversion h; subst value.
    rewrite (list_success _ IHvalues _ hvalues), (IHdefault _ eq_refl), (IHtype _ eq_refl).
    reflexivity.
Qed.

(** The declaration and context traversals inherit callback success stability. *)
Lemma translate_context_preserves_success Γ ΓP :
  translate_context translate_eliminator Σ Γ = Some ΓP ->
  translate_context translate_eliminator' Σ' Γ = Some ΓP.
Proof.
  intros translated_context. apply translate_context_of_all2.
  eapply All2_impl; [exact (translate_context_all2 _ _ 0 _ _ translated_context)|].
  intros decl declP [names [sorts [types bodies]]].
  repeat split; try assumption.
  - exact (translate_term_preserves_success _ _ types).
  - destruct (decl_body decl), (decl_body declP); cbn in bodies |- *;
      try contradiction; [|exact I].
    exact (translate_term_preserves_success _ _ bodies).
Qed.
End CallbackExtension.

Section ContextMetadata.
Context (translate_eliminator : PCUICAst.PCUICEnvironment.global_env_ext ->
  inductive -> Instance.t -> sort -> option PCUICAst.term).
Context (Σ : PCUICAst.PCUICEnvironment.global_env_ext).

(** Translation preserves which local declarations are assumptions. *)
Lemma translate_context_assumptions Γ ΓP :
  translate_context translate_eliminator Σ Γ = Some ΓP ->
  PElimAst.PElimEnvironment.context_assumptions Γ =
    PCUICAst.PCUICEnvironment.context_assumptions ΓP.
Proof.
  intros translated_context.
  pose proof (translate_context_all2 _ _ 0 _ _ translated_context) as related.
  clear translated_context. induction related as
    [|decl declP tail tailP [names [sorts [types bodies]]] rest IH]; cbn.
  - reflexivity.
  - destruct (decl_body decl), (decl_body declP); cbn in bodies;
      try contradiction; congruence.
Qed.

Context (v : Instance.t).
Hypothesis universe_head_law : forall ind u s,
  translate_eliminator Σ ind (subst_instance_instance v u) (subst_instance_sort v s) =
  option_map (PCUICAst.subst_instance_constr v) (translate_eliminator Σ ind u s).

(** Declaration universe instantiation transports both term caches and sorts. *)
Lemma translated_decl_universes decl declP :
  translated_decl translate_eliminator Σ decl declP ->
  translated_decl translate_eliminator Σ
    (PElimAst.PElimEnvironment.subst_instance_decl v decl)
    (PCUICAst.PCUICEnvironment.subst_instance_decl v declP).
Proof.
  intros [names [sorts [types bodies]]].
  unfold translated_decl, PElimAst.PElimEnvironment.subst_instance_decl,
    PCUICAst.PCUICEnvironment.subst_instance_decl; cbn.
  repeat split.
  - exact names.
  - now rewrite sorts.
  - rewrite (translate_term_universes_all _ _ _ universe_head_law), types. reflexivity.
  - destruct (decl_body decl), (decl_body declP); cbn in bodies |- *;
      try contradiction; [|exact I].
    rewrite (translate_term_universes_all _ _ _ universe_head_law), bodies. reflexivity.
Qed.

(** Universe instantiation commutes with context translation, declaration by
    declaration, whenever it commutes with the eliminator callback. *)
Lemma translate_context_universes Γ ΓP :
  translate_context translate_eliminator Σ Γ = Some ΓP ->
  translate_context translate_eliminator Σ
    (PElimAst.PElimEnvironment.subst_instance_context v Γ) =
    Some (PCUICAst.PCUICEnvironment.subst_instance_context v ΓP).
Proof.
  intros translated_context. apply translate_context_of_all2.
  unfold PElimAst.PElimEnvironment.subst_instance_context,
    PCUICAst.PCUICEnvironment.subst_instance_context, map_context_su.
  apply All2_map. eapply All2_impl.
  - exact (translate_context_all2 _ _ 0 _ _ translated_context).
  - intros decl declP related. exact (translated_decl_universes _ _ related).
Qed.
End ContextMetadata.

(** Reversing a translated context reverses the corresponding declarations. *)
Lemma translate_context_rev translate_eliminator Σ Γ ΓP :
  translate_context translate_eliminator Σ Γ = Some ΓP ->
  translate_context translate_eliminator Σ (List.rev Γ) = Some (List.rev ΓP).
Proof.
  intros translated_context. apply translate_context_of_all2. apply All2_rev.
  exact (translate_context_all2 _ _ 0 _ _ translated_context).
Qed.

(** Adding an assumption to translated contexts adds its translated type. *)
Lemma translate_context_vass translate_eliminator Σ Γ ΓP na s A AP :
  translate_context translate_eliminator Σ Γ = Some ΓP ->
  translate_term translate_eliminator Σ A = Some AP ->
  translate_context translate_eliminator Σ (PElimAst.PElimEnvironment.vass na s A :: Γ) =
    Some (PCUICAst.PCUICEnvironment.vass na s AP :: ΓP).
Proof.
  intros context_translated type_translated. apply translate_context_of_all2. constructor.
  - unfold translated_decl; cbn. repeat split; assumption || reflexivity.
  - exact (translate_context_all2 _ _ 0 _ _ context_translated).
Qed.

(** Adding a local definition translates both its value and its type. *)
Lemma translate_context_vdef translate_eliminator Σ Γ ΓP na s value valueP A AP :
  translate_context translate_eliminator Σ Γ = Some ΓP ->
  translate_term translate_eliminator Σ value = Some valueP ->
  translate_term translate_eliminator Σ A = Some AP ->
  translate_context translate_eliminator Σ (PElimAst.PElimEnvironment.vdef na s value A :: Γ) =
    Some (PCUICAst.PCUICEnvironment.vdef na s valueP AP :: ΓP).
Proof.
  intros context_translated value_translated type_translated.
  apply translate_context_of_all2. constructor.
  - unfold translated_decl; cbn. repeat split; assumption || reflexivity.
  - exact (translate_context_all2 _ _ 0 _ _ context_translated).
Qed.

(** Successful translation of one product/let exposes successful translation
    of its declaration and of the term below that binder. *)
Lemma translate_mkProd_or_LetIn_success_inv translate_eliminator Σ decl s t result :
  translate_term translate_eliminator Σ (PElimAst.PElimEnvironment.mkProd_or_LetIn decl s t) = Some result ->
  ∑ declP tP,
    translated_decl translate_eliminator Σ decl declP ×
    (translate_term translate_eliminator Σ t = Some tP).
Proof.
  destruct decl as [name value ty recorded_sort]. destruct value as [value|];
    cbn [PElimAst.PElimEnvironment.mkProd_or_LetIn translate_term]; cbn.
  - destruct (translate_term translate_eliminator Σ value) as [valueP|] eqn:hvalue;
      [|discriminate].
    destruct (translate_term translate_eliminator Σ ty) as [tyP|] eqn:htype;
      [|discriminate].
    destruct (translate_term translate_eliminator Σ t) as [tP|] eqn:hterm;
      [|discriminate].
    intros _. exists (PCUICAst.PCUICEnvironment.vdef name recorded_sort valueP tyP), tP.
    split; [|reflexivity]. unfold translated_decl; cbn. repeat split; assumption || reflexivity.
  - destruct (translate_term translate_eliminator Σ ty) as [tyP|] eqn:htype;
      [|discriminate].
    destruct (translate_term translate_eliminator Σ t) as [tP|] eqn:hterm;
      [|discriminate].
    intros _. exists (PCUICAst.PCUICEnvironment.vass name recorded_sort tyP), tP.
    split; [|reflexivity]. unfold translated_decl; cbn. repeat split; assumption || reflexivity.
Qed.

(** An iterated product/let can translate successfully only if its entire
    telescope and residual term both translate successfully. *)
Lemma translate_it_mkProd_or_LetIn_success_inv translate_eliminator Σ Γ s t result :
  translate_term translate_eliminator Σ
    (PElimAst.PElimEnvironment.it_mkProd_or_LetIn Γ s t) = Some result ->
  ∑ ΓP tP,
    (translate_context translate_eliminator Σ Γ = Some ΓP) ×
    (translate_term translate_eliminator Σ t = Some tP).
Proof.
  induction Γ as [|decl Γ IH] in s, t |- *.
  - intros translated_term. exists [], result. split; [reflexivity|exact translated_term].
  - intros translated_fold. change (translate_term translate_eliminator Σ
      (PElimAst.PElimEnvironment.it_mkProd_or_LetIn Γ
        (PElimAst.PElimEnvironment.sort_of_prod_or_LetIn decl s)
        (PElimAst.PElimEnvironment.mkProd_or_LetIn decl s t)) = Some result) in translated_fold.
    destruct (IH _ _ translated_fold) as [ΓP [innerP [translated_context translated_inner]]].
    destruct (translate_mkProd_or_LetIn_success_inv _ _ _ _ _ _ translated_inner)
      as [declP [tP [related translated_term]]].
    exists (declP :: ΓP), tP. split; [|exact translated_term].
    apply translate_context_of_all2. constructor; [exact related|].
    exact (translate_context_all2 _ _ 0 _ _ translated_context).
Qed.

Local Lemma map_choices_success {A B} (f : A -> option B) args :
  (forall x, In x args -> exists value, f x = Some value) ->
  exists values, map_option_out (map f args) = Some values.
Proof.
  induction args as [|arg args IH]; intros succeeds.
  - exists []; reflexivity.
  - destruct (succeeds arg (or_introl eq_refl)) as [value head].
    destruct (IH ltac:(intros x hx; apply succeeds; now right)) as [values tail].
    cbn. rewrite head, tail. eexists. reflexivity.
Qed.

Local Lemma map2i_choices_success {A B C} (f : nat -> A -> B -> option C) left right :
  (forall i a b, In a left -> In b right -> exists out, f i a b = Some out) ->
  exists out, map_option_out (map2i f left right) = Some out.
Proof.
  unfold map2i. generalize 0 as start.
  induction left as [|a left ih] in right |- *; intros start success; destruct right as [|b right];
    cbn [map2i_rec map_option_out]; try solve [exists []; reflexivity].
  destruct (success start a b (or_introl eq_refl) (or_introl eq_refl)) as [value computed].
  destruct (ih right (S start) ltac:(intros i x y hx hy; apply success; now right)) as [values rest].
  rewrite computed, rest. eexists. reflexivity.
Qed.

(** Empty payloads add no partial computations after the arities pass. Thus
    translating parameters, component indices and arity types suffices. *)
Lemma translate_empty_block_succeeds translate_eliminator Σ kn mib :
  (exists paramsP,
    translate_context translate_eliminator Σ mib.(PElimAst.PElimEnvironment.ind_params) = Some paramsP) ->
  (forall idecl, In idecl mib.(PElimAst.PElimEnvironment.ind_bodies) ->
    (exists indicesP,
      translate_context translate_eliminator Σ idecl.(PElimAst.PElimEnvironment.ind_indices) = Some indicesP) /\
    (exists typeP,
      translate_term translate_eliminator Σ idecl.(PElimAst.PElimEnvironment.ind_type) = Some typeP) /\
    idecl.(PElimAst.PElimEnvironment.ind_ctors) = [] /\
    idecl.(PElimAst.PElimEnvironment.ind_projs) = []) ->
  ∑ mibP, translate_mutual_inductive_body translate_eliminator Σ kn mib = Some mibP.
Proof.
  intros parameters components.
  assert (succeeds : exists mibP,
    translate_mutual_inductive_body translate_eliminator Σ kn mib = Some mibP).
  { destruct parameters as [paramsP translated_parameters].
    unfold translate_context in translated_parameters.
    assert (arity_bodies : exists bodiesP,
      map_option_out (map (fun idecl => DeclarationTranslation.translate_one_inductive_body
        (fun _ => translate_term translate_eliminator Σ)
        #|mib.(PElimAst.PElimEnvironment.ind_params)|
        (PElimAst.PElimEnvironment.context_assumptions mib.(PElimAst.PElimEnvironment.ind_params))
        (PElimAst.PElimEnvironment.arities_body idecl)) mib.(PElimAst.PElimEnvironment.ind_bodies)) = Some bodiesP).
    { apply map_choices_success. intros idecl member.
      destruct (components idecl member)
        as [[indicesP translated_indices] [[typeP translated_type] empty]].
      unfold translate_context in translated_indices.
      unfold DeclarationTranslation.translate_one_inductive_body; cbn.
      rewrite (translate_context_depth _ _ _ 0 _), translated_indices, translated_type.
      cbn. eexists. reflexivity. }
    destruct arity_bodies as [bodiesP translated_bodies].
    assert (arities : exists aritiesP,
      DeclarationTranslation.translate_mutual_inductive_body
        (fun _ => translate_term translate_eliminator Σ)
        (PElimAst.PElimEnvironment.arities_decl mib) = Some aritiesP).
    { unfold DeclarationTranslation.translate_mutual_inductive_body; cbn.
      rewrite translated_parameters, map_map, translated_bodies. eexists. reflexivity. }
    destruct arities as [aritiesP translated_arities].
    assert (completed : exists bodiesP,
      map_option_out (map2i (fun _ => complete_inductive_body translate_eliminator
        (PCUICAst.PCUICEnvironment.add_global_decl Σ.1
          (kn, PCUICAst.PCUICEnvironment.InductiveDecl aritiesP), Σ.2)
        mib.(PElimAst.PElimEnvironment.ind_params))
        mib.(PElimAst.PElimEnvironment.ind_bodies)
        aritiesP.(PCUICAst.PCUICEnvironment.ind_bodies)) = Some bodiesP).
    { apply map2i_choices_success. intros i idecl arity member _.
      destruct (components idecl member) as [indices [arity_type [constructors projections]]].
      unfold complete_inductive_body. rewrite constructors, projections.
      cbn. eexists. reflexivity. }
    destruct completed as [completed_bodies translated_completed].
    unfold translate_mutual_inductive_body.
    rewrite translated_arities. cbn. rewrite translated_completed. eexists. reflexivity. }
  destruct (translate_mutual_inductive_body translate_eliminator Σ kn mib) as [mibP|] eqn:translated.
  - exists mibP. reflexivity.
  - exfalso. destruct succeeds as [mibP made]. discriminate.
Qed.

Section AnnotatedSpines.
Context (translate_eliminator : PCUICAst.PCUICEnvironment.global_env_ext ->
  inductive -> Instance.t -> sort -> option PCUICAst.term).
Context (Σ : PCUICAst.PCUICEnvironment.global_env_ext).

(** Translate the three terms of an application annotation, retaining its
    binder and stored sorts. This is proof bookkeeping for annotated spines. *)
Definition translate_app_annot (annotation : PElimAst.app_annot)
    : option PCUICAst.app_annot :=
  mlet domain <- translate_term translate_eliminator Σ annotation.(PElimAst.aa_dom) ;;
  mlet codomain <- translate_term translate_eliminator Σ annotation.(PElimAst.aa_cod) ;;
  mlet argument <- translate_term translate_eliminator Σ annotation.(PElimAst.aa_arg) ;;
  Some (PCUICAst.mk_app_annot annotation.(PElimAst.aa_name)
    annotation.(PElimAst.aa_sdom) annotation.(PElimAst.aa_scod) domain codomain argument).

(** Successful annotation translation preserves every field separately. *)
Lemma translate_app_annot_fields annotation annotationP :
  translate_app_annot annotation = Some annotationP ->
  (annotationP.(PCUICAst.aa_name) = annotation.(PElimAst.aa_name)) ×
  (annotationP.(PCUICAst.aa_sdom) = annotation.(PElimAst.aa_sdom)) ×
  (annotationP.(PCUICAst.aa_scod) = annotation.(PElimAst.aa_scod)) ×
  (translate_term translate_eliminator Σ annotation.(PElimAst.aa_dom) = Some annotationP.(PCUICAst.aa_dom)) ×
  (translate_term translate_eliminator Σ annotation.(PElimAst.aa_cod) = Some annotationP.(PCUICAst.aa_cod)) ×
  (translate_term translate_eliminator Σ annotation.(PElimAst.aa_arg) = Some annotationP.(PCUICAst.aa_arg)).
Proof.
  unfold translate_app_annot.
  destruct (translate_term translate_eliminator Σ annotation.(PElimAst.aa_dom)) as [domain|] eqn:domain_at; [|discriminate].
  destruct (translate_term translate_eliminator Σ annotation.(PElimAst.aa_cod)) as [codomain|] eqn:codomain_at; [|discriminate].
  destruct (translate_term translate_eliminator Σ annotation.(PElimAst.aa_arg)) as [argument|] eqn:argument_at; [|discriminate].
  intros equality. inversion equality; subst annotationP.
  repeat split; assumption || reflexivity.
Qed.

(** Equal selected arguments remain equal even when their annotations differ. *)
Lemma translate_app_annot_arg_eq annotation annotation' annotationP annotationP' :
  translate_app_annot annotation = Some annotationP ->
  translate_app_annot annotation' = Some annotationP' ->
  annotation.(PElimAst.aa_arg) = annotation'.(PElimAst.aa_arg) ->
  annotationP.(PCUICAst.aa_arg) = annotationP'.(PCUICAst.aa_arg).
Proof.
  intros translated translated' equal.
  destruct (translate_app_annot_fields _ _ translated) as [_ [_ [_ [_ [_ argument]]]]].
  destruct (translate_app_annot_fields _ _ translated') as [_ [_ [_ [_ [_ argument']]]]].
  rewrite equal, argument' in argument. now injection argument.
Qed.

(** Translating an annotated application reconstructs the same target node. *)
Lemma translate_mkApp annotation annotationP head headP :
  translate_app_annot annotation = Some annotationP ->
  translate_term translate_eliminator Σ head = Some headP ->
  translate_term translate_eliminator Σ (PElimAst.mkApp annotation head) =
    Some (PCUICAst.mkApp annotationP headP).
Proof.
  unfold translate_app_annot, PElimAst.mkApp. cbn [translate_term].
  destruct (translate_term translate_eliminator Σ annotation.(PElimAst.aa_dom)); [|discriminate].
  destruct (translate_term translate_eliminator Σ annotation.(PElimAst.aa_cod)); [|discriminate].
  destruct (translate_term translate_eliminator Σ annotation.(PElimAst.aa_arg)); [|discriminate].
  intros translated head_translation. inversion translated; subst annotationP.
  now rewrite head_translation.
Qed.

(** A successful annotation traversal commutes with ordinary spine application. *)
Lemma translate_mkApps annotations annotationsP head headP :
  map_option_out (map translate_app_annot annotations) = Some annotationsP ->
  translate_term translate_eliminator Σ head = Some headP ->
  translate_term translate_eliminator Σ (PElimAst.mkApps head annotations) =
    Some (PCUICAst.mkApps headP annotationsP).
Proof.
  induction annotations as [|annotation annotations ih] in annotationsP, head, headP |- *.
  - cbn. intros translated head_translation. inversion translated. exact head_translation.
  - cbn [map map_option_out].
    destruct (translate_app_annot annotation) as [annotationP|] eqn:translated; [|discriminate].
    destruct (map_option_out _) as [tail|] eqn:rest; [|discriminate].
    intros equality head_translation. inversion equality; subst annotationsP.
    cbn [PElimAst.mkApps PCUICAst.mkApps].
    eapply ih; [reflexivity|]. eapply translate_mkApp; eassumption.
Qed.

(** Success of an application exposes the translated head and annotation. *)
Lemma translate_mkApp_success_inv annotation head out :
  translate_term translate_eliminator Σ (PElimAst.mkApp annotation head) = Some out ->
  ∑ annotationP headP,
    (translate_app_annot annotation = Some annotationP) ×
    (translate_term translate_eliminator Σ head = Some headP) ×
    (out = PCUICAst.mkApp annotationP headP).
Proof.
  unfold PElimAst.mkApp. cbn [translate_term].
  destruct (translate_term translate_eliminator Σ annotation.(PElimAst.aa_dom)) as [domain|] eqn:domain_at; [|discriminate].
  destruct (translate_term translate_eliminator Σ annotation.(PElimAst.aa_cod)) as [codomain|] eqn:codomain_at; [|discriminate].
  destruct (translate_term translate_eliminator Σ head) as [headP|] eqn:head_at; [|discriminate].
  destruct (translate_term translate_eliminator Σ annotation.(PElimAst.aa_arg)) as [argument|] eqn:argument_at; [|discriminate].
  intros equality. inversion equality; subst out.
  exists (PCUICAst.mk_app_annot annotation.(PElimAst.aa_name)
    annotation.(PElimAst.aa_sdom) annotation.(PElimAst.aa_scod) domain codomain argument), headP.
  split.
  - unfold translate_app_annot. now rewrite domain_at, codomain_at, argument_at.
  - split; reflexivity.
Qed.

(** Recover the successful annotation traversal from a translated full spine. *)
Lemma translate_mkApps_success_inv annotations head out :
  translate_term translate_eliminator Σ (PElimAst.mkApps head annotations) = Some out ->
  ∑ annotationsP headP,
    (map_option_out (map translate_app_annot annotations) = Some annotationsP) ×
    (translate_term translate_eliminator Σ head = Some headP) ×
    (out = PCUICAst.mkApps headP annotationsP).
Proof.
  induction annotations as [|annotation annotations ih] in head, out |- *.
  - cbn. intros translated. exists [], out. split; [reflexivity|]. split; [exact translated|reflexivity].
  - cbn [PElimAst.mkApps]. intros translated.
    destruct (ih _ _ translated) as [tailP [appliedP [tail_at [application_at result]]]].
    destruct (translate_mkApp_success_inv _ _ _ application_at)
      as [annotationP [headP [annotation_at [head_at applied]]]].
    exists (annotationP :: tailP), headP. split.
    + cbn [map map_option_out]. now rewrite annotation_at, tail_at.
    + split; [exact head_at|]. cbn [PCUICAst.mkApps]. now rewrite <- applied.
Qed.

End AnnotatedSpines.

Section ComparisonTelescopeInstantiation.
Context (translate_eliminator : PCUICAst.PCUICEnvironment.global_env_ext ->
  inductive -> Instance.t -> sort -> option PCUICAst.term).
Context (Σ : PCUICAst.PCUICEnvironment.global_env_ext).
Hypothesis expansions_closed : forall ind u s body,
  translate_eliminator Σ ind u s = Some body -> PCUICAst.closedn 0 body = true.
Context (comparison_source : PElimAst.PElimEnvironment.context -> PElimAst.term -> PElimAst.term -> PElimAst.term -> Type)
  (comparison_target : PCUICAst.PCUICEnvironment.context -> PCUICAst.term -> PCUICAst.term -> PCUICAst.term -> Type).
Context (Γ : PElimAst.PElimEnvironment.context)
  (ΓP : PCUICAst.PCUICEnvironment.context).
Hypothesis translate_argument_comparison : forall arg arg' ty,
  comparison_source Γ arg arg' ty ->
  ∑ argP argP' tyP,
    (translate_term translate_eliminator Σ arg = Some argP) ×
    (translate_term translate_eliminator Σ arg' = Some argP') ×
    (translate_term translate_eliminator Σ ty = Some tyP) ×
    comparison_target ΓP argP argP' tyP.

(** A dependent argument comparison transports with its left-substitution
    telescope, independently of the concrete conversion relation. *)
Lemma translate_cumul_ctx_inst args args' Δ ΔP :
  PElimCumulativitySpec.conv_ctx_inst comparison_source Γ args args' Δ ->
  translate_context translate_eliminator Σ Δ = Some ΔP ->
  ∑ argsP argsP',
    (map_option_out (map (translate_term translate_eliminator Σ) args) = Some argsP) ×
    (map_option_out (map (translate_term translate_eliminator Σ) args') = Some argsP') ×
    PCUICCumulativitySpec.conv_ctx_inst comparison_target ΓP argsP argsP' ΔP.
Proof.
  intros instantiation. induction instantiation as
    [|na s ty arg arg' inst inst' Δ compared_arg rest IH|na s value ty inst inst' Δ rest IH] in ΔP |- *.
  - cbn [translate_context DeclarationTranslation.translate_context].
    intros h. inversion h; subst ΔP. exists [], []. split; [reflexivity|]. split; [reflexivity|constructor].
  - intros h. unfold translate_context in h.
    cbn [DeclarationTranslation.translate_context DeclarationTranslation.translate_decl] in h.
    destruct (DeclarationTranslation.translate_context
      (fun _ => translate_term translate_eliminator Σ) 0 Δ) as [tailP|] eqn:htail;
      [|discriminate].
    unfold DeclarationTranslation.translate_decl in h. cbn in h.
    destruct (translate_term translate_eliminator Σ ty) as [tyP|] eqn:htype;
      [|discriminate].
    cbn in h. inversion h; subst ΔP.
    destruct (translate_argument_comparison _ _ _ compared_arg)
      as [argP [argP' [typeP [harg [harg' [htypeP comparison_argP]]]]]].
    rewrite htype in htypeP. injection htypeP as <-.
    assert (translated_substitution :
      map_option_out (map (translate_term translate_eliminator Σ) [arg]) = Some [argP]).
    { cbn. now rewrite harg. }
    pose proof (translate_subst_telescope _ _ expansions_closed _ _ _ _ 0
      translated_substitution htail) as translated_tail.
    destruct (IH _ translated_tail) as [instP [instP' [translated_inst [translated_inst' compared_inst]]]].
    exists (argP :: instP), (argP' :: instP'). split.
    + cbn. now rewrite harg, translated_inst.
    + split; [cbn; now rewrite harg', translated_inst'|constructor; assumption].
  - intros h. unfold translate_context in h.
    cbn [DeclarationTranslation.translate_context DeclarationTranslation.translate_decl] in h.
    destruct (DeclarationTranslation.translate_context
      (fun _ => translate_term translate_eliminator Σ) 0 Δ) as [tailP|] eqn:htail;
      [|discriminate].
    unfold DeclarationTranslation.translate_decl in h. cbn in h.
    destruct (translate_term translate_eliminator Σ ty) as [tyP|] eqn:htype;
      [|discriminate].
    destruct (translate_term translate_eliminator Σ value) as [valueP|] eqn:hvalue;
      [|discriminate].
    cbn in h. inversion h; subst ΔP.
    assert (translated_substitution :
      map_option_out (map (translate_term translate_eliminator Σ) [value]) = Some [valueP]).
    { cbn. now rewrite hvalue. }
    pose proof (translate_subst_telescope _ _ expansions_closed _ _ _ _ 0
      translated_substitution htail) as translated_tail.
    destruct (IH _ translated_tail) as [instP [instP' [translated_inst [translated_inst' compared_inst]]]].
    exists instP, instP'. split; [exact translated_inst|].
    split; [exact translated_inst'|constructor; exact compared_inst].
Qed.
End ComparisonTelescopeInstantiation.

Section PrimitiveComparisons.
Context (translate_eliminator : PCUICAst.PCUICEnvironment.global_env_ext ->
  inductive -> Instance.t -> sort -> option PCUICAst.term).
Context (Σ : PCUICAst.PCUICEnvironment.global_env_ext).
Context (comparison_source : PElimAst.PElimEnvironment.context ->
  PElimAst.term -> PElimAst.term -> PElimAst.term -> Type)
  (comparison_target : PCUICAst.PCUICEnvironment.context ->
  PCUICAst.term -> PCUICAst.term -> PCUICAst.term -> Type).
Context (Γ : PElimAst.PElimEnvironment.context)
  (ΓP : PCUICAst.PCUICEnvironment.context).
Context (universes_source universes_target : Universe.t -> Universe.t -> Prop).
Hypothesis translate_universe_comparison : forall u u',
  universes_source u u' -> universes_target u u'.
Hypothesis translate_payload_comparison : forall value value' ty,
  comparison_source Γ value value' ty ->
  ∑ valueP valueP' tyP,
    (translate_term translate_eliminator Σ value = Some valueP) ×
    (translate_term translate_eliminator Σ value' = Some valueP') ×
    (translate_term translate_eliminator Σ ty = Some tyP) ×
    comparison_target ΓP valueP valueP' tyP.

(** Primitive comparison transports the array's type, default and pairwise
    values using the same comparison callback as ordinary terms. *)
Lemma translate_cumul_prims primitive primitive' :
  PElimCumulativitySpec.conv_prims comparison_source universes_source Γ primitive primitive' ->
  ∑ primitiveP primitiveP',
    (translate_term translate_eliminator Σ (PElimAst.tPrim primitive) = Some (PCUICAst.tPrim primitiveP)) ×
    (translate_term translate_eliminator Σ (PElimAst.tPrim primitive') = Some (PCUICAst.tPrim primitiveP')) ×
    PCUICCumulativitySpec.conv_prims comparison_target universes_target ΓP primitiveP primitiveP'.
Proof.
  intros comparison. destruct comparison as
    [integer|float|string|array array' universes compared_type compared_default compared_values].
  1-3: eexists _, _; split; [reflexivity|]; split; [reflexivity|constructor].
  destruct (translate_payload_comparison _ _ _ compared_type)
    as [typeP [typeP' [sortP [translated_type [translated_type' [translated_sort type_comparison]]]]]].
  cbn [translate_term] in translated_sort. injection translated_sort as <-.
  destruct (translate_payload_comparison _ _ _ compared_default)
    as [defaultP [defaultP' [default_typeP
      [translated_default [translated_default' [translated_default_type default_comparison]]]]]].
  rewrite translated_type in translated_default_type. injection translated_default_type as <-.
  assert (values_translation : ∑ valuesP valuesP',
    (map_option_out (map (translate_term translate_eliminator Σ) array.(array_value)) = Some valuesP) ×
    (map_option_out (map (translate_term translate_eliminator Σ) array'.(array_value)) = Some valuesP') ×
    All2 (fun valueP valueP' => comparison_target ΓP valueP valueP' typeP) valuesP valuesP').
  { induction compared_values as [|value value' values values' compared_value tail ih].
    - exists [], []. split; [reflexivity|]. split; [reflexivity|constructor].
    - destruct (translate_payload_comparison _ _ _ compared_value)
        as [valueP [valueP' [value_typeP
          [translated_value [translated_value' [translated_value_type value_comparison]]]]]].
      rewrite translated_type in translated_value_type. injection translated_value_type as <-.
      destruct ih as [valuesP [valuesP' [translated_values [translated_values' values_comparison]]]].
      exists (valueP :: valuesP), (valueP' :: valuesP'). split.
      + cbn. now rewrite translated_value, translated_values.
      + split; [cbn; now rewrite translated_value', translated_values'|constructor; assumption]. }
  destruct values_translation as [valuesP [valuesP'
    [translated_values [translated_values' values_comparison]]]].
  exists (primArray; primArrayModel
    {| array_universe := array.(array_universe); array_type := typeP;
       array_default := defaultP; array_value := valuesP |}),
    (primArray; primArrayModel
    {| array_universe := array'.(array_universe); array_type := typeP';
       array_default := defaultP'; array_value := valuesP' |}).
  split.
  - cbn. now rewrite translated_type, translated_default, translated_values.
  - split.
    + cbn. now rewrite translated_type', translated_default', translated_values'.
    + constructor; try assumption. now apply translate_universe_comparison.
Qed.
End PrimitiveComparisons.

Section MovableTelescope.
Context (translate_eliminator : PCUICAst.PCUICEnvironment.global_env_ext ->
  inductive -> Instance.t -> sort -> option PCUICAst.term).
Context (Σ : PCUICAst.PCUICEnvironment.global_env_ext).

Local Abbreviation source_erase := PElimCumulativitySpec.InductiveMovability.erase_annotations.
Local Abbreviation target_erase := PCUICEraseAnnotations.erase_annotations.
Local Abbreviation source_entry := PElimCumulativitySpec.InductiveMovability.entry_movable.
Local Abbreviation source_tel := PElimCumulativitySpec.InductiveMovability.movable_tel.
Local Abbreviation source_other := PElimCumulativitySpec.InductiveMovability.other_entry.

(** Interpret the erased shapes accepted by the movable telescope check. *)
Local Definition movable_erased_entry (t : PElimAst.term) : option PCUICAst.term :=
  match t with
  | PElimAst.tRel j => Some (PCUICAst.tRel j)
  | PElimAst.tSort s => Some (PCUICAst.tSort s)
  | PElimAst.tInd ind u [] => Some (PCUICAst.tInd ind u [])
  | PElimAst.tConstruct ind k u [] => Some (PCUICAst.tConstruct ind k u [])
  | PElimAst.tProd na _ _ (PElimAst.tRel j) (PElimAst.tSort s) =>
      Some (PCUICAst.tProd na er_sort er_sort (PCUICAst.tRel j) (PCUICAst.tSort s))
  | _ => None
  end.

Local Lemma translate_movable_erased_entry t tP entry :
  movable_erased_entry (source_erase t) = Some entry ->
  translate_term translate_eliminator Σ t = Some tP ->
  target_erase tP = entry.
Proof.
  induction t in tP, entry |- *;
    cbn [source_erase movable_erased_entry translate_term bind option_monad];
    try discriminate.
  - intros [= <-] [= <-]. reflexivity.
  - intros [= <-] [= <-]. reflexivity.
  - destruct (translate_term translate_eliminator Σ t) as [child|] eqn:translated;
      [|intros; discriminate].
    intros shape [= <-]. cbn [target_erase]. eapply IHt; eauto.
  - destruct (source_erase t1) eqn:domain_shape; try discriminate.
    destruct (source_erase t2) eqn:codomain_shape; try discriminate.
    destruct (translate_term translate_eliminator Σ t1) as [domain|] eqn:translated_domain;
      [|intros; discriminate].
    destruct (translate_term translate_eliminator Σ t2) as [codomain|] eqn:translated_codomain;
      [|intros; discriminate].
    intros [= <-] [= <-].
    cbn [target_erase]. f_equal.
    + eapply IHt1; eauto.
    + eapply IHt2; eauto.
  - destruct args; cbn; try discriminate. intros [= <-] [= <-]. reflexivity.
  - destruct args; cbn; try discriminate. intros [= <-] [= <-]. reflexivity.
  - destruct (translate_term translate_eliminator Σ t1) as [arity|] eqn:translated_arity;
      [|intros; discriminate].
    destruct (translate_term translate_eliminator Σ t2) as [child|] eqn:translated_child;
      [|intros; discriminate].
    intros shape [= <-]. cbn [target_erase]. eapply IHt2; eauto.
Qed.

(** An earlier sort entry remains a sort at the same de Bruijn position. *)
Local Definition movable_prefix (pre : list PElimAst.term) (preP : list PCUICAst.term) :=
  forall index s, nth_error pre index = Some (PElimAst.tSort s) ->
  nth_error preP index = Some (PCUICAst.tSort s).

Local Lemma translate_movable_entry pre preP t tP :
  movable_prefix pre preP ->
  translate_term translate_eliminator Σ t = Some tP ->
  source_entry pre t = true ->
  PCUICCumulativitySpec.entry_movable preP tP = true ×
  PCUICCumulativitySpec.other_entry tP = source_other t.
Proof.
  intros prefix translated movable.
  unfold source_entry in movable.
  destruct (source_erase t) eqn:erased; cbn in movable; try discriminate.
  all: repeat match type of movable with
    | context [match ?raw with _ => _ end] =>
      is_var raw;
      lazymatch type of raw with
      | PElimAst.term => destruct raw; cbn in movable; try discriminate
      | list PElimAst.term => destruct raw; cbn in movable; try discriminate
      end
    end.
  all: pose proof (translate_movable_erased_entry t tP _
    ltac:(rewrite erased; reflexivity) translated) as erasedP.
  all: unfold PCUICCumulativitySpec.entry_movable, PCUICCumulativitySpec.other_entry,
    source_other; rewrite erased, erasedP; cbn in *.
  all: split; [|reflexivity]; try assumption.
  all: match type of movable with
    | context [nth_error ?entries ?index] =>
      destruct (nth_error entries index) as [entry|] eqn:selected; [|discriminate];
      destruct entry; try discriminate;
      now rewrite (prefix _ _ selected)
    end.
Qed.

Lemma translate_movable_telescope context contextP :
  translate_context translate_eliminator Σ context = Some contextP ->
  source_tel [] context = true ->
  PCUICCumulativitySpec.movable_tel [] contextP = true ×
  All2 (fun decl declP =>
    PCUICCumulativitySpec.other_entry declP.(decl_type) = source_other decl.(decl_type))
    context contextP.
Proof.
  intros translated.
  pose proof (translate_context_all2 _ _ _ _ _ translated) as related.
  clear translated.
  assert (empty_prefix : movable_prefix [] []).
  { intros index. destruct index; discriminate. }
  generalize empty_prefix. generalize (@nil PCUICAst.term) as preP.
  generalize (@nil PElimAst.term) as pre.
  induction related as [|decl declP tail tailP head rest IH];
    intros pre preP prefix movable; [split; [reflexivity|constructor]|].
  destruct head as [_ [_ [translated_type translated_body]]].
  cbn [source_tel] in movable.
  destruct decl.(decl_body) eqn:body, declP.(decl_body) eqn:bodyP;
    try discriminate; try contradiction.
  apply andb_true_iff in movable as [movable_head movable_tail].
  destruct (translate_movable_entry pre preP _ _ prefix translated_type movable_head)
    as [movable_headP other].
  assert (prefix_cons : movable_prefix (source_erase decl.(decl_type) :: pre)
    (target_erase declP.(decl_type) :: preP)).
  { intros [|index] s selected; [|exact (prefix index s selected)].
    cbn in *. injection selected as selected.
    f_equal. eapply translate_movable_erased_entry; [|exact translated_type].
    now rewrite selected. }
  destruct (IH _ _ prefix_cons movable_tail) as [movable_tailP tail_other].
  split.
  - cbn [PCUICCumulativitySpec.movable_tel].
    now rewrite bodyP, movable_headP, movable_tailP.
  - now constructor.
Qed.

End MovableTelescope.

Section ArgumentLifts.
Context (translate_eliminator : PCUICAst.PCUICEnvironment.global_env_ext ->
  inductive -> Instance.t -> sort -> option PCUICAst.term).
Context (Σ : PCUICAst.PCUICEnvironment.global_env_ext).

(** A structural universe lift remains the same kind of lift after translation. *)
Lemma translate_argument_lifts args args' argsP argsP' :
  All2 PElimCumulativitySpec.up_shape args args' ->
  map_option_out (map (translate_term translate_eliminator Σ) args) = Some argsP ->
  map_option_out (map (translate_term translate_eliminator Σ) args') = Some argsP' ->
  All2 PCUICCumulativitySpec.up_shape argsP argsP'.
Proof.
  induction 1 as [|arg arg' args args' shape rest IH] in argsP, argsP' |- *; cbn.
  - intros [= <-] [= <-]. constructor.
  - destruct (translate_term translate_eliminator Σ arg) as [value|] eqn:translated;
      [|discriminate].
    destruct (translate_term translate_eliminator Σ arg') as [value'|] eqn:translated';
      [|discriminate].
    destruct (map_option_out (map (translate_term translate_eliminator Σ) args))
      as [tail|] eqn:translated_tail; [|discriminate].
    destruct (map_option_out (map (translate_term translate_eliminator Σ) args'))
      as [tail'|] eqn:translated_tail'; [|discriminate].
    intros [= <-] [= <-]. constructor; [|now apply IH].
    destruct shape as [a|s s' a|T s' a].
    + rewrite translated in translated'. injection translated' as <-. constructor.
    + cbn [translate_term bind option_monad] in translated'.
      rewrite translated in translated'. injection translated' as <-. constructor.
    + cbn [translate_term bind option_monad] in translated'.
      destruct (translate_term translate_eliminator Σ T); [|discriminate].
      rewrite translated in translated'. injection translated' as <-. constructor.
Qed.

End ArgumentLifts.

Section MotiveTelescopeTransport.
Context (translate_eliminator : PCUICAst.PCUICEnvironment.global_env_ext ->
  inductive -> Instance.t -> sort -> option PCUICAst.term).
Context (Σ : PCUICAst.PCUICEnvironment.global_env_ext).
Local Abbreviation trans := (translate_term translate_eliminator Σ).
Local Abbreviation context_at := (translate_context translate_eliminator Σ).

(** The chosen binder names can be copied across translated declarations. *)
Lemma translate_context_set_names names Γ ΓP :
  context_at Γ = Some ΓP ->
  context_at (map2 PElimAst.PElimEnvironment.set_binder_name names Γ) =
    Some (map2 PCUICAst.PCUICEnvironment.set_binder_name names ΓP).
Proof.
  intro translated. apply translate_context_of_all2.
  pose proof (translate_context_all2 _ _ 0 _ _ translated) as related.
  clear translated.
  induction related in names |- *; destruct names; cbn [map2]; try constructor.
  - destruct r as [_ [sorts [types bodies]]].
    unfold translated_decl, PElimAst.PElimEnvironment.set_binder_name,
      PCUICAst.PCUICEnvironment.set_binder_name; cbn.
    repeat split; assumption || reflexivity.
  - apply IHrelated.
Qed.

Hypothesis expansions_closed : forall ind u s body,
  translate_eliminator Σ ind u s = Some body -> PCUICAst.closedn 0 body = true.

(** Preserve simultaneous substitution at the context-relative binder cutoffs. *)
Lemma translate_subst_context σ σP k Δ ΔP :
  map_option_out (map trans σ) = Some σP ->
  context_at Δ = Some ΔP ->
  context_at (PElimAst.PElimEnvironment.subst_context σ k Δ) =
    Some (PCUICAst.PCUICEnvironment.subst_context σP k ΔP).
Proof.
  intros substitutions translated. apply translate_context_of_all2.
  rewrite PElimAst.PElimEnvironment.subst_context_alt,
    PCUICAst.PCUICEnvironment.subst_context_alt,
    (translate_context_length _ _ _ _ translated).
  apply All2_mapi. eapply All2_impl.
  - exact (translate_context_all2 _ _ 0 _ _ translated).
  - intros decl declP related i.
    eapply translated_decl_subst; eassumption.
Qed.

(** Translating the expanded values of the lets gives the target substitution. *)
Lemma translate_extended_subst Γ ΓP k :
  context_at Γ = Some ΓP ->
  map_option_out (map trans (PElimAst.PElimEnvironment.extended_subst Γ k)) =
    Some (PCUICAst.PCUICEnvironment.extended_subst ΓP k).
Proof.
  intro translated.
  pose proof (translate_context_all2 _ _ 0 _ _ translated) as related.
  clear translated.
  induction related as [|decl declP tail tailP [_ [_ [_ values]]] rest IH] in k |- *.
  - reflexivity.
  - cbn [PElimAst.PElimEnvironment.extended_subst PCUICAst.PCUICEnvironment.extended_subst].
    destruct (decl_body decl) as [value|], (decl_body declP) as [valueP|];
      cbn in values; try contradiction.
    + cbn [map map_option_out].
      pose proof (translate_context_of_all2 _ _ _ _ rest) as tail_at.
      pose proof (translate_context_assumptions _ _ _ _ tail_at) as assumptions_count.
      rewrite !PElimAst.PElimEnvironment.extended_subst_length,
        !PCUICAst.PCUICEnvironment.extended_subst_length,
        (translate_context_length _ _ _ _ tail_at), assumptions_count.
      rewrite (translate_term_subst _ _ expansions_closed _ _ _ _ (IH k)).
      rewrite (translate_term_lift _ _ expansions_closed), values, (IH k).
      reflexivity.
    + cbn [map map_option_out translate_term]. rewrite IH. reflexivity.
Qed.

(** Expand parameter lets before substituting the supplied parameters. *)
Lemma translate_expand_lets_context Γ ΓP Δ ΔP :
  context_at Γ = Some ΓP -> context_at Δ = Some ΔP ->
  context_at (PElimAst.PElimEnvironment.expand_lets_ctx Γ Δ) =
    Some (PCUICAst.PCUICEnvironment.expand_lets_ctx ΓP ΔP).
Proof.
  intros parameters telescope.
  unfold PElimAst.PElimEnvironment.expand_lets_ctx, PElimAst.PElimEnvironment.expand_lets_k_ctx,
    PCUICAst.PCUICEnvironment.expand_lets_ctx, PCUICAst.PCUICEnvironment.expand_lets_k_ctx.
  rewrite <- (translate_context_length _ _ _ _ parameters),
    <- (translate_context_assumptions _ _ _ _ parameters).
  apply translate_subst_context; [now apply translate_extended_subst|].
  eapply translate_lift_context; eassumption.
Qed.

Lemma translate_motive_arguments ind mib idecl u params paramsP parameter_contextP argumentsP :
  context_at (PElimAst.PElimEnvironment.subst_instance_context u mib.(PElimAst.PElimEnvironment.ind_params)) =
    Some parameter_contextP ->
  context_at (PElimEmptySignature.argument_context ind mib idecl u) = Some argumentsP ->
  map_option_out (map trans params) = Some paramsP ->
  context_at (PElimEliminators.motive_arguments ind mib idecl u params) =
    Some (PCUICAst.PCUICEnvironment.subst_context (List.rev paramsP) 0
      (PCUICAst.PCUICEnvironment.expand_lets_ctx parameter_contextP argumentsP)).
Proof.
  intros parameters arguments values.
  unfold PElimEliminators.motive_arguments.
  apply translate_subst_context.
  - pose proof (translate_terms_all2 _ _ _ _ values) as related.
    apply All2_rev in related.
    induction related as [|arg argP tail tailP head rest IH]; [reflexivity|].
    cbn. now rewrite head, IH.
  - now apply translate_expand_lets_context.
Qed.

End MotiveTelescopeTransport.
