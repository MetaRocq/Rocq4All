(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils MROption.
From MetaRocq.Common Require Import BasicAst Universes Environment EnvironmentTranslation.
From MetaRocq.Utils Require Import monad_utils.
Import MRMonadNotation.
Local Open Scope monad_scope.

Module EnvironmentTranslationLemmas (S : Term) (SE : EnvironmentSig S)
    (T : Term) (TE : EnvironmentSig T).
Module Translation := EnvironmentTranslation S SE T TE.
Import Translation.

(** The declaration passed to the term translator is at the depth of its tail. *)
Lemma translate_context_nth_error f depth Γ Γ' n d :
  translate_context f depth Γ = Some Γ' ->
  nth_error Γ n = Some d ->
  ∑ d', nth_error Γ' n = Some d' ×
    translate_decl f (depth + #|skipn (S n) Γ|) d = Some d'.
Proof.
  induction Γ as [|decl Γ ih] in Γ', n, d |- *.
  - destruct n; discriminate.
  - cbn [translate_context].
    destruct (translate_context f depth Γ) as [tail|] eqn:translated_tail;
      [|discriminate].
    destruct (translate_decl f (depth + #|Γ|) decl) as [head|] eqn:translated_head;
      [|discriminate].
    intros translated. injection translated as <-.
    destruct n as [|n]; cbn [nth_error List.skipn].
    + intros selected. injection selected as <-.
      exists head. split; [reflexivity|exact translated_head].
    + exact (ih tail n d eq_refl).
Qed.

(** If the callback ignores depth, the context traversal does so as well. *)
Lemma translate_context_depth f depth depth' Γ :
  translate_context (fun _ => f) depth Γ =
  translate_context (fun _ => f) depth' Γ.
Proof.
  induction Γ as [|d Γ ih]; [reflexivity|].
  cbn [translate_context]. rewrite ih. reflexivity.
Qed.

(** A depth-independent declaration relation characterizes successful context
    translation. This allows reversing and appending related telescopes. *)
Lemma translate_context_declarations f depth Γ Γ' :
  (translate_context (fun _ => f) depth Γ = Some Γ' ->
    All2 (fun d d' => translate_decl (fun _ => f) 0 d = Some d') Γ Γ') ×
  (All2 (fun d d' => translate_decl (fun _ => f) 0 d = Some d') Γ Γ' ->
    translate_context (fun _ => f) depth Γ = Some Γ').
Proof.
  split.
  - induction Γ as [|d Γ ih] in Γ' |- *; cbn [translate_context].
    + intro translated. injection translated as <-. constructor.
    + destruct (translate_context (fun _ => f) depth Γ) as [tail|]; cbn [bind option_monad]; [|discriminate].
      destruct (translate_decl (fun _ => f) (depth + #|Γ|) d) as [head|] eqn:head_at;
        [|discriminate].
      intro translated. injection translated as <-.
      constructor; [exact head_at|exact (ih _ eq_refl)].
  - intro related. induction related as [|d d' Γ Γ' head tail ih]; [reflexivity|].
    cbn [translate_context].
    change ((mlet tail <- translate_context (fun _ => f) depth Γ ;;
      mlet head' <- translate_decl (fun _ => f) 0 d ;; Some (head' :: tail)) =
      Some (d' :: Γ')).
    now rewrite ih, head.
Qed.

(** Apply corresponding indexed transformations to translated telescopes. *)
Lemma translate_context_mapi f depth Γ Γ' g g' :
  (forall d d' i, translate_decl (fun _ => f) 0 d = Some d' ->
    translate_decl (fun _ => f) 0 (g i d) = Some (g' i d')) ->
  translate_context (fun _ => f) depth Γ = Some Γ' ->
  translate_context (fun _ => f) depth (mapi g Γ) = Some (mapi g' Γ').
Proof.
  intros compatible translated.
  apply (translate_context_declarations _ _ _ _).2, All2_mapi.
  eapply All2_impl.
  - exact ((translate_context_declarations f depth Γ Γ').1 translated).
  - intros d d' related i. now apply compatible.
Qed.

(** Extend a translated prefix with a declaration translated in its own
    universe extension. This equation is independent of declaration typing. *)
Lemma translate_global_declarations_cons translate_declaration univs retro
    decls decls' kn decl decl' :
  translate_global_declarations translate_declaration univs retro decls = Some decls' ->
  translate_declaration (TE.mk_global_env univs decls' retro, declaration_universes decl)
    kn decl = Some decl' ->
  translate_global_declarations translate_declaration univs retro ((kn, decl) :: decls) =
    Some ((kn, decl') :: decls').
Proof.
  intros prefix head. cbn [translate_global_declarations].
  rewrite prefix. cbn [bind option_monad]. now rewrite head.
Qed.

(** Build a translated environment together with a certificate on its
    declarations. The step receives the successful translation of its prefix
    and the source and target certificates at that point. *)
Lemma translate_global_declarations_ind
    translate_declaration univs retro
    (source_ok : SE.global_declarations -> Type) (target_ok : TE.global_declarations -> Type) :
  target_ok [] ->
  (forall kn decl decls, source_ok ((kn, decl) :: decls) -> source_ok decls) ->
  (forall kn decl decls decls',
    source_ok ((kn, decl) :: decls) ->
    translate_global_declarations translate_declaration univs retro decls = Some decls' ->
    target_ok decls' ->
    ∑ decl', translate_declaration
      (TE.mk_global_env univs decls' retro, declaration_universes decl) kn decl = Some decl' ×
      target_ok ((kn, decl') :: decls')) ->
  forall decls, source_ok decls ->
  ∑ decls', translate_global_declarations translate_declaration univs retro decls = Some decls' ×
    target_ok decls'.
Proof.
  intros empty tail step decls.
  induction decls as [|[kn decl] decls ih]; intro source.
  - exists []; split; [reflexivity | exact empty].
  - destruct (ih (tail kn decl decls source)) as [decls' [prefix target]].
    destruct (step kn decl decls decls' source prefix target) as [decl' [head complete]].
    exists ((kn, decl') :: decls'). split; [| exact complete].
    now apply translate_global_declarations_cons.
Qed.

(** Declaration names are retained even when the callback changes the body. *)
Lemma translate_global_declarations_names translate_declaration univs retro decls translated :
  translate_global_declarations translate_declaration univs retro decls = Some translated ->
  map fst translated = map fst decls.
Proof.
  induction decls as [|[name decl] decls ih] in translated |- *;
    cbn [translate_global_declarations].
  - intros eq. now injection eq as <-.
  - destruct (translate_global_declarations
      translate_declaration univs retro decls) as [tail|]; cbn [bind option_monad]; [|discriminate].
    destruct (translate_declaration
      (TE.mk_global_env univs tail retro, declaration_universes decl) name decl) as [head|];
      [|discriminate].
    intros eq. injection eq as <-. cbn. now rewrite (ih _ eq_refl).
Qed.

(** Recover the target declaration and the exact prefix used to translate
    it. Source and target lookups follow the same sequence of names. *)
Lemma translate_global_declarations_lookup translate_declaration univs retro
    decls translated kn decl :
  translate_global_declarations translate_declaration univs retro decls = Some translated ->
  SE.lookup_global decls kn = Some decl ->
  ∑ decl', TE.lookup_global translated kn = Some decl' ×
    (∑ prefix newer,
      translated = newer ++ ((kn, decl') :: prefix) ×
      translate_declaration
        (TE.mk_global_env univs prefix retro, declaration_universes decl)
        kn decl = Some decl').
Proof.
  induction decls as [|[name declaration] decls ih] in translated |- *;
    cbn [translate_global_declarations SE.lookup_global fst snd]; [discriminate|].
  destruct (translate_global_declarations translate_declaration univs retro decls) as [prefix|]; cbn [bind option_monad];
    [|discriminate].
  destruct (translate_declaration
    (TE.mk_global_env univs prefix retro, declaration_universes declaration) name declaration)
    as [head|] eqn:head_at; [|discriminate].
  intros translated_at. injection translated_at as <-.
  cbn [TE.lookup_global fst snd].
  destruct (kn == name) eqn:matches.
  - apply eqb_eq in matches. subst name. intro declaration_at. injection declaration_at as <-.
    exists head. split; [|exists prefix, []; exact (eq_refl, head_at)].
    reflexivity.
  - intros declaration_at.
    destruct (ih _ eq_refl declaration_at) as [decl' [found [older [newer [shape step]]]]].
    exists decl'. split; [exact found|].
    exists older, ((name, head) :: newer). split; [now rewrite shape|exact step].
Qed.

(** The traversal carries over both global metadata and the universe extension. *)
Lemma translate_environment_metadata translate_declaration Σ Σ' :
  translate_environment translate_declaration Σ = Some Σ' ->
  Σ'.1.(TE.universes) = Σ.1.(SE.universes) /\
  Σ'.1.(TE.retroknowledge) = Σ.1.(SE.retroknowledge) /\
  Σ'.2 = Σ.2.
Proof.
  unfold translate_environment, translate_global_env.
  destruct (translate_global_declarations translate_declaration
    Σ.1.(SE.universes) Σ.1.(SE.retroknowledge) Σ.1.(SE.declarations)); [|discriminate].
  intros eq. injection eq as <-. repeat split; reflexivity.
Qed.

End EnvironmentTranslationLemmas.
