(* Distributed under the terms of the MIT license. *)
(** Declarative specifications for recursive Template comparison steps. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAlphaAdmissible PCUICConversionBoundary PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComparisonInduction PCUICNormalComplete.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
  TemplateConversionContexts TemplateMetadataCompleteness PCUICConversionCongruence
  PCUICSafeConversionComplete.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** One specification covers acceptance and rejection. No claim is made
    about a call returning [None]. *)
Definition template_verdict {cf : checker_flags} (Σ : global_env_ext)
  Γ A t u (answer : bool) : Prop :=
  answer = true <-> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.

(** The second recursive call becomes justified only after the first has
    accepted. In dependent comparisons this acceptance transports its typing. *)
Lemma template_and_spec (P Q : Prop) first next
  (first_correct : forall b, first = Some b -> (b = true <-> P))
  (next_correct : P -> forall b, next tt = Some b -> (b = true <-> Q)) :
  forall answer, template_and first next = Some answer -> (answer = true <-> P /\ Q).
Proof.
  destruct first as [[|]|] eqn:computed; cbn [template_and].
  - pose proof (present := (proj1 (first_correct true eq_refl)) eq_refl).
    intros answer success. destruct (next_correct present answer success) as [forward backward].
    split; [intro accepted; exact (conj present (forward accepted))|].
    intros [_ accepted]. exact (backward accepted).
  - intros answer success. injection success as <-.
    split; [discriminate|]. intros [present _].
    exact ((proj2 (first_correct false eq_refl)) present).
  - intros answer impossible. discriminate.
Qed.

Lemma template_trans_eta na sa sb A B t :
  trans (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 t) (tRel 0)) =
  Ast.mkApps (Ast.lift 1 0 (trans t)) [Ast.tRel 0].
Proof. cbn [trans]. now rw trans_lift. Qed.

Section Semantics.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma template_verdict_retype {Γ A B t u answer}
  (atA : typing Σ Γ t A) (atB : typing Σ Γ t B) :
  template_verdict Σ Γ A t u answer <-> template_verdict Σ Γ B t u answer.
Proof.
  unfold template_verdict. split; intros [accept reject]; split.
  - intros yes. destruct (accept yes) as [converted].
    exact (sq (conversion_retype wfΣ converted atB)).
  - intros [converted]. apply reject. exact (sq (conversion_retype wfΣ converted atA)).
  - intros yes. destruct (accept yes) as [converted].
    exact (sq (conversion_retype wfΣ converted atA)).
  - intros [converted]. apply reject. exact (sq (conversion_retype wfΣ converted atB)).
Qed.

Lemma template_verdict_eta {Γ na sa sb A B t u s answer}
  (sorted : ∥ typing Σ Γ (tProd na sa sb A B) (tSort s) ∥)
  (left : ∥ typing Σ Γ t (tProd na sa sb A B) ∥)
  (right : ∥ typing Σ Γ u (tProd na sa sb A B) ∥) :
  template_verdict Σ (Γ ,, vass na sa A) B
    (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 t) (tRel 0))
    (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 u) (tRel 0)) answer <->
  template_verdict Σ Γ (tProd na sa sb A B) t u answer.
Proof.
  unfold template_verdict. split; intros [accept reject]; split.
  - intros yes. exact (eta_fun_conversion (sq wfΣ) sorted left right (accept yes)).
  - intros converted. apply reject.
    exact (eta_fun_conversion_inverse (sq wfΣ) sorted left right converted).
  - intros yes. exact (eta_fun_conversion_inverse (sq wfΣ) sorted left right (accept yes)).
  - intros converted. apply reject.
    exact (eta_fun_conversion (sq wfΣ) sorted left right converted).
Qed.

(** The parent may be compared at a type different from the exposed product.
    Typing of the left term at both types suffices for retargeting; no equality
    of its original annotation caches is required. *)
Theorem template_compare_step_eta_correct declarations universes head sort_of infer compare neutral
  {Γ T t u na sa sb A B s answer}
  (atT : typing Σ Γ t T)
  (sorted : ∥ typing Σ Γ (tProd na sa sb A B) (tSort s) ∥)
  (left : ∥ typing Σ Γ t (tProd na sa sb A B) ∥)
  (right : ∥ typing Σ Γ u (tProd na sa sb A B) ∥)
  (exposed : head (trans_local Γ) (trans T) = Some (trans (tProd na sa sb A B)))
  (recursive : forall read_sb, sort_of (trans_local (Γ ,, vass na sa A)) (trans B) = Some read_sb -> forall b,
    compare (trans_local (Γ ,, vass na sa A)) (trans B) read_sb
      (trans (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 t) (tRel 0)))
      (trans (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 u) (tRel 0))) = Some b ->
    template_verdict Σ (Γ ,, vass na sa A) B
      (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 t) (tRel 0))
      (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 u) (tRel 0)) b)
  parent_sort :
  template_compare_step declarations universes head sort_of infer compare neutral
    (trans_local Γ) (trans T) parent_sort (trans t) (trans u) = Some answer ->
  template_verdict Σ Γ T t u answer.
Proof.
  unfold template_compare_step. rw exposed.
  change (match sort_of (trans_local (Γ ,, vass na sa A)) (trans B) with
    | Some rs => compare (trans_local (Γ ,, vass na sa A)) (trans B) rs
        (Ast.mkApps (Ast.lift 1 0 (trans t)) [Ast.tRel 0])
        (Ast.mkApps (Ast.lift 1 0 (trans u)) [Ast.tRel 0])
    | None => None end = Some answer -> template_verdict Σ Γ T t u answer).
  destruct (sort_of (trans_local (Γ ,, vass na sa A)) (trans B)) as [read_sb|] eqn:read;
    [|discriminate]. intro computed.
  assert (body : template_verdict Σ (Γ ,, vass na sa A) B
    (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 t) (tRel 0))
    (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 u) (tRel 0)) answer).
  { apply (recursive read_sb eq_refl). now rw !template_trans_eta. }
  pose proof (parent := (proj1 (template_verdict_eta sorted left right)) body).
  destruct left as [left].
  exact ((proj2 (template_verdict_retype atT left)) parent).
Qed.
End Semantics.

Section Products.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

(** Product components can have different assigned universe sorts. Thus a
    component comparison must not assume the right component already has
    the left component's type before accepting it. *)
Theorem template_products_conversion_iff {Γ na na' sa sa' sb sb' A A' B B' T U}
  (left : typing Σ Γ (tProd na sa sb A B) T)
  (right : typing Σ Γ (tProd na' sa' sb' A' B') U) :
  ∥ cumulSpec0 typing Σ Γ Conv (tProd na sa sb A B) (tProd na' sa' sb' A' B') T ∥ <->
  eq_binder_annot na na' /\
    ∥ cumulSpec0 typing Σ Γ Conv A A' (tSort sa) ∥ /\
    ∥ cumulSpec0 typing Σ (Γ ,, vass na sa A) Conv B B' (tSort sb) ∥.
Proof.
  pose proof (inv_left := inversion_tProd (wfΣ := wfΣ) left).
  pose proof (inv_right := inversion_tProd (wfΣ := wfΣ) right).
  pose proof (domain_left := conv_boundary_vass_typ inv_left.1).
  pose proof (domain_right := conv_boundary_vass_typ inv_right.1).
  pose proof (principal_left := type_Prod Σ Γ na A B sa sb inv_left.1 inv_left.2).
  pose proof (principal_right := type_Prod Σ Γ na' A' B' sa' sb' inv_right.1 inv_right.2).
  split.
  - intros [converted].
    pose proof (parts := property1_product_injective hInj Γ na na' sa sa' sb sb' A A' B B'
      _ _ _ principal_left principal_right (conversion_retype wfΣ converted principal_left)).
    split; [exact parts.1|]. split; apply sq; [exact parts.2.2.2.2.2.1|exact parts.2.2.2.2.2.2].
  - intros [annots [[domains] [codomains]]].
    pose proof (sortsA := sort_of_type_unique wfΣ hNorm hInj
      (cumul_typing wfΣ _ Conv _ _ _ domains).2 domain_right).
    pose proof (right_codom := carry_binder (sq wfΣ) annots sortsA
      (sq inv_left.1) (sq inv_right.1) (sq domains) (sq inv_right.2)).
    destruct right_codom as [right_codom].
    pose proof (sortsB := sort_of_type_unique wfΣ hNorm hInj
      (cumul_typing wfΣ _ Conv _ _ _ codomains).2 right_codom).
    exact (prod_conversion (sq wfΣ) (sq left) annots sortsA
      (typing_wf_sort wfΣ domain_right) sortsB (typing_wf_sort wfΣ inv_right.2)
      (sq domains) (sq codomains)).
Qed.
Theorem template_compare_step_products_correct declarations universes head sort_of infer compare neutral
  {Γ na na' sa sa' sb sb' A A' B B' T U assigned answer}
  (left : typing Σ Γ (tProd na sa sb A B) T)
  (right : typing Σ Γ (tProd na' sa' sb' A' B') U)
  (exposed_type : head (trans_local Γ) (trans T) = Some (Ast.tSort assigned))
  (exposed_left : head (trans_local Γ) (trans (tProd na sa sb A B)) = Some (trans (tProd na sa sb A B)))
  (exposed_right : head (trans_local Γ) (trans (tProd na' sa' sb' A' B')) = Some (trans (tProd na' sa' sb' A' B')))
  (domains : forall read_sa, sort_of (trans_local Γ) (trans A) = Some read_sa -> forall b,
    compare (trans_local Γ) (Ast.tSort read_sa) (Sort.super read_sa) (trans A) (trans A') = Some b ->
    template_verdict Σ Γ (tSort sa) A A' b)
  (codomains : eq_binder_annot na na' ->
    ∥ cumulSpec0 typing Σ Γ Conv A A' (tSort sa) ∥ ->
    forall read_sb, sort_of (trans_local (Γ ,, vass na sa A)) (trans B) = Some read_sb -> forall b,
    compare (trans_local (Γ ,, vass na sa A)) (Ast.tSort read_sb) (Sort.super read_sb)
      (trans B) (trans B') = Some b ->
    template_verdict Σ (Γ ,, vass na sa A) (tSort sb) B B' b)
  parent_sort :
  template_compare_step declarations universes head sort_of infer compare neutral
    (trans_local Γ) (trans T) parent_sort
    (trans (tProd na sa sb A B)) (trans (tProd na' sa' sb' A' B')) = Some answer ->
  template_verdict Σ Γ T (tProd na sa sb A B) (tProd na' sa' sb' A' B') answer.
Proof.
  unfold template_compare_step. rw exposed_type exposed_left exposed_right.
  change ((if eqb na.(binder_relevance) na'.(binder_relevance) then
    match sort_of (trans_local Γ) (trans A) with
    | Some rs => template_and
        (compare (trans_local Γ) (Ast.tSort rs) (Sort.super rs) (trans A) (trans A'))
        (fun _ => match sort_of (trans_local (Γ ,, vass na sa A)) (trans B) with
          | Some cs => compare (trans_local (Γ ,, vass na sa A))
              (Ast.tSort cs) (Sort.super cs) (trans B) (trans B')
          | None => None end)
    | None => None end
    else Some false) = Some answer ->
    template_verdict Σ Γ T (tProd na sa sb A B) (tProd na' sa' sb' A' B') answer).
  destruct (eqb na.(binder_relevance) na'.(binder_relevance)) eqn:annotations.
  - apply ReflectEq.eqb_eq in annotations.
    destruct (sort_of (trans_local Γ) (trans A)) as [read_sa|] eqn:read_domain; [|discriminate].
    intro computed.
    assert (next_correct : ∥ cumulSpec0 typing Σ Γ Conv A A' (tSort sa) ∥ -> forall b,
      (match sort_of (trans_local (Γ ,, vass na sa A)) (trans B) with
       | Some cs => compare (trans_local (Γ ,, vass na sa A))
           (Ast.tSort cs) (Sort.super cs) (trans B) (trans B')
       | None => None end) = Some b ->
      (b = true <-> ∥ cumulSpec0 typing Σ (Γ ,, vass na sa A) Conv B B' (tSort sb) ∥)).
    { intros converted b accepted.
      destruct (sort_of (trans_local (Γ ,, vass na sa A)) (trans B)) as [read_sb|] eqn:read_codom;
        [|discriminate accepted].
      exact (codomains annotations converted read_sb eq_refl b accepted). }
    pose proof (components := template_and_spec
      (∥ cumulSpec0 typing Σ Γ Conv A A' (tSort sa) ∥)
      (∥ cumulSpec0 typing Σ (Γ ,, vass na sa A) Conv B B' (tSort sb) ∥)
      _ _ (domains read_sa eq_refl) next_correct answer computed).
    unfold template_verdict. split.
    + intro accepted. apply (proj2 (template_products_conversion_iff left right)).
      exact (conj annotations ((proj1 components) accepted)).
    + intro converted. apply (proj2 components).
      exact (proj2 ((proj1 (template_products_conversion_iff left right)) converted)).
  - intro computed. injection computed as <-. unfold template_verdict. split; [discriminate|].
    intro converted.
    pose proof (annots := (proj1 ((proj1 (template_products_conversion_iff left right)) converted))).
    unfold eq_binder_annot in annots. rw annots ReflectEq.eqb_refl in annotations. discriminate.
Qed.

End Products.

Section Certified.
Context {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).

Theorem template_verdict_certified {Γ t u A s answer}
  (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u A ∥)
  (sorted : ∥ typing Σ Γ A (tSort s) ∥) :
  template_verdict Σ Γ A t u answer <->
  answer = conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison left right sorted).
Proof.
  unfold template_verdict.
  pose proof (isconv_term_view_iff wfΣ hInj hNorm hComparison left right sorted) as certified.
  split.
  - intros [forward backward].
    destruct answer; destruct (conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison left right sorted));
      try reflexivity; exfalso.
    + pose proof (certified.2 (forward eq_refl)). discriminate.
    + pose proof (backward (certified.1 eq_refl)). discriminate.
  - intro equal. rw equal. split; [exact certified.1|exact certified.2].
Qed.
End Certified.

(** Fuel bounds for eta compose independently of the semantic argument. *)
Lemma template_compare_step_eta_eventually declarations universes head sort_of infer compare neutral
  Γ T parent_sort t u na A B read_sb answer :
  eventually (fun fuel => head fuel Γ T = Some (Ast.tProd na A B)) ->
  eventually (fun fuel => sort_of fuel (Ast.Env.vass na A :: Γ) B = Some read_sb) ->
  eventually (fun fuel => compare fuel (Ast.Env.vass na A :: Γ) B read_sb
    (Ast.mkApps (Ast.lift 1 0 t) [Ast.tRel 0])
    (Ast.mkApps (Ast.lift 1 0 u) [Ast.tRel 0]) = Some answer) ->
  eventually (fun fuel => template_compare_step declarations universes (head fuel) (sort_of fuel)
    (infer fuel) (compare fuel) (neutral fuel) Γ T parent_sort t u = Some answer).
Proof.
  intros exposed read compared.
  destruct (eventually_pair _ _ exposed (eventually_pair _ _ read compared)) as [bound complete].
  exists bound. intros fuel enough.
  destruct (complete fuel enough) as [exposed' [read' compared']].
  unfold template_compare_step. now rw exposed' read'.
Qed.
