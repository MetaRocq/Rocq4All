(* Distributed under the terms of the MIT license. *)
(** Composition rules for capture renaming beneath a retained binder.  The
    recursive target judgments remain premises; this is not strengthening. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICSigmaCalculus
 PCUICRenameConv PCUICOnFreeVars.
From MetaRocq.SetModel Require Import NestedCapturePruning.
From Stdlib Require Import ssreflect Lia.
Set Default Goal Selector "!".

Lemma capture_down_binder mask i :
 capture_down (true :: mask) i = shiftn 1 (capture_down mask) i.
Proof. unfold shiftn. destruct i; [reflexivity|]. cbn [capture_down].
 assert (h : (S i <? 1) = false) by (apply Nat.ltb_ge; lia).
 rw h. replace (S i - 1) with i by lia. reflexivity. Qed.
Lemma capture_selected_binder mask i :
 capture_selected (true :: mask) i = shiftnP 1 (capture_selected mask) i.
Proof. unfold shiftnP, capture_selected. destruct i; [reflexivity|].
 assert (h : (S i <? 1) = false) by (apply Nat.ltb_ge; lia).
 rw h. replace (S i - 1) with i by lia. reflexivity. Qed.
Lemma capture_term_binder mask t :
 capture_term (true :: mask) t = rename (shiftn 1 (capture_down mask)) t.
Proof. unfold capture_term. apply rename_ext. exact (capture_down_binder mask). Qed.
Lemma capture_context_binder mask Γ d :
 capture_context (true :: mask) (d :: Γ) =
 map_decl (capture_term mask) d :: capture_context mask Γ.
Proof. reflexivity. Qed.

Section Typing.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}.

Lemma capture_product_target mask Γ na sa sb A B :
 lift_typing typing Σ (capture_context mask Γ)
   (j_vass_s na (capture_term mask A) sa) ->
 typing Σ (capture_context (true :: mask) (vass na sa A :: Γ))
   (capture_term (true :: mask) B) (tSort sb) ->
 typing Σ (capture_context mask Γ) (capture_term mask (tProd na sa sb A B))
   (tSort (Sort.sort_of_product sa sb)).
Proof.
 intros domain codomain. unfold capture_term at 1. cbn [rename].
 eapply type_Prod; [exact domain|].
 change (typing Σ (capture_context (true :: mask) (vass na sa A :: Γ))
   (rename (shiftn 1 (capture_down mask)) B) (tSort sb)).
 now rewrite <- capture_term_binder.
Qed.

Lemma capture_lambda_target mask Γ na sa sb A B body :
 lift_typing typing Σ (capture_context mask Γ)
   (j_vass_s na (capture_term mask A) sa) ->
 typing Σ (capture_context (true :: mask) (vass na sa A :: Γ))
   (capture_term (true :: mask) B) (tSort sb) ->
 typing Σ (capture_context (true :: mask) (vass na sa A :: Γ))
   (capture_term (true :: mask) body) (capture_term (true :: mask) B) ->
 typing Σ (capture_context mask Γ) (capture_term mask (tLambda na sa sb A B body))
   (capture_term mask (tProd na sa sb A B)).
Proof.
 intros domain codomain term. unfold capture_term at 1 2. cbn [rename].
 eapply type_Lambda; [exact domain| |].
 - change (typing Σ (capture_context (true :: mask) (vass na sa A :: Γ))
     (rename (shiftn 1 (capture_down mask)) B) (tSort sb)).
   now rewrite <- capture_term_binder.
 - change (typing Σ (capture_context (true :: mask) (vass na sa A :: Γ))
     (rename (shiftn 1 (capture_down mask)) body)
     (rename (shiftn 1 (capture_down mask)) B)).
   now rewrite <- !capture_term_binder.
Qed.
Lemma capture_application_target mask Γ na sa sb A B fn arg :
 lift_typing typing Σ (capture_context mask Γ)
   (j_vass_s na (capture_term mask A) sa) ->
 typing Σ (capture_context (true :: mask) (vass na sa A :: Γ))
   (capture_term (true :: mask) B) (tSort sb) ->
 typing Σ (capture_context mask Γ) (capture_term mask fn)
   (capture_term mask (tProd na sa sb A B)) ->
 typing Σ (capture_context mask Γ) (capture_term mask arg) (capture_term mask A) ->
 typing Σ (capture_context mask Γ) (capture_term mask (tApp na sa sb A B fn arg))
   (capture_term mask (subst0 [arg] B)).
Proof.
 intros domain codomain function argument.
 unfold capture_term at 1 2. cbn [rename]. rw rename_subst10.
 eapply type_App; [exact domain| |exact function|exact argument].
 change (typing Σ (capture_context (true :: mask) (vass na sa A :: Γ))
   (rename (shiftn 1 (capture_down mask)) B) (tSort sb)).
 now rewrite <- capture_term_binder.
Qed.
Lemma capture_let_target mask Γ na s sA b B body T :
 lift_typing typing Σ (capture_context mask Γ)
   (Judge (Some (capture_term mask b)) (capture_term mask B)
     (Some s) (Some na.(binder_relevance))) ->
 typing Σ (capture_context (true :: mask) (vdef na s b B :: Γ))
   (capture_term (true :: mask) T) (tSort sA) ->
 typing Σ (capture_context (true :: mask) (vdef na s b B :: Γ))
   (capture_term (true :: mask) body) (capture_term (true :: mask) T) ->
 typing Σ (capture_context mask Γ) (capture_term mask (tLetIn na s b B body T))
   (capture_term mask (subst0 [b] T)).
Proof.
 intros definition result_type body_type.
 unfold capture_term at 1 2. cbn [rename]. rw rename_subst10.
 eapply type_LetIn with (sA := sA); [exact definition| |].
 - change (typing Σ (capture_context (true :: mask) (vdef na s b B :: Γ))
     (rename (shiftn 1 (capture_down mask)) T) (tSort sA)).
   now rewrite <- capture_term_binder.
 - change (typing Σ (capture_context (true :: mask) (vdef na s b B :: Γ))
     (rename (shiftn 1 (capture_down mask)) body)
     (rename (shiftn 1 (capture_down mask)) T)).
   now rewrite <- !capture_term_binder.
Qed.
End Typing.
