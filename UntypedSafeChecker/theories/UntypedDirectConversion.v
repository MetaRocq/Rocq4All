(* Distributed under the terms of the MIT license. *)
(** Experimental one-context conversion with recursive singleton guards.
    The request type has no split comparison. Local reduction and inference
    run TemplatePartial directly; their comparisons re-enter this fixed point.
    The established checker is retained separately while the joint termination
    proof is developed. *)
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion.
From MetaRocq.SafeChecker Require Import TemplateConversionPartial PartialFixpoint PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils.

Inductive direct_request :=
| direct_local (q : template_request)
| direct_conv (Γ : E.context) (t u : T.term)
| direct_neutral (Γ : E.context) (t u : T.term).

Definition direct_response (q : direct_request) : Type :=
 match q with direct_local q => template_response q | _ => option bool end.

Definition direct_target (q : template_request) : direct_request :=
 match q with
 | request_compare Γ _ _ t u => direct_conv Γ t u
 | request_neutral Γ t u => direct_neutral Γ t u
 | q => direct_local q
 end.

Definition direct_target_response q : direct_response (direct_target q) = template_response q.
Proof. destruct q; reflexivity. Defined.

Definition direct_rec {X} (q : template_request)
 (k : template_response q -> orec direct_request direct_response X) :
 orec direct_request direct_response X :=
 o_rec (direct_target q) (fun r => k (eq_rect _ (fun X => X) r _ (direct_target_response q))).

Fixpoint direct_import {X} (tree : orec template_request template_response X) :
 orec direct_request direct_response X :=
 match tree with
 | o_ret x => o_ret x
 | o_grd P k => o_grd P (fun p => direct_import (k p))
 | o_rec q k => direct_rec q (fun r => direct_import (k r))
 end.

(** Reuse the comparison step trees, whose calls are local requests or
    one-context comparisons. A split request is blocked, never delegated to
    the split evaluator. The split-free lemmas below justify this branch's
    unreachability for the reused steps. *)
Fixpoint direct_retarget {X} (tree : orec untyped_request untyped_response X) :
 orec direct_request direct_response X :=
 match tree with
 | o_ret x => o_ret x
 | o_grd P k => o_grd P (fun p => direct_retarget (k p))
 | o_rec q k =>
   match q as q' return
     (untyped_response q' -> orec untyped_request untyped_response X) ->
     orec direct_request direct_response X with
   | untyped_local q => fun k => direct_rec q (fun r => direct_retarget (k r))
   | untyped_conv Γ t u => fun k => o_rec (direct_conv Γ t u) (fun r => direct_retarget (k r))
   | untyped_neutral Γ t u => fun k => o_rec (direct_neutral Γ t u) (fun r => direct_retarget (k r))
   | untyped_split _ => fun _ => o_grd hFalse (fun impossible => False_rect _ impossible)
   end k
 end.

Definition direct_step declarations universes (q : direct_request) :
 orec direct_request direct_response (direct_response q) :=
 match q with
 | direct_local (request_compare Γ _ _ t u) | direct_conv Γ t u =>
   direct_retarget (Untyped.conv_step declarations universes Γ t u)
 | direct_local (request_neutral Γ t u) | direct_neutral Γ t u =>
   direct_retarget (Untyped.neutral_step declarations universes Γ t u)
 | direct_local q => direct_import (TemplatePartial.step declarations universes q)
 end.

Definition direct_run declarations universes q : partial (direct_response q) :=
 computational_pfix (direct_step declarations universes) q.

Definition direct_conversion declarations universes Γ t u : partial (option bool) :=
 direct_run declarations universes (direct_conv Γ t u).

Lemma direct_graph_value declarations universes q result :
 graph (direct_step declarations universes) q result -> direct_run declarations universes q ↦ result.
Proof.
 intro execution. split; [exists result; exact execution|].
 intro h. eapply graph_functional; [apply computational_pfix_graph|exact execution].
Qed.

Lemma direct_guard_request Γ A s t u :
 direct_import (TemplatePartial.compare Γ A s t u) =
 o_rec (direct_conv Γ t u) o_ret.
Proof. reflexivity. Qed.

(** No reused comparison step can reach the blocked split branch, even on
    arbitrary raw inputs and arbitrary recursive answers. *)
Definition split_free_request q : Prop :=
 match q with untyped_split _ => False | _ => True end.

Fixpoint split_free {X} (tree : orec untyped_request untyped_response X) : Prop :=
 match tree with
 | o_ret _ => True
 | o_grd P k => forall p, split_free (k p)
 | o_rec q k => split_free_request q /\ forall r, split_free (k r)
 end.

Lemma split_free_bind {X Y} (tree : Untyped.action X) (k : X -> Untyped.action Y) :
 split_free tree -> (forall x, split_free (k x)) -> split_free (Untyped.bind tree k).
Proof.
 induction tree as [[x|]|P k' ih|q k' ih]; cbn; intros first rest; auto.
 destruct first as [allowed children]. split; [exact allowed|]. intro r. apply ih; auto.
Qed.

Lemma split_free_and_then tree next :
 split_free tree -> (forall x, split_free (next x)) -> split_free (Untyped.and_then tree next).
Proof. intros first rest. apply split_free_bind; [exact first|]. intros []; [apply rest|exact I]. Qed.

Lemma split_free_conv Γ t u : split_free (Untyped.conv Γ t u).
Proof. split; [exact I|intro; exact I]. Qed.
Lemma split_free_neutral Γ t u : split_free (Untyped.neutral Γ t u).
Proof. split; [exact I|intro; exact I]. Qed.
Lemma split_free_whnf Γ t : split_free (Untyped.whnf Γ t).
Proof. split; [exact I|intro; exact I]. Qed.
Lemma split_free_infer Γ t : split_free (Untyped.infer Γ t).
Proof. split; [exact I|intro; exact I]. Qed.
Lemma split_free_all_conv Γ xs ys : split_free (Untyped.all_conv Γ xs ys).
Proof.
 revert ys. induction xs; intros []; cbn [Untyped.all_conv]; try exact I.
 apply split_free_and_then; [apply split_free_conv|]. intro. apply IHxs.
Qed.
Lemma split_free_all_pairs {X} (check : X -> X -> Untyped.action bool) xs ys :
 (forall x y, split_free (check x y)) -> split_free (Untyped.all_pairs check xs ys).
Proof.
 intro safe. revert ys. induction xs; intros []; cbn [Untyped.all_pairs]; try exact I.
 apply split_free_and_then; [apply safe|]. intro. apply IHxs.
Qed.

Ltac split_free_finish :=
 repeat first [exact I | apply split_free_conv | apply split_free_neutral
   | apply split_free_whnf | apply split_free_infer | apply split_free_all_conv
   | apply split_free_bind | apply split_free_and_then | apply split_free_all_pairs
   | intro
   | match goal with |- context [match ?x with _ => _ end] => destruct x end].

Lemma split_free_recursive_block Γ ds es : split_free (Untyped.recursive_block Γ ds es).
Proof. unfold Untyped.recursive_block. split_free_finish. Qed.

Lemma split_free_case_branches Γ ci md id p k xs ys :
 split_free (Untyped.case_branches Γ ci md id p k xs ys).
Proof.
 revert k ys. induction xs; intros k []; cbn [Untyped.case_branches]; try exact I.
 split_free_finish. apply IHxs.
Qed.

Lemma split_free_case_step declarations universes Γ ci p p' c c' brs brs' :
 split_free (Untyped.case_step declarations universes Γ ci p p' c c' brs brs').
Proof.
 unfold Untyped.case_step. split_free_finish. apply split_free_case_branches.
Qed.

Lemma split_free_neutral_step declarations universes Γ t u :
 split_free (Untyped.neutral_step declarations universes Γ t u).
Proof.
 unfold Untyped.neutral_step. destruct (template_partial_shortcut t u); [exact I|].
 destruct t, u; split_free_finish;
 first [apply split_free_case_step | apply split_free_recursive_block].
Qed.

Lemma split_free_head_default declarations Γ t u :
 split_free (Untyped.head_default declarations Γ t u).
Proof. unfold Untyped.head_default. split_free_finish. Qed.

Lemma split_free_head_step declarations universes Γ t u :
 split_free (Untyped.head_step declarations universes Γ t u).
Proof.
 unfold Untyped.head_step. destruct t, u;
   try match goal with |- split_free (Untyped.head_default ?d ?g ?x ?y) =>
     exact (split_free_head_default d g x y) end;
   split_free_finish.
Qed.

Lemma split_free_conv_step declarations universes Γ t u :
 split_free (Untyped.conv_step declarations universes Γ t u).
Proof.
 unfold Untyped.conv_step, Untyped.is_proof.
 split_free_finish;
 match goal with |- split_free (Untyped.head_step ?d ?v ?g ?x ?y) =>
   exact (split_free_head_step d v g x y) end.
Qed.
