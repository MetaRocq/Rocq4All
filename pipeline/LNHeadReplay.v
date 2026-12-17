(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import List.
From MetaRocq.Common Require Import BasicAst.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateLNKernelSubstitution.
From Partial Require Import Partial.
Module H := TemplateLNKernelSubstitution.TemplateLNKernelSubstitution.
Module K := H.K.
Import ListNotations.

(** A completed ordinary head reduction can be repeated in a different
    context. At each inspected root only a free variable can consult a
    local declaration. A successful global unfolding uses the context
    size to encode its body. A case may use that size for its branch.
    Singleton comparisons take place after this reduction and are outside
    the replay boundary. *)
Section Replay.
Context (ds : Ast.Env.global_declarations)
  (us : TemplateConversion.template_universe_comparison)
  (unfolds : kername -> bool) (src dst : K.context).

Local Abbreviation size_agrees := (length src = length dst).
Local Abbreviation root := (H.contract_root ds unfolds).
Local Abbreviation redex := (H.contract_redex ds us unfolds).
Local Abbreviation step := (H.contract_step ds us unfolds).

Definition root_reads t :=
  H.contract_head Relevant t = None ->
  H.contract_local src Relevant t = H.contract_local dst Relevant t /\
  (H.contract_local src Relevant t = None ->
   H.contract_global ds unfolds (length src) Relevant t <> None -> size_agrees).

Lemma global_miss size size' t :
  H.contract_global ds unfolds size Relevant t = None ->
  H.contract_global ds unfolds size' Relevant t = None.
Proof.
  unfold H.contract_global. generalize (K.syntax t).
  induction t0; cbn [H.unfold_constant_head]; try reflexivity.
  - destruct (H.unfold_constant_head _ t0) eqn:found; [discriminate|].
    intro. specialize (IHt0 eq_refl).
    lazymatch type of IHt0 with option_map _ ?x = None => destruct x; [discriminate|reflexivity] end.
  - destruct (H.global_body ds unfolds _ _); [discriminate|reflexivity].
Qed.

Lemma root_replay t : root_reads t -> root src Relevant t = root dst Relevant t.
Proof.
  intro reads. unfold H.contract_root.
  destruct (H.contract_head Relevant t) eqn:first; [reflexivity|].
  destruct (reads first) as [local sizes]. rewrite <- local.
  destruct (H.contract_local src Relevant t) eqn:found; [reflexivity|].
  destruct (H.contract_global ds unfolds (length src) Relevant t) eqn:delta.
  - rewrite <- (sizes eq_refl ltac:(congruence)). exact (eq_sym delta).
  - symmetry. now apply (global_miss (length src)).
Qed.

Definition spine_reads t :=
  match K.syntax t with
  | Ast.tApp h (_ :: _) => if Ast.isApp h then True else root_reads (K.encode h)
  | _ => True
  end.

Definition redex_reads t :=
  root_reads t /\
  (root src Relevant t = None -> spine_reads t) /\
  (H.contract_application ds unfolds src Relevant t = None ->
   H.contract_fix Relevant t = None ->
   H.contract_quot ds us Relevant t = None ->
   match K.syntax t with Ast.tCase _ _ _ _ => size_agrees | _ => True end).

Lemma redex_replay t : redex_reads t -> redex src Relevant t = redex dst Relevant t.
Proof.
  intros [first [spine sizes]].
  assert (app : H.contract_application ds unfolds src Relevant t =
                H.contract_application ds unfolds dst Relevant t).
  { unfold H.contract_application. rewrite <- (root_replay t first).
    destruct (root src Relevant t) eqn:r; [reflexivity|].
    specialize (spine eq_refl). unfold spine_reads in spine.
    unfold H.contract_spine. destruct (K.syntax t) as [| | | | | | | |h args| | | | | | | | | | | | |]; try reflexivity.
    destruct args; [reflexivity|]. unfold H.step_spine. destruct (Ast.isApp h); [reflexivity|].
    now rewrite (root_replay _ spine). }
  unfold H.contract_redex. rewrite <- app.
  destruct (H.contract_application ds unfolds src Relevant t); [reflexivity|].
  destruct (H.contract_fix Relevant t); [reflexivity|].
  destruct (H.contract_quot ds us Relevant t); [reflexivity|].
  specialize (sizes eq_refl eq_refl eq_refl).
  unfold H.contract_case. destruct (K.syntax t); try reflexivity. now rewrite sizes.
Qed.

Definition selected_reads (reads : K.term -> Prop) args (idx : option nat) :=
  match idx with
  | None => True
  | Some i =>
    match nth_error args i with Some x => reads (K.encode x) | None => True end
  end.

Definition descend_reads (reads : K.term -> Prop) (raw : Ast.term) :=
  match raw with
  | Ast.tApp (Ast.tFix defs i) args =>
      selected_reads reads args (H.fix_argument_index defs i)
  | Ast.tApp (Ast.tConst name inst) args =>
      selected_reads reads args (H.quotient_eliminator ds us name inst)
  | Ast.tApp h args =>
      match args with
      | [] => True
      | _ :: _ => if Ast.isApp h then True else reads (K.encode h)
      end
  | Ast.tProj _ receiver => reads (K.encode receiver)
  | Ast.tCase ci _ receiver _ =>
      if H.relevant_case ds ci then reads (K.encode receiver) else True
  | _ => True
  end.

Fixpoint step_reads depth t : Prop :=
  redex_reads t /\
  (redex src Relevant t = None ->
   match depth with
   | O => True
   | S d => descend_reads (step_reads d) (K.syntax t)
   end).

Lemma step_replay depth t : step_reads depth t ->
  step src depth Relevant t = step dst depth Relevant t.
Proof.
  revert t. induction depth as [|d IH]; intros t [reads more].
  - cbn [H.contract_step]. now rewrite (redex_replay t reads).
  - cbn [H.contract_step]. rewrite <- (redex_replay t reads).
    destruct (redex src Relevant t); [reflexivity|].
    specialize (more eq_refl). unfold descend_reads in more.
    destruct (K.syntax t) as [| | | | | | | |h args| | | |ci p receiver brs|proj receiver| | | | | | | |];
      try reflexivity.
    + destruct h; try solve [unfold H.step_spine; destruct args; cbn [Ast.isApp] in *;
        try rewrite (IH _ more); reflexivity].
      all: unfold H.step_fix_argument, H.step_quot_argument, H.step_selected_argument;
        unfold selected_reads in more.
      all: lazymatch goal with
      | |- context [match ?selected with Some _ => _ | None => _ end] =>
        destruct selected as [index|]; [|reflexivity]
      end.
      all: rewrite !H.step_argument_lookup;
        destruct (nth_error args index); [now rewrite (IH _ more)|reflexivity].
    + destruct (H.relevant_case ds ci); [now rewrite (IH _ more)|reflexivity].
    + now rewrite (IH _ more).
Qed.

Definition observed t := step_reads (H.receiver_depth (K.syntax t)) t.

Lemma head_replay t : observed t ->
  H.head_step ds us unfolds src Relevant t =
  H.head_step ds us unfolds dst Relevant t.
Proof.
  destruct t as [raw]. intro reads. cbn [H.head_step K.syntax].
  rewrite (H.step_receivers_agrees ds us unfolds src raw _ (le_n _)).
  rewrite (H.step_receivers_agrees ds us unfolds dst raw _ (le_n _)).
  exact (step_replay _ _ reads).
Qed.

(** Include the final failed contraction. Replaying only successful steps
    would not justify returning the same residual. *)
Inductive trace : K.term -> K.term -> Prop :=
| stopped t : observed t ->
    H.head_step ds us unfolds src Relevant t = None -> trace t t
| advanced t u v : observed t ->
    H.head_step ds us unfolds src Relevant t = Some u ->
    trace u v -> trace t v.

Theorem replay t v : trace t v ->
  H.reduce_head ds us unfolds dst Relevant t ↦ v.
Proof.
  intro path. apply H.reduce_head_execution.
  induction path as [t covered stable|t u v covered next _ IH].
  - constructor. now rewrite <- (head_replay t covered).
  - eapply H.head_advance; [|exact IH]. now rewrite <- (head_replay t covered).
Qed.
End Replay.
