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
    local declaration. Global unfolding uses the context size only if
    the instantiated body is open. A case may use that size for its branch.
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

Fixpoint global_reads (raw : Ast.term) : Prop :=
  match raw with
  | Ast.tApp head _ => global_reads head
  | Ast.tConst kn u =>
      forall body, H.global_body ds unfolds kn u = Some body ->
        Ast.closedn 0 body = false -> size_agrees
  | _ => True
  end.

Definition root_reads t :=
  H.contract_head Relevant t = None ->
  H.contract_local src Relevant t = H.contract_local dst Relevant t /\
  (H.contract_local src Relevant t = None -> global_reads (K.syntax t)).

Lemma global_replay t : global_reads (K.syntax t) ->
  H.contract_global ds unfolds (length src) Relevant t =
  H.contract_global ds unfolds (length dst) Relevant t.
Proof.
  unfold H.contract_global. generalize (K.syntax t).
  induction t0; cbn [H.unfold_constant_head global_reads]; intro reads; try reflexivity.
  - specialize (IHt0 reads).
    lazymatch type of IHt0 with
    | option_map _ ?x = option_map _ ?y =>
      destruct x, y; cbn in IHt0; try discriminate; inversion IHt0; reflexivity
    end.
  - destruct (H.global_body ds unfolds _ _) as [body|] eqn:found; [|reflexivity].
    cbn [option_map]. unfold H.read_global.
    destruct (Ast.closedn 0 body) eqn:closed; [reflexivity|].
    now rewrite (reads body eq_refl closed).
Qed.

Lemma root_replay t : root_reads t -> root src Relevant t = root dst Relevant t.
Proof.
  intro reads. unfold H.contract_root.
  destruct (H.contract_head Relevant t) eqn:first; [reflexivity|].
  destruct (reads first) as [local sizes]. rewrite <- local.
  destruct (H.contract_local src Relevant t) eqn:found; [reflexivity|].
  now apply global_replay, sizes.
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
   H.case_ready t = true -> size_agrees).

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
  unfold H.contract_case. destruct (H.case_ready t); [now rewrite (sizes eq_refl)|reflexivity].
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
