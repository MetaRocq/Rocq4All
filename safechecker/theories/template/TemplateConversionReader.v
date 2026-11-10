(* Distributed under the terms of the MIT license. *)
(** * The conversion engine over pointwise-equal readers (review fix F1)

    The engine steps ([TemplatePartial.step], [TemplateSplit.step]) take a
    declaration reader. Two readers that agree on every name give call trees
    that agree up to pointwise-equal continuations ([orec_eq]), hence the same
    graph and the same partial fixed point. The readers occur under the call
    trees' continuations, so Leibniz equality of the steps would need function
    extensionality; [orec_eq] avoids it. *)
From Stdlib Require Import List.
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Kernames.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import PartialFixpoint PartialFixpointCongruence
  TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts TemplateFenv.
Import ListNotations.
Set Default Goal Selector "!".

Lemma orec_eq_split_import {X} (t1 t2 : orec template_request template_response X) :
  orec_eq t1 t2 -> orec_eq (template_split_import t1) (template_split_import t2).
Proof.
  induction t1 as [x|P k ih|q k ih] in t2 |- *; cbn.
  - intros ->. reflexivity.
  - intros [k2 [-> e]]. cbn. apply orec_eq_grd. intros h. apply ih, e.
  - intros [k2 [-> e]]. cbn. destruct q; apply orec_eq_rec; intros v; apply ih, e.
Qed.

(** Walk two call trees that differ only in the reader: rewrite the closed
    reads, compare equal subtrees syntactically, descend through binds, calls
    and guards, and case on an innermost scrutinee (after which reads bound by its patterns become closed and rewritable). *)
Ltac reader_walk lk lk' agree :=
  repeat first
    [ match goal with |- @orec_eq _ _ _ ?a ?b => constr_eq a b; apply orec_eq_refl end
    | apply orec_eq_bind; [|intro]
    | apply orec_eq_split_import
    | apply orec_eq_rec; intro
    | apply orec_eq_grd; intro
    | progress rewrite !agree
    | progress rewrite ?(template_constructor_with_agree lk lk' agree), ?(template_inductive_with_agree lk lk' agree)
    | match goal with |- context [match ?y with _ => _ end] =>
        lazymatch y with
        | context [match _ with _ => _ end] => fail
        | _ => destruct y
        end
      end ].

Section Agreement.
Context (lk lk' : template_reader) (agree : forall kn, lk kn = lk' kn)
  (universes : template_universe_comparison).

Local Ltac unfold_partial :=
  unfold TemplatePartial.step, TemplatePartial.whnf_step, TemplatePartial.p_infer_step,
    TemplatePartial.p_case_step, TemplatePartial.p_application_step, TemplatePartial.p_quot_step,
    TemplatePartial.p_quot_mk_spine, TemplatePartial.p_projection_step,
    TemplatePartial.action_bind, TemplatePartial.action_map, TemplatePartial.lift_option,
    template_constructor_with, template_inductive_with.

Lemma partial_step_reader_agree q :
  orec_eq (TemplatePartial.step lk universes q) (TemplatePartial.step lk' universes q).
Proof. destruct q; unfold_partial; reader_walk lk lk' agree. Qed.

(** The split steps, function by function. [case_step], [record_step] and
    [neutral_step] read the environment outside any continuation, so they are
    Leibniz-equal; [compare_step] reads it behind the heads' continuations. *)
Lemma split_bind_eq {X Y} (a a' : TemplateSplit.action X) (k k' : X -> TemplateSplit.action Y) :
  orec_eq a a' -> (forall x, orec_eq (k x) (k' x)) ->
  orec_eq (TemplateSplit.bind a k) (TemplateSplit.bind a' k').
Proof.
  intros e ek. unfold TemplateSplit.bind. apply orec_eq_bind; [exact e|].
  intros [x|]; [apply ek|apply orec_eq_refl].
Qed.

Lemma case_step_reader_agree Γ Δ ci p p' c c' brs brs' :
  TemplateSplit.case_step lk universes Γ Δ ci p p' c c' brs brs' =
  TemplateSplit.case_step lk' universes Γ Δ ci p p' c c' brs brs'.
Proof. unfold TemplateSplit.case_step. now rewrite (template_inductive_with_agree lk lk' agree). Qed.

Lemma record_step_reader_agree Γ Δ ind inst args inst' args' t u :
  TemplateSplit.record_step lk universes Γ Δ ind inst args inst' args' t u =
  TemplateSplit.record_step lk' universes Γ Δ ind inst args inst' args' t u.
Proof. unfold TemplateSplit.record_step. now rewrite (template_inductive_with_agree lk lk' agree). Qed.

Lemma neutral_step_reader_agree Γ Δ t u :
  TemplateSplit.neutral_step lk universes Γ Δ t u = TemplateSplit.neutral_step lk' universes Γ Δ t u.
Proof.
  unfold TemplateSplit.neutral_step. destruct (template_partial_shortcut t u); [reflexivity|].
  destruct t; try reflexivity; destruct u; try reflexivity.
  lazymatch goal with |- context [if ?b then _ else _] => destruct b end; [|reflexivity].
  apply case_step_reader_agree.
Qed.

(** [compare_step]: its fallback branch (after both heads) is shared by the
    head-match's patterns; it is compared once and generalised. *)
Lemma compare_step_reader_agree Γ A s Δ B r t u :
  orec_eq (TemplateSplit.compare_step lk universes Γ A s Δ B r t u)
    (TemplateSplit.compare_step lk' universes Γ A s Δ B r t u).
Proof.
  unfold TemplateSplit.compare_step.
  destruct (template_partial_shortcut t u); [apply orec_eq_refl|].
  destruct (Sort.is_sprop s && Sort.is_sprop r); [apply orec_eq_refl|].
  apply split_bind_eq; [apply orec_eq_refl|intros A'].
  apply split_bind_eq; [apply orec_eq_refl|intros B'].
  match goal with |- context [TemplateSplit.bind (TemplateSplit.head Γ t) ?k] =>
    lazymatch k with context [lk] => idtac end;
    let F := eval pattern lk in k in
    lazymatch F with ?G _ =>
      let k' := eval cbv beta in (G lk') in
      assert (Hd : orec_eq (TemplateSplit.bind (TemplateSplit.head Γ t) k)
                      (TemplateSplit.bind (TemplateSplit.head Γ t) k'));
      [|revert Hd; generalize (TemplateSplit.bind (TemplateSplit.head Γ t) k)
          (TemplateSplit.bind (TemplateSplit.head Γ t) k'); intros d d' Hd;
        destruct A', B'; first [apply orec_eq_refl|exact Hd]]
    end
  end.
  apply split_bind_eq; [apply orec_eq_refl|intros t'].
  apply split_bind_eq; [apply orec_eq_refl|intros u'].
  destruct (AstUtils.decompose_app A') as [h args], (AstUtils.decompose_app B') as [h' args'].
  cbv beta iota zeta.
  destruct h; cbv beta iota; rewrite ?(template_inductive_with_agree lk lk' agree);
  destruct h'; cbv beta iota; rewrite ?(template_inductive_with_agree lk lk' agree);
  rewrite ?record_step_reader_agree; apply orec_eq_refl.
Qed.

Lemma split_step_reader_agree q :
  orec_eq (TemplateSplit.step lk universes q) (TemplateSplit.step lk' universes q).
Proof.
  unfold TemplateSplit.step.
  destruct q as [q| |]; [destruct q|..]; cbv beta iota;
    first [ apply compare_step_reader_agree
          | rewrite neutral_step_reader_agree; apply orec_eq_refl
          | apply orec_eq_split_import, partial_step_reader_agree ].
Qed.

Lemma split_run_reader_agree q v :
  computational_pfix (TemplateSplit.step lk universes) q ↦ v <->
  computational_pfix (TemplateSplit.step lk' universes) q ↦ v.
Proof. apply computational_pfix_eq, split_step_reader_agree. Qed.
End Agreement.

(** The checker's indexed environment drives the same computation as its list. *)
Lemma fenv_split_step_agree fe universes q : fenv_built fe ->
  orec_eq (TemplateSplit.step (fe_lookup fe) universes q) (TemplateSplit.step (fe_list fe) universes q).
Proof. intros built. apply split_step_reader_agree. intros kn. now apply fe_lookup_built. Qed.

Lemma fenv_split_run_agree fe universes q v : fenv_built fe ->
  computational_pfix (TemplateSplit.step (fe_lookup fe) universes) q ↦ v <->
  template_split_run (fe_list fe) universes q ↦ v.
Proof. intros built. apply split_run_reader_agree. intros kn. now apply fe_lookup_built. Qed.

(** ** Runners that agree on every request

    A computation that only consumes a runner through [p_bind] has the same
    values over two runners with the same values; the conversion pipeline
    [infer_template_conversion_with] is one. *)
Lemma reader_bind_inv {A B} (a : partial A) (f : A -> partial B) v :
  p_bind a f ↦ v -> exists w, a ↦ w /\ f w ↦ v.
Proof.
  destruct a as [da va]. intros [[p hp] e]. exists (va p). split.
  - split; [exact p|]. intros q. exact (unique_value (guarded da va) q p).
  - split; [exact hp|]. intros q.
    transitivity (value (f (va p)) hp); [apply unique_value|].
    exact (e (ex_intro _ p hp)).
Qed.

Lemma reader_bind_mono {A B} (a a' : partial A) (f f' : A -> partial B) v :
  (forall w, a ↦ w -> a' ↦ w) -> (forall w v, f w ↦ v -> f' w ↦ v) ->
  p_bind a f ↦ v -> p_bind a' f' ↦ v.
Proof.
  intros ha hf h. destruct (reader_bind_inv _ _ _ h) as [w [hw hv]].
  eapply hasdef_bind; [exact (ha _ hw)|exact (hf _ _ hv)].
Qed.

Definition template_runner := forall q, partial (template_split_response q).

Definition runner_sub (run run' : template_runner) :=
  forall q v, run q ↦ v -> run' q ↦ v.

Ltac runner_chain sub :=
  repeat first
   [ apply reader_bind_mono; [apply sub|intros ? ?; cbv beta]
   | match goal with |- (match ?x with _ => _ end) ↦ _ -> _ => destruct x end
   | exact (fun h => h)
   | apply sub ].

Lemma template_join_with_sub run run' Γ B A v : runner_sub run run' ->
  template_join_with run Γ B A ↦ v -> template_join_with run' Γ B A ↦ v.
Proof.
  intros sub. unfold template_join_with.
  apply (computational_pfix_sub (A := template_join_request) (B := template_join_response)). intros [Δ X Y].
  unfold template_join_step.
  apply orec_sub_bind; [apply orec_sub_lift, sub|]. intros [HB|]; [|apply orec_sub_refl].
  apply orec_sub_bind; [apply orec_sub_lift, sub|]. intros [HA|]; [|apply orec_sub_refl].
  destruct (template_join_heads HB HA); [apply orec_sub_refl| |].
  - destruct (eqb _ _); [|apply orec_sub_refl].
    apply orec_sub_bind; [apply orec_sub_lift; intros w; apply sub|]. intros ?. apply orec_sub_refl.
  - apply orec_sub_bind; [apply orec_sub_lift; intros w; apply sub|]. intros ?. apply orec_sub_refl.
Qed.

Lemma infer_template_conversion_with_sub run run' Γ t u v : runner_sub run run' ->
  infer_template_conversion_with run Γ t u ↦ v -> infer_template_conversion_with run' Γ t u ↦ v.
Proof.
  intros sub. unfold infer_template_conversion_with.
  apply reader_bind_mono; [apply sub|]. intros [A|] v1; cbv beta; [|exact (fun h => h)].
  apply reader_bind_mono; [apply sub|]. intros [B|] v2; cbv beta; [|exact (fun h => h)].
  apply reader_bind_mono; [intros w; apply (template_join_with_sub _ _ _ _ _ _ sub)|].
  intros [[J|]|] v3; cbv beta; try exact (fun h => h).
  apply reader_bind_mono; [apply sub|]. intros [sJ|] v4; cbv beta; [apply sub|exact (fun h => h)].
Qed.

Lemma split_run_reader_sub lk lk' universes : (forall kn, lk kn = lk' kn) ->
  runner_sub (template_split_run lk universes) (template_split_run lk' universes).
Proof. intros agree q v. apply (split_run_reader_agree lk lk' agree). Qed.

(** [runner_chain] for chains whose binds also run other computations
    (the lazy engines' comparisons, nested binds): each bind is matched
    against the runner, the identity or (recursively) another chain. *)
Ltac runner_mono sub :=
  first
   [ apply sub
   | exact (fun h => h)
   | apply reader_bind_mono; [intros ?; runner_mono sub | intros ? ?; cbv beta; runner_mono sub]
   | match goal with |- (match ?x with _ => _ end) ↦ _ -> _ => destruct x; runner_mono sub end ].
