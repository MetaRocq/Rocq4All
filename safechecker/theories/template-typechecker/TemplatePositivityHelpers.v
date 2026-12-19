(* Distributed under the terms of the MIT license. *)

(** Constructor evidence and ways to lift constructor conditions to a block. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.Template Require Ast.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification
  PCUICGlobalEnv PCUICCumulativitySpec.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax
  TemplateDirectInductiveCorrectness.
Local Open Scope type_scope.

Section ConstructorInput.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {Σ : global_env_ext}
  (kn : kername) (md : mutual_inductive_body).

(** Pair a checked PCUIC constructor with its translated Template constructor. *)
Definition template_positivity_constructor_input i
    (raw : Ast.Env.constructor_body) (cd : constructor_body) : Type :=
  (∑ T, arities_env Σ kn md ⨾ [] ⊢ cd.(cstr_type) : T) *
  Box (trans_constructor_body kn #|md.(ind_bodies)| #|md.(ind_params)|
    (abstract_ind_instance md) cd = raw) *
  nested_constructor_telescope (mkInd kn i) cd.(cstr_type).
End ConstructorInput.

(** A side condition on a constructor of a block, read in the completed
    prefix environment and its template translation. *)
Definition template_positivity_constructor_condition {cf : checker_flags} :=
  global_env_ext -> Ast.Env.global_declarations -> kername ->
  mutual_inductive_body -> nat -> constructor_body -> Type.

(** A constructor condition lifted to every component of the block. *)
Definition template_positivity_block_condition {cf : checker_flags}
    (condition : template_positivity_constructor_condition) Σ kn md declarations :=
  positive_mutual_inductive_body (condition Σ declarations kn md) md.

(** The canonical constructor shape [cstr_eq] of [on_constructor]. *)
Definition template_positivity_constructor_shape kn md i (cd : constructor_body) :=
  { s |
    cd.(cstr_type) =
      it_mkProd_or_LetIn md.(ind_params) (it_sort_of_prod cd.(cstr_args) s)
        (it_mkProd_or_LetIn cd.(cstr_args) s (cstr_concl kn md i cd)) }.

(** The final block check receives the same constructor types that were
    typed at the temporary arity declaration. *)
Lemma template_positivity_checked_block_inputs {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} Σ kn md checked
    (completed_bodies : Alli (on_ind_body (lift_typing typing) Σ kn md) 0 md.(ind_bodies))
    (erased : trans_minductive_body kn md = Some checked) :
  All2i (fun i raw body => All2 (template_positivity_constructor_input (Σ := Σ) kn md i)
    raw.(Ast.Env.ind_ctors) body.(ind_ctors)) 0 checked.(Ast.Env.ind_bodies) md.(ind_bodies).
Proof.
  assert (collect : forall source_bodies raw_bodies start,
    All2 (fun body raw => Box (trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)|
      (abstract_ind_instance md) body = Some raw)) source_bodies raw_bodies ->
    Alli (on_ind_body (lift_typing typing) Σ kn md) start source_bodies ->
    All2i (fun i raw body => All2 (template_positivity_constructor_input (Σ := Σ) kn md i)
      raw.(Ast.Env.ind_ctors) body.(ind_ctors)) start raw_bodies source_bodies).
  { intros source_bodies raw_bodies start bodies.
    induction bodies as [|body raw bodies raws [erasure] related ih] in start |- *;
      intro formed; [constructor|].
    inversion formed as [|? ? valid tail]; subst. constructor; [|now apply ih].
    unfold trans_one_ind_body in erasure.
    destruct body.(ind_kelim); [|discriminate].
    cbn in erasure. injection erasure as <-. cbn.
    pose proof (constructors := onConstructors valid).
    induction constructors as [|cd sorts cds sortss typed_constructor rest complete];
      cbn; constructor; [|exact complete].
    split; [split|].
    - destruct (on_ctype typed_constructor) as [_ [r [typed _]]]. now exists (tSort r).
    - apply box. reflexivity.
    - rewrite (cstr_eq typed_constructor). apply nested_constructor_telescope_products,
        nested_constructor_telescope_products, nct_conclusion. }
  exact (collect _ _ _ (direct_translated_bodies kn md checked erased) completed_bodies).
Qed.

(** Extract the canonical constructor type of each checked component. *)
Lemma template_positivity_checked_block_shapes {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} Σ kn md :
  Alli (on_ind_body (lift_typing typing) Σ kn md) 0 md.(ind_bodies) ->
  Alli (fun i body =>
    All (template_positivity_constructor_shape kn md i) body.(ind_ctors))
    0 md.(ind_bodies).
Proof.
  intro formed. eapply Alli_impl; [exact formed|].
  intros i body valid. pose proof (constructors := onConstructors valid).
  induction constructors as [|cd sorts cds sortss typed_constructor rest ih]; constructor; [|exact ih].
  now exists body.(ind_sort); exact (cstr_eq typed_constructor).
Qed.
