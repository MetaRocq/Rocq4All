(* Distributed under the terms of the MIT license. *)
(** Abstract contract for guards supporting dependent eliminators.
    Implementations provide both the usual guard preservation laws and an
    eliminator generator with the guarantees below. No guard or generator is
    selected here, and this file does not assert that an instance exists. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICContextSubst PCUICTyping
  PCUICWeakeningEnvTyp PCUICUnivSubstitutionConv PCUICAnnotationSkeleton PCUICNamelessDef.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.Recursion.Specification Require Export RecursionHelpers EliminatorGuardAcceptsSpecification.
From MetaRocq.Recursion.PositivityCondition.SyntacticPositivity.Eliminators Require Import
  PCUICUniformParameters.
Import PCUICEnvironment.


(** Syntactic restrictions of the current eliminator contract, independent
    of the positivity criterion and of inductive typing. *)
Record additional_syntax_restriction (kn : kername) (mib : mutual_inductive_body) := {

  (** All parameters precede the structural argument inside the fixpoint.
      The generated body must expose lambdas through that argument. *)
  inductive_parameter_lets :
    parameters_without_lets 0 (List.rev mib.(ind_params)) = true;

  (** Indices also precede the structural argument; excluding lets keeps that
      prefix lambda-only and makes index counts agree with context lengths. *)
  inductive_index_lets : indices_without_lets mib = true;

  (** The generated Fix recurses on an inductive block; its structural
      well-formedness check requires [Finite], excluding coinductive blocks. *)
  inductive_finite : mib.(ind_finite) = Finite;

  (** Eta records cannot be scrutinized by the generated cases and fixpoint. *)
  inductive_no_eta : forallb (fun component => negb (eta_record component)) mib.(ind_bodies) = true;

  (** Source components must be relevant for the fixpoint/case computation
      proof; formation derives this relevance from their non-SProp sorts. *)
  inductive_no_sprop : forallb (fun body => negb (eqb body.(ind_sort) Sort.sSProp)) mib.(ind_bodies) = true;

  (** The generated fixpoint recurses at one fixed universe instance:
      [elim_u : forall x : I@{u}, P x]. For a recursive field [y : I@{v}],
      it generates [elim_u y], which requires [y : I@{u}]. It cannot switch
      to [elim_v]. Hence recursive fields must use the block's own instance
      (its abstract instance in the stored declaration). *)
  inductive_recursive_instances : recursive_instances_are_abstract kn mib
}.


Module EliminatorComputation.

(** Constructions are total on raw syntax. Malformed inputs use default terms
    or substitutions; the specifications below govern valid applications. *)

(** Build an annotated application and its instantiated result type from [ty].
    Example: [f : forall x : A, B x] applied to [a] gives [(f a, B a)].
    [s] is the sort of the final result type. Lets consume no argument.
    Uses [app_spine] and [mk_ctx_subst], without reduction or type checking. *)
Definition build_full_telescope_application (ty : term) (s : sort) (head : term) (args : list term)
    : term * term :=
  let '(ctx, result) := decompose_prod_assum [] ty in
  let values := mk_ctx_subst ctx args in
  (mkApps head (app_spine ctx s result args), subst values 0 result).

(** Order eliminator arguments: uniform parameters, motives, methods,
    non-uniform parameters, indices, then the scrutinee [value].
    [params] contains all parameter assumptions in declaration order. *)
Definition eliminator_arguments (mib : mutual_inductive_body) kn
    (params motives methods indices : list term) (value : term) : list term :=
  let uniform := count_uniform_parameters kn mib in
  firstn uniform params ++ motives ++ methods ++ skipn uniform params ++ indices ++ [value].

(** Build eliminator arguments with scrutinee [constructor params real_args].
    [real_args] contains actual constructor arguments excluding parameters.
    Derive result indices from [ctor]; vector cons with argument [n] gives [S n]. *)
Definition eliminator_arguments_for_constructor (mib : mutual_inductive_body) ind constructor
    (ctor : constructor_body) u (params motives methods real_args : list term) : list term :=
  let args := params ++ real_args in
  eliminator_arguments mib ind.(inductive_mind) params motives methods
    (cstr_node_indices ind mib ctor u args) (tConstruct ind constructor u args).

(** Apply the generated eliminator to a constructor, e.g.
    [elim_nat P P0 PS (succ n)], using [ty] for application annotations.
    Return the annotated application and its instantiated result type. *)
Definition apply_eliminator_to_constructor mib ind constructor ctor u s ty body params motives methods real_args :=
  build_full_telescope_application ty s body
    (eliminator_arguments_for_constructor mib ind constructor ctor u params motives methods real_args).

(** Apply a constructor field using its source product annotations.
    For [f : forall x : A, I], retain the declared annotations on [f a].
    Lets extend the substitution; missing arguments stop the application,
    and arguments beyond the source telescope are ignored. *)
Definition apply_constructor_field (source_type field : term) (arguments : list term) : term :=
  let fix apply (source_type field : term) (values arguments : list term) : term :=
    match source_type with
    | tProd na sA sB A B =>
      match arguments with
      | [] => field
      | arg :: arguments =>
        apply B (tApp na sA sB (subst values 0 A) (subst values 1 B) field arg)
          (arg :: values) arguments
      end
    | tLetIn _ _ value _ body _ =>
      apply body field (subst values 0 value :: values) arguments
    | _ => field
    end in
  apply source_type field [] arguments.

(** Build a field's IH, recognizing recursion in [A] before substituting [values].
    Calls select from the shared mutual block; [f : X -> I] gives
    [fun x => elim_I ... (f x)]. Foreign and nested heads contribute no IH.
    Return [Some ih] for a recursive field and [None] otherwise.
    Missing components use defaults on malformed inputs. *)
Definition recursive_field_hypothesis (defs : mfixpoint)
    (mib : mutual_inductive_body) kn (u : Instance.t) s (motives methods values : list term)
    (A field : term) : option term :=
  let '(locals, head) := decompose_prod_assum [] A in
  match head with
  | tInd ind _ args =>
    if eqb kn ind.(inductive_mind) then
      let ty := option_get (tRel 0) (option_map dtype (nth_error defs ind.(inductive_ind))) in
      let body := tFix defs ind.(inductive_ind) in
      let ctx := subst_context values 0 locals in
      let depth := #|ctx| in
      let value := apply_constructor_field (lift0 depth (subst values 0 A))
        (lift0 depth field)
        (to_extended_list ctx) in
      let args := map (subst values depth) args in
      let call := build_full_telescope_application (lift0 depth ty) s (lift0 depth body)
        (eliminator_arguments mib kn (firstn mib.(ind_npars) args)
          (map (lift0 depth) motives) (map (lift0 depth) methods)
          (skipn mib.(ind_npars) args) value) in
      Some (it_mkLambda_or_LetIn ctx call.2 s call.1)
    else None
  | _ => None
  end.

(** Walk [decls] in declaration order, interleaving fields and their IHs.
    [values] substitutes parameters and preceding declarations, newest first.
    Lets extend the substitution without consuming fields or emitting arguments.
    Missing arguments default to [tRel 0]; surplus arguments are ignored. *)
Fixpoint fields_with_induction_hypotheses defs mib kn u s motives methods
    (decls : context) (values real_args : list term) {struct decls} : list term :=
  match decls with
  | [] => []
  | d :: decls =>
    match d.(decl_body) with
    | Some value => fields_with_induction_hypotheses defs mib kn u s motives methods
        decls (subst values 0 value :: values) real_args
    | None =>
      let field := List.hd (tRel 0) real_args in
      let ih := recursive_field_hypothesis defs mib kn u s
        motives methods values d.(decl_type) field in
      let rest := fields_with_induction_hypotheses defs mib kn u s motives methods
        decls (field :: values) (List.tl real_args) in
      field :: match ih with Some hyp => hyp :: rest | None => rest end
    end
  end.

(** Count one method per constructor across all mutual components,
    in component order and then constructor order. *)
Definition constructor_method_count (mib : mutual_inductive_body) : nat :=
  fold_left (fun n component => n + #|component.(ind_ctors)|) mib.(ind_bodies) 0.

(** Zero-based method position: constructors in preceding components plus
    [constructor]. For component sizes two and three, component one's
    constructor one has position three. Bounds are not checked. *)
Definition constructor_method_index (mib : mutual_inductive_body) ind constructor : nat :=
  fold_left (fun n component => n + #|component.(ind_ctors)|)
    (firstn ind.(inductive_ind) mib.(ind_bodies)) 0 + constructor.

(** The selected method receives the non-uniform parameters followed by
    the constructor arguments and their induction hypotheses. *)
Definition constructor_method_arguments defs (mib : mutual_inductive_body)
    ind (ctor : constructor_body) u s (params motives methods real_args : list term) : list term :=
  let values := mk_ctx_subst (subst_instance u mib.(ind_params)) params in
  skipn (count_uniform_parameters ind.(inductive_mind) mib) params ++
    fields_with_induction_hypotheses defs mib ind.(inductive_mind) u s
      motives methods (List.rev (subst_instance u ctor.(cstr_args))) values real_args.

End EliminatorComputation.

(** The typed constructor application takes at least one weak-head step.
    Its endpoint applies the selected method to the actual arguments found
    by reduction. The expected argument syntax is specified separately. *)
Definition eliminator_computation_rule {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) (mib : mutual_inductive_body) (ind : inductive)
    (u : Instance.t) (s : sort) (ty : term) (defs : mfixpoint) :=
  forall Δ component constructor ctor params motives methods real_args,
  declared_constructor Σ (ind, constructor) mib component ctor ->
  #|params| = mib.(ind_npars) ->
  #|motives| = #|mib.(ind_bodies)| ->
  #|methods| = EliminatorComputation.constructor_method_count mib ->
  #|real_args| = context_assumptions ctor.(cstr_args) ->
  let '(lhs, result_type) := EliminatorComputation.apply_eliminator_to_constructor
    mib ind constructor ctor u s ty (tFix defs ind.(inductive_ind))
    params motives methods real_args in
  typing Σ Δ lhs result_type ->
  ∑ next method args,
    (nth_error methods (EliminatorComputation.constructor_method_index mib ind constructor) =
      Some method) ×
    PCUICNormalCertificate.TypingCertificates.whred1 Σ Δ lhs next ×
    PCUICNormalCertificate.TypingCertificates.whred Σ Δ next (mkApps method args) ×
    let retained := fun t => nl (annotation_skeleton t) in
    map (fun arg => retained arg.(aa_arg)) args =
    map retained (EliminatorComputation.constructor_method_arguments defs mib ind ctor
      u s params motives methods real_args).


Section EliminatorSpecification.

(* Hypotheses for Typing *)
Context {cf : checker_flags}.
Context {gc : GuardChecker} (gc_correct : GuardCheckerCorrect).
Context (pc : pcuic_positivity_checker).
Local Instance eliminator_positivity_criterion : PositivityCriterion := constructor_positivity_criterion_of_bool pc.

(** Check the block under its own universe declaration and the chosen positivity criterion. *)
Let wf_inductive (Σ : global_env_ext) mind mib :=
  on_inductive (lift_typing typing) (Σ.1, mib.(ind_universes)) mind mib.

(** Generators *)
Context (generate_type generate_body : pcuic_eliminator_generator).
Context (generate_template_body : template_eliminator_generator).


(** Intermediate specification that decompose the main theorem in intermediate
    independent theorems to make the proof easier more modular, and easier to understand.
    This allows for finer grain hypotheses making it clear why each
    assumption or restriction is needed.
*)
Record EliminatorIntermediateSpecification {guard_eliminators : GuardAcceptsEliminators pc generate_body} := {

  (** Type generation succeeds for every component of a supported block
      declared in a well-formed environment, for any instance [u] and sort [s]. *)
  eliminator_type_generation_success :
    forall (Σ : global_env_ext) mib ind u s,
    (* environment *)
    wf Σ ->
    (* inductive *)
    declared_minductive Σ ind.(inductive_mind) mib ->
    (* selected component *)
    ind.(inductive_ind) < #|mib.(ind_bodies)| ->
    ∑ ty, generate_type mib ind u s = Some ty;

  (** Body generation succeeds under the same conditions and produces a
      mutual fixpoint focused on the selected component. *)
  eliminator_body_generation_success :
    forall (Σ : global_env_ext) mib ind u s,
    (* environment *)
    wf Σ ->
    (* inductive *)
    declared_minductive Σ ind.(inductive_mind) mib ->
    (* selected component *)
    ind.(inductive_ind) < #|mib.(ind_bodies)| ->
    ∑ defs, generate_body mib ind u s = Some (tFix defs ind.(inductive_ind));

  (** The complete generation result agrees with Template: failures coincide,
      and successful bodies coincide up to annotation erasure. *)
  eliminator_coincide :
    forall (Σ : global_env_ext) mib ind u s,
    (* environment *)
    wf Σ ->
    declared_minductive Σ ind.(inductive_mind) mib ->
    (* inductive *)
    All (fun component => component.(ind_kelim) <> None) mib.(ind_bodies) ->
    (* universe instance *)
    subst_instance u (abstract_ind_instance mib) = u ->
    ∑ template_mib,
        (PCUICToTemplate.trans_minductive_body ind.(inductive_mind) mib = Some template_mib)
      × (generate_template_body template_mib ind u s =
          option_map PCUICToTemplate.trans (generate_body mib ind u s));

  (** The generated fixpoint passes the separate structural well-formedness
      check: its bodies start with lambdas and its structural arguments
      refer to the same finite inductive block, with no eta records.
      The source components must be completed and have no record eta.
      This guarantee does not assume guard acceptance or body typing. *)
  eliminator_fixpoint_wellformed :
    forall (Σ : global_env_ext) mib ind u s defs,
    (* environment *)
    lookup_env Σ ind.(inductive_mind) = Some (InductiveDecl mib) ->
    (* parameter count *)
    context_assumptions mib.(ind_params) = mib.(ind_npars) ->
    (* syntax restrictions *)
    parameters_without_lets 0 (List.rev mib.(ind_params)) = true ->
    indices_without_lets mib = true ->
    mib.(ind_finite) = Finite ->
    forallb (fun component => negb (eta_record component)) mib.(ind_bodies) = true ->
    (* completed components *)
    All (fun component => component.(ind_kelim) <> None) mib.(ind_bodies) ->
    (* generated eliminator and its fixpoint *)
    generate_body mib ind u s = Some (tFix defs ind.(inductive_ind)) ->
    wf_fixpoint Σ defs = true;

  (** The generated eliminator type itself inhabits a sort in the empty
      context. This requires a valid target sort, but no permission to
      eliminate the inductive into that sort. *)
  eliminator_type_checks :
    forall (Σ : global_env_ext) mib ind u s ty,
    (* environment *)
    wf Σ ->
    (* inductive *)
    declared_minductive Σ ind.(inductive_mind) mib ->
    (* syntax restrictions *)
    parameters_without_lets 0 (List.rev mib.(ind_params)) = true ->
    indices_without_lets mib = true ->
    recursive_instances_are_abstract ind.(inductive_mind) mib ->
    (* universe instance and elimination sort *)
    consistent_instance_ext Σ mib.(ind_universes) u ->
    wf_sort Σ s ->
    (* generated type *)
    generate_type mib ind u s = Some ty ->
    ∑ r, typing Σ [] ty (tSort r);

  (** The generated body has the generated eliminator type in the empty
      context. Every mutual component must permit elimination into [s],
      since the body contains their mutual recursor. Eta-record components
      are excluded because the generated bodies use cases and fixpoints. *)
  eliminator_body_checks : forall (Σ : global_env_ext) mib ind u s ty body,
    (* environment *)
    wf Σ ->
    (* inductive *)
    declared_minductive Σ ind.(inductive_mind) mib ->
    (* syntax restrictions *)
    parameters_without_lets 0 (List.rev mib.(ind_params)) = true ->
    indices_without_lets mib = true ->
    mib.(ind_finite) = Finite ->
    forallb (fun component => negb (eta_record component)) mib.(ind_bodies) = true ->
    recursive_instances_are_abstract ind.(inductive_mind) mib ->
    (* universe instance and elimination sort *)
    consistent_instance_ext Σ mib.(ind_universes) u ->
    wf_sort Σ s ->
    forallb (fun component => is_allowed_ind_elimination component.(ind_kelim) s) mib.(ind_bodies) = true ->
    (* generated type and body *)
    generate_type mib ind u s = Some ty ->
    generate_body mib ind u s = Some body ->
    typing Σ [] body ty;

  (** Successful generation satisfies the constructor computation rule.
      The rule assumes typing of the application and gives a nonempty
      weak-head reduction to the constructor method application. *)
  eliminator_constructor_computation :
    forall (Σ : global_env_ext) mib ind u s ty defs,
    (* environment *)
    wf Σ ->
    (* syntax restrictions *)
    parameters_without_lets 0 (List.rev mib.(ind_params)) = true ->
    indices_without_lets mib = true ->
    (forall component, nth_error mib.(ind_bodies) ind.(inductive_ind) = Some component ->
      negb (eqb component.(ind_sort) Sort.sSProp) = true) ->
    (* generated eliminator and its fixpoint *)
    generate_type mib ind u s = Some ty ->
    generate_body mib ind u s = Some (tFix defs ind.(inductive_ind)) ->
    eliminator_computation_rule Σ mib ind u s ty defs
}.


(** Combined contract: under the formation and elimination hypotheses,
    generate an eliminator with typing, structural, guard and computation
    guarantees and Template correspondence for the same type and body. *)
Record EliminatorSpecification {guard_eliminators : GuardAcceptsEliminators pc generate_body} := {

  eliminator_specification :

  (** Hypotheses *)
    forall (Σ : global_env_ext) mib ind u s,
    (* environment *)
    wf Σ ->
    (* inductive *)
    declared_minductive Σ ind.(inductive_mind) mib ->
    additional_syntax_restriction ind.(inductive_mind) mib ->
    ind.(inductive_ind) < #|mib.(ind_bodies)| ->
    (* universe instance and elimination sort *)
    consistent_instance_ext Σ mib.(ind_universes) u ->
    wf_sort Σ s ->
    forallb (fun component => is_allowed_ind_elimination component.(ind_kelim) s) mib.(ind_bodies) = true ->

    (** Theorems *)
    ∑ ty template_mib defs r,
        (* success *)
        (generate_type mib ind u s = Some ty)
      × (generate_body mib ind u s = Some (tFix defs ind.(inductive_ind)))
      (* coincide with the Template implementation *)
      × (PCUICToTemplate.trans_minductive_body ind.(inductive_mind) mib = Some template_mib)
      × (generate_template_body template_mib ind u s =
          option_map PCUICToTemplate.trans (generate_body mib ind u s))
        (* well-typed *)
      × (typing Σ [] ty (tSort r))
      × (typing Σ [] (tFix defs ind.(inductive_ind)) ty)
        (* wf & guard *)
      × (wf_fixpoint Σ defs = true)
      × (fix_guard Σ [] defs)
      (* computation rules *)
      × eliminator_computation_rule Σ mib ind u s ty defs
}.


(** Assemble the intermediate guarantees, including Template correspondence,
    into the combined specification. *)
Lemma eliminator_specification_of_intermediate
    {guard_eliminators : GuardAcceptsEliminators pc generate_body}
    (positivity_stable : @PositivityStable eliminator_positivity_criterion) :
  EliminatorIntermediateSpecification ->
  EliminatorSpecification.
Proof.
  intros [type_success body_success coincide fix_wellformed type_checks body_checks computation].
  constructor.
  intros Σ mib ind u s wfΣ declared restricted selected instance sorted permitted.
  assert (formed : wf_inductive Σ ind.(inductive_mind) mib).
  { exact (@on_declared_minductive _ positivity_stable _ _ gc_correct _ _ _ wfΣ declared). }
  destruct restricted as [source_parameter_lets source_index_lets source_finite source_no_eta source_no_sprop source_recursive_instances].
  destruct (type_success Σ mib ind u s wfΣ declared selected) as [ty type_generated].
  destruct (body_success Σ mib ind u s wfΣ declared selected) as [defs body_generated].
  destruct (type_checks Σ mib ind u s ty wfΣ declared source_parameter_lets source_index_lets source_recursive_instances instance sorted type_generated)
    as [r type_typed].
  assert (lookup : lookup_env Σ ind.(inductive_mind) = Some (InductiveDecl mib)).
  { exact (declared_minductive_to_gen (wfΣ := wfΣ) declared). }
  assert (completed : All (fun component => component.(ind_kelim) <> None) mib.(ind_bodies)).
  { eapply All_impl; [exact (forallb_All _ _ permitted)|].
    intros component allowed unfinished.
    change (is_allowed_ind_elimination component.(ind_kelim) s = true) in allowed.
    rewrite unfinished in allowed. discriminate. }
  destruct (coincide Σ mib ind u s wfΣ declared completed
    (subst_instance_id_mdecl Σ u mib instance))
    as [template_mib [block_erased template_generated]].
  exists ty, template_mib, defs, r.
  split; [exact type_generated|].
  split; [exact body_generated|].
  split; [exact block_erased|].
  split; [exact template_generated|].
  split; [exact type_typed|].
  split.
  - exact (body_checks Σ mib ind u s ty (tFix defs ind.(inductive_ind)) wfΣ declared source_parameter_lets source_index_lets source_finite source_no_eta source_recursive_instances instance sorted
      permitted type_generated body_generated).
  - split.
    + exact (fix_wellformed Σ mib ind u s defs lookup (onNpars formed) source_parameter_lets source_index_lets source_finite source_no_eta completed
        body_generated).
    + split.
      * exact (eliminator_guard_accepts pc generate_body Σ mib ind u s defs wfΣ lookup formed completed source_parameter_lets source_index_lets body_generated).
      * exact (computation Σ mib ind u s ty defs wfΣ source_parameter_lets source_index_lets
          (fun _ selected_component => nth_error_forallb selected_component source_no_sprop)
          type_generated body_generated).
Qed.

End EliminatorSpecification.
