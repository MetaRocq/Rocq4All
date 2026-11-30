(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import List PeanoNat Lia.
From MetaRocq.Common Require Import BasicAst Kernames Universes Primitive.
From MetaRocq.Utils Require Import ReflectEq.
From MetaRocq.Template Require Import TemplateSyntaxSharing.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.PCUIC Require Import PCUICAlphaAdmissible PCUICConversionBoundary.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateLNKernelConversion
  TemplateLNKernelSubstitution TemplateLNKernelReadback.
From Partial Require Import Util Partial.
From MetaRocq.PCUIC.Conversion Require Import PCUICContextSelfInstantiation.
From MetaRocq.SafeChecker Require Import TemplateAnnotationSearch TemplateConversionAgreements TemplateBidirectional TemplateRecursiveTyping.
From MetaRocq.SafeChecker Require Import TemplateDirectCheckEliminations TemplateDirectConversionModel.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICCumulativitySpec PCUICPrimitive PCUICPrimitiveFree
  PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require PCUICRaiseLift.
From MetaRocq.Utils Require Import MRSquash MRProd.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateNatLiteralInference.
From MetaRocq.SafeChecker Require Import TemplateConversionLazyDeltaCorrectness
  TemplateConversionSimulations TemplateConversionEnvironmentModel
  TemplateConversionBackend TemplateConversionFoundations.
From MetaRocq.PCUIC.Syntax Require Import PCUICClosed.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivitySoundness.
From MetaRocq.PCUIC Require Import PCUICContextSubst PCUICCtxInst.
From MetaRocq.PCUIC.Conversion Require Import PCUICContextSelfInstantiation.
From MetaRocq.SafeChecker Require Import TemplateDirectCheck TemplateConversionAgreements TemplateAnnotationSearch.
Import ListNotations.

Module TemplateLNKernelTyping.
Module C := TemplateLNKernelConversion.
Module H := TemplateLNKernelSubstitution.
Module K := TemplateLNKernelReadback.

Section Algorithm.
Context (declarations : Ast.Env.global_declarations)
  (universes : template_universe_comparison) (unfolds : kername -> bool)
  (valid_sort : sort -> bool)
  (valid_instance : universes_decl -> Instance.t -> bool).

Local Abbreviation head := (H.reduce_head declarations universes unfolds).
Local Abbreviation cumulative := (C.run_cumul declarations universes unfolds).

Local Definition bind_some {A B} (input : partial (option A))
    (next : A -> partial (option B)) : partial (option B) :=
  p_bind input (fun result => match result with Some a => next a | None => p_ret None end).

Local Definition infer_sort locals inferred : partial (option sort) :=
  bind_some inferred (fun ty =>
    p_bind (head locals Relevant ty) (fun result =>
      p_ret (match K.syntax result with Ast.tSort s => Some s | _ => None end))).

Local Definition check locals inferred expected : partial (option unit) :=
  bind_some inferred (fun actual =>
    p_bind (cumulative locals actual expected) (fun result =>
      p_ret (match result with Some true => Some tt | _ => None end))).

Local Definition extend (locals : K.context) name (body : option K.term) (domain : K.term) :=
  TemplateBasicAst.mkdecl name body domain :: locals.

Local Definition apply_argument locals arg arg_type inferred :=
  bind_some inferred (fun ty =>
    p_bind (head locals Relevant ty) (fun result =>
      match K.syntax result with
      | Ast.tProd _ A B =>
          bind_some (check locals arg_type (K.encode A)) (fun _ =>
            p_ret (Some (H.instantiate [arg] (K.encode B))))
      | _ => p_ret None
      end)).

Local Fixpoint apply_arguments locals
    (args : list (K.term * partial (option K.term))) (inferred : partial (option K.term)) :=
  match args with
  | [] => inferred
  | (arg, arg_type) :: rest =>
      apply_arguments locals rest (apply_argument locals arg arg_type inferred)
  end.

Local Definition infer_lambda locals name A domain (body : unit -> partial (option K.term)) :=
  bind_some (infer_sort locals domain) (fun sa =>
    if ReflectEq.eqb (relevance_of_sort sa) (binder_relevance name) then
      bind_some (body tt) (fun ty =>
        p_ret (Some (K.encode (Ast.tProd name (K.syntax A)
          (K.syntax (K.abstract_binder (length locals) ty))))))
    else p_ret None).

Local Definition infer_product locals (name : aname) domain
    (body_sort : unit -> partial (option sort)) :=
  bind_some (infer_sort locals domain) (fun sa =>
    if ReflectEq.eqb (relevance_of_sort sa) (binder_relevance name) then
      bind_some (body_sort tt) (fun sb =>
        p_ret (Some (K.encode (Ast.tSort (Sort.sort_of_product sa sb)))))
    else p_ret None).

Local Definition infer_let locals (name : aname) A value domain value_type
    (body : unit -> partial (option K.term)) :=
  bind_some (infer_sort locals domain) (fun sa =>
    if ReflectEq.eqb (relevance_of_sort sa) (binder_relevance name) then
      bind_some (check locals value_type A) (fun _ =>
        bind_some (body tt) (fun ty =>
          p_ret (Some (H.instantiate [value] (K.abstract_binder (length locals) ty)))))
    else p_ret None).

Local Definition relative_name size depth index :=
  if index <? depth then size + depth - index else
  let name := index - depth in
  if name <=? size then name else depth + name.

Local Definition infer_constant locals name instance : partial (option K.term) :=
  p_ret (match template_lookup declarations name with
  | Some (Ast.Env.ConstantDecl cb) =>
      if valid_instance cb.(Ast.Env.cst_universes) instance then
        Some (K.read (length (locals : K.context)) (subst_instance instance cb.(Ast.Env.cst_type)))
      else None
  | _ => None
  end).

Local Definition projection_result size p receiver reduced :=
  let '(head, args) := AstUtils.decompose_app (K.syntax reduced) in
  match head with
  | Ast.tInd ind inst =>
    if andb (ReflectEq.eqb ind p.(proj_ind)) (Nat.eqb (length args) p.(proj_npars)) then
      option_map (fun pd =>
        let values := receiver :: map K.encode (List.rev args) in
        H.instantiate values
          (K.read_at size (length values) (subst_instance inst pd.(Ast.Env.proj_type))))
        (direct_projection_decl declarations p)
    else None
  | _ => None
  end.

Local Definition infer_projection locals p receiver inferred :=
  bind_some inferred (fun ty =>
    p_bind (head locals Relevant ty) (fun reduced =>
      p_ret (projection_result (length locals) p receiver reduced))).

Local Definition primitive_registration tag :=
  let knowledge := template_retroknowledge universes in
  match tag with
  | primInt => MetaRocq.Common.Environment.Retroknowledge.retro_int63 knowledge
  | primFloat => MetaRocq.Common.Environment.Retroknowledge.retro_float64 knowledge
  | primString => MetaRocq.Common.Environment.Retroknowledge.retro_string knowledge
  | primArray => MetaRocq.Common.Environment.Retroknowledge.retro_array knowledge
  end.

Local Definition primitive_type_name tag :=
  match primitive_registration tag with
  | Some name =>
    match template_lookup declarations name with
    | Some (Ast.Env.ConstantDecl _) => Some name
    | _ => None
    end
  | None => None
  end.

Local Definition infer_scalar tag : partial (option K.term) :=
  p_ret (option_map (fun name => K.encode (Ast.tConst name [])) (primitive_type_name tag)).

Local Fixpoint check_elements locals expected elements : partial (option unit) :=
  match elements with
  | [] => p_ret (Some tt)
  | element :: rest => bind_some (check locals element expected) (fun _ =>
      check_elements locals expected rest)
  end.

Local Definition infer_array locals u A type_of default values : partial (option K.term) :=
  match primitive_type_name primArray with
  | Some name =>
    if valid_sort (sType u) then
      bind_some (check locals type_of (K.encode (Ast.tSort (sType u)))) (fun _ =>
      bind_some (check locals default A) (fun _ =>
      bind_some (check_elements locals A values) (fun _ =>
        p_ret (Some (K.encode (Ast.tApp (Ast.tConst name [u]) [K.syntax A]))))))
    else p_ret None
  | None => p_ret None
  end.

Local Fixpoint check_telescope locals (fields : Ast.Env.context) (values : list K.term)
    (inputs : list (K.term * partial (option K.term))) : partial (option unit) :=
  let instantiate_field raw :=
    H.instantiate values (K.read_at (length locals) (length values) raw) in
  match fields with
  | [] => match inputs with [] => p_ret (Some tt) | _ => p_ret None end
  | field :: rest =>
    match field.(TemplateBasicAst.decl_body), inputs with
    | Some body, _ => check_telescope locals rest (instantiate_field body :: values) inputs
    | None, (value, inferred) :: tail =>
      bind_some (check locals inferred (instantiate_field field.(TemplateBasicAst.decl_type)))
        (fun _ => check_telescope locals rest (value :: values) tail)
    | None, [] => p_ret None
    end
  end.

Local Definition constructor_type size ind k_instance md cd telescope (args : list K.term) :=
  let values := List.rev args in
  let index_type raw :=
    let restored := TemplateSyntaxSharing.shared_subst (template_inductive_subst ind k_instance md)
      (length md.(Ast.Env.ind_params) + length cd.(Ast.Env.cstr_args))
      (subst_instance k_instance raw) in
    H.instantiate values
      (K.read_at size (length values) (template_expand_lets (List.rev telescope) restored)) in
  K.encode (Ast.mkApps (Ast.tInd ind k_instance)
    (map K.syntax (firstn (template_assumptions md.(Ast.Env.ind_params)) args ++
      map index_type cd.(Ast.Env.cstr_indices)))).

Local Definition infer_inductive locals ind inst inputs :=
  match template_inductive declarations ind with
  | Some (md, id) =>
    if valid_instance md.(Ast.Env.ind_universes) inst then
      bind_some (check_telescope locals (template_inductive_telescope inst md id) [] inputs)
        (fun _ => p_ret (Some (K.encode (Ast.tSort (subst_instance_sort inst id.(Ast.Env.ind_sort))))))
    else p_ret None
  | None => p_ret None
  end.

Local Definition infer_constructor locals ind index inst inputs :=
  match template_constructor declarations ind index with
  | Some (md, cd) =>
    if valid_instance md.(Ast.Env.ind_universes) inst then
      let fields := template_constructor_telescope ind inst md cd in
      bind_some (check_telescope locals fields [] inputs)
        (fun _ => p_ret (Some (constructor_type (length locals) ind inst md cd fields (map fst inputs))))
    else p_ret None
  | None => p_ret None
  end.

Local Definition infer_spine locals f inputs inferred :=
  match f with
  | Ast.tApp _ _ => p_ret None
  | Ast.tInd ind inst => infer_inductive locals ind inst inputs
  | Ast.tConstruct ind index inst => infer_constructor locals ind index inst inputs
  | _ => apply_arguments locals inputs inferred
  end.

Local Definition recursive_guard :=
  bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool.

Local Fixpoint check_recursive_types locals (defs : TemplateBasicAst.mfixpoint Ast.term) types : partial (option unit) :=
  match defs, types with
  | [], [] => p_ret (Some tt)
  | d :: ds, inferred :: rest =>
      bind_some (infer_sort locals inferred) (fun s =>
        if ReflectEq.eqb (relevance_of_sort s) d.(TemplateBasicAst.dname).(binder_relevance)
        then check_recursive_types locals ds rest else p_ret None)
  | _, _ => p_ret None
  end.

Local Fixpoint check_recursive_bodies locals outer added (defs : TemplateBasicAst.mfixpoint Ast.term) bodies : partial (option unit) :=
  match defs, bodies with
  | [], [] => p_ret (Some tt)
  | d :: ds, body :: rest =>
      bind_some (check locals body (K.weaken outer added (K.encode d.(TemplateBasicAst.dtype))))
        (fun _ => check_recursive_bodies locals outer added ds rest)
  | _, _ => p_ret None
  end.

Local Definition finish_recursive (guard : recursive_guard) locals cofix_flag (defs : TemplateBasicAst.mfixpoint Ast.term) original index :=
  if guard cofix_flag (K.close_context locals) original then
    p_ret (option_map (fun d => K.encode d.(TemplateBasicAst.dtype)) (nth_error defs index))
  else p_ret None.

Local Definition infer_recursive guard locals cofix_flag defs original index types bodies :=
  bind_some (check_recursive_types locals (defs : TemplateBasicAst.mfixpoint Ast.term) types) (fun _ =>
  bind_some (check_recursive_bodies (K.recursive_context locals defs) (length locals)
    (length defs) defs bodies) (fun _ =>
    finish_recursive guard locals cofix_flag defs original index)).

Local Definition open_signatures size depth :=
  map (TemplateBasicAst.map_def (fun A => K.syntax (K.open_binders size depth (K.encode A))) (fun _ => Ast.tRel 0)).

Local Definition guard_definitions size depth defs :=
  map (TemplateBasicAst.map_def
    (fun A => K.close_at size depth (K.encode A))
    (fun b => K.close_at size (length defs + depth) (K.encode b))) defs.

Variable guard : recursive_guard.

Fixpoint infer_at size depth (raw : Ast.term) (locals : K.context) {struct raw}
    : partial (option K.term) :=
  let here subject := infer_at size depth subject locals in
  let opened subject := K.open_binders size depth (K.encode subject) in
  let under name body domain := extend locals name body (opened domain) in
  match raw with
  | Ast.tRel i => p_ret (option_map TemplateBasicAst.decl_type
      (K.lookup locals (relative_name size depth i)))
  | Ast.tSort s => p_ret (if valid_sort s then Some (K.encode (Ast.tSort (Sort.super s))) else None)
  | Ast.tProd name A B =>
      infer_product locals name (here A) (fun _ =>
        let body_locals := under name None A in
        infer_sort body_locals (infer_at size (S depth) B body_locals))
  | Ast.tLambda name A b =>
      infer_lambda locals name (opened A) (here A)
        (fun _ => infer_at size (S depth) b (under name None A))
  | Ast.tLetIn name b A t =>
      infer_let locals name (opened A) (opened b) (here A) (here b)
        (fun _ => infer_at size (S depth) t (under name (Some (opened b)) A))
  | Ast.tConst name instance => infer_constant locals name instance
  | Ast.tFix defs index =>
      let opened_defs := open_signatures size depth defs in
      let types := map (fun d => here d.(TemplateBasicAst.dtype)) defs in
      let inner := K.recursive_context locals opened_defs in
      let bodies := map (fun d => infer_at size (length defs + depth)
        d.(TemplateBasicAst.dbody) inner) defs in
      infer_recursive guard locals false opened_defs (guard_definitions size depth defs) index types bodies
  | Ast.tCoFix defs index =>
      let opened_defs := open_signatures size depth defs in
      let types := map (fun d => here d.(TemplateBasicAst.dtype)) defs in
      let inner := K.recursive_context locals opened_defs in
      let bodies := map (fun d => infer_at size (length defs + depth)
        d.(TemplateBasicAst.dbody) inner) defs in
      infer_recursive guard locals true opened_defs (guard_definitions size depth defs) index types bodies
  | Ast.tProj p c => infer_projection locals p (opened c) (here c)
  | Ast.tInt _ => infer_scalar primInt
  | Ast.tFloat _ => infer_scalar primFloat
  | Ast.tString _ => infer_scalar primString
  | Ast.tArray u values default A => infer_array locals u (opened A)
      (here A) (here default) (map here values)
  | Ast.tNat ind _ => p_ret (option_map (K.read (length locals))
      (template_nat_literal_type declarations ind))
  | Ast.tInd ind inst => infer_inductive locals ind inst []
  | Ast.tConstruct ind index inst => infer_constructor locals ind index inst []
  | Ast.tApp f ((_ :: _) as args) =>
      infer_spine locals f (map (fun arg => (opened arg, here arg)) args) (here f)
  | _ => p_ret None
  end.

Definition infer locals (subject : K.term) := infer_at (length locals) 0 (K.syntax subject) locals.

Definition sort_term locals subject := infer_sort locals (infer locals subject).

Definition check_term locals subject expected := check locals (infer locals subject) expected.

Definition check_declaration locals relevance A (body : option K.term) :=
  bind_some (sort_term locals A) (fun s =>
    if ReflectEq.eqb (relevance_of_sort s) relevance then
      match body with
      | None => p_ret (Some s)
      | Some b => bind_some (check_term locals b A) (fun _ => p_ret (Some s))
      end
    else p_ret None).

End Algorithm.

Section Soundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  (declarations : Ast.Env.global_declarations)
  (translated : trans_global_decls (PCUICEnvironment.declarations (fst Σ)) = Some declarations)
  (unfolds : kername -> bool).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation encoded_context Γ := (K.read_context (trans_local Γ)).
Local Abbreviation quoted Γ t := (K.read (length (trans_local Γ)) (trans t)).

Local Definition positive_inference Γ raw inferred :=
  forall encoded, inferred ↦ Some encoded ->
  ∥ { t : term & { A : term & (Σ ⨾ Γ ⊢ t : A) × (trans t = raw) ×
      (encoded = quoted Γ A) } } ∥.

Local Lemma bind_some_observation {A B} (input : partial (option A))
    (next : A -> partial (option B)) (result : B) :
  bind_some input next ↦ Some result ->
  exists arg, (input ↦ Some arg) /\ (next arg ↦ Some result).
Proof.
  unfold bind_some. intros observed.
  destruct (TemplateLazyDeltaCorrectness.hasdef_bind_inv _ _ _ observed)
    as [[arg|] [input_observed continued]].
  - now exists arg.
  - apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in continued. discriminate.
Qed.

Lemma check_sound Γ raw inferred A s :
  positive_inference Γ raw inferred ->
  Σ ⨾ Γ ⊢ A : tSort s ->
  check declarations universes unfolds (encoded_context Γ) inferred (quoted Γ A) ↦ Some tt ->
  ∥ { t : term & (Σ ⨾ Γ ⊢ t : A) × (trans t = raw) } ∥.
Proof.
  intros inference sorted observation.
  unfold check in observation.
  destruct (bind_some_observation _ _ _ observation) as [encoded [computed compared]].
  destruct (inference _ computed) as [[t [B [typed [erased ->]]]]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [sB sortedB].
  destruct (TemplateLazyDeltaCorrectness.hasdef_bind_inv _ _ _ compared)
    as [[accepted|] [observed returned]]; try (destruct accepted);
    apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned; try discriminate.
  destruct (C.run_cumul_sound wfΣ hInj hHeads hNorm hComparison declarations translated unfolds
    Γ B A sB s sortedB sorted observed) as [raised].
  destruct (PCUICRaiseLift.raise_lift wfΣ hNorm hInj hComparison typed sorted raised)
    as [t' [typed' same]].
  apply sq. exists t'. split; [exact typed'|].
  rewrite <- erased. destruct same as [->|[P [b ->]]]; [reflexivity|].
  apply TemplateConversionSimulations.TemplateConversionReduction.trans_up_at.
Qed.


Lemma infer_sort_sound Γ raw inferred s :
  positive_inference Γ raw inferred ->
  infer_sort declarations universes unfolds (encoded_context Γ) inferred ↦ Some s ->
  ∥ { t : term & (Σ ⨾ Γ ⊢ t : tSort s) × (trans t = raw) } ∥.
Proof.
  intros inference observation.
  unfold infer_sort in observation.
  destruct (bind_some_observation _ _ _ observation) as [encoded [computed exposed]].
  destruct (inference _ computed) as [[t [A [typed [erased ->]]]]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [sA sorted].
  destruct (TemplateLazyDeltaCorrectness.hasdef_bind_inv _ _ _ exposed)
    as [residual [observed returned]].
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned.
  pose proof (type_Sort Σ Γ sA (typing_wf_local sorted)
    (PCUICWfUniverses.typing_wf_sort wfΣ sorted)) as sort_sorted.
  assert (relevant : Sort.is_sprop (Sort.super sA) = false) by (destruct sA; reflexivity).
  rewrite trans_local_length in observed.
  destruct (H.reduce_head_typed_result wfΣ hInj hHeads hNorm declarations universes
    unfolds Γ A (tSort sA) (Sort.super sA) residual
    (template_constants_of_translation wfΣ translated)
    (template_completed_environment_view wfΣ declarations translated)
    sorted sort_sorted relevant observed) as [[head [encoded_head converted]]].
  rewrite encoded_head in returned.
  destruct (trans head) eqn:shape; try discriminate.
  injection returned as <-.
  apply TemplateConversionSimulation.template_trans_sort_inv in shape.
  apply sq. exists t. split; [|exact erased].
  rewrite <- shape.
  eapply (TemplateConversionSimulation.typing_source_surface_core wfΣ hInj hNorm).
  - eapply type_Conv; [exact typed|exact (snd (conv_typing wfΣ _ _ _ _ converted))|exact converted].
  - exact (snd (conv_typing wfΣ _ _ _ _ converted)).
Qed.


Local Lemma closed_lookup_type (Γ : context) :
  PCUICAst.closed_ctx Γ = true ->
  forall n d, nth_error Γ n = Some d ->
  PCUICAst.closedn (length Γ - S n) d.(decl_type) = true.
Proof.
  induction Γ as [|head tail IH]; intros closed [|n] d found; try discriminate found.
  all: rewrite PCUICClosed.closedn_ctx_cons in closed.
  all: apply Bool.andb_true_iff in closed as [tail_closed head_closed].
  - injection found as <-. unfold test_decl in head_closed.
    replace (length (head :: tail) - 1) with (length tail) by (cbn [length]; lia).
    cbn [Nat.add] in head_closed.
    destruct (decl_body head) in head_closed.
    + exact (proj2 (proj1 (Bool.andb_true_iff _ _) head_closed)).
    + exact head_closed.
  - apply (IH tail_closed n d found).
Qed.

Local Lemma relative_lookup_sound Γ index :
  wf_local Σ Γ ->
  positive_inference Γ (Ast.tRel index)
    (p_ret (option_map TemplateBasicAst.decl_type (K.lookup (encoded_context Γ)
      (K.name_index (length (trans_local Γ)) index)))).
Proof.
  intros wfΓ result observation.
  destruct (nth_error Γ index) as [d|] eqn:found.
  2: {
    rewrite K.lookup_read_context in observation.
    unfold trans_local in observation. rewrite nth_error_map, found in observation.
    apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observation. discriminate.
  }
  assert (scoped : Ast.closedn (length (trans_local Γ) - S index)
    (TemplateBasicAst.decl_type (trans_decl d)) = true).
  { rewrite trans_local_length. cbn [trans_decl TemplateBasicAst.decl_type].
    apply nested_trans_closed.
    now apply (closed_lookup_type Γ (PCUICClosedTyp.closed_wf_local wfΣ wfΓ) index d). }
  assert (lookup : nth_error (trans_local Γ) index = Some (trans_decl d))
    by (unfold trans_local; now rewrite nth_error_map, found).
  rewrite (K.lookup_read_type _ _ _ lookup scoped) in observation.
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observation.
  injection observation as <-.
  apply sq. exists (tRel index), (lift (S index) 0 (decl_type d)).
  split; [eapply type_Rel; eassumption|].
  split; [reflexivity|now rewrite trans_lift].
Qed.


Lemma infer_lambda_sound Γ na rawA rawb domain body :
  positive_inference Γ rawA domain ->
  (forall s A, Σ ⨾ Γ ⊢ A : tSort s -> trans A = rawA ->
    isSortRel s na.(binder_relevance) ->
    positive_inference (vass na s A :: Γ) rawb (body tt)) ->
  positive_inference Γ (Ast.tLambda na rawA rawb)
    (infer_lambda declarations universes unfolds (encoded_context Γ) na
      (K.read (length (trans_local Γ)) rawA) domain body).
Proof.
  intros domain_sound body_sound result observation.
  unfold infer_lambda in observation.
  destruct (bind_some_observation _ _ _ observation) as [s [exposed next]].
  destruct (infer_sort_sound _ _ _ _ domain_sound exposed) as [[A [sorted erased]]].
  destruct (ReflectEq.eqb (relevance_of_sort s) na.(binder_relevance)) eqn:relevance.
  2: { apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in next. discriminate. }
  apply ReflectEq.eqb_eq in relevance.
  destruct (bind_some_observation _ _ _ next) as [ty [inferred returned]].
  destruct (body_sound s A sorted erased relevance _ inferred)
    as [[b [B [typed [erased_body ->]]]]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [sb sortedB].
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned.
  apply sq. exists (tLambda na s sb A B b), (tProd na s sb A B).
  split.
  - apply type_Lambda; [|exact sortedB|exact typed].
    split; [exact tt|]. exists s. split; [exact sorted|].
    constructor. now split.
  - split.
    + cbn [trans]. now rewrite erased, erased_body.
    + injection returned as <-.
      change (K.encode (Ast.tProd na (K.syntax (K.read (length (trans_local Γ)) rawA))
         (K.syntax (K.abstract_binder (length (encoded_context Γ))
           (K.read (S (length (trans_local Γ))) (trans B))))) = quoted Γ (tProd na s sb A B)).
      rewrite K.read_context_length, K.abstract_binder_read, <- erased.
      reflexivity.
Qed.


Lemma infer_product_sound Γ na rawA rawB domain body_sort :
  positive_inference Γ rawA domain ->
  (forall s A sb, Σ ⨾ Γ ⊢ A : tSort s -> trans A = rawA ->
    isSortRel s na.(binder_relevance) -> body_sort tt ↦ Some sb ->
    ∥ { B : term & (Σ ⨾ (vass na s A :: Γ) ⊢ B : tSort sb) × (trans B = rawB) } ∥) ->
  positive_inference Γ (Ast.tProd na rawA rawB)
    (infer_product declarations universes unfolds (encoded_context Γ) na domain body_sort).
Proof.
  intros domain_sound body_sound result observation.
  unfold infer_product in observation.
  destruct (bind_some_observation _ _ _ observation) as [s [exposed next]].
  destruct (infer_sort_sound _ _ _ _ domain_sound exposed) as [[A [sorted erased]]].
  destruct (ReflectEq.eqb (relevance_of_sort s) na.(binder_relevance)) eqn:relevance.
  2: { apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in next. discriminate. }
  apply ReflectEq.eqb_eq in relevance.
  destruct (bind_some_observation _ _ _ next) as [sb [inferred returned]].
  destruct (body_sound s A sb sorted erased relevance inferred) as [[B [sortedB erasedB]]].
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned. injection returned as <-.
  apply sq. exists (tProd na s sb A B), (tSort (Sort.sort_of_product s sb)).
  split.
  - apply type_Prod; [|exact sortedB].
    split; [exact tt|]. exists s. split; [exact sorted|].
    constructor. now split.
  - split; [cbn [trans]; now rewrite erased, erasedB|reflexivity].
Qed.

Lemma infer_let_sound Γ na rawA rawb rawt domain value_type body :
  positive_inference Γ rawA domain ->
  positive_inference Γ rawb value_type ->
  (forall s A b, Σ ⨾ Γ ⊢ A : tSort s -> trans A = rawA ->
    Σ ⨾ Γ ⊢ b : A -> trans b = rawb -> isSortRel s na.(binder_relevance) ->
    positive_inference (vdef na s b A :: Γ) rawt (body tt)) ->
  positive_inference Γ (Ast.tLetIn na rawb rawA rawt)
    (infer_let declarations universes unfolds (encoded_context Γ) na
      (K.read (length (trans_local Γ)) rawA) (K.read (length (trans_local Γ)) rawb)
      domain value_type body).
Proof.
  intros domain_sound value_sound body_sound result observation.
  unfold infer_let in observation.
  destruct (bind_some_observation _ _ _ observation) as [s [exposed next]].
  destruct (infer_sort_sound _ _ _ _ domain_sound exposed) as [[A [sorted erased]]].
  destruct (ReflectEq.eqb (relevance_of_sort s) na.(binder_relevance)) eqn:relevance.
  2: { apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in next. discriminate. }
  apply ReflectEq.eqb_eq in relevance.
  destruct (bind_some_observation _ _ _ next) as [[] [checked continuation]].
  rewrite <- erased in checked.
  destruct (check_sound _ _ _ _ _ value_sound sorted checked) as [[b [typedb erasedb]]].
  destruct (bind_some_observation _ _ _ continuation) as [ty [inferred returned]].
  destruct (body_sound s A b sorted erased typedb erasedb relevance _ inferred)
    as [[t [B [typed [erasedt ->]]]]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [sb sortedB].
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned. injection returned as <-.
  apply sq. exists (tLetIn na s b A t B), (subst0 [b] B).
  split.
  - eapply type_LetIn; [|exact sortedB|exact typed].
    split; [exact typedb|]. exists s. split; [exact sorted|].
    constructor. now split.
  - split.
    + cbn [trans]. now rewrite erasedb, erased, erasedt.
    + change (H.instantiate [K.read (length (trans_local Γ)) rawb]
        (K.abstract_binder (length (encoded_context Γ))
          (K.read (S (length (trans_local Γ))) (trans B))) = quoted Γ (subst0 [b] B)).
      rewrite K.read_context_length, K.abstract_binder_read.
      etransitivity; [exact (H.instantiate_read _ [rawb] (trans B))|].
      rewrite trans_subst.
      cbn [map]. now rewrite erasedb.
Qed.


Lemma apply_argument_sound Γ rawf rawa function_type argument_type :
  positive_inference Γ rawf function_type ->
  positive_inference Γ rawa argument_type ->
  positive_inference Γ (Ast.mkApps rawf [rawa])
    (apply_argument declarations universes unfolds (encoded_context Γ)
      (K.read (length (trans_local Γ)) rawa) argument_type function_type).
Proof.
  intros function_sound argument_sound result observation.
  unfold apply_argument in observation.
  destruct (bind_some_observation _ _ _ observation) as [ty [inferred exposed]].
  destruct (function_sound _ inferred) as [[f [X [typed [erased ->]]]]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [sX sorted].
  destruct (TemplateLazyDeltaCorrectness.hasdef_bind_inv _ _ _ exposed)
    as [residual [observed continued]].
  pose proof (type_Sort Σ Γ sX (typing_wf_local sorted)
    (PCUICWfUniverses.typing_wf_sort wfΣ sorted)) as sort_sorted.
  assert (relevant : Sort.is_sprop (Sort.super sX) = false) by (destruct sX; reflexivity).
  rewrite trans_local_length in observed.
  destruct (H.reduce_head_typed_result wfΣ hInj hHeads hNorm declarations universes
    unfolds Γ X (tSort sX) (Sort.super sX) residual
    (template_constants_of_translation wfΣ translated)
    (template_completed_environment_view wfΣ declarations translated)
    sorted sort_sorted relevant observed) as [[head [encoded_head converted]]].
  rewrite encoded_head in continued.
  destruct (trans head) eqn:shape; try solve [
    apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in continued; discriminate].
  destruct (TemplateConversionSimulation.template_trans_product_inv _ _ _ _ shape)
    as [sa [sb [A [B [[shapeH erasedA] erasedB]]]]].
  pose proof (snd (conv_typing wfΣ _ _ _ _ converted)) as typedH.
  assert (typedf : Σ ⨾ Γ ⊢ f : tProd na sa sb A B).
  { rewrite <- shapeH. eapply (TemplateConversionSimulation.typing_source_surface_core wfΣ hInj hNorm).
    - eapply type_Conv; eassumption.
    - exact typedH. }
  destruct (TemplateConversionSimulation.source_surface_core_typing_sort wfΣ hInj hNorm typedH)
    as [sc typedC].
  rewrite shapeH in typedC.
  destruct (inversion_tProd typedC) as [domain sortedB].
  destruct (bind_some_observation _ _ _ continued) as [[] [checked returned]].
  change (check declarations universes unfolds (encoded_context Γ) argument_type
    (K.read (length Γ) t1) ↦ Some tt) in checked.
  rewrite <- trans_local_length, <- erasedA in checked.
  destruct (check_sound _ _ _ _ _ argument_sound (unlift_TypUniv domain) checked)
    as [[a [typeda eraseda]]].
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned. injection returned as <-.
  apply sq. exists (tApp na sa sb A B f a), (subst0 [a] B).
  split.
  - eapply type_App; eassumption.
  - split.
    + cbn [trans]. now rewrite erased, eraseda.
    + change (H.instantiate [K.read (length (trans_local Γ)) rawa]
        (K.read_at (length Γ) 1 t2) = quoted Γ (subst0 [a] B)).
      rewrite trans_local_length, <- eraseda, <- erasedB.
      etransitivity; [exact (H.instantiate_read _ [trans a] (trans B))|].
      rewrite trans_subst.
      reflexivity.
Qed.

Lemma apply_arguments_sound Γ rawf rawargs encoded function_type :
  positive_inference Γ rawf function_type ->
  Forall2 (fun raw '(encoded, inferred) =>
    encoded = K.read (length (trans_local Γ)) raw /\ positive_inference Γ raw inferred)
    rawargs encoded ->
  positive_inference Γ (Ast.mkApps rawf rawargs)
    (apply_arguments declarations universes unfolds (encoded_context Γ) encoded function_type).
Proof.
  intros sound arguments. revert rawf function_type sound.
  induction arguments as [|a [encoded inferred] args rest [-> argument_sound] _ IH];
    intros rawf function_type sound.
  - exact sound.
  - cbn [apply_arguments].
    replace (Ast.mkApps rawf (a :: args)) with (Ast.mkApps (Ast.mkApps rawf [a]) args)
      by (rewrite AstUtils.mkApps_app; reflexivity).
    apply IH. now apply apply_argument_sound.
Qed.


Local Lemma relative_name_read size depth index :
  relative_name size depth
    (if index <? depth then index else depth + K.name_index size (index - depth)) =
  K.name_index (depth + size) index.
Proof.
  unfold relative_name. destruct (index <? depth) eqn:bound.
  - rewrite bound. unfold K.name_index.
    apply Nat.ltb_lt in bound.
    rewrite (proj2 (Nat.ltb_lt index (depth + size)) ltac:(lia)).
    lia.
  - rewrite (proj2 (Nat.ltb_ge (depth + K.name_index size (index - depth)) depth) ltac:(lia)).
    replace (depth + K.name_index size (index - depth) - depth) with (K.name_index size (index - depth)) by lia.
    unfold K.name_index.
    apply Nat.ltb_ge in bound.
    destruct (index - depth <? size) eqn:scoped.
    + apply Nat.ltb_lt in scoped.
      rewrite (proj2 (Nat.ltb_lt index (depth + size)) ltac:(lia)).
      rewrite (proj2 (Nat.leb_le (size - (index - depth)) size) ltac:(lia)).
      lia.
    + apply Nat.ltb_ge in scoped.
      rewrite (proj2 (Nat.ltb_ge index (depth + size)) ltac:(lia)).
      rewrite (proj2 (Nat.leb_gt (S (index - depth)) size) ltac:(lia)).
      lia.
Qed.

Context (guard : recursive_guard) (sound_guard : direct_recursive_guard_spec (Σ := Σ) guard).

Local Lemma infer_at_relative_sound valid_sort valid_instance Γ size depth index :
  depth + size = length (trans_local Γ) ->
  wf_local Σ Γ ->
  positive_inference Γ (Ast.tRel index)
    (infer_at declarations universes unfolds valid_sort valid_instance guard size depth
      (K.syntax (K.read_at size depth (Ast.tRel index))) (encoded_context Γ)).
Proof.
  intros length_eq wfΓ.
  change (positive_inference Γ (Ast.tRel index)
    (p_ret (option_map TemplateBasicAst.decl_type
      (K.lookup (encoded_context Γ)
        (relative_name size depth
          (if index <? depth then index else depth + K.name_index size (index - depth))))))).
  rewrite relative_name_read, length_eq.
  exact (relative_lookup_sound Γ index wfΓ).
Qed.

Local Lemma opened_assumption Γ size depth na s A :
  depth + size = length (trans_local Γ) ->
  extend (encoded_context Γ) na None (K.open_binders size depth (K.read_at size depth (trans A))) =
  encoded_context (vass na s A :: Γ).
Proof.
  intros lengths. rewrite K.open_binders_read, lengths. reflexivity.
Qed.

Local Lemma opened_definition Γ size depth na s b A :
  depth + size = length (trans_local Γ) ->
  extend (encoded_context Γ) na
    (Some (K.open_binders size depth (K.read_at size depth (trans b))))
    (K.open_binders size depth (K.read_at size depth (trans A))) =
  encoded_context (vdef na s b A :: Γ).
Proof.
  intros lengths. rewrite !K.open_binders_read, lengths. reflexivity.
Qed.

Local Lemma infer_constant_sound valid_instance
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true -> consistent_instance_ext Σ univs inst)
    Γ name inst (wfΓ : wf_local Σ Γ) :
  positive_inference Γ (Ast.tConst name inst)
    (infer_constant declarations valid_instance (encoded_context Γ) name inst).
Proof.
  intros result observed. unfold infer_constant in observed.
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed.
  destruct (template_lookup declarations name) as [[cb|block]|] eqn:lookup; try discriminate.
  destruct (snd (template_constants_of_translation wfΣ translated) name cb lookup)
    as [original [declared ->]].
  cbn [trans_constant_body Ast.Env.cst_universes Ast.Env.cst_type] in observed.
  destruct (valid_instance original.(cst_universes) inst) eqn:valid; try discriminate.
  injection observed as <-.
  apply sq. exists (tConst name inst), (subst_instance inst original.(cst_type)).
  split.
  - eapply type_Const; [exact wfΓ|exact declared|now apply valid_instance_spec].
  - split; [reflexivity|]. now rewrite K.read_context_length, trans_subst_instance.
Qed.

Local Lemma infer_nat_sound Γ ind n :
  wf_local Σ Γ ->
  positive_inference Γ (Ast.tNat ind n)
    (p_ret (option_map (K.read (length (encoded_context Γ)))
      (template_nat_literal_type declarations ind))).
Proof.
  intros wfΓ result returned.
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned.
  destruct (template_nat_literal_type declarations ind) as [A|] eqn:found;
    cbn [option_map] in returned; [|discriminate].
  injection returned as <-.
  destruct (template_nat_literal_type_sound Σ wfΣ hNorm hInj declarations Γ ind n A
    translated wfΓ found) as [[typed erased]].
  apply sq. exists (tNat ind n), (tInd ind [] []).
  split; [exact typed|]. split; [reflexivity|].
  now rewrite K.read_context_length, erased.
Qed.

Local Lemma projection_result_read size p receiver reduced :
  projection_result declarations size p (K.read size receiver) (K.read size reduced) =
  option_map (K.read size) (direct_projection_result declarations p receiver reduced).
Proof.
  unfold projection_result, direct_projection_result.
  destruct (AstUtils.decompose_app reduced) as [head args] eqn:decomposed.
  assert (encoded :
    AstUtils.decompose_app (K.syntax (K.read size reduced)) =
    (K.syntax (K.read size head), map (K.map_free (K.name_index size) 0) args)).
  { destruct reduced; cbn [AstUtils.decompose_app] in decomposed;
      injection decomposed as <- <-; reflexivity. }
  rewrite encoded.
  destruct head as [| | | | | | | | | |ind inst| | | | | | | | | |];
    try reflexivity.
  cbn [K.read K.read_at K.syntax K.map_free_shared syntax_equal K.map_free K.map_free_step].
  rewrite length_map.
  destruct (andb (ReflectEq.eqb ind p.(proj_ind)) (Nat.eqb (length args) p.(proj_npars)));
    [|reflexivity].
  destruct (direct_projection_decl declarations p) as [pd|]; [|reflexivity].
  cbn [option_map]. unfold template_projection_type.
  rewrite <- map_rev, map_map.
  change (Some (H.instantiate
    (map (K.read size) (receiver :: List.rev args))
    (K.read_at size (length (map (K.read size) (receiver :: List.rev args)))
      (subst_instance inst pd.(Ast.Env.proj_type)))) =
    Some (K.read size (Ast.subst (receiver :: List.rev args) 0
      (subst_instance inst pd.(Ast.Env.proj_type))))).
  rewrite length_map. now rewrite H.instantiate_read.
Qed.

Local Lemma infer_projection_sound Γ p raw inferred :
  positive_inference Γ raw inferred ->
  positive_inference Γ (Ast.tProj p raw)
    (infer_projection declarations universes unfolds (encoded_context Γ)
      p (K.read (length (trans_local Γ)) raw) inferred).
Proof.
  intros source_sound result observation.
  unfold infer_projection in observation.
  destruct (bind_some_observation _ _ _ observation) as [ty [computed next]].
  destruct (source_sound _ computed) as [[c [A [typed [erased ->]]]]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [s sorted].
  destruct (TemplateLazyDeltaCorrectness.hasdef_bind_inv _ _ _ next)
    as [residual [head_observed returned]].
  pose proof (type_Sort Σ Γ s (typing_wf_local sorted)
    (PCUICWfUniverses.typing_wf_sort wfΣ sorted)) as sort_sorted.
  assert (relevant : Sort.is_sprop (Sort.super s) = false)
    by (destruct s; reflexivity).
  rewrite trans_local_length in head_observed.
  destruct (H.reduce_head_typed_result wfΣ hInj hHeads hNorm declarations universes
    unfolds Γ A (tSort s) (Sort.super s) residual
    (template_constants_of_translation wfΣ translated)
    (template_completed_environment_view wfΣ declarations translated)
    sorted sort_sorted relevant head_observed) as [[H0 [read_head converted]]].
  pose proof (snd (conv_typing wfΣ _ _ _ _ converted)) as sorted_head.
  assert (typed_head : Σ ⨾ Γ ⊢ c : H0) by (eapply type_Conv; eassumption).
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned.
  rewrite read_head, K.read_context_length, trans_local_length, <- erased,
    projection_result_read in returned.
  destruct (direct_projection_result declarations p (trans c) (trans H0))
    as [T|] eqn:computed_type; [|discriminate].
  cbn [option_map] in returned. injection returned as <-.
  destruct (direct_projection_result_sound wfΣ hInj hNorm
    (completed_direct_environment_contract wfΣ declarations translated)
    Γ p c H0 s T typed_head sorted_head computed_type)
    as [[t [B [[typed_projected erased_projected] erased_type]]]].
  apply sq. exists t, B.
  split; [exact typed_projected|]. split.
  - now rewrite erased_projected, erased.
  - now rewrite trans_local_length, erased_type.
Qed.

Local Lemma primitive_type_name_sound tag name :
  primitive_type_name declarations universes tag = Some name ->
  exists cb, primitive_constant Σ tag = Some name /\
    declared_constant Σ name cb /\ primitive_invariants tag cb.
Proof.
  unfold primitive_type_name.
  assert (registration : primitive_registration universes tag = primitive_constant Σ tag).
  { destruct tag; reflexivity. }
  rewrite registration. destruct (primitive_constant Σ tag) as [c|] eqn:registered;
    [|discriminate].
  destruct (template_lookup declarations c) as [[raw|]|] eqn:found;
    [|discriminate|discriminate].
  intro selected. injection selected as <-.
  destruct (snd (template_constants_of_translation wfΣ translated) _ _ found)
    as [cb [declared _]].
  exists cb. split; [reflexivity|]. split; [exact declared|].
  exact (proj1 (retroknowledge_wellformed _ _ _ registered declared)).
Qed.

Local Lemma infer_scalar_sound Γ (wfΓ : wf_local Σ Γ) (p : prim_val term)
    (scalar : match prim_val_tag p with primArray => False | _ => True end) :
  positive_inference Γ (trans (tPrim p)) (infer_scalar declarations universes (prim_val_tag p)).
Proof.
  intros result observed.
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed.
  destruct (primitive_type_name declarations universes (prim_val_tag p))
    as [name|] eqn:selected; [|discriminate].
  cbn [option_map] in observed. injection observed as <-.
  destruct (primitive_type_name_sound _ _ selected) as [cb [registered [declared inv]]].
  assert (hypotheses : primitive_typing_hyps typing Σ Γ p).
  { destruct p as [tag value]. destruct value; cbn in scalar; [constructor|constructor|constructor|contradiction]. }
  apply sq. exists (tPrim p), (prim_type p name).
  split; [exact (type_Prim _ _ p _ _ wfΓ registered declared inv hypotheses)|].
  split; [reflexivity|].
  destruct p as [tag value]; destruct value; cbn in scalar; [reflexivity|reflexivity|reflexivity|contradiction].
Qed.

Local Lemma check_elements_sound Γ A s (sorted : Σ ⨾ Γ ⊢ A : tSort s) raw elements :
  Forall2 (positive_inference Γ) raw elements ->
  check_elements declarations universes unfolds (encoded_context Γ) (quoted Γ A) elements ↦ Some tt ->
  ∥ { values : list term & All_Forall.All (fun value => Σ ⨾ Γ ⊢ value : A) values ×
      (map trans values = raw) } ∥.
Proof.
  intros aligned. induction aligned as [|x input xs rest source aligned IH]; intro checked.
  - apply sq. exists []; split; constructor.
  - cbn [check_elements] in checked.
    destruct (bind_some_observation _ _ _ checked) as [[] [first_checked rest_checked]].
    destruct (check_sound _ _ _ _ _ source sorted first_checked) as [[a [typed erased]]].
    destruct (IH rest_checked) as [[args [typed_args erased_args]]].
    apply sq. exists (a :: args). split; [now constructor|].
    cbn [map]. now rewrite erased, erased_args.
Qed.

Local Lemma infer_array_sound valid_sort
    (valid_sort_spec : forall s, valid_sort s = true -> wf_sort Σ s)
    Γ (wfΓ : wf_local Σ Γ) u rawA rawd rawxs type_of default values :
  positive_inference Γ rawA type_of ->
  positive_inference Γ rawd default ->
  Forall2 (positive_inference Γ) rawxs values ->
  positive_inference Γ (Ast.tArray u rawxs rawd rawA)
    (infer_array declarations universes unfolds valid_sort (encoded_context Γ) u
      (K.read (length (trans_local Γ)) rawA) type_of default values).
Proof.
  intros type_sound default_sound values_sound result observed.
  unfold infer_array in observed.
  destruct (primitive_type_name declarations universes primArray) as [name|] eqn:selected;
    [|apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed; discriminate].
  destruct (valid_sort (sType u)) eqn:valid;
    [|apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed; discriminate].
  pose proof (wfu := valid_sort_spec _ valid).
  destruct (primitive_type_name_sound _ _ selected) as [cb [registered [declared inv]]].
  destruct (bind_some_observation _ _ _ observed) as [[] [type_checked next]].
  destruct (check_sound Γ rawA type_of (tSort (sType u)) _
    type_sound (type_Sort _ _ _ wfΓ wfu) type_checked) as [[A [typedA erasedA]]].
  rewrite <- erasedA in next.
  destruct (bind_some_observation _ _ _ next) as [[] [default_checked rest]].
  destruct (check_sound _ _ _ _ _ default_sound typedA default_checked) as [[d [typedd eras_d]]].
  destruct (bind_some_observation _ _ _ rest) as [[] [values_checked returned]].
  destruct (check_elements_sound _ _ _ typedA _ _ values_sound values_checked)
    as [[xs [typedxs erasedxs]]].
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned. injection returned as <-.
  set (a := {| array_universe := u; array_type := A; array_default := d; array_value := xs |}).
  apply sq. exists (tPrim (prim_array a)), (prim_type (prim_array a) name).
  split.
  - apply (type_Prim _ _ (prim_array a) _ _ wfΓ registered declared inv).
    exact (prim_array_hyps _ _ _ a wfu typedA typedd typedxs).
  - split.
    + change (Ast.tArray u (map trans xs) (trans d) (trans A) = Ast.tArray u rawxs rawd rawA).
      now rewrite erasedA, eras_d, erasedxs.
    + reflexivity.
Qed.

Local Definition checked_argument Γ raw input :=
  let '(encoded, inferred) := input in
  encoded = K.read (length (trans_local Γ)) raw /\ positive_inference Γ raw inferred.

Local Lemma check_telescope_sound Γ Δ subs raw inputs
    (wfΔ : wf_local Σ (Γ ,,, List.rev (subst_telescope subs 0 Δ))) :
  Forall2 (checked_argument Γ) raw inputs ->
  check_telescope declarations universes unfolds (encoded_context Γ)
    (trans_local Δ) (map (fun t => quoted Γ t) subs) inputs ↦ Some tt ->
  ∥ { args : list term & ctx_inst (typing Σ) Γ args (subst_telescope subs 0 Δ) ×
      (map trans args = raw) } ∥.
Proof.
  induction Δ as [|[na [b|] A sd] rest IH] in subs, raw, inputs, wfΔ |- *;
    intros aligned checked.
  - destruct aligned.
    + apply sq. exists []. split; [constructor|reflexivity].
    + apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in checked. discriminate.
  - rewrite subst_telescope_cons in wfΔ. cbn [map_decl] in wfΔ.
    pose proof (wfRest := telescope_definition_context wfΣ wfΔ).
    change (wf_local Σ (Γ ,,, List.rev
      (subst_telescope [subst0 subs b] 0 (subst_telescope subs (1 + 0) rest)))) in wfRest.
    rewrite <- subst_app_telescope in wfRest.
    cbn [trans_local map trans_decl check_telescope TemplateBasicAst.decl_body option_map decl_body] in checked.
    rewrite K.read_context_length in checked.
    rewrite <- (map_map trans (K.read (length (trans_local Γ))) subs) in checked.
    rewrite (length_map (K.read (length (trans_local Γ))) (map trans subs)) in checked.
    change (check_telescope declarations universes unfolds (encoded_context Γ)
      (trans_local rest)
      (H.instantiate (map (K.read (length (trans_local Γ))) (map trans subs))
        (K.read_at (length (trans_local Γ)) (length (map trans subs)) (trans b))
        :: map (K.read (length (trans_local Γ))) (map trans subs)) inputs ↦ Some tt) in checked.
    rewrite H.instantiate_read, <- trans_subst, map_map in checked.
    destruct (IH (subst0 subs b :: subs) _ _ wfRest aligned checked)
      as [[args [typed erased]]].
    apply sq. exists args. split; [|exact erased].
    rewrite subst_telescope_cons. constructor. now rewrite <- subst_app_telescope.
  - rewrite subst_telescope_cons in wfΔ. cbn [map_decl] in wfΔ.
    destruct aligned as [|x [a inferred] xs args [read_arg source] aligned].
    { apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in checked. discriminate. }
    cbn [fst snd] in read_arg, source.
    cbn [trans_local map trans_decl check_telescope TemplateBasicAst.decl_body
      TemplateBasicAst.decl_type option_map decl_type decl_body] in checked.
    rewrite K.read_context_length in checked.
    rewrite <- (map_map trans (K.read (length (trans_local Γ))) subs) in checked.
    rewrite (length_map (K.read (length (trans_local Γ))) (map trans subs)) in checked.
    change (bind_some (check declarations universes unfolds (encoded_context Γ) inferred
      (H.instantiate (map (K.read (length (trans_local Γ))) (map trans subs))
        (K.read_at (length (trans_local Γ)) (length (map trans subs)) (trans A)))) (fun _ => check_telescope declarations universes unfolds (encoded_context Γ) (trans_local rest) (a :: map (K.read (length (trans_local Γ))) (map trans subs)) args) ↦ Some tt) in checked.
    rewrite H.instantiate_read, <- trans_subst, map_map in checked.
    pose proof (sorted := unlift_TypUniv (All_local_env_tip (telescope_head wfΔ)).2).
    destruct (bind_some_observation _ _ _ checked) as [[] [value_checked continued]].
    destruct (check_sound _ _ _ _ _ source sorted value_checked) as [[arg [typed erased]]].
    pose proof (wfRest := telescope_argument_context wfΣ wfΔ typed).
    change (wf_local Σ (Γ ,,, List.rev
      (subst_telescope [arg] 0 (subst_telescope subs (1 + 0) rest)))) in wfRest.
    rewrite <- subst_app_telescope in wfRest.
    rewrite read_arg, <- erased in continued.
    destruct (IH (arg :: subs) _ _ wfRest aligned continued) as [[tail [tail_typed tail_erased]]].
    apply sq. exists (arg :: tail). split.
    + rewrite subst_telescope_cons. constructor; [exact typed|now rewrite <- subst_app_telescope].
    + cbn [map]. now rewrite erased, tail_erased.
Qed.

Local Lemma constructor_type_read size ind inst md cd telescope args :
  constructor_type size ind inst md cd telescope (map (K.read size) args) =
  K.read size (direct_constructor_result ind inst md cd (List.rev telescope) args).
Proof.
  unfold direct_constructor_result.
  set (restored := fun raw => template_expand_lets (List.rev telescope)
    (TemplateSyntaxSharing.shared_subst (template_inductive_subst ind inst md)
      (length md.(Ast.Env.ind_params) + length cd.(Ast.Env.cstr_args))
      (subst_instance inst raw))).
  set (indices := map (fun raw => Ast.subst0 (List.rev args) (restored raw))
    cd.(Ast.Env.cstr_indices)).
  change (constructor_type size ind inst md cd telescope (map (K.read size) args) =
    K.encode (K.map_free (K.name_index size) 0
      (Ast.mkApps (Ast.tInd ind inst)
        (firstn (template_assumptions md.(Ast.Env.ind_params)) args ++ indices)))).
  rewrite H.map_free_mkApps.
  unfold constructor_type.
  rewrite firstn_map, <- map_rev.
  rewrite (length_map (K.read size) (List.rev args)).
  assert (computed : forall raw, H.instantiate (map (K.read size) (List.rev args))
    (K.read_at size (length (List.rev args)) (restored raw)) =
    K.read size (Ast.subst0 (List.rev args) (restored raw))).
  { intro raw. apply H.instantiate_read. }
  change (K.encode (Ast.mkApps (Ast.tInd ind inst)
    (map K.syntax (map (K.read size) (firstn (template_assumptions md.(Ast.Env.ind_params)) args) ++
      map (fun raw => H.instantiate (map (K.read size) (List.rev args))
        (K.read_at size (length (List.rev args)) (restored raw))) cd.(Ast.Env.cstr_indices)))) =
    K.encode (Ast.mkApps (Ast.tInd ind inst)
      (map (K.map_free (K.name_index size) 0)
        (firstn (template_assumptions md.(Ast.Env.ind_params)) args ++ indices)))).
  f_equal. f_equal.
  rewrite (map_ext _ _ computed).
  rewrite <- (map_map (fun raw => Ast.subst0 (List.rev args) (restored raw)) (K.read size)).
  fold indices. rewrite <- map_app, map_map. reflexivity.
Qed.

Local Lemma infer_inductive_sound valid_instance
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true -> consistent_instance_ext Σ univs inst)
    Γ ind inst raw inputs :
  wf_local Σ Γ ->
  Forall2 (checked_argument Γ) raw inputs ->
  positive_inference Γ (Ast.mkApps (Ast.tInd ind inst) raw)
    (infer_inductive declarations universes unfolds valid_instance (encoded_context Γ) ind inst inputs).
Proof.
  intros wfΓ aligned result observed.
  unfold infer_inductive in observed.
  destruct (template_inductive declarations ind) as [[md id]|] eqn:found;
    [|apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed; discriminate].
  destruct (valid_instance md.(Ast.Env.ind_universes) inst) eqn:valid;
    [|apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed; discriminate].
  destruct (direct_inductive_lookup (completed_direct_environment_contract wfΣ declarations translated)
    _ _ _ found) as [M [I [[declared block] body]]].
  rewrite (direct_translated_universes _ _ _ block) in valid.
  apply valid_instance_spec in valid.
  pose proof (boundary := fst (conv_boundary_ind_telescope (wfΣ := wfΣ) wfΓ declared valid)).
  assert (wfΔ : wf_local Σ (Γ ,,, List.rev (subst_telescope [] 0 (List.rev (ind_telescope M I inst))))).
  { now rewrite subst_telescope_empty, List.rev_involutive. }
  destruct (bind_some_observation _ _ _ observed) as [[] [checked returned]].
  rewrite (template_inductive_telescope_trans _ _ _ _ _ _ block body) in checked.
  destruct (check_telescope_sound Γ _ [] _ _ wfΔ aligned checked) as [[args [typed erased]]].
  rewrite subst_telescope_empty in typed.
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned. injection returned as <-.
  apply sq. exists (tInd ind inst args), (tSort (subst_instance_sort inst I.(ind_sort))).
  split; [eapply type_Ind; eassumption|]. split.
  - cbn [trans]. now rewrite erased.
  - rewrite (template_translated_sort _ _ _ _ _ _ body). reflexivity.
  (*
    destruct (map_option_out _) eqn:indices; [|discriminate].
    injection body as <-. reflexivity. *)
Qed.

Local Lemma checked_arguments_read Γ raw inputs :
  Forall2 (checked_argument Γ) raw inputs ->
  map fst inputs = map (K.read (length (trans_local Γ))) raw.
Proof.
  intros aligned. induction aligned as [|term [encoded inferred] raw inputs [read_input _] _ IH];
    cbn [map fst]; [reflexivity|now rewrite read_input, IH].
Qed.

Local Lemma infer_constructor_sound valid_instance
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true -> consistent_instance_ext Σ univs inst)
    Γ ind index inst raw inputs :
  wf_local Σ Γ ->
  Forall2 (checked_argument Γ) raw inputs ->
  positive_inference Γ (Ast.mkApps (Ast.tConstruct ind index inst) raw)
    (infer_constructor declarations universes unfolds valid_instance (encoded_context Γ) ind index inst inputs).
Proof.
  intros wfΓ aligned result observed.
  unfold infer_constructor in observed.
  destruct (template_constructor declarations ind index) as [[md cd]|] eqn:found;
    [|apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed; discriminate].
  destruct (valid_instance md.(Ast.Env.ind_universes) inst) eqn:valid;
    [|apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed; discriminate].
  destruct (direct_constructor_lookup (completed_direct_environment_contract wfΣ declarations translated)
    _ _ _ _ found) as [M [I [D [[declared block] body]]]].
  rewrite (direct_translated_universes _ _ _ block) in valid.
  apply valid_instance_spec in valid. subst cd.
  pose proof (boundary := conv_boundary_cstr_telescope (wfΣ := wfΣ) wfΓ declared valid).
  assert (wfΔ : wf_local Σ (Γ ,,, List.rev (subst_telescope [] 0 (List.rev (cstr_telescope ind M D inst))))).
  { now rewrite subst_telescope_empty, List.rev_involutive. }
  destruct (bind_some_observation _ _ _ observed) as [[] [checked returned]].
  pose proof (fields := template_constructor_telescope_trans ind M D md inst block valid).
  rewrite fields in checked.
  destruct (check_telescope_sound Γ _ [] _ _ wfΔ aligned checked) as [[args [typed erased]]].
  rewrite subst_telescope_empty in typed.
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned. injection returned as <-.
  apply sq. exists (tConstruct ind index inst args), (cstr_node_type ind M D inst args).
  split; [eapply type_Construct; eassumption|]. split.
  - cbn [trans]. now rewrite erased.
  - rewrite K.read_context_length, (checked_arguments_read _ _ _ aligned), constructor_type_read.
    rewrite fields, direct_telescope_trans, <- erased.
    now rewrite (direct_constructor_result_trans ind inst M md D args block valid).
Qed.

Local Lemma infer_spine_sound valid_instance
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true -> consistent_instance_ext Σ univs inst)
    Γ f a rest inputs inferred :
  wf_local Σ Γ ->
  positive_inference Γ f inferred ->
  Forall2 (checked_argument Γ) (a :: rest) inputs ->
  positive_inference Γ (Ast.tApp f (a :: rest))
    (infer_spine declarations universes unfolds valid_instance (encoded_context Γ)
      (K.syntax (K.read (length (trans_local Γ)) f)) inputs inferred).
Proof.
  intros wfΓ fun_sound args_sound.
  pose proof (ordinary := apply_arguments_sound Γ f (a :: rest) inputs inferred
    fun_sound args_sound).
  destruct f; cbn [K.read K.read_at K.syntax K.map_free_shared syntax_equal
    K.map_free K.map_free_step infer_spine] in *;
    try exact ordinary.
  - intros result observed.
    apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed. discriminate.
  - exact (infer_inductive_sound _ valid_instance_spec Γ ind u (a :: rest) inputs wfΓ args_sound).
  - exact (infer_constructor_sound _ valid_instance_spec Γ ind idx u (a :: rest) inputs wfΓ args_sound).
Qed.

Local Definition read_signatures Γ :=
  map (TemplateBasicAst.map_def (fun ty => K.syntax (K.read (length (trans_local Γ)) ty)) (fun _ => Ast.tRel 0)).

Local Lemma check_recursive_types_sound Γ defs types :
  Forall2 (fun d inferred => positive_inference Γ d.(TemplateBasicAst.dtype) inferred) defs types ->
  check_recursive_types declarations universes unfolds (encoded_context Γ)
    (read_signatures Γ defs) types ↦ Some tt ->
  ∥ { ds : mfixpoint & All_Forall.All2 direct_recursive_signature defs ds ×
        All_Forall.All (on_def_type (lift_typing1 (typing Σ)) Γ) ds } ∥.
Proof.
  intro aligned. induction aligned as [|d inferred ds rest typed aligned IH]; intro checked.
  - apply sq. exists []; split; constructor.
  - cbn [read_signatures map check_recursive_types] in checked.
    destruct (bind_some_observation _ _ _ checked) as [s [sorted continued]].
    destruct (infer_sort_sound _ _ _ _ typed sorted) as [[A [typedA erased]]].
    change ((if ReflectEq.eqb (relevance_of_sort s) d.(TemplateBasicAst.dname).(binder_relevance)
      then check_recursive_types declarations universes unfolds
        (encoded_context Γ) (read_signatures Γ ds) rest else p_ret None) ↦ Some tt) in continued.
    destruct (ReflectEq.eqb (relevance_of_sort s) d.(TemplateBasicAst.dname).(binder_relevance))
      eqn:relevance; [|apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in continued; discriminate].
    apply ReflectEq.eqb_eq in relevance.
    destruct (IH continued) as [[out [aligned_out types]]].
    apply sq. exists ({| dname := d.(TemplateBasicAst.dname); dtype := A; dsort := s;
      dbody := tRel 0; rarg := d.(TemplateBasicAst.rarg) |} :: out).
    split; constructor; try assumption.
    + split; [reflexivity|]. split; [symmetry; exact erased|reflexivity].
    + exact (recovered_assumption typedA relevance).
Qed.

Local Lemma check_recursive_bodies_sound Γ Ξ defs signatures bodies
    (wfΞ : wf_local Σ (Γ ,,, Ξ))
    (same : All_Forall.All2 direct_recursive_signature defs signatures)
    (types : All_Forall.All (on_def_type (lift_typing1 (typing Σ)) Γ) signatures)
    (correct : Forall2 (fun d body => positive_inference (Γ ,,, Ξ)
      d.(TemplateBasicAst.dbody) body) defs bodies) :
  check_recursive_bodies declarations universes unfolds
    (encoded_context (Γ ,,, Ξ)) (length Γ) (length Ξ)
    (read_signatures Γ defs) bodies ↦ Some tt ->
  ∥ { out : mfixpoint &
      (map template_erased_definition out = defs) ×
      (All_Forall.All2 recursive_signature signatures out ×
       (All_Forall.All (on_def_type (lift_typing1 (typing Σ)) Γ) out ×
        All_Forall.All (on_def_body (lift_typing1 (typing Σ)) Ξ Γ) out)) } ∥.
Proof.
  revert signatures types same.
  induction correct as [|raw inferred defs bodies source correct IH];
    intros signatures types same checked.
  - destruct signatures; [|inversion same].
    apply sq. exists []. split; [reflexivity|]. split; [constructor|]. split; constructor.
  - inversion same as [|? declared ? rest signature same_rest]; subst.
    inversion types as [|? ? declared_type rest_types]; subst.
    destruct signature as [names [erased argument]].
    cbn [read_signatures map check_recursive_bodies] in checked.
    destruct (bind_some_observation _ _ _ checked) as [[] [head_checked tail_checked]].
    pose proof (sorted := recursive_lifted_type wfΣ wfΞ declared_type).
    assert (expected :
      K.weaken (length Γ) (length Ξ)
        (K.read (length (trans_local Γ)) raw.(TemplateBasicAst.dtype)) =
      quoted (Γ ,,, Ξ) (lift0 (length Ξ) declared.(dtype))).
    { rewrite erased, !trans_local_length, K.weaken_read_encoded, trans_lift.
      unfold app_context. now rewrite length_app. }
    change (check declarations universes unfolds (encoded_context (Γ ,,, Ξ)) inferred
      (K.weaken (length Γ) (length Ξ)
        (K.read (length (trans_local Γ)) raw.(TemplateBasicAst.dtype))) ↦ Some tt) in head_checked.
    rewrite expected in head_checked.
    destruct (check_sound _ _ _ _ _ source sorted head_checked) as [[b [typed erased_body]]].
    destruct (IH _ rest_types same_rest tail_checked)
      as [[out [erased_out [out_signatures [out_types out_bodies]]]]].
    apply sq. exists ({| dname := declared.(dname); dtype := declared.(dtype);
      dsort := declared.(dsort); dbody := b; rarg := declared.(rarg) |} :: out).
    split.
    + cbn [map]. rewrite erased_out.
      f_equal. unfold template_erased_definition. destruct raw; cbn in *.
      now rewrite <- names, <- erased, <- argument, erased_body.
    + split; [constructor; [repeat split; reflexivity|exact out_signatures]|].
      split; constructor; try assumption.
      exact (recovered_body sorted (recursive_declaration_relevance declared_type) typed).
Qed.

Local Lemma infer_recursive_sound
    Γ (wfΓ : wf_local Σ Γ) (is_cofix : bool) raw index types
    (bodies : K.context -> list (partial (option K.term))) :
  Forall2 (fun d inferred => positive_inference Γ d.(TemplateBasicAst.dtype) inferred) raw types ->
  (forall Ξ, wf_local Σ (Γ ,,, Ξ) -> length Ξ = length raw ->
    Forall2 (fun d inferred => positive_inference (Γ ,,, Ξ) d.(TemplateBasicAst.dbody) inferred)
      raw (bodies (encoded_context (Γ ,,, Ξ)))) ->
  positive_inference Γ (if is_cofix then Ast.tCoFix raw index else Ast.tFix raw index)
    (infer_recursive declarations universes unfolds guard (encoded_context Γ) is_cofix
      (read_signatures Γ raw) raw index types
      (bodies (K.recursive_context (encoded_context Γ) (read_signatures Γ raw)))).
Proof.
  intros typed_signatures typed_bodies result observed.
  unfold infer_recursive in observed.
  destruct (bind_some_observation _ _ _ observed) as [[] [sorted continued]].
  destruct (check_recursive_types_sound _ _ _ typed_signatures sorted) as [[defs [same def_types]]].
  pose proof (wfΞ := recursive_context_certificate wfΣ Γ defs def_types wfΓ).
  assert (rec_context : K.recursive_context (encoded_context Γ) (read_signatures Γ raw) =
    encoded_context (Γ ,,, fix_context defs)).
  { unfold read_signatures, encoded_context.
    rewrite K.recursive_context_read, (direct_recursive_context _ _ same).
    unfold trans_local, app_context. now rewrite map_app. }
  assert (len : length raw = length (fix_context defs)).
  { unfold fix_context. rewrite length_rev, MRList.mapi_length.
    now apply All_Forall.All2_length in same. }
  rewrite rec_context, K.read_context_length, trans_local_length in continued.
  unfold read_signatures at 1 in continued. rewrite length_map, len in continued.
  destruct (bind_some_observation _ _ _ continued) as [[] [checked returned]].
  destruct (check_recursive_bodies_sound _ _ _ _ _ wfΞ same def_types
    (typed_bodies _ wfΞ (eq_sym len)) checked) as [[out [erased [out_sig [out_types out_bodies]]]]].
  assert (body_types : All_Forall.All (on_def_body (lift_typing1 (typing Σ)) (fix_context out) Γ) out).
  { now rewrite <- (recursive_signature_context _ _ out_sig). }
  unfold finish_recursive in returned.
  rewrite K.close_read_context in returned.
  destruct (guard is_cofix (trans_local Γ) raw) eqn:accepted;
    [|apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned; discriminate].
  rewrite <- erased in accepted, returned.
  pose proof (valid := sound_guard is_cofix Γ out wfΓ out_types body_types accepted).
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned.
  unfold read_signatures in returned. rewrite !nth_error_map in returned.
  destruct (nth_error out index) as [d|] eqn:selected; [|discriminate].
  cbn in returned. injection returned as <-.
  rewrite <- erased. destruct is_cofix; cbn in valid;
    [destruct valid as [guarded wellformed]|destruct valid as [guarded [wellformed [obligations]]]];
    apply sq.
  - exists (tCoFix out index), d.(dtype). split; [eapply type_CoFix; eassumption|].
    split; reflexivity.
  - exists (tFix out index), d.(dtype). split; [eapply type_Fix; eassumption|].
    split; reflexivity.
Qed.


Local Lemma opened_recursive_read Γ size depth defs :
  depth + size = length (trans_local Γ) ->
  open_signatures size depth
    (map (TemplateBasicAst.map_def
      (K.map_free (K.name_index size) depth)
      (K.map_free (K.name_index size) (length defs + depth))) defs) =
  map (TemplateBasicAst.map_def
    (fun A => K.syntax (K.read (length (trans_local Γ)) A))
    (fun _ => Ast.tRel 0)) defs.
Proof.
  intros lengths. unfold open_signatures. rewrite map_map.
  apply map_ext. intros [na A b index]; cbn [TemplateBasicAst.map_def].
  change (TemplateBasicAst.mkdef Ast.term na
    (K.syntax (K.open_binders size depth (K.read_at size depth A))) (Ast.tRel 0) index =
    TemplateBasicAst.mkdef Ast.term na (K.syntax (K.read (length (trans_local Γ)) A))
      (Ast.tRel 0) index).
  now rewrite K.open_binders_read, lengths.
Qed.

Local Lemma guard_definitions_read size depth defs :
  guard_definitions size depth
    (map (TemplateBasicAst.map_def
      (K.map_free (K.name_index size) depth)
      (K.map_free (K.name_index size) (length defs + depth))) defs) = defs.
Proof.
  unfold guard_definitions. rewrite length_map, map_map.
  transitivity (map id defs); [|apply map_id].
  apply map_ext. intros [na A b index]; cbn [TemplateBasicAst.map_def id].
  change (TemplateBasicAst.mkdef Ast.term na
    (K.close_at size depth (K.read_at size depth A))
    (K.close_at size (length defs + depth) (K.read_at size (length defs + depth) b)) index =
    TemplateBasicAst.mkdef Ast.term na A b index).
  now rewrite !K.close_read_at.
Qed.


Theorem infer_at_sound valid_sort valid_instance
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true -> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true -> wf_sort Σ s) :
  forall raw Γ size depth,
  depth + size = length (trans_local Γ) ->
  wf_local Σ Γ ->
  positive_inference Γ raw (infer_at declarations universes unfolds valid_sort valid_instance guard size depth
    (K.syntax (K.read_at size depth raw)) (encoded_context Γ)).
Proof.
  fix IH 1. intros raw Γ size depth lengths wfΓ.
  destruct raw as [i|name|key args|s|t kind A|na A B|na A b|na b A t|f args
    |kn u|ind u|ind n u|ci p c branches|p c|defs n|defs n|w|x|str|u values default A|ind n];
    try solve [apply infer_at_relative_sound; assumption];
    cbn [K.read_at K.syntax K.map_free_shared syntax_equal K.map_free K.map_free_step infer_at];
    try solve [intros result returned;
      apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned; discriminate].
  - intros result returned. destruct (valid_sort s) eqn:valid;
      apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned; [|discriminate].
    injection returned as <-.
    apply sq. exists (tSort s), (tSort (Sort.super s)).
    split; [apply type_Sort; [exact wfΓ|now apply valid_sort_spec]|].
    split; reflexivity.
  - apply infer_product_sound.
    + now apply IH.
    + intros sa X sb sorted erasure relevance body.
      change (infer_sort declarations universes unfolds
        (extend (encoded_context Γ) na None (K.open_binders size depth (K.read_at size depth A)))
        (infer_at declarations universes unfolds valid_sort valid_instance guard size (S depth)
          (K.syntax (K.read_at size (S depth) B))
          (extend (encoded_context Γ) na None (K.open_binders size depth (K.read_at size depth A))))
        ↦ Some sb) in body.
      rewrite <- erasure, opened_assumption with (s := sa) in body by exact lengths.
      eapply infer_sort_sound; [|exact body].
      apply IH.
      * now cbn [Nat.add trans_local map length]; rewrite lengths.
      * apply All_local_env_snoc; [exact wfΓ|].
        exact (tt, (sa; (sorted, box (conj eq_refl relevance)))).
  - change (positive_inference Γ (Ast.tLambda na A b)
      (infer_lambda declarations universes unfolds (encoded_context Γ) na
        (K.open_binders size depth (K.read_at size depth A))
        (infer_at declarations universes unfolds valid_sort valid_instance guard size depth
          (K.syntax (K.read_at size depth A)) (encoded_context Γ))
        (fun _ => infer_at declarations universes unfolds valid_sort valid_instance guard size (S depth)
          (K.syntax (K.read_at size (S depth) b))
          (extend (encoded_context Γ) na None (K.open_binders size depth (K.read_at size depth A)))))).
    rewrite (K.open_binders_read size depth A), lengths.
    apply infer_lambda_sound; [now apply IH|].
    intros sa X sorted erasure relevance.
    rewrite <- erasure.
    change (positive_inference (vass na sa X :: Γ) b
      (infer_at declarations universes unfolds valid_sort valid_instance guard size (S depth)
        (K.syntax (K.read_at size (S depth) b)) (encoded_context (vass na sa X :: Γ)))).
    apply IH.
    + now cbn [Nat.add trans_local map length]; rewrite lengths.
    + apply All_local_env_snoc; [exact wfΓ|].
      exact (tt, (sa; (sorted, box (conj eq_refl relevance)))).
  - change (positive_inference Γ (Ast.tLetIn na b A t)
      (infer_let declarations universes unfolds (encoded_context Γ) na
        (K.open_binders size depth (K.read_at size depth A))
        (K.open_binders size depth (K.read_at size depth b))
        (infer_at declarations universes unfolds valid_sort valid_instance guard size depth
          (K.syntax (K.read_at size depth A)) (encoded_context Γ))
        (infer_at declarations universes unfolds valid_sort valid_instance guard size depth
          (K.syntax (K.read_at size depth b)) (encoded_context Γ))
        (fun _ => infer_at declarations universes unfolds valid_sort valid_instance guard size (S depth)
          (K.syntax (K.read_at size (S depth) t))
          (extend (encoded_context Γ) na
            (Some (K.open_binders size depth (K.read_at size depth b)))
            (K.open_binders size depth (K.read_at size depth A)))))).
    rewrite (K.open_binders_read size depth A), (K.open_binders_read size depth b), lengths.
    apply infer_let_sound; [now apply IH|now apply IH|].
    intros sa X v sorted erasure typed erased relevance.
    rewrite <- erasure, <- erased.
    change (positive_inference (vdef na sa v X :: Γ) t
      (infer_at declarations universes unfolds valid_sort valid_instance guard size (S depth)
        (K.syntax (K.read_at size (S depth) t)) (encoded_context (vdef na sa v X :: Γ)))).
    apply IH.
    + now cbn [Nat.add trans_local map length]; rewrite lengths.
    + apply All_local_env_snoc; [exact wfΓ|].
      exact (typed, (sa; (sorted, box (conj eq_refl relevance)))).
  - destruct args as [|arg args].
    + intros result returned. apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned.
      discriminate.
    + cbn [map]. rewrite map_map.
      change (positive_inference Γ (Ast.tApp f (arg :: args))
        (infer_spine declarations universes unfolds valid_instance (encoded_context Γ)
          (K.syntax (K.read_at size depth f))
          (map (fun a => (K.open_binders size depth (K.read_at size depth a),
            infer_at declarations universes unfolds valid_sort valid_instance guard size depth
              (K.syntax (K.read_at size depth a)) (encoded_context Γ))) (arg :: args))
          (infer_at declarations universes unfolds valid_sort valid_instance guard size depth
            (K.syntax (K.read_at size depth f)) (encoded_context Γ)))).
      assert (dispatch : forall inputs inferred,
        infer_spine declarations universes unfolds valid_instance (encoded_context Γ)
          (K.syntax (K.read_at size depth f)) inputs inferred =
        infer_spine declarations universes unfolds valid_instance (encoded_context Γ)
          (K.syntax (K.read (length (trans_local Γ)) f)) inputs inferred).
      { intros inputs inferred. destruct f; reflexivity. }
      rewrite dispatch. eapply infer_spine_sound; [exact valid_instance_spec|exact wfΓ|now apply IH|].
      induction (arg :: args) as [|a rest recursion]; cbn [map].
      * constructor.
      * constructor; [|exact recursion].
        split; [now rewrite K.open_binders_read, lengths|now apply IH].
  - now apply infer_constant_sound.
  - apply (infer_inductive_sound _ valid_instance_spec Γ ind u [] [] wfΓ). constructor.
  - apply (infer_constructor_sound _ valid_instance_spec Γ ind n u [] [] wfΓ). constructor.
  - change (positive_inference Γ (Ast.tProj p c)
      (infer_projection declarations universes unfolds (encoded_context Γ) p
        (K.open_binders size depth (K.read_at size depth c))
        (infer_at declarations universes unfolds valid_sort valid_instance guard size depth
          (K.syntax (K.read_at size depth c)) (encoded_context Γ)))).
    rewrite K.open_binders_read, lengths.
    apply infer_projection_sound. now apply IH.
  - cbn [K.map_free K.map_free_step] in *.
    rewrite (opened_recursive_read Γ size depth defs lengths), guard_definitions_read, !map_map, length_map.
    change (positive_inference Γ (if false then Ast.tCoFix defs n else Ast.tFix defs n)
      (infer_recursive declarations universes unfolds guard (encoded_context Γ) false
        (read_signatures Γ defs) defs n
        (map (fun d => infer_at declarations universes unfolds valid_sort valid_instance guard size depth
          (K.syntax (K.read_at size depth d.(TemplateBasicAst.dtype))) (encoded_context Γ)) defs)
        ((fun locals => map (fun d =>
          infer_at declarations universes unfolds valid_sort valid_instance guard size (length defs + depth)
            (K.syntax (K.read_at size (length defs + depth) d.(TemplateBasicAst.dbody))) locals)
          defs) (K.recursive_context (encoded_context Γ) (read_signatures Γ defs))))).
    apply (infer_recursive_sound Γ wfΓ false).
    + induction defs as [|d rest IHrest]; cbn [map]; constructor; [now apply IH|exact IHrest].
    + intros Ξ wfΞ align.
      remember (length defs) as block_size in *.
      assert (inner_lengths : block_size + depth + size = length (trans_local (Γ ,,, Ξ))).
      { rewrite !trans_local_length in lengths |- *.
         unfold app_context. rewrite length_app. lia. }
      clear align Heqblock_size.
      induction defs as [|d rest IHrest]; cbn [map]; constructor.
      * apply IH; [exact inner_lengths|exact wfΞ].
      * exact IHrest.
  - cbn [K.map_free K.map_free_step] in *.
    rewrite (opened_recursive_read Γ size depth defs lengths), guard_definitions_read, !map_map, length_map.
    change (positive_inference Γ (if true then Ast.tCoFix defs n else Ast.tFix defs n)
      (infer_recursive declarations universes unfolds guard (encoded_context Γ) true
        (read_signatures Γ defs) defs n
        (map (fun d => infer_at declarations universes unfolds valid_sort valid_instance guard size depth
          (K.syntax (K.read_at size depth d.(TemplateBasicAst.dtype))) (encoded_context Γ)) defs)
        ((fun locals => map (fun d =>
          infer_at declarations universes unfolds valid_sort valid_instance guard size (length defs + depth)
            (K.syntax (K.read_at size (length defs + depth) d.(TemplateBasicAst.dbody))) locals)
          defs) (K.recursive_context (encoded_context Γ) (read_signatures Γ defs))))).
    apply (infer_recursive_sound Γ wfΓ true).
    + induction defs as [|d rest IHrest]; cbn [map]; constructor; [now apply IH|exact IHrest].
    + intros Ξ wfΞ align.
      remember (length defs) as block_size in *.
      assert (inner_lengths : block_size + depth + size = length (trans_local (Γ ,,, Ξ))).
      { rewrite !trans_local_length in lengths |- *.
         unfold app_context. rewrite length_app. lia. }
      clear align Heqblock_size.
      induction defs as [|d rest IHrest]; cbn [map]; constructor.
      * apply IH; [exact inner_lengths|exact wfΞ].
      * exact IHrest.
  - exact (infer_scalar_sound Γ wfΓ (prim_int w) I).
  - exact (infer_scalar_sound Γ wfΓ (prim_float x) I).
  - exact (infer_scalar_sound Γ wfΓ (prim_string str) I).
  - cbn [K.map_free K.map_free_step] in *.
    rewrite map_map.
    change (positive_inference Γ (Ast.tArray u values default A)
      (infer_array declarations universes unfolds valid_sort (encoded_context Γ) u
        (K.open_binders size depth (K.read_at size depth A))
        (infer_at declarations universes unfolds valid_sort valid_instance guard size depth
          (K.syntax (K.read_at size depth A)) (encoded_context Γ))
        (infer_at declarations universes unfolds valid_sort valid_instance guard size depth
          (K.syntax (K.read_at size depth default)) (encoded_context Γ))
        (map (fun value => infer_at declarations universes unfolds valid_sort valid_instance guard
          size depth (K.syntax (K.read_at size depth value)) (encoded_context Γ)) values))).
    rewrite K.open_binders_read, lengths.
    apply infer_array_sound; try assumption; try now apply IH.
    induction values as [|value rest rest_IH]; constructor; [now apply IH|exact rest_IH].
  - now apply infer_nat_sound.
Qed.

Theorem infer_sound valid_sort valid_instance
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true -> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true -> wf_sort Σ s) Γ raw :
  wf_local Σ Γ ->
  positive_inference Γ raw
    (infer declarations universes unfolds valid_sort valid_instance guard (encoded_context Γ)
      (K.read (length (trans_local Γ)) raw)).
Proof.
  unfold infer. rewrite K.read_context_length.
  now apply infer_at_sound.
Qed.

Corollary sort_term_sound valid_sort valid_instance
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true -> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true -> wf_sort Σ s) Γ raw s :
  wf_local Σ Γ ->
  sort_term declarations universes unfolds valid_sort valid_instance guard (encoded_context Γ)
    (K.read (length (trans_local Γ)) raw) ↦ Some s ->
  ∥ { t : term & (Σ ⨾ Γ ⊢ t : tSort s) × (trans t = raw) } ∥.
Proof.
  intros wfΓ observed.
  eapply infer_sort_sound; [|exact observed].
  now apply infer_sound.
Qed.

Corollary check_term_sound valid_sort valid_instance
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true -> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true -> wf_sort Σ s) Γ raw A s :
  Σ ⨾ Γ ⊢ A : tSort s ->
  check_term declarations universes unfolds valid_sort valid_instance guard (encoded_context Γ)
    (K.read (length (trans_local Γ)) raw) (quoted Γ A) ↦ Some tt ->
  ∥ { t : term & (Σ ⨾ Γ ⊢ t : A) × (trans t = raw) } ∥.
Proof.
  intros sorted observed.
  eapply check_sound; [|exact sorted|exact observed].
  apply infer_sound; [exact valid_instance_spec|exact valid_sort_spec|now eapply typing_wf_local].
Qed.

Corollary check_declaration_sound valid_sort valid_instance
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true -> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true -> wf_sort Σ s)
    Γ relevance rawA rawb s :
  wf_local Σ Γ ->
  check_declaration declarations universes unfolds valid_sort valid_instance guard
    (encoded_context Γ) relevance (K.read (length (trans_local Γ)) rawA)
    (option_map (K.read (length (trans_local Γ))) rawb) ↦ Some s ->
  ∥ { A : term & { b : option term &
      (Σ ⨾ Γ ⊢ A : tSort s) ×
      (match b with Some t => Σ ⨾ Γ ⊢ t : A | None => True end) ×
      (relevance_of_sort s = relevance) ×
      (trans A = rawA) × (option_map trans b = rawb) } } ∥.
Proof.
  intros wfΓ observed.
  unfold check_declaration in observed.
  destruct (bind_some_observation _ _ _ observed) as [sa [sorted next]].
  destruct (sort_term_sound valid_sort valid_instance valid_instance_spec valid_sort_spec
    Γ rawA sa wfΓ sorted) as [[A [typedA erasedA]]].
  destruct (ReflectEq.eqb (relevance_of_sort sa) relevance) eqn:relevant.
  2: { apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in next. discriminate. }
  apply ReflectEq.eqb_eq in relevant.
  destruct rawb as [rawb|]; cbn [option_map] in next.
  - destruct (bind_some_observation _ _ _ next) as [[] [checked returned]].
    apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned.
    injection returned as <-.
    rewrite <- erasedA in checked.
    destruct (check_term_sound valid_sort valid_instance valid_instance_spec valid_sort_spec
      Γ rawb A sa typedA checked) as [[b [typedb erasedb]]].
    apply sq. exists A, (Some b). repeat split; try assumption.
    cbn [option_map]. now rewrite erasedb.
  - apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in next.
    injection next as <-.
    apply sq. exists A, None. repeat split; assumption.
Qed.

End Soundness.

End TemplateLNKernelTyping.
