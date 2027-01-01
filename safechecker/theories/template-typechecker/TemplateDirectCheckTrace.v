From MetaRocq.SafeChecker Require Import TemplateDirectCheck .
From MetaRocq.Template Require Import TemplateSyntaxSharing.
(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC Require PCUICPrimitiveFree PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICAlphaAdmissible PCUICWfUniverses PCUICAnnotatedSpine PCUICConversionBoundary.
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst UniversesDec Universes Reflect.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICContextSelfInstantiation PCUICUnivSubstitutionConv.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts TemplateConversionFoundations TemplateConversionSimulations TemplateConversionSplitTotality TemplateAnnotationSearch TemplateDirectConversionModel TemplateConversionBackend TemplateConversionEnvironmentModel TemplateConversionAgreements TemplateBidirectional TemplateBlockReadback TemplateStaged.
From Partial Require Util Partial.
From Equations Require Equations.
From Stdlib Require ssreflect ssrbool.

From MetaRocq.TemplatePCUIC Require Import TemplateNatLiteralInference TemplateNatLiteralRule PCUICNatLiteralViewBridge.
From MetaRocq.Template Require Import TemplateNatRegistration.
From MetaRocq.PCUIC Require Import PCUICNatLiteralShape.
(** * TemplateDirectCheck *)
(** * Structural checking of Template syntax

    The core checks variables, sorts, products, lambdas, let-bindings,
    constants and application spines. All computational terms are Template
    terms. PCUIC witnesses are
    used only in propositions proving soundness and definedness.

    A successful recursive inference precedes every head exposure. Argument
    conversion compares an inferred type with an already sorted domain.
    Unsupported constructors are rejected by this fragment; this is not yet
    the replacement for the environment checker. *)
Import PCUICPrimitiveFree.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst UniversesDec Universes Reflect.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICAlphaAdmissible PCUICWfUniverses.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts TemplateConversionFoundations TemplateConversionSimulations TemplateConversionSplitTotality TemplateAnnotationSearch TemplateDirectConversionModel TemplateConversionBackend TemplateConversionEnvironmentModel.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Equations.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
From MetaRocq.SafeChecker Require TemplateConversionCumul TemplateConversionCumulSound PCUICRaiseLift.
From MetaRocq.PCUIC Require Import PCUICConversionChain.
From MetaRocq.PCUIC.Conversion Require PCUICChainCollapse PCUICRaiseJoin.
From MetaRocq.PCUIC.Syntax Require PCUICLiftSubst.
From MetaRocq.PCUIC.Typing Require PCUICWeakeningTyp.
From MetaRocq.PCUIC Require PCUICSubstitution.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Arguments existT {A P}.
Module T := Ast.
Module E := Ast.Env.
Module TB := TemplateBasicAst.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
    (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    (hComparison : DeclarativeComparisonInjectivity Σ)
    {declarations : E.global_declarations}
    `{signatures : direct_signature_backend declarations}
    `{backend : template_split_backend declarations (template_universes Σ)}
    (translated : direct_environment_contract Σ declarations signatures)
    (conversion : direct_conversion_contract Σ declarations backend).
Local Abbreviation universes := (template_universes Σ).

Definition direct_inference_with_trace_correct Γ raw (trace : term -> term -> Type)
    (inferred : partial (option T.term)) : Prop :=
  exists result, inferred ↦ result /\
    match result with
    | None => True
    | Some A => ∥ ∑ t T, ((Σ ⨾ Γ ⊢ t : T) * (trans t = raw) * (trans T = A)) * trace t T ∥
    end.

Lemma direct_inference_forget_trace Γ raw trace inferred :
  direct_inference_with_trace_correct Γ raw trace inferred ->
  direct_inference_correct (Σ := Σ) Γ raw inferred.
Proof.
  intros [[A|] [computed sound]]; eexists; split; [exact computed| |exact computed|exact I].
  destruct sound as [[t [T [evidence _]]]]. apply sq. now exists t, T.
Qed.

(** Exact output of the checker on leaves whose type comes from the
    global environment. *)
Inductive direct_leaf_origin : T.term -> term -> term -> Type :=
| direct_leaf_constant kn inst cb :
    declared_constant Σ kn cb ->
    direct_leaf_origin (T.tConst kn inst) (tConst kn inst) (subst_instance inst cb.(cst_type))
| direct_leaf_int x c : primitive_constant Σ primInt = Some c ->
    direct_leaf_origin (T.tInt x) (tPrim (primInt; primIntModel x)) (prim_type (primInt; primIntModel x) c)
| direct_leaf_float x c : primitive_constant Σ primFloat = Some c ->
    direct_leaf_origin (T.tFloat x) (tPrim (primFloat; primFloatModel x)) (prim_type (primFloat; primFloatModel x) c)
| direct_leaf_string x c : primitive_constant Σ primString = Some c ->
    direct_leaf_origin (T.tString x) (tPrim (primString; primStringModel x)) (prim_type (primString; primStringModel x) c)
| direct_leaf_nat ind value :
    direct_leaf_origin (T.tNat ind value) (tNat ind value) (tInd ind [] []).

Lemma direct_inference_trivial_trace Γ raw inferred :
  direct_inference_correct (Σ := Σ) Γ raw inferred ->
  direct_inference_with_trace_correct Γ raw (fun _ _ => unit) inferred.
Proof.
  intros [[A|] [computed sound]]; eexists; split; [exact computed| |exact computed|exact I].
  destruct sound as [[t [T evidence]]]. apply sq. exists t, T. exact (evidence, tt).
Qed.


(** The checker computes the same result while the success witness retains
    evidence indexed by the exact reconstructed term and expected type. *)
Definition direct_check_with_trace_contract Γ
    (trace : term -> term -> Type) raw (checker : T.term -> partial (option unit)) : Prop :=
  forall A s, Σ ⨾ Γ ⊢ A : tSort s ->
    exists result, checker (trans A) ↦ result /\
      match result with
      | None => True
      | Some _ => ∥ ∑ t, ((Σ ⨾ Γ ⊢ t : A) * (trans t = raw)) * trace t A ∥
      end.

Lemma direct_check_trivial_trace Γ raw checker :
  direct_check_contract (Σ := Σ) Γ raw checker ->
  direct_check_with_trace_contract Γ (fun _ _ => unit) raw checker.
Proof.
  intros correct A s sorted.
  destruct (correct A s sorted) as [[checked|] [computed sound]];
    eexists; split; [exact computed| |exact computed|exact I].
  destruct sound as [[t evidence]]. apply sq. exists t. exact (evidence, tt).
Qed.

Lemma direct_check_forget_trace Γ trace raw checker :
  direct_check_with_trace_contract Γ trace raw checker ->
  direct_check_contract (Σ := Σ) Γ raw checker.
Proof.
  intros correct A s sorted.
  destruct (correct A s sorted) as [[checked|] [computed sound]];
    eexists; split; [exact computed| |exact computed|exact I].
  destruct sound as [[t [evidence _]]]. apply sq. now exists t.
Qed.

Context (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    (valid_instance_spec : forall univs u,
      valid_instance univs u = true <-> consistent_instance_ext Σ univs u).

Lemma direct_Int_literal_with_trace_correct Γ (wfΓ : wf_local Σ Γ) x :
  direct_inference_with_trace_correct Γ (T.tInt x) (direct_leaf_origin (T.tInt x))
    (direct_scalar_literal declarations (primitive_constant Σ primInt)).
Proof.
  unfold direct_scalar_literal.
  destruct (primitive_constant Σ primInt) as [c|] eqn:hc; [|exists None; split; [apply hasdef_ret|exact I]].
  destruct (template_lookup declarations c) as [[raw|raw]|] eqn:found;
    [|exists None; split; [apply hasdef_ret|exact I]|exists None; split; [apply hasdef_ret|exact I]].
  destruct (direct_global_lookup translated c (E.ConstantDecl raw) found) as [[cd|md] [declared' erased]];
    [|cbn [trans_global_decl] in erased; destruct (trans_minductive_body c md); discriminate].
  pose proof (declared := declared_constant_from_gen (Σ := Σ) declared').
  pose proof (inv := proj1 (retro _ _ _ hc declared)).
  eexists (Some _). split; [apply hasdef_ret|]. apply sq.
  exists (tPrim (primInt; primIntModel x)), (prim_type (primInt; primIntModel x) c).
  split; [split; [split; [|reflexivity]|]|now constructor].
  - exact (type_Prim _ _ (primInt; primIntModel x) _ _ wfΓ hc declared inv ltac:(constructor)).
  - rw prim_type_equation_1. reflexivity.
Qed.

Lemma direct_Float_literal_with_trace_correct Γ (wfΓ : wf_local Σ Γ) x :
  direct_inference_with_trace_correct Γ (T.tFloat x) (direct_leaf_origin (T.tFloat x))
    (direct_scalar_literal declarations (primitive_constant Σ primFloat)).
Proof.
  unfold direct_scalar_literal.
  destruct (primitive_constant Σ primFloat) as [c|] eqn:hc; [|exists None; split; [apply hasdef_ret|exact I]].
  destruct (template_lookup declarations c) as [[raw|raw]|] eqn:found;
    [|exists None; split; [apply hasdef_ret|exact I]|exists None; split; [apply hasdef_ret|exact I]].
  destruct (direct_global_lookup translated c (E.ConstantDecl raw) found) as [[cd|md] [declared' erased]];
    [|cbn [trans_global_decl] in erased; destruct (trans_minductive_body c md); discriminate].
  pose proof (declared := declared_constant_from_gen (Σ := Σ) declared').
  pose proof (inv := proj1 (retro _ _ _ hc declared)).
  eexists (Some _). split; [apply hasdef_ret|]. apply sq.
  exists (tPrim (primFloat; primFloatModel x)), (prim_type (primFloat; primFloatModel x) c).
  split; [split; [split; [|reflexivity]|]|now constructor].
  - exact (type_Prim _ _ (primFloat; primFloatModel x) _ _ wfΓ hc declared inv ltac:(constructor)).
  - rw prim_type_equation_2. reflexivity.
Qed.

Lemma direct_String_literal_with_trace_correct Γ (wfΓ : wf_local Σ Γ) x :
  direct_inference_with_trace_correct Γ (T.tString x) (direct_leaf_origin (T.tString x))
    (direct_scalar_literal declarations (primitive_constant Σ primString)).
Proof.
  unfold direct_scalar_literal.
  destruct (primitive_constant Σ primString) as [c|] eqn:hc; [|exists None; split; [apply hasdef_ret|exact I]].
  destruct (template_lookup declarations c) as [[raw|raw]|] eqn:found;
    [|exists None; split; [apply hasdef_ret|exact I]|exists None; split; [apply hasdef_ret|exact I]].
  destruct (direct_global_lookup translated c (E.ConstantDecl raw) found) as [[cd|md] [declared' erased]];
    [|cbn [trans_global_decl] in erased; destruct (trans_minductive_body c md); discriminate].
  pose proof (declared := declared_constant_from_gen (Σ := Σ) declared').
  pose proof (inv := proj1 (retro _ _ _ hc declared)).
  eexists (Some _). split; [apply hasdef_ret|]. apply sq.
  exists (tPrim (primString; primStringModel x)), (prim_type (primString; primStringModel x) c).
  split; [split; [split; [|reflexivity]|]|now constructor].
  - exact (type_Prim _ _ (primString; primStringModel x) _ _ wfΓ hc declared inv ltac:(constructor)).
  - rw prim_type_equation_3. reflexivity.
Qed.

Lemma direct_check_all_with_trace_correct Γ A s (sorted : Σ ⨾ Γ ⊢ A : tSort s)
    (trace : T.term -> term -> term -> Type) :
  forall xs values,
    All2 (fun (x : T.term * T.term) v => direct_check_with_trace_contract Γ (trace x.1) x.2 v)
      xs values ->
  exists result, direct_check_all values (trans A) ↦ result /\
    match result with
    | None => True
    | Some _ => ∥ ∑ xs', (All (fun x => Σ ⨾ Γ ⊢ x : A) xs' * (map trans xs' = map snd xs)) *
        All2 (fun r x => trace r x A) (map fst xs) xs' ∥
    end.
Proof.
  intros xs values walk. induction walk as [|x v xs values correct _ IH].
  - exists (Some tt). split; [apply hasdef_ret|]. apply sq. exists []. split; [split|]; constructor.
  - destruct (correct A s sorted) as [[r|] [hv specv]].
    + destruct IH as [[rest|] [hrest specrest]].
      * eexists (Some _). split; [exact (direct_bind_some _ _ _ _ hv hrest)|].
        destruct specv as [[x' [[typedx erasedx] tracex]]].
        destruct specrest as [[xs' [[typedxs erasedxs] tracexs]]].
        apply sq. exists (x' :: xs'). split; [split|constructor; assumption].
        -- constructor; assumption.
        -- cbn [map]. congruence.
      * exists None. split; [exact (direct_bind_some _ _ _ _ hv hrest)|exact I].
    + exists None. split; [cbn [direct_check_all]; exact (direct_bind_none _ _ hv)|exact I].
Qed.

Definition array_node u A d xs :=
  tPrim (primArray; primArrayModel
    {| array_universe := u; array_type := A; array_default := d; array_value := xs |}).

Lemma direct_array_literal_with_trace_correct Γ (wfΓ : wf_local Σ Γ) u A d xs typeof default values
    (type_trace default_trace : term -> term -> Type)
    (value_trace : T.term -> term -> term -> Type)
    (typeC : direct_check_with_trace_contract Γ type_trace A typeof)
    (defaultC : direct_check_with_trace_contract Γ default_trace d default)
    (valuesC : All2
      (fun (x : T.term * T.term) v => direct_check_with_trace_contract Γ (value_trace x.1) x.2 v)
      xs values) :
  exists result, direct_array_literal declarations universes valid_sort u A typeof default values ↦ result /\
    match result with
    | None => True
    | Some R => ∥ ∑ A' d' xs' T',
        ((Σ ⨾ Γ ⊢ array_node u A' d' xs' : T') *
          (trans (array_node u A' d' xs') = T.tArray u (map snd xs) d A) *
          (trans T' = R)) *
        (type_trace A' (tSort (sType u)) * default_trace d' A' *
          All2 (fun r x => value_trace r x A') (map fst xs) xs') ∥
    end.
Proof.
  unfold direct_array_literal.
  change (universes.(template_retroknowledge).(MetaRocq.Common.Environment.Retroknowledge.retro_array))
    with (primitive_constant Σ primArray).
  destruct (primitive_constant Σ primArray) as [c|] eqn:hc; [|exists None; split; [apply hasdef_ret|exact I]].
  destruct (template_lookup declarations c) as [[raw|raw]|] eqn:found;
    [|exists None; split; [apply hasdef_ret|exact I]|exists None; split; [apply hasdef_ret|exact I]].
  destruct (direct_global_lookup translated c (E.ConstantDecl raw) found) as [[cd|md] [declared' erased]];
    [|cbn [trans_global_decl] in erased; destruct (trans_minductive_body c md); discriminate].
  pose proof (declared := declared_constant_from_gen (Σ := Σ) declared').
  pose proof (inv := proj1 (retro _ _ _ hc declared)).
  destruct (valid_sort (sType u)) eqn:valid; [|exists None; split; [apply hasdef_ret|exact I]].
  pose proof (wfu := proj1 (valid_sort_spec _) valid).
  pose proof (sortedU := type_Sort _ _ _ wfΓ wfu).
  destruct (typeC (tSort (sType u)) _ sortedU) as [[r1|] [h1 spec1]];
    [|exists None; split; [exact (direct_bind_none _ _ h1)|exact I]].
  destruct spec1 as [[A' [[typedA erasedA] traceA]]].
  pose proof (C2 := defaultC A' (sType u) typedA).
  destruct C2 as [[r2|] [h2 spec2]];
    [|exists None; split; [rewrite <- erasedA; eapply direct_bind_some; [exact h1|exact (direct_bind_none _ _ h2)]|exact I]].
  destruct spec2 as [[d' [[typedd erasedd] traced]]].
  pose proof (C3 := direct_check_all_with_trace_correct Γ A' (sType u) typedA value_trace xs values valuesC).
  destruct C3 as [[r3|] [h3 spec3]];
    [|exists None; split; [rewrite <- erasedA; eapply direct_bind_some; [exact h1|eapply direct_bind_some; [exact h2|exact (direct_bind_none _ _ h3)]]|exact I]].
  destruct spec3 as [[xs' [[typedxs erasedxs] tracexs]]].
  eexists (Some _). split.
  { rewrite <- erasedA. eapply direct_bind_some; [exact h1|eapply direct_bind_some; [exact h2|eapply direct_bind_some; [exact h3|apply hasdef_ret]]]. }
  apply sq.
  set (a := {| array_universe := u; array_type := A'; array_default := d'; array_value := xs' |}).
  exists A', d', xs', (prim_type (primArray; primArrayModel a) c).
  split; [split; [split|]|exact ((traceA, traced), tracexs)].
  - exact (type_Prim _ _ (primArray; primArrayModel a) _ _ wfΓ hc declared inv (prim_array_hyps _ _ _ a wfu typedA typedd typedxs)).
  - change (T.tArray u (map trans xs') (trans d') (trans A') = T.tArray u (map snd xs) d A).
    now rw erasedxs erasedd erasedA.
  - rw prim_type_equation_4. cbn zeta. unfold a. cbn [trans array_type array_universe]. try rw erasedA. reflexivity.
Qed.


Lemma direct_constant_with_trace_correct Γ kn inst (wfΓ : wf_local Σ Γ) :
  direct_inference_with_trace_correct Γ (T.tConst kn inst) (direct_leaf_origin (T.tConst kn inst))
    (direct_constant declarations valid_instance kn inst).
Proof.
  unfold direct_constant.
  destruct (template_lookup declarations kn) as [[raw|raw]|] eqn:found.
  - destruct (direct_global_lookup translated kn (E.ConstantDecl raw) found)
      as [[cb|md] [declared erased]].
    + cbn [trans_global_decl] in erased.
      injection erased as <-.
      cbn [trans_constant_body E.cst_universes E.cst_type].
      destruct (valid_instance cb.(cst_universes) inst) eqn:valid.
      * eexists (Some _). split; [apply hasdef_ret|]. apply sq.
        exists (tConst kn inst), (subst_instance inst cb.(cst_type)).
        split; [split; [split; [|reflexivity]|apply trans_subst_instance]|].
        -- eapply type_Const; [exact wfΓ| |now apply (proj1 (valid_instance_spec _ _))].
           apply declared_constant_from_gen. exact declared.
        -- constructor. now apply declared_constant_from_gen.
      * exists None. split; [apply hasdef_ret|exact I].
    + cbn [trans_global_decl] in erased.
      destruct (trans_minductive_body kn md); discriminate.
  - exists None. split; [apply hasdef_ret|exact I].
  - exists None. split; [apply hasdef_ret|exact I].
Qed.




Lemma direct_nat_literal_with_trace_correct Γ ind value (wfΓ : wf_local Σ Γ) :
 direct_inference_with_trace_correct Γ (T.tNat ind value) (direct_leaf_origin (T.tNat ind value))
    (p_ret (template_nat_literal_type declarations ind)).
Proof.
 destruct ind as [key member]. unfold template_nat_literal_type;cbn [inductive_ind inductive_mind].
 destruct (Nat.eqb member 0) eqn:index;
   [apply Nat.eqb_eq in index;subst member|exists None;split;[apply hasdef_ret|exact I]].
 rw direct_literal_lookup.
 destruct (template_lookup declarations key) as [[cb|raw]|] eqn:found;
   try solve [exists None;split;[apply hasdef_ret|exact I]].
 destruct (template_nat_rule_shapeb raw) eqn:valid;
   [|exists None;split;[apply hasdef_ret|exact I]].
 destruct (direct_global_lookup translated key (E.InductiveDecl raw) found)
   as [[cb|md] [declared erased]];cbn [trans_global_decl] in erased;[discriminate|].
 assert (block : trans_minductive_body key md = Some raw).
 { destruct (trans_minductive_body key md);cbn in erased;[|discriminate].
   now injection erased as <-. }
 exists (Some (T.tInd (mkInd key 0) [])). split;[apply hasdef_ret|].
 apply sq. exists (tNat (mkInd key 0) value),(tInd (mkInd key 0) [] []).
 split; [split; [split; [|reflexivity]|reflexivity]|constructor].
 eapply type_Nat with (view := literal_rule_view_recover key md raw
   (PCUICNatLiteralViewBridge.literal_recovery_guard_typed wfΣ hNorm hInj key md declared) block valid);
   first [eassumption|now apply wf_local_c_of_wf_local].
Qed.

Lemma direct_string_literal_with_trace_correct Γ n p x known inferred (wfΓ : wf_local Σ Γ)
    (known_sound : forall ind, known ind = true -> registered_inductive Σ.1 ind = true)
    (trace : term -> term -> Type)
    (correct : direct_inference_with_trace_correct Γ x trace inferred) :
  exists result, direct_string_literal n p x known inferred ↦ result /\
    match result with
    | None => True
    | Some R => ∥ ∑ t T0,
        ((Σ ⨾ Γ ⊢ tStr n p t : PCUICEraseAnnotations.string_type n) *
        (trans (tStr n p t) = T.tStr n p x) *
        (trans (PCUICEraseAnnotations.string_type n) = R)) * trace t T0 ∥
    end.
Proof.
  unfold direct_string_literal.
  destruct (TemplateSyntaxEquality.eqb_template_term_spec x (T.string_expansion n p)) as [hx|];
    [|exists None; split; [apply hasdef_ret|exact I]].
  destruct (closedu_string 0 n) eqn:hu; [|exists None; split; [apply hasdef_ret|exact I]].
  destruct (forallb known (string_names_inductives n)) eqn:hb;
    [|exists None; split; [apply hasdef_ret|exact I]].
  cbn [andb].
  assert (registered : string_registered Σ.1 n).
  { unfold string_registered. rw hu. cbn [andb].
    eapply forallb_impl; [|exact hb]. intros ind _ hk. exact (known_sound ind hk). }
  destruct correct as [[A|] [computed sound]];
    [|exists None; split; [apply direct_bind_none; exact computed|exact I]].
  destruct (TemplateSyntaxEquality.eqb_template_term A (T.tInd n.(sn_string) [])) eqn:hA0.
  2:{ exists None. split; [|exact I]. eapply direct_bind_some; [exact computed|].
      cbv beta. rw hA0. apply hasdef_ret. }
  exists (Some (T.tInd n.(sn_string) [])). split.
  { eapply direct_bind_some; [exact computed|]. cbv beta. rw hA0. apply hasdef_ret. }
  destruct (TemplateSyntaxEquality.eqb_template_term_spec A (T.tInd n.(sn_string) [])) as [hA|];
    [|discriminate hA0].
  destruct sound as [[t [T0 [[[typed erased] type_erased] traced]]]]. rw hA in type_erased.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [s sorted].
  assert (decomposed : AstUtils.decompose_app (trans T0) = (T.tInd n.(sn_string) [], [])).
  { rw type_erased. reflexivity. }
  destruct (TemplateConversionSimulation.template_trans_inductive_typed wfΣ hInj hNorm typed sorted decomposed)
    as [args [s' [[ea ty] _]]].
  destruct args; [|discriminate]. apply sq.
  exists t, T0.
  split; [split; [split|reflexivity]|exact traced].
  - eapply type_Str; [exact ty|exact registered|].
    apply trans_string_shape_inv. rw erased. exact hx.
  - cbn [trans]. rw erased. reflexivity.
Qed.


End Correctness.

Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedSpine PCUICAnnotatedTypingBoundary PCUICConversionBoundary.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICContextSelfInstantiation PCUICUnivSubstitutionConv.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversion TemplateConversionFoundations TemplateConversionAgreements TemplateBlockReadback TemplateBidirectional TemplateDirectConversionModel TemplateConversionEnvironmentModel TemplateStaged.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
    {declarations : Ast.Env.global_declarations}
    `{signatures : direct_signature_backend declarations}
    (translated : direct_environment_contract Σ declarations signatures)
    (valid_instance : universes_decl -> Instance.t -> bool)
    (valid_instance_spec : forall univs u,
      valid_instance univs u = true <-> consistent_instance_ext Σ univs u).

(** An expanded global head uses the annotated telescope of the actual
    declaration, including its local definitions. *)
Inductive direct_global_eta_trace : Ast.term -> term -> term -> Type :=
| direct_eta_ind ind inst md id :
    declared_inductive Σ ind md id ->
    consistent_instance_ext Σ md.(ind_universes) inst ->
    let Δ := ind_telescope md id inst in
    let A := tSort id.(ind_sort)@[inst] in
    let s := Sort.super id.(ind_sort)@[inst] in
    direct_global_eta_trace (Ast.tInd ind inst)
      (it_mkLambda_or_LetIn Δ A s (tInd ind inst (to_extended_list Δ)))
      (it_type_of_lambda_or_LetIn Δ (A, s)).1
| direct_eta_cstr ind k inst md id cd :
    declared_constructor Σ (ind, k) md id cd ->
    consistent_instance_ext Σ md.(ind_universes) inst ->
    let Δ := cstr_telescope ind md cd inst in
    let A := cstr_node_type ind md cd inst (to_extended_list Δ) in
    let s := id.(ind_sort)@[inst] in
    direct_global_eta_trace (Ast.tConstruct ind k inst)
      (it_mkLambda_or_LetIn Δ A s (tConstruct ind k inst (to_extended_list Δ)))
      (it_type_of_lambda_or_LetIn Δ (A, s)).1.

Lemma direct_constructor_head_with_trace_sound Γ ind k inst md id cd rmd
    (wfΓ : wf_local Σ Γ) (declared : declared_constructor Σ (ind, k) md id cd)
    (consistent : consistent_instance_ext Σ md.(ind_universes) inst)
    (block : trans_minductive_body ind.(inductive_mind) md = Some rmd) :
  let result := direct_constructor_head rmd
    (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd) ind k inst in
  ∥ ∑ t A, ((Σ ⨾ Γ ⊢ t : A) * template_adaptation (Ast.tConstruct ind k inst) (trans t) *
      (trans t = result.1) * (trans A = result.2)) * direct_global_eta_trace (Ast.tConstruct ind k inst) t A ∥.
Proof.
  pose proof (boundary := conv_boundary_cstr_telescope (wfΣ := wfΣ) wfΓ declared consistent).
  pose proof (closed := conv_boundary_cstr_telescope (wfΣ := wfΣ) (Γ := [])
    localenv_nil declared consistent).
  rw app_context_nil_l in closed.
  pose proof (args := ctx_inst_closed_self (wfΣ := wfΣ) closed wfΓ).
  pose proof (sorted := conv_boundary_cstr_type_sorting (wfΣ := wfΣ) boundary declared consistent args).
  rw (direct_constructor_head_trans _ _ _ _ _ _ id.(ind_sort)@[inst] block consistent).
  cbn [fst snd]. apply sq. eexists; eexists. repeat split; try reflexivity.
  - apply (type_annotated_lambda (wfΣ := wfΣ)); [|exact sorted].
    eapply type_Construct; [exact boundary|..]; eassumption.
  - apply adapt_construct_eta. exact (declared_constructor_telescope_closed wfΣ ind k md id cd inst declared).
  - eapply direct_eta_cstr; eassumption.
Qed.

Lemma direct_signature_head_with_trace_sound Γ ind inst md id
    (wfΓ : wf_local Σ Γ) (declared : declared_inductive Σ ind md id)
    (consistent : consistent_instance_ext Σ md.(ind_universes) inst) :
  let result := direct_signature_head (trans_mutual_signature md) (trans_inductive_signature id) ind inst in
  ∥ ∑ t A, ((Σ ⨾ Γ ⊢ t : A) * template_adaptation (Ast.tInd ind inst) (trans t) *
      (trans t = result.1) * (trans A = result.2)) * direct_global_eta_trace (Ast.tInd ind inst) t A ∥.
Proof.
  pose (Δ := ind_telescope md id inst).
  pose proof (boundary := conv_boundary_ind_telescope (wfΣ := wfΣ) wfΓ declared consistent).
  pose proof (closed := conv_boundary_ind_telescope (wfΣ := wfΣ) (Γ := []) localenv_nil declared consistent).
  rw app_context_nil_l in closed.
  pose proof (args := ctx_inst_closed_self (wfΣ := wfΣ) closed.1 wfΓ).
  pose (s := Sort.super id.(ind_sort)@[inst]).
  rw (direct_signature_head_trans _ _ _ _ s). cbn [fst snd].
  apply sq. eexists; eexists. repeat split; try reflexivity.
  - apply (type_annotated_lambda (wfΣ := wfΣ)).
    + eapply type_Ind; [exact boundary.1|exact declared|exact consistent|exact args].
    + apply type_Sort; exact boundary.1 || exact boundary.2.
  - apply adapt_ind_eta. exact (declared_inductive_telescope_closed wfΣ ind md id inst declared).
  - eapply direct_eta_ind; eassumption.
Qed.


Theorem direct_global_head_with_trace_sound Γ raw view A (wfΓ : wf_local Σ Γ) :
  direct_global_head declarations valid_instance raw = Some (view, A) ->
  ∥ ∑ t T, ((Σ ⨾ Γ ⊢ t : T) * template_adaptation raw (trans t) *
      (trans t = view) * (trans T = A)) * direct_global_eta_trace raw t T ∥.
Proof.
  destruct raw; cbn [direct_global_head]; try discriminate.
  - destruct (@direct_signature_lookup declarations signatures ind) as [[sm sb]|] eqn:lookup;
      [|discriminate].
    destruct (valid_instance sm.(signature_universes) u) eqn:valid; [|discriminate].
    intro accepted. inversion accepted; subst view A.
    destruct (@direct_signature_reflection cf Σ declarations signatures translated _ _ _ lookup)
      as [md [id [declared [-> ->]]]].
    exact (direct_signature_head_with_trace_sound _ _ _ _ _ wfΓ declared
      (proj1 (valid_instance_spec _ _) valid)).
  - destruct (template_constructor declarations ind idx) as [[md cd]|] eqn:lookup; [|discriminate].
    destruct (valid_instance md.(Ast.Env.ind_universes) u) eqn:valid; [|discriminate].
    intro accepted. inversion accepted; subst view A.
    destruct (direct_constructor_lookup translated _ _ _ _ lookup)
      as [md' [id' [cd' [[declared block] body]]]].
    rw (direct_translated_universes _ _ _ block) in valid. rw -body.
    exact (direct_constructor_head_with_trace_sound _ _ _ _ _ _ _ _ wfΓ declared
      (proj1 (valid_instance_spec _ _) valid) block).
Qed.

End Correctness.

Section Interface.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
    {declarations : Ast.Env.global_declarations}
    `{signatures : direct_signature_backend declarations}
    (translated : direct_environment_contract Σ declarations signatures)
    (valid_instance : universes_decl -> Instance.t -> bool)
    (valid_instance_spec : forall univs u,
      valid_instance univs u = true <-> consistent_instance_ext Σ univs u).


Lemma direct_global_head_with_trace_correct Γ raw (wfΓ : wf_local Σ Γ) :
  direct_inference_with_trace_correct (Σ := Σ) Γ (direct_global_view declarations valid_instance raw)
    (direct_global_eta_trace (Σ := Σ) raw) (p_ret (option_map snd (direct_global_head declarations valid_instance raw))).
Proof.
  unfold direct_global_view. destruct (direct_global_head _ _ raw) as [[view A]|] eqn:computed.
  - exists (Some A). split; [apply hasdef_ret|].
    destruct (direct_global_head_with_trace_sound wfΣ translated valid_instance valid_instance_spec
      Γ raw view A wfΓ computed) as [[t [T [[[[typed adapted] erased] erasedT] trace]]]].
    apply sq. exists t, T. exact (((typed, erased), erasedT), trace).
  - exists None. split; [apply hasdef_ret|exact I].
Qed.

End Interface.


From MetaRocq.SafeChecker Require Import TemplateConversionHeadRanks.
From MetaRocq.UntypedSafeChecker Require Import UntypedSource.
From MetaRocq.PCUIC.Conversion Require Import PCUICErasureNormalDeterminism.
Import TemplateConversionHeadRanks.TemplateConversionRank
  TemplateConversionSplitTotality.TemplateConversionTwoContextsTotal.

(** The direct checker exposes type heads using the ordinary backend.
    Reconstruction retains a weak-head reduction to the same annotated
    witness, using capabilities that are already available to the backend. *)
Definition direct_head_reduction_contract
    {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
    (Σ : global_env_ext) (declarations : E.global_declarations)
    (backend : template_split_backend declarations (template_universes Σ)) : Prop :=
  forall Γ A s, Σ ⨾ Γ ⊢ A : tSort s ->
    exists H,
      @direct_head declarations (template_universes Σ) backend (trans_local Γ) (trans A) ↦ Some (trans H) /\
      ∥ (Σ ⨾ Γ ⊢ H : tSort s) * (Σ ⨾ Γ ⊢ A ≡ H : tSort s) * TypingCertificates.whred Σ Γ A H ∥.

Section HeadReduction.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  {declarations : E.global_declarations}
  {backend : template_split_backend declarations (template_universes Σ)}.

Lemma direct_head_reduction_from_source
    (source : untyped_source_contract Σ declarations backend) :
    direct_head_reduction_contract Σ declarations backend.
Proof.
  intros Γ A s sorted.
  pose (query := template_query_of_typing wfΣ hNorm Γ A s sorted).
  pose (task := {| head_task_end := query.(query_head); head_task_red := template_query_steps query;
    head_task_stop := template_query_head_normal query |}).
  exists query.(query_head). split.
  - unfold direct_head. apply template_backend_graph_value.
    exact (source_head_task_total _ _ _ source Γ A task _ sorted (sort_relevant wfΣ sorted)).
  - apply sq. split; [split|].
    + exact (conv_typing wfΣ _ _ _ _ (template_query_conversion query)).2.
    + exact (template_query_conversion query).
    + exact (template_query_steps query).
Qed.

Context (head_reduction : direct_head_reduction_contract Σ declarations backend).

Lemma direct_head_total_with_reduction Γ A s (sorted : Σ ⨾ Γ ⊢ A : tSort s) :
  exists H, @direct_head declarations (template_universes Σ) backend
    (trans_local Γ) (trans A) ↦ Some (trans H) /\
    ∥ (Σ ⨾ Γ ⊢ H : tSort s) * (Σ ⨾ Γ ⊢ A ≡ H : tSort s) * TypingCertificates.whred Σ Γ A H ∥.
Proof. exact (head_reduction Γ A s sorted). Qed.

Lemma direct_product_view_total_with_reduction Γ A s (sorted : Σ ⨾ Γ ⊢ A : tSort s) :
  exists H, @direct_product_view declarations (template_universes Σ) backend
    (trans_local Γ) (trans A) ↦ Some (trans H) /\
    ∥ (Σ ⨾ Γ ⊢ H : tSort s) * (Σ ⨾ Γ ⊢ A ≡ H : tSort s) * TypingCertificates.whred Σ Γ A H ∥.
Proof.
  destruct (direct_head_total_with_reduction _ _ _ sorted) as [H [run rest]].
  unfold direct_product_view. revert run. destruct (trans A) eqn:shape; intros run;
    try solve [exists H; split; [exact run|exact rest]].
  exists A. rw shape. split; [apply hasdef_ret|].
  apply sq. split; [split; [exact sorted|now apply conv_Refl]|].
  apply TypingCertificates.dn_red_refl.
Qed.
End HeadReduction.
