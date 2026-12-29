(* Distributed under the terms of the MIT license. *)
(** Proof-valued traversals over the emitted Tree/List family.
    The computational traversal is defined in [ModelWalkGuard]. *)
From Stdlib Require Import ssreflect Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICFixObligation PCUICGuardSpecification PCUICSigmaCalculus PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets ModelInterp ModelFix
  ModelNestedListFix ModelGuardedCalls ModelNestedMutualListTests NestedFiniteTarget NestedGenericHeadCapturesTests
   NestedMutualSyntaxTests.
Import MetaRocq.SetModel.Legacy.NestedGenericHeadCapturesTests.NestedFiniteTargetTests MetaRocq.SetModel.Legacy.NestedGenericHeadCapturesTests.NestedPolynomialOpeningTests.

From MetaRocq.SetModel Require Export ModelListCallback.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateConversionFoundations
  TemplateGuardSpecification TemplateRecursiveWellformed.
From MetaRocq.SafeChecker.GuardChecker Require Import
  TemplateNestedStructuralGuard TemplateDirectListGuard TemplateStructuralGuard
  PCUICFixShape PCUICGuardCorrectProofs TemplateListGuardSoundness
  TemplateDirectListGuardSoundness TemplateThunkSoundness.

From MetaRocq.TemplatePCUIC Require TemplateSyntaxEquality.
From MetaRocq.SetModel Require ModelWalkGuard.

(** Preserve the qualified path of the original walk examples. *)
Module WalkGuard := ModelWalkGuard.WalkGuard.

Module ModelNestedListFixTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelWalkGuard.ModelWalkGuard Z C.
Import L ListWalk.
Set Default Goal Selector "!".

(** Proof-valued traversals may have an arbitrary dependent codomain.
    The obligation types use the actual constructors of the two declared
    inductives. The parameters [base] and [step] are proof terms. *)
Definition tree_node := tConstruct (mkInd nm_target 0) 0 [] [tRel 0].
Definition tree_nil := tConstruct npo_ind 0 [] [tree].
Definition tree_cons := tConstruct npo_ind 1 [] [tree;tRel 1;tRel 0].
Definition tree_minors R base step sr :=
  dependent_minors tree trees R (node_motive R tree_node) tree_nil tree_cons
    base step Sort.type0 Sort.type0 sr sr.

(** Inside a case branch the base can mention the field and the major.
    Instantiate these with nil and node nil. At a step substitute cons
    and node cons, preserving ambient variables. The recursive binder
    is excluded by [noccur_between] except for explicit calls to the head. *)
Definition wrap_list xs := tConstruct (mkInd nm_target 0) 0 [] [xs].
Definition base_env i :=
  match i with
  | 0 => tree_nil
  | 1 => wrap_list tree_nil
  | 2 => tree
  | S (S (S k)) => tRel k
  end.
Definition step_env i :=
  let fields := lift0 2 tree_cons in
  match i with
  | 0 => tRel 0
  | 1 => tRel 2
  | 2 => tRel 3
  | 3 => fields
  | 4 => wrap_list fields
  | 5 => tree
  | S (S (S (S (S (S k))))) => tRel (4 + k)
  end.

Fixpoint step_minor t :=
  match t with
  | tApp _ _ _ _ _ (tRel 5) (tRel 2) => Some (tRel 1)
  | tApp na sa sb A B f x =>
    if noccur_between 5 1 A && noccur_between 6 1 B then
      match step_minor f, step_minor x with
      | Some f', Some x' =>
        Some (tApp na sa sb (inst step_env A) (inst (up 1 step_env) B) f' x')
      | _,_ => None
      end
    else None
  | _ => if noccur_between 5 1 t then Some (inst step_env t) else None
  end.

Definition tree_payload (body : term) :=
  match body with
  | tLambda _ _ _ _ _ (tCase _ _ _ [br]) =>
    match br.(bbody) with
    | tApp _ _ _ _ _ (tApp _ _ _ _ _ (tApp _ _ _ _ _ _ base)
        (tLambda _ _ _ _ _ (tLambda _ _ _ _ _ (tLambda _ _ _ _ _ callback)))) _ =>
      if noccur_between 2 1 base then
        option_map (fun step => (inst base_env base, step)) (step_minor callback)
      else None
    | _ => None
    end
  | _ => None
  end.

Definition tree_obligations (defs : mfixpoint) :=
  match defs with
  | [d] =>
    match d.(dtype), tree_payload d.(dbody) with
    | tProd _ sa sr A R, Some (base, step) =>
      if (sa == Sort.type0) && (A == tree) && Sort.is_propositional sr &&
         WalkGuard.tree_request (template_erased_definition d)
      then Some (tree_minors R base step sr) else None
    | _,_ => None
    end
  | _ => None
  end.

Example extract_read out zero :
  step_minor (emit out zero (Read 2)) = Some (tRel 1).
Proof. reflexivity. Qed.

Example extract_tail_fails out zero :
  step_minor (emit out zero (Read 1)) = None.
Proof. reflexivity. Qed.

Example extract_join out zero recursor :
  tree_payload (walk_member out zero recursor).(dbody) =
    Some (tConst zero [], ap (tConst out []) (tConst out [])
      (ap (tConst out []) (arrow (tConst out []) (tConst out [])) (tRel 4) (tRel 1)) (tRel 0)).
Proof. reflexivity. Qed.

(** These are the open judgments that an elaborator can check directly.
    In the cons case the context adds head, tail, head proof and tail
    proof, in that order. *)
Definition open_minor {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ ob :=
  let Δ := Γ ,,, ob.(ob_ctx) in
  (wf_local Σ Δ × (Σ ⨾ Δ ⊢ ob.(ob_term) : ob.(ob_type)) ×
    (Σ ⨾ Δ ⊢ ob.(ob_type) : tSort ob.(ob_sort)))%type.

Lemma tree_obligations_typed {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ defs obs :
  tree_obligations defs = Some obs ->
  All (open_minor Σ Γ) obs -> All (on_obligation (typing Σ) Γ) obs.
Proof.
  intros generated.
  assert (ass : All (fun ob => All (fun d : context_decl => d.(decl_body) = None)
      ob.(ob_ctx)) obs).
  { destruct defs as [|d [|d' rest]]; try discriminate.
    unfold tree_obligations in generated. destruct (dtype d); try discriminate.
    destruct (tree_payload (dbody d)) as [[base step]|]; [|discriminate].
    destruct (_ && _); [|discriminate]. injection generated as <-.
    repeat constructor. }
  clear generated. intro local. induction local as [|[Δ t A s] obs [hw [ht hA]] tail ih]; [constructor|].
  inversion ass; subst. constructor.
  - apply (close_minor Σ Γ Δ); assumption.
  - now apply ih.
Qed.

(** Exercise generation independently of typing. The fixture varies
    the declared result family of a callback body to test substitution. *)
Definition proof_input out zero recursor R p : mfixpoint :=
  [{| dname := mkBindAnn nAnon Irrelevant;
      dtype := tProd nm_name Sort.type0 Sort.sProp tree R;
      dbody := (member out zero recursor p).(dbody);
      rarg := 0; dsort := Sort.sProp |}].

Example generate_proof_minors out zero recursor R :
  tree_obligations (proof_input out zero recursor R (Read 2)) =
    Some (tree_minors R (tConst zero []) (tRel 1) Sort.sProp).
Proof. reflexivity. Qed.

Example reject_mixed_reads out zero recursor R :
  tree_obligations (proof_input out zero recursor R (Join (Read 2) (Read 1))) = None.
Proof. reflexivity. Qed.

Example reject_computational out zero recursor :
  tree_obligations (walk out zero recursor) = None.
Proof. reflexivity. Qed.

(** A local [GuardChecker] for the proof-valued extension branch.
    It is deliberately not installed as an instance. The construction
    tests the fixpoint rule and its model premise independently of the
    stability laws needed by the complete conversion development. *)
Definition tree_decision (Σ : global_env_ext) (Γ : context) (defs : mfixpoint) :=
  match PCUICToTemplate.trans_global_decls Σ.1.(declarations), tree_obligations defs with
  | Some raw, Some _ =>
    let ds := stage_completed raw in
    let erased := map template_erased_definition defs in
    negb (template_structural_fix_guard ds erased) &&
    @template_recursive_guard list_template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge)
      ds false (PCUICToTemplate.trans_local Γ) erased
  | _, _ => false
  end.

Definition tree_checker : GuardChecker :=
  {| guard := fun kind Σ Γ defs =>
       match kind with
       | Fix => tree_decision Σ Γ defs = true
       | CoFix => False
       end;
     guard_obligations := fun _ defs =>
       match tree_obligations defs with Some obs => obs | None => [] end;
     guard_depth := fun _ d => PCUICGuardDepth.def_depth d |}.

Lemma tree_checker_spec Σ Γ defs :
  @fix_guard tree_checker Σ Γ defs ->
  tree_obligations defs = Some (@guard_obligations tree_checker Σ defs) /\
  exists raw, PCUICToTemplate.trans_global_decls Σ.1.(declarations) = Some raw /\
    template_structural_fix_guard (stage_completed raw) (map template_erased_definition defs) = false /\
    @template_recursive_guard list_template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge)
      (stage_completed raw) false (PCUICToTemplate.trans_local Γ)
      (map template_erased_definition defs) = true.
Proof.
  intro h. change (tree_decision Σ Γ defs = true) in h.
  unfold tree_decision in h. cbn [tree_checker guard_obligations].
  destruct (PCUICToTemplate.trans_global_decls _) as [raw|] eqn:tr; [|discriminate].
  destruct (tree_obligations defs) as [obs|] eqn:gen; [|discriminate].
  apply andb_true_iff in h as [old ok]. apply negb_true_iff in old.
  split; [reflexivity|]. exists raw. now repeat split.
Qed.

(** The ordinary [type_Fix] rule takes the generated judgments directly. *)
Theorem tree_type_Fix {cf : checker_flags} Σ Γ defs n d :
  let P := @typing cf tree_checker Σ in
  All_local_env_c P Γ ->
  @fix_guard tree_checker Σ Γ defs ->
  nth_error defs n = Some d ->
  All_def_type_c P Γ defs ->
  All_def_body_c P (fix_context defs) Γ defs ->
  wf_fixpoint Σ defs = true ->
  All (@open_minor cf tree_checker Σ Γ) (@guard_obligations tree_checker Σ defs) ->
  All (fun ob => P (Γ ,,, fix_context defs ,,, ob_ctx ob) (ob_term ob) (ob_type ob))
    (@domain_obligations tree_checker Σ defs) ->
  P Γ (tFix defs n) d.(dtype).
Proof.
  intros P ctx check nth types bodies wf local domains.
  exact (@type_Fix cf tree_checker Σ Γ defs n d ctx check nth types bodies wf
    (@tree_obligations_typed cf tree_checker Σ Γ defs _ (proj1 (tree_checker_spec _ _ _ check)) local)
    domains).
Qed.

Section TreeProof.
Import WalkGuard.
Context {cf : checker_flags} (Σ : global_env) (modeled : Ls.env_model Σ)
  (declared : declared_minductive Σ nm_target (finite_target nm_target nft_list_families))
  (wellformed : wf Σ) (source : declared_minductive Σ npo_name npo_block).
Let env := Ls.genv_of Σ.(declarations).
Let g := mk_genv env.(Ls.g_const) env.(Ls.g_ind) env.(Ls.g_ctor) env.(Ls.g_branch).
Let Σe := (Σ,Monomorphic_ctx).

Theorem tree_proof_hfix (T : context -> term -> term -> Type) Γ d na R sr base step ds
    (pr : Sort.is_propositional sr = true)
    (signature : d.(dtype) = tProd na Sort.type0 sr tree R)
    (bodies : All (on_def_body (lift_typing1 (Prop_local_conj T (Pty Σe g)))
      (fix_context [d]) Γ) [d])
    (typed : All (on_obligation (Prop_local_conj T (PtyX Σe g)) Γ)
      (tree_minors R base step sr))
    (checked : DirectList.guard #|Γ| ds [template_erased_definition d] = true)
    (request : tree_request (template_erased_definition d) = true) :
  Box (forall v γ, satisfies v (global_ext_constraints Σe) -> sat_ctx g v γ Γ ->
    exS (list ZFSet) (uniqueS (fix_sol 1 (fix_tys g v γ [d]) (fix_bods g v γ [d])))).
Proof.
  refine (dependent_proof_hfix tree trees R tree_node tree_nil tree_cons base step na
    Sort.type0 Sort.type0 sr pr Σe g Γ T d signature bodies typed render
    (fun s => match s with Node xs => xs end) (fun v _ => decode Σ v) #|Γ| ds checked _ _).
  - intros [xs]. exact (tree_request_sound _ request xs).
  - intros v γ hv _. split; [exact (decode_covers Σ modeled declared v hv wellformed source)|].
    split; [exact (decode_member Σ modeled declared v hv wellformed source)|].
    split.
    + intro xs. apply (spine_member Σ modeled declared v hv wellformed source).
      induction xs as [|s xs ih]; [exact ttS|].
      exact (mkAndS (decode_member Σ modeled declared v hv wellformed source s) ih).
    + split.
      * destruct (Ls.em_ctor Σ modeled npo_ind 0 npo_block npo_body [] v [Ls.completed_list_tree Σ v]
          (conj source eq_refl)) as [nil_code]. exact nil_code.
      * split.
        -- intros s xs.
           destruct (Ls.em_ctor Σ modeled npo_ind 1 npo_block npo_body [] v
             [Ls.completed_list_tree Σ v; decode Σ v s; spine (map (decode Σ v) xs)]
             (conj source eq_refl)) as [cons_code]. exact cons_code.
        -- intros [xs]. reflexivity.
Qed.

(** In the extension-only branch of the full Template decision, the
    ordinary body judgments and the two generated obligation judgments
    suffice. There is no separate trace, representation or path premise. *)
Theorem tree_obligations_hfix (T : context -> term -> term -> Type) Γ defs obs ds
    (bodies : All (on_def_body (lift_typing1 (Prop_local_conj T (Pty Σe g)))
      (fix_context defs) Γ) defs)
    (generated : tree_obligations defs = Some obs)
    (typed : All (on_obligation (Prop_local_conj T (PtyX Σe g)) Γ) obs)
    (checked : @template_recursive_guard list_template_guard Σ.(universes) Monomorphic_ctx
      Σ.(retroknowledge) ds false (PCUICToTemplate.trans_local Γ)
      (map template_erased_definition defs) = true)
    (extension : template_structural_fix_guard ds (map template_erased_definition defs) = false) :
  Box (forall v γ, satisfies v (global_ext_constraints Σe) -> sat_ctx g v γ Γ ->
    exS (list ZFSet) (uniqueS (fix_sol #|defs| (fix_tys g v γ defs) (fix_bods g v γ defs)))).
Proof.
  have direct := extension_checked _ _ _ _ _ _ checked extension.
  rw PCUICToTemplate.trans_local_length in direct.
  destruct defs as [|d [|d' rest]]; try discriminate.
  unfold tree_obligations in generated.
  destruct (dtype d) eqn:ty; try discriminate.
  destruct (tree_payload (dbody d)) as [[base step]|] eqn:payload; [|discriminate].
  destruct (_ && _) eqn:checks; [|discriminate]. injection generated as <-.
  apply andb_true_iff in checks as [conditions request].
  apply andb_true_iff in conditions as [sorts erased].
  apply andb_true_iff in sorts as [small domain].
  apply eqb_eq in small. apply eqb_eq in domain. subst.
  exact (tree_proof_hfix T Γ d _ _ _ base step ds erased ty bodies typed direct request).
Qed.

Theorem tree_checker_hfix Γ defs :
  @fix_prems cf tree_checker Σe g Γ defs ->
  Box (forall v γ, satisfies v (global_ext_constraints Σe) -> sat_ctx g v γ Γ ->
    exS (list ZFSet) (uniqueS (fix_sol #|defs| (fix_tys g v γ defs) (fix_bods g v γ defs)))).
Proof.
  intros (_ & checked & _ & bodies & _ & minors & _).
  destruct (tree_checker_spec _ _ _ checked) as [gen [raw [_ [old ok]]]].
  exact (tree_obligations_hfix (@typing cf tree_checker Σe) Γ defs _ (stage_completed raw)
    bodies gen minors ok old).
Qed.
End TreeProof.
End ModelNestedListFixTests.
