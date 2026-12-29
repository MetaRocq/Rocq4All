(* Distributed under the terms of the MIT license. *)
(** Run 292, T3: a rose tree [rose : Type@{a}] with [node : list rose -> rose]
    over the REAL quoted [nat] and [list] of the elaborated [typing]
    environment, the structural [add] on [nat] and

      size := fix size (t : rose) : nat :=
        match t with node l =>
          S ((fix sizes (l : list rose) : nat :=
                match l with nil => O | cons a l' => add (size a) (sizes l') end) l)
        end

    The structural guard rejects [size]; [list_nested_guard] accepts it
    through [nested_listb] and [add] through its structural part (computed
    below).  The inductive blocks pass the direct check [direct_okb].  The
    model and consistency of the environment follow from
    [NestedListGuardDirect] (run 308: no semantic premise); well-formedness
    (the typing of the declarations) is a hypothesis, as in
    [tests-long/TypingEnvModel.v]. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst UnivConstraintType Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification PCUICPositivityDefault.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard PCUICNestedListGuard
  PCUICNestedStructural PCUICFixShape.
From MetaRocq.PCUIC Require Import PCUICGuardCorrectSpec.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICListMethod PCUICListMethodCorrect.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateStaged TemplateConversionFoundations.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SetModel Require Import NestedMvpElabTests.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ConsistencySpec SupportedDec.
From MetaRocq.SetModel Require Import NestedGuardDirect NestedListGuardDirect NestedPlain RecursorView RecursorDirect.
Import NestedListGuard.
Local Open Scope bs_scope.

Module RoseSizeData.
Fixpoint from_name (n : ident) (decls : global_declarations) : global_declarations :=
  match decls with [] => [] | (kn, d) :: rest => if kn.2 == n then decls else from_name n rest end.

Definition nl_env : global_declarations :=
  Eval vm_compute in List.app (firstn 1 (from_name "nat" el_rest_b)) (firstn 1 (from_name "list" el_rest_b)).
Lemma nl_env_eq : nl_env = List.app (firstn 1 (from_name "nat" el_rest_b)) (firstn 1 (from_name "list" el_rest_b)).
Proof. vm_compute. reflexivity. Qed.
Definition nat_kn : kername := (MPfile ["Datatypes"; "Init"; "Corelib"], "nat").
Definition rl_kn : kername := (MPfile ["Datatypes"; "Init"; "Corelib"], "list").

Definition la : Level.t := Level.level "SetModelR292.a".
Definition sa : sort := sType (Universe.of_level la).
Definition bn (s : ident) : aname := {| binder_name := nNamed s; binder_relevance := Relevant |}.
Definition rose_kn : kername := (MPfile ["SetModelR292"], "rose").
Definition add_kn : kername := (MPfile ["SetModelR292"], "add").
Definition size_kn : kername := (MPfile ["SetModelR292"], "size").
Definition rose : term := tInd (mkInd rose_kn 0) [] [].
Definition natT : term := tInd (mkInd nat_kn 0) [] [].
Definition roses : term := tInd (mkInd rl_kn 0) [Universe.of_level la] [rose].
Definition natO : term := tConstruct (mkInd nat_kn 0) 0 [] [].
Definition natS : term := tConstruct (mkInd nat_kn 0) 1 [] [].
Definition arr (A B : term) := tProd (bn "_") Sort.type0 Sort.type0 A B.

(** [rose : Type@{a}], [node : list@{a} rose -> rose]. *)
Definition rose_md : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 0; ind_npars_rec := 0; ind_params := [];
     ind_bodies := [{| ind_name := "rose"; ind_indices := []; ind_sort := sa;
       ind_type := tSort sa; ind_type_sort := Sort.super sa;
       ind_kelim := Some IntoAny;
       ind_ctors := [{| cstr_name := "node"; cstr_args := [vass (bn "l") sa roses];
          cstr_indices := []; cstr_type := tSort sa; cstr_arity := 1 |}];
       ind_projs := []; ind_relevance := Relevant |}];
     ind_universes := Monomorphic_ctx; ind_variance := None |}.

(** [add n m := match n with O => m | S p => S (add p m) end]. *)
Definition add_ty : term := arr natT (arr natT natT).
Definition add_def : def sort term :=
  {| dname := bn "add"; dtype := add_ty; rarg := 0; dsort := Sort.type0;
     dbody := tLambda (bn "n") Sort.type0 Sort.type0 natT (arr natT natT)
       (tLambda (bn "m") Sort.type0 Sort.type0 natT natT
         (tCase (mk_case_info (mkInd nat_kn 0) 0 Relevant)
           {| pparams := []; pindices := []; psort := Sort.type0; puinst := [];
              pcontext := [vass (bn "n") Sort.type0 natT]; preturn := natT |}
           (tRel 1)
           [{| bcontext := []; bbody := tRel 0 |};
            {| bcontext := [vass (bn "p") Sort.type0 natT];
               bbody := tApp (bn "_") Sort.type0 Sort.type0 natT natT natS
                 (tApp (bn "_") Sort.type0 Sort.type0 natT natT
                   (tApp (bn "_") Sort.type0 Sort.type0 natT (arr natT natT) (tRel 3) (tRel 0)) (tRel 1)) |}])) |}.
Definition add_cb : constant_body :=
  {| cst_type := add_ty; cst_body := Some (tFix [add_def] 0);
     cst_universes := Monomorphic_ctx; cst_relevance := Relevant; cst_quot := None;
     cst_height := 0; cst_abbrev := false; cst_opaque := false |}.

(** The inner fixpoint on [list rose]; under it [size] is [tRel 2]. *)
Definition sizes_with (tree_arg list_arg : nat) : def sort term :=
  {| dname := bn "sizes"; dtype := arr roses natT; rarg := 0; dsort := sa;
     dbody := tLambda (bn "l") sa Sort.type0 roses natT
       (tCase (mk_case_info (mkInd rl_kn 0) 1 Relevant)
         {| pparams := [rose]; pindices := []; psort := Sort.type0; puinst := [Universe.of_level la];
            pcontext := [vass (bn "l") sa roses]; preturn := natT |}
         (tRel 0)
         [{| bcontext := []; bbody := natO |};
          {| bcontext := [vass (bn "l'") sa roses; vass (bn "a") sa rose];
             bbody := tApp (bn "_") Sort.type0 Sort.type0 natT natT
               (tApp (bn "_") Sort.type0 Sort.type0 natT (arr natT natT) (tConst add_kn [])
                 (tApp (bn "_") sa Sort.type0 rose natT (tRel 6) (tRel tree_arg)))
               (tApp (bn "_") sa Sort.type0 roses natT (tRel 3) (tRel list_arg)) |}]) |}.
Definition sizes_def := sizes_with 1 0.
Definition size_by (method : term) (saturated : bool) (helper : def sort term) : def sort term :=
  {| dname := bn "size"; dtype := tProd (bn "_") sa Sort.type0 rose natT; rarg := 0; dsort := sa;
     dbody := tLambda (bn "t") sa Sort.type0 rose natT
       (tCase (mk_case_info (mkInd rose_kn 0) 0 Relevant)
         {| pparams := []; pindices := []; psort := Sort.type0; puinst := [];
            pcontext := [vass (bn "t") sa rose]; preturn := natT |}
         (tRel 0)
         [{| bcontext := [vass (bn "l") sa roses];
             bbody := let inner := tApp (bn "_") sa Sort.type0 roses natT (tFix [helper] 0) (tRel 0) in
               if saturated then tConstruct (mkInd nat_kn 0) 1 [] [inner]
               else tApp (bn "_") Sort.type0 Sort.type0 natT natT method inner |}]) |}.
Definition size_with := size_by natS.
Definition size_def := size_with false sizes_def.
Definition size_cb : constant_body :=
  {| cst_type := tProd (bn "_") sa Sort.type0 rose natT; cst_body := Some (tFix [size_def] 0);
     cst_universes := Monomorphic_ctx; cst_relevance := Relevant; cst_quot := None;
     cst_height := 0; cst_abbrev := false; cst_opaque := false |}.

Definition top : global_declarations := [(size_kn, ConstantDecl size_cb); (add_kn, ConstantDecl add_cb)].
Definition bottom : global_declarations := (rose_kn, InductiveDecl rose_md) :: nl_env.
Definition univs : ContextSet.t := (LevelSet.add la (LevelSet.singleton Level.lzero), UnivConstraintSet.empty).
Definition rsΣ : global_env := mk_global_env univs (List.app top bottom) Retroknowledge.empty.
Definition rsΣe : global_env_ext := (rsΣ, Monomorphic_ctx).
Definition rs_bottom : global_env := mk_global_env univs bottom Retroknowledge.empty.

(** The guard: [size] is nested, not structural; [add] is structural. *)
Lemma size_nested : nested_listb rsΣ [size_def] = true.
Proof. vm_compute. reflexivity. Qed.
Lemma size_not_structural : GuardDef.structural_guard Fix rsΣ [size_def] = false.
Proof. vm_compute. reflexivity. Qed.
Lemma size_guard Γ : @guard list_nested_guard Fix rsΣe Γ [size_def].
Proof. apply list_nested_guardb_spec. vm_compute. reflexivity. Qed.
(** Run 294: the obligations of [size] are those of its inner [sizes]:
    [⊢ O : nat] and [l' : list rose, a : rose, y : nat, xa : nat ⊢ add xa y : nat];
    run 297: and the outer step [x : rose, y : nat ⊢ match x with node l => S y end : nat]. *)
Lemma size_obligations : @guard_obligations list_nested_guard rsΣe [size_def] =
  [mk_fix_obligation [] natO natT Sort.type0;
   mk_fix_obligation [ob_bind Sort.type0 roses; ob_bind sa rose; ob_bind Sort.type0 natT; ob_bind Sort.type0 natT]
     (tApp (bn "_") Sort.type0 Sort.type0 natT natT
        (tApp (bn "_") Sort.type0 Sort.type0 natT (arr natT natT) (tConst add_kn []) (tRel 3))
        (tRel 2))
     natT Sort.type0;
   mk_fix_obligation [ob_bind sa rose; ob_bind Sort.type0 natT]
     (tCase (mk_case_info (mkInd rose_kn 0) 0 Relevant)
        {| pparams := []; pindices := []; psort := Sort.type0; puinst := [];
           pcontext := [vass (bn "t") sa rose]; preturn := natT |}
        (tRel 0)
        [{| bcontext := [vass (bn "l") sa roses];
            bbody := tApp (bn "_") Sort.type0 Sort.type0 natT natT natS (tRel 2) |}])
     natT Sort.type0].
Proof. vm_compute. reflexivity. Qed.
Lemma add_not_nested : nested_listb rsΣ [add_def] = false.
Proof. vm_compute. reflexivity. Qed.
Lemma add_guard Γ : @guard list_nested_guard Fix rsΣe Γ [add_def].
Proof. apply list_nested_guardb_spec. vm_compute. reflexivity. Qed.

Section StructuralExtension.
Import NestedStructural TemplateConversionContexts.

Definition check_template d :=
  match trans_global_decls rsΣ.(declarations) with
  | Some ds => @template_guard template rsΣ.(universes) rsΣe.2 rsΣ.(retroknowledge)
      (stage_completed ds) false [] [template_erased_definition d]
  | None => false
  end.

Example size_both : accepts rsΣ [size_def] && check_template size_def = true.
Proof. vm_compute. reflexivity. Qed.

Example size_steps : obligations rsΣ [size_def] =
  @guard_obligations list_nested_guard rsΣe [size_def].
Proof. vm_compute. reflexivity. Qed.

Example structural_steps_unchanged : accepts rsΣ [add_def] = true /\
  obligations rsΣ [add_def] = FixShape.fix_obligation_list rsΣ [add_def].
Proof. vm_compute. split; reflexivity. Qed.

(** Saturated constructors arise after the Template round trip. In the
    cons branch, indices 5 and 2 are the original tree and list. *)
Definition check_descent i j :=
  let d := size_with true (sizes_with i j) in
  (accepts rsΣ [d], check_template d, #|obligations rsΣ [d]|).

Example head_and_tail : check_descent 1 0 = (true, true, 3).
Proof. vm_compute. reflexivity. Qed.
Example same_tree : check_descent 5 0 = (false, false, 1).
Proof. vm_compute. reflexivity. Qed.
Example same_list : check_descent 1 2 = (false, false, 1).
Proof. vm_compute. reflexivity. Qed.
End StructuralExtension.

Section AmbientMethod.
Import MethodStructural TemplateConversionContexts.

Definition method_block m i j := [size_by m false (sizes_with i j)].
Definition open_size := method_block (tRel 3) 1 0.
Definition identity := tLambda (bn "x") Sort.type0 Sort.type0 natT natT (tRel 0).
(** [add n] contains a fixpoint applied to a variable, the syntax used
    by the list rule to recognize helper calls. Here it is independent. *)
Definition add_n := tApp (bn "_") Sort.type0 Sort.type0 natT (arr natT natT)
  (tFix [add_def] 0) (tRel 0).
Definition decisions mf :=
  (accepts rsΣ mf,
   match trans_global_decls rsΣ.(declarations) with
   | Some ds => @template_guard template rsΣ.(universes) rsΣe.2 rsΣ.(retroknowledge)
       (stage_completed ds) false [] (map template_erased_definition mf)
   | None => false end,
   #|obligations rsΣ mf|).

Example method_both : decisions open_size = (true,true,3).
Proof. vm_compute. reflexivity. Qed.

(** The helper steps are unchanged. In the outer step the method is
    above the field and the two obligation binders. *)
Example method_steps : obligations rsΣ open_size =
  List.app (firstn 2 (@guard_obligations list_nested_guard rsΣe [size_def]))
  [mk_fix_obligation [ob_bind sa rose; ob_bind Sort.type0 natT]
     (tCase (mk_case_info (mkInd rose_kn 0) 0 Relevant)
        {| pparams := []; pindices := []; psort := Sort.type0; puinst := [];
           pcontext := [vass (bn "t") sa rose]; preturn := natT |}
        (tRel 0)
        [{| bcontext := [vass (bn "l") sa roses];
            bbody := tApp (bn "_") Sort.type0 Sort.type0 natT natT
              (tLetIn (mkBindAnn nAnon Relevant) (Sort.sort_of_product Sort.type0 Sort.type0)
                 (tRel 3) (arr natT natT) (tRel 0) (arr natT natT)) (tRel 2) |}])
     natT Sort.type0].
Proof. vm_compute. reflexivity. Qed.

Definition replaced m := inst_mfix open_size (fun _ => m).
Example method_substitution :
  decisions (replaced identity) = (true,true,3) /\
  obligations rsΣ (replaced identity) = map (inst_ob (fun _ => identity)) (obligations rsΣ open_size).
Proof. vm_compute. split; reflexivity. Qed.

Example local_fixpoint :
  decisions (replaced add_n) = (true,true,3) /\
  obligations rsΣ (replaced add_n) = map (inst_ob (fun _ => add_n)) (obligations rsΣ open_size).
Proof. vm_compute. split; reflexivity. Qed.

Example bad_descent :
  decisions (method_block (tRel 3) 5 0) = (false,false,1) /\
  decisions (method_block (tRel 3) 1 2) = (false,false,1) /\
  decisions (method_block (tRel 2) 1 0) = (false,false,1).
Proof. vm_compute. repeat split; reflexivity. Qed.

Example ordinary_structural :
  obligations rsΣ [add_def] = FixShape.fix_obligation_list rsΣ [add_def].
Proof. vm_compute. reflexivity. Qed.
End AmbientMethod.

(** Re-abstract the list field over an explicit method. Its body reads
    the newly bound list, and the original recursive slot moves under
    the extra binder. Contracting the method restores the size block. *)
Definition wrap_list (d : def sort term) :=
  map_def (@id term)
    (fun body => match body with
     | tLambda n s r A C (tCase ci p x [br]) =>
       tLambda n s r A C (tCase ci p x
         [mk_branch br.(bcontext)
           (tApp (bn "_") sa Sort.type0 roses natT
             (tLambda (bn "xs") sa Sort.type0 roses natT (lift 1 1 br.(bbody))) (tRel 0))])
     | _ => body end) d.

Definition saturated_size := size_with true sizes_def.

Example wrapped_list_rules :
  ListMethod.extra rsΣ [saturated_size] = false /\
  ListMethod.extra rsΣ open_size = true /\
  RecursorView.decision rsΣe [] [wrap_list (size_with true (sizes_with 5 0))] = false /\
  RecursorView.block [wrap_list saturated_size] = [saturated_size] /\
  RecursorView.decision rsΣe [] [wrap_list saturated_size] = true /\
  @guard_obligations RecursorView.checker rsΣe [wrap_list saturated_size] =
    nested_obligations [saturated_size] /\
  RecursorView.block [wrap_list (size_by (tRel 3) false sizes_def)] = open_size /\
  RecursorView.decision rsΣe [vass (bn "step") Sort.type0 (arr natT natT)]
    [wrap_list (size_by (tRel 3) false sizes_def)] = true /\
  @guard_obligations RecursorView.checker rsΣe [wrap_list (size_by (tRel 3) false sizes_def)] =
    MethodStructural.obligations rsΣ open_size.
Proof. vm_compute. repeat split; reflexivity. Qed.

Definition wrapped_cb : constant_body :=
  {| cst_type := size_cb.(cst_type); cst_body := Some (tFix [wrap_list saturated_size] 0);
     cst_universes := Monomorphic_ctx; cst_relevance := Relevant; cst_quot := None;
     cst_height := 0; cst_abbrev := false; cst_opaque := false |}.
Definition wrapped_top := [(size_kn, ConstantDecl wrapped_cb); (add_kn, ConstantDecl add_cb)].
Definition wrapped_env := mk_global_env univs (List.app wrapped_top bottom) Retroknowledge.empty.
Definition wrapped_ext : global_env_ext := (wrapped_env, Monomorphic_ctx).

Example wrapped_guard_in_context :
  let prefix := mk_global_env univs ((add_kn, ConstantDecl add_cb) :: bottom) Retroknowledge.empty in
  RecursorView.decision (prefix, Monomorphic_ctx) [] [wrap_list saturated_size] = true.
Proof. vm_compute. reflexivity. Qed.

Lemma rs_axiom_free : axiom_free rs_bottom.
Proof. apply axiom_freeb_spec. vm_compute. reflexivity. Qed.
End RoseSizeData.

Module RoseSizeGuardTests (Import Z : IZFU).
Module ZC := NoChoice Z.
Module Direct := RecursorDirect.RecursorDirect Z ZC.
Module Plain := Direct.S.P.
Module Import N := Plain.D.
Import RoseSizeData.

(** The generic plain-field theorem cannot justify this example.
    The completed-model argument below covers the actual nested field. *)
Lemma rose_fields_not_plain : ~ environment_constructor_fields rsΣ.
Proof. intros fields. exact (Plain.no_list_field _ _ fields size_nested). Qed.

(** The inductive blocks pass the direct check. *)
Lemma rs_direct_okb : direct_okb rs_bottom = true.
Proof. vm_compute. reflexivity. Qed.
Lemma rs_top_definitions : Forall is_definition top.
Proof. repeat constructor. Qed.

(** The model of the environment with the nested [size], from the
    well-formedness of the inductive part (structural guard) and of the
    whole environment under [list_nested_guard] (run 308: no further
    premise, [nested_list_semantics] being [nested_list_semantics_holds]). *)
Theorem rose_size_model {cf : checker_flags} {gc : GuardChecker} :
  @wf (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker rs_bottom ->
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf list_nested_guard rsΣe ->
  env_model rsΣ.
Proof.
  intros hbot hwf.
  exact (direct_model_guard rsΣe top bottom eq_refl eq_refl hbot rs_axiom_free rs_direct_okb rs_top_definitions hwf).
Qed.

Theorem rose_size_structural_model {cf : checker_flags} {gc : GuardChecker} :
  @wf (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker rs_bottom ->
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf NestedStructural.checker rsΣe ->
  env_model rsΣ.
Proof.
  intros hbot hwf.
  exact (nested_structural_model rsΣe top bottom eq_refl eq_refl hbot rs_axiom_free
    rs_direct_okb rs_top_definitions hwf).
Qed.

(** The original guard supplies the model even though the plain-field
    condition fails for [rose]. The definition in [wrapped_top] still
    contains the explicit application. As above, typing is a premise. *)
Theorem rose_size_recursor_model {cf : checker_flags} {gc : GuardChecker} (em : em_hyp) :
  @wf (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker rs_bottom ->
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf RecursorView.checker wrapped_ext ->
  env_model wrapped_env.
Proof.
  intros hbot hwf.
  have defs : Forall is_definition wrapped_top by repeat constructor.
  exact (Direct.original_recursor_model em wrapped_ext wrapped_top bottom eq_refl eq_refl hbot rs_axiom_free
    rs_direct_okb defs hwf).
Qed.

(** The generic result uses the original checker for the whole environment,
    including the nested declaration. No separate structural prefix or
    plain constructor-field judgment is needed. *)
Theorem rose_size_generic_model {cf : checker_flags} (em : em_hyp)
    (ind : Fold.pair_induction) :
  @wf_ext (@pcuic_positivity_criterion cf RecursorView.checker) cf RecursorView.checker wrapped_ext ->
  @TypingModel cf structural_guard_checker RecursorView.checker wrapped_ext.
Proof.
  intro hwf.
  refine (Direct.original_recursor_generic_model em ind wrapped_ext eq_refl hwf _ _ _).
  - apply axiom_freeb_spec. vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - discriminate.
Qed.

Theorem rose_size_consistency {cf : checker_flags} na s t :
  @wf (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker rs_bottom ->
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf list_nested_guard rsΣe ->
  Sort.is_propositional s = true ->
  @typing cf list_nested_guard rsΣe [] t (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False.
Proof.
  intros hbot hwf hs ht.
  exact (direct_consistency_guard_gen rsΣe top bottom na s t eq_refl eq_refl hbot rs_axiom_free rs_direct_okb rs_top_definitions hwf hs ht).
Qed.
End RoseSizeGuardTests.
