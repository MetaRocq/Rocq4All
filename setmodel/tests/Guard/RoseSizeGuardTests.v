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
    [NestedListGuardDirect] under [nested_list_semantics]; well-formedness
    (the typing of the declarations) is a hypothesis, as in
    [tests-long/TypingEnvModel.v]. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst UnivConstraintType Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification PCUICPositivityDefault.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard.
From MetaRocq.SetModel Require Import NestedMvpElabTests.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ConsistencySpec SupportedDec.
From MetaRocq.SetModel Require Import NestedGuardDirect NestedListGuard NestedListGuardDirect.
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
Definition sizes_def : def sort term :=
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
                 (tApp (bn "_") sa Sort.type0 rose natT (tRel 6) (tRel 1)))
               (tApp (bn "_") sa Sort.type0 roses natT (tRel 3) (tRel 0)) |}]) |}.
Definition size_def : def sort term :=
  {| dname := bn "size"; dtype := tProd (bn "_") sa Sort.type0 rose natT; rarg := 0; dsort := sa;
     dbody := tLambda (bn "t") sa Sort.type0 rose natT
       (tCase (mk_case_info (mkInd rose_kn 0) 0 Relevant)
         {| pparams := []; pindices := []; psort := Sort.type0; puinst := [];
            pcontext := [vass (bn "t") sa rose]; preturn := natT |}
         (tRel 0)
         [{| bcontext := [vass (bn "l") sa roses];
             bbody := tApp (bn "_") Sort.type0 Sort.type0 natT natT natS
               (tApp (bn "_") sa Sort.type0 roses natT (tFix [sizes_def] 0) (tRel 0)) |}]) |}.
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

Lemma rs_axiom_free : axiom_free rs_bottom.
Proof. apply axiom_freeb_spec. vm_compute. reflexivity. Qed.
End RoseSizeData.

Module RoseSizeGuardTests (Import Z : IZFU).
Module ZC := NoChoice Z.
Module Import N := NestedListGuardDirectCore Z ZC.
Import RoseSizeData.

(** The inductive blocks pass the direct check. *)
Lemma rs_direct_okb : direct_okb rs_bottom = true.
Proof. vm_compute. reflexivity. Qed.
Lemma rs_top_definitions : Forall is_definition top.
Proof. repeat constructor. Qed.

(** The model of the environment with the nested [size], from the
    well-formedness of the inductive part (structural guard) and of the
    whole environment under [list_nested_guard]; the one remaining open
    premise is [nested_list_semantics]. *)
Theorem rose_size_model {cf : checker_flags} :
  nested_list_semantics (cf:=cf) ->
  @wf (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker rs_bottom ->
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf list_nested_guard rsΣe ->
  env_model rsΣ.
Proof.
  intros hsem hbot hwf.
  exact (direct_model_guard rsΣe top bottom hsem eq_refl eq_refl hbot rs_axiom_free rs_direct_okb rs_top_definitions hwf).
Qed.

Theorem rose_size_consistency {cf : checker_flags} na s t :
  nested_list_semantics (cf:=cf) ->
  @wf (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker rs_bottom ->
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf list_nested_guard rsΣe ->
  Sort.is_propositional s = true ->
  @typing cf list_nested_guard rsΣe [] t (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False.
Proof.
  intros hsem hbot hwf hs ht.
  exact (direct_consistency_guard_gen rsΣe top bottom na s t hsem eq_refl eq_refl hbot rs_axiom_free rs_direct_okb rs_top_definitions hwf hs ht).
Qed.
End RoseSizeGuardTests.
