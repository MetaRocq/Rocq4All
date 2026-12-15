(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape.
From MetaRocq.SetModel Require Import ModelAxiomDefinitions.
From MetaRocq.Recursion.Specification Require Import ModelPositivitySpecification.
From MetaRocq.Recursion.PositivityCondition.SyntacticPositivity Require Import
  PCUICSyntacticPositivity.
From MetaRocq.SetModel Require Import SupportedDec.

(** * Example (checks the spec predicates, not [wf_ext]): an accessibility
    predicate with [Acc_rect]-style recursion

    Not part of the theorem.  The environment of [nat], [le],
    [AccN (x : nat) : Prop := AccN_intro : (forall y, lt y x -> AccN y) -> AccN x]
    ([Acc] on [lt], [x] a non-uniform parameter, singleton elimination), a
    constant [step] and the constant [AccN_rect_nat] whose body is the
    fixpoint [fix F x (a : AccN x) : nat := match a with AccN_intro h =>
    step x (fun y r => F y (h y r)) end] (the declarations of
    [safechecker/theories/GuardChecker/PCUICStructuralGuardTests.v]) satisfies the
    generic model predicates and [ModelAxiomDefinitions] on environments: [AccN] is a [Finite]
    [prop_block], and the environment satisfies the model restrictions and
    [axiom_free].  The fixpoint passes the recursor-shaped guard: its
    obligations exist.  Its well-formedness ([wf_ext], with the typing of
    every declaration) is not checked here. *)

Definition g_name : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition g_sort := Sort.type0.
Definition g_dummy := tSort Sort.type0.
Definition s0 := Sort.type0.
Definition g_inst : Instance.t := [].

Definition nat_kn : kername := (MPfile ["AccNExample"], "nat").
Definition le_kn : kername := (MPfile ["AccNExample"], "le").
Definition accn_kn : kername := (MPfile ["AccNExample"], "AccN").
Definition step_kn : kername := (MPfile ["AccNExample"], "step").
Definition rect_kn : kername := (MPfile ["AccNExample"], "AccN_rect_nat").

Definition natT := tInd (mkInd nat_kn 0) g_inst [].
Definition succ t := tConstruct (mkInd nat_kn 0) 1 g_inst [t].
Definition leT n m := tInd (mkInd le_kn 0) g_inst [n; m].
Definition ltT y x := leT (succ y) x.
Definition accnT x := tInd (mkInd accn_kn 0) g_inst [x].

(** [nat] with [O] and [S]. *)
Definition nat_block :=
  {| ind_finite := Finite; ind_npars := 0; ind_npars_rec := 0; ind_params := [];
     ind_bodies :=
       [{| ind_name := "nat"; ind_indices := []; ind_sort := s0;
           ind_type := g_dummy; ind_type_sort := Sort.type1; ind_kelim := Some IntoAny;
           ind_ctors :=
             [{| cstr_name := "O"; cstr_args := []; cstr_indices := []; cstr_type := g_dummy; cstr_arity := 0 |};
              {| cstr_name := "S"; cstr_args := [vass g_name s0 natT]; cstr_indices := [];
                 cstr_type := g_dummy; cstr_arity := 1 |}];
           ind_projs := []; ind_relevance := Relevant |}];
     ind_universes := Monomorphic_ctx; ind_variance := None |}.

(** [le (n : nat) : nat -> Prop] with [le_n : le n n] and
    [le_S m : le n m -> le n (S m)]. *)
Definition le_block :=
  {| ind_finite := Finite; ind_npars := 1; ind_npars_rec := 1; ind_params := [vass g_name s0 natT];
     ind_bodies :=
       [{| ind_name := "le"; ind_indices := [vass g_name s0 natT]; ind_sort := sProp;
           ind_type := g_dummy; ind_type_sort := Sort.type1; ind_kelim := Some IntoProp;
           ind_ctors :=
             [{| cstr_name := "le_n"; cstr_args := []; cstr_indices := [tRel 0];
                 cstr_type := g_dummy; cstr_arity := 0 |};
              {| cstr_name := "le_S";
                 cstr_args := [vass g_name sProp (leT (tRel 1) (tRel 0)); vass g_name s0 natT];
                 cstr_indices := [succ (tRel 1)]; cstr_type := g_dummy; cstr_arity := 2 |}];
           ind_projs := []; ind_relevance := Relevant |}];
     ind_universes := Monomorphic_ctx; ind_variance := None |}.

(** The type [forall y, lt y x -> AccN y] of the argument of [AccN_intro],
    [x] being [tRel 0]. *)
Definition accn_argT :=
  tProd g_name s0 sProp natT (tProd g_name sProp sProp (ltT (tRel 0) (tRel 1)) (accnT (tRel 1))).

Definition accn_block :=
  {| ind_finite := Finite; ind_npars := 1; ind_npars_rec := 0; ind_params := [vass g_name s0 natT];
     ind_bodies :=
       [{| ind_name := "AccN"; ind_indices := []; ind_sort := sProp;
           ind_type := g_dummy; ind_type_sort := Sort.type1; ind_kelim := Some IntoAny;
           ind_ctors :=
             [{| cstr_name := "AccN_intro"; cstr_args := [vass g_name sProp accn_argT];
                 cstr_indices := []; cstr_type := g_dummy; cstr_arity := 1 |}];
           ind_projs := []; ind_relevance := Relevant |}];
     ind_universes := Monomorphic_ctx; ind_variance := None |}.

Definition lam_s sA A t := tLambda g_name sA g_sort A g_dummy t.
Definition app_s s u v := tApp g_name g_sort s g_dummy g_dummy u v.

(** [step x rec := match x with O => O | S k => S (rec k (le_n (S k))) end]. *)
Definition step_type :=
  tProd g_name s0 s0 natT
    (tProd g_name s0 s0 (tProd g_name s0 s0 natT (tProd g_name sProp s0 (ltT (tRel 0) (tRel 1)) natT))
       natT).
Definition step_decl :=
  {| cst_type := step_type;
     cst_body := Some (lam_s s0 natT (lam_s s0 g_dummy
       (tCase (mk_case_info (mkInd nat_kn 0) 0 Relevant)
          {| pparams := []; pindices := []; psort := s0; puinst := g_inst;
             pcontext := [vass g_name g_sort g_dummy]; preturn := g_dummy |} (tRel 1)
          [mk_branch [] (tConstruct (mkInd nat_kn 0) 0 g_inst []);
           mk_branch [vass g_name g_sort natT]
             (succ (app_s s0 (app_s s0 (tRel 1) (tRel 0))
                      (tConstruct (mkInd le_kn 0) 0 g_inst [succ (tRel 0)])))])));
     cst_universes := Monomorphic_ctx; cst_relevance := Relevant; cst_quot := None |}.

(** The body of the branch for [AccN_intro h]: [h] is [tRel 0], [a] is
    [tRel 1], [x] is [tRel 2] and [AccN_rect_nat] is [tRel 3]; under
    [fun y r], [r] is [tRel 0] and [y] is [tRel 1]. *)
Definition accn_branch :=
  app_s s0 (app_s s0 (tConst step_kn []) (tRel 2))
    (lam_s s0 natT (lam_s sProp (ltT (tRel 0) (tRel 3))
       (app_s s0 (app_s s0 (tRel 5) (tRel 1)) (app_s sProp (app_s sProp (tRel 2) (tRel 1)) (tRel 0))))).

Definition rect_type := tProd g_name s0 s0 natT (tProd g_name sProp s0 (accnT (tRel 0)) natT).

Definition accn_rect_nat :=
  [{| dname := g_name; dsort := s0; rarg := 1; dtype := rect_type;
      dbody := lam_s s0 natT (lam_s sProp (accnT (tRel 0))
        (tCase (mk_case_info (mkInd accn_kn 0) 1 Relevant)
           {| pparams := [tRel 1]; pindices := []; psort := s0; puinst := g_inst;
              pcontext := [vass g_name sProp g_dummy]; preturn := natT |} (tRel 0)
           [mk_branch [vass g_name sProp g_dummy] accn_branch])) |}].

Definition rect_decl :=
  {| cst_type := rect_type; cst_body := Some (tFix accn_rect_nat 0);
     cst_universes := Monomorphic_ctx; cst_relevance := Relevant; cst_quot := None |}.

Definition accn_env : global_env :=
  add_global_decl (add_global_decl (add_global_decl (add_global_decl (add_global_decl empty_global_env
    (nat_kn, InductiveDecl nat_block)) (le_kn, InductiveDecl le_block)) (accn_kn, InductiveDecl accn_block))
    (step_kn, ConstantDecl step_decl)) (rect_kn, ConstantDecl rect_decl).

(** [AccN] is a [Finite] block of propositions with singleton elimination,
    so a [prop_block] (before, [prop_block] asked [ind_finite <> Finite]). *)
Example accn_finite : accn_block.(ind_finite) = Finite.
Proof. reflexivity. Qed.

Example accn_prop_block : prop_block accn_kn accn_block.
Proof. repeat constructor. Qed.

Example le_prop_block : prop_block le_kn le_block.
Proof. repeat constructor. Qed.

Example nat_rel_block : rel_block nat_kn nat_block.
Proof. repeat constructor. Qed.

Example accn_env_axiom_free : axiom_free accn_env.
Proof. repeat constructor; cbn; intros _; discriminate. Qed.

Example accn_env_safe_axioms : safe_axioms accn_env.
Proof. repeat split; intros h; discriminate h. Qed.

(** The fixpoint passes the recursor-shaped guard; [x] is taken as an
    index (no parameter of [AccN] is uniform). *)
Example accn_rect_nat_guard : FixShape.fix_obligations accn_env accn_rect_nat <> None.
Proof. vm_compute. discriminate. Qed.

Example accn_uniform_prefix : FixShape.uniform_prefix accn_kn accn_block = 0.
Proof. vm_compute. reflexivity. Qed.

(** A block in [Type] with a non-uniform parameter,
    [T (n : nat) : Set := leaf : T n | node : T (S n) -> T n]: the recursive
    argument of [node] is at the parameter [S n], so [T] is a [rel_block]
    only since [rec_args_ok] no longer asks the block's own parameters. *)
Definition nu_kn : kername := (MPfile ["AccNExample"], "T").
Definition nuT n := tInd (mkInd nu_kn 0) g_inst [n].

Definition nu_block :=
  {| ind_finite := Finite; ind_npars := 1; ind_npars_rec := 0; ind_params := [vass g_name s0 natT];
     ind_bodies :=
       [{| ind_name := "T"; ind_indices := []; ind_sort := s0;
           ind_type := g_dummy; ind_type_sort := Sort.type1; ind_kelim := Some IntoAny;
           ind_ctors :=
             [{| cstr_name := "leaf"; cstr_args := []; cstr_indices := []; cstr_type := g_dummy; cstr_arity := 0 |};
              {| cstr_name := "node"; cstr_args := [vass g_name s0 (nuT (succ (tRel 0)))]; cstr_indices := [];
                 cstr_type := g_dummy; cstr_arity := 1 |}];
           ind_projs := []; ind_relevance := Relevant |}];
     ind_universes := Monomorphic_ctx; ind_variance := None |}.

Example nu_rec_args_ok : rec_args_ok nu_kn [] (List.rev (vass g_name s0 (nuT (succ (tRel 0))) :: [])).
Proof. vm_compute. reflexivity. Qed.

Example nu_rel_block : rel_block nu_kn nu_block.
Proof. repeat constructor. Qed.

(** A mutual block in [Type] whose types are in different universes,
    [A : Type@{1} := a0 : A | a1 : B -> A with B : Set := b0 : B | b1 : B -> B]:
    a [rel_block] only since [rel_block] no longer asks the types of a
    block to share a sort. *)
Definition mu_kn : kername := (MPfile ["AccNExample"], "A").
Definition muA := tInd (mkInd mu_kn 0) g_inst [].
Definition muB := tInd (mkInd mu_kn 1) g_inst [].

Definition mu_block :=
  {| ind_finite := Finite; ind_npars := 0; ind_npars_rec := 0; ind_params := [];
     ind_bodies :=
       [{| ind_name := "A"; ind_indices := []; ind_sort := Sort.type1;
           ind_type := g_dummy; ind_type_sort := Sort.type1; ind_kelim := Some IntoAny;
           ind_ctors :=
             [{| cstr_name := "a0"; cstr_args := []; cstr_indices := []; cstr_type := g_dummy; cstr_arity := 0 |};
              {| cstr_name := "a1"; cstr_args := [vass g_name s0 muB]; cstr_indices := [];
                 cstr_type := g_dummy; cstr_arity := 1 |}];
           ind_projs := []; ind_relevance := Relevant |};
        {| ind_name := "B"; ind_indices := []; ind_sort := s0;
           ind_type := g_dummy; ind_type_sort := Sort.type1; ind_kelim := Some IntoAny;
           ind_ctors :=
             [{| cstr_name := "b0"; cstr_args := []; cstr_indices := []; cstr_type := g_dummy; cstr_arity := 0 |};
              {| cstr_name := "b1"; cstr_args := [vass g_name s0 muB]; cstr_indices := [];
                 cstr_type := g_dummy; cstr_arity := 1 |}];
           ind_projs := []; ind_relevance := Relevant |}];
     ind_universes := Monomorphic_ctx; ind_variance := None |}.

Example mu_sorts_differ :
  map ind_sort mu_block.(ind_bodies) = [Sort.type1; Sort.type0].
Proof. reflexivity. Qed.

Example mu_rel_block : rel_block mu_kn mu_block.
Proof. repeat constructor. Qed.

(** Extend the environment with both supported blocks. *)
Definition widen_env : global_env :=
  add_global_decl (add_global_decl accn_env (nu_kn, InductiveDecl nu_block)) (mu_kn, InductiveDecl mu_block).

(** These fixtures test syntax and model restrictions, not declaration typing.
    Rebuild constructor types from their telescope metadata for the Boolean checker. *)
Definition complete_constructor kn mib i ctor :=
  {| cstr_name := ctor.(cstr_name); cstr_args := ctor.(cstr_args);
     cstr_indices := ctor.(cstr_indices);
     cstr_type := it_mkProd_or_LetIn (ctor.(cstr_args) ++ mib.(ind_params)) Sort.type0
       (tInd (mkInd kn i) (abstract_ind_instance mib) ctor.(cstr_indices));
     cstr_arity := ctor.(cstr_arity) |}.
Definition complete_component kn mib i component :=
  {| ind_name := component.(ind_name); ind_indices := component.(ind_indices);
     ind_sort := component.(ind_sort); ind_type := component.(ind_type);
     ind_type_sort := component.(ind_type_sort); ind_kelim := component.(ind_kelim);
     ind_ctors := map (complete_constructor kn mib i) component.(ind_ctors);
     ind_projs := component.(ind_projs); ind_relevance := component.(ind_relevance) |}.
Definition complete_block kn mib :=
  {| ind_finite := mib.(ind_finite); ind_npars := mib.(ind_npars);
     ind_npars_rec := mib.(ind_npars_rec); ind_params := mib.(ind_params);
     ind_bodies := mapi (complete_component kn mib) mib.(ind_bodies);
     ind_universes := mib.(ind_universes); ind_variance := mib.(ind_variance) |}.
Definition fixture_positive kn mib := check_syntactic_positivity kn (complete_block kn mib).
Example nat_positive : fixture_positive nat_kn nat_block = true.
Proof. vm_compute. reflexivity. Qed.
Example le_positive : fixture_positive le_kn le_block = true.
Proof. vm_compute. reflexivity. Qed.
Example accn_positive : fixture_positive accn_kn accn_block = true.
Proof. vm_compute. reflexivity. Qed.
Example nu_positive : fixture_positive nu_kn nu_block = true.
Proof. vm_compute. reflexivity. Qed.
Example mu_positive : fixture_positive mu_kn mu_block = true.
Proof. vm_compute. reflexivity. Qed.

Example accn_sprop_elimination : sprop_elim_proofs accn_block.
Proof. repeat constructor; intros; discriminate. Qed.
Example nu_sprop_elimination : sprop_elim_proofs nu_block.
Proof. repeat constructor; intros; discriminate. Qed.
Example mu_sprop_elimination : sprop_elim_proofs mu_block.
Proof. repeat constructor; intros; discriminate. Qed.

Example accn_model_restrictions : model_inductive_restrictionsb accn_env = true.
Proof. vm_compute. reflexivity. Qed.
Example widened_model_restrictions : model_inductive_restrictionsb widen_env = true.
Proof. vm_compute. reflexivity. Qed.

(** Even constructor-free blocks are checked, including the indices of
    components other than the first one. *)
Definition telescope_test_let := vdef g_name s0 (tSort Sort.sProp) g_dummy.

Definition empty_test_component name indices : one_inductive_body :=
  {| ind_name := name; ind_indices := indices; ind_sort := s0;
     ind_type := g_dummy; ind_type_sort := Sort.type1; ind_kelim := Some IntoAny;
     ind_ctors := []; ind_projs := []; ind_relevance := Relevant |}.

Definition telescope_test_block params second_indices : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 0; ind_npars_rec := 0;
     ind_params := params;
     ind_bodies := [empty_test_component "first" []; empty_test_component "second" second_indices];
     ind_universes := Monomorphic_ctx; ind_variance := None |}.

Example empty_block_let_free :
  check_syntactic_positivity nat_kn (telescope_test_block [] []) = true.
Proof. reflexivity. Qed.

Example empty_block_parameter_let :
  check_syntactic_positivity nat_kn (telescope_test_block [telescope_test_let] []) = false.
Proof. reflexivity. Qed.

Example empty_block_second_component_index_let :
  check_syntactic_positivity nat_kn (telescope_test_block [] [telescope_test_let]) = false.
Proof. reflexivity. Qed.
