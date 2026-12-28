(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames.
From MetaRocq.Template Require Ast.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICTelescopeType PCUICReflect.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuardTests.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateDirectEnvCheck
  TemplateConversionFoundations.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SetModel Require Import ReadbackEnvironment NestedCertificate StagedReadback
  RecursorView CandidateTyping ScopedDescent StreamGuard.
Import TemplateConversionContexts.

Module EnvironmentTests.
Module R := ReadbackEnvironment.
Module E := Ast.Env.
Local Existing Instance sprop_checker_flags.
Local Instance gc : GuardChecker := NestedCertificate.policy (fun _ _ => False).

Definition field := vass g_name g_sort natT.
Definition ctor_at (n : ident) args : constructor_body :=
  {| cstr_name := n; cstr_args := args; cstr_indices := [];
     cstr_type := it_mkProd_or_LetIn args g_sort natT;
     cstr_arity := context_assumptions args |}.
Definition numbers := block_with
  {| ind_name := "nat"; ind_indices := []; ind_sort := g_sort; ind_type := tSort g_sort;
     ind_type_sort := Sort.super g_sort; ind_kelim := Some IntoAny;
     ind_ctors := [ctor_at "O" []; ctor_at "S" [field]];
     ind_projs := []; ind_relevance := Relevant |}.
Definition raw := trans_global_decl nat_kn (InductiveDecl numbers).
Definition u := empty_global_env.(universes).
Definition r := empty_global_env.(retroknowledge).
Definition cache := match raw with
  | Some d => R.extend StagedReadback.decision u r [] nat_kn d
  | None => []
  end.

Example cache_successor : (cache == [(nat_kn,InductiveDecl numbers)]) = true.
Proof. vm_compute. reflexivity. Qed.

Definition arm := case_nat_at
  {| puinst := g_inst; pparams := []; pindices := []; psort := g_sort;
     pcontext := [field]; preturn := natT |} (tRel 0).
Definition chain i := fix1 0 (tLambda g_name g_sort g_sort natT natT
  (arm (arm (tApp g_name g_sort g_sort natT natT (tRel 3) (tRel i))))).
Definition inputs := match raw with Some d => [(nat_kn,d)] | None => [] end.
(** The constructor context is newest first.  The tail therefore
    refers past the head to the coinductive declaration. *)
Definition stream_kn : kername := (MPfile ["StructuralGuard"], "Stream").
Definition stream_ind := mkInd stream_kn 0.
Definition stream_type := tInd stream_ind [] [].
Definition streams : mutual_inductive_body :=
  let args := [vass g_name g_sort stream_type; field] in
  let c := {| cstr_name := "Cons"; cstr_args := args; cstr_indices := [];
    cstr_type := it_mkProd_or_LetIn args g_sort stream_type; cstr_arity := 2 |} in
  let b := {| ind_name := "Stream"; ind_indices := []; ind_sort := g_sort;
    ind_type := tSort g_sort; ind_type_sort := Sort.super g_sort;
    ind_kelim := Some IntoAny; ind_ctors := [c]; ind_projs := [];
    ind_relevance := Relevant |} in
  {| ind_finite := CoFinite; ind_npars := 0; ind_npars_rec := 0;
     ind_params := []; ind_bodies := [b]; ind_universes := Monomorphic_ctx;
     ind_variance := None |}.
Definition stream_stage := stage_completed
  (match trans_global_decl stream_kn (InductiveDecl streams) with
   | Some d => (stream_kn,d) :: inputs | None => [] end).
Definition stream_cons h t := Ast.tApp (Ast.tConstruct stream_ind 0 []) [h;t].
Definition raw_stream := Ast.tInd stream_ind [].
Definition raw_nat := Ast.tInd (mkInd nat_kn 0) [].
Definition repeat_member h tail :=
  TemplateBasicAst.mkdef Ast.term g_name (Ast.tProd g_name raw_nat raw_stream)
    (Ast.tLambda g_name raw_nat (stream_cons h tail)) 1.
Definition repeat_tail := Ast.tApp (Ast.tRel 1) [Ast.tRel 0].
Definition repeated := repeat_member (Ast.tRel 0) repeat_tail.
Example repeat_prefix x n :
  StreamGuard.prefix stream_stage n (Ast.mkApps (Ast.tCoFix [repeated] 0) [x]).
Proof.
  apply StreamGuard.productive; [vm_compute; reflexivity|now exists x].
Qed.

Example reject_bad_streams :
  StreamGuard.check stream_stage [repeat_member repeat_tail repeat_tail] = false /\
  StreamGuard.check stream_stage [repeat_member (Ast.tRel 0) (Ast.tRel 1)] = false /\
  StreamGuard.check (stage_completed inputs) [repeated] = false.
Proof. vm_compute. repeat split. Qed.

Definition accepts ds i := R.guard StagedReadback.decision ds u Monomorphic_ctx r
  (stage_completed inputs) false [] (map template_erased_definition (chain i)).

Example needs_prefix : accepts [] 0 = false /\ accepts cache 0 = true.
Proof. vm_compute. split; reflexivity. Qed.

Example nondecreasing : accepts cache 2 = false.
Proof. vm_compute. reflexivity. Qed.

(** In the zero branch the two innermost binders are the argument
    and the recursive function. The next one is the captured variable. *)
Definition capture base i := fix1 0 (tLambda g_name g_sort g_sort natT natT
  (tCase (mk_case_info (mkInd nat_kn 0) 0 Relevant)
    {| puinst := g_inst; pparams := []; pindices := []; psort := g_sort;
       pcontext := [field]; preturn := natT |} (tRel 0)
    [mk_branch [] base; mk_branch [field]
      (tApp g_name g_sort g_sort natT natT (tRel 2) (tRel i))])).
Definition accepts_in Γ mf := R.guard StagedReadback.decision cache u Monomorphic_ctx r
  (stage_completed inputs) false (trans_local Γ)
  (map template_erased_definition mf).
Definition captured Γ base i := accepts_in Γ (capture base i).
Definition arrow := tProd g_name g_sort g_sort natT natT.
Definition method := vass g_name g_sort arrow.
Definition use_method := tApp g_name g_sort g_sort natT natT (tRel 2) zero.

Definition apply_nat f a := tApp g_name g_sort g_sort natT natT f a.

Definition direct_scan i :=
  ScopedDescent.test 0 (stage_completed inputs)
    (map template_erased_definition (capture zero i)).
Example checked_descent : direct_scan 0 = true /\ direct_scan 1 = false.
Proof. vm_compute. split; reflexivity. Qed.

(** A curried function recurses on its first argument. The extra
    lambda shifts that argument to index 1 in the scrutinee and index
    2 under the successor branch. Only the predecessor is smaller. *)
Definition curried_scan scrutinee actual :=
  let step := apply_nat
    (tApp g_name g_sort g_sort natT arrow (tRel 3) (tRel actual)) (tRel 1) in
  let d := {| dname := g_name; rarg := 0; dsort := g_sort;
              dtype := tProd g_name g_sort g_sort natT arrow;
              dbody := tLambda g_name g_sort g_sort natT arrow
                (tLambda g_name g_sort g_sort natT natT
                  (case_nat_at (pred_of nat_kn) (tRel scrutinee) step)) |} in
  ScopedDescent.test 0 (stage_completed inputs) [template_erased_definition d].

Example curried_descent :
  curried_scan 1 0 = true /\ curried_scan 1 2 = false /\ curried_scan 0 0 = false.
Proof. vm_compute. repeat split. Qed.

(** The fixed parameter is captured by the alias. Under the successor
    binder, 0 denotes the predecessor, 1 the alias and 2 the major. *)
Definition through_alias i : mfixpoint :=
  [{| dname := g_name; rarg := 1; dsort := g_sort;
      dtype := tProd g_name g_sort g_sort natT arrow;
      dbody := tLambda g_name g_sort g_sort natT arrow
        (tLambda g_name g_sort g_sort natT natT
          (tLetIn g_name g_sort
            (tApp g_name g_sort g_sort natT arrow (tRel 2) (tRel 1)) arrow
            (case_nat_at (pred_of nat_kn) (tRel 1)
              (tConstruct (mkInd nat_kn 0) 1 g_inst [apply_nat (tRel 1) (tRel i)]))
            natT)) |}].

Definition alias_scan i :=
  ScopedDescent.test 0 (stage_completed inputs)
    (ScopedDescent.view (map template_erased_definition (through_alias i))).

Example alias_descent : alias_scan 0 = true /\ alias_scan 2 = false.
Proof. vm_compute. split; reflexivity. Qed.

(** The guard inspects the method applied to the predecessor. Validation
    still checks the original application, including its type. *)
Definition wrapped i := fix1 0 (tLambda g_name g_sort g_sort natT natT
  (arm (apply_nat (tLambda g_name g_sort g_sort natT natT
    (apply_nat (tRel 3) (tRel 0))) (tRel i)))).
Definition wrapped_guard i :=
  R.guard (gc:=RecursorView.checker) RecursorView.decision cache u Monomorphic_ctx r
    (stage_completed inputs) false [] (map template_erased_definition (wrapped i)).

Example method_descent : wrapped_guard 0 = true /\ wrapped_guard 1 = false.
Proof. vm_compute. split; reflexivity. Qed.

(** An indexed motive applied to an index and a scrutinee needs two
    beta steps. The first step reduces the head of the outer application. *)
Definition two_arguments :=
  let v := Sort.super g_sort in
  let family := tProd g_name g_sort v natT (tSort g_sort) in
  let w := Sort.sort_of_product g_sort v in
  let motive := tLambda g_name g_sort w natT family
    (tLambda g_name g_sort v natT (tSort g_sort) natT) in
  tApp g_name g_sort v natT (tSort g_sort)
    (tApp g_name g_sort w natT family motive zero) zero.
Definition compare_motive := CandidateTyping.compatible
  (mk_global_env u cache r,Monomorphic_ctx) [] two_arguments.

Example indexed_conversion : compare_motive natT = true /\ compare_motive arrow = false.
Proof. vm_compute. split; reflexivity. Qed.

(** A binder name may differ from the signature. Relevance and the
    argument types and arity of a saturated constructor still matter. *)
Local Definition check_annotation := CandidateTyping.body (mk_global_env u cache r, Monomorphic_ctx) 8 [].
Local Definition named_id :=
  tLambda {| binder_name := nNamed "x"; binder_relevance := Relevant |}
    g_sort g_sort natT natT (tRel 0).

Example named_argument :
  check_annotation named_id arrow = true /\
  check_annotation named_id
    (tProd {| binder_name := nAnon; binder_relevance := Irrelevant |}
      g_sort g_sort natT natT) = false.
Proof. vm_compute. split; reflexivity. Qed.

Example successor_arguments :
  let check xs := check_annotation (tConstruct (mkInd nat_kn 0) 1 g_inst xs) natT in
  check [zero] = true /\ check [named_id] = false /\
  check [] = false /\ check [zero; zero] = false.
Proof. vm_compute. repeat split. Qed.

(** Two successive matches, followed by applying the captured method
    to the result of the recursive call. *)
Definition nested_method i := fix1 0 (tLambda g_name g_sort g_sort natT natT
  (arm (arm (apply_nat (tRel 4) (apply_nat (tRel 3) (tRel i)))))).

Example nested_capture : accepts_in [method] (nested_method 0) = true.
Proof. vm_compute. reflexivity. Qed.

Example wrong_nested_capture : accepts_in [field] (nested_method 0) = false.
Proof. vm_compute. reflexivity. Qed.

Example outer_variable : captured [field] (tRel 2) 0 = true.
Proof. vm_compute. reflexivity. Qed.

Example outer_function : captured [method] use_method 0 = true.
Proof. vm_compute. reflexivity. Qed.

Example second_variable : captured [method; field] (tRel 3) 0 = true.
Proof. vm_compute. reflexivity. Qed.

Example swapped_variables : captured [field; method] (tRel 3) 0 = false.
Proof. vm_compute. reflexivity. Qed.

Example let_variable : captured [vdef g_name g_sort zero natT] (tRel 2) 0 = true.
Proof. vm_compute. reflexivity. Qed.

Example missing_variable : captured [] (tRel 2) 0 = false.
Proof. vm_compute. reflexivity. Qed.

Example wrong_type : captured [method] (tRel 2) 0 = false.
Proof. vm_compute. reflexivity. Qed.

Example captured_nondecreasing : captured [field] (tRel 2) 1 = false.
Proof. vm_compute. reflexivity. Qed.

Definition name : kername := (MPfile ["StructuralGuard"], "chain").
Definition definition ty body : constant_body :=
  {| cst_type := ty; cst_body := Some body;
     cst_universes := Monomorphic_ctx; cst_relevance := Relevant; cst_quot := None;
     cst_height := 1; cst_abbrev := false; cst_opaque := false |}.
Definition named ty body := (name,E.ConstantDecl (trans_constant_body (definition ty body))).
Definition constant i := named arrow (tFix (chain i) 0).
Definition environment i := direct_prefix u r (constant i :: inputs).
(** Extract the partial computations to exercise the entire fold. *)
Definition run i := R.run (fun _ _ => False) (environment i).
Definition duplicate i := R.run (fun _ _ => False)
  (direct_prefix u r (constant i :: constant i :: inputs)).
Definition forward_reference i := R.run (fun _ _ => False)
  (direct_prefix u r (inputs ++ [constant i])).
Definition check_body ty body := R.run (fun _ _ => False)
  (direct_prefix u r (named ty body :: inputs)).
Definition enclosing_run A mf := check_body (tProd g_name g_sort g_sort A arrow)
  (tLambda g_name g_sort g_sort A arrow (tFix mf 0)).
Definition let_run i := check_body arrow
  (tLetIn g_name g_sort zero natT (tFix (capture (tRel 2) i) 0) arrow).
Definition two_run i :=
  let ty := tProd g_name g_sort g_sort arrow arrow in
  check_body (tProd g_name g_sort g_sort natT ty)
    (tLambda g_name g_sort g_sort natT ty
      (tLambda g_name g_sort g_sort arrow arrow (tFix (capture (tRel 3) i) 0))).
Definition variable_run i := enclosing_run natT (capture (tRel 2) i).
Definition method_run i := enclosing_run arrow (capture use_method i).
Definition mismatch_run i := enclosing_run arrow (capture (tRel 2) i).
Definition nested_run i := enclosing_run arrow (nested_method i).
(** The parameter and index are both natural numbers. The constructor
    uses its field as the index, under the parameter binder. *)
Definition family_kn : kername := (MPfile ["StructuralGuard"], "Family").
Definition record_kn : kername := (MPfile ["StructuralGuard"], "Box").
Definition family kn (idx : context) xs projs finite : mutual_inductive_body :=
  let args := [vass {| binder_name := nNamed "get"; binder_relevance := Relevant |} g_sort natT] in
  let ty := tInd (mkInd kn 0) [] (tRel 1 :: xs) in
  let c := {| cstr_name := "make"; cstr_args := args; cstr_indices := xs;
    cstr_type := it_mkProd_or_LetIn [field] (it_sort_of_prod args g_sort)
      (it_mkProd_or_LetIn args g_sort ty); cstr_arity := 1 |} in
  let b := {| ind_name := kn.2; ind_indices := idx; ind_sort := g_sort;
    ind_type := ind_arity [field] idx g_sort; ind_type_sort := ind_arity_sort [field] idx g_sort;
    ind_kelim := Some IntoAny; ind_ctors := [c]; ind_projs := projs; ind_relevance := Relevant |} in
  {| ind_finite := finite; ind_npars := 1; ind_npars_rec := 1;
     ind_params := [field]; ind_bodies := [b]; ind_universes := Monomorphic_ctx;
     ind_variance := None |}.

Definition indexed := family family_kn [field] [tRel 0] [] Finite.
Definition record := family record_kn [] []
  [{| proj_name := "get"; proj_type := natT; proj_sort := g_sort; proj_relevance := Relevant |}]
  BiFinite.
Definition add kn md := match trans_global_decl kn (InductiveDecl md) with
  | Some d => R.extend StagedReadback.decision u r cache kn d
  | None => cache end.
Example indexed_cache : (add family_kn indexed == (family_kn,InductiveDecl indexed) :: cache) = true.
Proof. vm_compute. reflexivity. Qed.
Example record_cache : (add record_kn record == (record_kn,InductiveDecl record) :: cache) = true.
Proof. vm_compute. reflexivity. Qed.

Definition alias T := vdef g_name (Sort.super g_sort) T (tSort g_sort).
Definition via_alias := vass g_name g_sort (tRel 0).
Example aliased : captured [via_alias; alias natT] (tRel 2) 0 = true.
Proof. vm_compute. reflexivity. Qed.
Example alias_chain : captured [via_alias; alias (tRel 0); alias natT] (tRel 2) 0 = true.
Proof. vm_compute. reflexivity. Qed.
Example wrong_alias : captured [via_alias; alias arrow] (tRel 2) 0 = false.
Proof. vm_compute. reflexivity. Qed.

(** Resolve a local alias under the product binder of a captured method. *)
Definition via_product := tProd g_name g_sort g_sort (tRel 0) (tRel 1).
Example alias_under_product :
  captured [vass g_name g_sort via_product; alias natT] use_method 0 = true.
Proof. vm_compute. reflexivity. Qed.
Example wrong_alias_under_product :
  captured [vass g_name g_sort via_product; alias arrow] use_method 0 = false.
Proof. vm_compute. reflexivity. Qed.
Definition product_run i := check_body (tProd g_name g_sort g_sort arrow arrow)
  (tLetIn g_name (Sort.super g_sort) natT (tSort g_sort)
    (tLambda g_name g_sort g_sort via_product arrow (tFix (capture use_method i) 0))
    (tProd g_name g_sort g_sort via_product arrow)).
Definition alias_run i := check_body (tProd g_name g_sort g_sort natT arrow)
  (tLetIn g_name (Sort.super g_sort) natT (tSort g_sort)
    (tLambda g_name g_sort g_sort (tRel 0) arrow (tFix (capture (tRel 2) i) 0))
    (tProd g_name g_sort g_sort (tRel 0) arrow)).
Definition family_run kn md ty body :=
  let ds := match trans_global_decl kn (InductiveDecl md) with
    | Some d => (kn,d) :: inputs | None => inputs end in
  R.run (fun _ _ => False) (direct_prefix u r (named ty body :: ds)).
Definition box_ind := mkInd record_kn 0.
Definition boxT := tInd box_ind [] [zero].
Definition get n := tProj {| proj_ind := box_ind; proj_npars := 1; proj_arg := n |}
  [] [zero] g_sort (tRel 2).
Definition record_run n := family_run record_kn record (tProd g_name g_sort g_sort boxT arrow)
  (tLambda g_name g_sort g_sort boxT arrow (tFix (capture (get n) 0) 0)).
Definition indexed_run i :=
  let I := tInd (mkInd family_kn 0) [] [zero;zero] in
  let F := tProd g_name g_sort g_sort I natT in
  let T := tProd g_name g_sort g_sort I arrow in
  family_run family_kn indexed (tProd g_name g_sort g_sort F T)
    (tLambda g_name g_sort g_sort F T (tLambda g_name g_sort g_sort I arrow
      (tFix (capture (tApp g_name g_sort g_sort I natT (tRel 3) (tRel 2)) i) 0))).
(** A later fixpoint can use a previously checked recursive constant. *)
Definition helper_kn : kername := (MPfile ["StructuralGuard"], "helper").
Definition helper := (helper_kn, (constant 0).2).
Definition call := apply_nat (tConst helper_kn []) zero.
Definition helper_run i := R.run (fun _ _ => False)
  (direct_prefix u r (named arrow (tFix (capture call i) 0) :: helper :: inputs)).
Definition missing_helper i := check_body arrow (tFix (capture call i) 0).
End EnvironmentTests.
