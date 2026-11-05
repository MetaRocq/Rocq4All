(* Distributed under the terms of the MIT license. *)
(** Native end-to-end regressions for declaration and environment checking.
    These exercise the extracted API; they do not assert global termination. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateNestedKernelEnvironment TemplateDirectInductiveTests
 TemplateDirectArityTests TemplateDirectDeclarationTests TemplateDirectBlockConstructors
 TemplateConstructorReadback TemplateConversion TemplateDirectEnvCheck.

Definition nested_env_box_kn := declaration_test_kn "nested_box".
Definition nested_env_tree_kn := declaration_test_kn "nested_tree".
Definition nested_env_box t := Ast.mkApps (Ast.tInd(mkInd nested_env_box_kn 0) []) [t].
Definition nested_env_self i := Ast.tInd(mkInd nested_env_tree_kn i) [].
Definition nested_env_ctor kn ninds i params fields :=
 direct_abstract_constructor kn ninds #|params| []
   {| Ast.Env.cstr_name:="make"; Ast.Env.cstr_args:=fields; Ast.Env.cstr_indices:=[];
      Ast.Env.cstr_type:=TemplateConstructorReadback.template_constructor_type kn i [] params fields [];
      Ast.Env.cstr_arity:=template_assumptions fields |}.
Definition nested_env_body params ctors : Ast.Env.one_inductive_body :=
 {| Ast.Env.ind_name:="nested"; Ast.Env.ind_indices:=[]; Ast.Env.ind_sort:=Sort.type0;
    Ast.Env.ind_type:=template_products params (Ast.tSort Sort.type0);
    Ast.Env.ind_kelim:=IntoAny; Ast.Env.ind_ctors:=ctors; Ast.Env.ind_projs:=[];
    Ast.Env.ind_relevance:=Relevant |}.
Definition nested_env_box_block := arity_test_block arity_test_param 1
 [nested_env_body arity_test_param [nested_env_ctor nested_env_box_kn 1 0 arity_test_param
   [Ast.Env.vass declaration_test_name (Ast.tRel 0)]]].
Definition nested_env_tree_body ninds i field := nested_env_body []
 [nested_env_ctor nested_env_tree_kn ninds i [] [Ast.Env.vass declaration_test_name field]].
Definition nested_env_with bodies := inductive_test_environment
 [(nested_env_tree_kn,Ast.Env.InductiveDecl(arity_test_block [] 0 bodies));
  (nested_env_box_kn,Ast.Env.InductiveDecl nested_env_box_block)].
Definition nested_env_positive := nested_env_with
 [nested_env_tree_body 1 0 (nested_env_box(nested_env_self 0))].
Definition nested_env_repeated := nested_env_with
 [nested_env_tree_body 1 0 (nested_env_box(nested_env_box(nested_env_self 0)))].
Definition nested_env_negative := nested_env_with
 [nested_env_tree_body 1 0 (nested_env_box(Ast.tProd declaration_test_name (nested_env_self 0) (nested_env_self 0)))].
Definition nested_env_bad_type := nested_env_with
 [nested_env_tree_body 1 0 (Ast.mkApps (Ast.tInd(mkInd nested_env_box_kn 0) []) [])].
Definition nested_env_mutual := nested_env_with
 [nested_env_tree_body 2 0 (nested_env_box(nested_env_self 1));
  nested_env_tree_body 2 1 (nested_env_box(nested_env_self 0))].
Definition nested_env_run := @run_template_nested_kernel_environment
 inductive_test_template_guard false.

(** The recursive container uses q:P where its formal proof parameter is p:P.
    Instantiating p with [proof_intro Tree] forces the abstraction prefix to
    include that proof parameter. Acceptance therefore needs typed proof
    irrelevance, not syntactic identity or proof-body reduction. *)
Definition nested_env_proof_name :=
 {| binder_name := nNamed "proof"; binder_relevance := Irrelevant |}.
Definition nested_env_proof_kn := declaration_test_kn "nested_proof".
Definition nested_env_proof_type := Ast.tInd (mkInd nested_env_proof_kn 0) [].
Definition nested_env_proof_block := arity_test_block [] 0
 [{| Ast.Env.ind_name := "proof"; Ast.Env.ind_indices := []; Ast.Env.ind_sort := Sort.sSProp;
     Ast.Env.ind_type := Ast.tSort Sort.sSProp; Ast.Env.ind_kelim := IntoSProp;
     Ast.Env.ind_ctors := [nested_env_ctor nested_env_proof_kn 1 0 []
       [Ast.Env.vass declaration_test_name (Ast.tSort Sort.type0)]];
     Ast.Env.ind_projs := []; Ast.Env.ind_relevance := Irrelevant |}].
Definition nested_env_proof_container_kn := declaration_test_kn "proof_container".
Definition nested_env_proof_container A P p :=
 Ast.mkApps (Ast.tInd (mkInd nested_env_proof_container_kn 0) []) [A;P;p].
Definition nested_env_proof_params :=
 [Ast.Env.vass nested_env_proof_name (Ast.tRel 0);
  Ast.Env.vass declaration_test_name (Ast.tSort Sort.sSProp);
  Ast.Env.vass declaration_test_name (Ast.tSort Sort.type0)].
Definition nested_env_proof_container_block := arity_test_block nested_env_proof_params 3
 [nested_env_body nested_env_proof_params
  [nested_env_ctor nested_env_proof_container_kn 1 0 nested_env_proof_params
   [Ast.Env.vass declaration_test_name
      (nested_env_proof_container (Ast.tRel 4) (Ast.tRel 3) (Ast.tRel 0));
    Ast.Env.vass nested_env_proof_name (Ast.tRel 2);
    Ast.Env.vass declaration_test_name (Ast.tRel 2)]]].
Definition nested_env_sprop_uniform := inductive_test_environment
 [(nested_env_tree_kn,Ast.Env.InductiveDecl (arity_test_block [] 0
   [nested_env_tree_body 1 0 (nested_env_proof_container (nested_env_self 0)
     nested_env_proof_type
     (Ast.mkApps (Ast.tConstruct (mkInd nested_env_proof_kn 0) 0 []) [nested_env_self 0]))]));
  (nested_env_proof_container_kn,Ast.Env.InductiveDecl nested_env_proof_container_block);
  (nested_env_proof_kn,Ast.Env.InductiveDecl nested_env_proof_block)].
Definition nested_env_sprop_run := @run_template_nested_kernel_environment
 inductive_test_template_guard true.

(** A constructor-local value may occur only in a dead let inside a later
    nested parameter. Positivity reduces that parameter; raw lexical support
    deliberately still observes the value. *)
Definition nested_env_capture_kn := declaration_test_kn "capture_container".
Definition nested_env_capture A :=
 Ast.mkApps (Ast.tInd (mkInd nested_env_capture_kn 0) []) [A].
Definition nested_env_capture_block := arity_test_block arity_test_param 1
 [nested_env_body arity_test_param
  [nested_env_ctor nested_env_capture_kn 1 0 arity_test_param
   [Ast.Env.vass declaration_test_name
     (nested_env_box (Ast.tLetIn declaration_test_name (Ast.tRel 0)
       (Ast.tRel 1) (Ast.tRel 2)));
    Ast.Env.vass declaration_test_name (Ast.tRel 0)]]].
Definition nested_env_capture_leaf :=
 let leaf := nested_env_ctor nested_env_tree_kn 1 0 [] [] in
 {| Ast.Env.cstr_name := "leaf"; Ast.Env.cstr_args := leaf.(Ast.Env.cstr_args);
    Ast.Env.cstr_indices := leaf.(Ast.Env.cstr_indices);
    Ast.Env.cstr_type := leaf.(Ast.Env.cstr_type); Ast.Env.cstr_arity := leaf.(Ast.Env.cstr_arity) |}.
Definition nested_env_dead_capture := inductive_test_environment
 [(nested_env_tree_kn, Ast.Env.InductiveDecl (arity_test_block [] 0
    [nested_env_body []
      [nested_env_capture_leaf;
       nested_env_ctor nested_env_tree_kn 1 0 []
         [Ast.Env.vass declaration_test_name (nested_env_capture (nested_env_self 0))]]]));
  (nested_env_capture_kn, Ast.Env.InductiveDecl nested_env_capture_block);
  (nested_env_box_kn, Ast.Env.InductiveDecl nested_env_box_block)].

(** The container's recursive occurrence is itself nested. After opening Rose,
    the node field is Box(rose-marker), not a direct active-head application. *)
Definition nested_env_rose_kn := declaration_test_kn "nested_rose".
Definition nested_env_rose A := Ast.mkApps (Ast.tInd (mkInd nested_env_rose_kn 0) []) [A].
Definition nested_env_rose_node :=
 let cd := nested_env_ctor nested_env_rose_kn 1 0 arity_test_param
   [Ast.Env.vass declaration_test_name (nested_env_box (nested_env_rose (Ast.tRel 0)))] in
 {| Ast.Env.cstr_name := "node"; Ast.Env.cstr_args := cd.(Ast.Env.cstr_args);
    Ast.Env.cstr_indices := cd.(Ast.Env.cstr_indices);
    Ast.Env.cstr_type := cd.(Ast.Env.cstr_type); Ast.Env.cstr_arity := cd.(Ast.Env.cstr_arity) |}.
Definition nested_env_rose_block := arity_test_block arity_test_param 1
 [nested_env_body arity_test_param
   [nested_env_ctor nested_env_rose_kn 1 0 arity_test_param
      [Ast.Env.vass declaration_test_name (Ast.tRel 0)];
    nested_env_rose_node]].
Definition nested_env_nested_container := inductive_test_environment
 [(nested_env_tree_kn, Ast.Env.InductiveDecl (arity_test_block [] 0
    [nested_env_body [] [nested_env_capture_leaf;
      nested_env_ctor nested_env_tree_kn 1 0 []
        [Ast.Env.vass declaration_test_name (nested_env_rose (nested_env_self 0))]]]));
  (nested_env_rose_kn, Ast.Env.InductiveDecl nested_env_rose_block);
  (nested_env_box_kn, Ast.Env.InductiveDecl nested_env_box_block)].
