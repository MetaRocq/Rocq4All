(** Direct reduction tests for the registered quotient schemas. The same
    declarations are used by [TemplateDirectQuotTests] to check environment
    acceptance. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Environment.
From MetaRocq.Template Require Import Ast.
From MetaRocq.PCUIC Require Import PCUICAst PCUICQuotSchemaTyping.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateDirectConstructorCheck
  TemplateConstructorReadback TemplateConversion TemplateConversionPartial
  TemplateConversionTwoContexts TemplateConversionTestFixtures.
From Partial Require Import Util Partial PFix.

Set Default Goal Selector "!".

(** * The fixture *)

Definition quot_test_kn name : kername := (MPfile ["QuotTest"], name).
Definition quot_kn := quot_test_kn "Quot".
Definition quot_mk_kn := quot_test_kn "Quot.mk".
Definition quot_lift_kn := quot_test_kn "Quot.lift".
Definition quot_ind_kn := quot_test_kn "Quot.ind".
Definition eq_kn := quot_test_kn "Eq".
Definition bool_kn := quot_test_kn "Bool".

Definition quot_test_name (s : string) rel := mkBindAnn (nNamed s) rel.
Definition quot_test_lu := Universe.make (LevelExpr.make (Level.lvar 0)).
Definition quot_test_su := sType quot_test_lu.

(** [Eq.{u} {α : Sort u} (a : α) : α -> SProp] with the single constructor
    [refl : Eq α a a]. *)
Definition eq_params : Ast.Env.context :=
  [Ast.Env.vass (quot_test_name "a" Relevant) (Ast.tRel 0);
   Ast.Env.vass (quot_test_name "α" Relevant) (Ast.tSort quot_test_su)].
Definition eq_indices : Ast.Env.context :=
  [Ast.Env.vass (quot_test_name "b" Relevant) (Ast.tRel 1)].
Definition eq_refl_ctor := direct_abstract_constructor eq_kn 1 2 [quot_test_lu]
  {| Ast.Env.cstr_name := "refl"; Ast.Env.cstr_args := []; Ast.Env.cstr_indices := [Ast.tRel 0];
     Ast.Env.cstr_type :=
       TemplateConstructorReadback.template_constructor_type eq_kn 0 [quot_test_lu] eq_params [] [Ast.tRel 0];
     Ast.Env.cstr_arity := 0 |}.
Definition eq_body : Ast.Env.one_inductive_body :=
  {| Ast.Env.ind_name := "Eq"; Ast.Env.ind_indices := eq_indices; Ast.Env.ind_sort := sSProp;
     Ast.Env.ind_type := template_products eq_params (template_products eq_indices (Ast.tSort sSProp));
     Ast.Env.ind_kelim := IntoSProp; Ast.Env.ind_ctors := [eq_refl_ctor]; Ast.Env.ind_projs := [];
     Ast.Env.ind_relevance := Irrelevant |}.
Definition eq_decl : Ast.Env.mutual_inductive_body :=
  {| Ast.Env.ind_finite := Finite; Ast.Env.ind_npars := 2; Ast.Env.ind_npars_rec := 2; Ast.Env.ind_params := eq_params;
     Ast.Env.ind_bodies := [eq_body];
     Ast.Env.ind_universes := Polymorphic_ctx ([nAnon], UnivConstraintSet.empty);
     Ast.Env.ind_variance := None |}.

(** [Bool : Set] with the constructors [true] and [false]; two constructors so
    that conversion at [Bool] cannot be settled by eta. *)
Definition bool_ctor name := direct_abstract_constructor bool_kn 1 0 []
  {| Ast.Env.cstr_name := name; Ast.Env.cstr_args := []; Ast.Env.cstr_indices := [];
     Ast.Env.cstr_type := TemplateConstructorReadback.template_constructor_type bool_kn 0 [] [] [] [];
     Ast.Env.cstr_arity := 0 |}.
Definition bool_body : Ast.Env.one_inductive_body :=
  {| Ast.Env.ind_name := "Bool"; Ast.Env.ind_indices := []; Ast.Env.ind_sort := Sort.type0;
     Ast.Env.ind_type := Ast.tSort Sort.type0; Ast.Env.ind_kelim := IntoAny;
     Ast.Env.ind_ctors := [bool_ctor "true"; bool_ctor "false"]; Ast.Env.ind_projs := [];
     Ast.Env.ind_relevance := Relevant |}.
Definition bool_decl : Ast.Env.mutual_inductive_body :=
  {| Ast.Env.ind_finite := Finite; Ast.Env.ind_npars := 0; Ast.Env.ind_npars_rec := 0; Ast.Env.ind_params := [];
     Ast.Env.ind_bodies := [bool_body]; Ast.Env.ind_universes := Monomorphic_ctx;
     Ast.Env.ind_variance := None |}.

(** The quotient constants: opaque, with the schema's type, universes and
    relevance. *)
Definition quot_test_constant k : Ast.Env.constant_body :=
  {| Ast.Env.cst_type := trans (PCUICEnvironment.quot_type quot_kn quot_mk_kn eq_kn k);
     Ast.Env.cst_body := None;
     Ast.Env.cst_universes :=
       Polymorphic_ctx (repeat nAnon (PCUICEnvironment.quot_nlevels k), UnivConstraintSet.empty);
     Ast.Env.cst_relevance := relevance_of_sort (quot_sort quot_kn quot_mk_kn eq_kn k);
     Ast.Env.cst_quot := Some k ; Ast.Env.cst_height := 0; Ast.Env.cst_abbrev := false  |}.

Definition quot_test_retro : Retroknowledge.t :=
  {| Retroknowledge.retro_int63 := None; Retroknowledge.retro_float64 := None;
     Retroknowledge.retro_string := None; Retroknowledge.retro_array := None;
     Retroknowledge.retro_quot := Some quot_kn; Retroknowledge.retro_quot_mk := Some quot_mk_kn;
     Retroknowledge.retro_eq := Some eq_kn |}.

Definition quot_test_inductives : Ast.Env.global_declarations :=
  [(bool_kn, Ast.Env.InductiveDecl bool_decl);
   (eq_kn, Ast.Env.InductiveDecl eq_decl)].
Definition quot_test_declarations : Ast.Env.global_declarations :=
  [(quot_ind_kn, Ast.Env.ConstantDecl (quot_test_constant QuotInd));
   (quot_lift_kn, Ast.Env.ConstantDecl (quot_test_constant QuotLift));
   (quot_mk_kn, Ast.Env.ConstantDecl (quot_test_constant QuotMk));
   (quot_kn, Ast.Env.ConstantDecl (quot_test_constant QuotType))]
  ++ quot_test_inductives.
(** * Reduction of [Quot.lift] applied to [Quot.mk]

    In the fixture environment, with [α := β := Bool], [r x y := Eq Bool true true],
    [f := fun _ => true] and [h := fun a b _ => Eq.refl Bool true], the term
    [Quot.lift α r β f h (Quot.mk α r true)] converts to [f true] and to [true],
    and not to [false]. *)

Definition quot_test_set := Universe.make LevelExpr.set.
Definition quot_test_bool := Ast.tInd (mkInd bool_kn 0) [].
Definition quot_test_true := Ast.tConstruct (mkInd bool_kn 0) 0 [].
Definition quot_test_false := Ast.tConstruct (mkInd bool_kn 0) 1 [].
Definition quot_test_eq_true :=
  Ast.tApp (Ast.tInd (mkInd eq_kn 0) [quot_test_set]) [quot_test_bool; quot_test_true; quot_test_true].
Definition quot_test_r :=
  Ast.tLambda (quot_test_name "x" Relevant) quot_test_bool
    (Ast.tLambda (quot_test_name "y" Relevant) quot_test_bool quot_test_eq_true).
Definition quot_test_f := Ast.tLambda (quot_test_name "x" Relevant) quot_test_bool quot_test_true.
Definition quot_test_h :=
  Ast.tLambda (quot_test_name "a" Relevant) quot_test_bool
    (Ast.tLambda (quot_test_name "b" Relevant) quot_test_bool
      (Ast.tLambda (quot_test_name "p" Irrelevant) quot_test_eq_true
        (Ast.tApp (Ast.tConstruct (mkInd eq_kn 0) 0 [quot_test_set]) [quot_test_bool; quot_test_true]))).
Definition quot_test_mk :=
  Ast.tApp (Ast.tConst quot_mk_kn [quot_test_set]) [quot_test_bool; quot_test_r; quot_test_true].
Definition quot_test_lift :=
  Ast.tApp (Ast.tConst quot_lift_kn [quot_test_set; quot_test_set])
    [quot_test_bool; quot_test_r; quot_test_bool; quot_test_f; quot_test_h; quot_test_mk].

Definition quot_test_isconv t u :=
  isconv_template_split quot_test_declarations (template_environment_universes UnivConstraintSet.empty MetaRocq.Common.Environment.Retroknowledge.empty (template_summary_of quot_test_declarations))
    [] quot_test_bool Sort.type0 t u.

Example quot_lift_mk_reduces :
  quot_test_isconv quot_test_lift (Ast.tApp quot_test_f [quot_test_true]) ↦ Some true.
Proof. unfold quot_test_isconv, isconv_template_split. apply template_split_graph_value. solve_partial_graph. Qed.

Example quot_lift_mk_reduces_to_true :
  quot_test_isconv quot_test_lift quot_test_true ↦ Some true.
Proof. unfold quot_test_isconv, isconv_template_split. apply template_split_graph_value. solve_partial_graph. Qed.

Example quot_lift_mk_not_false :
  quot_test_isconv quot_test_lift quot_test_false ↦ Some false.
Proof. unfold quot_test_isconv, isconv_template_split. apply template_split_graph_value. solve_partial_graph. Qed.

Definition quot_test_refl :=
  Ast.tApp (Ast.tConstruct (mkInd eq_kn 0) 0 [quot_test_set])
    [quot_test_bool; quot_test_true].
Definition quot_test_motive :=
  Ast.tLambda (quot_test_name "q" Relevant)
    (Ast.tApp (Ast.tConst quot_kn [quot_test_set]) [quot_test_bool; quot_test_r])
    quot_test_eq_true.
Definition quot_test_case :=
  Ast.tLambda (quot_test_name "a" Relevant) quot_test_bool quot_test_refl.
Definition quot_test_ind :=
  Ast.tApp (Ast.tConst quot_ind_kn [quot_test_set])
    [quot_test_bool; quot_test_r; quot_test_motive; quot_test_case; quot_test_mk].

(** Check reduction directly so proof irrelevance cannot settle this test. *)
Example quot_ind_mk_reduces :
  template_split_run quot_test_declarations
    (template_environment_universes UnivConstraintSet.empty
      MetaRocq.Common.Environment.Retroknowledge.empty
      (template_summary_of quot_test_declarations))
    (split_local (request_whnf [] quot_test_ind)) ↦ Some quot_test_refl.
Proof. apply template_split_graph_value. solve_partial_graph. Qed.
