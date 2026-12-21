(* Distributed under the terms of the MIT license. *)

From MetaRocq.SafeChecker.SyntacticPositivity Require TemplateSyntacticPositivityEliminators.
From MetaRocq.PCUIC.SyntacticPositivity Require PCUICSyntacticPositivityEliminators PCUICSyntacticPositivityEliminatorsTests.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.PCUIC Require PCUICAst.
From MetaRocq.Common Require BasicAst Universes.
From MetaRocq.Utils Require utils.

(* Quotation and unquotation are deliberately confined to this test file. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Import Loader Ast.
From MetaRocq.SafeChecker.SyntacticPositivity Require TemplateSyntacticPositivityTests.
From MetaRocq.SafeChecker.SyntacticPositivity Require Import TemplateSyntacticPositivityEliminators.
From MetaRocq.SafeChecker.SyntacticPositivity Require Import TemplateSyntacticPositivityUniformParameters.
Import TemplateMonad.Common TemplateMonad.Core MRMonadNotation.

(** Quote a named inductive together with its mutual declaration for generation tests. *)
Definition quote_inductive (name : qualid)
    : TemplateMonad (inductive * Ast.Env.mutual_inductive_body) :=
  ref <- tmLocate1 name ;;
  match ref with
  | IndRef ind =>
    body <- tmQuoteInductive ind.(inductive_mind) ;;
    tmReturn (ind, body)
  | _ => tmFail "Expected the name of an inductive type"
  end.

(** Pair the selected component with the quoted mutual declaration shared by the tests. *)
Definition quoted_inductive := (inductive * Ast.Env.mutual_inductive_body)%type.

(** Select another component without quoting the mutual block again. *)
Definition select_inductive (quoted : quoted_inductive) (index : Datatypes.nat)
    : quoted_inductive :=
  (mkInd quoted.1.(inductive_mind) index, quoted.2).

(** Kernel-check the generated fixpoint against its type and retain both
    for [Check] and [Print]. *)
Definition test_eliminator (quoted : quoted_inductive) (output : ident) (s : sort)
    : TemplateMonad Datatypes.unit :=
  ty <- tmEval lazy (TemplateSyntacticPositivityEliminators.gen_elim_type quoted.2 quoted.1 [] s) ;;
  body <- tmEval lazy (TemplateSyntacticPositivityEliminators.gen_elim_term quoted.2 quoted.1 [] s) ;;
  match ty, body return TemplateMonad Datatypes.unit with
  | Some ty, Some (tFix defs focus) =>
    if Nat.eqb focus quoted.1.(inductive_ind) then
      tmBind (tmUnquoteTyped Type ty) (fun A =>
        tmBind (tmDefinition (output ^ "_type") A) (fun A =>
          tmBind (tmUnquoteTyped A (tFix defs focus)) (fun f =>
            tmBind (tmDefinition output f) (fun _ =>
              tmReturn Datatypes.tt))))
    else tmFail "Generated eliminator selects the wrong component"
  | Some _, Some _ => tmFail "Expected a generated fixpoint"
  | _, _ => tmFail "Eliminator generation failed"
  end.

(** Check the uniform prefix using the same quotation as the generators. *)
Definition test_uniform_eliminator (quoted : quoted_inductive) (output : ident)
    (expected : Datatypes.nat) : TemplateMonad Datatypes.unit :=
  count <- tmEval lazy
    (count_uniform_parameters quoted.1.(inductive_mind) quoted.2) ;;
  if Nat.eqb count expected then test_eliminator quoted output Sort.sProp
  else tmFail "Unexpected number of uniform parameters".

(* -------------------------------------------------------------------------- *)

Module Basic.

(** Accept: a single constructor without arguments.
    This checks the basic motive, premise, and conclusion layout. *)
Export TemplateSyntacticPositivityTests.Basic.

(** Reuse the quoted mutual declaration of [unit] for eliminator generation. *)
Definition unit_quoted := TemplateSyntacticPositivityTests.Basic.unit_quoted.
MetaRocq Run (test_eliminator unit_quoted "unit_elim" Sort.sProp).
Scheme unit_rocq_ind := Induction for unit Sort Prop.

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition unit_rocq_ind_type := ltac:(let T := type of unit_rocq_ind in exact T).
Check eq_refl : unit_elim_type = unit_rocq_ind_type.

(** Accept: an empty inductive with no constructor. The conclusion must still
    refer to the motive when the constructor traversal is empty. *)

Definition False_quoted := TemplateSyntacticPositivityTests.Basic.False_quoted.
MetaRocq Run (test_eliminator False_quoted "false_elim" Sort.sProp).
Scheme False_rocq_ind := Induction for False Sort Prop.

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition False_rocq_ind_type := ltac:(let T := type of False_rocq_ind in exact T).
Check eq_refl : false_elim_type = False_rocq_ind_type.

(** Accept: the successor field creates one induction hypothesis immediately
    after its argument. Inserting it must preserve the constructor application. *)

Definition nat_quoted := TemplateSyntacticPositivityTests.Basic.nat_quoted.
MetaRocq Run (test_eliminator nat_quoted "nat_elim" Sort.sProp).
Scheme nat_rocq_ind := Induction for nat Sort Prop.

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition nat_rocq_ind_type := ltac:(let T := type of nat_rocq_ind in exact T).
Check eq_refl : nat_elim_type = nat_rocq_ind_type.

(** Accept: two constructors create separate premises. This exercises
    constructor traversal without any recursive fields or argument binders. *)

Definition bool_quoted := TemplateSyntacticPositivityTests.Basic.bool_quoted.
MetaRocq Run (test_eliminator bool_quoted "bool_elim" Sort.sProp).
Scheme bool_rocq_ind := Induction for bool Sort Prop.

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition bool_rocq_ind_type := ltac:(let T := type of bool_rocq_ind in exact T).
Check eq_refl : bool_elim_type = bool_rocq_ind_type.

(** Accept: two recursive fields are followed by an unrelated Boolean field.
    Both recursive fields need hypotheses, but the final field must get none;
    constructor arguments must exclude the inserted hypotheses. Test the order. *)

Definition bnat_quoted := TemplateSyntacticPositivityTests.Basic.bnat_quoted.
MetaRocq Run (test_eliminator bnat_quoted "bnat_elim" Sort.sProp).
Scheme bnat_rocq_ind := Induction for bnat Sort Prop.

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition bnat_rocq_ind_type := ltac:(let T := type of bnat_rocq_ind in exact T).
Check eq_refl : bnat_elim_type = bnat_rocq_ind_type.

(** Accept: test a recursive argument that is a function type. Its hypothesis
    must quantify the function's argument and apply the motive to [f n]. *)

Definition ftree_quoted := TemplateSyntacticPositivityTests.Basic.ftree_quoted.
MetaRocq Run (test_eliminator ftree_quoted "ftree_elim" Sort.sProp).
Scheme ftree_rocq_ind := Induction for ftree Sort Prop.

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition ftree_rocq_ind_type := ltac:(let T := type of ftree_rocq_ind in exact T).
Check eq_refl : ftree_elim_type = ftree_rocq_ind_type.

(** Accept: test a recursive argument that is a function type with two arguments
    of different type. Test the rebuilding its hypothesis must preserve their
    order and apply the field to both arguments. *)

Definition ftree2_quoted := TemplateSyntacticPositivityTests.Basic.ftree2_quoted.
MetaRocq Run (test_eliminator ftree2_quoted "ftree2_elim" Sort.sProp).
Scheme ftree2_rocq_ind := Induction for ftree2 Sort Prop.

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition ftree2_rocq_ind_type := ltac:(let T := type of ftree2_rocq_ind in exact T).
Check eq_refl : ftree2_elim_type = ftree2_rocq_ind_type.

End Basic.

Import Basic.

Module Indexed.

(** Accept: a recursive field has index [n], while its constructor returns
    index [suc n]. The hypothesis and conclusion must apply the motive to
    their respective indices after inserting the hypothesis binder. *)
Export TemplateSyntacticPositivityTests.Indexed.

(** Reuse the quoted mutual declaration of [vec1] for eliminator generation. *)
Definition vec1_quoted := TemplateSyntacticPositivityTests.Indexed.vec1_quoted.
MetaRocq Run (test_eliminator vec1_quoted "vec1_elim" Sort.sProp).
Scheme vec1_rocq_ind := Induction for vec1 Sort Prop.

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition vec1_rocq_ind_type := ltac:(let T := type of vec1_rocq_ind in exact T).
Check eq_refl : vec1_elim_type = vec1_rocq_ind_type.

(** A function-valued recursive argument uses a let-bound index. The
    recursive call forwards the shared arguments under both local binders. *)
Inductive indexed_tree : nat -> Type :=
| indexed_node : (forall n : nat, let k := n in indexed_tree k) -> indexed_tree zero.

MetaRocq Run (tmBind (quote_inductive "indexed_tree") (tmDefinition "indexed_tree_quoted")).
MetaRocq Run (test_eliminator indexed_tree_quoted "indexed_tree_elim" Sort.sProp).
Scheme indexed_tree_rocq_ind := Induction for indexed_tree Sort Prop.

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition indexed_tree_rocq_ind_type := ltac:(let T := type of indexed_tree_rocq_ind in exact T).
Check eq_refl : indexed_tree_elim_type = indexed_tree_rocq_ind_type.

(** Accept: two indices have different types and both change between the
    recursive field and the constructor result. Their order must be preserved,
    using [n, false] in the hypothesis and [suc n, true] in the conclusion. *)

Definition vec2_quoted := TemplateSyntacticPositivityTests.Indexed.vec2_quoted.
MetaRocq Run (test_eliminator vec2_quoted "vec2_elim" Sort.sProp).
Scheme vec2_rocq_ind := Induction for vec2 Sort Prop.

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition vec2_rocq_ind_type := ltac:(let T := type of vec2_rocq_ind in exact T).
Check eq_refl : vec2_elim_type = vec2_rocq_ind_type.

(** Accept: a recursive function field returns trees at the constructor's
    index [n]. Its hypothesis quantifies a fresh function argument [m], but
    must keep [n] as the index; the constructor result instead uses [suc n]. *)

Definition vectree_quoted := TemplateSyntacticPositivityTests.Indexed.vectree_quoted.
MetaRocq Run (test_eliminator vectree_quoted "vectree_elim" Sort.sProp).
Scheme vectree_rocq_ind := Induction for vectree Sort Prop.

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition vectree_rocq_ind_type := ltac:(let T := type of vectree_rocq_ind in exact T).
Check eq_refl : vectree_elim_type = vectree_rocq_ind_type.

End Indexed.

Module Mutual.

(** Accept: two mutually recursive types without indices need separate
    motives. Each recursive field must use the other component's motive,
    despite the reversed order of Template's mutual-block binders. Both
    eliminators share their premises but conclude with their own motive. *)
Inductive teven : Prop :=
| teven0 : teven
| tevenS : todd -> teven
with todd : Prop :=
| toddS : teven -> todd.

Scheme teven_rocq_ind := Induction for teven Sort Prop
with todd_rocq_ind := Induction for todd Sort Prop.

MetaRocq Run (tmBind (quote_inductive "teven") (tmDefinition "teven_quoted")).
MetaRocq Run (test_eliminator teven_quoted "teven_elim" Sort.sProp).

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition teven_rocq_ind_type := ltac:(let T := type of teven_rocq_ind in exact T).
Check eq_refl : teven_elim_type = teven_rocq_ind_type.

(** Reuse the quoted mutual declaration of [todd] for eliminator generation. *)
Definition todd_quoted := select_inductive teven_quoted 1.
MetaRocq Run (test_eliminator todd_quoted "todd_elim" Sort.sProp).

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition todd_rocq_ind_type := ltac:(let T := type of todd_rocq_ind in exact T).
Check eq_refl : todd_elim_type = todd_rocq_ind_type.

(** Accept: a tree contains a forest, and a nonempty forest contains both a
    tree and a forest. The cons premise needs two hypotheses using different
    motives, inserted after their respective fields without swapping them.
    Both eliminators share all premises and select their own final motive. *)
Inductive tree : Type :=
| node : forest -> tree
with forest : Type :=
| fnil : forest
| fcons : tree -> forest -> forest.

Scheme tree_rocq_ind := Induction for tree Sort Prop
with forest_rocq_ind := Induction for forest Sort Prop.

MetaRocq Run (tmBind (quote_inductive "tree") (tmDefinition "tree_quoted")).
MetaRocq Run (test_eliminator tree_quoted "tree_elim" Sort.sProp).

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition tree_rocq_ind_type := ltac:(let T := type of tree_rocq_ind in exact T).
Check eq_refl : tree_elim_type = tree_rocq_ind_type.

(** Reuse the quoted mutual declaration of [forest] for eliminator generation. *)
Definition forest_quoted := select_inductive tree_quoted 1.
MetaRocq Run (test_eliminator forest_quoted "forest_elim" Sort.sProp).

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition forest_rocq_ind_type := ltac:(let T := type of forest_rocq_ind in exact T).
Check eq_refl : forest_elim_type = forest_rocq_ind_type.

(** Accept: mutually recursive families change the index from [n] in the
    recursive field to [suc n] in the constructor result. Each hypothesis
    must select both the other component's motive and the field's index.
    Each eliminator concludes with its own motive applied to the final
    index and scrutinee, while retaining the shared constructor premises. *)
Inductive even : nat -> Type :=
| even0 : even zero
| evenS n : odd n -> even (suc n)
with odd : nat -> Type :=
| oddS n : even n -> odd (suc n).

Scheme even_rocq_ind := Induction for even Sort Prop
with odd_rocq_ind := Induction for odd Sort Prop.

MetaRocq Run (tmBind (quote_inductive "even") (tmDefinition "even_quoted")).
MetaRocq Run (test_eliminator even_quoted "even_elim" Sort.sProp).

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition even_rocq_ind_type := ltac:(let T := type of even_rocq_ind in exact T).
Check eq_refl : even_elim_type = even_rocq_ind_type.

(** Reuse the quoted mutual declaration of [odd] for eliminator generation. *)
Definition odd_quoted := select_inductive even_quoted 1.
MetaRocq Run (test_eliminator odd_quoted "odd_elim" Sort.sProp).

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition odd_rocq_ind_type := ltac:(let T := type of odd_rocq_ind in exact T).
Check eq_refl : odd_elim_type = odd_rocq_ind_type.

End Mutual.

Module UniformParameters.

(** A recursive list preserves its parameter. It belongs outside the motive
    and must be omitted from the recursive hypothesis's arguments. *)
Export TemplateSyntacticPositivityTests.UniformParameters.

(** Reuse the quoted mutual declaration of [list] for eliminator generation. *)
Definition list_quoted := TemplateSyntacticPositivityTests.UniformParameters.list_quoted.
MetaRocq Run (test_uniform_eliminator list_quoted "list_elim" 1).
Scheme list_rocq_ind := Induction for list Sort Prop.

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition list_rocq_ind_type := ltac:(let T := type of list_rocq_ind in exact T).
Check eq_refl : list_elim_type = list_rocq_ind_type.

(** Without recursive fields, both parameters are uniform. Ordinary fields
    must not constrain the count. *)

Definition prod_quoted := TemplateSyntacticPositivityTests.UniformParameters.prod_quoted.
MetaRocq Run (test_uniform_eliminator prod_quoted "prod_elim" 2).
Scheme prod_rocq_ind := Induction for prod Sort Prop.

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition prod_rocq_ind_type := ltac:(let T := type of prod_rocq_ind in exact T).
Check eq_refl : prod_elim_type = prod_rocq_ind_type.

(** Propositional parameters remain uniform across constructors with different
    numbers of fields, even without recursive occurrences. *)

Definition orbis_quoted := TemplateSyntacticPositivityTests.UniformParameters.orbis_quoted.
MetaRocq Run (test_uniform_eliminator orbis_quoted "orbis_elim" 2).
Scheme orbis_rocq_ind := Induction for orbis Sort Prop.

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition orbis_rocq_ind_type := ltac:(let T := type of orbis_rocq_ind in exact T).
Check eq_refl : orbis_elim_type = orbis_rocq_ind_type.

(** The parameter is preserved under two function binders. The comparison
    must account for both binders and the hypothesis must quantify over them. *)

Definition ftreep2_quoted := TemplateSyntacticPositivityTests.UniformParameters.ftreep2_quoted.
MetaRocq Run (test_uniform_eliminator ftreep2_quoted "ftreep2_elim" 1).
Scheme ftreep2_rocq_ind := Induction for ftreep2 Sort Prop.

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition ftreep2_rocq_ind_type := ltac:(let T := type of ftreep2_rocq_ind in exact T).
Check eq_refl : ftreep2_elim_type = ftreep2_rocq_ind_type.

(** A function returning the parameter is not a recursive field. Its bound
    variables must not make the parameter look like a mutual-block reference. *)

Definition tricky_quoted := TemplateSyntacticPositivityTests.UniformParameters.tricky_quoted.
MetaRocq Run (test_uniform_eliminator tricky_quoted "tricky_elim" 1).
Scheme tricky_rocq_ind := Induction for tricky Sort Prop.

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition tricky_rocq_ind_type := ltac:(let T := type of tricky_rocq_ind in exact T).
Check eq_refl : tricky_elim_type = tricky_rocq_ind_type.

(** Recursion preserves the parameter while changing the result index.
    Only the index and scrutinee remain arguments of the motive. *)

Definition vec3_quoted := TemplateSyntacticPositivityTests.UniformParameters.vec3_quoted.
MetaRocq Run (test_uniform_eliminator vec3_quoted "vec3_elim" 1).
Scheme vec3_rocq_ind := Induction for vec3 Sort Prop.

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition vec3_rocq_ind_type := ltac:(let T := type of vec3_rocq_ind in exact T).
Check eq_refl : vec3_elim_type = vec3_rocq_ind_type.

(** Two uniform parameters coexist with two indices and no recursion.
    Constructor result indices must not be mistaken for parameter arguments. *)

Definition vec4_quoted := TemplateSyntacticPositivityTests.UniformParameters.vec4_quoted.
MetaRocq Run (test_uniform_eliminator vec4_quoted "vec4_elim" 2).
Scheme vec4_rocq_ind := Induction for vec4 Sort Prop.

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition vec4_rocq_ind_type := ltac:(let T := type of vec4_rocq_ind in exact T).
Check eq_refl : vec4_elim_type = vec4_rocq_ind_type.

(** The second uniform parameter depends on the first. The index has that
    same dependent type, so splitting the parameter context must preserve it. *)

Definition myeq_quoted := TemplateSyntacticPositivityTests.UniformParameters.myeq_quoted.
MetaRocq Run (test_uniform_eliminator myeq_quoted "myeq_elim" 2).
Scheme myeq_rocq_ind := Induction for myeq Sort Prop.

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition myeq_rocq_ind_type := ltac:(let T := type of myeq_rocq_ind in exact T).
Check eq_refl : myeq_elim_type = myeq_rocq_ind_type.

(** A constructed index mentions the uniform parameter. The recursive field
    is direct despite the list expression in its index. *)

Definition food_quoted := TemplateSyntacticPositivityTests.UniformParameters.food_quoted.
MetaRocq Run (test_uniform_eliminator food_quoted "food_elim" 1).
Scheme food_rocq_ind := Induction for food Sort Prop.

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition food_rocq_ind_type := ltac:(let T := type of food_rocq_ind in exact T).
Check eq_refl : food_elim_type = food_rocq_ind_type.

(** Dependent function binders precede recursion with two uniform parameters.
    The relation and its proof must retain their dependencies in the hypothesis. *)

Definition ACC_quoted := TemplateSyntacticPositivityTests.UniformParameters.ACC_quoted.
MetaRocq Run (test_uniform_eliminator ACC_quoted "ACC_elim" 2).
Scheme ACC_rocq_ind := Induction for ACC Sort Prop.

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition ACC_rocq_ind_type := ltac:(let T := type of ACC_rocq_ind in exact T).
Check eq_refl : ACC_elim_type = ACC_rocq_ind_type.

(** Function-valued recursion combines a uniform parameter with an index.
    Both function binders must be traversed before comparing the parameter. *)

Definition vectree2_quoted := TemplateSyntacticPositivityTests.UniformParameters.vectree2_quoted.
MetaRocq Run (test_uniform_eliminator vectree2_quoted "vectree2_elim" 1).
Scheme vectree2_rocq_ind := Induction for vectree2 Sort Prop.

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition vectree2_rocq_ind_type := ltac:(let T := type of vectree2_rocq_ind in exact T).
Check eq_refl : vectree2_elim_type = vectree2_rocq_ind_type.

(** Three components share a uniform parameter and a dependent index.
    Each generated eliminator must close the common parameter once and select
    its own motive, including when the block has no recursive fields. *)
Inductive param_ind_mut0 (A : Type) : A -> Type :=
| Cparam_ind_mut0 : forall a, param_ind_mut0 A a
with param_ind_mut1 (A : Type) : A -> Type :=
| Cparam_ind_mut1 : forall a, param_ind_mut1 A a
with param_ind_mut2 (A : Type) : A -> Type :=
| Cparam_ind_mut2 : forall a, param_ind_mut2 A a.

Scheme param_ind_mut0_rocq_ind := Induction for param_ind_mut0 Sort Prop
with param_ind_mut1_rocq_ind := Induction for param_ind_mut1 Sort Prop
with param_ind_mut2_rocq_ind := Induction for param_ind_mut2 Sort Prop.

MetaRocq Run (tmBind (quote_inductive "param_ind_mut0") (tmDefinition "param_ind_mut0_quoted")).
MetaRocq Run (test_uniform_eliminator param_ind_mut0_quoted "param_ind_mut0_elim" 1).

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition param_ind_mut0_rocq_ind_type := ltac:(let T := type of param_ind_mut0_rocq_ind in exact T).
Check eq_refl : param_ind_mut0_elim_type = param_ind_mut0_rocq_ind_type.

(** Reuse the quoted mutual declaration of [param_ind_mut1] for eliminator generation. *)
Definition param_ind_mut1_quoted := select_inductive param_ind_mut0_quoted 1.
MetaRocq Run (test_uniform_eliminator param_ind_mut1_quoted "param_ind_mut1_elim" 1).

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition param_ind_mut1_rocq_ind_type := ltac:(let T := type of param_ind_mut1_rocq_ind in exact T).
Check eq_refl : param_ind_mut1_elim_type = param_ind_mut1_rocq_ind_type.

(** Reuse the quoted mutual declaration of [param_ind_mut2] for eliminator generation. *)
Definition param_ind_mut2_quoted := select_inductive param_ind_mut0_quoted 2.
MetaRocq Run (test_uniform_eliminator param_ind_mut2_quoted "param_ind_mut2_elim" 1).

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition param_ind_mut2_rocq_ind_type := ltac:(let T := type of param_ind_mut2_rocq_ind in exact T).
Check eq_refl : param_ind_mut2_elim_type = param_ind_mut2_rocq_ind_type.

End UniformParameters.

Import UniformParameters.

Module NonUniformParameters.

(** Changing the only parameter to a product leaves no uniform prefix.
    The product occurs as a parameter of direct recursion, not as nesting. *)
Export TemplateSyntacticPositivityTests.NonUniformParameters.

(** Reuse the quoted mutual declaration of [nu_list] for eliminator generation. *)
Definition nu_list_quoted := TemplateSyntacticPositivityTests.NonUniformParameters.nu_list_quoted.
MetaRocq Run (test_uniform_eliminator nu_list_quoted "nu_list_elim" 0).
Scheme nu_list_rocq_ind := Induction for nu_list Sort Prop.

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition nu_list_rocq_ind_type := ltac:(let T := type of nu_list_rocq_ind in exact T).
Check eq_refl : nu_list_elim_type = nu_list_rocq_ind_type.

(** Only the first parameter is uniform. The unchanged third parameter
    cannot extend the prefix past the changed second parameter. *)

Definition mixed1_quoted := TemplateSyntacticPositivityTests.NonUniformParameters.mixed1_quoted.
MetaRocq Run (test_uniform_eliminator mixed1_quoted "mixed1_elim" 1).
Scheme mixed1_rocq_ind := Induction for mixed1 Sort Prop.

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition mixed1_rocq_ind_type := ltac:(let T := type of mixed1_rocq_ind in exact T).
Check eq_refl : mixed1_elim_type = mixed1_rocq_ind_type.

(** Different constructors preserve different prefixes. The common count
    must include the second constructor, which changes the first parameter. *)

Definition mixed2_quoted := TemplateSyntacticPositivityTests.NonUniformParameters.mixed2_quoted.
MetaRocq Run (test_uniform_eliminator mixed2_quoted "mixed2_elim" 0).
Scheme mixed2_rocq_ind := Induction for mixed2 Sort Prop.

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition mixed2_rocq_ind_type := ltac:(let T := type of mixed2_rocq_ind in exact T).
Check eq_refl : mixed2_elim_type = mixed2_rocq_ind_type.

(** Several constructors and fields shorten the common prefix at different
    positions. Ordinary fields shift references, and swapping parameters
    must be distinguished from preserving them. Every recursive field counts. *)

Definition mixed3_quoted := TemplateSyntacticPositivityTests.NonUniformParameters.mixed3_quoted.
MetaRocq Run (test_uniform_eliminator mixed3_quoted "mixed3_elim" 0).
Scheme mixed3_rocq_ind := Induction for mixed3 Sort Prop.

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition mixed3_rocq_ind_type := ltac:(let T := type of mixed3_rocq_ind in exact T).
Check eq_refl : mixed3_elim_type = mixed3_rocq_ind_type.

(** A term-valued parameter changes to its successor. Non-uniformity must
    not depend on the parameter being a type, or confuse it with an index. *)

Definition nu_vec_quoted := TemplateSyntacticPositivityTests.NonUniformParameters.nu_vec_quoted.
MetaRocq Run (test_uniform_eliminator nu_vec_quoted "nu_vec_elim" 0).
Scheme nu_vec_rocq_ind := Induction for nu_vec Sort Prop.

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition nu_vec_rocq_ind_type := ltac:(let T := type of nu_vec_rocq_ind in exact T).
Check eq_refl : nu_vec_elim_type = nu_vec_rocq_ind_type.

(** A parameter changes beneath two function binders. Traversing a function
    field must detect this change as well as build its pointwise hypothesis. *)

Definition nu_ftree2_quoted := TemplateSyntacticPositivityTests.NonUniformParameters.nu_ftree2_quoted.
MetaRocq Run (test_uniform_eliminator nu_ftree2_quoted "nu_ftree2_elim" 0).
Scheme nu_ftree2_rocq_ind := Induction for nu_ftree2 Sort Prop.

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition nu_ftree2_rocq_ind_type := ltac:(let T := type of nu_ftree2_rocq_ind in exact T).
Check eq_refl : nu_ftree2_elim_type = nu_ftree2_rocq_ind_type.

(** The relation stays uniform while the numeric parameter changes.
    Fields depending on both precede recursion and shift their references. *)

Definition sAll2i_quoted := TemplateSyntacticPositivityTests.NonUniformParameters.sAll2i_quoted.
MetaRocq Run (test_uniform_eliminator sAll2i_quoted "sAll2i_elim" 1).
Scheme sAll2i_rocq_ind := Induction for sAll2i Sort Prop.

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition sAll2i_rocq_ind_type := ltac:(let T := type of sAll2i_rocq_ind in exact T).
Check eq_refl : sAll2i_elim_type = sAll2i_rocq_ind_type.

(** Three dependent uniform parameters precede a changing numeric parameter
    and two list indices. The motive must retain the non-uniform parameter
    and both indices, including their changed recursive arguments. *)

Definition All2i_quoted := TemplateSyntacticPositivityTests.NonUniformParameters.All2i_quoted.
MetaRocq Run (test_uniform_eliminator All2i_quoted "All2i_elim" 3).
Scheme All2i_rocq_ind := Induction for All2i Sort Prop.

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition All2i_rocq_ind_type := ltac:(let T := type of All2i_rocq_ind in exact T).
Check eq_refl : All2i_elim_type = All2i_rocq_ind_type.

End NonUniformParameters.

Module LetInAndReduction.

(** Accept: both indices refer to [c], and an unused let follows the recursive
    field. Inserting the hypothesis must preserve these references across
    the let and retain it before the premise's conclusion. *)
Export TemplateSyntacticPositivityTests.LetInAndReduction.

(** Reuse the quoted mutual declaration of [diag] for eliminator generation. *)
Definition diag_quoted := TemplateSyntacticPositivityTests.LetInAndReduction.diag_quoted.
MetaRocq Run (test_uniform_eliminator diag_quoted "diag_elim" 0).
Scheme diag_rocq_ind := Induction for diag Sort Prop.

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition diag_rocq_ind_type := ltac:(let T := type of diag_rocq_ind in exact T).
Check eq_refl : diag_elim_type = diag_rocq_ind_type.

(** Accept: the constructor's result index is the local definition [x := suc n].
    The premise must retain that let and apply the motive at [x], without
    passing [x] as an extra argument to the constructor. *)

Definition crazy1_quoted := TemplateSyntacticPositivityTests.LetInAndReduction.crazy1_quoted.
MetaRocq Run (test_uniform_eliminator crazy1_quoted "crazy1_elim" 0).
Scheme crazy1_rocq_ind := Induction for crazy1 Sort Prop.

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition crazy1_rocq_ind_type := ltac:(let T := type of crazy1_rocq_ind in exact T).
Check eq_refl : crazy1_elim_type = crazy1_rocq_ind_type.

(** Accept: recursion uses [x := prod A A], so the parameter is non-uniform.
    The motive must quantify over the parameter, and the hypothesis must use
    [x] while the constructor conclusion uses [A]. The let is retained. *)

Definition nu_let2_quoted := TemplateSyntacticPositivityTests.LetInAndReduction.nu_let2_quoted.
MetaRocq Run (test_uniform_eliminator nu_let2_quoted "nu_let2_elim" 0).
Scheme nu_let2_rocq_ind := Induction for nu_let2 Sort Prop.

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition nu_let2_rocq_ind_type := ltac:(let T := type of nu_let2_rocq_ind in exact T).
Check eq_refl : nu_let2_elim_type = nu_let2_rocq_ind_type.

(** Accept: an anonymous, unused let follows the only recursive field.
    The premise must retain it after the induction hypothesis, but the
    application of [C1] must still contain only the recursive field. *)

Definition I1_quoted := TemplateSyntacticPositivityTests.LetInAndReduction.I1_quoted.
MetaRocq Run (test_uniform_eliminator I1_quoted "I1_elim" 0).
Scheme I1_rocq_ind := Induction for I1 Sort Prop.

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition I1_rocq_ind_type := ltac:(let T := type of I1_rocq_ind in exact T).
Check eq_refl : I1_elim_type = I1_rocq_ind_type.

(** Two parameter lets define the types of later parameters and the index.
    The generator counts the four uniform assumptions [A], [B], [f], and [g].
    The lets occur inside the generated fixpoint. *)

Definition LetInIndices_quoted := TemplateSyntacticPositivityTests.LetInAndReduction.LetInIndices_quoted.
MetaRocq Run (test_uniform_eliminator LetInIndices_quoted "LetInIndices_elim" 4).
Scheme LetInIndices_rocq_ind := Induction for LetInIndices Sort Prop.

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition LetInIndices_rocq_ind_type := ltac:(let T := type of LetInIndices_rocq_ind in exact T).
Check eq_refl : LetInIndices_elim_type = LetInIndices_rocq_ind_type.

End LetInAndReduction.

(** These parameters reduce to A, so Rocq keeps them uniform. Our syntactic
    computation finds no uniform prefix: its motive and constructor premises
    quantify over A. The generated terms still type-check. *)
Module UniformParametersDifferenceWithRocq.

(** Accept: recursion uses the alias [x := A] as its parameter. Without
    unfolding the alias, the uniform prefix is empty. The motive quantifies
    over [A], and the recursive hypothesis uses [x]. *)
Export TemplateSyntacticPositivityTests.LetInAndReduction.

(** Reuse the quoted mutual declaration of [nu_let1] for eliminator generation. *)
Definition nu_let1_quoted := TemplateSyntacticPositivityTests.LetInAndReduction.nu_let1_quoted.
MetaRocq Run (test_uniform_eliminator nu_let1_quoted "nu_let1_elim" 0).

(** Rocq unfolds the parameter alias and keeps A uniform; our motive quantifies over A. *)
Scheme nu_let1_rocq_ind := Induction for nu_let1 Sort Prop.

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition nu_let1_rocq_ind_type := ltac:(let T := type of nu_let1_rocq_ind in exact T).
Fail Check eq_refl : nu_let1_elim_type = nu_let1_rocq_ind_type.

(** Beta reduction exposes A in the recursive parameter.
    Our syntactic uniformity check leaves the parameter non-uniform. *)
Inductive nu_beta (A : Type) : Type :=
| nu_beta_nil : nu_beta A
| nu_beta_cons : nu_beta ((fun X : Type => X) A) -> nu_beta A.

MetaRocq Run (tmBind (quote_inductive "nu_beta") (tmDefinition "nu_beta_quoted")).
MetaRocq Run (test_uniform_eliminator nu_beta_quoted "nu_beta_elim" 0).
Scheme nu_beta_rocq_ind := Induction for nu_beta Sort Prop.

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition nu_beta_rocq_ind_type := ltac:(let T := type of nu_beta_rocq_ind in exact T).
Fail Check eq_refl : nu_beta_elim_type = nu_beta_rocq_ind_type.

(** Expose an identity on parameter types to test the boundary of syntactic uniformity. *)
Definition parameter_identity (A : Type) := A.

(** Unfolding parameter_identity (delta), then beta reduction, exposes A.
    Our syntactic uniformity check leaves the parameter non-uniform. *)
Inductive nu_delta (A : Type) : Type :=
| nu_delta_nil : nu_delta A
| nu_delta_cons : nu_delta (parameter_identity A) -> nu_delta A.

MetaRocq Run (tmBind (quote_inductive "nu_delta") (tmDefinition "nu_delta_quoted")).
MetaRocq Run (test_uniform_eliminator nu_delta_quoted "nu_delta_elim" 0).
Scheme nu_delta_rocq_ind := Induction for nu_delta Sort Prop.

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition nu_delta_rocq_ind_type := ltac:(let T := type of nu_delta_rocq_ind in exact T).
Fail Check eq_refl : nu_delta_elim_type = nu_delta_rocq_ind_type.

End UniformParametersDifferenceWithRocq.

Module RecursiveTelescopeAliases.

(** Definitions retain their place after induction hypotheses but introduce
    neither constructor arguments nor additional induction hypotheses. *)

Export TemplateSyntacticPositivityTests.LetInAndReduction.

(** Reuse the quoted mutual declaration of [alias_prop] for eliminator generation. *)
Definition alias_prop_quoted := TemplateSyntacticPositivityTests.LetInAndReduction.alias_prop_quoted.
MetaRocq Run (test_uniform_eliminator alias_prop_quoted "alias_prop_elim" 0).
Scheme alias_prop_rocq_ind := Induction for alias_prop Sort Prop.

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition alias_prop_rocq_ind_type := ltac:(let T := type of alias_prop_rocq_ind in exact T).
Check eq_refl : alias_prop_elim_type = alias_prop_rocq_ind_type.

(** Reuse the quoted mutual declaration of [alias_type] for eliminator generation. *)
Definition alias_type_quoted := TemplateSyntacticPositivityTests.LetInAndReduction.alias_type_quoted.
MetaRocq Run (test_uniform_eliminator alias_type_quoted "alias_type_elim" 0).
Scheme alias_type_rocq_ind := Induction for alias_type Sort Prop.

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition alias_type_rocq_ind_type := ltac:(let T := type of alias_type_rocq_ind in exact T).
Check eq_refl : alias_type_elim_type = alias_type_rocq_ind_type.

(** Reuse the quoted mutual declaration of [alias_fun] for eliminator generation. *)
Definition alias_fun_quoted := TemplateSyntacticPositivityTests.LetInAndReduction.alias_fun_quoted.
MetaRocq Run (test_uniform_eliminator alias_fun_quoted "alias_fun_elim" 0).
Scheme alias_fun_rocq_ind := Induction for alias_fun Sort Prop.

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition alias_fun_rocq_ind_type := ltac:(let T := type of alias_fun_rocq_ind in exact T).
Check eq_refl : alias_fun_elim_type = alias_fun_rocq_ind_type.

(** Reuse the quoted mutual declaration of [alias_chain] for eliminator generation. *)
Definition alias_chain_quoted := TemplateSyntacticPositivityTests.LetInAndReduction.alias_chain_quoted.
MetaRocq Run (test_uniform_eliminator alias_chain_quoted "alias_chain_elim" 0).
Scheme alias_chain_rocq_ind := Induction for alias_chain Sort Prop.

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition alias_chain_rocq_ind_type := ltac:(let T := type of alias_chain_rocq_ind in exact T).
Check eq_refl : alias_chain_elim_type = alias_chain_rocq_ind_type.

(** Reuse the quoted mutual declaration of [alias_indexed] for eliminator generation. *)
Definition alias_indexed_quoted := TemplateSyntacticPositivityTests.LetInAndReduction.alias_indexed_quoted.
MetaRocq Run (test_uniform_eliminator alias_indexed_quoted "alias_indexed_elim" 0).
Scheme alias_indexed_rocq_ind := Induction for alias_indexed Sort Prop.

(** Retain the type of Rocq’s generated induction principle for comparison with the generated
    eliminator. *)
Definition alias_indexed_rocq_ind_type := ltac:(let T := type of alias_indexed_rocq_ind in exact T).
Check eq_refl : alias_indexed_elim_type = alias_indexed_rocq_ind_type.

End RecursiveTelescopeAliases.

Module CorrespondenceTests.
Import utils.
Import BasicAst Universes.
Import PCUICAst.

Import PCUICSyntacticPositivityEliminators PCUICSyntacticPositivityEliminatorsTests.

Module P := PCUICSyntacticPositivityEliminators.
Import PCUICEnvironment.

(** Compare complete optional results: successful bodies erase to the same
    term, while missing components are rejected on both sides. *)
Example empty_body_coincides s :
  match PCUICToTemplate.trans_minductive_body kn block with
  | Some raw => TemplateSyntacticPositivityEliminators.gen_elim_term raw ind [] s =
      option_map PCUICToTemplate.trans (P.gen_elim_term block ind [] s)
  | None => False
  end.
Proof. reflexivity. Qed.

(** Both body generators reject a component beyond the mutual block. *)
Example missing_component_body_coincides s :
  match PCUICToTemplate.trans_minductive_body kn block with
  | Some raw => TemplateSyntacticPositivityEliminators.gen_elim_term raw (mkInd kn 1) [] s =
      option_map PCUICToTemplate.trans (P.gen_elim_term block (mkInd kn 1) [] s)
  | None => False
  end.
Proof. reflexivity. Qed.

(** The standalone type generator agrees with erasure on a valid component. *)
Example empty_type_coincides s :
  match PCUICToTemplate.trans_minductive_body kn block with
  | Some raw => TemplateSyntacticPositivityEliminators.gen_elim_type raw ind [] s =
      option_map PCUICToTemplate.trans (P.gen_elim_type block ind [] s)
  | None => False
  end.
Proof. reflexivity. Qed.

(** The standalone type generators both reject an unavailable component. *)
Example missing_component_type_coincides s :
  match PCUICToTemplate.trans_minductive_body kn block with
  | Some raw => TemplateSyntacticPositivityEliminators.gen_elim_type raw (mkInd kn 1) [] s =
      option_map PCUICToTemplate.trans (P.gen_elim_type block (mkInd kn 1) [] s)
  | None => False
  end.
Proof. reflexivity. Qed.

End CorrespondenceTests.
