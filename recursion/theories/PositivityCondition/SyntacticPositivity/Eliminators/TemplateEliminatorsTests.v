(* Distributed under the terms of the MIT license. *)

(* Quotation and unquotation are deliberately confined to this test file. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Import Loader Ast.
From MetaRocq.Recursion.PositivityCondition.SyntacticPositivity.Eliminators Require Import TemplateEliminators.
From MetaRocq.Recursion.PositivityCondition.SyntacticPositivity.Eliminators Require Import TemplateUniformParameters.
Import TemplateMonad.Common TemplateMonad.Core MRMonadNotation.

Definition quote_inductive (name : qualid)
    : TemplateMonad (inductive * Ast.Env.mutual_inductive_body) :=
  ref <- tmLocate1 name ;;
  match ref with
  | IndRef ind =>
    body <- tmQuoteInductive ind.(inductive_mind) ;;
    tmReturn (ind, body)
  | _ => tmFail "Expected the name of an inductive type"
  end.

Definition quoted_inductive := (inductive * Ast.Env.mutual_inductive_body)%type.

(** Select another component without quoting the mutual block again. *)
Definition select_inductive (quoted : quoted_inductive) (index : Datatypes.nat)
    : quoted_inductive :=
  (mkInd quoted.1.(inductive_mind) index, quoted.2).

(** Kernel-check the generated fixpoint against its type and retain both
    for [Check] and [Print]. *)
Definition test_eliminator (quoted : quoted_inductive) (output : ident) (s : sort)
    : TemplateMonad Datatypes.unit :=
  ty <- tmEval lazy (TemplateEliminators.gen_elim_type quoted.2 quoted.1 [] s) ;;
  body <- tmEval lazy (TemplateEliminators.gen_elim_term quoted.2 quoted.1 [] s) ;;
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
Inductive unit := tt.

MetaRocq Run (tmBind (quote_inductive "unit") (tmDefinition "unit_quoted")).
MetaRocq Run (test_eliminator unit_quoted "unit_elim" Sort.sProp).
Scheme unit_rocq_ind := Induction for unit Sort Prop.
Definition unit_rocq_ind_type := ltac:(let T := type of unit_rocq_ind in exact T).
Check eq_refl : unit_elim_type = unit_rocq_ind_type.


(** Accept: an empty inductive with no constructor. The conclusion must still
    refer to the motive when the constructor traversal is empty. *)
Inductive False : Prop :=.

MetaRocq Run (tmBind (quote_inductive "False") (tmDefinition "False_quoted")).
MetaRocq Run (test_eliminator False_quoted "false_elim" Sort.sProp).
Scheme False_rocq_ind := Induction for False Sort Prop.
Definition False_rocq_ind_type := ltac:(let T := type of False_rocq_ind in exact T).
Check eq_refl : false_elim_type = False_rocq_ind_type.


(** Accept: the successor field creates one induction hypothesis immediately
    after its argument. Inserting it must preserve the constructor application. *)
Inductive nat : Type :=
| zero : nat
| suc : nat -> nat.

MetaRocq Run (tmBind (quote_inductive "nat") (tmDefinition "nat_quoted")).
MetaRocq Run (test_eliminator nat_quoted "nat_elim" Sort.sProp).
Scheme nat_rocq_ind := Induction for nat Sort Prop.
Definition nat_rocq_ind_type := ltac:(let T := type of nat_rocq_ind in exact T).
Check eq_refl : nat_elim_type = nat_rocq_ind_type.


(** Accept: two constructors create separate premises. This exercises
    constructor traversal without any recursive fields or argument binders. *)
Inductive bool : Type :=
| true : bool
| false : bool.

MetaRocq Run (tmBind (quote_inductive "bool") (tmDefinition "bool_quoted")).
MetaRocq Run (test_eliminator bool_quoted "bool_elim" Sort.sProp).
Scheme bool_rocq_ind := Induction for bool Sort Prop.
Definition bool_rocq_ind_type := ltac:(let T := type of bool_rocq_ind in exact T).
Check eq_refl : bool_elim_type = bool_rocq_ind_type.


(** Accept: two recursive fields are followed by an unrelated Boolean field.
    Both recursive fields need hypotheses, but the final field must get none;
    constructor arguments must exclude the inserted hypotheses. Test the order. *)
Inductive bnat : Type :=
| bO : bnat
| bS : bnat -> bnat -> bool -> bnat.

MetaRocq Run (tmBind (quote_inductive "bnat") (tmDefinition "bnat_quoted")).
MetaRocq Run (test_eliminator bnat_quoted "bnat_elim" Sort.sProp).
Scheme bnat_rocq_ind := Induction for bnat Sort Prop.
Definition bnat_rocq_ind_type := ltac:(let T := type of bnat_rocq_ind in exact T).
Check eq_refl : bnat_elim_type = bnat_rocq_ind_type.


(** Accept: test a recursive argument that is a function type. Its hypothesis
    must quantify the function's argument and apply the motive to [f n]. *)
Inductive ftree : Type :=
| fleaf : ftree
| fnode : (nat -> ftree) -> ftree.

MetaRocq Run (tmBind (quote_inductive "ftree") (tmDefinition "ftree_quoted")).
MetaRocq Run (test_eliminator ftree_quoted "ftree_elim" Sort.sProp).
Scheme ftree_rocq_ind := Induction for ftree Sort Prop.
Definition ftree_rocq_ind_type := ltac:(let T := type of ftree_rocq_ind in exact T).
Check eq_refl : ftree_elim_type = ftree_rocq_ind_type.


(** Accept: test a recursive argument that is a function type with two arguments
    of different type. Test the rebuilding its hypothesis must preserve their
    order and apply the field to both arguments. *)
Inductive ftree2 : Type :=
| fleaf2 : ftree2
| fnode2 : (nat -> bool -> ftree2) -> ftree2.

MetaRocq Run (tmBind (quote_inductive "ftree2") (tmDefinition "ftree2_quoted")).
MetaRocq Run (test_eliminator ftree2_quoted "ftree2_elim" Sort.sProp).
Scheme ftree2_rocq_ind := Induction for ftree2 Sort Prop.
Definition ftree2_rocq_ind_type := ltac:(let T := type of ftree2_rocq_ind in exact T).
Check eq_refl : ftree2_elim_type = ftree2_rocq_ind_type.

End Basic.

Import Basic.


Module Indexed.

(** Accept: a recursive field has index [n], while its constructor returns
    index [suc n]. The hypothesis and conclusion must apply the motive to
    their respective indices after inserting the hypothesis binder. *)
Inductive vec1 : nat -> Type :=
| vnil1 : vec1 zero
| vcons1 n : vec1 n -> vec1 (suc n).

MetaRocq Run (tmBind (quote_inductive "vec1") (tmDefinition "vec1_quoted")).
MetaRocq Run (test_eliminator vec1_quoted "vec1_elim" Sort.sProp).
Scheme vec1_rocq_ind := Induction for vec1 Sort Prop.
Definition vec1_rocq_ind_type := ltac:(let T := type of vec1_rocq_ind in exact T).
Check eq_refl : vec1_elim_type = vec1_rocq_ind_type.


(** A function-valued recursive argument uses a let-bound index. The
    recursive call forwards the shared arguments under both local binders. *)
Inductive indexed_tree : nat -> Type :=
| indexed_node : (forall n : nat, let k := n in indexed_tree k) -> indexed_tree zero.

MetaRocq Run (tmBind (quote_inductive "indexed_tree") (tmDefinition "indexed_tree_quoted")).
MetaRocq Run (test_eliminator indexed_tree_quoted "indexed_tree_elim" Sort.sProp).
Scheme indexed_tree_rocq_ind := Induction for indexed_tree Sort Prop.
Definition indexed_tree_rocq_ind_type := ltac:(let T := type of indexed_tree_rocq_ind in exact T).
Check eq_refl : indexed_tree_elim_type = indexed_tree_rocq_ind_type.


(** Accept: two indices have different types and both change between the
    recursive field and the constructor result. Their order must be preserved,
    using [n, false] in the hypothesis and [suc n, true] in the conclusion. *)
Inductive vec2 : nat -> bool -> Type :=
| vnil2 : vec2 zero true
| vcons2 n : vec2 n false -> vec2 (suc n) true.

MetaRocq Run (tmBind (quote_inductive "vec2") (tmDefinition "vec2_quoted")).
MetaRocq Run (test_eliminator vec2_quoted "vec2_elim" Sort.sProp).
Scheme vec2_rocq_ind := Induction for vec2 Sort Prop.
Definition vec2_rocq_ind_type := ltac:(let T := type of vec2_rocq_ind in exact T).
Check eq_refl : vec2_elim_type = vec2_rocq_ind_type.


(** Accept: a recursive function field returns trees at the constructor's
    index [n]. Its hypothesis quantifies a fresh function argument [m], but
    must keep [n] as the index; the constructor result instead uses [suc n]. *)
Inductive vectree : nat -> Type :=
| vleaf : vectree zero
| vnode : forall n, (nat -> vectree n) -> vectree (suc n).

MetaRocq Run (tmBind (quote_inductive "vectree") (tmDefinition "vectree_quoted")).
MetaRocq Run (test_eliminator vectree_quoted "vectree_elim" Sort.sProp).
Scheme vectree_rocq_ind := Induction for vectree Sort Prop.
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
Definition teven_rocq_ind_type := ltac:(let T := type of teven_rocq_ind in exact T).
Check eq_refl : teven_elim_type = teven_rocq_ind_type.

Definition todd_quoted := select_inductive teven_quoted 1.
MetaRocq Run (test_eliminator todd_quoted "todd_elim" Sort.sProp).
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
Definition tree_rocq_ind_type := ltac:(let T := type of tree_rocq_ind in exact T).
Check eq_refl : tree_elim_type = tree_rocq_ind_type.

Definition forest_quoted := select_inductive tree_quoted 1.
MetaRocq Run (test_eliminator forest_quoted "forest_elim" Sort.sProp).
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
Definition even_rocq_ind_type := ltac:(let T := type of even_rocq_ind in exact T).
Check eq_refl : even_elim_type = even_rocq_ind_type.

Definition odd_quoted := select_inductive even_quoted 1.
MetaRocq Run (test_eliminator odd_quoted "odd_elim" Sort.sProp).
Definition odd_rocq_ind_type := ltac:(let T := type of odd_rocq_ind in exact T).
Check eq_refl : odd_elim_type = odd_rocq_ind_type.

End Mutual.


Module UniformParameters.

(** A recursive list preserves its parameter. It belongs outside the motive
    and must be omitted from the recursive hypothesis's arguments. *)
Inductive list (A : Type) : Type :=
| nil : list A
| cons : A -> list A -> list A.

MetaRocq Run (tmBind (quote_inductive "list") (tmDefinition "list_quoted")).
MetaRocq Run (test_uniform_eliminator list_quoted "list_elim" 1).
Scheme list_rocq_ind := Induction for list Sort Prop.
Definition list_rocq_ind_type := ltac:(let T := type of list_rocq_ind in exact T).
Check eq_refl : list_elim_type = list_rocq_ind_type.


(** Without recursive fields, both parameters are uniform. Ordinary fields
    must not constrain the count. *)
Inductive prod (A B : Type) : Type :=
| pair : A -> B -> prod A B.

MetaRocq Run (tmBind (quote_inductive "prod") (tmDefinition "prod_quoted")).
MetaRocq Run (test_uniform_eliminator prod_quoted "prod_elim" 2).
Scheme prod_rocq_ind := Induction for prod Sort Prop.
Definition prod_rocq_ind_type := ltac:(let T := type of prod_rocq_ind in exact T).
Check eq_refl : prod_elim_type = prod_rocq_ind_type.


(** Propositional parameters remain uniform across constructors with different
    numbers of fields, even without recursive occurrences. *)
Inductive orbis (A B : Prop) : Prop :=
| orbis_introl : A -> orbis A B
| orbis_intror : A -> B -> orbis A B.

MetaRocq Run (tmBind (quote_inductive "orbis") (tmDefinition "orbis_quoted")).
MetaRocq Run (test_uniform_eliminator orbis_quoted "orbis_elim" 2).
Scheme orbis_rocq_ind := Induction for orbis Sort Prop.
Definition orbis_rocq_ind_type := ltac:(let T := type of orbis_rocq_ind in exact T).
Check eq_refl : orbis_elim_type = orbis_rocq_ind_type.


(** The parameter is preserved under two function binders. The comparison
    must account for both binders and the hypothesis must quantify over them. *)
Inductive ftreep2 (A : Type) : Type :=
| fleafp2 : A -> ftreep2 A
| fnodep2 : (nat -> bool -> ftreep2 A) -> ftreep2 A.

MetaRocq Run (tmBind (quote_inductive "ftreep2") (tmDefinition "ftreep2_quoted")).
MetaRocq Run (test_uniform_eliminator ftreep2_quoted "ftreep2_elim" 1).
Scheme ftreep2_rocq_ind := Induction for ftreep2 Sort Prop.
Definition ftreep2_rocq_ind_type := ltac:(let T := type of ftreep2_rocq_ind in exact T).
Check eq_refl : ftreep2_elim_type = ftreep2_rocq_ind_type.


(** A function returning the parameter is not a recursive field. Its bound
    variables must not make the parameter look like a mutual-block reference. *)
Inductive tricky (A : Type) : Type :=
| tricky1 : (bool -> A) -> tricky A.

MetaRocq Run (tmBind (quote_inductive "tricky") (tmDefinition "tricky_quoted")).
MetaRocq Run (test_uniform_eliminator tricky_quoted "tricky_elim" 1).
Scheme tricky_rocq_ind := Induction for tricky Sort Prop.
Definition tricky_rocq_ind_type := ltac:(let T := type of tricky_rocq_ind in exact T).
Check eq_refl : tricky_elim_type = tricky_rocq_ind_type.


(** Recursion preserves the parameter while changing the result index.
    Only the index and scrutinee remain arguments of the motive. *)
Inductive vec3 (A : Type) : nat -> Type :=
| vnil3 : vec3 A zero
| vcons3 n : A -> vec3 A n -> vec3 A (suc n).

MetaRocq Run (tmBind (quote_inductive "vec3") (tmDefinition "vec3_quoted")).
MetaRocq Run (test_uniform_eliminator vec3_quoted "vec3_elim" 1).
Scheme vec3_rocq_ind := Induction for vec3 Sort Prop.
Definition vec3_rocq_ind_type := ltac:(let T := type of vec3_rocq_ind in exact T).
Check eq_refl : vec3_elim_type = vec3_rocq_ind_type.


(** Two uniform parameters coexist with two indices and no recursion.
    Constructor result indices must not be mistaken for parameter arguments. *)
Inductive vec4 (A B : Type) : nat -> bool -> Type :=
| vnil4 (a : A) : vec4 A B zero true
| vcons4 (b : B) n : vec4 A B n false.

MetaRocq Run (tmBind (quote_inductive "vec4") (tmDefinition "vec4_quoted")).
MetaRocq Run (test_uniform_eliminator vec4_quoted "vec4_elim" 2).
Scheme vec4_rocq_ind := Induction for vec4 Sort Prop.
Definition vec4_rocq_ind_type := ltac:(let T := type of vec4_rocq_ind in exact T).
Check eq_refl : vec4_elim_type = vec4_rocq_ind_type.


(** The second uniform parameter depends on the first. The index has that
    same dependent type, so splitting the parameter context must preserve it. *)
Inductive myeq (A : Type) (x : A) : A -> Prop :=
| myeq_refl : myeq A x x.

MetaRocq Run (tmBind (quote_inductive "myeq") (tmDefinition "myeq_quoted")).
MetaRocq Run (test_uniform_eliminator myeq_quoted "myeq_elim" 2).
Scheme myeq_rocq_ind := Induction for myeq Sort Prop.
Definition myeq_rocq_ind_type := ltac:(let T := type of myeq_rocq_ind in exact T).
Check eq_refl : myeq_elim_type = myeq_rocq_ind_type.


(** A constructed index mentions the uniform parameter. The recursive field
    is direct despite the list expression in its index. *)
Inductive food (A : Type) : list A -> Type :=
| cf : food A (nil A) -> food A (nil A).

MetaRocq Run (tmBind (quote_inductive "food") (tmDefinition "food_quoted")).
MetaRocq Run (test_uniform_eliminator food_quoted "food_elim" 1).
Scheme food_rocq_ind := Induction for food Sort Prop.
Definition food_rocq_ind_type := ltac:(let T := type of food_rocq_ind in exact T).
Check eq_refl : food_elim_type = food_rocq_ind_type.


(** Dependent function binders precede recursion with two uniform parameters.
    The relation and its proof must retain their dependencies in the hypothesis. *)
Inductive ACC (A : Type) (R : A -> A -> Prop) : A -> Prop :=
| ACC_intro : forall x, (forall y, R y x -> ACC A R y) -> ACC A R x.

MetaRocq Run (tmBind (quote_inductive "ACC") (tmDefinition "ACC_quoted")).
MetaRocq Run (test_uniform_eliminator ACC_quoted "ACC_elim" 2).
Scheme ACC_rocq_ind := Induction for ACC Sort Prop.
Definition ACC_rocq_ind_type := ltac:(let T := type of ACC_rocq_ind in exact T).
Check eq_refl : ACC_elim_type = ACC_rocq_ind_type.


(** Function-valued recursion combines a uniform parameter with an index.
    Both function binders must be traversed before comparing the parameter. *)
Inductive vectree2 (A : Type) : nat -> Type :=
| vleaf2 : A -> vectree2 A zero
| vnode2 : forall n, (nat -> bool -> vectree2 A n) -> vectree2 A (suc n).

MetaRocq Run (tmBind (quote_inductive "vectree2") (tmDefinition "vectree2_quoted")).
MetaRocq Run (test_uniform_eliminator vectree2_quoted "vectree2_elim" 1).
Scheme vectree2_rocq_ind := Induction for vectree2 Sort Prop.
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
Definition param_ind_mut0_rocq_ind_type := ltac:(let T := type of param_ind_mut0_rocq_ind in exact T).
Check eq_refl : param_ind_mut0_elim_type = param_ind_mut0_rocq_ind_type.

Definition param_ind_mut1_quoted := select_inductive param_ind_mut0_quoted 1.
MetaRocq Run (test_uniform_eliminator param_ind_mut1_quoted "param_ind_mut1_elim" 1).
Definition param_ind_mut1_rocq_ind_type := ltac:(let T := type of param_ind_mut1_rocq_ind in exact T).
Check eq_refl : param_ind_mut1_elim_type = param_ind_mut1_rocq_ind_type.

Definition param_ind_mut2_quoted := select_inductive param_ind_mut0_quoted 2.
MetaRocq Run (test_uniform_eliminator param_ind_mut2_quoted "param_ind_mut2_elim" 1).
Definition param_ind_mut2_rocq_ind_type := ltac:(let T := type of param_ind_mut2_rocq_ind in exact T).
Check eq_refl : param_ind_mut2_elim_type = param_ind_mut2_rocq_ind_type.

End UniformParameters.

Import UniformParameters.


Module NonUniformParameters.

(** Changing the only parameter to a product leaves no uniform prefix.
    The product occurs as a parameter of direct recursion, not as nesting. *)
Inductive nu_list (A : Type) : Type :=
| nu_nil : nu_list A
| nu_cons : nu_list (prod A A) -> nu_list A.

MetaRocq Run (tmBind (quote_inductive "nu_list") (tmDefinition "nu_list_quoted")).
MetaRocq Run (test_uniform_eliminator nu_list_quoted "nu_list_elim" 0).
Scheme nu_list_rocq_ind := Induction for nu_list Sort Prop.
Definition nu_list_rocq_ind_type := ltac:(let T := type of nu_list_rocq_ind in exact T).
Check eq_refl : nu_list_elim_type = nu_list_rocq_ind_type.


(** Only the first parameter is uniform. The unchanged third parameter
    cannot extend the prefix past the changed second parameter. *)
Inductive mixed1 (A B C : Type) : Type :=
| mc11 : mixed1 A B C
| mc12 : mixed1 A nat C -> mixed1 A B C.

MetaRocq Run (tmBind (quote_inductive "mixed1") (tmDefinition "mixed1_quoted")).
MetaRocq Run (test_uniform_eliminator mixed1_quoted "mixed1_elim" 1).
Scheme mixed1_rocq_ind := Induction for mixed1 Sort Prop.
Definition mixed1_rocq_ind_type := ltac:(let T := type of mixed1_rocq_ind in exact T).
Check eq_refl : mixed1_elim_type = mixed1_rocq_ind_type.


(** Different constructors preserve different prefixes. The common count
    must include the second constructor, which changes the first parameter. *)
Inductive mixed2 (A B C : Type) : Type :=
| mc21 : mixed2 A bool C -> mixed2 A B C
| mc22 : mixed2 nat B C -> mixed2 A B C.

MetaRocq Run (tmBind (quote_inductive "mixed2") (tmDefinition "mixed2_quoted")).
MetaRocq Run (test_uniform_eliminator mixed2_quoted "mixed2_elim" 0).
Scheme mixed2_rocq_ind := Induction for mixed2 Sort Prop.
Definition mixed2_rocq_ind_type := ltac:(let T := type of mixed2_rocq_ind in exact T).
Check eq_refl : mixed2_elim_type = mixed2_rocq_ind_type.


(** Several constructors and fields shorten the common prefix at different
    positions. Ordinary fields shift references, and swapping parameters
    must be distinguished from preserving them. Every recursive field counts. *)
Inductive mixed3 (A B C D : Type) : Type :=
| mc31 : mixed3 A B C bool -> nat -> mixed3 A B C D
| mc32 : mixed3 A B nat D -> nat -> mixed3 A B C D
| mc33 : nat -> mixed3 A B bool D -> mixed3 A B C D
| mc34 : mixed3 nat B C D -> mixed3 A B C D -> mixed3 A B C D
| mc35 : mixed3 A nat C D -> mixed3 B A C D -> mixed3 A B C D.

MetaRocq Run (tmBind (quote_inductive "mixed3") (tmDefinition "mixed3_quoted")).
MetaRocq Run (test_uniform_eliminator mixed3_quoted "mixed3_elim" 0).
Scheme mixed3_rocq_ind := Induction for mixed3 Sort Prop.
Definition mixed3_rocq_ind_type := ltac:(let T := type of mixed3_rocq_ind in exact T).
Check eq_refl : mixed3_elim_type = mixed3_rocq_ind_type.


(** A term-valued parameter changes to its successor. Non-uniformity must
    not depend on the parameter being a type, or confuse it with an index. *)
Inductive nu_vec (n : nat) : Type :=
| vnil_pa : nu_vec n
| vcons_pa : nu_vec (suc n) -> nu_vec n.

MetaRocq Run (tmBind (quote_inductive "nu_vec") (tmDefinition "nu_vec_quoted")).
MetaRocq Run (test_uniform_eliminator nu_vec_quoted "nu_vec_elim" 0).
Scheme nu_vec_rocq_ind := Induction for nu_vec Sort Prop.
Definition nu_vec_rocq_ind_type := ltac:(let T := type of nu_vec_rocq_ind in exact T).
Check eq_refl : nu_vec_elim_type = nu_vec_rocq_ind_type.


(** A parameter changes beneath two function binders. Traversing a function
    field must detect this change as well as build its pointwise hypothesis. *)
Inductive nu_ftree2 (A : Type) : Type :=
| nufleaf2 : A -> nu_ftree2 A
| nufnode2 : (nat -> bool -> nu_ftree2 (prod A A)) -> nu_ftree2 A.

MetaRocq Run (tmBind (quote_inductive "nu_ftree2") (tmDefinition "nu_ftree2_quoted")).
MetaRocq Run (test_uniform_eliminator nu_ftree2_quoted "nu_ftree2_elim" 0).
Scheme nu_ftree2_rocq_ind := Induction for nu_ftree2 Sort Prop.
Definition nu_ftree2_rocq_ind_type := ltac:(let T := type of nu_ftree2_rocq_ind in exact T).
Check eq_refl : nu_ftree2_elim_type = nu_ftree2_rocq_ind_type.


(** The relation stays uniform while the numeric parameter changes.
    Fields depending on both precede recursion and shift their references. *)
Inductive sAll2i (R : nat -> bool -> bool -> Type) (n : nat) : Type :=
| sAll2i_nil : sAll2i R n
| sAll2i_cons : forall a b, R n a b -> sAll2i R (suc n) -> sAll2i R n.

MetaRocq Run (tmBind (quote_inductive "sAll2i") (tmDefinition "sAll2i_quoted")).
MetaRocq Run (test_uniform_eliminator sAll2i_quoted "sAll2i_elim" 1).
Scheme sAll2i_rocq_ind := Induction for sAll2i Sort Prop.
Definition sAll2i_rocq_ind_type := ltac:(let T := type of sAll2i_rocq_ind in exact T).
Check eq_refl : sAll2i_elim_type = sAll2i_rocq_ind_type.


(** Three dependent uniform parameters precede a changing numeric parameter
    and two list indices. The motive must retain the non-uniform parameter
    and both indices, including their changed recursive arguments. *)
Inductive All2i (A B : Type) (R : nat -> A -> B -> Type) (n : nat)
    : list A -> list B -> Type :=
| All2i_nil : All2i A B R n (nil A) (nil B)
| All2i_cons : forall a b lA lB, R n a b -> All2i A B R (suc n) lA lB ->
    All2i A B R n (cons A a lA) (cons B b lB).

MetaRocq Run (tmBind (quote_inductive "All2i") (tmDefinition "All2i_quoted")).
MetaRocq Run (test_uniform_eliminator All2i_quoted "All2i_elim" 3).
Scheme All2i_rocq_ind := Induction for All2i Sort Prop.
Definition All2i_rocq_ind_type := ltac:(let T := type of All2i_rocq_ind in exact T).
Check eq_refl : All2i_elim_type = All2i_rocq_ind_type.

End NonUniformParameters.


Module LetInAndReduction.

(** Accept: both indices refer to [c], and an unused let follows the recursive
    field. Inserting the hypothesis must preserve these references across
    the let and retain it before the premise's conclusion. *)
Inductive diag : nat -> nat -> Type :=
| dcons c : diag c c -> let _ := c in diag c c.

MetaRocq Run (tmBind (quote_inductive "diag") (tmDefinition "diag_quoted")).
MetaRocq Run (test_uniform_eliminator diag_quoted "diag_elim" 0).
Scheme diag_rocq_ind := Induction for diag Sort Prop.
Definition diag_rocq_ind_type := ltac:(let T := type of diag_rocq_ind in exact T).
Check eq_refl : diag_elim_type = diag_rocq_ind_type.


(** Accept: the constructor's result index is the local definition [x := suc n].
    The premise must retain that let and apply the motive at [x], without
    passing [x] as an extra argument to the constructor. *)
Inductive crazy1 : nat -> Type :=
| crazy1_z : crazy1 zero
| crazy1_s (n : nat) : let x := suc n in crazy1 x.

MetaRocq Run (tmBind (quote_inductive "crazy1") (tmDefinition "crazy1_quoted")).
MetaRocq Run (test_uniform_eliminator crazy1_quoted "crazy1_elim" 0).
Scheme crazy1_rocq_ind := Induction for crazy1 Sort Prop.
Definition crazy1_rocq_ind_type := ltac:(let T := type of crazy1_rocq_ind in exact T).
Check eq_refl : crazy1_elim_type = crazy1_rocq_ind_type.


(** Accept: recursion uses [x := prod A A], so the parameter is non-uniform.
    The motive must quantify over the parameter, and the hypothesis must use
    [x] while the constructor conclusion uses [A]. The let is retained. *)
Inductive nu_let2 (A : Type) : Type :=
| nu_let2_nil : nu_let2 A
| nu_let2_cons : let x := prod A A in nu_let2 x -> nu_let2 A.

MetaRocq Run (tmBind (quote_inductive "nu_let2") (tmDefinition "nu_let2_quoted")).
MetaRocq Run (test_uniform_eliminator nu_let2_quoted "nu_let2_elim" 0).
Scheme nu_let2_rocq_ind := Induction for nu_let2 Sort Prop.
Definition nu_let2_rocq_ind_type := ltac:(let T := type of nu_let2_rocq_ind in exact T).
Check eq_refl : nu_let2_elim_type = nu_let2_rocq_ind_type.


(** Accept: an anonymous, unused let follows the only recursive field.
    The premise must retain it after the induction hypothesis, but the
    application of [C1] must still contain only the recursive field. *)
Inductive I1 : Set := C1 (_ : I1) (_ := zero).

MetaRocq Run (tmBind (quote_inductive "I1") (tmDefinition "I1_quoted")).
MetaRocq Run (test_uniform_eliminator I1_quoted "I1_elim" 0).
Scheme I1_rocq_ind := Induction for I1 Sort Prop.
Definition I1_rocq_ind_type := ltac:(let T := type of I1_rocq_ind in exact T).
Check eq_refl : I1_elim_type = I1_rocq_ind_type.


(** Two parameter lets define the types of later parameters and the index.
    The generator counts the four uniform assumptions [A], [B], [f], and [g].
    The lets occur inside the generated fixpoint. *)
Inductive LetInIndices (A B : Prop) (E := A) (F := B) (f g : E -> F) : E -> Set :=
| CIn : forall e : E, LetInIndices A B f g e.

MetaRocq Run (tmBind (quote_inductive "LetInIndices") (tmDefinition "LetInIndices_quoted")).
MetaRocq Run (test_uniform_eliminator LetInIndices_quoted "LetInIndices_elim" 4).
Scheme LetInIndices_rocq_ind := Induction for LetInIndices Sort Prop.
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
Inductive nu_let1 (A : Type) : Type :=
| nu_let1_nil : nu_let1 A
| nu_let1_cons : let x := A in nu_let1 x -> nu_let1 A.

MetaRocq Run (tmBind (quote_inductive "nu_let1") (tmDefinition "nu_let1_quoted")).
MetaRocq Run (test_uniform_eliminator nu_let1_quoted "nu_let1_elim" 0).
(** Rocq unfolds the parameter alias and keeps A uniform; our motive quantifies over A. *)
Scheme nu_let1_rocq_ind := Induction for nu_let1 Sort Prop.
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
Definition nu_beta_rocq_ind_type := ltac:(let T := type of nu_beta_rocq_ind in exact T).
Fail Check eq_refl : nu_beta_elim_type = nu_beta_rocq_ind_type.


Definition parameter_identity (A : Type) := A.

(** Unfolding parameter_identity (delta), then beta reduction, exposes A.
    Our syntactic uniformity check leaves the parameter non-uniform. *)
Inductive nu_delta (A : Type) : Type :=
| nu_delta_nil : nu_delta A
| nu_delta_cons : nu_delta (parameter_identity A) -> nu_delta A.

MetaRocq Run (tmBind (quote_inductive "nu_delta") (tmDefinition "nu_delta_quoted")).
MetaRocq Run (test_uniform_eliminator nu_delta_quoted "nu_delta_elim" 0).
Scheme nu_delta_rocq_ind := Induction for nu_delta Sort Prop.
Definition nu_delta_rocq_ind_type := ltac:(let T := type of nu_delta_rocq_ind in exact T).
Fail Check eq_refl : nu_delta_elim_type = nu_delta_rocq_ind_type.

End UniformParametersDifferenceWithRocq.


Module RecursiveTelescopeAliases.

(** Definitions retain their place after induction hypotheses but introduce
    neither constructor arguments nor additional induction hypotheses. *)

Inductive alias_prop : Prop :=
| alias_intro (p : alias_prop) (q := p) : alias_prop.

MetaRocq Run (tmBind (quote_inductive "alias_prop") (tmDefinition "alias_prop_quoted")).
MetaRocq Run (test_uniform_eliminator alias_prop_quoted "alias_prop_elim" 0).
Scheme alias_prop_rocq_ind := Induction for alias_prop Sort Prop.
Definition alias_prop_rocq_ind_type := ltac:(let T := type of alias_prop_rocq_ind in exact T).
Check eq_refl : alias_prop_elim_type = alias_prop_rocq_ind_type.


Inductive alias_type : Type :=
| alias_leaf : alias_type
| alias_node (p : alias_type) (q := p) (r : alias_type) : alias_type.

MetaRocq Run (tmBind (quote_inductive "alias_type") (tmDefinition "alias_type_quoted")).
MetaRocq Run (test_uniform_eliminator alias_type_quoted "alias_type_elim" 0).
Scheme alias_type_rocq_ind := Induction for alias_type Sort Prop.
Definition alias_type_rocq_ind_type := ltac:(let T := type of alias_type_rocq_ind in exact T).
Check eq_refl : alias_type_elim_type = alias_type_rocq_ind_type.


Inductive alias_fun : Type :=
| fun_leaf : alias_fun
| fun_node (f : Datatypes.nat -> alias_fun) (g := f) : alias_fun.

MetaRocq Run (tmBind (quote_inductive "alias_fun") (tmDefinition "alias_fun_quoted")).
MetaRocq Run (test_uniform_eliminator alias_fun_quoted "alias_fun_elim" 0).
Scheme alias_fun_rocq_ind := Induction for alias_fun Sort Prop.
Definition alias_fun_rocq_ind_type := ltac:(let T := type of alias_fun_rocq_ind in exact T).
Check eq_refl : alias_fun_elim_type = alias_fun_rocq_ind_type.


Inductive alias_chain : Type :=
| chain_leaf : alias_chain
| chain_node (p : alias_chain) (q := p) (r := q) : alias_chain.

MetaRocq Run (tmBind (quote_inductive "alias_chain") (tmDefinition "alias_chain_quoted")).
MetaRocq Run (test_uniform_eliminator alias_chain_quoted "alias_chain_elim" 0).
Scheme alias_chain_rocq_ind := Induction for alias_chain Sort Prop.
Definition alias_chain_rocq_ind_type := ltac:(let T := type of alias_chain_rocq_ind in exact T).
Check eq_refl : alias_chain_elim_type = alias_chain_rocq_ind_type.


Inductive alias_indexed : Datatypes.nat -> Type :=
| indexed_leaf : alias_indexed 0
| indexed_node n (p : alias_indexed n) (q := p) (r : alias_indexed n) : alias_indexed (S n).

MetaRocq Run (tmBind (quote_inductive "alias_indexed") (tmDefinition "alias_indexed_quoted")).
MetaRocq Run (test_uniform_eliminator alias_indexed_quoted "alias_indexed_elim" 0).
Scheme alias_indexed_rocq_ind := Induction for alias_indexed Sort Prop.
Definition alias_indexed_rocq_ind_type := ltac:(let T := type of alias_indexed_rocq_ind in exact T).
Check eq_refl : alias_indexed_elim_type = alias_indexed_rocq_ind_type.

End RecursiveTelescopeAliases.


Module NotCovered.

(** Not covered: an index let precedes the structural argument of the
    generated fixpoint. The local PCUIC well-formedness condition excludes
    this telescope. *)
Inductive eq1 : forall A : Type, let B := A in A -> Prop :=
| refl1 : eq1 True I.


(** Not covered: the final index depends on a local definition in the
    index telescope. That let lies before the structural argument, so this
    example is outside the local PCUIC well-formedness fragment. *)
Inductive eq2 (A : Type) (a : A)
    : forall B C : Type, let D := prod A (prod B C) in D -> Prop :=
| refl2 : eq2 A a unit bool (pair _ _ a (pair _ _ tt true)).


(** Not covered: recursion changes [B], leaving no uniform parameter.
    The parameter let [A := nat] consequently lies inside the fixpoint,
    before its structural argument. *)
Inductive IND6 (B : Type) (A := nat) : A -> Type :=
| CONS6 n : IND6 (prod B B) n -> IND6 B n.


(** Not covered: a local definition contains the recursive type. Finding
    the recursive field would require unfolding that definition. *)
Inductive rc_let (A : Type) : Type :=
| rc_letz : rc_let A
| rc_lets (a : A) : let x := rc_let A in x -> rc_let A.


(** Not covered: the second recursive field hides its head in a let value.
    The explicit first field does not make that hidden occurrence acceptable. *)
Inductive rc_letpar (A : Prop) : Type :=
| rc_letparz : rc_letpar A
| rc_letpars (n m : nat) : rc_letpar A -> (let y := rc_letpar A in y) -> rc_letpar A.


Definition id : Type -> Type := fun x => x.

(** Not covered: the second recursive field is hidden by the global identity
    function. Recognizing it requires unfolding [id] and beta reduction;
    the syntactic check rejects this occurrence. The general positivity
    checker accepts it by reducing the field's type. *)
Inductive redEnv : Type :=
| redEnv0 : redEnv
| redEnv1 : redEnv -> id redEnv -> redEnv.


(** Not covered: the constructor's result parameter reduces to [A], but its
    unreduced expression mentions [IND1]. Rocq accepts it; Rocq4All's current
    positivity check rejects that occurrence in the conclusion's arguments.
    There is no recursive field in this example. *)
Inductive IND1 (A:Type) := CONS1 : IND1 ((fun x => A) IND1).


(** Not covered: the recursive parameter reduces to [A], so recognizing it
    as uniform requires beta reduction. Rocq4All's current positivity check
    also rejects the occurrence of [IND4] inside that unreduced argument,
    although Rocq accepts the declaration. *)
Inductive IND4 (A:Type) : Type :=
| CONS4 : IND4 ((fun x => A) IND4) -> IND4 A.


(** Not covered: the parameter let defines a function that discards its
    argument. Unfolding [T] in the constructor result still leaves a beta
    redex. Rocq4All's current positivity check rejects the occurrence of
    [IND2] in that result argument; Rocq accepts it after reduction. *)
Inductive IND2 (A:Type) (T:=fun _ : Type->Type => A) : Type :=
| CONS2 : IND2 A -> IND2 (T IND2).


(** Not covered: recursion uses [T IND3] instead of [A]. Resolving the let
    reveals a function application, so beta reduction is still needed to
    recognize uniformity. The unreduced argument also contains [IND3],
    which Rocq4All's current positivity check rejects but Rocq reduces away. *)
Inductive IND3 (A:Type) (T:=fun _ : Type->Type => A) : Type :=
| CONS3 : IND3 (T IND3) -> IND3 A.

End NotCovered.
