(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Import Loader Ast TemplateBasicAst.
From MetaRocq.Recursion.PositivityCondition.SyntacticPositivity Require Import TemplateSyntacticPositivity.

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


Module Basic.

Inductive unit := tt.

MetaRocq Run (tmBind (quote_inductive "unit") (tmDefinition "unit_quoted")).
Check eq_refl :
  check_syntactic_positivity unit_quoted.1.(inductive_mind) unit_quoted.2 = Datatypes.true.


Inductive False : Prop :=.

MetaRocq Run (tmBind (quote_inductive "False") (tmDefinition "False_quoted")).
Check eq_refl :
  check_syntactic_positivity False_quoted.1.(inductive_mind) False_quoted.2 = Datatypes.true.


Inductive nat : Type :=
| zero : nat
| suc : nat -> nat.

MetaRocq Run (tmBind (quote_inductive "nat") (tmDefinition "nat_quoted")).
Check eq_refl :
  check_syntactic_positivity nat_quoted.1.(inductive_mind) nat_quoted.2 = Datatypes.true.


Inductive bool : Type :=
| true : bool
| false : bool.

MetaRocq Run (tmBind (quote_inductive "bool") (tmDefinition "bool_quoted")).
Check eq_refl :
  check_syntactic_positivity bool_quoted.1.(inductive_mind) bool_quoted.2 = Datatypes.true.


Inductive bnat : Type :=
| bO : bnat
| bS : bnat -> bnat -> bool -> bnat.

MetaRocq Run (tmBind (quote_inductive "bnat") (tmDefinition "bnat_quoted")).
Check eq_refl :
  check_syntactic_positivity bnat_quoted.1.(inductive_mind) bnat_quoted.2 = Datatypes.true.


Inductive ftree : Type :=
| fleaf : ftree
| fnode : (nat -> ftree) -> ftree.

MetaRocq Run (tmBind (quote_inductive "ftree") (tmDefinition "ftree_quoted")).
Check eq_refl :
  check_syntactic_positivity ftree_quoted.1.(inductive_mind) ftree_quoted.2 = Datatypes.true.


Inductive ftree2 : Type :=
| fleaf2 : ftree2
| fnode2 : (nat -> bool -> ftree2) -> ftree2.

MetaRocq Run (tmBind (quote_inductive "ftree2") (tmDefinition "ftree2_quoted")).
Check eq_refl :
  check_syntactic_positivity ftree2_quoted.1.(inductive_mind) ftree2_quoted.2 = Datatypes.true.

End Basic.

Import Basic.


Module Indexed.

Inductive vec1 : nat -> Type :=
| vnil1 : vec1 zero
| vcons1 n : vec1 n -> vec1 (suc n).

MetaRocq Run (tmBind (quote_inductive "vec1") (tmDefinition "vec1_quoted")).
Check eq_refl :
  check_syntactic_positivity vec1_quoted.1.(inductive_mind) vec1_quoted.2 = Datatypes.true.


Inductive vec2 : nat -> bool -> Type :=
| vnil2 : vec2 zero true
| vcons2 n : vec2 n false -> vec2 (suc n) true.

MetaRocq Run (tmBind (quote_inductive "vec2") (tmDefinition "vec2_quoted")).
Check eq_refl :
  check_syntactic_positivity vec2_quoted.1.(inductive_mind) vec2_quoted.2 = Datatypes.true.


Inductive vectree : nat -> Type :=
| vleaf : vectree zero
| vnode : forall n, (nat -> vectree n) -> vectree (suc n).

MetaRocq Run (tmBind (quote_inductive "vectree") (tmDefinition "vectree_quoted")).
Check eq_refl :
  check_syntactic_positivity vectree_quoted.1.(inductive_mind) vectree_quoted.2 = Datatypes.true.

End Indexed.


Module Mutual.

Inductive teven : Prop :=
| teven0 : teven
| tevenS : todd -> teven
with todd : Prop :=
| toddS : teven -> todd.

MetaRocq Run (tmBind (quote_inductive "teven") (tmDefinition "teven_quoted")).
Check eq_refl :
  check_syntactic_positivity teven_quoted.1.(inductive_mind) teven_quoted.2 = Datatypes.true.


Inductive tree : Type :=
| node : forest -> tree
with forest : Type :=
| fnil : forest
| fcons : tree -> forest -> forest.

MetaRocq Run (tmBind (quote_inductive "tree") (tmDefinition "tree_quoted")).
Check eq_refl :
  check_syntactic_positivity tree_quoted.1.(inductive_mind) tree_quoted.2 = Datatypes.true.


Inductive even : nat -> Type :=
| even0 : even zero
| evenS n : odd n -> even (suc n)
with odd : nat -> Type :=
| oddS n : even n -> odd (suc n).

MetaRocq Run (tmBind (quote_inductive "even") (tmDefinition "even_quoted")).
Check eq_refl :
  check_syntactic_positivity even_quoted.1.(inductive_mind) even_quoted.2 = Datatypes.true.

End Mutual.


Module UniformParameters.

Inductive list (A : Type) : Type :=
| nil : list A
| cons : A -> list A -> list A.

MetaRocq Run (tmBind (quote_inductive "list") (tmDefinition "list_quoted")).
Check eq_refl :
  check_syntactic_positivity list_quoted.1.(inductive_mind) list_quoted.2 = Datatypes.true.


Inductive prod (A B : Type) : Type :=
| pair : A -> B -> prod A B.

MetaRocq Run (tmBind (quote_inductive "prod") (tmDefinition "prod_quoted")).
Check eq_refl :
  check_syntactic_positivity prod_quoted.1.(inductive_mind) prod_quoted.2 = Datatypes.true.


Inductive orbis (A B : Prop) : Prop :=
| orbis_introl : A -> orbis A B
| orbis_intror : A -> B -> orbis A B.

MetaRocq Run (tmBind (quote_inductive "orbis") (tmDefinition "orbis_quoted")).
Check eq_refl :
  check_syntactic_positivity orbis_quoted.1.(inductive_mind) orbis_quoted.2 = Datatypes.true.


Inductive ftreep2 (A : Type) : Type :=
| fleafp2 : A -> ftreep2 A
| fnodep2 : (nat -> bool -> ftreep2 A) -> ftreep2 A.

MetaRocq Run (tmBind (quote_inductive "ftreep2") (tmDefinition "ftreep2_quoted")).
Check eq_refl :
  check_syntactic_positivity ftreep2_quoted.1.(inductive_mind) ftreep2_quoted.2 = Datatypes.true.


Inductive tricky (A : Type) : Type :=
| tricky1 : (bool -> A) -> tricky A.

MetaRocq Run (tmBind (quote_inductive "tricky") (tmDefinition "tricky_quoted")).
Check eq_refl :
  check_syntactic_positivity tricky_quoted.1.(inductive_mind) tricky_quoted.2 = Datatypes.true.


Inductive vec3 (A : Type) : nat -> Type :=
| vnil3 : vec3 A zero
| vcons3 n : A -> vec3 A n -> vec3 A (suc n).

MetaRocq Run (tmBind (quote_inductive "vec3") (tmDefinition "vec3_quoted")).
Check eq_refl :
  check_syntactic_positivity vec3_quoted.1.(inductive_mind) vec3_quoted.2 = Datatypes.true.


Inductive vec4 (A B : Type) : nat -> bool -> Type :=
| vnil4 (a : A) : vec4 A B zero true
| vcons4 (b : B) n : vec4 A B n false.

MetaRocq Run (tmBind (quote_inductive "vec4") (tmDefinition "vec4_quoted")).
Check eq_refl :
  check_syntactic_positivity vec4_quoted.1.(inductive_mind) vec4_quoted.2 = Datatypes.true.


Inductive myeq (A : Type) (x : A) : A -> Prop :=
| myeq_refl : myeq A x x.

MetaRocq Run (tmBind (quote_inductive "myeq") (tmDefinition "myeq_quoted")).
Check eq_refl :
  check_syntactic_positivity myeq_quoted.1.(inductive_mind) myeq_quoted.2 = Datatypes.true.


Inductive food (A : Type) : list A -> Type :=
| cf : food A (nil A) -> food A (nil A).

MetaRocq Run (tmBind (quote_inductive "food") (tmDefinition "food_quoted")).
Check eq_refl :
  check_syntactic_positivity food_quoted.1.(inductive_mind) food_quoted.2 = Datatypes.true.


Inductive ACC (A : Type) (R : A -> A -> Prop) : A -> Prop :=
| ACC_intro : forall x, (forall y, R y x -> ACC A R y) -> ACC A R x.

MetaRocq Run (tmBind (quote_inductive "ACC") (tmDefinition "ACC_quoted")).
Check eq_refl :
  check_syntactic_positivity ACC_quoted.1.(inductive_mind) ACC_quoted.2 = Datatypes.true.


Inductive vectree2 (A : Type) : nat -> Type :=
| vleaf2 : A -> vectree2 A zero
| vnode2 : forall n, (nat -> bool -> vectree2 A n) -> vectree2 A (suc n).

MetaRocq Run (tmBind (quote_inductive "vectree2") (tmDefinition "vectree2_quoted")).
Check eq_refl :
  check_syntactic_positivity vectree2_quoted.1.(inductive_mind) vectree2_quoted.2 = Datatypes.true.


Inductive param_ind_mut0 (A : Type) : A -> Type :=
| Cparam_ind_mut0 : forall a, param_ind_mut0 A a
with param_ind_mut1 (A : Type) : A -> Type :=
| Cparam_ind_mut1 : forall a, param_ind_mut1 A a
with param_ind_mut2 (A : Type) : A -> Type :=
| Cparam_ind_mut2 : forall a, param_ind_mut2 A a.

MetaRocq Run (tmBind (quote_inductive "param_ind_mut0") (tmDefinition "param_ind_mut0_quoted")).
Check eq_refl :
  check_syntactic_positivity param_ind_mut0_quoted.1.(inductive_mind) param_ind_mut0_quoted.2 = Datatypes.true.

End UniformParameters.

Import UniformParameters.


Module NonUniformParameters.

Inductive nu_list (A : Type) : Type :=
| nu_nil : nu_list A
| nu_cons : nu_list (prod A A) -> nu_list A.

MetaRocq Run (tmBind (quote_inductive "nu_list") (tmDefinition "nu_list_quoted")).
Check eq_refl :
  check_syntactic_positivity nu_list_quoted.1.(inductive_mind) nu_list_quoted.2 = Datatypes.true.


Inductive mixed1 (A B C : Type) : Type :=
| mc11 : mixed1 A B C
| mc12 : mixed1 A nat C -> mixed1 A B C.

MetaRocq Run (tmBind (quote_inductive "mixed1") (tmDefinition "mixed1_quoted")).
Check eq_refl :
  check_syntactic_positivity mixed1_quoted.1.(inductive_mind) mixed1_quoted.2 = Datatypes.true.


Inductive mixed2 (A B C : Type) : Type :=
| mc21 : mixed2 A bool C -> mixed2 A B C
| mc22 : mixed2 nat B C -> mixed2 A B C.

MetaRocq Run (tmBind (quote_inductive "mixed2") (tmDefinition "mixed2_quoted")).
Check eq_refl :
  check_syntactic_positivity mixed2_quoted.1.(inductive_mind) mixed2_quoted.2 = Datatypes.true.


Inductive mixed3 (A B C D : Type) : Type :=
| mc31 : mixed3 A B C bool -> nat -> mixed3 A B C D
| mc32 : mixed3 A B nat D -> nat -> mixed3 A B C D
| mc33 : nat -> mixed3 A B bool D -> mixed3 A B C D
| mc34 : mixed3 nat B C D -> mixed3 A B C D -> mixed3 A B C D
| mc35 : mixed3 A nat C D -> mixed3 B A C D -> mixed3 A B C D.

MetaRocq Run (tmBind (quote_inductive "mixed3") (tmDefinition "mixed3_quoted")).
Check eq_refl :
  check_syntactic_positivity mixed3_quoted.1.(inductive_mind) mixed3_quoted.2 = Datatypes.true.


Inductive nu_vec (n : nat) : Type :=
| vnil_pa : nu_vec n
| vcons_pa : nu_vec (suc n) -> nu_vec n.

MetaRocq Run (tmBind (quote_inductive "nu_vec") (tmDefinition "nu_vec_quoted")).
Check eq_refl :
  check_syntactic_positivity nu_vec_quoted.1.(inductive_mind) nu_vec_quoted.2 = Datatypes.true.


Inductive nu_ftree2 (A : Type) : Type :=
| nufleaf2 : A -> nu_ftree2 A
| nufnode2 : (nat -> bool -> nu_ftree2 (prod A A)) -> nu_ftree2 A.

MetaRocq Run (tmBind (quote_inductive "nu_ftree2") (tmDefinition "nu_ftree2_quoted")).
Check eq_refl :
  check_syntactic_positivity nu_ftree2_quoted.1.(inductive_mind) nu_ftree2_quoted.2 = Datatypes.true.


Inductive sAll2i (R : nat -> bool -> bool -> Type) (n : nat) : Type :=
| sAll2i_nil : sAll2i R n
| sAll2i_cons : forall a b, R n a b -> sAll2i R (suc n) -> sAll2i R n.

MetaRocq Run (tmBind (quote_inductive "sAll2i") (tmDefinition "sAll2i_quoted")).
Check eq_refl :
  check_syntactic_positivity sAll2i_quoted.1.(inductive_mind) sAll2i_quoted.2 = Datatypes.true.


Inductive All2i (A B : Type) (R : nat -> A -> B -> Type) (n : nat)
    : list A -> list B -> Type :=
| All2i_nil : All2i A B R n (nil A) (nil B)
| All2i_cons : forall a b lA lB, R n a b -> All2i A B R (suc n) lA lB ->
    All2i A B R n (cons A a lA) (cons B b lB).

MetaRocq Run (tmBind (quote_inductive "All2i") (tmDefinition "All2i_quoted")).
Check eq_refl :
  check_syntactic_positivity All2i_quoted.1.(inductive_mind) All2i_quoted.2 = Datatypes.true.

End NonUniformParameters.


Module LetInAndReduction.

Inductive diag : nat -> nat -> Type :=
| dcons c : diag c c -> let _ := c in diag c c.

MetaRocq Run (tmBind (quote_inductive "diag") (tmDefinition "diag_quoted")).
Check eq_refl :
  check_syntactic_positivity diag_quoted.1.(inductive_mind) diag_quoted.2 = Datatypes.true.


Inductive crazy1 : nat -> Type :=
| crazy1_z : crazy1 zero
| crazy1_s (n : nat) : let x := suc n in crazy1 x.

MetaRocq Run (tmBind (quote_inductive "crazy1") (tmDefinition "crazy1_quoted")).
Check eq_refl :
  check_syntactic_positivity crazy1_quoted.1.(inductive_mind) crazy1_quoted.2 = Datatypes.true.


Inductive nu_let1 (A : Type) : Type :=
| nu_let1_nil : nu_let1 A
| nu_let1_cons : let x := A in nu_let1 x -> nu_let1 A.

MetaRocq Run (tmBind (quote_inductive "nu_let1") (tmDefinition "nu_let1_quoted")).
Check eq_refl :
  check_syntactic_positivity nu_let1_quoted.1.(inductive_mind) nu_let1_quoted.2 = Datatypes.true.


Inductive nu_let2 (A : Type) : Type :=
| nu_let2_nil : nu_let2 A
| nu_let2_cons : let x := prod A A in nu_let2 x -> nu_let2 A.

MetaRocq Run (tmBind (quote_inductive "nu_let2") (tmDefinition "nu_let2_quoted")).
Check eq_refl :
  check_syntactic_positivity nu_let2_quoted.1.(inductive_mind) nu_let2_quoted.2 = Datatypes.true.


Inductive I1 : Set := C1 (_ : I1) (_ := zero).

MetaRocq Run (tmBind (quote_inductive "I1") (tmDefinition "I1_quoted")).
Check eq_refl :
  check_syntactic_positivity I1_quoted.1.(inductive_mind) I1_quoted.2 = Datatypes.true.


Inductive LetInIndices (A B : Prop) (E := A) (F := B) (f g : E -> F) : E -> Set :=
| CIn : forall e : E, LetInIndices A B f g e.

MetaRocq Run (tmBind (quote_inductive "LetInIndices") (tmDefinition "LetInIndices_quoted")).
Check eq_refl :
  check_syntactic_positivity LetInIndices_quoted.1.(inductive_mind) LetInIndices_quoted.2 = Datatypes.false.

(** A block-free field type can contain lets anywhere in its product spine. *)
Inductive block_free_field : Type :=
| block_free_node : (let A := Datatypes.nat in A -> let B := A in B) -> block_free_field.

MetaRocq Run (tmBind (quote_inductive "block_free_field") (tmDefinition "block_free_field_quoted")).
Check eq_refl :
  check_syntactic_positivity block_free_field_quoted.1.(inductive_mind) block_free_field_quoted.2 = Datatypes.true.


(** A constructor-telescope let whose value and declared type are block-free. *)
Inductive block_free_telescope : Type :=
| block_free_intro (n : Datatypes.nat) (m := n) : block_free_telescope.

MetaRocq Run (tmBind (quote_inductive "block_free_telescope") (tmDefinition "block_free_telescope_quoted")).
Check eq_refl :
  check_syntactic_positivity block_free_telescope_quoted.1.(inductive_mind) block_free_telescope_quoted.2 = Datatypes.true.


(** Telescope aliases may have recursive declared types. *)
Inductive alias_prop : Prop :=
| alias_intro (p : alias_prop) (q := p) : alias_prop.

MetaRocq Run (tmBind (quote_inductive "alias_prop") (tmDefinition "alias_prop_quoted")).
Check eq_refl :
  check_syntactic_positivity alias_prop_quoted.1.(inductive_mind) alias_prop_quoted.2 = Datatypes.true.


Inductive alias_type : Type :=
| alias_leaf : alias_type
| alias_node (p : alias_type) (q := p) (r : alias_type) : alias_type.

MetaRocq Run (tmBind (quote_inductive "alias_type") (tmDefinition "alias_type_quoted")).
Check eq_refl :
  check_syntactic_positivity alias_type_quoted.1.(inductive_mind) alias_type_quoted.2 = Datatypes.true.


Inductive alias_fun : Type :=
| fun_leaf : alias_fun
| fun_node (f : Datatypes.nat -> alias_fun) (g := f) : alias_fun.

MetaRocq Run (tmBind (quote_inductive "alias_fun") (tmDefinition "alias_fun_quoted")).
Check eq_refl :
  check_syntactic_positivity alias_fun_quoted.1.(inductive_mind) alias_fun_quoted.2 = Datatypes.true.


Inductive alias_chain : Type :=
| chain_leaf : alias_chain
| chain_node (p : alias_chain) (q := p) (r := q) : alias_chain.

MetaRocq Run (tmBind (quote_inductive "alias_chain") (tmDefinition "alias_chain_quoted")).
Check eq_refl :
  check_syntactic_positivity alias_chain_quoted.1.(inductive_mind) alias_chain_quoted.2 = Datatypes.true.


Inductive alias_indexed : Datatypes.nat -> Type :=
| indexed_leaf : alias_indexed 0
| indexed_node n (p : alias_indexed n) (q := p) (r : alias_indexed n) : alias_indexed (S n).

MetaRocq Run (tmBind (quote_inductive "alias_indexed") (tmDefinition "alias_indexed_quoted")).
Check eq_refl :
  check_syntactic_positivity alias_indexed_quoted.1.(inductive_mind) alias_indexed_quoted.2 = Datatypes.true.

Module FieldTypeLets.

(** A harmless let before the function telescope exposes the recursive head
    to both syntactic positivity and the generalized model shape check. *)
Inductive let_tree : Type :=
| let_leaf : let_tree
| let_node : (let A := Datatypes.nat in A -> let_tree) -> let_tree.

MetaRocq Run (tmBind (quote_inductive "let_tree") (tmDefinition "let_tree_quoted")).
Check eq_refl :
  check_syntactic_positivity let_tree_quoted.1.(inductive_mind) let_tree_quoted.2 = Datatypes.true.


(** The let can also occur after a product and supply a recursive index.
    Its value and type are block-free, so no reduction is needed for positivity. *)
Inductive let_indexed : Datatypes.nat -> Type :=
| let_indexed_leaf : let_indexed 0
| let_indexed_node : (forall n : Datatypes.nat, let m := n in let_indexed m) -> let_indexed 0.

MetaRocq Run (tmBind (quote_inductive "let_indexed") (tmDefinition "let_indexed_quoted")).
Check eq_refl :
  check_syntactic_positivity let_indexed_quoted.1.(inductive_mind) let_indexed_quoted.2 = Datatypes.true.


(** Harmless field lets also support recursion across mutual components.
    Checking the quoted block visits both components. *)
Inductive let_even : Type :=
| let_even_leaf : let_even
| let_even_node : (let A := Datatypes.nat in A -> let_odd) -> let_even
with let_odd : Type :=
| let_odd_node : (let A := Datatypes.bool in A -> let_even) -> let_odd.

MetaRocq Run (tmBind (quote_inductive "let_even") (tmDefinition "let_even_quoted")).
Check eq_refl :
  check_syntactic_positivity let_even_quoted.1.(inductive_mind) let_even_quoted.2 = Datatypes.true.

End FieldTypeLets.

End LetInAndReduction.


Module RejectedTelescopeLets.

Inductive eq1 : forall A : Type, let B := A in A -> Prop :=
| refl1 : eq1 True I.

MetaRocq Run (tmBind (quote_inductive "eq1") (tmDefinition "eq1_quoted")).
Check eq_refl :
  check_syntactic_positivity eq1_quoted.1.(inductive_mind) eq1_quoted.2 = Datatypes.false.


Inductive eq2 (A : Type) (a : A)
    : forall B C : Type, let D := prod A (prod B C) in D -> Prop :=
| refl2 : eq2 A a unit bool (pair _ _ a (pair _ _ tt true)).

MetaRocq Run (tmBind (quote_inductive "eq2") (tmDefinition "eq2_quoted")).
Check eq_refl :
  check_syntactic_positivity eq2_quoted.1.(inductive_mind) eq2_quoted.2 = Datatypes.false.


Inductive IND6 (B : Type) (A := nat) : A -> Type :=
| CONS6 n : IND6 (prod B B) n -> IND6 B n.

MetaRocq Run (tmBind (quote_inductive "IND6") (tmDefinition "IND6_quoted")).
Check eq_refl :
  check_syntactic_positivity IND6_quoted.1.(inductive_mind) IND6_quoted.2 = Datatypes.false.


End RejectedTelescopeLets.


Module RejectedExamples.

Inductive rc_let (A : Type) : Type :=
| rc_letz : rc_let A
| rc_lets (a : A) : let x := rc_let A in x -> rc_let A.

MetaRocq Run (tmBind (quote_inductive "rc_let") (tmDefinition "rc_let_quoted")).
Check eq_refl :
  check_syntactic_positivity rc_let_quoted.1.(inductive_mind) rc_let_quoted.2 = Datatypes.false.


Inductive rc_letpar (A : Prop) : Type :=
| rc_letparz : rc_letpar A
| rc_letpars (n m : nat) : rc_letpar A -> (let y := rc_letpar A in y) -> rc_letpar A.

MetaRocq Run (tmBind (quote_inductive "rc_letpar") (tmDefinition "rc_letpar_quoted")).
Check eq_refl :
  check_syntactic_positivity rc_letpar_quoted.1.(inductive_mind) rc_letpar_quoted.2 = Datatypes.false.


Definition id : Type -> Type := fun x => x.

Inductive redEnv : Type :=
| redEnv0 : redEnv
| redEnv1 : redEnv -> id redEnv -> redEnv.

MetaRocq Run (tmBind (quote_inductive "redEnv") (tmDefinition "redEnv_quoted")).
Check eq_refl :
  check_syntactic_positivity redEnv_quoted.1.(inductive_mind) redEnv_quoted.2 = Datatypes.false.


Inductive IND1 (A:Type) := CONS1 : IND1 ((fun x => A) IND1).

MetaRocq Run (tmBind (quote_inductive "IND1") (tmDefinition "IND1_quoted")).
Check eq_refl :
  check_syntactic_positivity IND1_quoted.1.(inductive_mind) IND1_quoted.2 = Datatypes.false.


Inductive IND4 (A:Type) : Type :=
| CONS4 : IND4 ((fun x => A) IND4) -> IND4 A.

MetaRocq Run (tmBind (quote_inductive "IND4") (tmDefinition "IND4_quoted")).
Check eq_refl :
  check_syntactic_positivity IND4_quoted.1.(inductive_mind) IND4_quoted.2 = Datatypes.false.


Inductive IND2 (A:Type) (T:=fun _ : Type->Type => A) : Type :=
| CONS2 : IND2 A -> IND2 (T IND2).

MetaRocq Run (tmBind (quote_inductive "IND2") (tmDefinition "IND2_quoted")).
Check eq_refl :
  check_syntactic_positivity IND2_quoted.1.(inductive_mind) IND2_quoted.2 = Datatypes.false.


Inductive IND3 (A:Type) (T:=fun _ : Type->Type => A) : Type :=
| CONS3 : IND3 (T IND3) -> IND3 A.

MetaRocq Run (tmBind (quote_inductive "IND3") (tmDefinition "IND3_quoted")).
Check eq_refl :
  check_syntactic_positivity IND3_quoted.1.(inductive_mind) IND3_quoted.2 = Datatypes.false.

(** Rocq accepts nesting, but the deliberately non-nested checker rejects it. *)
Inductive nested := node : Datatypes.list nested -> nested.
MetaRocq Run (tmBind (quote_inductive "nested") (tmDefinition "nested_quoted")).
Check eq_refl :
  check_syntactic_positivity nested_quoted.1.(inductive_mind) nested_quoted.2 = Datatypes.false.

End RejectedExamples.


(** Only our checker is executed. Model-side outcomes are explained from
    the model's rules in [PositivityVsModel.md], without importing them. *)



Module RawSyntax.

(** Raw-syntax checks do not assert that these inputs are well-typed
    inductive declarations. *)
Definition negative_kn : kername := (MPfile ["PositivityTests"], "bad").
Definition recursive_head := tInd (mkInd negative_kn 0) [].
Definition anon := mkBindAnn nAnon Relevant.

Check eq_refl :
  positive_argument negative_kn 1 (tProd anon recursive_head (tSort Sort.type0)) = Datatypes.false.

Check eq_refl :
  positive_argument negative_kn 1 (tApp (tConst (MPfile ["PositivityTests"], "container") []) [recursive_head]) = Datatypes.false.

Check eq_refl :
  positive_argument negative_kn 1 (tApp recursive_head [recursive_head]) = Datatypes.false.

Check eq_refl :
  positive_constructor negative_kn 2 0 (tInd (mkInd negative_kn 1) []) = Datatypes.false.

Check eq_refl :
  positive_argument negative_kn 1 (tInd (mkInd negative_kn 1) []) = Datatypes.false.

Check eq_refl :
  positive_argument negative_kn 1 (tProd anon (tSort Sort.type0) recursive_head) = Datatypes.true.

(** Exercise the declaration entry point as well as the field helpers.
    The raw types below use Template's abstract mutual binder. *)
Definition block_with_constructor_type (ty : term) : Ast.Env.mutual_inductive_body :=
  {| Ast.Env.ind_finite := Finite;
     Ast.Env.ind_npars := 0; Ast.Env.ind_npars_rec := 0;
     Ast.Env.ind_params := [];
     Ast.Env.ind_bodies :=
       [{| Ast.Env.ind_name := "candidate";
           Ast.Env.ind_indices := [];
           Ast.Env.ind_sort := Sort.type0;
           Ast.Env.ind_type := tSort Sort.type0;
           Ast.Env.ind_kelim := IntoAny;
           Ast.Env.ind_ctors :=
             [{| Ast.Env.cstr_name := "constructor";
                 Ast.Env.cstr_args := [];
                 Ast.Env.cstr_indices := [];
                 Ast.Env.cstr_type := ty;
                 Ast.Env.cstr_arity := 0 |}];
           Ast.Env.ind_projs := [];
           Ast.Env.ind_relevance := Relevant |}];
     Ast.Env.ind_universes := Monomorphic_ctx;
     Ast.Env.ind_variance := None |}.

Check eq_refl :
  check_syntactic_positivity negative_kn
    (block_with_constructor_type (tProd anon (tRel 0) (tRel 1))) = Datatypes.true.

Check eq_refl :
  check_syntactic_positivity negative_kn
    (block_with_constructor_type
      (tProd anon (tProd anon (tRel 0) (tSort Sort.type0)) (tRel 1))) = Datatypes.false.

Check eq_refl :
  check_syntactic_positivity negative_kn
    (block_with_constructor_type
      (tProd anon (tApp (tConst (MPfile ["PositivityTests"], "container") []) [tRel 0])
        (tRel 1))) = Datatypes.false.

Check eq_refl :
  check_syntactic_positivity negative_kn
    (block_with_constructor_type (tLetIn anon (tRel 0) (tSort Sort.type0) (tRel 1))) = Datatypes.false.


(** Argument counts are supplied by typing, not by the polarity traversal. *)
Check eq_refl :
  positive_argument negative_kn 1 recursive_head = Datatypes.true.
Check eq_refl :
  positive_argument negative_kn 1 (tApp recursive_head [tSort Sort.type0]) = Datatypes.true.


(** Recursive-head acceptance is independent of the universe instance. *)
Section UniverseInstances.
Variable u : Instance.t.
Check eq_refl :
  positive_argument negative_kn 1 (tInd (mkInd negative_kn 0) u) = Datatypes.true.
End UniverseInstances.


(** Only inversion indices vary: a recursive occurrence there is detected. *)
Definition case_with_indices (indices : option (Datatypes.list term)) : term :=
  tCase {| ci_ind := mkInd (MPfile ["PositivityTests"], "foreign") 0;
           ci_npar := 0; ci_relevance := Relevant |}
    {| puinst := []; pparams := []; pcontext := [];
       preturn := tSort Sort.type0; pinvert := indices |}
    (tRel 0) [].

Check eq_refl :
  no_block_occurrence negative_kn (case_with_indices (Some [recursive_head])) = Datatypes.false.
Check eq_refl :
  no_block_occurrence negative_kn (case_with_indices (Some [tSort Sort.type0])) = Datatypes.true.
Check eq_refl :
  no_block_occurrence negative_kn (case_with_indices None) = Datatypes.true.

End RawSyntax.

Inductive EmptySecondIndexLetFirst : Type :=
with EmptySecondIndexLetSecond : (let n := O in Datatypes.nat -> Type) := .

MetaRocq Run (tmBind (quote_inductive "EmptySecondIndexLetFirst")
  (tmDefinition "empty_second_index_let_quoted")).
Check eq_refl :
  check_syntactic_positivity empty_second_index_let_quoted.1.(inductive_mind)
    empty_second_index_let_quoted.2 = Datatypes.false.
