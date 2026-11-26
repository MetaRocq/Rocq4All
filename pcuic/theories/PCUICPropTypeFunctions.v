(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import Universes PropTypeCumulativity.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICSigmaCalculus.

(** An isolated dependent-function subsystem on the ACTUAL annotated
    syntax. Its order admits Prop <= Type and its primitive product lift
    rules are computed-root outward reflection. This does not replace
    PCUICTyping or enable the production checker. Globals, inductives,
    quotient constants, recursive blocks and arity lifts are excluded. *)
Module PropTypeFunctions.
Module C := PropTypeCumulativity.PropTypeCumulativity.
Section Environment.
Context (Σ : global_env_ext).
Local Abbreviation below := (C.leq (leq_universe (global_ext_constraints Σ))).

Inductive typing : context -> term -> term -> Type :=
| ty_rel Γ n d : nth_error Γ n = Some d -> typing Γ (tRel n) (lift0 (S n) d.(decl_type))
| ty_sort Γ s : typing Γ (tSort s) (tSort (Sort.super s))
| ty_prod Γ na sA sB A B :
    typing Γ A (tSort sA) -> typing (Γ ,, vass na sA A) B (tSort sB) ->
    typing Γ (tProd na sA sB A B) (tSort (Sort.sort_of_product sA sB))
| ty_lambda Γ na sA sB A B body :
    typing Γ A (tSort sA) -> typing (Γ ,, vass na sA A) B (tSort sB) ->
    typing (Γ ,, vass na sA A) body B ->
    typing Γ (tLambda na sA sB A B body) (tProd na sA sB A B)
| ty_app Γ na sA sB A B fn arg :
    typing Γ A (tSort sA) -> typing (Γ ,, vass na sA A) B (tSort sB) ->
    typing Γ fn (tProd na sA sB A B) -> typing Γ arg A ->
    typing Γ (tApp na sA sB A B fn arg) (B {0 := arg})
| ty_let Γ na sB b B body T :
    typing Γ b B -> typing (Γ ,, vdef na sB b B) body T ->
    typing Γ (tLetIn na sB b B body T) (T {0 := b})
| ty_up Γ A s s' : typing Γ A (tSort s) -> below s s' ->
    typing Γ (tUp s s' A) (tSort s')
| ty_raise Γ t A s s' : typing Γ t A -> typing Γ A (tSort s) -> below s s' ->
    typing Γ t (tUp s s' A)
| ty_lower Γ t A s s' : typing Γ t (tUp s s' A) -> typing Γ A (tSort s) -> below s s' ->
    typing Γ t A
| ty_conversion Γ t A B s : typing Γ t A -> typing Γ B (tSort s) ->
    conversion Γ A B (tSort s) -> typing Γ t B
| ty_change_domain Γ na na' A A' s s' upper t T :
    typing Γ A' (tSort s') -> below s upper -> below s' upper ->
    conversion Γ (tUp s upper A) (tUp s' upper A') (tSort upper) ->
    typing (Γ ,, vass na s A) t T ->
    typing (Γ ,, vass na' s' A') t T
with conversion : context -> term -> term -> term -> Type :=
| cv_refl Γ t T : typing Γ t T -> conversion Γ t t T
| cv_sym Γ t u T : conversion Γ t u T -> conversion Γ u t T
| cv_trans Γ t u w T : conversion Γ t u T -> conversion Γ u w T -> conversion Γ t w T
| cv_retype Γ t u A B s : conversion Γ t u A -> typing Γ B (tSort s) ->
    conversion Γ A B (tSort s) -> conversion Γ t u B
| cv_raise Γ t u A s s' : conversion Γ t u A -> typing Γ A (tSort s) -> below s s' ->
    conversion Γ t u (tUp s s' A)
| cv_lower Γ t u A s s' : conversion Γ t u (tUp s s' A) -> typing Γ A (tSort s) -> below s s' ->
    conversion Γ t u A
| cv_beta Γ na sA sB A B na' sA' sB' A' B' body arg :
    typing Γ A (tSort sA) -> typing (Γ ,, vass na sA A) B (tSort sB) ->
    typing (Γ ,, vass na sA A) body B -> typing Γ arg A ->
    typing Γ (tLambda na' sA' sB' A' B' body) (tProd na sA sB A B) ->
    conversion Γ (tApp na sA sB A B (tLambda na' sA' sB' A' B' body) arg)
      (body {0 := arg}) (B {0 := arg})
| cv_zeta Γ na sB b B body T :
    typing Γ (tLetIn na sB b B body T) (T {0 := b}) ->
    conversion Γ (tLetIn na sB b B body T) (body {0 := b}) (T {0 := b})
| cv_local Γ index decl body :
    nth_error Γ index = Some decl -> decl.(decl_body) = Some body ->
    conversion Γ (tRel index) (lift0 (S index) body) (lift0 (S index) decl.(decl_type))
| cv_eta Γ na sA sB A B fn : typing Γ fn (tProd na sA sB A B) ->
    conversion Γ
      (tLambda na sA sB A B
        (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 fn) (tRel 0))) fn
      (tProd na sA sB A B)
| cv_up_refl Γ A s : typing Γ A (tSort s) -> conversion Γ (tUp s s A) A (tSort s)
| cv_up_compose Γ A s s' s'' : typing Γ A (tSort s) -> below s s' -> below s' s'' ->
    conversion Γ (tUp s' s'' (tUp s s' A)) (tUp s s'' A) (tSort s'')
| cv_up_congr Γ A B s s' : conversion Γ A B (tSort s) -> below s s' ->
    conversion Γ (tUp s s' A) (tUp s s' B) (tSort s')
| cv_codomain Γ na sA sB sB' A B :
    typing Γ A (tSort sA) -> typing (Γ ,, vass na sA A) B (tSort sB) -> below sB sB' ->
    conversion Γ (tProd na sA sB' A (tUp sB sB' B))
      (tUp (Sort.sort_of_product sA sB) (Sort.sort_of_product sA sB')
        (tProd na sA sB A B)) (tSort (Sort.sort_of_product sA sB'))
| cv_domain Γ na sA sA' sB A B :
    typing Γ A (tSort sA) -> typing (Γ ,, vass na sA A) B (tSort sB) -> below sA sA' ->
    conversion Γ (tProd na sA' sB (tUp sA sA' A) B)
      (tUp (Sort.sort_of_product sA sB) (Sort.sort_of_product sA' sB)
        (tProd na sA sB A B)) (tSort (Sort.sort_of_product sA' sB))
| cv_prod_congr Γ na na' sA sB sA' sB' A A' B B' :
    na.(binder_relevance) = na'.(binder_relevance) ->
    eq_sort (global_ext_constraints Σ) sA sA' ->
    eq_sort (global_ext_constraints Σ) sB sB' ->
    typing Γ (tProd na sA sB A B) (tSort (Sort.sort_of_product sA sB)) ->
    typing Γ (tProd na' sA' sB' A' B') (tSort (Sort.sort_of_product sA' sB')) ->
    conversion Γ A A' (tSort sA) ->
    conversion (Γ ,, vass na sA A) B B' (tSort sB) ->
    conversion Γ (tProd na sA sB A B) (tProd na' sA' sB' A' B')
      (tSort (Sort.sort_of_product sA sB))
| cv_lambda Γ na sA sB A A' B B' t u :
    typing Γ (tLambda na sA sB A B t) (tProd na sA sB A B) ->
    typing Γ (tLambda na sA sB A' B' u) (tProd na sA sB A B) ->
    conversion Γ A A' (tSort sA) -> conversion (Γ ,, vass na sA A) t u B ->
    conversion Γ (tLambda na sA sB A B t) (tLambda na sA sB A' B' u) (tProd na sA sB A B)
| cv_app Γ na sA sB A B f f' a a' :
    typing Γ (tApp na sA sB A B f a) (B {0 := a}) ->
    typing Γ (tApp na sA sB A B f' a') (B {0 := a}) ->
    conversion Γ f f' (tProd na sA sB A B) -> conversion Γ a a' A ->
    conversion Γ (tApp na sA sB A B f a) (tApp na sA sB A B f' a') (B {0 := a})
| cv_proof Γ t u T : typing Γ T (tSort Sort.sSProp) -> typing Γ t T -> typing Γ u T ->
    conversion Γ t u T
| cv_sort Γ s s' : eq_sort (global_ext_constraints Σ) s s' ->
    conversion Γ (tSort s) (tSort s') (tSort (Sort.super s'))
| cv_up_reindex Γ A s r s' r' : typing Γ A (tSort s) ->
    eq_sort (global_ext_constraints Σ) s r -> eq_sort (global_ext_constraints Σ) s' r' ->
    below s s' -> below r r' ->
    conversion Γ (tUp s s' A) (tUp r r' A) (tSort s')
| cv_prod_rename Γ na na' sA sB A B :
    na.(binder_relevance) = na'.(binder_relevance) ->
    typing Γ (tProd na sA sB A B) (tSort (Sort.sort_of_product sA sB)) ->
    typing Γ (tProd na' sA sB A B) (tSort (Sort.sort_of_product sA sB)) ->
    conversion Γ (tProd na sA sB A B) (tProd na' sA sB A B)
      (tSort (Sort.sort_of_product sA sB)).

(** The shared-sort form remains convenient for reductions that preserve
    the product annotations. *)
Lemma cv_prod Γ na sA sB A A' B B' :
  typing Γ (tProd na sA sB A B) (tSort (Sort.sort_of_product sA sB)) ->
  typing Γ (tProd na sA sB A' B') (tSort (Sort.sort_of_product sA sB)) ->
  conversion Γ A A' (tSort sA) ->
  conversion (Γ ,, vass na sA A) B B' (tSort sB) ->
  conversion Γ (tProd na sA sB A B) (tProd na sA sB A' B')
    (tSort (Sort.sort_of_product sA sB)).
Proof. intros; now apply cv_prod_congr; try reflexivity. Qed.

Scheme typing_mut := Induction for typing Sort Type
with conversion_mut := Induction for conversion Sort Type.
Combined Scheme typing_conversion_mut from typing_mut, conversion_mut.
End Environment.
End PropTypeFunctions.
