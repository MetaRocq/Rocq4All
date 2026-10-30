(* Distributed under the terms of the MIT license. *)
(** * One level of the direct Template conversion block, as functions

    [TemplateConversion.v]'s mutual block computes, at budget [S n], every
    operation from the five operations at budget [n].  The weak-head
    reducer, the type reader and the comparison worker already have their
    step at [S n] as a separate definition ([template_infer_step],
    [template_compare_step]); this file gives the two that are inline in the
    block: the sort reader and the neutral comparison.  Both are verbatim
    copies of the block's bodies with the budget-[n] operations abstracted,
    and the equations below show that the block computes them, by
    [reflexivity].

    These definitions let a block with a different weak-head reducer (the
    lazy engine's driver, [TemplateConversionEngine.v]) share the block's
    other steps, and let their proofs ([TemplateConversionLevel*.v]) be
    stated for any operations at the smaller budget.  Nothing in
    [TemplateConversion.v] changes. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast AstUtils TemplateBasicAst.
From MetaRocq.SafeChecker Require Import TemplateSyntaxEquality TemplateConversion.
From MetaRocq.LazyLegacy Require Import TemplateConversionFuel.
Import TemplateSyntacticComparison.
Local Notation "x &&? y" := (template_and x (fun _ => y)) (at level 45, right associativity).
Local Notation "'let*' x ':=' a 'in' b" :=
 (match a with Some x => b | None => None end) (at level 10, x pattern, a at level 100, b at level 200).

Section Level.
Context (Σ : E.global_declarations) (universes : template_universe_comparison).

(** The sort reader at budget [S n]. *)
Definition template_sort_step
 (head : E.context -> T.term -> option T.term)
 (infer : E.context -> T.term -> option T.term)
 (Γ : E.context) (A : T.term) : option sort :=
 let* sortType := infer Γ A in
 let* sortHead := head Γ sortType in
 match sortHead with T.tSort s => Some s | _ => None end.

(** The neutral comparison at budget [S n]: the syntactic shortcut at
    [S n], then the block's body with the operations at budget [n]. *)
Definition template_compare_neutral_level (n : nat)
 (head : E.context -> T.term -> option T.term)
 (infer : E.context -> T.term -> option T.term)
 (sort_of : E.context -> T.term -> option sort)
 (worker : E.context -> T.term -> sort -> T.term -> T.term -> option bool)
 (neutral : E.context -> T.term -> T.term -> option bool)
 (Γ : E.context) (t u : T.term) : option bool :=
 if template_syntax_equal (S n) t u then Some true else
   let compare := template_compare_with n worker in
   let compare_typed := template_compare_typed n infer sort_of compare in
   match t,u with
   | T.tRel k,T.tRel l => Some (Nat.eqb k l)
   | T.tConst c inst,T.tConst c' inst' =>
     if eqb c c' then universes.(template_instance_compare) inst inst' else Some false
   | T.tInd i inst,T.tInd j inst' =>
     if eqb i j then universes.(template_instance_compare) inst inst' else Some false
   | T.tConstruct i k inst,T.tConstruct j l inst' =>
     if eqb i j && Nat.eqb k l then universes.(template_instance_compare) inst inst' else Some false
   | T.tApp f xs,T.tApp g ys =>
     neutral Γ f g &&?
     (let* ftype := infer Γ f in
      let fix arguments ftype xs ys := match xs,ys with
       | [],[] => Some true
       | x::xs,y::ys =>
         let* ty := head Γ ftype in
         match ty with T.tProd na dom cod =>
           compare Γ dom (template_relevance_sort na.(binder_relevance)) x y &&?
           arguments (T.subst0 [x] cod) xs ys
         | _ => None end
       | _,_ => Some false end in arguments ftype xs ys)
   | T.tProj pr c,T.tProj pr' c' =>
     if eqb pr pr' then neutral Γ c c' else Some false
   | T.tCase ci p c brs,T.tCase ci' p' c' brs' =>
     if eqb ci ci' then
       let* (md,id) := template_inductive Σ ci.(ci_ind) in
       match p.(T.pinvert),p'.(T.pinvert) with
       | Some indices,Some indices' =>
         (* Stored indices give every component its declared type: the
            arguments walk the inductive's telescope, the scrutinees inhabit
            the left node, the return types are types and each branch body
            inhabits its branch's motive application. Nothing is inferred. *)
         universes.(template_instance_compare) p.(T.puinst) p'.(T.puinst) &&?
         template_compare_telescope (compare Γ) []
           (template_inductive_telescope p.(T.puinst) md id)
           (p.(T.pparams) ++ indices) (p'.(T.pparams) ++ indices') &&?
         compare Γ (T.mkApps (T.tInd ci.(ci_ind) p.(T.puinst)) (p.(T.pparams) ++ indices))
           (subst_instance p.(T.puinst) id.(E.ind_sort)) c c' &&?
         (let* predctx := template_predicate_context ci md id p in
          template_compare_types compare (predctx ++ Γ) p.(T.preturn) p'.(T.preturn) &&?
          (let fix branches k xs ys := match xs,ys with
           | [],[] => Some true
           | x::xs,y::ys =>
             let* cd := nth_error id.(E.ind_ctors) k in
             let* (fields,result) := template_branch_application ci md id p cd k x.(T.bcontext) in
             let* _ := template_context_names y.(T.bcontext) fields in
             compare (fields ++ Γ) result (template_relevance_sort ci.(ci_relevance))
               x.(T.bbody) y.(T.bbody) &&? branches (S k) xs ys
           | _,_ => Some false end in branches 0 brs brs'))
       | _,_ =>
       (* Rocq stores the indices only for an inverted match, so a quoted
          ordinary match has none; its components are compared at inferred
          types. A translated match always stores them. *)
         universes.(template_instance_compare) p.(T.puinst) p'.(T.puinst) &&?
         template_compare_list (compare_typed Γ) p.(T.pparams) p'.(T.pparams) &&?
         compare_typed Γ c c' &&?
         (let* predctx := template_predicate_context ci md id p in
          compare_typed (predctx ++ Γ) p.(T.preturn) p'.(T.preturn) &&?
          (let fix branches k xs ys := match xs,ys with
           | [],[] => Some true
           | x::xs,y::ys =>
             let* cd := nth_error id.(E.ind_ctors) k in
             let* (fields,_) := template_branch_application ci md id p cd k x.(T.bcontext) in
             let* _ := template_context_names y.(T.bcontext) fields in
             compare_typed (fields ++ Γ) x.(T.bbody) y.(T.bbody) &&? branches (S k) xs ys
           | _,_ => Some false end in branches 0 brs brs'))
       end
     else Some false
   | T.tFix ds k,T.tFix es l | T.tCoFix ds k,T.tCoFix es l =>
     if Nat.eqb k l then template_compare_recursive_block compare Γ ds es
     else Some false
   | T.tLambda _ _ _,_ | _,T.tLambda _ _ _
   | T.tCast _ _ _,_ | _,T.tCast _ _ _
   | T.tLetIn _ _ _ _,_ | _,T.tLetIn _ _ _ _
   | T.tEvar _ _,_ | _,T.tEvar _ _
   | T.tVar _,_ | _,T.tVar _
   | T.tInt _,_ | _,T.tInt _ | T.tFloat _,_ | _,T.tFloat _
   | T.tString _,_ | _,T.tString _ | T.tArray _ _ _ _,_ | _,T.tArray _ _ _ _ => None
   | _,_ => Some false
   end.
End Level.

(** The block computes these steps. *)
Lemma template_sort_level Σ universes n Γ A :
 template_sort Σ universes (S n) Γ A =
 template_sort_step (template_whnf Σ universes n) (template_infer Σ universes n) Γ A.
Proof. reflexivity. Qed.

Lemma template_compare_neutral_level_next Σ universes n Γ t u :
 template_compare_neutral Σ universes (S n) Γ t u =
 template_compare_neutral_level Σ universes n (template_whnf Σ universes n)
   (template_infer Σ universes n) (template_sort Σ universes n)
   (template_compare_worker Σ universes n) (template_compare_neutral Σ universes n) Γ t u.
Proof. reflexivity. Qed.

Lemma template_compare_neutral_zero Σ universes Γ t u :
 template_compare_neutral Σ universes 0 Γ t u =
 if template_syntax_equal 0 t u then Some true else None.
Proof. reflexivity. Qed.
