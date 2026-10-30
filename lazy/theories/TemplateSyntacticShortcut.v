(* Distributed under the terms of the MIT license. *)
(** * The engines' syntactic shortcut

    [template_syntax_equal], the fast test both value drivers run first
    ([ValueDriver.value_compare], [ValueDriverBlock.value_compare]): the
    e4636bf62 text of [TemplateConversion.TemplateSyntacticComparison], which
    unified-roundtrip-port removed.  It depends only on urp's kept
    [template_surface_step] and [eqb_template_term], so the extracted engines
    depend on no [MetaRocq.LazyLegacy] module.  [TemplateConversionFuel]
    re-exports it at its original place; its proofs are unchanged. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast AstUtils TemplateBasicAst.
From MetaRocq.SafeChecker Require Import TemplateSyntaxEquality TemplateConversion.

Module TemplateSyntacticComparison.
Import MetaRocq.SafeChecker.TemplateConversion.TemplateSyntacticComparison.
Import Ast TemplateBasicAst.
Fixpoint template_syntax_equal (fuel : nat) (x y : Ast.term) {struct fuel} : bool :=
 if eqb_template_term x y then true else
 match fuel with 0 => false | S remaining =>
 match template_surface_step x with Some x' => template_syntax_equal remaining x' y | None =>
 match template_surface_step y with Some y' => template_syntax_equal remaining x y' | None =>
  match x, y with
  | tRel n, tRel m => eqb n m
  | tVar n, tVar m => eqb n m
  | tEvar n xs, tEvar m ys => eqb n m && forallb2 (template_syntax_equal remaining) xs ys
  | tSort s, tSort s' => eqb s s'
  | tCast t k A, tCast t' k' A' =>
      eqb k k' && (template_syntax_equal remaining) t t' && (template_syntax_equal remaining) A A'
  | tProd na A B, tProd na' A' B'
  | tLambda na A B, tLambda na' A' B' =>
      eqb na.(binder_relevance) na'.(binder_relevance) && (template_syntax_equal remaining) A A' && (template_syntax_equal remaining) B B'
  | tLetIn na b A t, tLetIn na' b' A' t' =>
      eqb na.(binder_relevance) na'.(binder_relevance) && (template_syntax_equal remaining) b b' && (template_syntax_equal remaining) A A' && (template_syntax_equal remaining) t t'
  | tApp f args, tApp f' args' =>
      (template_syntax_equal remaining) f f' && forallb2 (template_syntax_equal remaining) args args'
  | tConst c u, tConst c' u' => eqb c c' && eqb u u'
  | tInd i u, tInd i' u' => eqb i i' && eqb u u'
  | tConstruct i k u, tConstruct i' k' u' => eqb i i' && eqb k k' && eqb u u'
  | tCase ci p c brs, tCase ci' p' c' brs' =>
      eqb ci ci' && forallb2 (template_syntax_equal remaining) p.(pparams) p'.(pparams) &&
      eqb p.(puinst) p'.(puinst) && forallb2 (fun a b => eqb a.(binder_relevance) b.(binder_relevance)) p.(pcontext) p'.(pcontext) &&
      (template_syntax_equal remaining) p.(preturn) p'.(preturn) && (template_syntax_equal remaining) c c' &&
      forallb2 (fun b b' => forallb2 (fun a b => eqb a.(binder_relevance) b.(binder_relevance)) b.(bcontext) b'.(bcontext) &&
        (template_syntax_equal remaining) b.(bbody) b'.(bbody)) brs brs'
  | tProj pr c, tProj pr' c' => eqb pr pr' && (template_syntax_equal remaining) c c'
  | tFix ds n, tFix ds' n'
  | tCoFix ds n, tCoFix ds' n' =>
      eqb n n' && forallb2 (fun d d' =>
        (template_syntax_equal remaining) d.(dtype) d'.(dtype) && (template_syntax_equal remaining) d.(dbody) d'.(dbody) &&
        eqb d.(rarg) d'.(rarg) && eqb d.(dname).(binder_relevance) d'.(dname).(binder_relevance)) ds ds'
  | tInt i, tInt i' => eqb i i'
  | tFloat f, tFloat f' => eqb f f'
  | tString s, tString s' => eqb s s'
  | tArray u xs d A, tArray u' xs' d' A' =>
      eqb u u' && forallb2 (template_syntax_equal remaining) xs xs' &&
      (template_syntax_equal remaining) d d' && (template_syntax_equal remaining) A A'
  | _, _ => false
  end end end end.
End TemplateSyntacticComparison.

(** * WP-U7c: the fuel-free shortcut ([LAZY_URP_NOFUEL.md] §1.2, K4)

    [template_syntax_equal_s]: structural on the left term, the clauses of
    [template_syntax_equal] with the fuel removed.  [template_surface_step]
    (a cast removed, a ζ/β step, an application flattened) builds a term
    that is not a subterm (a substitution can make it bigger, and on an
    untyped term the steps need not stop), so the structural test does NOT
    take it: where either side has a surface step and the two sides are
    not [eqb_template_term]-equal, it answers [false] (the engine then
    runs; [false] is always sound for a shortcut).  Soundness transfer:
    [syntax_equal_s_fuel], an answer [true] is the fuelled test's at every
    fuel from the left term's height ([tdepth]) on.  The converse fails
    (a surface step on one side), so a run whose shortcut answers [false]
    can meet a fuelled run whose shortcut answers [true]: U7e's transfer of
    a [Some false] verdict must not assume the fuelled shortcut is
    [false] (see the gate file). *)
Module TemplateSyntacticComparisonS.
Import MetaRocq.SafeChecker.TemplateConversion.TemplateSyntacticComparison.
Import Ast TemplateBasicAst.

Fixpoint template_syntax_equal_s (x y : Ast.term) {struct x} : bool :=
 if eqb_template_term x y then true else
 match template_surface_step x, template_surface_step y with
 | None, None =>
  match x, y with
  | tRel n, tRel m => eqb n m
  | tVar n, tVar m => eqb n m
  | tEvar n xs, tEvar m ys => eqb n m && forallb2 template_syntax_equal_s xs ys
  | tSort s, tSort s' => eqb s s'
  | tCast t k A, tCast t' k' A' =>
      eqb k k' && template_syntax_equal_s t t' && template_syntax_equal_s A A'
  | tProd na A B, tProd na' A' B'
  | tLambda na A B, tLambda na' A' B' =>
      eqb na.(binder_relevance) na'.(binder_relevance) && template_syntax_equal_s A A' && template_syntax_equal_s B B'
  | tLetIn na b A t, tLetIn na' b' A' t' =>
      eqb na.(binder_relevance) na'.(binder_relevance) && template_syntax_equal_s b b' && template_syntax_equal_s A A' &&
      template_syntax_equal_s t t'
  | tApp f args, tApp f' args' =>
      template_syntax_equal_s f f' && forallb2 template_syntax_equal_s args args'
  | tConst c u, tConst c' u' => eqb c c' && eqb u u'
  | tInd i u, tInd i' u' => eqb i i' && eqb u u'
  | tConstruct i k u, tConstruct i' k' u' => eqb i i' && eqb k k' && eqb u u'
  | tCase ci p c brs, tCase ci' p' c' brs' =>
      eqb ci ci' && forallb2 template_syntax_equal_s p.(pparams) p'.(pparams) &&
      eqb p.(puinst) p'.(puinst) && forallb2 (fun a b => eqb a.(binder_relevance) b.(binder_relevance)) p.(pcontext) p'.(pcontext) &&
      template_syntax_equal_s p.(preturn) p'.(preturn) && template_syntax_equal_s c c' &&
      forallb2 (fun b b' => forallb2 (fun a b => eqb a.(binder_relevance) b.(binder_relevance)) b.(bcontext) b'.(bcontext) &&
        template_syntax_equal_s b.(bbody) b'.(bbody)) brs brs'
  | tProj pr c, tProj pr' c' => eqb pr pr' && template_syntax_equal_s c c'
  | tFix ds n, tFix ds' n'
  | tCoFix ds n, tCoFix ds' n' =>
      eqb n n' && forallb2 (fun d d' =>
        template_syntax_equal_s d.(dtype) d'.(dtype) && template_syntax_equal_s d.(dbody) d'.(dbody) &&
        eqb d.(rarg) d'.(rarg) && eqb d.(dname).(binder_relevance) d'.(dname).(binder_relevance)) ds ds'
  | tInt i, tInt i' => eqb i i'
  | tFloat f, tFloat f' => eqb f f'
  | tString s, tString s' => eqb s s'
  | tArray u xs d A, tArray u' xs' d' A' =>
      eqb u u' && forallb2 template_syntax_equal_s xs xs' &&
      template_syntax_equal_s d d' && template_syntax_equal_s A A'
  | _, _ => false
  end
 | _, _ => false
 end.

(** The height of a term (the fuel the fuelled test needs on the left). *)
Definition lmax (l : list nat) : nat := fold_right Nat.max 0 l.

Fixpoint tdepth (t : Ast.term) : nat :=
  match t with
  | tEvar _ xs => S (lmax (map tdepth xs))
  | tCast t _ A => S (Nat.max (tdepth t) (tdepth A))
  | tProd _ A B | tLambda _ A B => S (Nat.max (tdepth A) (tdepth B))
  | tLetIn _ b A t => S (Nat.max (tdepth b) (Nat.max (tdepth A) (tdepth t)))
  | tApp f args => S (Nat.max (tdepth f) (lmax (map tdepth args)))
  | tCase _ p c brs =>
      S (Nat.max (lmax (map tdepth p.(pparams)))
           (Nat.max (tdepth p.(preturn)) (Nat.max (tdepth c) (lmax (map (fun b => tdepth b.(bbody)) brs)))))
  | tProj _ c => S (tdepth c)
  | tFix ds _ | tCoFix ds _ => S (lmax (map (fun d => Nat.max (tdepth d.(dtype)) (tdepth d.(dbody))) ds))
  | tArray _ xs d A => S (Nat.max (lmax (map tdepth xs)) (Nat.max (tdepth d) (tdepth A)))
  | _ => 1
  end.

Lemma lmax_in {X} (h : X -> nat) a l : In a l -> h a <= lmax (map h l).
Proof.
  induction l as [|b l IH]; [intros []|]. intros [<-|Hin]; cbn; [apply Nat.le_max_l|].
  etransitivity; [apply IH, Hin|apply Nat.le_max_r].
Qed.

Lemma forallb2_impl_in {A B} (f g : A -> B -> bool) l l' :
  (forall a b, In a l -> f a b = true -> g a b = true) -> forallb2 f l l' = true -> forallb2 g l l' = true.
Proof.
  induction l as [|a l IH] in l' |- *; intros H; destruct l' as [|b l']; cbn; try discriminate; auto.
  intros E. apply andb_prop in E as [E1 E2]. rewrite (H a b (or_introl eq_refl) E1). cbn.
  apply IH; [|exact E2]. intros. apply H; [right|]; assumption.
Qed.

Lemma tdepth_pos t : 1 <= tdepth t.
Proof. destruct t; cbn; lia. Qed.

Import TemplateSyntacticComparison.

Lemma syntax_equal_s_depth : forall n x y, tdepth x <= n ->
  template_syntax_equal_s x y = true -> template_syntax_equal n x y = true.
Proof.
  induction n as [|n IH]; intros x y Hd H; [pose proof (tdepth_pos x); lia|].
  assert (Hl : forall {X} (h : X -> nat) a l, In a l -> h a <= lmax (map h l)) by (intros; apply lmax_in; assumption).
  destruct x; cbn [template_syntax_equal_s template_syntax_equal] in H |- *;
    (destruct (eqb_template_term _ y); [reflexivity|]);
    (match goal with |- context [template_surface_step ?t] =>
       lazymatch t with y => fail | _ => destruct (template_surface_step t); [cbn in H; discriminate H|] end end);
    (destruct (template_surface_step y); [cbn in H; discriminate H|]);
    destruct y; try discriminate; cbn [tdepth] in Hd;
    repeat match goal with
    | H : (_ && _)%bool = true |- _ => apply andb_prop in H as [? ?]
    | |- (_ && _)%bool = true => apply andb_true_intro; split
    end; try assumption;
    try (apply IH; [lia|assumption]);
    try (eapply forallb2_impl_in; [|eassumption]; intros a b Hin Hab; cbn beta in Hab |- *;
         repeat match goal with
         | H : (_ && _)%bool = true |- _ => apply andb_prop in H as [? ?]
         | |- (_ && _)%bool = true => apply andb_true_intro; split
         end; try assumption;
         (apply IH; [|assumption]);
         match goal with
         | Hin : In a ?l |- tdepth ?t <= _ =>
             first [ pose proof (Hl _ tdepth a l Hin)
                   | pose proof (Hl _ (fun b => tdepth b.(bbody)) a l Hin)
                   | pose proof (Hl _ (fun d => Nat.max (tdepth d.(dtype)) (tdepth d.(dbody))) a l Hin);
                     pose proof (Nat.le_max_l (tdepth a.(dtype)) (tdepth a.(dbody)));
                     pose proof (Nat.le_max_r (tdepth a.(dtype)) (tdepth a.(dbody))) ];
             cbn beta in *; lia
         end).
Qed.

Theorem syntax_equal_s_fuel x y : template_syntax_equal_s x y = true ->
  exists n0, forall n, n0 <= n -> template_syntax_equal n x y = true.
Proof. intros H. exists (tdepth x). intros n Hn. exact (syntax_equal_s_depth n x y Hn H). Qed.

End TemplateSyntacticComparisonS.
