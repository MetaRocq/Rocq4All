(* Distributed under the terms of the MIT license. *)
(** Accepted executions produce structural raw positivity certificates. The
    certificate records original abstraction/uniformity, a fresh symbolic head,
    an admissible prefix, and every instantiated constructor. The PCUIC interpretation
    of symbolic fields is in TemplateNestedPositivityFieldInterpretation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.SafeChecker Require Import PartialFixpointGraph.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateIndCheck PartialFixpoint TemplateConversion TemplateDirectPositivity TemplateNestedPositivityReduction TemplateNestedPositivity TemplateNestedPositivityAbstraction TemplateNestedPositivityFresh.
From Partial Require Import Util Partial PFix.
Local Open Scope type_scope.

Definition nested_raw_open_valid kn depth ind u args md body :=
 let actual := firstn md.(Ast.Env.ind_npars) args in
 let nrec := nested_template_prefix kn actual in
 let singleton := match md.(Ast.Env.ind_bodies) with [_] => true | _ => false end in
 singleton && Nat.eqb ind.(inductive_ind) 0 && negb (eqb ind.(inductive_mind) kn) &&
 Nat.eqb md.(Ast.Env.ind_npars) (template_assumptions md.(Ast.Env.ind_params)) &&
 Nat.eqb #|args| (md.(Ast.Env.ind_npars) + template_assumptions body.(Ast.Env.ind_indices)) &&
 nested_template_indices kn u md.(Ast.Env.ind_params) actual body.(Ast.Env.ind_indices) &&
 forallb (nested_template_absent kn depth) (skipn nrec args) &&
 Ast.closedn depth (Ast.mkApps (Ast.tInd ind u) args).

Section RawJudgments.
Context (declarations : Ast.Env.global_declarations) (kn : kername)
 (instance : Instance.t) (arities : list nat).
Context (abstraction : inductive -> inductive -> Ast.Env.mutual_inductive_body -> nat -> Ast.term -> Ast.term -> Type).
Inductive nested_raw_argument_using : list nested_template_head -> list bool -> nat -> Ast.term -> Type :=
| nrp_closed heads rec depth t : nested_template_absent kn depth t -> nested_raw_argument_using heads rec depth t
| nrp_product heads rec depth na A B : nested_template_absent kn depth A ->
 nested_raw_argument_using heads (nested_template_recursive declarations A :: rec) (S depth) B -> nested_raw_argument_using heads rec depth (Ast.tProd na A B)
| nrp_let heads rec depth na b A B : nested_raw_argument_using heads rec depth (Ast.subst0 [b] B) ->
 nested_raw_argument_using heads rec depth (Ast.tLetIn na b A B)
| nrp_head heads rec depth t ind u args : AstUtils.decompose_app t = (Ast.tInd ind u,args) ->
 In (ind,u) heads -> forallb (nested_template_absent kn depth) args -> nested_raw_argument_using heads rec depth t
| nrp_recursive heads rec depth t args ind u : AstUtils.decompose_app t = (Ast.tInd ind u,args) ->
 direct_positive_occurrence kn instance arities t -> forallb (nested_template_absent kn depth) args ->
 nested_raw_argument_using heads rec depth t
| nrp_reduction heads rec depth t next : nested_template_reduct declarations t = Some next ->
 nested_raw_argument_using heads rec depth next -> nested_raw_argument_using heads rec depth t
| nrp_nested heads rec depth t ind u args md body marker nrec :
 AstUtils.decompose_app t = (Ast.tInd ind u,args) ->
 template_inductive declarations ind = Some (md,body) ->
 nested_raw_open_valid kn depth ind u args md body ->
 nested_template_capture_free rec 0 (Ast.mkApps (Ast.tInd ind u) args) ->
 nested_template_freshb declarations kn marker heads args
   (map (nested_template_source ind md) body.(Ast.Env.ind_ctors)) ->
 In nrec (seq (nested_template_prefix kn (firstn md.(Ast.Env.ind_npars) args))
   (S (nested_template_uniform_bound md) - nested_template_prefix kn (firstn md.(Ast.Env.ind_npars) args))) ->
 All (fun source => ∑ abstracted,
   abstraction ind (mkInd marker 0) md nrec source abstracted *
   nested_raw_constructor_using ((mkInd marker 0,u)::heads) rec depth (mkInd marker 0) u true
     (Ast.subst0 (List.rev (firstn md.(Ast.Env.ind_npars) args)) (subst_instance u abstracted)))
   (map (nested_template_source ind md) body.(Ast.Env.ind_ctors)) ->
 nested_raw_argument_using heads rec depth t
with nested_raw_constructor_using : list nested_template_head -> list bool -> nat -> inductive -> Instance.t -> bool -> Ast.term -> Type :=
| nrc_conclusion heads rec depth head u reduce t args :
 AstUtils.decompose_app t = (Ast.tInd head u,args) ->
 forallb (nested_template_absent kn depth) args -> nested_raw_constructor_using heads rec depth head u reduce t
| nrc_product heads rec depth head u reduce na A B : nested_raw_argument_using heads rec depth A ->
 nested_raw_constructor_using heads (nested_template_recursive declarations A :: rec) (S depth) head u reduce B ->
 nested_raw_constructor_using heads rec depth head u reduce (Ast.tProd na A B)
| nrc_let heads rec depth head u reduce na b A B :
 nested_raw_constructor_using heads rec depth head u reduce (Ast.subst0 [b] B) ->
 nested_raw_constructor_using heads rec depth head u reduce (Ast.tLetIn na b A B)
| nrc_reduction heads rec depth head u t next : nested_template_reduct declarations t = Some next ->
 nested_raw_constructor_using heads rec depth head u true next -> nested_raw_constructor_using heads rec depth head u true t.
End RawJudgments.

Lemma nested_ind_bind_return {Q R} q (pre : Q -> Prop)
 (post : forall q, R q -> Prop) (tree : orec Q R (R q)) :
 orec_ind_step q pre post (orec_bind tree o_ret) -> orec_ind_step q pre post tree.
Proof.
 induction tree as [v|P k ih|request k ih]; cbn.
 - trivial.
 - intros checked h. apply ih. apply checked.
 - intros [before after]. split; [exact before|]. intros v accepted. apply ih. now apply after.
Qed.

Lemma nested_partial_bind_inv {A B} (p : partial A) (k : A -> partial B) result :
 p_bind p k ↦ result -> exists value, p ↦ value /\ k value ↦ result.
Proof.
 destruct p as [domain compute]. intros [defined computed].
 destruct defined as [before after]. exists (compute before). split.
 - split; [exact before|]. intro other. exact (unique_value {| defined := domain; value := compute |} other before).
 - split; [exact after|]. intro other.
   specialize (computed (ex_intro _ before after)). cbn in computed.
   rewrite <- computed. apply unique_value.
Qed.

