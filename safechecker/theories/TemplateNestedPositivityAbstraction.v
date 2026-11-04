(* Distributed under the terms of the MIT license. *)
(** Erasure-level correctness of constructor abstraction. This intermediate
    grammar exposes original uniform arguments and every traversed field;
    reflection to the PCUIC abstraction judgment is a separate obligation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.SafeChecker Require Import PartialFixpointGraph.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateDirectPositivity TemplateNestedPositivity.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityUniform.
From Partial Require Import Util Partial PFix.

Inductive nested_raw_abstraction declarations owner marker u nrec :
 list Ast.term -> Ast.term -> Ast.term -> Type :=
| nra_closed parameters t : template_no_ind_occ owner.(inductive_mind) t ->
 nested_raw_abstraction declarations owner marker u nrec parameters t t
| nra_recursive parameters t args :
 AstUtils.decompose_app t = (Ast.tInd owner u,args) ->
 All2 (nested_uniform_reduction declarations) (firstn nrec args) parameters ->
 forallb (template_no_ind_occ owner.(inductive_mind)) args ->
 nested_raw_abstraction declarations owner marker u nrec parameters t
   (Ast.mkApps (Ast.tInd marker u) (skipn nrec args))
| nra_inductive parameters t ind v args output :
 AstUtils.decompose_app t = (Ast.tInd ind v,args) ->
 ind.(inductive_mind) <> owner.(inductive_mind) ->
 All2 (nested_raw_abstraction declarations owner marker u nrec parameters) args output ->
 nested_raw_abstraction declarations owner marker u nrec parameters t
   (Ast.mkApps (Ast.tInd ind v) output)
| nra_product parameters na A B A' B' :
 nested_raw_abstraction declarations owner marker u nrec parameters A A' ->
 nested_raw_abstraction declarations owner marker u nrec (map (Ast.lift 1 0) parameters) B B' ->
 nested_raw_abstraction declarations owner marker u nrec parameters (Ast.tProd na A B) (Ast.tProd na A' B')
| nra_lambda parameters na A B A' B' :
 nested_raw_abstraction declarations owner marker u nrec parameters A A' ->
 nested_raw_abstraction declarations owner marker u nrec (map (Ast.lift 1 0) parameters) B B' ->
 nested_raw_abstraction declarations owner marker u nrec parameters (Ast.tLambda na A B) (Ast.tLambda na A' B')
| nra_reduction parameters t next output :
 direct_positivity_reduct declarations t = Some next ->
 nested_raw_abstraction declarations owner marker u nrec parameters next output ->
 nested_raw_abstraction declarations owner marker u nrec parameters t output.

Lemma nested_ind_bind_assoc {A B C D} (a : A) (pre : A -> Prop)
 (post : forall q, B q -> Prop) (tree : orec A B C)
 (k : C -> orec A B D) (l : D -> orec A B (B a)) :
 orec_ind_step a pre post (orec_bind tree (fun x => orec_bind (k x) l)) ->
 orec_ind_step a pre post (orec_bind (orec_bind tree k) l).
Proof.
 induction tree as [x|P branch ih|q branch ih]; cbn.
 - trivial.
 - intros valid h. apply ih. apply valid.
 - intros [ready valid]. split; [exact ready|]. intros v good. apply ih. now apply valid.
Qed.

Lemma nested_raw_abstraction_absent declarations owner marker u nrec
 (different : marker.(inductive_mind) <> owner.(inductive_mind)) :
 forall parameters source output,
 nested_raw_abstraction declarations owner marker u nrec parameters source output ->
 template_no_ind_occ owner.(inductive_mind) output.
Proof.
 fix ih 4. intros parameters source output abstracted. destruct abstracted.
 - assumption.
 - rewrite template_no_ind_occ_mkApps. apply andb_and. split.
   + cbn [template_no_ind_occ]. apply ReflectEq.neqb. congruence.
   + eapply forallb_skipn. eassumption.
 - rewrite template_no_ind_occ_mkApps. apply andb_and. split.
   + cbn [template_no_ind_occ]. apply ReflectEq.neqb. congruence.
   + apply All_forallb. clear e. revert args output a. fix fields 3.
     intros args output mapped. destruct mapped; constructor.
     * eapply ih. eassumption.
     * eapply fields. eassumption.
 - apply andb_and. split; eapply ih; eassumption.
 - apply andb_and. split; eapply ih; eassumption.
 - eapply ih. eassumption.
Qed.

Section AbstractionWorker.
Context (declarations : Ast.Env.global_declarations) (kn : kername) (instance : Instance.t) (arities : list nat).
Definition nested_abstraction_pre q :=
 match q with nt_abstract _ _ _ _ _ _ | nt_uniform _ _ => True | _ => False end.
Definition nested_abstraction_post q : nested_template_response q -> Prop :=
 match q with
 | nt_abstract owner marker u nrec parameters source => fun result =>
     forall output, result = Some output -> squash (nested_raw_abstraction declarations owner marker u nrec parameters source output)
 | nt_uniform args parameters => fun accepted => accepted = true ->
     squash (All2 (nested_uniform_reduction declarations) args parameters)
 | _ => fun _ => True end.

End AbstractionWorker.
