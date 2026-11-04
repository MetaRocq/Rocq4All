(* Distributed under the terms of the MIT license. *)
(** Recursive positivity with the certified preferred-abstraction fallback.
    All opening restrictions and reduction guards are shared with the original
    worker. Candidate alternatives are inspected recursively by this worker. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateIndCheck TemplateConversion TemplateDirectPositivity
 TemplateNestedPositivityReduction TemplateNestedPositivity TemplateNestedPositivityCandidateSearch
 TemplateNestedPositivityAbstractionCandidates PartialFixpoint PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
Local Open Scope type_scope.
(** Parameterize only the constructor-abstraction policy. Both policies use
    the same container guards, prefix enumeration, and field inspection. *)
Definition nested_constructor_search:=inductive->inductive->Ast.Env.mutual_inductive_body->
 nat->list Ast.term->Ast.term->
 (Ast.term->orec nested_template_request nested_template_response bool)->
 orec nested_template_request nested_template_response bool.
Fixpoint nested_exhaustive_constructors_with (search:nested_constructor_search) heads bound rec depth ind marker u md nrec actual sources :
 orec nested_template_request nested_template_response bool :=
 match sources with
 | []=>o_ret true
 | source::sources=>
   let formal:=firstn nrec(map Ast.tRel(List.rev(seq 0 md.(Ast.Env.ind_npars)))) in
   orec_bind(search ind marker md nrec formal source
     (fun abstracted=>nested_template_call(nt_constructor((marker,u)::heads) bound rec depth marker u true
       (Ast.subst0(List.rev actual)(subst_instance u abstracted)))o_ret))
     (fun accepted=>if accepted then nested_exhaustive_constructors_with search
        heads bound rec depth ind marker u md nrec actual sources else o_ret false)
 end.
Fixpoint nested_exhaustive_prefixes_with search heads bound rec depth ind marker u md actual sources candidates :
 orec nested_template_request nested_template_response bool :=
 match candidates with
 | [] => o_ret false
 | nrec :: candidates =>
   orec_bind (nested_exhaustive_constructors_with search heads bound rec depth ind marker u md nrec actual sources)
    (fun accepted => if accepted then o_ret true else
      nested_exhaustive_prefixes_with search heads bound rec depth ind marker u md actual sources candidates)
 end.

Definition nested_exhaustive_open_with declarations kn search heads bound rec depth ind u args :
 orec nested_template_request nested_template_response bool :=
 match template_inductive declarations ind with
 | None => o_ret false
 | Some (md,body) =>
   let actual := firstn md.(Ast.Env.ind_npars) args in
   let nrec := nested_template_prefix kn actual in
   let singleton := match md.(Ast.Env.ind_bodies) with [_] => true | _ => false end in
   if singleton && Nat.eqb ind.(inductive_ind) 0 && negb (eqb ind.(inductive_mind) kn) &&
     Nat.eqb md.(Ast.Env.ind_npars) (template_assumptions md.(Ast.Env.ind_params)) &&
     Nat.eqb #|args| (md.(Ast.Env.ind_npars) + template_assumptions body.(Ast.Env.ind_indices)) &&
     nested_template_indices kn u md.(Ast.Env.ind_params) actual body.(Ast.Env.ind_indices) &&
     forallb (nested_template_absent kn depth) (skipn nrec args) &&
     Ast.closedn depth (Ast.mkApps (Ast.tInd ind u) args)
   then if nested_bound_admits bound (nested_boundary declarations ind u args) then
     if nested_template_capture_free rec 0 (Ast.mkApps (Ast.tInd ind u) args) then
     let sources := map (nested_template_source ind md) body.(Ast.Env.ind_ctors) in
     nested_template_call (nt_fresh (kn.1, (kn.2 ++ "_nested")%bs) heads args sources) (fun name =>
       nested_exhaustive_prefixes_with search heads (Some (nested_boundary declarations ind u args)) rec depth ind (mkInd name 0) u md actual sources
         (seq nrec (S (nested_template_uniform_bound md) - nrec)))
     else o_ret false
     else o_ret false
   else o_ret false
 end.

Definition nested_exhaustive_argument_body_with declarations declared kn block_instance arities search heads bound rec depth t :
 orec nested_template_request nested_template_response (bool) :=
if nested_template_absent kn depth t then o_ret true else
   match t with
   | Ast.tProd _ A B => if nested_template_absent kn depth A
     then nested_template_call (nt_argument heads bound (nested_template_recursive_in declared A :: rec) (S depth) B) o_ret else o_ret false
   | Ast.tLetIn _ b _ B => nested_template_call (nt_argument heads bound rec depth (Ast.subst0 [b] B)) o_ret
   | _ =>
     let '(head,args) := AstUtils.decompose_app t in
     match head with
     | Ast.tInd ind u =>
       if existsb (fun h => eqb h (ind,u)) heads then
         o_ret (forallb (nested_template_absent kn depth) args)
       else if eqb ind.(inductive_mind) kn then
         o_ret (direct_positive_occurrence kn block_instance arities t &&
           forallb (nested_template_absent kn depth) args)
       else nested_exhaustive_open_with declarations kn search heads bound rec depth ind u args
     | _ => match nested_inspection_reduct declarations kn heads t with
       | Some reduct => nested_template_call (nt_argument heads bound rec depth reduct) o_ret
       | None => o_ret false end
     end
   end.

