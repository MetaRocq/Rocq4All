(* Distributed under the terms of the MIT license. *)
(** Closure-to-closure positive conversion.  Only a completed reference
    comparison may be proposed.  Unsupported shapes, mismatches, scheduling
    stops and exhausted optimization work all decline to the old comparator. *)
From MetaRocq.Utils Require Import utils PartialFixpoint CertifiedShortcut.
From MetaRocq.Common Require Import BasicAst Universes Reflect.
From MetaRocq.Template Require Import Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import TemplateSyntaxEquality TemplateNatLiteralComparison.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateClosureSyntax TemplateClosureMachine
 TemplateClosureProjection TemplateClosureKernel TemplateClosureEquivalence
 TemplateClosureComparison TemplateClosureShortcut.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import List ssreflect ssrbool.
Import ListNotations TemplateClosure.
Module TemplateClosureConversion.

Section Conversion.
Context (declarations:Ast.Env.global_declarations)(universes:template_universe_comparison).
Local Abbreviation reference := (TemplateSplit.step declarations universes).

(** A terminal closure keeps its fields suspended.  In particular this must
    not match [terminal c] and discard its payload: strict extraction would
    already have expanded the captured environments in that payload. *)
Definition halted (context:Ast.Env.context) c : option closure :=
 match TemplateClosureProjection.constructor_view c with
 |Some h=>Some(applied(raw(tConstruct h.(TemplateClosureProjection.family)
   h.(TemplateClosureProjection.ordinal)h.(TemplateClosureProjection.instance)))
   h.(TemplateClosureProjection.fields))
 |None=>match expose c with
   |hlambda _ _ _|hprod _ _ _=>Some c
   |hrel index=>match nth_error context index with
     |Some d=>match d.(TemplateBasicAst.decl_body)with None=>Some c|_=>None end|_=>None end
   |boundary value=>match value with
     |tConst key _=>match template_lookup declarations key with
       |Some(Ast.Env.ConstantDecl d)=>match d.(Ast.Env.cst_body)with None=>Some(raw value)|_=>None end
       |_=>None end
     |tVar _|tEvar _ _|tSort _|tProd _ _ _|tLambda _ _ _|tInd _ _|tConstruct _ _ _
     |tFix _ _|tCoFix _ _|tInt _|tFloat _|tString _|tArray _ _ _ _=>Some(raw value)
     |_=>None end
   |_=>None end
 end.
Lemma halted_terminal context c next : halted context c=Some next ->
 TemplateClosureKernel.terminal declarations context c=Some(readback next).
Proof.
 unfold halted,TemplateClosureKernel.terminal.
 destruct(TemplateClosureProjection.constructor_view c);[intro found;now injection found as <-|].
 pose proof(expose_exact c)as same;destruct(expose c);try discriminate;
 try(intro found;now injection found as <-).
 - destruct(nth_error context index)as[d|];[|discriminate].
   destruct d.(TemplateBasicAst.decl_body);[discriminate|].
   intro found;injection found as <-. cbn[head_readback]in same;now rewrite same.
 - destruct value;try discriminate;try(intro found;now injection found as <-).
   match goal with|-context[template_lookup declarations ?key]=>
     destruct(template_lookup declarations key)as[[d|d]|]end;try discriminate.
   destruct d.(Ast.Env.cst_body);[discriminate|]. intro found;now injection found as <-.
Qed.
Fixpoint finish context (stop:closure->bool) budget c : option closure :=
 if stop c then None else
 match halted context c with
 |Some next=>Some next
 |None=>match budget with
   |0=>None
   |S budget=>match TemplateClosureKernel.advance declarations context budget c with
     |Some next=>finish context stop budget next|None=>None end
   end
 end.
Theorem finish_reference context stop budget c next : finish context stop budget c=Some next ->
 graph reference(TemplateClosureMachine.query context c)(Some(readback next)).
Proof.
 induction budget as[|budget IH]in c,next|-*;cbn[finish];destruct(stop c);try discriminate;
 destruct(halted context c)as[terminal|]eqn:done.
 all:try(intro found;injection found as <-;apply TemplateClosureKernel.terminal_reference;
   now apply halted_terminal).
 - discriminate.
 - destruct(TemplateClosureKernel.advance declarations context budget c)as[advanced|]eqn:moved;[|discriminate].
   intro found;eapply TemplateClosureKernel.advance_reference;[exact moved|now apply IH].
Qed.

Definition record_head t := match t with
 |tInd ind _=>match template_inductive declarations ind with Some(_,id)=>template_eta_record id|None=>false end
 |_=>false end.
Definition product_shape t := match t with tProd _ _ _=>true|_=>false end.
Definition regular t := if product_shape t then false else negb(record_head(fst(decompose_app t))).
Definition neutral_shape t := match t with tProd _ _ _|tSort _=>false|_=>true end.
Definition not_record budget c := match TemplateClosureComparison.view budget c with
 |Some(boundary t)=>negb(record_head t)
 |Some(happ false _ _)|Some(hrel _)|Some(hlambda _ _ _)|Some(hprod _ _ _)
 |Some(hlet _ _ _ _)|Some(hcast _ _ _)|Some(hproj _ _)=>true
 |_=>false end.
Lemma not_record_exact budget c : not_record budget c=true -> record_head(readback c)=false.
Proof.
 unfold not_record;destruct(TemplateClosureComparison.view budget c)as[h|]eqn:seen;[|discriminate].
 rewrite <-(TemplateClosureComparison.view_exact _ _ _ seen).
 destruct h;cbn[head_readback record_head];try discriminate;try reflexivity.
 - destruct flatten;[discriminate|reflexivity].
 - intro checked;now apply negb_true_iff in checked.
Qed.
Definition ordinary budget c := match TemplateClosureComparison.view budget c with
 |Some(happ false function _)=>not_record budget function
 |Some(hrel _)|Some(hlambda _ _ _)|Some(hlet _ _ _ _)|Some(hcast _ _ _)|Some(hproj _ _)=>true
 |Some(boundary t)=>regular t
 |_=>false end.
Lemma ordinary_exact budget c : ordinary budget c=true -> regular(readback c)=true.
Proof.
 unfold ordinary;destruct(TemplateClosureComparison.view budget c)as[h|]eqn:seen;[|discriminate].
 rewrite <-(TemplateClosureComparison.view_exact _ _ _ seen).
 destruct h;try discriminate;try reflexivity;try(intro checked;exact checked).
 destruct flatten;[discriminate|].
 change(not_record budget function=true -> negb(record_head(readback function))=true).
 intro checked;now rewrite(not_record_exact _ _ checked).
Qed.
Definition neutral_value budget c := match TemplateClosureComparison.view budget c with
 |Some(hrel _)|Some(hlambda _ _ _)|Some(hlet _ _ _ _)|Some(hcast _ _ _)|Some(happ false _ _)|Some(hproj _ _)=>true
 |Some(boundary t)=>neutral_shape t
 |_=>false end.
Lemma neutral_value_exact budget c : neutral_value budget c=true -> neutral_shape(readback c)=true.
Proof.
 unfold neutral_value;destruct(TemplateClosureComparison.view budget c)as[h|]eqn:seen;[|discriminate].
 rewrite <-(TemplateClosureComparison.view_exact _ _ _ seen).
 destruct h;cbn[head_readback neutral_shape];try discriminate;try reflexivity;try(intro checked;exact checked).
 destruct flatten;[discriminate|reflexivity].
Qed.

Lemma shortcut_reflexive t : template_partial_shortcut t t=true.
Proof.
 assert(same:eqb_template_term t t=true)by exact(@ReflectEq.eqb_refl term template_term_reflect t).
 destruct t;unfold template_partial_shortcut;fold template_partial_shortcut;now rewrite same.
Qed.
Lemma neutral_reflexive left right t : graph reference(split_neutral left right t t)(Some true).
Proof.
 apply orec_returns_graph;change(orec_returns reference(TemplateSplit.neutral_step declarations universes left right t t)(Some true)).
 unfold TemplateSplit.neutral_step;rewrite shortcut_reflexive;constructor.
Qed.
Lemma neutral_returns left right t : orec_returns reference(TemplateSplit.neutral left right t t)(Some true).
Proof. unfold TemplateSplit.neutral;econstructor;[apply neutral_reflexive|constructor]. Qed.
Lemma neutral_shape_match {C} value other_value (sort_case:sort->sort->C)
 (product_case:aname->term->term->aname->term->term->C)(other:C) :
 neutral_shape value=true ->
 (match value,other_value with
 |tSort x,tSort y=>sort_case x y
 |tProd na dom cod,tProd nb dom' cod'=>product_case na dom cod nb dom' cod'
 |_,_=>other end)=other.
Proof. destruct value;try discriminate;reflexivity. Qed.

Lemma regular_product t : regular t=true -> product_shape t=false.
Proof. unfold regular;destruct(product_shape t);[discriminate|reflexivity]. Qed.
Lemma regular_record t : regular t=true -> record_head(fst(decompose_app t))=false.
Proof. unfold regular;destruct(product_shape t);[discriminate|intro checked;now apply negb_true_iff in checked]. Qed.
Lemma nonproduct_match {C} first second
 (products:aname->term->term->aname->term->term->C)(mixed other:C):
 product_shape first=false -> product_shape second=false ->
 (match first,second with
 |tProd na dom cod,tProd nb dom' cod'=>products na dom cod nb dom' cod'
 |tProd _ _ _,_|_,tProd _ _ _=>mixed
 |_,_=>other end)=other.
Proof. destruct first,second;cbn[product_shape];intros;try discriminate;reflexivity. Qed.
Lemma reduced_agreement left A s right B r t u A' B' value :
 template_native_disjoint t u=false -> regular A'=true -> regular B'=true -> neutral_shape value=true ->
 graph reference(split_local(request_whnf left A))(Some A') ->
 graph reference(split_local(request_whnf right B))(Some B') ->
 graph reference(split_local(request_whnf left t))(Some value) ->
 graph reference(split_local(request_whnf right u))(Some value) ->
 graph reference(split_compare left A s right B r t u)(Some true).
Proof.
 intros disjoint type_left type_right shape head_left head_right term_left term_right.
 apply orec_returns_graph;change(orec_returns reference
   (TemplateSplit.compare_step declarations universes left A s right B r t u)(Some true)).
 unfold TemplateSplit.compare_step.
 destruct(template_partial_shortcut t u);[constructor|].
 destruct(Sort.is_sprop s && Sort.is_sprop r);[constructor|]. rewrite disjoint.
 unfold TemplateSplit.bind,TemplateSplit.head;cbn[orec_bind].
 rewrite(TemplateClosureEquivalence.known_call declarations universes _ _ _ _ head_left).
 cbn. rewrite(TemplateClosureEquivalence.known_call declarations universes _ _ _ _ head_right).
 cbn. rewrite(nonproduct_match A' B' _ _ _ (regular_product _ type_left)(regular_product _ type_right)).
 cbn;rewrite(TemplateClosureEquivalence.known_call declarations universes _ _ _ _ term_left).
 cbn;rewrite(TemplateClosureEquivalence.known_call declarations universes _ _ _ _ term_right).
 pose proof(regular_record _ type_left)as record_left;pose proof(regular_record _ type_right)as record_right.
 destruct(decompose_app A')as[h args]eqn:left_head;destruct(decompose_app B')as[k args']eqn:right_head.
 cbn[fst]in record_left,record_right;unfold record_head in record_left,record_right.
 cbn;rewrite record_left record_right;cbn.
 rewrite(neutral_shape_match value value _ _ _ shape);apply neutral_returns.
Qed.

Lemma compare_shortcut left A s right B r t u : template_partial_shortcut t u=true ->
 graph reference(split_compare left A s right B r t u)(Some true).
Proof.
 intro checked;apply orec_returns_graph;change(orec_returns reference
  (TemplateSplit.compare_step declarations universes left A s right B r t u)(Some true)).
 unfold TemplateSplit.compare_step;rewrite checked;constructor.
Qed.
Definition attempt (stop:closure->bool) budget q : option(template_split_response q) :=
 match q as q return option(template_split_response q)with
 |split_compare first_context A _ second_context B _ t u=>
   if template_partial_shortcut t u then Some(Some true)else
   if template_native_disjoint t u then None else
   match finish first_context stop budget(raw A),finish second_context stop budget(raw B)with
   |Some type_left,Some type_right=>
     if ordinary budget type_left && ordinary budget type_right then
       match finish first_context stop budget(raw t),finish second_context stop budget(raw u)with
       |Some value_left,Some value_right=>
         if neutral_value budget value_left && TemplateClosureComparison.same budget value_left value_right
         then Some(Some true)else None
       |_,_=>None end
     else None
   |_,_=>None end
 |_=>None end.
Theorem attempt_sound stop budget q result : attempt stop budget q=Some result -> graph reference q result.
Proof.
 destruct q as[request|left A s right B r t u|];[destruct request;discriminate| |discriminate].
 cbn[attempt]. destruct(template_partial_shortcut t u)eqn:shortcut.
 { intro found;injection found as <-;now apply compare_shortcut. }
 destruct(template_native_disjoint t u)eqn:disjoint;[discriminate|].
 destruct(finish left stop budget(raw A))as[type_left|]eqn:left_type;[|discriminate].
 destruct(finish right stop budget(raw B))as[type_right|]eqn:right_type;[|discriminate].
 destruct(ordinary budget type_left && ordinary budget type_right)eqn:types;[|discriminate].
 destruct(finish left stop budget(raw t))as[value_left|]eqn:left_value;[|discriminate].
 destruct(finish right stop budget(raw u))as[value_right|]eqn:right_value;[|discriminate].
 destruct(neutral_value budget value_left && TemplateClosureComparison.same budget value_left value_right)eqn:values;[|discriminate].
 intro found;injection found as <-.
 apply andb_true_iff in types as[type_l type_r];apply andb_true_iff in values as[shape equal].
 apply TemplateClosureComparison.same_sound in equal.
 eapply reduced_agreement with(A':=readback type_left)(B':=readback type_right)(value:=readback value_left).
 - exact disjoint.
 - exact(ordinary_exact budget type_left type_l).
 - exact(ordinary_exact budget type_right type_r).
 - exact(neutral_value_exact budget value_left shape).
 - now apply(finish_reference _ _ _ _ _ left_type).
 - now apply(finish_reference _ _ _ _ _ right_type).
 - now apply(finish_reference _ _ _ _ _ left_value).
 - rewrite equal;now apply(finish_reference _ _ _ _ _ right_value).
Qed.
End Conversion.
End TemplateClosureConversion.
