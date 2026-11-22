(* Distributed under the terms of the MIT license. *)
(** Finite environment extension implements simultaneous substitution. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Import Ast AstUtils TemplateBasicAst TemplateSyntaxSharing.
From MetaRocq.SafeChecker Require Import TemplateClosureSubstitution TemplateClosureEnvironment
 TemplateEnvironmentClosure TemplateClosureRelocation.
From Stdlib Require Import List ssreflect Lia.
Import ListNotations TemplateClosureSubstitution TemplateClosureEnvironment.
Module TemplateEnvironmentFusion.
Fixpoint instantiate_supported t {struct t}:forall rho k,
 syntax_supported k t=true->instantiate rho k t=t.
Proof.
 destruct t as[i|v|ev args|u|a kind ty|na ty body|na ty body|na value ty body|fn args|c u|ind u|ind idx u|ci p discr brs|p value|defs idx|defs idx|i|fl|str|u arr default ty|ind value];
 intros rho k checked;cbn[instantiate syntax_supported]in checked|-*;try reflexivity.
 - apply Nat.ltb_lt in checked;assert(Nat.leb k i=false)as inside by(apply Nat.leb_gt;lia);now rewrite inside.

 - now rewrite(map_identity_checked(syntax_supported k) _ (fun x hx=>instantiate_supported x rho k hx)args checked).
 - apply andb_true_iff in checked as[ca ct].
   now rewrite(instantiate_supported a rho k ca)(instantiate_supported ty rho k ct).
 - apply andb_true_iff in checked as[ct cb].
   now rewrite(instantiate_supported ty rho k ct)(instantiate_supported body rho(S k)cb).
 - apply andb_true_iff in checked as[ct cb].
   now rewrite(instantiate_supported ty rho k ct)(instantiate_supported body rho(S k)cb).
 - repeat rewrite andb_true_iff in checked;destruct checked as[[cv ct]cb].
   now rewrite(instantiate_supported value rho k cv)(instantiate_supported ty rho k ct)(instantiate_supported body rho(S k)cb).
 - repeat rewrite andb_true_iff in checked;destruct checked as[[[head nonempty]cf]ca].
   rewrite(instantiate_supported fn rho k cf)(map_identity_checked(syntax_supported k) _ (fun x hx=>instantiate_supported x rho k hx)args ca).
   apply negb_true_iff in head;destruct args;[discriminate nonempty|].
   destruct fn;cbn[Ast.isApp]in head;try discriminate;reflexivity.
 - apply andb_true_iff in checked as[left cb];apply andb_true_iff in left as[cp cc].
   rewrite(predicate_identity_checked(syntax_supported k)(syntax_supported(length(pcontext p)+k)) _ _
    (fun x hx=>instantiate_supported x rho k hx)(fun x hx=>instantiate_supported x rho(length(pcontext p)+k)hx)p cp).
   rewrite(instantiate_supported discr rho k cc).
   rewrite(map_identity_checked(fun b=>test_branch(syntax_supported(length(bcontext b)+k)) b)_
    (branch_identity_checked(fun n=>syntax_supported(n+k))(fun n=>instantiate rho(n+k))
      (fun n x hx=>instantiate_supported x rho(n+k)hx))brs cb);reflexivity.
 - now rewrite(instantiate_supported value rho k checked).
 - rewrite(map_identity_checked(test_def(syntax_supported k)(syntax_supported(length defs+k)))_
    (def_identity_checked(syntax_supported k)(syntax_supported(length defs+k)) _ _
      (fun x hx=>instantiate_supported x rho k hx)(fun x hx=>instantiate_supported x rho(length defs+k)hx))defs checked);reflexivity.
 - rewrite(map_identity_checked(test_def(syntax_supported k)(syntax_supported(length defs+k)))_
    (def_identity_checked(syntax_supported k)(syntax_supported(length defs+k)) _ _
      (fun x hx=>instantiate_supported x rho k hx)(fun x hx=>instantiate_supported x rho(length defs+k)hx))defs checked);reflexivity.
 - repeat rewrite andb_true_iff in checked;destruct checked as[[ca cd]ct].
   now rewrite(map_identity_checked(syntax_supported k) _ (fun x hx=>instantiate_supported x rho k hx)arr ca)
      (instantiate_supported default rho k cd)(instantiate_supported ty rho k ct).
Defined.

Fixpoint extend_values(inserted:list term)(rho:nat->term)(index:nat):term:=
 match inserted,index with [],_=>rho index|value::_,0=>value|_::tail,S index=>extend_values tail rho index end.
Lemma extend_values_tail inserted rho index:length inserted<=index->
 extend_values inserted rho index=rho(index-length inserted).
Proof. revert index;induction inserted as[|value tail IH];intros index bound;[cbn;now rewrite Nat.sub_0_r|].
 destruct index;[cbn in bound;lia|];cbn;apply IH;cbn in bound;lia. Qed.
Lemma extend_values_nth inserted rho index value:nth_error inserted index=Some value->
 extend_values inserted rho index=value.
Proof. revert index;induction inserted as[|x xs IH];intros[|index]found;cbn in *;try discriminate.
 - now inversion found.
 - now apply IH.
Qed.
Lemma subst_lift_many inserted t k:canonical t=true->
 Ast.subst inserted k(Ast.lift(length inserted+k)0 t)=Ast.lift k 0 t.
Proof. intro checked;pose proof(cancel_lift t inserted(length inserted+k)0 k checked ltac:(lia)ltac:(lia))as same.
 replace(length inserted+k-length inserted)with k in same by lia;exact same. Qed.
Fixpoint instantiate_many t{struct t}:forall rho inserted k,
 (forall index,canonical(rho index)=true)->
 Ast.subst inserted k(instantiate rho(length inserted+k)t)=instantiate(extend_values inserted rho)k t.
Proof.
 destruct t as[i|v|ev args|u|a kind ty|na ty body|na ty body|na value ty body|fn args|c u|ind u|ind idx u|ci p discr brs|p value|defs idx|defs idx|i|fl|str|u arr default ty|ind value];
 intros rho inserted k checked;cbn[instantiate Ast.subst];try reflexivity.
 - destruct(Nat.leb(length inserted+k)i)eqn:outside.
   + apply Nat.leb_le in outside;assert(Nat.leb k i=true)as after by(apply Nat.leb_le;lia);rewrite after.
     rewrite(extend_values_tail inserted rho(i-k)ltac:(lia)).
     replace(i-k-length inserted)with(i-(length inserted+k))by lia.
     apply subst_lift_many;apply checked.
   + apply Nat.leb_gt in outside;destruct(Nat.leb k i)eqn:inside.
     * cbn[Ast.subst];rewrite inside;apply Nat.leb_le in inside.
       destruct(nth_error inserted(i-k))as[selected|]eqn:picked.
       -- now rewrite(extend_values_nth _ _ _ _ picked).
       -- apply nth_error_None in picked;lia.
     * cbn[Ast.subst];now rewrite inside.
 - rewrite(map_compose_checked(fun _=>true)_ _ _(fun x _=>instantiate_many x rho inserted k checked)args(forallb_true args));reflexivity.
 - now rewrite(instantiate_many a rho inserted k checked)(instantiate_many ty rho inserted k checked).
 - replace(S(length inserted+k))with(length inserted+S k)by lia.
   now rewrite(instantiate_many ty rho inserted k checked)(instantiate_many body rho inserted(S k)checked).
 - replace(S(length inserted+k))with(length inserted+S k)by lia.
   now rewrite(instantiate_many ty rho inserted k checked)(instantiate_many body rho inserted(S k)checked).
 - replace(S(length inserted+k))with(length inserted+S k)by lia.
   now rewrite(instantiate_many value rho inserted k checked)(instantiate_many ty rho inserted k checked)(instantiate_many body rho inserted(S k)checked).
 - rewrite TemplateClosureSubstitution.subst_mkApps(instantiate_many fn rho inserted k checked).
   now rewrite(map_compose_checked(fun _=>true)_ _ _(fun x _=>instantiate_many x rho inserted k checked)args(forallb_true args)).
 - replace(length(pcontext p)+(length inserted+k))with(length inserted+(length(pcontext p)+k))by lia.
   rewrite(predicate_compose_checked(fun _=>true)(fun _=>true)_ _ _ _ _ _
    (fun x _=>instantiate_many x rho inserted k checked)
    (fun x _=>instantiate_many x rho inserted(length(pcontext p)+k)checked)p(predicate_true p)).
   rewrite(instantiate_many discr rho inserted k checked).
   rewrite(map_compose_checked(fun b=>test_branch(fun _=>true)b)_ _ _
    (branch_compose_checked(fun _ _=>true)
     (fun n=>Ast.subst inserted(n+k))
     (fun n=>instantiate rho(n+(length inserted+k)))
     (fun n=>instantiate(extend_values inserted rho)(n+k))
     (fun n x _=>ltac:(change(Ast.subst inserted(n+k)(instantiate rho(n+(length inserted+k))x)=instantiate(extend_values inserted rho)(n+k)x);replace(n+(length inserted+k))with(length inserted+(n+k))by lia;apply instantiate_many;exact checked)))brs
    ltac:(change(forallb(fun _=>true)brs=true);apply forallb_true));reflexivity.
 - now rewrite(instantiate_many value rho inserted k checked).
 - rewrite map_length;replace(length defs+(length inserted+k))with(length inserted+(length defs+k))by lia.
   rewrite(map_compose_checked(test_def(fun _=>true)(fun _=>true))_ _ _
    (def_compose_checked(fun _=>true)(fun _=>true)
     (Ast.subst inserted k)(Ast.subst inserted(length defs+k))
     (instantiate rho(length inserted+k))(instantiate rho(length inserted+(length defs+k)))
     (instantiate(extend_values inserted rho)k)(instantiate(extend_values inserted rho)(length defs+k))
     (fun x _=>instantiate_many x rho inserted k checked)
     (fun x _=>instantiate_many x rho inserted(length defs+k)checked))defs
    ltac:(change(forallb(fun _=>true)defs=true);apply forallb_true));reflexivity.
 - rewrite map_length;replace(length defs+(length inserted+k))with(length inserted+(length defs+k))by lia.
   rewrite(map_compose_checked(test_def(fun _=>true)(fun _=>true))_ _ _
    (def_compose_checked(fun _=>true)(fun _=>true)
     (Ast.subst inserted k)(Ast.subst inserted(length defs+k))
     (instantiate rho(length inserted+k))(instantiate rho(length inserted+(length defs+k)))
     (instantiate(extend_values inserted rho)k)(instantiate(extend_values inserted rho)(length defs+k))
     (fun x _=>instantiate_many x rho inserted k checked)
     (fun x _=>instantiate_many x rho inserted(length defs+k)checked))defs
    ltac:(change(forallb(fun _=>true)defs=true);apply forallb_true));reflexivity.
 - rewrite(map_compose_checked(fun _=>true)_ _ _(fun x _=>instantiate_many x rho inserted k checked)arr(forallb_true arr)).
   now rewrite(instantiate_many default rho inserted k checked)(instantiate_many ty rho inserted k checked).
Defined.

Import TemplateEnvironmentClosure.
Fixpoint capture_many(inserted:list closure)(environment:environment):TemplateEnvironmentClosure.environment:=
 match inserted with []=>environment|value::tail=>captured value(capture_many tail environment)end.
Lemma values_capture_many inserted environment index:
 values(capture_many inserted environment)index=extend_values(map readback inserted)(values environment)index.
Proof. revert index;induction inserted as[|value tail IH];intros[|index];cbn[capture_many values extend_values map];try reflexivity;apply IH. Qed.
Lemma capture_many_exact body inserted environment:
 readback(code body(capture_many inserted environment))=
 Ast.subst(map readback inserted)0(instantiate(values environment)(length inserted)body).
Proof.
 cbn[readback];transitivity(instantiate(extend_values(map readback inserted)(values environment))0 body).
 - apply TemplateClosureRelocation.instantiate_ext;intro index;apply values_capture_many.
 - pose proof(instantiate_many body(values environment)(map readback inserted)0(canonical_values environment))as same.
   rewrite map_length Nat.add_0_r in same;exact(eq_sym same).
Qed.
Lemma relative_zero rho index:instantiate rho 0(tRel index)=rho index.
Proof. cbn[instantiate];now rewrite Nat.sub_0_r syntax_zero_lift. Qed.
Lemma values_sequence inserted environment:
 map(values(capture_many inserted environment))(seq 0(length inserted))=map readback inserted.
Proof.
 induction inserted as[|value tail IH];[reflexivity|].
 cbn[length seq map capture_many values extend];f_equal.
 rewrite <-seq_shift;rewrite map_map;change(map(values(capture_many tail environment))(seq 0(length tail))=map readback tail);exact IH.
Qed.
Definition application(head:closure)(fields:list closure):closure:=match fields with
 |[]=>head
 |_=>code(tApp(tRel 0)(map tRel(seq 1(length fields))))(captured head(capture_many fields(identity 0)))end.
Lemma application_exact head fields:
 readback(application head fields)=Ast.mkApps(readback head)(map readback fields).
Proof.
 destruct fields as[|value tail];[now rewrite AstUtils.mkApps_nil|].
 unfold application;cbn[readback instantiate];rewrite Nat.sub_0_r syntax_zero_lift.
 f_equal;rewrite map_map.
 transitivity(map(values(captured head(capture_many(value::tail)(identity 0))))(seq 1(length(value::tail)))).
 - apply map_ext;intro index;apply relative_zero.
 - rewrite <-seq_shift;rewrite map_map;change(map(values(capture_many(value::tail)(identity 0)))(seq 0(length(value::tail)))=map readback(value::tail));apply values_sequence.
Qed.
End TemplateEnvironmentFusion.
