(* Distributed under the terms of the MIT license. *)
(** Exact per-node certificates permit native sharing of canonicality checks;
    checking a shared syntax DAG need not expand its repeated occurrences. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Import Ast TemplateSyntaxSharing.
From MetaRocq.SafeChecker Require Import TemplateClosureEnvironment.
From Stdlib Require Import List.
Import ListNotations TemplateClosureEnvironment.
Module TemplateClosureCanonicalCache.
Definition share t(compute:unit->{b:bool|b=canonical t}):=compute tt.
Fixpoint all_checked {A}(test:A->bool)(check:forall x,{b:bool|b=test x})xs:
 {b:bool|b=forallb test xs}.
Proof. destruct xs as[|x xs];[exact(syntax_pure true)|].
 exact(syntax_two andb(check x)(all_checked A test check xs)). Defined.
Definition option_checked {A}(test:A->bool)(check:forall x,{b:bool|b=test x})(value:option A):
 {b:bool|b=option_default test value true}.
Proof. destruct value as[value|];[exact(check value)|exact(syntax_pure true)]. Defined.
Definition predicate_checked(check:forall t,{b:bool|b=canonical t})p:
 {b:bool|b=test_predicate(fun _=>true)canonical canonical p}:=
 syntax_three(fun params body inv=>true&&params&&body&&inv)
 (all_checked canonical check(pparams p))(check(preturn p))
 (option_checked(forallb canonical)(all_checked canonical check)(pinvert p)).
Definition def_checked(check:forall t,{b:bool|b=canonical t})d:
 {b:bool|b=test_def canonical canonical d}:=
 syntax_two andb(check(dtype d))(check(dbody d)).
Definition branch_checked(check:forall t,{b:bool|b=canonical t})b:
 {v:bool|v=test_branch canonical b}:=check(bbody b).
Fixpoint witness t {struct t}:{b:bool|b=canonical t}.
Proof.
 refine(share t(fun cache_unit=>_)).
 destruct t as[i|v|ev args|u|a kind ty|na ty body|na ty body|na value ty body|fn args|c u|ind u|ind idx u|ci p discr brs|p value|defs idx|defs idx|i|fl|str|u arr default ty|ind value];
 try exact(syntax_pure true).
 - exact(all_checked canonical witness args).
 - exact(syntax_two andb(witness a)(witness ty)).
 - exact(syntax_two andb(witness ty)(witness body)).
 - exact(syntax_two andb(witness ty)(witness body)).
 - exact(syntax_three(fun x y z=>x&&y&&z)(witness value)(witness ty)(witness body)).
 - exact(syntax_two(fun f a=>negb(Ast.isApp fn)&&match args with []=>false|_=>true end&&f&&a)
     (witness fn)(all_checked canonical witness args)).
 - exact(syntax_three(fun p d b=>p&&d&&b)(predicate_checked witness p)(witness discr)
     (all_checked(test_branch canonical)(branch_checked witness)brs)).
 - exact(witness value).
 - exact(all_checked(test_def canonical canonical)(def_checked witness)defs).
 - exact(all_checked(test_def canonical canonical)(def_checked witness)defs).
 - exact(syntax_three(fun a d t=>a&&d&&t)(all_checked canonical witness arr)(witness default)(witness ty)).
Defined.
Definition check t:=proj1_sig(witness t).
Lemma check_exact t:check t=canonical t.
Proof. exact(proj2_sig(witness t)). Qed.
End TemplateClosureCanonicalCache.
