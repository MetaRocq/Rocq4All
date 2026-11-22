(* Distributed under the terms of the MIT license. *)
(** Persistent closure heads and argument continuations.  Flat frames describe
    Template's [mkApps]; exact frames retain reference application boundaries.
    Unsupported operations and exhausted work decline the optimization. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Import Ast AstUtils TemplateSyntaxSharing.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts
 TemplateClosureSubstitution TemplateClosureEnvironment TemplateClosureCanonicalCache TemplateEnvironmentClosure.
From Stdlib Require Import List.
Import ListNotations.
Module TemplateEnvironmentMachine.
Import TemplateEnvironmentClosure TemplateClosureEnvironment.
Inductive frame := arguments (flatten:bool)(values:list closure)
 |projection_frame (info:projection).
Inductive configuration :=
| seeking (focus:closure)(pending:list frame)
| ready (head:closure)(prefix:list closure)(pending:list frame).
Record process := { head:closure; spine:list closure }.
Definition frame_readback(f:frame)t :=
 match f with arguments true args=>Ast.mkApps t(map readback args)
 |arguments false args=>tApp t(map readback args)
 |projection_frame info=>tProj info t end.
Fixpoint stack_readback frames t:=
 match frames with []=>t|f::frames=>stack_readback frames(frame_readback f t)end.
Definition process_readback p:=Ast.mkApps(readback p.(head))(map readback p.(spine)).
Definition configuration_readback c:=match c with
 |seeking focus frames=>stack_readback frames(readback focus)
 |ready focus prefix frames=>stack_readback frames(Ast.mkApps(readback focus)(map readback prefix))end.

(** A flat frame outside an application is syntax normalization, not a
    reduction.  Compact these before taking a reference reduction step. *)
Fixpoint normalize_frames frames:=
 match frames with
 |[]=>[]
 |projection_frame info::frames=>
   match normalize_frames frames with
   |arguments true []::rest=>projection_frame info::rest
   |arguments true(arg::args)::rest=>projection_frame info::arguments false(arg::args)::rest
   |rest=>projection_frame info::rest end
 |arguments flatten args::frames=>
   match normalize_frames frames with
   |arguments true more::rest=>arguments flatten(args++more)::rest
   |rest=>arguments flatten args::rest
   end
 end.
Lemma merge_frame_exact flatten args more t:
 frame_readback(arguments flatten(args++more))t=
 Ast.mkApps(frame_readback(arguments flatten args)t)(map readback more).
Proof.
 unfold frame_readback;rewrite map_app;destruct flatten.
 - symmetry;apply TemplateClosureSubstitution.mkApps_assoc.
 - destruct more as[|x xs];cbn[map Ast.mkApps];[now rewrite app_nil_r|reflexivity].
Qed.
Lemma normalize_frames_exact frames t:
 stack_readback(normalize_frames frames)t=stack_readback frames t.
Proof.
 induction frames as[|[flatten args|info]frames IH]in t|-*;[reflexivity| |].
 - cbn[normalize_frames stack_readback].
   destruct(normalize_frames frames)as[|[next args2|info]rest]eqn:tail;[apply IH| |apply IH].
   destruct next;cbn[stack_readback].
   + rewrite merge_frame_exact. specialize(IH(frame_readback(arguments flatten args)t));exact IH.
   + specialize(IH(frame_readback(arguments flatten args)t));exact IH.
 - cbn[normalize_frames].
   destruct(normalize_frames frames)as[|[next args2|info2]rest]eqn:tail;
     cbn[stack_readback frame_readback]in *;try apply IH.
   destruct next;[destruct args2;cbn[stack_readback frame_readback map Ast.mkApps]in *|];
     specialize(IH(tProj info t));exact IH.
Qed.
Definition normalize c:=match c with
 |seeking focus frames=>seeking focus(normalize_frames frames)
 |ready focus prefix frames=>ready focus prefix(normalize_frames frames)end.
Lemma normalize_exact c:configuration_readback(normalize c)=configuration_readback c.
Proof. destruct c;cbn[normalize configuration_readback];apply normalize_frames_exact. Qed.

Section Machine.
Context(declarations:Ast.Env.global_declarations)(universes:template_universe_comparison)
 (context:Ast.Env.context)(stop:kername->Instance.t->bool).

(** A terminal *head*, not a term-valued WHNF. *)
Definition terminal_head c:=
 match c with
 |variable index=>match nth_error context index with
   |Some d=>match d.(TemplateBasicAst.decl_body)with None=>true|_=>false end|_=>false end
 |code(tConst key _) _=>match template_lookup declarations key with
   |Some(Ast.Env.ConstantDecl d)=>match d.(Ast.Env.cst_body)with None=>true|_=>false end|_=>false end
 |code(tRel _) _|code(tCast _ _ _) _|code(tLetIn _ _ _ _) _
 |code(tApp _ _) _|code(tCase _ _ _ _) _|code(tProj _ _) _|code(tNat _ _) _=>false
 |code _ _=>true
 |relocated _ _ _=>false
 end.
Definition inert_head c:=
 match c with
 |code(tLambda _ _ _) _|code(tFix _ _) _|code(tCoFix _ _) _=>false
 |code(tConst key _) _=>negb(template_quot_registered universes key)&&terminal_head c
 |_=>terminal_head c
 end.
Definition terminal_process h(args:list closure):=terminal_head h&&match args with []=>true|_=>inert_head h end.
Definition entering body environment pending:=seeking(make body environment)pending.

(** Separate exact syntax rearrangements from reference contractions. *)
Definition administrative c:option configuration:=
 match c with
 |seeking(code(tRel index)environment)frames=>Some(seeking(lookup index environment)frames)
 |seeking(code(tProj info value)environment)frames=>
   Some(entering value environment(projection_frame info::frames))
 |seeking(code(tApp function args)environment)frames=>
   Some(entering function environment(arguments true(map(fun t=>make t environment)args)::frames))
 |seeking focus(arguments true []::frames)=>Some(seeking focus frames)
 |seeking focus(arguments true args::frames)=>
   match focus with code _ _|variable _=>Some(seeking focus(arguments false args::frames))|_=>None end
 |ready focus prefix(arguments true args::frames)=>Some(ready focus(prefix++args)frames)
 |_=>None end.
Definition raw_top frames:=match frames with arguments true _::_=>false|_=>true end.
Definition beta_step focus prefix frames:option configuration:=
 match focus,prefix with
 |code(tLambda _ _ body)environment,argument::rest=>
   Some(entering body(bind argument environment)(arguments true rest::frames))
 |_,_=>None end.
Definition lambda_zero focus(prefix:list closure):=match focus,prefix with code(tLambda _ _ _)_,[]=>true|_,_=>false end.
Definition apply_frame focus prefix args frames:option configuration:=
 if terminal_process focus prefix then
   if lambda_zero focus prefix then Some(ready focus args frames)
   else if inert_head focus then Some(ready focus(prefix++args)frames)else None
 else None.
(** Constructor projection selects an existing closure; siblings remain suspended. *)
Definition project_frame info focus prefix frames:option configuration:=
 match focus with
 |code(tConstruct family ordinal instance)environment=>
   if eqb family info.(proj_ind) then
    match nth_error prefix(info.(proj_npars)+info.(proj_arg))with
    |Some value=>Some(seeking value frames)|None=>None end
   else None
 |_=>None end.
Definition inspect focus:option(option closure):=
 match focus with
   |code(tCast value _ _)environment=>Some(Some(make value environment))
   |code(tLetIn _ value _ body)environment=>
     Some(Some(make body(bind(make value environment)environment)))
   |variable index=>match nth_error context index with
     |Some d=>match d.(TemplateBasicAst.decl_body)with
       |Some body=>if TemplateClosureCanonicalCache.check body then Some(Some(relocate(S index)0(fresh body)))else None
       |None=>Some None end
     |None=>None end
   |code(tConst key instance)environment=>if stop key instance then None else
     match template_lookup declarations key with
     |Some(Ast.Env.ConstantDecl d)=>match d.(Ast.Env.cst_body)with
       |Some body=>let value:=shared_instance instance body in
         if TemplateClosureCanonicalCache.check value then Some(Some(fresh value))else None
       |None=>Some None end
     |_=>None end
   |code(tNat family value)environment=>let value:=Ast.native_nat_constructor family value in
     if TemplateClosureCanonicalCache.check value then Some(Some(fresh value))else None
   |_=>if terminal_head focus then Some None else None
 end.
Definition contract c:option configuration:=
 match c with
 |seeking focus frames=>if raw_top frames then
   match inspect focus with Some(Some next)=>Some(seeking next frames)|Some None=>Some(ready focus[]frames)|None=>None end
   else None
 |ready focus prefix frames=>if raw_top frames then
   match beta_step focus prefix frames with
   |Some next=>Some next
   |None=>match frames with
     |arguments false args::frames=>apply_frame focus prefix args frames
     |projection_frame info::frames=>project_frame info focus prefix frames
     |_=>None end end
   else None
 end.
Definition reduce c:=match administrative c with Some next=>Some next|None=>contract c end.
Definition step c:=reduce(normalize c).
Definition result c:=match c with
 |ready focus prefix []=>if terminal_process focus prefix then Some{|head:=focus;spine:=prefix|}else None
 |_=>None end.
Fixpoint run(work:nat)(c:configuration):option process:=
 match result c with
 |Some value=>Some value
 |None=>match work with 0=>None|S work=>match step c with Some next=>run work next|None=>None end end
 end.
Definition evaluate work c:=run work(seeking c []).
End Machine.
End TemplateEnvironmentMachine.
