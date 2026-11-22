(* Distributed under the terms of the MIT license. *)
(** Local reference rules are parameterized by the certified backend body.
    They therefore apply to the production untyped worker, including its
    original selected proposal executor. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Template Require Import Ast AstUtils TemplateSyntaxSharing.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateClosureSubstitution TemplateClosureCanonicalCache TemplateClosureEnvironment
 TemplateEnvironmentClosure TemplateEnvironmentMachine.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import List ssreflect.
Import ListNotations.
Module TemplateEnvironmentReference.
Import TemplateEnvironmentClosure TemplateEnvironmentMachine TemplateClosureEnvironment.
Section Reference.
Context(declarations:Ast.Env.global_declarations)(universes:template_universe_comparison)
 (context:Ast.Env.context)
 (reference:forall q,orec template_split_request template_split_response(template_split_response q))
 (reference_whnf:forall t,reference(split_local(request_whnf context t))=
   TemplateSplit.step declarations universes(split_local(request_whnf context t))).
Local Abbreviation query t:=(split_local(request_whnf context t)).
Local Abbreviation whnf t result:=(graph reference(query t)result).
Lemma unfold_whnf t result:
 whnf t result<->orec_returns reference(TemplateSplit.step declarations universes(query t))result.
Proof. rewrite <-reference_whnf;split;[apply orec_graph_returns|apply orec_returns_graph]. Qed.
Lemma tail_call t(result:option term):
 orec_returns reference(o_rec(query t)o_ret)result<->whnf t result.
Proof.
 split;intro execution;[|econstructor;[exact execution|constructor]].
 apply orec_returns_call_inv in execution as[value[first last]].
 apply orec_returns_ret_inv in last;now subst value.
Qed.
Lemma known_call {C}q(value:template_split_response q)
 (next:template_split_response q->orec template_split_request template_split_response C)result:
 graph reference q value->
 (orec_returns reference(o_rec q next)result<->orec_returns reference(next value)result).
Proof.
 intro known;split;intro execution;[|econstructor;eassumption].
 apply orec_returns_call_inv in execution as[answer[first last]].
 pose proof(graph_functional _ _ _ _ first known)as same;now subst answer.
Qed.
Lemma cast_equivalent value kind ty result:
 whnf(tCast value kind ty)result<->whnf value result.
Proof. rewrite unfold_whnf;cbn[TemplateSplit.step TemplatePartial.step TemplatePartial.whnf_step
 template_split_import TemplatePartial.call_whnf];exact(tail_call value result). Qed.
Lemma let_equivalent name value ty body result:
 whnf(tLetIn name value ty body)result<->whnf(Ast.subst[value]0 body)result.
Proof. rewrite unfold_whnf;cbn[TemplateSplit.step TemplatePartial.step TemplatePartial.whnf_step
 template_split_import TemplatePartial.call_whnf];rewrite shared_subst_exact;exact(tail_call(Ast.subst[value]0 body)result). Qed.
Lemma lambda_self name ty body:whnf(tLambda name ty body)(Some(tLambda name ty body)).
Proof. apply unfold_whnf;constructor. Qed.
Lemma beta_equivalent name ty body arg rest result:
 whnf(tApp(tLambda name ty body)(arg::rest))result<->
 whnf(Ast.mkApps(Ast.subst[arg]0 body)rest)result.
Proof.
 rewrite unfold_whnf;cbn[TemplateSplit.step TemplatePartial.step TemplatePartial.whnf_step
 template_split_import TemplatePartial.call_whnf TemplatePartial.action_bind orec_bind].
 rewrite(known_call(query(tLambda name ty body))(Some(tLambda name ty body))_ result(lambda_self _ _ _)).
 cbn[AstUtils.decompose_app TemplatePartial.p_application_step template_split_import TemplatePartial.call_whnf app shared_subst0].
 rewrite shared_subst_exact;exact(tail_call(Ast.mkApps(Ast.subst[arg]0 body)rest)result).
Qed.
Lemma under_application first second args result:
 (forall value,whnf first value<->whnf second value)->
 (whnf(tApp first args)result<->whnf(tApp second args)result).
Proof.
 intro same;rewrite !unfold_whnf.
 change(orec_returns reference(o_rec(query first)(fun answer=>template_split_import
   (TemplatePartial.action_bind(o_ret answer)(fun f'=>let '(head,prefix):=AstUtils.decompose_app f' in
    TemplatePartial.p_application_step declarations universes context head(prefix++args)))))result<->
 orec_returns reference(o_rec(query second)(fun answer=>template_split_import
   (TemplatePartial.action_bind(o_ret answer)(fun f'=>let '(head,prefix):=AstUtils.decompose_app f' in
    TemplatePartial.p_application_step declarations universes context head(prefix++args)))))result).
 split;intro execution;apply orec_returns_call_inv in execution as[value[first_run rest]];
 econstructor;[apply(proj1(same value));exact first_run|exact rest|
 apply(proj2(same value));exact first_run|exact rest].
Qed.
Lemma under_projection info first second result:
 (forall value,whnf first value<->whnf second value)->
 (whnf(tProj info first)result<->whnf(tProj info second)result).
Proof.
 intro same;rewrite !unfold_whnf.
 change(orec_returns reference(o_rec(query first)(fun answer=>template_split_import
   (TemplatePartial.action_bind(o_ret answer)(fun value=>TemplatePartial.p_projection_step context info value))))result<->
 orec_returns reference(o_rec(query second)(fun answer=>template_split_import
   (TemplatePartial.action_bind(o_ret answer)(fun value=>TemplatePartial.p_projection_step context info value))))result).
 split;intro execution;apply orec_returns_call_inv in execution as[value[first_run rest]];
 econstructor;[apply(proj1(same value));exact first_run|exact rest|
 apply(proj2(same value));exact first_run|exact rest].
Qed.
Definition inert_term t:=match t with
 |tLambda _ _ _|tFix _ _|tCoFix _ _|tApp _ _=>false
 |tConst key _=>negb(template_quot_registered universes key)
 |_=>true end.
Lemma inert_nonapp t:inert_term t=true->Ast.isApp t=false.
Proof. destruct t;cbn[inert_term Ast.isApp];congruence. Qed.
Lemma inert_application t args:inert_term t=true->
 TemplatePartial.p_application_step declarations universes context t args=o_ret(Some(Ast.mkApps t args)).
Proof.
 destruct t;cbn[inert_term TemplatePartial.p_application_step];try(intros;reflexivity);try discriminate.
 intro checked;apply negb_true_iff in checked;now rewrite checked.
Qed.

Lemma terminal_head_self c:
 terminal_head declarations context c=true->whnf(readback c)(Some(readback c)).
Proof.
 destruct c as[body environment|index|amount cutoff value];cbn[terminal_head];try discriminate.
 - destruct body;cbn[terminal_head readback instantiate];try discriminate;
   try(intros;apply unfold_whnf;constructor).
   match goal with |-context[template_lookup declarations ?key]=>
     destruct(template_lookup declarations key)as[[d|d]|]eqn:found end;try discriminate.
   destruct d.(Ast.Env.cst_body)eqn:defined;try discriminate.
   intro checked;apply unfold_whnf.
   cbn[TemplateSplit.step TemplatePartial.step TemplatePartial.whnf_step];rewrite found.
   cbn[TemplatePartial.lift_option TemplatePartial.action_bind orec_bind];rewrite defined;cbn[template_split_import];constructor.
 - destruct(nth_error context index)as[d|]eqn:found;try discriminate.
   destruct d.(TemplateBasicAst.decl_body)eqn:defined;try discriminate.
   intro checked;cbn[readback];apply unfold_whnf.
   cbn[TemplateSplit.step TemplatePartial.step TemplatePartial.whnf_step];rewrite found defined;constructor.
Qed.
Lemma inert_head_exact c:
 inert_head declarations universes context c=true->
 terminal_head declarations context c=true/\inert_term(readback c)=true.
Proof.
 destruct c as[body environment|index|amount cutoff value];cbn[inert_head];try discriminate.
 - destruct body;cbn[inert_head terminal_head readback instantiate inert_term];try discriminate;
   try(intro checked;split;[exact checked|reflexivity]).
   intro checked;apply andb_true_iff in checked as[first second];split;assumption.
 - intro checked;split;[exact checked|reflexivity].
Qed.
Lemma application_self t args:
 whnf t(Some t)->inert_term t=true->whnf(Ast.mkApps t args)(Some(Ast.mkApps t args)).
Proof.
 intros known inert;destruct args as[|arg rest];[exact known|].
 pose proof(inert_nonapp t inert)as shape.
 assert(Ast.mkApps t(arg::rest)=tApp t(arg::rest))as spelling by(destruct t;try discriminate;reflexivity).
 rewrite spelling;rewrite unfold_whnf.
 cbn[TemplateSplit.step TemplatePartial.step TemplatePartial.whnf_step template_split_import TemplatePartial.call_whnf
  TemplatePartial.action_bind orec_bind].
 rewrite(known_call(query t)(Some t)_ _ known).
 cbn[AstUtils.decompose_app].
 destruct t;try discriminate shape;cbn[AstUtils.decompose_app]in *;
 rewrite(inert_application _ _ inert);constructor.
Qed.
Lemma terminal_process_self c args:
 terminal_process declarations universes context c args=true->
 whnf(Ast.mkApps(readback c)(map readback args))(Some(Ast.mkApps(readback c)(map readback args))).
Proof.
 unfold terminal_process;rewrite andb_true_iff;intros[terminal tail].
 destruct args as[|arg rest];[apply terminal_head_self;exact terminal|].
 apply application_self;[apply terminal_head_self;exact terminal|].
 exact(proj2(inert_head_exact c tail)).
Qed.

Lemma application_replay f h prefix args(result:option term):
 whnf f(Some(Ast.mkApps h prefix))->Ast.isApp h=false->
 (whnf(tApp f args)result<->orec_returns reference(template_split_import
   (TemplatePartial.p_application_step declarations universes context h(prefix++args)))result).
Proof.
 intros first shape;rewrite unfold_whnf.
 cbn[TemplateSplit.step TemplatePartial.step TemplatePartial.whnf_step
  template_split_import TemplatePartial.call_whnf TemplatePartial.action_bind orec_bind].
 rewrite(known_call(query f)(Some(Ast.mkApps h prefix))_ result first).
 assert(negb(Ast.isApp h)=true)as plain by now rewrite shape.
 cbn[TemplatePartial.action_bind].
 now rewrite(AstUtils.decompose_app_mkApps h prefix plain).
Qed.
Lemma fixpoint_self definitions index:
 whnf(tFix definitions index)(Some(tFix definitions index)).
Proof. rewrite unfold_whnf;cbn[TemplateSplit.step TemplatePartial.step TemplatePartial.whnf_step template_split_import];constructor. Qed.
Lemma fixpoint_application definitions index arguments recursive body argument value family ordinal instance fields:
 template_unfold false definitions index=Some(recursive,body)->
 nth_error arguments recursive=Some argument->
 template_fix_relevance definitions index=Some Relevant->
 whnf argument(Some value)->
 AstUtils.decompose_app value=(tConstruct family ordinal instance,fields)->
 forall result,
 whnf(Ast.mkApps(tFix definitions index)arguments)result<->
 whnf(Ast.mkApps body(firstn recursive arguments++value::skipn(S recursive)arguments))result.
Proof.
 intros unfolded selected relevant reduced constructor_view result.
 assert(arguments<>[])as nonempty by(intro empty;subst arguments;destruct recursive;discriminate selected).
 assert(Ast.mkApps(tFix definitions index)arguments=tApp(tFix definitions index)arguments)as spelling by(destruct arguments;[contradiction|reflexivity]).
 rewrite spelling.
 rewrite(application_replay _ _ [] _ result(fixpoint_self definitions index)eq_refl).
 cbn[List.app];unfold TemplatePartial.p_application_step;rewrite unfolded.
 cbn[TemplatePartial.action_bind TemplatePartial.lift_option orec_bind];rewrite selected relevant.
 cbn[TemplatePartial.action_bind template_split_import TemplatePartial.call_whnf orec_bind].
 rewrite(known_call(query argument)(Some value)_ _ reduced).
 cbn;rewrite constructor_view.
 apply(tail_call(Ast.mkApps body(firstn recursive arguments++value::skipn(S recursive)arguments))result).
Qed.

Lemma same_answer t u answer:
 whnf t(Some answer)->whnf u(Some answer)->forall(result:option term),whnf t result<->whnf u result.
Proof.
 intros first second result;split;intro execution.
 - pose proof(graph_functional _ _ _ _ execution first)as same;subst result;exact second.
 - pose proof(graph_functional _ _ _ _ execution second)as same;subst result;exact first.
Qed.
Lemma inert_context c prefix args(result:option term):
 inert_head declarations universes context c=true->
 (whnf(tApp(Ast.mkApps(readback c)(map readback prefix))(map readback args))result<->
 whnf(Ast.mkApps(readback c)(map readback(prefix++args)))result).
Proof.
 intro inert;destruct(inert_head_exact c inert)as[terminal ordinary].
 rewrite map_app;eapply same_answer.
 - apply(proj2(application_replay _ (readback c)(map readback prefix)(map readback args)_
     (application_self _ _ (terminal_head_self c terminal)ordinary)(inert_nonapp _ ordinary))).
   rewrite(inert_application _ _ ordinary);constructor.
 - apply application_self;[apply terminal_head_self;exact terminal|exact ordinary].
Qed.
Lemma lambda_application name ty body args(result:option term):
 whnf(tApp(tLambda name ty body)args)result<->whnf(Ast.mkApps(tLambda name ty body)args)result.
Proof.
 destruct args as[|arg args];[|reflexivity].
 eapply same_answer;[|apply lambda_self].
 apply(proj2(application_replay _ (tLambda name ty body)[] [] _ (lambda_self _ _ _)eq_refl));constructor.
Qed.
Lemma variable_equivalent index d body(result:option term):
 nth_error context index=Some d->d.(TemplateBasicAst.decl_body)=Some body->
 (whnf(tRel index)result<->whnf(Ast.lift(S index)0 body)result).
Proof.
 intros found defined;rewrite unfold_whnf.
 cbn[TemplateSplit.step TemplatePartial.step TemplatePartial.whnf_step];rewrite found defined.
 cbn[template_split_import TemplatePartial.call_whnf];rewrite shared_lift_exact.
 exact(tail_call(Ast.lift(S index)0 body)result).
Qed.
Lemma constant_equivalent key instance d body(result:option term):
 template_lookup declarations key=Some(Ast.Env.ConstantDecl d)->d.(Ast.Env.cst_body)=Some body->
 (whnf(tConst key instance)result<->whnf(shared_instance instance body)result).
Proof.
 intros found defined;rewrite unfold_whnf.
 cbn[TemplateSplit.step TemplatePartial.step TemplatePartial.whnf_step];rewrite found.
 cbn[TemplatePartial.lift_option TemplatePartial.action_bind orec_bind];rewrite defined.
 cbn[template_split_import TemplatePartial.call_whnf];exact(tail_call(shared_instance instance body)result).
Qed.
Lemma natural_equivalent family value(result:option term):
 whnf(tNat family value)result<->whnf(Ast.native_nat_constructor family value)result.
Proof.
 rewrite unfold_whnf;cbn[TemplateSplit.step TemplatePartial.step TemplatePartial.whnf_step
 template_split_import TemplatePartial.call_whnf];exact(tail_call(Ast.native_nat_constructor family value)result).
Qed.
Inductive raw_frames:list frame->Prop:=
 |raw_nil:raw_frames[]
 |raw_cons args frames:raw_frames frames->raw_frames(arguments false args::frames)
 |raw_projection info frames:raw_frames frames->raw_frames(projection_frame info::frames).
Definition raw_tail frames:=match frames with []=>True|_::tail=>raw_frames tail end.
Lemma normalize_tail frames:raw_tail(normalize_frames frames).
Proof.
 induction frames as[|[flatten args|info]frames IH];[exact I| |].
 - cbn[normalize_frames].
   destruct(normalize_frames frames)as[|[next more|info2]tail];cbn[raw_tail]in *;[constructor| |constructor;exact IH].
   destruct next;[exact IH|constructor;exact IH].
 - cbn[normalize_frames].
   destruct(normalize_frames frames)as[|[next more|info2]tail];cbn[raw_tail]in *;[constructor| |constructor;exact IH].
   destruct next;[destruct more;[exact IH|constructor;exact IH]|constructor;exact IH].
Qed.
Lemma raw_context frames:raw_frames frames->forall first second,
 (forall result,whnf first result<->whnf second result)->
 forall result,whnf(stack_readback frames first)result<->whnf(stack_readback frames second)result.
Proof.
 intro raw;induction raw;intros first second same result.
 - apply same.
 - cbn[stack_readback frame_readback];apply IHraw;intro value;apply under_application;exact same.
 - cbn[stack_readback frame_readback];apply IHraw;intro value;apply under_projection;exact same.
Qed.

Lemma readback_make_map environment terms:
 map readback(map(fun t=>make t environment)terms)=map(instantiate(values environment)0)terms.
Proof. rewrite map_map;apply map_ext;intro t;apply make_exact. Qed.
Lemma administrative_exact c next:administrative c=Some next->
 configuration_readback next=configuration_readback c.
Proof.
 destruct c as[focus frames|focus prefix frames].
 - destruct focus as[body environment|index|amount cutoff value].
   + destruct body;cbn[administrative];
     try(intro found;injection found as <-;
       cbn[configuration_readback entering stack_readback frame_readback];
       rewrite ?make_exact ?lookup_exact ?readback_make_map;
       cbn[readback instantiate];rewrite ?Nat.sub_0_r ?syntax_zero_lift;reflexivity).
     all:destruct frames as[|[flatten pending_arguments|info]frames];try discriminate.
     all:destruct flatten;try discriminate.
     all:destruct pending_arguments as[|argument pending_arguments];intro found;injection found as <-;
       cbn[configuration_readback stack_readback frame_readback];
       try(now rewrite AstUtils.mkApps_nil);reflexivity.
   + destruct frames as[|[flatten pending_arguments|info]frames];try discriminate.
     destruct flatten;[|discriminate];destruct pending_arguments as[|argument pending_arguments];
       intro found;injection found as <-;cbn[configuration_readback stack_readback frame_readback];
       try(now rewrite AstUtils.mkApps_nil);reflexivity.
   + destruct frames as[|[flatten pending_arguments|info]frames];try discriminate.
     destruct flatten;[|discriminate];destruct pending_arguments;[|discriminate].
     intro found;injection found as <-;cbn[configuration_readback stack_readback frame_readback];now rewrite AstUtils.mkApps_nil.
 - destruct frames as[|[flatten pending_arguments|info]frames];try discriminate.
   destruct flatten;[|discriminate];intro found;injection found as <-.
   cbn[configuration_readback stack_readback frame_readback].
   now rewrite map_app TemplateClosureSubstitution.mkApps_assoc.
Qed.

Lemma frames_raw frames:raw_tail frames->raw_top frames=true->raw_frames frames.
Proof.
 destruct frames as[|[flatten args|info]frames];[intros;constructor| |].
 - destruct flatten;[discriminate|];cbn[raw_tail];intros raw _;constructor;exact raw.
 - cbn[raw_tail];intros raw _;constructor;exact raw.
Qed.
Lemma beta_step_equivalent focus prefix frames next:
 raw_frames frames->beta_step focus prefix frames=Some next->forall(result:option term),
 whnf(configuration_readback(ready focus prefix frames))result<->whnf(configuration_readback next)result.
Proof.
 intros raw;destruct focus as[body environment|index|amount cutoff value];
  [destruct body as[i|v|ev args|u|a kind ty|na ty body|na ty body|na value ty body|fn args|c u|ind u|ind idx u|ci p discr brs|p value|defs idx|defs idx|i|fl|str|u arr default ty|ind value]| |];destruct prefix as[|argument rest];cbn[beta_step];try discriminate.
 intro found;injection found as <-;intro result.
 cbn[configuration_readback entering stack_readback frame_readback].
 rewrite make_exact.
 pose proof(beta_exact body argument environment)as beta;cbn[readback]in beta.
 rewrite beta;cbn[readback instantiate map].
 apply(raw_context frames raw);intro answer;apply beta_equivalent.
Qed.
Lemma lambda_zero_exact focus prefix:lambda_zero focus prefix=true->
 prefix=[]/\exists name domain body,readback focus=tLambda name domain body.
Proof.
 destruct focus as[body environment|index|amount cutoff value];[destruct body| |];
 destruct prefix;cbn[lambda_zero];try discriminate;intro accepted;
 split;[reflexivity|];cbn[readback instantiate];repeat eexists.
Qed.
Lemma apply_frame_equivalent focus prefix args frames next:
 raw_frames frames->apply_frame declarations universes context focus prefix args frames=Some next->
 forall(result:option term),
 whnf(configuration_readback(ready focus prefix(arguments false args::frames)))result<->
 whnf(configuration_readback next)result.
Proof.
 intro raw;unfold apply_frame;destruct(terminal_process declarations universes context focus prefix);[|discriminate].
 destruct(lambda_zero focus prefix)eqn:lambda.
 - intro found;injection found as <-;intro result.
   destruct(lambda_zero_exact _ _ lambda)as[-> [name[domain[body shape]]]].
   cbn[configuration_readback stack_readback frame_readback];rewrite AstUtils.mkApps_nil.
   apply(raw_context frames raw);intro answer;rewrite shape;apply lambda_application.
 - destruct(inert_head declarations universes context focus)eqn:inert;[|discriminate].
   intro found;injection found as <-;intro result.
   cbn[configuration_readback stack_readback frame_readback].
   apply(raw_context frames raw);intro answer;now apply inert_context.
Qed.

Lemma projection_constructor_equivalent info family ordinal instance fields field:
 eqb family info.(proj_ind)=true->
 nth_error fields(info.(proj_npars)+info.(proj_arg))=Some field->
 forall(result:option term),
 whnf(tProj info(Ast.mkApps(tConstruct family ordinal instance)fields))result<->whnf field result.
Proof.
 intros same chosen result;rewrite unfold_whnf.
 cbn[TemplateSplit.step TemplatePartial.step TemplatePartial.whnf_step template_split_import
   TemplatePartial.call_whnf TemplatePartial.action_bind orec_bind].
 assert(whnf(Ast.mkApps(tConstruct family ordinal instance)fields)
   (Some(Ast.mkApps(tConstruct family ordinal instance)fields)))as known.
 { apply application_self;[apply unfold_whnf;constructor|reflexivity]. }
 rewrite(known_call _ _ _ result known).
 cbn[TemplatePartial.action_bind];unfold TemplatePartial.p_projection_step.
 rewrite(AstUtils.decompose_app_mkApps(tConstruct family ordinal instance)fields eq_refl).
 cbn[TemplatePartial.p_projection_step template_split_import TemplatePartial.lift_option
   TemplatePartial.action_bind orec_bind].
 rewrite same chosen;cbn[template_split_import TemplatePartial.call_whnf].
 apply tail_call.
Qed.
Lemma project_frame_equivalent info focus prefix frames next:
 raw_frames frames->project_frame info focus prefix frames=Some next->
 forall(result:option term),
 whnf(configuration_readback(ready focus prefix(projection_frame info::frames)))result<->
 whnf(configuration_readback next)result.
Proof.
 intro raw;destruct focus as[body environment|index|amount cutoff value];[destruct body| |];
   cbn[project_frame];try discriminate.
 match goal with |-context[eqb ?family info.(proj_ind)]=>
   destruct(eqb family info.(proj_ind))eqn:same end;[|discriminate].
 destruct(nth_error prefix(info.(proj_npars)+info.(proj_arg)))as[field|]eqn:chosen;[|discriminate].
 intro found;injection found as <-;intro result.
 cbn[configuration_readback stack_readback frame_readback readback instantiate].
 apply(raw_context frames raw);intro answer;eapply projection_constructor_equivalent;[exact same|].
 now rewrite nth_error_map chosen.
Qed.

Lemma inspect_equivalent stop focus next:
 inspect declarations context stop focus=Some(Some next)->forall(result:option term),
 whnf(readback focus)result<->whnf(readback next)result.
Proof.
 destruct focus as[body environment|index|amount cutoff value].
 - destruct body as[i|v|ev args|u|a kind ty|na ty body|na ty body|na value ty body|fn args|c u|ind u|ind idx u|ci p discr brs|p value|defs idx|defs idx|i|fl|str|u arr default ty|ind value];cbn[inspect terminal_head];try discriminate.
   + intro found;injection found as <-;intro result;rewrite make_exact.
     cbn[readback instantiate];apply cast_equivalent.
   + intro found;injection found as <-;intro result;rewrite make_exact.
     pose proof(beta_exact body(make value environment)environment)as beta;cbn[readback]in beta.
     rewrite beta make_exact;cbn[readback instantiate];apply let_equivalent.
   + destruct(stop c u);[discriminate|].
     destruct(template_lookup declarations c)as[[d|d]|]eqn:found;try discriminate.
     destruct d.(Ast.Env.cst_body)as[value|]eqn:defined;[|discriminate].
     destruct(TemplateClosureCanonicalCache.check(shared_instance u value))eqn:checked;[|discriminate].
     intro same;injection same as <-;intro result.
     assert(canonical(shared_instance u value)=true)as canon by(now rewrite<-TemplateClosureCanonicalCache.check_exact;exact checked).
     rewrite(fresh_exact _ canon).
     cbn[readback instantiate];now apply(constant_equivalent c u d value result found defined).
   + destruct(TemplateClosureCanonicalCache.check(Ast.native_nat_constructor ind value))eqn:checked;[|discriminate].
     intro same;injection same as <-;intro result.
     assert(canonical(Ast.native_nat_constructor ind value)=true)as canon by(now rewrite<-TemplateClosureCanonicalCache.check_exact;exact checked).
     rewrite(fresh_exact _ canon).
     cbn[readback instantiate];apply natural_equivalent.
 - cbn[inspect];destruct(nth_error context index)as[d|]eqn:found;[|discriminate].
   destruct d.(TemplateBasicAst.decl_body)as[body|]eqn:defined;[|discriminate].
   destruct(TemplateClosureCanonicalCache.check body)eqn:checked;[|discriminate].
   intro same;injection same as <-;intro result.
   assert(canonical body=true)as canon by(now rewrite<-TemplateClosureCanonicalCache.check_exact;exact checked).
   change(whnf(tRel index)result<->whnf(readback(relocate(S index)0(fresh body)))result).
   rewrite relocate_exact(fresh_exact _ canon).
   cbn[readback];now apply(variable_equivalent index d body result found defined).
 - discriminate.
Qed.

Definition tail_condition c:=match c with seeking _ frames|ready _ _ frames=>raw_tail frames end.
Lemma contract_equivalent stop c next:
 tail_condition c->contract declarations universes context stop c=Some next->
 forall(result:option term),whnf(configuration_readback c)result<->whnf(configuration_readback next)result.
Proof.
 destruct c as[focus frames|focus prefix frames];cbn[tail_condition contract];intro tail;
 destruct(raw_top frames)eqn:top;[|discriminate| |discriminate];
 pose proof(frames_raw _ tail top)as raw.
 - destruct(inspect declarations context stop focus)as[[value|]|]eqn:inspected;[| |discriminate].
   + intro found;injection found as <-;intro result;cbn[configuration_readback].
     apply(raw_context frames raw);intro answer;now apply(inspect_equivalent stop _ _ inspected).
   + intro found;injection found as <-;intro result;cbn[configuration_readback].
     now rewrite AstUtils.mkApps_nil.
 - destruct(beta_step focus prefix frames)as[value|]eqn:beta.
   + intro found;injection found as <-;now apply(beta_step_equivalent _ _ _ _ raw beta).
   + destruct frames as[|[flatten args|info]frames];[discriminate| |].
     * destruct flatten;[discriminate top|].
       cbn[raw_tail]in tail;now apply(apply_frame_equivalent _ _ _ _ _ tail).
     * cbn[raw_tail]in tail;now apply(project_frame_equivalent _ _ _ _ _ tail).
Qed.
Lemma step_equivalent stop c next:step declarations universes context stop c=Some next->
 forall(result:option term),whnf(configuration_readback c)result<->whnf(configuration_readback next)result.
Proof.
 unfold step,reduce;destruct(administrative(normalize c))as[value|]eqn:admin.
 - intro found;injection found as <-;intro result.
   rewrite(administrative_exact _ _ admin)normalize_exact;reflexivity.
 - intro found;intro result.
   assert(tail_condition(normalize c))as normalized by(destruct c;apply normalize_tail).
   pose proof(contract_equivalent stop _ _ normalized found result)as same.
   now rewrite normalize_exact in same.
Qed.
Lemma result_sound c p:result declarations universes context c=Some p->
 whnf(configuration_readback c)(Some(process_readback p)).
Proof.
 destruct c as[focus frames|focus prefix frames];[discriminate|].
 destruct frames;[|discriminate];cbn[result].
 destruct(terminal_process declarations universes context focus prefix)eqn:terminal;[|discriminate].
 intro found;injection found as <-;apply terminal_process_self;exact terminal.
Qed.
Lemma run_sound stop work c p:run declarations universes context stop work c=Some p->
 whnf(configuration_readback c)(Some(process_readback p)).
Proof.
 induction work as[|work IH]in c,p|-*;cbn[run];
 destruct(result declarations universes context c)as[value|]eqn:done.
 - intro found;injection found as <-;now apply result_sound.
 - discriminate.
 - intro found;injection found as <-;now apply result_sound.
 - destruct(step declarations universes context stop c)as[next|]eqn:moved;[|discriminate].
   intro found;apply(proj2(step_equivalent stop c next moved _));now apply(IH next p).
Qed.
Lemma evaluate_sound stop work body p:canonical body=true->
 evaluate declarations universes context stop work(fresh body)=Some p->
 whnf body(Some(process_readback p)).
Proof.
 intros checked execution;pose proof(run_sound stop _ _ _ execution)as sound.
 cbn[configuration_readback]in sound;now rewrite(fresh_exact _ checked)in sound.
Qed.
End Reference.
End TemplateEnvironmentReference.
