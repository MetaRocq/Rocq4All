(* Distributed under the terms of the MIT license. *)
open Ast
open Kernames
let checks=ref 0
let require label yes=incr checks;if not yes then failwith ("syntax sharing: "^label)
let same a b=TemplateSyntaxEquality.eqb_template_term a b
let rec nat n=if n=0 then Datatypes.O else Datatypes.S(nat(n-1))
let name i=Byte_string.of_string ("v"^string_of_int i)
let key i=(MPfile [Byte_string.of_string "SharingTests"],name i)
let ind={inductive_mind=key 0;inductive_ind=Datatypes.O}
let binder={BasicAst.binder_name=BasicAst.Rocq_nAnon;BasicAst.binder_relevance=BasicAst.Relevant}
let sort=Rocq_tSort Universes.Sort.type1
let universe=match Universes.Sort.type1 with Universes.Sort.Rocq_sType u->u|_->assert false
let rel i=Rocq_tRel(nat i)
let literal n=Rocq_tNat(ind,Z.of_int n)
let def ty body arg={TemplateBasicAst.dname=binder;dtype=ty;dbody=body;rarg=nat arg}
let predicate={puinst=[];pparams=[rel 0;sort];pcontext=[binder;binder];preturn=rel 3;pinvert=Some[rel 1;rel 2]}
let ci={BasicAst.ci_ind=ind;ci_npar=Datatypes.O;ci_relevance=BasicAst.Relevant}
let proj={proj_ind=ind;proj_npars=Datatypes.O;proj_arg=Datatypes.O}
let atoms=[rel 0;rel 1;rel 7;Rocq_tVar(name 0);sort;Rocq_tConst(key 2,[]);Rocq_tInd(ind,[]);Rocq_tConstruct(ind,nat 1,[]);Rocq_tInt(Uint63.of_int 17);Rocq_tFloat(Float64.of_float(-0.));Rocq_tString(Pstring.unsafe_of_string "\000\195\169");literal 0;literal 73;Rocq_tNat(ind,Z.shift_left Z.one 4096)]
let shapes=[Rocq_tEvar(nat 3,[rel 0;rel 2]);Rocq_tCast(rel 0,BasicAst.Cast,sort);Rocq_tProd(binder,rel 0,rel 1);Rocq_tLambda(binder,rel 0,rel 1);Rocq_tLetIn(binder,rel 0,sort,rel 2);Rocq_tApp(rel 0,[rel 1;rel 3]);Rocq_tApp(Rocq_tApp(rel 0,[rel 1]),[rel 2]);Rocq_tApp(rel 0,[]);Rocq_tCase(ci,predicate,rel 0,[{bcontext=[binder;binder];bbody=rel 3};{bcontext=[];bbody=rel 0}]);Rocq_tProj(proj,rel 0);Rocq_tFix([def sort (rel 0) 0;def (rel 1) (rel 3) 1],nat 1);Rocq_tCoFix([def sort (rel 0) 0;def (rel 1) (rel 3) 1],nat 1);Rocq_tArray(universe,[rel 0;rel 1],rel 2,sort)]
let random=Random.State.make [|731;19|]
let pick xs=Stdlib.List.nth xs (Random.State.int random (Stdlib.List.length xs))
let rec term depth=
 if depth=0 then pick atoms else
 let child()=term(depth-1) in match Random.State.int random 11 with
 |0->Rocq_tLambda(binder,child(),child())
 |1->Rocq_tProd(binder,child(),child())
 |2->Rocq_tLetIn(binder,child(),child(),child())
 |3->let x=child() in Rocq_tApp(child(),[x;x;child()])
 |4->Rocq_tProj(proj,child())
 |5->Rocq_tFix([def (child()) (child()) 0;def(child())(child())1],nat 1)
 |6->Rocq_tCase(ci,{predicate with pparams=[child()];preturn=child();pinvert=Some[child()]},child(),[{bcontext=[binder;binder];bbody=child()}])
 |7->Rocq_tArray(universe,[child();child()],child(),child())
 |8->Rocq_tEvar(nat 2,[child();child()])
 |_->pick (atoms@shapes)

open TemplateClosureSyntax.TemplateClosure
module Stack = TemplateClosureStack.TemplateClosureStack
module Projection = TemplateClosureProjection.TemplateClosureProjection
let projection = {proj_ind=ind;proj_npars=nat 0;proj_arg=nat 0}
let rec suspension depth =
 if depth=0 then Rocq_raw(term 2) else
 match Random.State.int random 6 with
 |0 -> Rocq_shifted(nat(Random.State.int random 4),nat(Random.State.int random 4),suspension(depth-1))
 |1 -> Rocq_suspended([suspension(depth-1);Rocq_raw(rel 3)],nat(Random.State.int random 4),suspension(depth-1))
 |2 -> Rocq_applied(suspension(depth-1),[suspension(depth-1)])
 |3 -> Rocq_raw_applied(suspension(depth-1),[suspension(depth-1)])
 |4 -> Rocq_projected(projection,suspension(depth-1))
 |_ -> Rocq_raw(term 3)
let source_field c = match readback c with
 | Rocq_tProj(p,v) -> let(h,args)=AstUtils.decompose_app v in
   (match h with Rocq_tConstruct(i,_,_) when Kernames.eq_inductive_def i p.proj_ind ->
      List.nth_error args (Nat.add p.proj_npars p.proj_arg) | _->None)
 | _ -> None
let check c =
 require "expose exact" (same(head_readback(expose c))(readback c));
 let frames=[Stack.Rocq_arguments(false,[Rocq_raw(rel 2)]);Stack.Rocq_projection projection;
             Stack.Rocq_arguments(true,[])] in
 require "plug exact" (same(readback(Stack.plug c frames))(Stack.stack_readback(readback c)frames));
 let state={Stack.focus=c;Stack.pending=frames} in
 (match Stack.unload state with None->() |Some next->
  require "unload exact" (same(Stack.state_readback state)(Stack.state_readback next)));
 (match Projection.select c with None->()|Some field->
   require "selected original field" (match source_field c with Some value->same(readback field)value|None->false))
let () =
 Stdlib.List.iter(fun t->check(Rocq_raw t)) (atoms@shapes);
 for _=1 to 8000 do check(suspension 3) done;
 for k=0 to 5000 do
  let p={projection with proj_npars=nat(k mod 3);proj_arg=nat((k/3)mod 4)} in
  let args=Stdlib.List.init(k mod 7)(fun _->suspension 1) in
  let ctor=Rocq_raw(Rocq_tConstruct(ind,nat 0,[])) in
  check(Rocq_projected(p,Rocq_raw_applied(ctor,args)));
  check(Rocq_projected(p,Rocq_applied(ctor,args)))
 done;
 let rec huge n c=if n=0 then c else huge(n-1)(Rocq_applied(c,[c])) in
 let field=Rocq_raw sort and ignored=huge 60(Rocq_raw sort) in
 let pair=Rocq_raw_applied(Rocq_raw(Rocq_tConstruct(ind,nat 0,[])),[ignored;field;ignored]) in
 let p={projection with proj_npars=nat 1;proj_arg=nat 0} in
 require "unselected exponential DAG not read back" (match Projection.select(Rocq_projected(p,pair)) with Some c->c==field|None->false);
 Gc.full_major();
 Printf.printf "PASS closure stack/projection (%d exact read-back, field, binder, malformed-spine and lazy-sibling checks)\n%!" !checks

module Kernel = TemplateClosureKernel.TemplateClosureKernel
module Evaluator = TemplateClosureEvaluator.TemplateClosureEvaluator
let u=TemplateConversion.template_environment_universes Universes.UnivConstraintSet.empty
 Environment.Retroknowledge.empty (TemplateConversion.template_summary_of [])
let context=Stdlib.List.init 6 (fun _->{TemplateBasicAst.decl_name=binder;decl_body=None;decl_type=sort})
let successes=ref 0
let reference c result=
 let q=TemplateConversionTwoContexts.Rocq_split_local
  (TemplateConversionPartial.Rocq_request_whnf(context,readback c)) in
 let observed : Ast.term option = Obj.magic ((TemplateConversionTwoContexts.template_split_run [] u q).Partial.value(Obj.repr())) in
 require "kernel candidate equals full original WHNF" (match observed with Some value->same value result|None->false);
 Stdlib.List.iter (fun (budget,stop)->
  let computation=Evaluator.run_state [] u (fun _->Partial.p_ret None)
    (fun _->false) (nat budget) stop context {Stack.focus=c;Stack.pending=[]} in
  let hybrid=computation.Partial.value(Obj.repr()) in
  require "complete scheduled engine matches original, including budget/stop fallback"
    (match hybrid with Some value->same value result|None->false))
  [0,(fun _->false);24,(fun _->false);24,(fun _->true)];
 incr successes
let ()=
 for _=0 to 10000 do
  let c=suspension 3 in
  (match Kernel.evaluate [] context (nat 24) c with None->()|Some value->reference c value)
 done;
 for i=0 to 1500 do
  let body=if i mod 2=0 then rel 0 else term 2 in
  let c=Rocq_raw_applied(Rocq_raw(Rocq_tLambda(binder,sort,body)),[Rocq_raw(term 2);Rocq_raw(term 1)]) in
  (match Kernel.evaluate [] context (nat 24) c with None->()|Some value->reference c value)
 done;
 require "zero optimization budget declines" (Kernel.evaluate [] context Datatypes.O (Rocq_raw(Rocq_tApp(Rocq_tLambda(binder,sort,rel 0),[sort])))=None);
 let omega=Rocq_tLambda(binder,sort,Rocq_tApp(rel 0,[rel 0])) in
 require "divergent fragment declines to reference" (Kernel.evaluate [] context (nat 64)(Rocq_raw(Rocq_tApp(omega,[omega])))=None);
 Printf.printf "PASS closure kernel (%d exact full-reference WHNF results, zero-budget and divergent decline)\n%!" !successes

let () =
 let constant key body relevance = key, Ast.Env.ConstantDecl {
  Ast.Env.cst_type=sort; cst_body=body; cst_universes=Universes.Monomorphic_ctx;
  cst_relevance=relevance;cst_quot=None;cst_height=nat 1;cst_abbrev=false} in
 let name n=(MPfile [Byte_string.of_string "ClosureKernel"],Byte_string.of_string n) in
 let base=name "base" and alias=name "alias" and opaque=name "opaque" in
 let ds=[constant alias (Some(Rocq_tConst(base,[]))) BasicAst.Relevant;
         constant base (Some sort) BasicAst.Relevant;constant opaque None BasicAst.Relevant] in
 let run_in ds ctx term =
  let c=Rocq_raw term in
  match Kernel.evaluate ds ctx (nat 32) c with
  |None->failwith "closure kernel: expected certified environment candidate"
  |Some actual->let q=TemplateConversionTwoContexts.Rocq_split_local
       (TemplateConversionPartial.Rocq_request_whnf(ctx,term)) in
    let expected:Ast.term option=Obj.magic((TemplateConversionTwoContexts.template_split_run ds u q).Partial.value(Obj.repr())) in
    require "environment-sensitive candidate matches original" (match expected with Some t->same t actual|_->false) in
 run_in ds context (Rocq_tConst(alias,[])); run_in ds context (Rocq_tConst(opaque,[]));
 let other=[constant base (Some(Rocq_tSort Universes.Sort.Rocq_sProp)) BasicAst.Relevant] in
 run_in other context (Rocq_tConst(base,[]));run_in ds context (Rocq_tConst(base,[]));
 let ctx=[{TemplateBasicAst.decl_name=binder;decl_body=Some sort;decl_type=sort}] in
 run_in ds ctx (rel 0);
 Printf.printf "PASS closure kernel environments (aliases, opaque constants, sibling versions, restored scope and local definitions)\n%!"

let () =
 let computation=Evaluator.run_state [] u (fun _->Partial.p_ret None)
  (fun _->true) (nat 32) (fun _->false) []
  {Stack.focus=Rocq_raw(rel 99);Stack.pending=[]} in
 require "complete engine preserves original missing-variable failure"
  (computation.Partial.value(Obj.repr())=None);
 Printf.printf "PASS complete closure evaluator (zero budget, stopped scheduling, residual fallback and original failure)\n%!"

let () =
 let value=TemplateClosureSyntax.TemplateClosure.instantiate
  (fun ()->failwith "unused closure environment was forced") (nat 0) sort in
 require "closed read-back leaves captured values suspended" (value==sort);
 Printf.printf "PASS lazy closure readback (unused captured environment stays unforced)\n%!"

let () =
 for _=0 to 3000 do
  let first=term 2 and second=term 2 and body=term 3 in
  let closure=beta(Rocq_raw first)(Rocq_flat_environment([second],nat 1,Rocq_raw body)) in
  (* The raw test constructor above is justified exactly when the captured
     syntax is supported. Otherwise exercise only the public beta constructor. *)
  let closure=if supported (nat 1024) second then closure
   else beta(Rocq_raw first)(Rocq_suspended([Rocq_raw second],nat 1,Rocq_raw body)) in
  let expected=Ast.subst[first](nat 0)(Ast.subst[second](nat 1)body) in
  require "flat beta preserves sequential substitution, including malformed bodies"
   (same(readback closure)expected)
 done;
 let rec doubling n = if n=0 then Rocq_raw(rel 0) else let child=doubling(n-1) in Rocq_applied(child,[child]) in
 let closed_body=Rocq_raw(Rocq_tSort Universes.Sort.type0) in
 require "unused beta binder retains body without visiting exponential argument" (beta(doubling 60)closed_body==closed_body);
 let deferred=expose(Rocq_suspended([doubling 60],nat 0,Rocq_raw(Rocq_tEvar(nat 0,[rel 0])))) in
 require "unsupported exposure does not force exponential captured environment"
  (match deferred with Rocq_deferred _->true|_->false);
 Printf.printf "PASS flat closure environments (3002 composition, malformed-body, unused-binder and deferred-boundary checks)\n%!"

module Comparison = TemplateClosureComparison.TemplateClosureComparison
module Conversion = TemplateClosureConversion.TemplateClosureConversion
let () =
 let accepted=ref 0 in
 let check first second =
  if Comparison.same (nat 128) first second then begin
   incr accepted;
   require "closure equality implies exact syntax equality" (same(readback first)(readback second))
  end in
 for _=0 to 3000 do
  let first=suspension 2 in
  check first (Rocq_raw(readback first));check first (suspension 2)
 done;
 require "positive closure comparison exercised" (!accepted>200);
 require "malformed empty spine remains distinct"
  (not(Comparison.same(nat 32)(Rocq_raw_applied(Rocq_raw(rel 0),[]))(Rocq_raw(rel 0))));
 require "malformed nested spine remains distinct"
  (not(Comparison.same(nat 32)(Rocq_raw(Rocq_tApp(Rocq_tApp(rel 0,[rel 1]),[rel 2])))
   (Rocq_raw(Rocq_tApp(rel 0,[rel 1;rel 2])))));
 let rec tree n=if n=0 then Rocq_raw(rel 0)else let child=tree(n-1)in Rocq_raw_applied(child,[child])in
 let huge=tree 60 in
 require "global comparison work budget bounds a shared exponential DAG"
  (not(Comparison.same(nat 32)huge huge));
 let deferred=Rocq_suspended([huge],nat 0,Rocq_raw(Rocq_tEvar(nat 0,[rel 0])))in
 require "unsupported comparison leaves exponential capture unforced"
  (not(Comparison.same(nat 32)deferred deferred));
 Printf.printf "PASS closure comparison (%d positive exact-syntax certificates, malformed spines and bounded shared DAGs)\n%!" !accepted

let () =
 let request ty first second=TemplateConversionTwoContexts.Rocq_split_compare
  (context,ty,Universes.Sort.type1,context,ty,Universes.Sort.type1,first,second)in
 let identity value=let once value=Rocq_tApp(Rocq_tLambda(binder,sort,rel 0),[value])in once(once value)in
 let observe computation : bool option=Obj.magic(computation.Partial.value(Obj.repr()))in
 let count=ref 0 in
 let attempt ?(stop=(fun _->false)) ?(budget=32) q=
  Conversion.attempt [] stop(nat budget)q in
 let candidate q=match attempt q with
 |None->false
 |Some value->
   incr count;require "positive conversion certificate agrees with reference"
    ((Obj.magic value:bool option)=Some true &&
      observe(TemplateConversionTwoContexts.template_split_run [] u q)=Some true);true in
 require "conversion fixture goes beyond the existing surface shortcut"
  (not(TemplateConversionPartial.template_partial_shortcut(identity(rel 0))(rel 0)));
 for i=0 to 5 do
  require "beta-equivalent relative accepted" (candidate(request sort(identity(rel i))(rel i)))
 done;
 require "different reduced values decline" (attempt(request sort(identity(rel 0))(rel 1))=None);
 require "product assigned type delegates eta conversion"
  (attempt(request(Rocq_tProd(binder,sort,sort))(identity(rel 0))(rel 0))=None);
 require "reduced sorts delegate universe comparison" (attempt(request sort(identity sort)sort)=None);
 let strict={u with TemplateConversion.template_sort_compare=(fun _ _->Some false)}in
 let sort_request=request sort(identity sort)sort in
 require "original custom universe comparison can reject equal reduced sorts"
  (observe(TemplateConversionTwoContexts.template_split_run [] strict sort_request)=Some false);
 require "hybrid preserves rejecting universe comparison after reduction"
  (observe(Evaluator.run [] strict(fun _->Partial.p_ret None)(fun _->false)(nat 32)
    (fun _->false)sort_request)=Some false);
 let constructor={Ast.Env.cstr_name=name 90;cstr_args=[];cstr_indices=[];
  cstr_type=sort;cstr_arity=nat 0}in
 let record={Ast.Env.ind_name=name 91;ind_indices=[];ind_sort=Universes.Sort.type1;
  ind_type=sort;ind_kelim=Universes.IntoAny;ind_ctors=[constructor];ind_projs=[];
  ind_relevance=BasicAst.Relevant}in
 let record_body={Ast.Env.ind_finite=BasicAst.Finite;ind_npars=nat 0;ind_npars_rec=nat 0;
  ind_params=[];ind_bodies=[record];ind_universes=Universes.Monomorphic_ctx;ind_variance=None}in
 require "eta record fixture recognized" (TemplateConversion.template_eta_record record);
 require "eta record assigned type delegates reference comparison"
  (Conversion.attempt [ind.inductive_mind,Ast.Env.InductiveDecl record_body](fun _->false)(nat 32)
    (request(Rocq_tInd(ind,[]))(identity(rel 0))(rel 0))=None);
 require "stopped conversion delegates" (attempt ~stop:(fun _->true)(request sort(identity(rel 0))(rel 0))=None);
 require "zero reduction budget delegates" (attempt ~budget:0(request sort(identity(rel 0))(rel 0))=None);
 let proposal_calls=ref 0 in
 let q=request sort(identity(rel 0))(rel 0)in
 let proposal _=incr proposal_calls;Partial.p_ret(Some(Obj.repr(Some true)))in
 require "original selected proposal runs before closure conversion"
  (observe(Evaluator.run [] u proposal(fun _->true)(nat 32)
    (fun _->failwith "conversion ran before selected proposal")q)=Some true && !proposal_calls>0);
 require "declined selected proposal reaches closure fallback"
  (observe(Evaluator.run [] u(fun _->Partial.p_ret None)(fun _->true)(nat 32)(fun _->false)q)=Some true);
 Stdlib.List.iter(fun(budget,stop)->
  require "conversion decline resumes complete reference execution"
   (observe(Evaluator.run [] u(fun _->Partial.p_ret None)(fun _->false)(nat budget)stop q)=Some true))
  [0,(fun _->false);32,(fun _->true)];
 Printf.printf "PASS positive closure conversion (%d reference certificates, eta/universe/budget/stop guards and proposal priority)\n%!" !count
