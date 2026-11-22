(* Distributed under the terms of the MIT license. *)
open Ast
open Kernames
let checks=ref 0
let require label yes=incr checks;if not yes then failwith ("environment closures: "^label)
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

module C = TemplateEnvironmentClosure.TemplateEnvironmentClosure
module M = TemplateEnvironmentMachine.TemplateEnvironmentMachine
module Canonical = TemplateClosureCanonicalCache.TemplateClosureCanonicalCache
let u=TemplateConversion.template_environment_universes Universes.UnivConstraintSet.empty
 Environment.Retroknowledge.empty(TemplateConversion.template_summary_of [])
let context=Stdlib.List.init 6(fun _->{TemplateBasicAst.decl_name=binder;decl_body=None;decl_type=sort})
let successes=ref 0
let check ds context c=
 match M.evaluate ds u context(fun _ _->false)(nat 64)c with
 |None->()
 |Some p->
   let input=C.readback c in
   let expected:Ast.term option=Obj.magic((TemplateConversionTwoContexts.template_split_run ds u
    (TemplateConversionTwoContexts.Rocq_split_local(TemplateConversionPartial.Rocq_request_whnf(context,input)))).Partial.value(Obj.repr()))in
   require "process readback equals complete reference"(match expected with Some expected->same expected(M.process_readback p)|None->false);
   incr successes
let rec env depth=
 if depth=0 then C.Rocq_identity(nat(Random.State.int random 3))else
 match Random.State.int random 3 with
 |0->C.Rocq_captured(C.fresh(term 2),env(depth-1))
 |1->C.Rocq_shifted(nat(Random.State.int random 3),env(depth-1))
 |_->C.under_binder(env(depth-1))
let ()=
 for _=0 to 3000 do
   let c=C.make(term 3)(env 3)in
   check [] context c;
   let e=env 3 in
   require "environment lookup readback"(same(C.readback(C.lookup(nat 2)e))(C.values e(nat 2)));
   require "relocation readback"(same(C.readback(C.relocate(nat 2)Datatypes.O c))(Ast.lift(nat 2)Datatypes.O(C.readback c)))
 done

 ;
 let identity=Rocq_tLambda(binder,sort,rel 0)in
 let omega=Rocq_tLambda(binder,sort,Rocq_tApp(rel 0,[rel 0]))in
 require "divergent optimization declines"(M.evaluate [] u context(fun _ _->false)(nat 64)(C.fresh(Rocq_tApp(omega,[omega])))=None);
 require "zero work declines"(M.evaluate [] u context(fun _ _->false)Datatypes.O(C.fresh(Rocq_tApp(identity,[sort])))=None);
 let rec huge n t=if n=0 then t else huge(n-1)(Rocq_tApp(rel 0,[t;t]))in
 let dag=huge 60 sort in
 Environment_runtime.clear_canonical_cache();
 require "canonicality visits shared DAG nodes"(Canonical.check dag);
 require "shared neutral arguments remain unforced"(match M.evaluate [] u context(fun _ _->false)(nat 64)(C.fresh dag)with
  |Some {M.head=C.Rocq_variable _;spine=[C.Rocq_code(a,_);C.Rocq_code(b,_)]}->a==b
  |_->false);
 let closed=Rocq_tLambda(binder,sort,sort)in
 let unused=Rocq_tApp(closed,[dag])in
 require "unused exponential capture remains unforced"(match M.evaluate [] u context(fun _ _->false)(nat 64)(C.fresh unused)with
  |Some {M.head=C.Rocq_code(body,_);spine=[]}->body==sort
  |_->false);
 require "minimum reference coverage"(!successes>500);
 Printf.printf "PASS environment closures (%d reference WHNF results, %d lookup/shift/lazy-DAG checks)\n%!" !successes !checks

module Comparison=TemplateEnvironmentComparison.TemplateEnvironmentComparison
let () =
 let check yes label=require label yes in
 let equal=same in
 let accepted=ref 0 in
 for _=0 to 3000 do
  let c=C.make(term 3)(env 3)in
  let d=C.fresh(C.readback c)in
  if Comparison.same(nat 128)c d then(incr accepted;check(equal(C.readback c)(C.readback d))"environment comparison readback equality");
  let other=C.make(term 2)(env 2)in
  if Comparison.same(nat 64)c other then check(equal(C.readback c)(C.readback other))"unrelated environment comparison"
 done;
 check(!accepted>200)"positive environment comparison coverage";
 let dag=ref(rel 0)in for _=1 to 60 do dag:=Rocq_tApp(!dag,[!dag])done;
 let same=C.fresh !dag in
 check(Comparison.same(nat 1)same same)"physical equality of an exponentially expanded environment term";
 for _=0 to 1000 do let t=term 3 in
  check(TemplateClosureCanonicalCache.TemplateClosureCanonicalCache.check t=TemplateClosureEnvironment.TemplateClosureEnvironment.canonical t)"canonical metadata agrees with pure syntax specification"done;
 Printf.printf "PASS environment comparison (%d positive certificates, shared-DAG equality and canonical metadata)\n%!" !accepted

module Candidate = UntypedEnvironment.UntypedEnvironment
let reference_driver = {
 TemplateConversionTwoContexts.template_backend_completed=true;
 template_backend_prefer_split=false;
 template_backend_execute_selected=(fun _->false);
 template_backend_conversion_probe=(fun _ _ _->Partial.p_ret None);
 template_split_body=TemplateConversionTwoContexts.TemplateSplit.step [] u;
 template_split_execute=TemplateConversionTwoContexts.template_split_run [] u }
let untyped_reference context first second : bool option =
 Obj.magic((PartialFixpoint.computational_pfix
  (UntypedConversion.Untyped.step [] u reference_driver)
  (UntypedConversion.Rocq_untyped_conv(context,first,second))).Partial.value(Obj.repr()))
let () =
 let positive=ref 0 in
 let verify first second =
  match Candidate.attempt [] u (fun _ _->false)(nat 64)context first second with
  |None->()
  |Some accepted->require "positive untyped certificate agrees with actual reference"
    (accepted && untyped_reference context first second=Some true);incr positive in
 let once value=Rocq_tApp(Rocq_tLambda(binder,sort,rel 0),[value])in
 let twice value=once(once value)in
 for index=0 to 5 do
  require "new path passes beyond original surface shortcut"
    (not(TemplateConversionPartial.template_partial_shortcut(twice(rel index))(rel index)));
  verify(twice(rel index))(rel index)
 done;
 for _=0 to 1000 do
  let value=term 2 in verify(twice value)value;verify value(term 2)
 done;
 require "opaque comparator path has positive environment certificates"(!positive>100);
 require "missing relevance preserves original failure"
  (Candidate.attempt [] u(fun _ _->false)(nat 64)context(rel 999)(rel 998)=None
   &&untyped_reference context(rel 999)(rel 998)=None);
 require "optimization work exhaustion declines"
  (Candidate.attempt [] u(fun _ _->false)Datatypes.O context(twice(rel 0))(rel 0)=None);
 let rec huge n value=if n=0 then value else huge(n-1)(Rocq_tApp(rel 0,[value;value]))in
 let dag=huge 60 sort in
 require "actual untyped candidate keeps exponentially shared arguments lazy"
  (Candidate.attempt [] u(fun _ _->false)(nat 64)context(twice dag)dag=Some true);
 let optimized=Candidate.optimized_body [] u reference_driver(fun _ _->false)(nat 64)true in
 require "optimized body runs actual untyped protocol"
  ((Obj.magic((PartialFixpoint.computational_pfix optimized
    (UntypedConversion.Rocq_untyped_conv(context,twice(rel 0),rel 0)) ).Partial.value(Obj.repr())):bool option)=Some true);
 Printf.printf "PASS untyped environment routing (%d reference certificates, original failures, budget and lazy shared-DAG controls)\n%!" !positive

let () =
 let rec wide count index=if count=0 then index else wide(count-1)(Datatypes.S index)in
 let free=Rocq_tRel(wide 1048576 Datatypes.O)in
 require "unknown metadata range preserves unbounded canonical free variables"(Canonical.check free);
 require "malformed shape remains noncanonical above metadata range"(not(Canonical.check(Rocq_tApp(free,[]))));
 Printf.printf "PASS canonical metadata overflow (unbounded free variables and malformed spines)\n%!"

module Memo = TemplateEnvironmentMemo.TemplateEnvironmentMemo
module Store = TemplateEnvironmentMemoState.TemplateEnvironmentMemoState
module Entries = TemplateEnvironmentMemoTypes.TemplateEnvironmentMemoTypes
let ()=
 let empty()=Store.empty [] u context in
 let lookup key store=Store.lookup [] u context key store in
 let add entry store=Store.add [] u context entry store in
 let pool=ref [] in
 for _=0 to 150 do
  let configuration=M.Rocq_seeking(C.make(term 2)(env 2),[])in
  let result,store=Memo.run [] u context(fun _ _->false)(nat 64)configuration(empty())in
  match result with
  |None->()
  |Some answer->
    let entry=match lookup configuration store with Some entry->entry|None->failwith "completed run must cache its root"in
    let cached,_=Memo.run [] u context(fun _ _->true)Datatypes.O configuration store in
    require "zero-work certified cache hit"(match cached with Some p->same(M.process_readback answer)(M.process_readback p)|None->false);
    require "fresh store cannot reuse another scope"(lookup configuration(empty())=None);
    pool:=entry::!pool
 done;
 require "memo reference corpus"(Stdlib.List.length !pool>30);
 let current=ref(empty())and model=ref []and saved=ref []in
 let model_lookup key entries=Stdlib.List.find_opt(fun entry->Entries.equal_configuration key entry.Entries.key)entries in
 for iteration=0 to 1000 do
  let entry=pick !pool in
  if iteration mod 3<>0 then(current:=add entry !current;model:=entry::!model);
  if iteration mod 37=0 then saved:=(!current,!model)::!saved;
  let key=(pick !pool).Entries.key in
  let compare store entries=match lookup key store,model_lookup key entries with
   |None,None->true|Some first,Some second->first==second|_->false in
  require "persistent memo equals newest-first source model"(compare !current !model);
  let store,entries=pick !saved in
  require "old memo versions retain their contents"(compare store entries)
 done;
 Printf.printf "PASS environment memo (%d certified roots, zero-work hits, scope isolation and 2002 persistent-model checks)\n%!"(Stdlib.List.length !pool)

let () =
 let module Outer = UntypedOpaqueConversion in
 let once value=Rocq_tApp(Rocq_tLambda(binder,sort,rel 0),[value])in
 let twice value=once(once value)in
 let check driver enabled first second =
  (Outer.opaque_conversion_mode [] u driver enabled context first second).Partial.value(Obj.repr())in
 for index=0 to 5 do
  require "outer opaque entry reaches environment conversion"
   (check reference_driver true(twice(rel index))(rel index)=Some true);
  require "disabled outer entry retains reference verdict"
   (check reference_driver false(twice(rel index))(rel index)=Some true)
 done;
 (* An artificial plain driver makes ordering observable; it supplies no
    source contract or fabricated certificate. *)
 let priority={reference_driver with
  TemplateConversionTwoContexts.template_backend_conversion_probe=
   (fun _ _ _->Partial.p_ret(Some false))}in
 require "existing proposal precedes an accepting environment candidate"
  (check priority true(twice(rel 0))(rel 0)=Some false);
 require "outer entry preserves missing-relevance failure"
  (check reference_driver true(rel 999)(rel 998)=None);
 Printf.printf "PASS outer opaque environment entry (enabled/disabled, proposal priority and original failure)\n%!"


let () =
 let rec shared_environment depth offset =
  if depth=0 then C.Rocq_identity(nat offset)else
  let tail=shared_environment(depth-1)offset in
  C.Rocq_captured(C.Rocq_variable Datatypes.O,
   C.Rocq_captured(C.Rocq_code(rel 0,tail),tail))in
 let first=shared_environment 60 0 and second=shared_environment 60 0 in
 require "independent shared environment DAGs compare without expansion"
  (TemplateEnvironmentEquality.TemplateEnvironmentEquality.equal_environment first second);
 require "equal environment memo does not hide a different leaf"
  (not(TemplateEnvironmentEquality.TemplateEnvironmentEquality.equal_environment
   first(shared_environment 60 1)));
 Gc.full_major();
 require "fresh independent shared environments remain equal after collection"
  (TemplateEnvironmentEquality.TemplateEnvironmentEquality.equal_environment
   (shared_environment 60 0)(shared_environment 60 0));
 Printf.printf "PASS independent environment DAG equality (cold sharing, different leaf and GC)\n%!"
