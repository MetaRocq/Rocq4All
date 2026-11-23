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

module E = TemplateEnvironmentEquality.TemplateEnvironmentEquality
module Recursive = UntypedEnvironmentRecursive.UntypedEnvironmentRecursive
module Requests = BoundedRequestMachine.BoundedRequestMachine
let () =
 let once value=Rocq_tApp(Rocq_tLambda(binder,sort,rel 0),[value])in
 let twice value=once(once value)in
 let reference universe driver gamma first second : bool option=
  Obj.magic((PartialFixpoint.computational_pfix
   (UntypedConversion.Untyped.step [] universe driver)
   (UntypedConversion.Rocq_untyped_conv(gamma,first,second))).Partial.value(Obj.repr()))in
 let candidate gamma first second=Recursive.attempt [] u reference_driver(fun _ _->false)(nat 64)gamma first second in
 let positives=ref 0 in
 let accepted gamma first second =
  require "recursive positive fixture accepts"(candidate gamma first second=Some true);
  require "recursive result equals retained untyped graph"(reference u reference_driver gamma first second=Some true);
  incr positives in
 let body_first=Rocq_tLambda(binder,sort,twice(rel 0))and body_second=Rocq_tLambda(binder,sort,rel 0)in
 require "recursive lambda comparison goes beyond exact reduced equality"
  (Candidate.attempt [] u(fun _ _->false)(nat 64)context body_first body_second=None);
 accepted context body_first body_second;
 accepted context(Rocq_tProd(binder,twice sort,twice sort))(Rocq_tProd(binder,sort,sort));
 let function_type=Rocq_tProd(binder,sort,sort)in
 let gamma={TemplateBasicAst.decl_name=binder;decl_body=None;decl_type=function_type}::context in
 accepted gamma(Rocq_tLambda(binder,sort,Rocq_tApp(rel 1,[rel 0])))(rel 0);
 accepted gamma(rel 0)(Rocq_tLambda(binder,sort,Rocq_tApp(rel 1,[rel 0])));
 let argument_first=Rocq_tApp(rel 0,[twice(rel 1)])and argument_second=Rocq_tApp(rel 0,[rel 1])in
 require "recursive argument comparison goes beyond exact reduced equality"
  (Candidate.attempt [] u(fun _ _->false)(nat 64)gamma argument_first argument_second=None);
 accepted gamma argument_first argument_second;
 let bad_first=Rocq_tApp(rel 0,[rel 1])and bad_second=Rocq_tApp(rel 0,[rel 2])in
 require "unequal first argument is a retained rejection"
  (reference u reference_driver gamma bad_first bad_second=Some false &&candidate gamma bad_first bad_second=None);
 let proc value={M.head=C.fresh(rel 0);spine=[C.fresh value]}in
 require "neutral task compares the first argument"
  (Requests.execute(Recursive.step [] u reference_driver(fun _ _->false)(nat 64))(nat 256)
    (Recursive.Rocq_neutral(gamma,proc(rel 1),proc(rel 2)))<>Some(Some true));
 require "ordinary-head inference failures cannot be skipped"
  (reference u reference_driver context argument_first argument_second=None &&candidate context argument_first argument_second=None);
 require "recursive work exhaustion declines"
  (Recursive.attempt [] u reference_driver(fun _ _->false)Datatypes.O gamma body_first body_second=None);
 require "missing local relevance still declines"(candidate gamma(rel 999)(rel 998)=None);
 let rejecting={u with TemplateConversion.template_sort_compare=(fun _ _->Some false)}in
 let rejecting_driver={reference_driver with
  TemplateConversionTwoContexts.template_split_body=TemplateConversionTwoContexts.TemplateSplit.step [] rejecting;
  template_split_execute=TemplateConversionTwoContexts.template_split_run [] rejecting}in
 require "supplied universe comparator is preserved"
  (reference rejecting rejecting_driver context sort(Rocq_tSort Universes.Sort.Rocq_sProp)=Some false &&
   Recursive.attempt [] rejecting rejecting_driver(fun _ _->false)(nat 64)context sort(Rocq_tSort Universes.Sort.Rocq_sProp)=None);
 for depth=1 to 4 do
  let rec bind n value=if n=0 then value else bind(n-1)(Rocq_tLambda(binder,sort,value))in
  for index=0 to 63 do
   let value=rel(index mod depth)in
   accepted context(bind depth(twice value))(bind depth value)
  done
 done;
 Printf.printf "PASS recursive environment conversion (%d reference certificates, functions/products/eta/arguments, inference and first-argument rejection controls)\n%!" !positives

let () =
 let rho=C.Rocq_captured(C.fresh(rel 2),C.Rocq_identity Datatypes.O)in
 require "positive physical identity witness"(E.identity_hint rho rho);
 let first=C.Rocq_code(sort,rho)and second=C.Rocq_code(sort,rho)in
 require "shared environments compare without inspecting their captures"(Recursive.fast_closure first second);
 for _=0 to 1000 do
  let first=env 3 and second=env 3 in
  require "identity hints only certify exact immutable data"
   (not(E.identity_hint first second)||E.equal_environment first second);
  let a=C.make(term 3)first and b=C.make(term 3)second in
  require "conservative fast closure equality is sound"
   (not(Recursive.fast_closure a b)||E.equal a b)
 done;
 Printf.printf "PASS positive identity witnesses (shared environments and 2002 exactness controls)\n%!"

let () =
 let node=ref(C.Rocq_identity Datatypes.O)in
 for _=1 to 60 do node:=C.Rocq_captured(C.Rocq_code(sort,!node),!node)done;
 require "atomic closure construction discards irrelevant captures"
  (match C.make sort !node with C.Rocq_code(body,C.Rocq_identity Datatypes.O)->same body sort|_->false);
 Printf.printf "PASS atomic closures (unused shared environment is discarded without traversal)\n%!"
let ()=
 let ctor xs=if xs=[]then Rocq_tConstruct(ind,Datatypes.O,[])else Rocq_tApp(Rocq_tConstruct(ind,Datatypes.O,[]),xs)in
 let project info value=Rocq_tProj(info,value)in
 let run label value expected=
  let c=C.fresh value in
  match M.evaluate [] u context(fun _ _->false)(nat 96)c with
  |None->failwith("native projection declined: "^label)
  |Some p->
   require(label^": selected value")(same(M.process_readback p)expected);
   check [] context c in
 run "field zero"(project proj(ctor[sort;rel 0]))sort;
 let p={proj with proj_npars=nat 2;proj_arg=nat 1}in
 run "recorded parameters and field offset"(project p(ctor[rel 0;rel 1;rel 2;sort]))sort;
 run "selected lambda retains application stack"
  (Rocq_tApp(project proj(ctor[Rocq_tLambda(binder,sort,rel 0);rel 999]),[sort]))sort;
 run "nested projection frames"(project proj(project proj(ctor[ctor[sort;rel 999];rel 999])))sort;
 let identity=Rocq_tLambda(binder,sort,rel 0)in
 run "computed constructor discriminant"(project proj(Rocq_tApp(identity,[ctor[sort;rel 999]])))sort;
 let wrong={proj with proj_ind={ind with inductive_ind=nat 1}}in
 require "wrong projection family declines"(M.evaluate [] u context(fun _ _->false)(nat 64)(C.fresh(project wrong(ctor[sort])))=None);
 require "absent projection field declines"(M.evaluate [] u context(fun _ _->false)(nat 64)(C.fresh(project p(ctor[sort])))=None);
 let rec huge n value=if n=0 then value else huge(n-1)(Rocq_tApp(rel 0,[value;value]))in
 let dag=huge 60 sort in
 let input=C.fresh(project proj(ctor[sort;dag]))in
 (match M.evaluate [] u context(fun _ _->false)(nat 64)input with
  |Some{M.head=C.Rocq_code(body,_);spine=[]}->require "unselected projection DAG stays suspended"(body==sort)
  |_->failwith "lazy projection selection");
 (* Check exact normalization at the projection/argument-frame boundary, including empty frames. *)
 let discriminant=C.fresh(ctor[sort])in
 let mk frames=M.Rocq_seeking(discriminant,frames)in
 Stdlib.List.iter(fun outer->let state=mk(M.Rocq_projection_frame proj::outer)in
  require "projection frame normalization has exact readback"
   (same(M.configuration_readback state)(M.configuration_readback(M.normalize state))))
  [[];[M.Rocq_arguments(true,[])];[M.Rocq_arguments(true,[C.fresh sort])];
   [M.Rocq_arguments(false,[])];[M.Rocq_arguments(true,[]);M.Rocq_arguments(false,[C.fresh sort])]];
 Printf.printf "PASS native constructor projections (offsets, stacks, family/field rejection, exact frames and lazy DAG)\n%!"

let () =
 let prod name=Rocq_tProd(name,sort,sort)in
 let lambda body=Rocq_tLambda(binder,sort,body)in
 let constructor=Rocq_tConstruct(ind,Datatypes.O,[])in
 let fix body=Rocq_tFix([def(prod binder)body 0],Datatypes.O)in
 let evaluate work input=fst(Memo.run [] u context(fun _ _->false)(nat work)(M.Rocq_seeking(input,[]))
   (TemplateEnvironmentMemoState.TemplateEnvironmentMemoState.empty [] u context))in
 let checked=ref 0 in
 let run label input expected=
  let input=C.fresh input in
  match evaluate 512 input with
  |None->failwith("closed fix declined: "^label)
  |Some process->
    require label(same(M.process_readback process)expected);
    let answer:Ast.term option=Obj.magic((TemplateConversionTwoContexts.template_split_run [] u
     (TemplateConversionTwoContexts.Rocq_split_local(TemplateConversionPartial.Rocq_request_whnf(context,C.readback input)))).Partial.value(Obj.repr()))in
    require(label^" matches full reference")(match answer with Some value->same value expected|_->false);incr checked in
 run "closed fix constant"(Rocq_tApp(fix(lambda sort),[constructor]))sort;
 run "closed fix argument identity"(Rocq_tApp(fix(lambda(rel 0)),[constructor]))constructor;
 run "closed fix computes demanded argument"(Rocq_tApp(fix(lambda sort),[Rocq_tApp(lambda(rel 0),[constructor])]))sort;
 let second_type=Rocq_tProd(binder,sort,Rocq_tProd(binder,sort,sort))in
 let second=Rocq_tFix([def second_type(lambda(lambda(rel 0)))1],Datatypes.O)in
 run "closed fix designated second argument"(Rocq_tApp(second,[rel 0;constructor]))constructor;
 let mutual=[def(prod binder)(lambda(Rocq_tApp(rel 1,[rel 0])))0;def(prod binder)(lambda sort)0]in
 run "closed mutual recursive closure order"(Rocq_tApp(Rocq_tFix(mutual,Datatypes.O),[constructor]))sort;
 let partial=fix(lambda(Rocq_tLambda(binder,sort,rel 0)))in
 run "closed fix retains trailing arguments"(Rocq_tApp(partial,[constructor;sort]))sort;
 let p={proj with proj_arg=Datatypes.O;proj_npars=Datatypes.O}in
 run "closed fix under projection"(Rocq_tProj(p,Rocq_tApp(fix(lambda(Rocq_tApp(constructor,[sort]))),[constructor])))sort;
 run "closed fix after projection"(Rocq_tApp(Rocq_tProj(p,Rocq_tApp(constructor,[fix(lambda sort)])),[constructor]))sort;
 let decline label body=require label(evaluate 64(C.fresh body)=None)in
 run "closed fix empty malformed spine"(Rocq_tApp(fix(lambda sort),[]))(fix(lambda sort));
 require "closed fix actual zero work"(evaluate 0(C.fresh(Rocq_tApp(fix(lambda sort),[constructor])))=None);
 decline "closed fix missing recursive argument"(Rocq_tApp(second,[constructor]));
 decline "closed fix absent relevance"(Rocq_tApp(Rocq_tFix([def sort(lambda sort)0],Datatypes.O),[constructor]));
 let irrelevant={binder with BasicAst.binder_relevance=BasicAst.Irrelevant}in
 decline "closed fix irrelevant argument stays with reference"(Rocq_tApp(Rocq_tFix([def(prod irrelevant)(lambda sort)0],Datatypes.O),[constructor]));
 decline "closed fix neutral demanded argument"(Rocq_tApp(fix(lambda sort),[rel 0]));
 decline "open fix preserves captured-boundary decline"(Rocq_tApp(fix(lambda(rel 2)),[constructor]));
 let rec huge n t=if n=0 then t else huge(n-1)(Rocq_tApp(rel 0,[t;t]))in
 let dag=huge 60 sort in
 require "closed fix keeps unused constructor fields suspended"(match evaluate 128(C.fresh(Rocq_tApp(fix(lambda sort),[Rocq_tApp(constructor,[dag;dag])])))with
  |Some {M.head=C.Rocq_code(body,_);spine=[]}->body==sort|_->false);
 Printf.printf "PASS closed fix environments (%d reference results, mutual order, relevance, demanded argument, projection and lazy-DAG controls)\n%!" !checked

module Resume = TemplateEnvironmentResume.TemplateEnvironmentResume
let ()=
 let constant i body = key(10000+i),Ast.Env.ConstantDecl {
   Ast.Env.cst_type=sort;cst_body=Some body;cst_universes=Universes.Monomorphic_ctx;
   cst_relevance=BasicAst.Relevant;cst_quot=None;cst_height=nat 1;cst_abbrev=false}in
 let count=100 in
 let declarations=Stdlib.List.init count(fun i->constant i(if i=count-1 then sort else Rocq_tConst(key(10001+i),[])))in
 let original=M.Rocq_seeking(C.fresh(Rocq_tConst(key 10000,[])),[])in
 let visited=Hashtbl.create count in
 let stop key _=Hashtbl.replace visited key(1+Stdlib.Option.value~default:0(Hashtbl.find_opt visited key));false in
 let empty()=Store.empty declarations u context in
 let pauses=ref 0 in
 let pause=PFix.Rocq_o_rec((),fun()->incr pauses;PFix.Rocq_o_ret())in
 let rec drive : type a. int -> (unit,unit,a)PFix.orec -> a option =fun fuel tree->
  if fuel=0 then None else match tree with
  |PFix.Rocq_o_ret value->Some value
  |PFix.Rocq_o_grd _->None
  |PFix.Rocq_o_rec((),continuation)->drive(fuel-1)(continuation())in
 let residual,memo=match Resume.slice declarations u context stop(nat 64)original(empty())with
  |Resume.Rocq_suspended residual,memo->residual,memo
  |_->failwith "expected a suspended constant chain"in
 require "slice stops exactly at its allowance"(Hashtbl.length visited=64);
 require "suspension retains a changed configuration"(not(TemplateEnvironmentMemoTypes.TemplateEnvironmentMemoTypes.equal_configuration original residual));
 let answer,memo=match drive 20(Resume.resume declarations u context stop pause(nat 64)(nat 1)residual memo)with
  |Some(Some answer,memo)->answer,memo|_->failwith "resuming residual chain declined"in
 require "resumed chain result"(same(M.process_readback answer)sort);
 require "resumed suffix completes without another pause"(!pauses=0);
 require "resumption never replays constant unfolding"(Hashtbl.length visited=count && Hashtbl.fold(fun _ visits yes->yes && visits=1)visited true);
 Hashtbl.clear visited;pauses:=0;
 let completed,memo=match drive 20(Resume.resume declarations u context stop pause(nat 64)(nat 1)original(empty()))with
  |Some(Some answer,memo)->answer,memo|_->failwith "scheduled chain declined"in
 require "scheduler crosses slice boundary once"(!pauses=1 && Hashtbl.length visited=count);
 require "scheduled resumption never replays"(Hashtbl.fold(fun _ visits yes->yes && visits=1)visited true);
 require "scheduled result agrees with prior result"(same(M.process_readback completed)(M.process_readback answer));
 let before=Hashtbl.length visited in
 require "completed root enters retained memo"(match Resume.slice declarations u context stop Datatypes.O original memo with Resume.Rocq_finished p,_->same(M.process_readback p)sort|_->false);
 require "memo root hit performs no reductions"(Hashtbl.length visited=before && Hashtbl.fold(fun _ visits yes->yes && visits=1)visited true);
 require "fresh memo cannot fabricate root completion"(match Resume.slice declarations u context stop Datatypes.O original(empty())with Resume.Rocq_suspended _,_->true|_->false);
 let expected:Ast.term option=Obj.magic((TemplateConversionTwoContexts.template_split_run declarations u
   (TemplateConversionTwoContexts.Rocq_split_local(TemplateConversionPartial.Rocq_request_whnf(context,Rocq_tConst(key 10000,[]))))).Partial.value(Obj.repr()))in
 require "resumed result matches retained reference"(match expected with Some expected->same expected(M.process_readback completed)|_->false);
 pauses:=0;
 require "unsupported case blocks without suspension loop"(match drive 20(Resume.resume [] u context(fun _ _->false)pause(nat 64)(nat 4)(M.Rocq_seeking(C.fresh(Stdlib.List.nth shapes 8),[]))(Store.empty [] u context))with Some(None,_)-> !pauses=0|_->false);
 Printf.printf "PASS suspended normalization (saved configuration and memo, exact slice, scheduler pause, no replay, root caching and retained reference)\n%!"

module Scheduled = TemplateEnvironmentSchedule.TemplateEnvironmentSchedule
let ()=
 let constructor=Rocq_tConstruct(ind,Datatypes.O,[])in
 let constant i body=key(20000+i),Ast.Env.ConstantDecl {
   Ast.Env.cst_type=sort;cst_body=Some body;cst_universes=Universes.Monomorphic_ctx;
   cst_relevance=BasicAst.Relevant;cst_quot=None;cst_height=nat 1;cst_abbrev=false}in
 let length=100 in
 let declarations=Stdlib.List.init length(fun i->constant i(if i=length-1 then constructor else Rocq_tConst(key(20001+i),[])))in
 let fixed result=Rocq_tFix([def(Rocq_tProd(binder,sort,sort))(Rocq_tLambda(binder,sort,result))0],Datatypes.O)in
 let demanded=Rocq_tApp(fixed(rel 0),[Rocq_tConst(key 20000,[])])in
 let input=Rocq_tApp(fixed sort,[demanded])in
 let visited=Hashtbl.create length and pauses=ref 0 in
 let stop key _=Hashtbl.replace visited key(1+Stdlib.Option.value~default:0(Hashtbl.find_opt visited key));false in
 let pause=PFix.Rocq_o_rec((),fun()->incr pauses;PFix.Rocq_o_ret())in
 let rec drive : type a. int -> (unit,unit,a)PFix.orec -> a option =fun fuel tree->
  if fuel=0 then None else match tree with
  |PFix.Rocq_o_ret value->Some value
  |PFix.Rocq_o_grd _->None
  |PFix.Rocq_o_rec((),continuation)->drive(fuel-1)(continuation())in
 let initial=M.Rocq_seeking(C.fresh input,[])in
 let answer,memo=match drive 30(Scheduled.evaluate declarations u context stop pause(nat 32)(nat 8)initial(Store.empty declarations u context))with
  |Some(Some answer,memo)->answer,memo|_->failwith "nested demanded fixpoint continuation declined"in
 require "nested argument continuation returns result"(same(M.process_readback answer)sort);
 require "nested argument spans multiple scheduler slices"(!pauses>=2);
 require "nested fixpoint demand never replays constant steps"(Hashtbl.length visited=length && Hashtbl.fold(fun _ visits yes->yes && visits=1)visited true);
 let expected:Ast.term option=Obj.magic((TemplateConversionTwoContexts.template_split_run declarations u
  (TemplateConversionTwoContexts.Rocq_split_local(TemplateConversionPartial.Rocq_request_whnf(context,input)))).Partial.value(Obj.repr()))in
 require "nested resumed fixpoints match full reference"(match expected with Some expected->same expected(M.process_readback answer)|_->false);
 pauses:=0;
 require "nested completed root is a zero-work memo hit"(match drive 4(Scheduled.evaluate declarations u context stop pause Datatypes.O Datatypes.O initial memo)with Some(Some p,_)->same(M.process_readback p)sort && !pauses=0|_->false);
 require "saved demanded-argument ancestors remain memoized"(match Resume.slice declarations u context stop Datatypes.O(M.Rocq_seeking(C.fresh(Rocq_tConst(key 20037,[])),[]))memo with Resume.Rocq_finished p,_->same(M.process_readback p)constructor|_->false);
 require "memo hits cannot replay nested demand"(Hashtbl.fold(fun _ visits yes->yes && visits=1)visited true);
 Printf.printf "PASS suspended fixpoint continuations (nested demand, multiple slices, no replay, ancestor memo and reference result)\n%!"

let ()=
 let rec casts n value=if n=0 then value else Rocq_tCast(casts(n-1)value,BasicAst.Cast,sort)in
 let pauses=ref 0 in
 let pause=PFix.Rocq_o_rec((),fun()->incr pauses;PFix.Rocq_o_ret())in
 let rec drive : type a. int -> (unit,unit,a)PFix.orec -> a option =fun fuel tree->
  if fuel=0 then None else match tree with
  |PFix.Rocq_o_ret value->Some value
  |PFix.Rocq_o_grd _->None
  |PFix.Rocq_o_rec((),continuation)->drive(fuel-1)(continuation())in
 let term=casts 20(Stdlib.List.nth shapes 8)in
 require "unsupported work aborts without draining failed parents"(match drive 16(Scheduled.evaluate [] u context(fun _ _->false)pause(nat 8)(nat 12)(M.Rocq_seeking(C.fresh term,[]))(Store.empty [] u context))with Some(None,_)-> !pauses=1|_->false);
 Printf.printf "PASS unsupported normalization (decline stops failed continuation unwinding)\n%!"
