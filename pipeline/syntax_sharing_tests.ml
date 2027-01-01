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
let compare t=
 Stdlib.List.iter(fun k ->
  Stdlib.List.iter(fun amount -> require "lift/reference" (same (TemplateSyntaxSharing.shared_lift(nat amount)(nat k)t) (Ast.lift(nat amount)(nat k)t))) [0;1;3];
  Stdlib.List.iter(fun args -> require "subst/reference" (same (TemplateSyntaxSharing.shared_subst args (nat k)t) (Ast.subst args (nat k)t))) [ [];[literal 2];[rel 1;Rocq_tLambda(binder,sort,rel 3)];[pick atoms;pick shapes] ]) [0;1;3]
(* Distinct substitutions can intentionally share a bucket. Check the
   reference result on each miss and physical reuse on the next hit. *)
let check_subst_buckets () =
 let input = Rocq_tApp (Rocq_tVar (name 3), [rel 4; rel 65]) in
 let prefix = [rel 1; rel 8; rel 3; rel 4] in
 let left = prefix @ [literal 11] and right = prefix @ [literal 12] in
 let hash args k = Syntax_sharing.subst_hash args (nat k) input in
 require "argument tail collision" (hash left 0 = hash right 0);
 require "deep cutoff collision" (hash left 64 = hash left 65);
 Syntax_sharing.with_state (fun state ->
   let calls = ref 0 in
   let run args k =
     let cutoff = nat k in
     let reference = Ast.subst args cutoff input in
     let result = Syntax_sharing.node_subst state args cutoff input
       (fun () -> incr calls; reference) in
     require "colliding substitution/reference" (same result reference);
     result in
   let a = run left 0 and b = run right 0 in
   let c = run left 64 and d = run left 65 in
   require "tail changes result" (not (same a b));
   require "cutoff changes result" (not (same c d));
   require "colliding keys all hit"
     (a == run left 0 && b == run right 0 &&
      c == run left 64 && d == run left 65 && !calls = 4);
   let args () = [rel 3; rel 2] in
   let e = run (args ()) 1 in
   require "equal relative indices hit" (e == run (args ()) 1 && !calls = 5))

let ()=
 check_subst_buckets ();
 Stdlib.List.iter compare (atoms@shapes);
 Syntax_sharing.with_scope(fun()->for _=1 to 500 do compare(term 3) done);
 let universe_variable=Universes.Universe.make (Universes.Level.Rocq_lvar Datatypes.O,Datatypes.O) in
 let polymorphic=Rocq_tApp(Rocq_tConst(key 17,[universe_variable]),[Rocq_tSort(Universes.Sort.Rocq_sType universe_variable)]) in
 Syntax_sharing.with_scope(fun()->Stdlib.List.iter(fun u->
  let actual=TemplateSyntaxSharing.shared_instance u polymorphic in
  require "universe instance/reference" (same actual (Ast.subst_instance_constr u polymorphic))) [[];[universe];[universe_variable];[universe]]);
 let closed=Rocq_tLambda(binder,sort,rel 0) in
 require "closed canonical substitution preserves identity" (TemplateSyntaxSharing.shared_subst [literal 1] Datatypes.O closed == closed);
 require "closed lift preserves identity" (TemplateSyntaxSharing.shared_lift(nat 3) Datatypes.O closed == closed);
 for _=1 to 2500 do compare(term 4) done;
 Syntax_sharing.with_scope(fun()->
  let input=Rocq_tApp(rel 0,[rel 1]) in
  for i=0 to 9000 do
   let arguments=[literal i] in
   require "bounded-cache eviction/reference"
    (same (TemplateSyntaxSharing.shared_subst arguments Datatypes.O input) (Ast.subst arguments Datatypes.O input))
  done;
  Gc.full_major();
  require "post-eviction reference" (same (TemplateSyntaxSharing.shared_lift(nat 2)(nat 1)input) (Ast.lift(nat 2)(nat 1)input)));
 let nested=Rocq_tApp(Rocq_tApp(rel 0,[rel 1]),[rel 2]) in
 require "empty substitution retains application normalization" (same (TemplateSyntaxSharing.shared_subst [] Datatypes.O nested) (Rocq_tApp(rel 0,[rel 1;rel 2])));
 let leaf=Rocq_tApp(Rocq_tVar(name 1),[rel 2]) in
 Syntax_sharing.with_state (fun state ->
   let calls=ref 0 in
   let lifted t n k = Syntax_sharing.node_lift state (nat n) (nat k) t
     (fun () -> incr calls; Ast.lift (nat n) (nat k) t) in
   let substituted t args k = Syntax_sharing.node_subst state args (nat k) t
     (fun () -> incr calls; Ast.subst args (nat k) t) in
   let a=lifted leaf 1 0 in
   ignore (lifted leaf 2 0); ignore (lifted leaf 1 1);
   require "nonadjacent lift with amount and depth" (lifted leaf 1 0 == a && !calls=3);
   let arg=literal 7 in
   let b=substituted leaf [arg] 2 in
   ignore (substituted leaf [literal 8] 2); ignore (substituted leaf [arg] 1);
   require "nonadjacent subst with arguments and depth"
     (substituted leaf [arg] 2 == b && !calls=6);
   require "lift at the closedness cutoff" (lifted leaf 1 3 == leaf && !calls=6));
 let shared=Rocq_tApp(Rocq_tVar(name 2),[leaf;leaf]) in
 begin match TemplateSyntaxSharing.shared_lift (nat 1) Datatypes.O shared with
 |Rocq_tApp(_,[a;b])->require "shared transformed children" (a==b)
 |_->failwith "syntax sharing: shape"
 end;
 let result=Syntax_sharing.with_scope(fun()->
  let argument=literal 8 in
  let a=TemplateSyntaxSharing.shared_subst [argument] Datatypes.O shared in
  let b=TemplateSyntaxSharing.shared_subst [argument] Datatypes.O shared in
  require "scoped results agree" (same a b);
  require "scoped result sharing" (a==b);
  let z=TemplateSyntaxSharing.shared_lift Datatypes.O (nat 17) shared in
  require "identity lifting preserves original" (z==shared);a) in
 require "scope releases state" (!(Syntax_sharing.active)=None);
 (try Syntax_sharing.with_scope(fun()->raise Exit) with Exit->());
 require "exception releases state" (!(Syntax_sharing.active)=None);
 Gc.full_major();require "result survives cache lifetime" (same result (Ast.subst [literal 8] Datatypes.O shared));
 Printf.printf "PASS syntax sharing (%d exact-operation, binder, DAG and scope checks)\n%!" !checks

let () =
  let open Syntax_sharing in
  let x = Rocq_tRel (nat 4) and y = Rocq_tRel (nat 5) in
  let visits = ref 0 in
  let check () =
    require "distinct indices" (not (compare_terms x y (fun () -> incr visits; false))) in
  let empty () = require "comparison scope cleared" (Term_pairs.length comparisons = 0) in
  check (); empty ();
  with_scope (fun () ->
    check (); with_scope check;
    require "comparison reused" (!visits = if verify_comparisons then 3 else 2);
    require "comparison answer" (same x x && not (same x y)));
  empty ();
  (try with_scope (fun () -> check (); raise Exit) with Exit -> ());
  empty ();
  with_scope (fun () ->
    (try ignore (compare_terms x y (fun () -> raise Exit)) with Exit -> ());
    empty (); check ());
  empty ()

let () =
  let check = TemplateLNKernelTyping.CastCheck.check in
  Stdlib.List.iter (fun t ->
    require "cast check agrees with term_forall" (check t = TemplateContract.cast_free t))
    (atoms @ shapes);
  let rec diamond n t =
    if n = 0 then t else diamond (n-1) (Rocq_tProd (binder,t,t)) in
  let large = diamond 45 sort in
  require "cast-free shared subtree" (check large);
  require "cast after shared subtree"
    (not (check (Rocq_tProd (binder,large,Rocq_tCast (sort,BasicAst.Cast,sort)))))

let () =
  let module K = TemplateLNKernelTyping.TemplateLNKernelTyping in
  let ctor = Rocq_tConstruct (ind,Datatypes.O,[]) in
  let ind_type = Rocq_tInd (ind,[]) in
  let context = [Env.vass binder sort] in
  let ctor_type = Rocq_tProd (binder,sort,ind_type) in
  let constructor = { Env.cstr_name = name 1; Env.cstr_args = context;
    Env.cstr_indices = []; Env.cstr_type = ctor_type; Env.cstr_arity = nat 1 } in
  let body = { Env.ind_name = name 0; Env.ind_indices = []; Env.ind_sort = Universes.Sort.type1;
    Env.ind_type = sort; Env.ind_kelim = Universes.IntoAny; Env.ind_ctors = [constructor];
    Env.ind_projs = []; Env.ind_relevance = BasicAst.Relevant } in
  let block = { Env.ind_finite = BasicAst.Finite; Env.ind_npars = Datatypes.O;
    Env.ind_npars_rec = Datatypes.O; Env.ind_params = []; Env.ind_bodies = [body];
    Env.ind_universes = Universes.Monomorphic_ctx; Env.ind_variance = None } in
  let declarations = [key 0,Env.InductiveDecl block] in
  let valid_instance _ _ = true in
  let eligible = K.original_guard_input_preserved declarations valid_instance in
  let rec diamond depth term =
    if depth = 0 then term else diamond (depth - 1) (Rocq_tProd (binder,term,term)) in
  let fix term = Rocq_tFix ([def ctor_type term 0],Datatypes.O) in
  let large = diamond 45 sort in
  let stable = fix (Rocq_tLambda (binder,sort,Rocq_tApp (ctor,[rel 0]))) in
  require "LN fixture constructor eta-expands"
    (not (K.original_view_unchanged declarations valid_instance ctor));
  require "LN gate shares cast-free terms" (eligible large);
  require "LN gate shares unchanged recursive blocks" (eligible (diamond 45 stable));
  require "LN gate permits eta-expansion outside recursive blocks"
    (eligible (Rocq_tProd (binder,large,ctor)));
  require "LN gate declines eta-expansion inside recursive blocks"
    (not (eligible (fix ctor)));
  require "LN gate declines a cast inside a recursive block"
    (not (eligible (fix (Rocq_tCast (ctor,BasicAst.Cast,ctor_type)))));
  let retro = Environment.Retroknowledge.empty in
  let universes = TemplateConversion.template_environment_universes_with false
    Universes.UnivConstraintSet.empty retro TemplateConversion.template_empty_summary in
  let guard _ _ _ = false in
  let policy = TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.Rocq_ln_only guard in
  let rec applications depth term =
    if depth = 0 then term else applications (depth - 1) (Rocq_tApp (rel 0,[term;term])) in
  let fn_type = Rocq_tProd (binder,sort,Rocq_tProd (binder,sort,sort)) in
  let term = Rocq_tLambda (binder,fn_type,applications 45 (Rocq_tSort Universes.Sort.type0)) in
  Syntax_sharing.with_scope (fun () -> Whnf_memo.with_scope (fun () ->
    let inferred = K.infer_original_with_policy [] universes policy
      (fun _ -> true) valid_instance guard [] term in
    require "LN inference shares repeated spine arguments"
      (match inferred.Partial.value (Obj.repr ()) with Some _ -> true | None -> false)))
