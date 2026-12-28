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
 let graph=Rocq_tLambda(binder,polymorphic,
     Rocq_tLetIn(binder,polymorphic,sort,Rocq_tApp(polymorphic,[polymorphic;rel 0]))) in
 Syntax_sharing.with_scope(fun () -> Stdlib.List.iter (fun u ->
   let check t = require "DAG instance/reference"
     (same (TemplateSyntaxSharing.shared_instance u t) (Ast.subst_instance_constr u t)) in
   Stdlib.List.iter check (graph::atoms@shapes);
   for _=1 to 100 do check(term 3) done)
   [[universe];[universe_variable];[];[universe]]);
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

(* Fuel counts collisions after the initial slot. A hit on the last
   permitted probe must not build or insert another representative. *)
let () =
  let stored = ref 1 and input = ref 1 and other = ref 2 in
  let next i = (i+1) land 3 in
  let never _ = failwith "unexpected insertion or construction" in
  let get = function 3 -> Some other | 0 -> Some stored | _ -> None in
  let same a b = !a = !b in
  let find = Recent_intern.local_search same get never next input 3 in
  require "local collision stops at zero" (find 0 () == input);
  require "local last slot hit after wrap" (find 1 () == stored);
  let probe = Ln_replay_policy.AppSpine.probe get next (same input) in
  require "application collision stops at zero"
    (probe (fun () -> input) never 3 0 == input);
  require "application last slot hit after wrap"
    (probe never never 3 1 == stored);
  let miss i = if i = 3 then Some other else None in
  let put i x = require "insert in wrapped slot" (i=0); x in
  require "local insert at zero remaining fuel"
    (Recent_intern.local_search same miss (fun i x () -> put i x)
       next input 3 1 () == input);
  require "application insert at zero remaining fuel"
    (Ln_replay_policy.AppSpine.probe miss next (same input)
       (fun () -> input) put 3 1 == input)

(* Adversarial collisions, growth, nested scopes and release on an
   exception. The integer references are distinct even at equal keys. *)
let () =
  let intern = Local_intern.create ~hash:(fun _ -> 17)
    ~same:(fun a b -> !a = !b) ~outside:Fun.id in
  let old = Array.init 1500 (fun i -> ref i) in
  let fresh i = ref (Sys.opaque_identity i) in
  let test () =
    Array.iter (fun x -> assert (intern x == x)) old;
    Local_intern.with_scope (fun () ->
      Array.iteri (fun i x ->
        let y = fresh i in
        let hit = intern y in
        assert (hit == (if Local_intern.enabled then x else y))) old);
    raise Exit in
  (try Local_intern.with_scope test with Exit -> ());
  let other = fresh 0 in
  assert (intern other == other);
  Local_intern.with_scope (fun () -> assert (intern other == other));
  Printf.printf "PASS declaration-local interning\n%!"

(* Test both sides of the cutoff and the end of the substitution vector.
   Open arguments must be lifted, even when they are shared elsewhere. *)
let () =
  let open Ast in
  let check k args t =
    require "simultaneous substitution agrees with Ast.subst"
      (same (TemplateSyntaxSharing.shared_subst args (nat k) t)
            (Ast.subst args (nat k) t)) in
  let arg = Rocq_tApp (rel 2, [rel 0; rel 1]) in
  let args = Stdlib.List.init 70 (fun n -> if n mod 2 = 0 then arg else rel n) in
  Syntax_sharing.with_scope (fun () ->
    Stdlib.List.iter (fun k ->
      Stdlib.List.iter (fun xs ->
        let n = Stdlib.List.length xs in
        let child = Rocq_tApp (rel (k+1), [rel 0; rel k; rel (k+n); rel (k+n+1)]) in
        let t = Rocq_tLambda (binder, child, Rocq_tProd (binder,child,child)) in
        check k xs t;
        check k xs (rel (k+n));
        check k xs (rel (max 0 (k+n-1))))
        [[]; [arg]; [rel 1; arg]; args; Stdlib.List.rev args])
      [0;1;2;31;64;511;512;1025]);
  (try Syntax_sharing.within_inst args (fun () -> raise Exit) with Exit -> ());
  require "instantiation scope released" (!Syntax_sharing.traversing = None);
  Printf.printf "PASS simultaneous instantiation\n%!"

(* Renaming a supported root must not open a table. An unsupported
   root still maps free names, including beneath shared binders. *)
let () =
  let module K = TemplateLNKernelReadback.TemplateLNKernelReadback in
  let calls = ref 0 in
  let scope run = incr calls; Ln_renaming_memo.with_renaming run in
  let child = Rocq_tApp (rel 0, [rel 1]) in
  let term = Rocq_tLambda (binder,rel 0,child) in
  let shift i = Datatypes.S i in
  Syntax_sharing.with_state (fun state ->
    require "supported root reuses syntax without a table"
      (K.rename_root state scope shift (nat 1) term == term && !calls=0);
    require "free root opens one rename table"
      (same (K.rename_root state scope shift (nat 0) term)
            (K.map_free shift (nat 0) term) && !calls=1));
  let x = rel 0 and y = rel 1 in
  let check = !Whnf_memo.check in
  Fun.protect ~finally:(fun () -> Whnf_memo.check := check) (fun () ->
    Whnf_memo.check := false;
    Ln_renaming_memo.with_renaming (fun () ->
      let visit = Ln_renaming_memo.share () Datatypes.O x in
      (try ignore (visit (fun () -> raise Exit)) with Exit -> ());
      require "interrupted renaming does not publish" (visit (fun () -> y) == y);
      require "completed renaming hits" (visit (fun () -> failwith "miss") == y);
      Whnf_memo.check := true;
      let seen=ref false in
      require "audited renaming recomputes"
        (visit (fun () -> seen:=true; y) == y && !seen)))

(* In the LN encoding, older names shift even when the abstracted name
   is absent. Compare whole terms, including shared children occurring
   under different local cutoffs, with the original free-name maps. *)
let () =
  let module K = TemplateLNKernelReadback.TemplateLNKernelReadback in
  let check size t =
    let n = nat size in
    let shift i = if PeanoNat.Nat.leb i n then i else Nat.add (nat 3) i in
    require "LN abstraction/reference"
      (same (K.abstract_binder n t) (K.map_free (K.abstract_name n) Datatypes.O t));
    require "LN weakening/reference"
      (same (K.weaken n (nat 3) t) (K.map_free shift Datatypes.O t));
    require "LN abstract/open"
      (same (K.abstract_binder n (K.open_binder n t)) t);
    let depth = nat 2 in
    require "LN opening/reference"
      (same (K.open_binders_at n (nat 3) depth t)
        (K.map_free (K.open_telescope_name n (nat 3)) depth t));
    require "LN closing/reference"
      (same (K.close_at n depth t) (K.map_free (K.relative_index n) depth t)) in
  Whnf_memo.with_scope (fun () ->
    Syntax_sharing.with_scope (fun () ->
      let shared = Rocq_tApp (rel 1025, [rel 512; rel 513; rel 1024]) in
      Stdlib.List.iter (fun k ->
        let depth = nat k and n = nat 1026 in
        require "LN deep cutoff/reference"
          (same (K.close_at n depth shared)
             (K.map_free (K.relative_index n) depth shared)))
        [0;511;512;513;1024;1025;512;511;0];
      Stdlib.List.iter (fun size ->
        let older = Rocq_tApp (rel size, [rel 0; rel size]) in
        let mixed = Rocq_tLambda (binder, older,
          Rocq_tApp (rel (size+2), [older; rel 0; rel (size+3)])) in
        Stdlib.List.iter (check size) (older :: mixed :: shapes);
        for _ = 1 to 30 do check size (term 3) done)
        [0;1;2;31;64;511;512;1025]));
  Printf.printf "PASS LN abstraction, weakening and indexed renaming\n%!"

(* Canonical identity is scoped to one declaration. Deserializing also
   copies children, so these checks do not assume physical interning of
   input nodes. Hash collisions must still go through exact equality. *)
let () =
  let copy (x : Ast.term) : Ast.term =
    Marshal.from_string (Marshal.to_string x []) 0 in
  let in_scope f = Whnf_memo.with_scope (fun () ->
    match !Whnf_memo.active with None -> assert false | Some s -> f s) in
  let shared = Rocq_tApp (rel 3, [rel 0; rel 2]) in
  let root = Rocq_tLambda (binder, shared, shared) in
  let duplicate = copy root in
  require "independent input" (root != duplicate);
  in_scope (fun s ->
    let id = Whnf_memo.term_id s in
    let first = id root in
    require "empty index" (first = 0);
    require "nested scope" (in_scope (fun inner ->
      inner == s && Whnf_memo.term_id inner duplicate = first));
    let samples = root :: duplicate :: shapes @
      Stdlib.List.init 75 (fun _ -> term 3) in
    Stdlib.List.iter (fun a ->
      let n = id a in
      require "copied syntax ID" (n = id (copy a));
      Stdlib.List.iter (fun b ->
        require "ID iff exact syntax" ((n = id b) = same a b)) samples) samples;
    for k = 0 to 4095 do ignore (id (rel k)) done;
    require "stable after growth" (id duplicate = first);
    require "different nodes" (id shared <> first));
  (try in_scope (fun s -> ignore (Whnf_memo.term_id s shared); raise Exit)
   with Exit -> ());
  require "scope released" (!Whnf_memo.active = None);
  in_scope (fun s -> require "fresh namespace" (Whnf_memo.term_id s shared = 0));
  Printf.printf "PASS canonical syntax IDs, growth and scope isolation\n%!"

(* Exercise cache keys through independent roots and independent arguments.
   Different cutoffs, bodies and substitution arguments must still miss. *)
let () = if Syntax_sharing.canonical_ids then
  let copy (x : Ast.term) : Ast.term =
    Marshal.from_string (Marshal.to_string x []) 0 in
  let body = Rocq_tApp (rel 2, [rel 0; rel 1]) in
  let arg = Rocq_tApp (rel 1, [rel 2]) in
  let calls = ref 0 in
  let compute () = incr calls; body in
  Whnf_memo.with_scope (fun () ->
    Syntax_sharing.with_state (fun state ->
      let lift k t = ignore (Syntax_sharing.cached_lift state (nat 1) (nat k) t compute) in
      lift 1 body; lift 1 (copy body);
      require "copied lift key" (!calls = 1);
      lift 2 body; lift 1 arg;
      require "distinct lift keys" (!calls = 3);
      let subst t a = ignore (Syntax_sharing.cached_subst state [a] Datatypes.O t compute) in
      subst body arg; subst (copy body) (copy arg);
      require "copied substitution key" (!calls = 4);
      subst body body; subst arg arg;
      require "distinct substitution keys" (!calls = 6);
      let args = [arg] in
      Syntax_sharing.within_inst args (fun () ->
        let node k t = ignore (Syntax_sharing.inst_node state args (nat k) t compute) in
        node 1 body; node 1 (copy body); node 2 body;
        (* Direct IDs can differ across equal copies. This table uses
           physical equality whenever it hashes by direct ID. *)
        let expected = if Local_intern.inline_ids then 9 else 8 in
        require "copied recursive substitution key" (!calls = expected))));
  Printf.printf "PASS canonical lift and substitution keys\n%!"

let () = if Syntax_sharing.canonical_ids then
  Whnf_memo.with_scope (fun () ->
    let t = Rocq_tApp (rel 2, [rel 0; rel 1]) in
    let u : Ast.term = Marshal.from_string (Marshal.to_string t []) 0 in
    Syntax_sharing.remaining := 1;
    require "interrupted probe is a miss" (not (Syntax_sharing.same_node t u));
    require "reference unaffected" (same t u);
    require "probe state restored" (not !Syntax_sharing.probing);
    Syntax_sharing.remaining := 100;
    require "retry after interrupted probe" (Syntax_sharing.same_node t u))

(* Insertion-time IDs belong to one table. Slot indices can move or be
   reused, whereas a previously issued number must never change meaning. *)
let () =
  if Local_intern.enabled then begin
    let test limit =
      let intern, id = Local_intern.numbered_table ~limit ~hash:(fun _ -> 17)
        ~same:(fun (a : int ref) b -> !a = !b) ~outside:Fun.id in
      let x = ref 0 in
      require "no ID outside arena" (id x < 0);
      let first = ref (-1) in
      (try Local_intern.with_scope (fun () ->
        require "retained original" (intern x == x);
        first := id x;
        require "fresh ID at insertion" (!first = 0);
        require "hit reuses representative" (intern (ref 0) == x);
        require "hit reuses number" (id (ref 0) = !first);
        for i = 1 to 900 do
          let node = intern (ref i) in
          require "collision did not merge" (!node = i && id node = i)
        done;
        require "stable on growth, fresh on eviction"
          (if limit > 1024 then id x = !first else id x > 900);
        raise Exit) with Exit -> ());
      require "released on exception" (id x < 0);
      Local_intern.with_scope (fun () -> require "no reuse across scopes" (id x > 900))
    in
    test 1024; test 2048
  end;
  if Local_intern.numbered then
    Syntax_sharing.with_state (fun state ->
      let id = Syntax_sharing.intern_id in
      let a = Rocq_tApp (rel 2, [rel 0; rel 1]) in
      let b = Rocq_tApp (rel 2, [rel 0; rel 1]) in
      let c = Rocq_tApp (rel 2, [rel 0; rel 2]) in
      require "construction IDs" (id a >= 0 && id a = id b && id a <> id c);
      let copy : Ast.term = Marshal.from_string (Marshal.to_string a []) 0 in
      require "imported root" (id copy >= 0 && same copy a);
      let args = [rel 3] and calls = ref 0 in
      Syntax_sharing.within_inst args (fun () ->
        let run t k =
          ignore (Syntax_sharing.inst_node state args (nat k) t
            (fun () -> incr calls; t)) in
        run a 511; run b 511; run c 511; run a 512; run a 513;
        run a 512; run a 0; run a 511;
        require "packed and deep keys" (!calls = 5)));
  Printf.printf "PASS insertion IDs, collisions, growth, eviction and deep cutoffs\n%!"

(* The high bits survive serialization. Even a colliding imported
   ticket must not let us reuse the result of a different node. *)
let () =
  if Local_intern.inline_ids then begin
    let id = Syntax_sharing.intern_id in
    let make i = Rocq_tApp (rel 3, [rel i; rel 0]) in
    let outside = make 7 in
    require "unnumbered outside" (id outside = -1);
    let first = Syntax_sharing.with_state (fun state ->
      let x = make 7 and y = make 8 in
      require "ticket on construction" (id x >= 0 && id y >= 0 && id x <> id y);
      require "interning preserves ticket" (make 7 == x && id (make 7) = id x);
      require "ticket independent syntax" (same outside x);
      let duplicate : Ast.term = Marshal.from_string (Marshal.to_string x []) 0 in
      require "serialized ticket" (id duplicate = id x && duplicate != x);
      let calls = ref 0 and args = [rel 1] in
      Syntax_sharing.within_inst args (fun () ->
        let run t k =
          let result = Syntax_sharing.inst_node state args (nat k) t
              (fun () -> incr calls; t) in
          require "ticket is only a hash" (result == t) in
        run x 0; run x 0; run y 0; run duplicate 0;
        run outside 0; run x 511; run x 512; run x 513; run x 513;
        require "checked hits, copies, fallback and deep cutoffs" (!calls = 7));
      x) in
    require "direct read outside scope" (id first >= 0);
    Syntax_sharing.with_state (fun _ ->
      let fresh = make 7 in
      require "scope-independent meaning" (same fresh first && id fresh <> id first));
    Printf.printf "PASS inline IDs, copies, fallback and deep cutoffs\n%!"
  end

let () =
  if Syntax_sharing.direct_inst && Syntax_sharing.native_inst then
    Syntax_sharing.with_state (fun state ->
      let open Ast in
      let x = Rocq_tApp (rel 2,[rel 1]) in
      let copy = Marshal.from_string (Marshal.to_string x []) 0 in
      let a = [rel 1] and b = [rel 2] in
      let ask args k subject compute =
        Syntax_sharing.inst_node state args (nat k) subject compute in
      let scope = Syntax_sharing.within_inst in
      let miss () = failwith "direct substitution lost completed answer" in
      let ax = rel 21 and bx = rel 22 and other = rel 23 in
      scope a (fun () ->
        (try ignore (ask a 0 x (fun () -> raise Exit)); assert false with Exit -> ());
        let r = ask a 0 x (fun () ->
          require "nested copy" (ask a 0 copy (fun () -> other) == other);
          ax) in
        require "recursive collision" (r == ax && ask a 0 x miss == ax);
        require "same ticket, different source" (ask a 0 copy miss == other);
        require "colliding depth" (ask a 128 copy (fun () -> bx) == bx);
        require "different depth preserved" (ask a 0 copy miss == other);
        scope b (fun () ->
          require "nested arguments" (ask b 0 copy (fun () -> bx) == bx));
        require "restored arguments" (ask a 0 copy (fun () -> other) == other));
      scope a (fun () ->
        require "completed entry across traversals" (ask a 0 copy miss == other));
      for n = 1 to 3000 do
        let args = [rel (n mod 5)] in
        scope args (fun () ->
          let arg = Stdlib.List.hd args in
          require "fresh owner after growth" (ask args 0 x (fun () -> arg) == arg);
          require "exact hit after growth" (ask args 0 x miss == arg))
      done;
      require "adaptive growth" (Array.length state.direct.cutoffs > 128);
      Printf.printf "PASS direct substitution collisions, recursion, growth and scopes\n%!")

(* Exercise the extracted selector with the real lifting operation and
   count calls. Equal results alone would not detect unnecessary lifts. *)
let () =
  let open Ast in
  let closed = Rocq_tLambda (binder, sort, rel 0) in
  let noncanonical = Rocq_tApp (closed, []) in
  let free = Rocq_tLambda (binder, sort, rel 1) in
  let args = [closed; free; noncanonical; rel 0; closed] in
  let check k i =
    let calls = ref 0 in
    let lift a = incr calls; Ast.lift (nat k) O a in
    let answer = Syntax_sharing.inst_rel args (nat k) (nat i)
      (fun j -> Rocq_tRel j) lift in
    require "argument insertion agrees with subst"
      (same answer (Ast.subst args (nat k) (rel i)));
    let selected = if i < k then None else Stdlib.List.nth_opt args (i-k) in
    match selected with
    | None -> require "unselected variable" (!calls = 0)
    | Some a ->
        let direct = Syntax_sharing.native_inst && Syntax_sharing.direct_args &&
          (k = 0 || Ast.closedn O a) in
        if direct then require "direct argument identity" (answer == a);
        require "only lift open arguments beneath binders"
          (!calls = (if direct then 0 else 1)) in
  Syntax_sharing.with_scope (fun () ->
    Syntax_sharing.within_inst args (fun () ->
      Stdlib.List.iter (fun k ->
        for i = Stdlib.max 0 (k-1) to k+6 do check k i done)
        [0;1;2;31;511;512;1025]));
  let never _ = failwith "unexpected argument inspection" in
  require "no closedness probe at root"
    (Ln_replay_policy.inst_select 1 (fun _ -> free) 0 0 rel never never == free);
  require "bound index ignores vector"
    (same (Ln_replay_policy.inst_select 1 never 3 2 rel never never) (rel 2));
  Printf.printf "PASS direct and lifted substitution arguments\n%!"

(* Compare the extracted array and shifted-variable paths with Ast.subst,
   including a displaced loose variable and an open non-variable argument. *)
let () =
  let module S = Syntax_sharing in
  let module T = TemplateSyntaxSharing in
  let args = [rel 0; rel 1022; rel 1023; Rocq_tLambda (binder,sort,rel 1); sort] in
  let check state k i =
    let source = rel i and depth = nat k in
    let index = match source with Rocq_tRel j -> j | _ -> assert false in
    let actual = T.syntax_inst_rel_witness state args depth source index in
    require "relative lookup vs substitution" (same actual (Ast.subst args depth source)) in
  S.with_state (fun state ->
    S.within_inst args (fun () ->
      Stdlib.List.iter (fun k ->
        for i = Stdlib.max 0 (k-1) to k+6 do check state k i done;
        check state k 1100) [0;1;2;61;62;63;1023;1024];
      (* The source is only a rebuilding hint. A mismatching index or
         different vector must not select from the active traversal. *)
      require "relative hint mismatch"
        (same (T.syntax_inst_rel_witness state args Datatypes.O (rel 2) Datatypes.O) (rel 0));
      require "other substitution vector"
        (same (T.syntax_inst_rel_witness state [sort] Datatypes.O (rel 0) Datatypes.O) sort);
      if S.memo_reads && S.native_inst then (
        let tr = Stdlib.Option.get !(S.traversing) in
        tr.reads <- 0; check state 2 1; require "bound index reads nothing" (tr.reads=0);
        check state 2 4; require "relative lookup records offset" (tr.reads=4);
        check state 2 85; require "loose index saturates reads" (tr.reads=(-1)))));
  let variable = Universes.Universe.make (Universes.Level.Rocq_lvar Datatypes.O,Datatypes.O) in
  let polymorphic = Rocq_tConst(key 7,[variable]) in
  Stdlib.List.iter (fun t ->
    require "inert universe leaf" (S.instance_inert t);
    require "inert universe substitution" (same (Ast.subst_instance_constr [universe] t) t))
    [rel 2; Rocq_tVar(name 1); Rocq_tConst(key 7,[]); Rocq_tInd(ind,[]);
     Rocq_tConstruct(ind,nat 1,[])];
  require "empty assignment still acts on a level variable"
    (not (S.instance_inert polymorphic) &&
     not (same (T.shared_instance [] polymorphic) polymorphic));
  print_endline "PASS relative lookup and universe-invariant leaves"

(* Compare the extracted deferred reader with one substitution per
   argument. Count requests to distinguish batching from mere equality. *)
let () =
  let module P = TemplateConversionPartial.TemplatePartial in
  let prod body = Rocq_tProd (binder,sort,body) in
  let rec products n t = if n=0 then t else products (n-1) (prod t) in
  let mixed = Rocq_tApp (rel 2,[rel 0;rel 1;rel 4]) in
  let input = [Rocq_tApp (rel 3,[]);Rocq_tApp (Rocq_tApp (rel 2,[sort]),[rel 0]);rel 1] in
  let rec expose = function
    | Rocq_tCast (t,_,_) -> expose t
    | Rocq_tLetIn (_,a,_,t) -> expose (Ast.subst [a] Datatypes.O t)
    | Rocq_tVar _ -> None
    | t -> Some t in
  let rec eager ty = function
    | [] -> Some ty
    | a::rest ->
        match expose ty with
        | Some (Rocq_tProd (_,_,body)) -> eager (Ast.subst [a] Datatypes.O body) rest
        | _ -> None in
  let run ty args =
    let requests = ref 0 in
    let rec execute = function
      | PFix.Rocq_o_ret v -> v
      | PFix.Rocq_o_rec (TemplateConversionPartial.Rocq_request_whnf (_,t),k) ->
          incr requests; execute (k (Obj.repr (expose t)))
      | _ -> failwith "unexpected type reader action" in
    let answer = execute (P.p_apply_type P.call_whnf [] ty args) in
    require "delayed product spine"
      (match answer,eager ty args with
       | Some x,Some y -> same x y | None,None -> true | _ -> false);
    !requests in
  Syntax_sharing.with_scope (fun () ->
    let n = run (products 3 mixed) input in
    require "visible product skipped only in delayed mode"
      (n = if Syntax_sharing.delayed_spine then 0 else 3);
    let custom _ _ = P.lift_option None in
    require "custom head still sees products"
      (match P.p_apply_type custom [] (prod sort) [sort] with
       | PFix.Rocq_o_ret None -> true | _ -> false);
    ignore (run (prod (rel 0)) [prod (rel 0);rel 7]);
    ignore (run (prod (Rocq_tCast (prod (rel 1),BasicAst.Cast,sort))) input);
    ignore (run (prod (Rocq_tLetIn (binder,prod (rel 0),sort,rel 0))) [rel 1;rel 0]);
    ignore (run (prod (Rocq_tVar (name 9))) input);
    ignore (run (prod (rel 0)) [Rocq_tApp (sort,[])]);
    ignore (run (products 513 (rel 512)) (Stdlib.List.init 513 rel));
    for _=1 to 500 do
      let n = Random.State.int random 8 in
      let args = Stdlib.List.init (Random.State.int random 9) (fun _ -> term 2) in
      ignore (run (products n (term 2)) args)
    done);
  Printf.printf "PASS delayed product spines, head requests and failure\n%!"

let () =
  let open Ast in
  let open_term = Rocq_tLambda (binder,sort,Rocq_tApp (rel 3,[rel 2;rel 0])) in
  let nested = Rocq_tApp (Rocq_tApp (rel 2,[rel 1]),[sort]) in
  let empty = Rocq_tApp (rel 1,[]) in
  Syntax_sharing.with_state (fun state ->
    Stdlib.List.iter (fun k ->
      let cutoff = nat k in
      let check t =
        let r = TemplateSyntaxSharing.shared_subst [] cutoff t in
        require "empty substitution at depth" (same r (Ast.subst [] cutoff t)) in
      Stdlib.List.iter check [open_term; nested; empty; Rocq_tLambda (binder,sort,nested)];
      if Syntax_sharing.delayed_spine then
        require "skip canonical open normalization"
          (Syntax_sharing.subst state [] cutoff open_term
             (fun () -> failwith "traversed a canonical argument") == open_term))
      [0;1;2;512;1025]);
  Printf.printf "PASS empty substitution on open and noncanonical spines\n%!"

(* Interpret the remaining head request after suspension. Compare the
   result against eager substitution, including noncanonical applications. *)
let () =
  let open Ast in
  let lam b = Rocq_tLambda (binder,sort,b) in
  let app f args = Rocq_tApp (f,args) in
  let cast t = Rocq_tCast (t,BasicAst.Cast,sort) in
  let local a b = Rocq_tLetIn (binder,a,sort,b) in
  let rec expose fuel t =
    if fuel = 0 then failwith "unexpected reduction loop" else
    match t with
    | Rocq_tCast (x,_,_) -> expose (fuel-1) x
    | Rocq_tLetIn (_,a,_,b) -> expose (fuel-1) (Ast.subst [a] Datatypes.O b)
    | Rocq_tApp (Rocq_tLambda (_,_,b),a::rest) ->
        expose (fuel-1) (TemplateBetaSpine.beta_spine a [] b rest)
    | _ -> t in
  let request = function
    | PFix.Rocq_o_rec (TemplateConversionPartial.Rocq_request_whnf ([],t),_) -> t
    | _ -> failwith "expected a WHNF request" in
  let pending = [app (app (rel 2) [rel 1]) [rel 0];app (rel 1) [];rel 3] in
  let check s b =
    let t = request (DelayedReduction.suspend [] s b) in
    require "suspended branch" (same (expose 32 t) (expose 32 (Ast.subst s Datatypes.O b))) in
  let mixed = app (rel 1) [rel 0;rel 2;rel 4] in
  let redex = app (lam mixed) [rel 1] in
  let nested = cast (local (rel 0) (cast redex)) in
  Syntax_sharing.with_scope (fun () ->
    require "delay switch" (DelayedReduction.enabled () = Syntax_sharing.delayed_reduction);
    require "fused cast let and beta"
      (same (request (DelayedReduction.suspend [] pending nested))
         (expose 32 (Ast.subst pending Datatypes.O nested)));
    Stdlib.List.iter (fun s ->
      Stdlib.List.iter (check s)
        [mixed; redex; nested; lam nested; app (lam mixed) [];
         app (lam (lam mixed)) [rel 1;rel 0]; app (lam mixed) [rel 1;rel 0;sort]];
      for i=0 to 99 do
        let z = rel (i mod 9) in
        check s (local z (app (lam (cast (app z [rel 0; rel 2]))) [z]))
      done) [pending;[];[sort]];
    Stdlib.List.iter (fun args ->
      let b = lam (lam nested) in
      let t = request (DelayedReduction.beta [] sort [] b args) in
      require "suspended beta"
        (same (expose 32 t) (expose 32 (TemplateBetaSpine.beta_spine sort [] b args))))
      [ [];[rel 0];[rel 1;rel 2];pending ]);
  Printf.printf "PASS delayed beta, let, cast and branch substitutions\n%!"

(* Drive both case readers on the one-field Box declaration. Only WHNF
   requests may be answered by this test interpreter. *)
let () =
  let module P = TemplateConversionPartial in
  let module N = TemplateNestedKernelTests in
  let env = N.nested_env_positive in
  let box = {ind with inductive_mind=N.nested_env_box_kn} in
  let info = {ci with BasicAst.ci_ind=box;ci_npar=nat 1} in
  let motive = {predicate with pparams=[sort];pcontext=[binder];pinvert=None} in
  let branch = {bcontext=[binder];
    bbody=Rocq_tApp(Rocq_tLambda(binder,sort,rel 0),[rel 0])} in
  let ctor fields = Rocq_tApp(Rocq_tConstruct(box,nat 0,[]),sort::fields) in
  let run delayed compare fields branches =
    let us = {TemplateConversion.template_use_cumulativity=true;
      template_instance_compare=(fun _ _ -> compare);
      template_instance_mask=(fun _ -> None);template_sort_compare=(fun _ _ -> None);
      template_sort_leq=(fun _ _ -> None);template_quot_names=[];
      template_retroknowledge=env.Env.retroknowledge} in
    let requests = ref 0 in
    let rec interpret = function
      | PFix.Rocq_o_ret result -> result
      | PFix.Rocq_o_rec (P.Rocq_request_whnf ([],t),next) ->
          incr requests;
          if !requests = 2 then require "delayed branch skips the beta request"
            (match t with Rocq_tApp (Rocq_tLambda _,_) -> not delayed | _ -> delayed);
          let answer = match t with
            | Rocq_tApp (Rocq_tLambda (_,_,b),a::rest) ->
                TemplateBetaSpine.beta_spine a [] b rest
            | _ -> t in
          interpret (next (Obj.repr (Some answer)))
      | _ -> failwith "unexpected case request" in
    let subject = Rocq_tCase(info,motive,ctor fields,branches) in
    let step = if delayed then DelayedReduction.reduce else P.TemplatePartial.whnf_step in
    let result = interpret (step env.Env.declarations us [] subject) in
    result, !requests in
  Stdlib.List.iter (fun delayed ->
    let value = rel 7 in
    let result, requests = run delayed (Some true) [value] [branch] in
    require "selected case value" (match result with Some t -> same t value | None -> false);
    require "case request count" (requests = 2);
    let fail cmp fields branches =
      require "invalid case must stop before branch reduction"
        (run delayed cmp fields branches = (None,1)) in
    fail None [value] [branch];
    fail (Some false) [value] [branch];
    fail (Some true) [value] [];
    fail (Some true) [] [branch];
    fail (Some true) [value;value] [branch];
    fail (Some true) [value] [{branch with bcontext=[]}]) [false;true];
  Printf.printf "PASS delayed case selection, universe and field checks\n%!"

let () =
  let module P = Ln_replay_policy.AppSpine in
  let intern, probe = Local_intern.create_probed ~hash:(fun _ -> 17)
    ~same:(=) ~outside:(fun x -> x) in
  Local_intern.with_scope (fun () ->
    let builds = ref 0 in
    for i=0 to 999 do
      let fetch () = probe 17 ((=) i) (fun () -> incr builds; i) in
      require "application collision miss" (fetch () = i);
      require "application collision hit" (fetch () = i && intern i = i)
    done;
    if Local_intern.enabled then require "application deferred allocation" (!builds = 1000);
    let read = Array.get [|sort; rel 0; rel 1|] in
    let matches = P.matches_from (==) read 3 1 in
    require "application exact slice" (matches [read 1;read 2]);
    require "application length" (not (matches [read 1]) &&
      not (matches [read 1;read 2;sort]));
    require "application order" (not (matches [read 2;read 1]));
    Syntax_sharing.with_scope (fun () ->
      let c = Rocq_tConst(key 19,[]) in
      let heads = [c;Rocq_tInd(ind,[]);Rocq_tConstruct(ind,nat 0,[])] in
      let xs = [rel 1;Rocq_tApp(c,[rel 0;rel 1;rel 2]);sort;rel 0] in
      let subst args k input =
        let result=TemplateSyntaxSharing.shared_subst args (nat k) input in
        let expected=Ast.subst args (nat k) input in
        require "application exact substitution" (same result expected);
        require "application hash" (Syntax_sharing.hash result = Syntax_sharing.hash expected);
        require "application support"
          (Syntax_sharing.support_cutoff result = Syntax_sharing.support_cutoff expected)
      in
      Stdlib.List.iter (fun f ->
        let wide=Rocq_tApp(f,Stdlib.List.init 257 (fun i -> rel (i mod 6))) in
        let input=Rocq_tApp(f, xs @ [wide;Rocq_tApp(c,[]);rel 2048]) in
        Stdlib.List.iter (fun k ->
          Stdlib.List.iter (fun args -> subst args k input)
            [ [];[rel 0];[wide;rel 2;literal 103];[sort;c] ]) [0;1;3;513];
        for _=1 to 200 do
          subst [term 2;term 1] 0 (Rocq_tApp(f,[rel 1;term 2;term 3;rel 0]))
        done) heads;
      if Syntax_sharing.reuse_apps && Local_intern.enabled && not Local_intern.numbered then (
        let original=Rocq_tApp(c,xs) in
        let mapped=Rocq_tApp(c,Stdlib.List.map (fun _ -> sort) xs) in
        (try ignore (Syntax_sharing.map_rigid original c xs (fun x ->
          if x==sort then raise Exit else sort));
          failwith "application expected interruption" with Exit -> ());
        let again=Syntax_sharing.map_rigid original c xs (fun _ -> sort) in
        require "application reuse after interruption" (again == mapped))));
  print_endline "PASS application reuse, collisions, growth and nested substitution"

let () =
  let module S = Syntax_sharing in
  let compatible = Ln_replay_policy.SubstReads.compatible (==) (==) in
  let a = literal 170 and b = literal 171 and c = literal 172 in
  require "ignore an unread middle slot" (compatible 5 [a;b;c] [a;c;c]);
  require "different selected argument" (not (compatible 5 [a;b;c] [a;b;b]));
  require "length shifts loose variables" (not (compatible 0 [a] []));
  require "full read beyond machine word"
    (not (compatible (-1) (Stdlib.List.init 90 (fun _ -> a))
            (Stdlib.List.init 90 (fun i -> if i = 83 then b else a))));
  S.with_state (fun state ->
    let run args k source =
      let depth = nat k in
      let result = S.within_inst args (fun () ->
        TemplateSyntaxSharing.syntax_subst_witness state args depth source) in
      require "recorded substitution vs reference" (same result (Ast.subst args depth source));
      result in
    let child = Rocq_tApp (sort, [rel 0;rel 2]) in
    let source = Rocq_tLambda (binder,child,Rocq_tApp (rel 0,[rel 1;rel 3])) in
    let first = [a;b;c] and second = [a;c;c] in
    let abandon () = failwith "repeated substitution descended" in
    let result = run first 0 child in
    if S.memo_reads && S.native_inst then (
      S.within_inst second (fun () ->
        require "cross-traversal reuse" (S.substitution_node state second Datatypes.O
          child abandon == result));
      let bad = Rocq_tProj (proj, child) in
      S.within_inst second (fun () ->
        let tr = Stdlib.Option.get !(S.traversing) in
        tr.reads <- 2;
        (try ignore (S.substitution_node state second Datatypes.O bad (fun () ->
          S.read_position tr 9; raise Exit)); assert false with Exit -> ());
        require "restore after aborted computation" (tr.reads = 2)));
    ignore (run second 0 source);
    ignore (run [b;c;c] 0 source);
    ignore (run [b;c;a] 0 source);
    let far = Rocq_tApp (sort,[rel 83]) in
    for j=0 to 1 do
      ignore (run (Stdlib.List.init 90 (fun i -> if i=83 && j=1 then a else b)) 0 far)
    done;
    let terms = child :: source :: far :: shapes @ Stdlib.List.init 500 (fun _ -> term 4) in
    Stdlib.List.iter (fun t ->
      Stdlib.List.iter (fun k ->
        Stdlib.List.iter (fun s -> ignore (run s k t))
          [first;second;[a;c;rel 8];[b];[];[b;a;c]]) [0;1;2;513]) terms);
  print_endline "PASS substitution reads, sparse hits, binder depth, overflow and failure"

(* Test the conversion loop independently of the fallback, so an
   inconclusive shortcut cannot make positive test cases pass. *)
(* Boolean view of Fast.remember: a positive result is certified with its
   own key, and a stored entry counts as positive. *)
let remember_bool scope c fuel ctx t u run =
  match Ln_argument_memo.Fast.remember () () c fuel ctx t u
          (fun b -> if b then Some (scope, ((ctx,t),u)) else None) run with
  | Datatypes.Rocq_inl b -> b
  | Datatypes.Rocq_inr e -> Stdlib.Option.is_some e

let () =
  let module F = TemplateLNFastConversion.FastConversion in
  let us = {TemplateConversion.template_use_cumulativity=true;
    template_instance_compare=(fun x y -> Some (x=y));
    template_instance_mask=(fun _ -> None);template_sort_compare=(fun x y -> Some (x=y));
    template_sort_leq=(fun x y -> Some (x=y));template_quot_names=[];
    template_retroknowledge=TemplateNestedKernelTests.nested_env_positive.Env.retroknowledge} in
  let const i = Rocq_tConst(key i,[]) in
  let lam b = Rocq_tLambda(binder,sort,b) in
  let app f x = Rocq_tApp(f,[x]) in
  let prod a b = Rocq_tProd(binder,a,b) in
  let def i ty body height abbrev =
    key i,Env.ConstantDecl {Env.cst_type=ty; cst_body=body;
      cst_universes=Universes.Monomorphic_ctx; cst_relevance=BasicAst.Relevant;
      cst_quot=None; cst_height=nat height; cst_abbrev=abbrev; cst_opaque=false} in
  let fn = prod sort sort in
  let ds = [def 6 sort (Some (const 4)) 2 false;
            def 5 sort (Some (const 1)) 1 true;
            def 4 sort (Some (const 1)) 1 false;
            def 3 fn (Some (lam (rel 0))) 1 false;
            def 2 fn None 0 false; def 1 sort None 0 false; def 0 sort None 0 false] in
  let prefer _ _ = false in
  let run fuel ctx a b =
    let module M = Ln_argument_memo.Fast in
    F.Memo.deq F.native ds us prefer (M.start (M.create ()) 4096) (nat fuel) ctx a b in
  let yes label a b = require label (run 96 [] a b && run 96 [] b a) in
  let x = const 1 and alias = const 4 in
  let pr i = F.priority ds (const i) in
  require "opaque priority" (F.plan (pr 0) (pr 1) = F.Rocq_finish);
  require "left delta" (F.plan (pr 6) (pr 4) = F.Rocq_left_only);
  require "right delta" (F.plan (pr 6) (pr 5) = F.Rocq_right_only);
  require "delta tie" (F.plan (pr 4) (pr 3) = F.Rocq_both);
  (* A shared abbreviation that ignores its argument admits both routes.
     Check which comparison is requested first, independently of fallback. *)
  let abbrev = def 9 fn (Some (lam (const 0))) 1 true :: ds in
  let first_pair unfold_first =
    let seen = ref None in
    let record _ a b = seen := Some (a,b); true in
    require "shared abbreviation comparison"
      (F.Memo.lazy_delta F.native abbrev us (fun _ _ -> unfold_first) record []
        (app (const 9) alias) (app (const 9) x));
    match !seen with Some pair -> pair | None -> failwith "missing comparison"
  in
  let a,b = first_pair false in
  require "same abbreviation compares arguments first" (same a alias && same b x);
  let a,b = first_pair true in
  require "projection preference can unfold first" (same a (const 0) && same b (const 0));
  require "core retains delta" (same (F.Memo.whnf_core F.native ds us [] (app (lam (rel 0)) alias)) alias);
  let box field = app (Rocq_tConstruct(ind,nat 0,[])) field in
  let boxes = def 8 sort (Some (box (lam (rel 0)))) 1 false ::
              def 7 sort (Some (box alias)) 2 false :: ds in
  let project k = Rocq_tProj(proj,const k) in
  require "projection unfolds receiver and retains folded field"
    (same (F.Memo.whnf_core F.native boxes us [] (project 7)) alias);
  require "projection as application head"
    (same (F.Memo.whnf_core F.native boxes us [] (app (project 8) alias)) alias);
  require "one head at a time" (same (F.Memo.delta F.native ds us [] (const 6)) alias);
  require "bounded failure" (not (run 1 [] (const 6) x));
  require "different opaque constants" (not (run 96 [] (const 0) x));
  require "different arguments" (not (run 96 [] (app (const 2) (const 0)) (app (const 2) x)));
  yes "delta chain" (const 6) x;
  yes "beta after delta" (app (const 3) alias) x;
  yes "zeta" (Rocq_tLetIn(binder,alias,sort,rel 0)) x;
  yes "opaque head congruence" (app (const 2) alias) (app (const 2) x);
  yes "binder conversion" (lam (app (const 3) (rel 0))) (lam (rel 0));
  yes "product conversion" (prod alias (rel 0)) (prod x (rel 0));
  yes "function eta" (lam (app (const 2) (rel 0))) (const 2);
  (* Check the actual eta call, including binder extension and both
     orientations. A declined recursive call cannot complete the step. *)
  let f = const 2 in
  let expanded = lam (app f (rel 0)) in
  let seen = ref 0 in
  let body ctx a b =
    incr seen;
    Stdlib.List.length ctx = 1 && same a (app f (rel 0)) && same b a in
  require "eta sends body back to conversion"
    (F.eta ds us body [] expanded f && F.eta ds us body [] f expanded &&
     !seen = 2);
  require "eta preserves a decline"
    (not (F.eta ds us (fun _ _ _ -> false) [] expanded f));
  let irr = {binder with BasicAst.binder_relevance=BasicAst.Irrelevant} in
  let local = {TemplateBasicAst.decl_name=irr;decl_body=None;decl_type=sort} in
  require "irrelevant locals" (run 96 [local;local] (rel 0) (rel 1));
  (match Sys.getenv_opt "ROCQ4ALL_FAST_CONVERSION" with
   | None | Some "direct" ->
       require "direct conversion by default" Ln_argument_memo.direct_conversion
   | Some "1" ->
       require "scheduled conversion"
         (Ln_argument_memo.fast_conversion && not Ln_argument_memo.direct_conversion)
   | _ -> require "fast conversion disabled" (not Ln_argument_memo.fast_conversion));
  require "skip or succeed" (F.try_conversion ds us [] alias x = Ln_argument_memo.fast_conversion);
  require "decline on mismatch" (not (F.try_conversion ds us [] (const 0) x));
  if Ln_argument_memo.direct_conversion then begin
    let module M = Ln_argument_memo.Fast in
    let module T = TemplateLNKernelTyping.TemplateLNKernelTyping in
    let compute = app (const 3) x and value = box x in
    let wrap arg = app (Rocq_tInd(ind,[])) arg in
    let route a b = T.computed_spine (wrap a) (wrap b) in
    require "an applied constant opposite a numeral selects evaluation"
      (route compute (literal 0) && route (literal 0) compute);
    require "open computations stay on direct conversion"
      (not (route (app (const 3) (rel 0)) value) &&
       not (route value (app (const 3) (rel 0))));
    require "constructor fields select evaluation in either order"
      (route compute value && route value compute);
    require "inspect corresponding operands under a common constant"
      (route (app (const 2) value) (app (const 2) compute));
    require "different functions do not trigger nested evaluation"
      (not (route (app (const 1) value) (app (const 2) compute)));
    require "two computations alone do not trigger evaluation"
      (not (route (app (const 2) x) compute));
    require "different inductive heads do not trigger evaluation"
      (not (T.computed_spine (wrap compute)
        (app (Rocq_tInd({ind with inductive_ind=nat 1},[])) value)));
    require "the route cannot decide equality"
      (not (F.try_conversion ds us [] (wrap compute) (wrap value)));
    (* Cumulativity is directional. An answer for sorts or codomains
       must never count as equality for a later domain comparison. *)
    let module C = TemplateLNFastConversion.FastCumul in
    let low = Rocq_tSort Universes.Sort.Rocq_sProp in
    let high = sort in
    let le a b = Some (a=b || (a=Universes.Sort.Rocq_sProp && b=Universes.Sort.type1)) in
    let ordered = {us with TemplateConversion.template_sort_leq=le} in
    let hidden = def 11 high (Some (prod x low)) 2 false ::
                 def 12 high (Some high) 1 false ::
                 def 13 high (Some low) 2 false :: ds in
    let cum = C.try_cumul hidden ordered [] in
    let equal = F.try_conversion hidden ordered [] in
    Whnf_memo.with_scope (fun () ->
      require "sort inclusion" (cum low high);
      require "sort inclusion is directional" (not (cum high low));
      require "inclusion does not imply equality" (not (equal low high));
      require "unknown universe order declines"
        (not (C.try_cumul hidden {ordered with TemplateConversion.template_sort_leq=(fun _ _ -> None)} [] low high));
      require "products compare domains by equality" (cum (prod alias low) (prod x high));
      require "products reject a merely cumulative domain"
        (not (cum (prod low high) (prod high high)) &&
         not (cum (prod high high) (prod low high)));
      require "product equality is independent"
        (not (equal (prod alias low) (prod x high)));
      require "products reject reversed codomain" (not (cum (prod x high) (prod x low)));
      require "product relevance must agree"
        (not (cum (Rocq_tProd(irr,x,low)) (prod x high)));
      require "dependent codomain and nested inclusion"
        (cum (prod alias (prod (rel 0) low)) (prod x (prod (rel 0) high)));
      require "cumulativity exposes a hidden product" (cum (const 11) (prod x high));
      require "cumulativity exposes two hidden sorts" (cum (const 13) (const 12));
      require "cumulativity preserves reverse rejection" (not (cum (const 12) (const 13)));
      require "cumulativity reduces beta" (cum (app (lam low) x) high);
      require "cumulativity retains non-arity conversion" (cum alias x);
      require "bounded cumulative descent declines"
        (not (C.CumulMemo.leq TemplateLNFastConversion.FastConversion.native hidden ordered (M.start (M.create ()) 128) (nat 1) true []
                 (prod x low) (prod x high))));
    let fresh () = M.start (M.create ()) M.direct_capacity in
    let compare c depth t u =
      F.Memo.deq F.native ds us (F.ordering ds) c (nat depth) [] t u in
    let c = fresh () in
    require "alias converts" (compare c 8 alias x);
    let used = c.M.remaining in
    require "shallower sufficient depth reuses success"
      (compare c 4 alias x && c.M.remaining = used);
    require "shallow comparison cannot replay a deeper success"
      (not (compare c 0 alias x));
    let c = fresh () in
    let parent depth =
      let fuel = nat (depth - 1) in
      remember_bool (ds, us) c (Datatypes.S fuel) [] f x (fun () ->
        ignore (remember_bool (ds, us) c fuel [] (const 0) x (fun () -> false));
        true)
    in
    require "completed after failed sibling" (parent 2);
    let used = c.M.remaining in
    require "failed sibling contributes to depth" (parent 1 && c.M.remaining < used);
    let c = fresh () in
    let zero = Datatypes.O in
    let rec run fuel =
      remember_bool (ds, us) c fuel [] f x (fun () ->
        match fuel with Datatypes.O -> true | Datatypes.S n -> run n) in
    require "zero reached" (run (Datatypes.S zero));
    let left = c.M.remaining in
    require "fuel-dependent comparison stays exact"
      (run (nat 4) && c.M.remaining < left);
    let c = fresh () in
    let cut = try ignore (remember_bool (ds, us) c (nat 4) [] x alias
      (fun () -> raise Ln_argument_memo.Folded_limit)); false
      with Ln_argument_memo.Folded_limit -> true in
    require "exception restores parent without publishing a result"
      (cut && c.M.caller = None && c.M.required = 0 &&
       not (remember_bool (ds, us) c (nat 8) [] x alias (fun () -> false)));
    (* A projection wrapper can discard the receiver. Compare the
       operands before unfolding it, including under another binder. *)
    let wrapper = def 10 fn (Some (lam (Rocq_tProj(proj,rel 0)))) 1 false :: boxes in
    let lhs = app (const 10) alias and rhs = app (const 10) x in
    let seen = ref None in
    let visit _ a b = seen := Some (a,b); true in
    require "projection is eligible for unfolding" (F.prefer_projection wrapper lhs rhs);
    require "direct congruence" (F.Memo.lazy_delta F.native wrapper us (F.ordering wrapper) visit [] lhs rhs);
    require "direct mode compares projection arguments first"
      (match !seen with Some (a,b) -> same a alias && same b x | _ -> false);
    require "congruence under a binder" (F.try_conversion wrapper us [] (lam lhs) (lam rhs));
    let other_sort = Rocq_tSort Universes.Sort.Rocq_sProp in
    let with_sort answer =
      {us with TemplateConversion.template_sort_compare=(fun _ _ -> answer)} in
    require "sort comparison uses the universe comparator"
      (F.try_conversion ds (with_sort (Some true)) [] sort other_sort);
    require "sort comparison must receive a positive answer"
      (not (F.try_conversion ds (with_sort None) [] sort other_sort) &&
       not (F.try_conversion ds (with_sort (Some false)) [] sort other_sort));
    let compare_field _ a b = same a x && same b alias in
    require "retry exposes the selected field"
      (F.retry boxes us compare_field [] (project 7) alias);
    require "an unchanged retry does not recurse"
      (not (F.retry boxes us (fun _ _ _ -> true) [] x alias));
    Whnf_memo.with_scope (fun () ->
      require "cutoff declines" (not (M.attempt ds us false (fun _ -> raise Ln_argument_memo.Folded_limit)));
      require "success cannot accumulate unbounded failure credit"
        (M.attempt ds us false (fun c ->
           ignore (remember_bool (ds, us) c (nat 4) [] x x (fun () -> true));
           c.M.failures_left = M.failure_limit));
      require "next root still compares" (F.try_conversion ds us [] alias x);
      require "different environment cannot replay"
        (not (F.try_conversion [] us [] alias x)));
    let remaining = Ln_argument_memo.fast_remaining in
    Whnf_memo.with_scope (fun () ->
      require "direct comparisons start with a declaration allowance"
        (!remaining = Ln_argument_memo.fast_capacity);
      require "direct comparison succeeds" (F.try_conversion ds us [] alias x);
      let left = !remaining in
      require "direct comparison charged" (left < Ln_argument_memo.fast_capacity);
      Whnf_memo.with_scope (fun () ->
        require "nested direct attempt shares the allowance"
          (M.attempt ds us false (fun c -> c.M.remaining = left)));
      remaining := 0;
      require "exhaustion declines without running a new root"
        (not (M.attempt ds us false (fun _ -> failwith "ran an exhausted root"))));
    Whnf_memo.with_scope (fun () ->
      require "next declaration restores the direct allowance"
        (!remaining = Ln_argument_memo.fast_capacity && F.try_conversion ds us [] alias x))
  end else if Ln_argument_memo.fast_conversion then begin
    let module M = Ln_argument_memo.Fast in
    let probe () = F.try_conversion ds us [] alias x in
    let work () = !(Ln_argument_memo.fast_remaining) in
    Whnf_memo.with_scope (fun () ->
      require "first conversion has work" (probe ());
      let remaining = work () in
      require "comparison charged" (remaining < Ln_argument_memo.fast_capacity);
      Whnf_memo.with_scope (fun () ->
        require "nested scope replays comparison" (probe () && work () = remaining));
      let wrong = const 0 in
      require "distinct heads decline" (not (F.try_conversion ds us [] wrong x));
      let left = work () in
      require "replay of a decline" (not (F.try_conversion ds us [] wrong x) && work () = left);
      require "reverse pair is a different request"
        (not (F.try_conversion ds us [] x wrong) && work () < left);
      require "core is separate from delta"
        (same (F.Memo.whnf_core F.native ds us [] alias) alias && same (F.Memo.delta F.native ds us [] alias) x);
      let changed = def 4 sort None 0 false :: ds in
      require "different declarations cannot replay a positive comparison"
        (not (F.try_conversion changed us [] alias x));
      require "different declarations cannot replay delta" (same (F.Memo.delta F.native changed us [] alias) alias);
      require "restore original environment" (probe ());
      let left = work () in
      Whnf_memo.with_graph (ref 0) (fun () ->
        require "staging invalidates previous results" (probe () && work () < left));
      let left = work () in
      let other = { us with TemplateConversion.template_instance_mask = (fun _ -> None) } in
      require "return from staging" (probe () && work () < left);
      let left = work () in
      require "universe comparator participates in key"
        (F.try_conversion ds other [] alias x && work () < left);
      let c = M.start (M.create ()) 128 in
      let chain = const 6 in
      let check n = F.Memo.deq F.native ds us prefer c (nat n) [] chain x in
      require "decline at low fuel cannot poison later success" (not (check 1) && check 96);
      let lhs = rel 0 and rhs = rel 1 in
      let relevant = {local with TemplateBasicAst.decl_name=binder} in
      require "irrelevance is context dependent"
        (F.try_conversion ds us [local;local] lhs rhs &&
         not (F.try_conversion ds us [relevant;relevant] lhs rhs));
      let saved = !Whnf_memo.check in
      Fun.protect ~finally:(fun () -> Whnf_memo.check := saved) (fun () ->
        Whnf_memo.check := true;
        require "audit conversion and delta replay" (probe () && probe ()));
      (* Exercise exhaustion without relying on the number of hits. *)
      Ln_argument_memo.fast_remaining := 1;
      require "cutoff cannot return a partial answer"
        (not (F.try_conversion ds us [] (const 6) (const 1)));
      require "exhaustion declines" (work () = 0 && not (probe ())));
    Whnf_memo.with_scope (fun () ->
      require "next declaration has fresh allowance" (work () = Ln_argument_memo.fast_capacity);
      require "next declaration has fresh tables"
        (probe () && work () < Ln_argument_memo.fast_capacity))
  end;
  print_endline "PASS fast conversion, lazy delta, congruence, eta and fallback"
