(* Distributed under the terms of the MIT license. *)
(* Tables are scoped to one declaration. Substitution keys normally
   compare the full argument list. ROCQ4ALL_SUBST_READS=1 takes precedence
   over direct and numbered recursive memoization. It checks the source,
   depth, vector length and the arguments read by a completed subtree.
   SubstitutionReadReplay.replay_exact requires the recorded mask to cover
   those reads. The native traversal records and merges masks and relies
   on physical equality of immutable nodes to establish equality. *)
type 'a lift_entry = 'a * Datatypes.nat * Datatypes.nat * 'a
type 'a subst_entry = 'a * 'a list * Datatypes.nat * 'a
let hash term = Hashtbl.hash_param 12 64 term
(* The syntax equality function depends on this module. Whnf_memo
   installs the declaration-local lookup once both are initialized.
   Only distinct objects with the same hash need an ID comparison. *)
let canonical_ids = Sys.getenv_opt "ROCQ4ALL_CANONICAL_IDS" = Some "1"
let canonical_match : (Ast.term -> Ast.term -> bool) ref = ref (fun _ _ -> false)
(* Replaced by the metadata pass. Negative IDs always mean unavailable. *)
let intern_id (_ : Ast.term) = -1
let same_node x y =
  x == y || ((Local_intern.numbered || canonical_ids) && hash x = hash y &&
    ((Local_intern.numbered &&
      (let id = intern_id x in id >= 0 && id = intern_id y)) ||
      (canonical_ids && !canonical_match x y)))

(* Optional ID probes share a work allowance across a declaration.
   Abort only the lookup, never a reference comparison. An unfinished
   lookup cannot supply an ID or a cached answer. *)
exception Probe_limit
let probing = ref false
let remaining = ref 0
let charge () =
  if !remaining = 0 then raise Probe_limit else decr remaining
let probe run =
  if !remaining = 0 || !probing then false else
  begin
    probing := true;
    match charge (); run () with
    | result -> probing := false; result
    | exception Probe_limit -> probing := false; false
    | exception exn -> probing := false; raise exn
  end

module Instance_nodes = Hashtbl.Make (struct
  type t = Ast.term
  let equal a b = a == b
  let hash = hash
end)
type instance_cache = Ast.term Instance_nodes.t
(* A declaration owns one reusable direct cache. Slots are addressed by
   ticket (or cached hash for old input) and cutoff. Hits require the full
   substitution key, as in DirectSubstitutionReplay.replay_exact. A negative
   cutoff marks an empty slot. The initial filler is never an answer. *)
let direct_inst = Local_intern.inline_ids &&
  Sys.getenv_opt "ROCQ4ALL_DIRECT_INST" = Some "1"

type 'a direct_cache = {
  owners : 'a list array;
  subjects : 'a array;
  cutoffs : int array;
  results : 'a array;
  mutable writes_since_growth : int
}

let empty_direct = {
  owners=[||]; subjects=[||]; cutoffs=[||]; results=[||]; writes_since_growth=0
}

let make_direct size term = {
  owners=Array.make size []; subjects=Array.make size term;
  cutoffs=Array.make size (-1); results=Array.make size term;
  writes_since_growth=0
}

(* Entries live in a single declaration. The slot is only a hint.
   The source, depth and all inspected arguments are checked on a hit. *)
let memo_reads = Sys.getenv_opt "ROCQ4ALL_SUBST_READS" = Some "1"
type 'a cell = Vacant | Saved of 'a * int * 'a list * int * 'a
type 'a memo = { cells : 'a cell array; mutable stores : int }
let new_memo size = { cells=Array.make size Vacant; stores=0 }

type 'a state = {
  mutable memo : 'a memo;
  mutable direct : 'a direct_cache;
  mutable writes : int;
  closed_terms : (int, ('a * Datatypes.nat * bool) list) Hashtbl.t;
  supported_terms : (int, ('a * Datatypes.nat * bool) list) Hashtbl.t;
  instances : (Universes.Instance.t, instance_cache) Hashtbl.t;
  lifts : (int, (int * 'a lift_entry list)) Hashtbl.t;
  substs : (int, (int * 'a subst_entry list)) Hashtbl.t;
}
let equal_nat (a : Datatypes.nat) b = a = b
let same_argument x y = x == y || match x,y with
 | Ast.Rocq_tRel i,Ast.Rocq_tRel j -> equal_nat i j
 | _ -> same_node x y
let rec same_arguments xs ys = xs == ys || match xs,ys with
 | x::xs,y::ys -> same_argument x y && same_arguments xs ys
 | _ -> false
let remember state table h entry =
 if state.writes >= 131072 then begin
   Hashtbl.clear state.lifts;Hashtbl.clear state.substs;state.writes <- 0
 end;
 let count,bucket=match Hashtbl.find_opt table h with Some(n,b) when n<32 -> n,b | _ -> 0,[] in
 Hashtbl.replace table h (count+1,entry::bucket);state.writes <- state.writes+1
let lift state n k term compute =
 let h=Hashtbl.hash_param 20 80 (hash term,n,k) in
 let bucket=match Hashtbl.find_opt state.lifts h with None->[]|Some(_,b)->b in
 match Stdlib.List.find_opt (fun (t,n',k',_) -> equal_nat n n' && equal_nat k k' && same_node t term) bucket with
 | Some (_,_,_,result) -> result
 | None -> let result=compute () in remember state state.lifts h (term,n,k,result);result

(* Select a bucket using cached term hashes. Bound both walks so that
   nested binders and long substitutions do not make hashing expensive.
   The lookup below still checks the entire cutoff and argument list. *)
let mix a b = ((a * 65599) lxor b) land max_int
let rec cutoff_hash depth = function
 | Datatypes.O -> depth
 | Datatypes.S k -> if depth = 64 then depth else cutoff_hash (depth + 1) k
let rec argument_hash acc remaining = function
 | [] -> acc
 | _ when remaining = 0 -> acc
 | x :: xs -> argument_hash (mix acc (hash x)) (remaining - 1) xs
let subst_hash arguments k term =
 argument_hash (mix (hash term) (cutoff_hash 0 k)) 4 arguments

let subst state arguments k term compute =
 let h = subst_hash arguments k term in
 let bucket=match Hashtbl.find_opt state.substs h with None->[]|Some(_,b)->b in
 match Stdlib.List.find_opt (fun (t,s,k',_) -> equal_nat k k' && same_node t term && same_arguments arguments s) bucket with
 | Some (_,_,_,result) -> result
 | None -> let result=compute () in remember state state.substs h (term,arguments,k,result);result

(* Smart rebuilding. Only exact physical children/metadata are reused; in
   particular substitution still calls mkApps before this check. *)
let rec smart_map f = function
 | [] as xs -> xs
 | x::tail as xs ->
     let y=f x in let rest=smart_map f tail in
     if x == y && tail == rest then xs else y::rest
let smart_option f = function
 | None as x -> x
 | Some a as x -> let b=f a in if a == b then x else Some b
let smart_predicate wf wg p =
 let open Ast in
 let ps=smart_map wf p.pparams in let ret=wg p.preturn in
 let inv=smart_option (smart_map wf) p.pinvert in
 if ps == p.pparams && ret == p.preturn && inv == p.pinvert then p
 else { p with pparams=ps;preturn=ret;pinvert=inv }
let smart_def wf wg d =
 let open TemplateBasicAst in
 let ty=wf d.dtype in let body=wg d.dbody in
 if ty == d.dtype && body == d.dbody then d else {d with dtype=ty;dbody=body}
let smart_branch wf k b =
 let open Ast in
 let depth=Nat.add (Datatypes.length b.bcontext) k in
 let body=wf depth b.bbody in
 if body == b.bbody then b else {b with bbody=body}
let reuse_term old fresh =
 let open Ast in
 if old == fresh then old else
 let same = match old,fresh with
 | Rocq_tRel a,Rocq_tRel b -> equal_nat a b
 | Rocq_tVar a,Rocq_tVar b -> a == b
 | Rocq_tEvar (a,x),Rocq_tEvar (b,y) -> equal_nat a b && x == y
 | Rocq_tSort a,Rocq_tSort b -> a == b
 | Rocq_tCast(a,k,t),Rocq_tCast(b,k',u) -> a == b && k == k' && t == u
 | Rocq_tProd(n,a,b),Rocq_tProd(m,c,d)
 | Rocq_tLambda(n,a,b),Rocq_tLambda(m,c,d) -> n == m && a == c && b == d
 | Rocq_tLetIn(n,a,b,c),Rocq_tLetIn(m,d,e,f) -> n == m && a == d && b == e && c == f
 | Rocq_tApp(a,x),Rocq_tApp(b,y) -> a == b && x == y
 | Rocq_tConst(a,u),Rocq_tConst(b,v) -> a == b && u == v
 | Rocq_tInd(a,u),Rocq_tInd(b,v) -> a == b && u == v
 | Rocq_tConstruct(a,i,u),Rocq_tConstruct(b,j,v) -> a == b && equal_nat i j && u == v
 | Rocq_tCase(i,p,c,bs),Rocq_tCase(j,q,d,cs) -> i == j && p == q && c == d && bs == cs
 | Rocq_tProj(p,a),Rocq_tProj(q,b) -> p == q && a == b
 | Rocq_tFix(ds,i),Rocq_tFix(es,j)
 | Rocq_tCoFix(ds,i),Rocq_tCoFix(es,j) -> ds == es && equal_nat i j
 | Rocq_tInt a,Rocq_tInt b -> a == b
 | Rocq_tFloat a,Rocq_tFloat b -> a == b
 | Rocq_tString a,Rocq_tString b -> a == b
 | Rocq_tArray(u,x,d,t),Rocq_tArray(v,y,e,s) -> u == v && x == y && d == e && t == s
 | Rocq_tNat(i,n),Rocq_tNat(j,m) -> i == j && n == m
 | Rocq_tStr(n,p,x),Rocq_tStr(m,q,y) -> n == m && p == q && x == y
 | _ -> false in
 if same then old else fresh
let cacheable = function
 | Ast.Rocq_tEvar(_,[]) -> false
 | Ast.Rocq_tEvar _ | Ast.Rocq_tCast _ | Ast.Rocq_tProd _ | Ast.Rocq_tLambda _
 | Ast.Rocq_tLetIn _ | Ast.Rocq_tApp _ | Ast.Rocq_tCase _ | Ast.Rocq_tProj _
 | Ast.Rocq_tFix _ | Ast.Rocq_tCoFix _ | Ast.Rocq_tArray _ | Ast.Rocq_tStr _ -> true
 | _ -> false
(* Keep the unmodified computation on misses; atomic nodes avoid table overhead. *)
let cached_lift = lift
let cached_subst = subst
let lift state n k term compute =
 let compute () = reuse_term term (compute ()) in
 if cacheable term then cached_lift state n k term compute else compute ()
(* All recursive witness calls for one spine share this immutable argument
   vector. Keep the existing declaration memo at roots and outside a
   traversal. The exact cutoff is part of every recursive key. *)
let native_inst = Sys.getenv_opt "ROCQ4ALL_NATIVE_INST" <> Some "0"
let inst_audit = Sys.getenv_opt "ROCQ4ALL_INST_AUDIT" = Some "1"

module Inst_nodes = Hashtbl.Make (struct
  type t = Ast.term * int
  (* Inline tickets are hints, not authority. A deserialized DAG may
     contain tickets from another process. Keep a physical witness in
     the key, even when two tickets and cutoffs coincide. *)
  let equal (x,k) (y,j) = k = j &&
    (if Local_intern.inline_ids then x == y else same_node x y)
  let inst_hash (x,k) =
    let id = if Local_intern.inline_ids then intern_id x else -1 in
    let h = if id < 0 then hash x else id in
    (h lxor (k * 65599)) land max_int
  let hash = inst_hash
end)

module Indexed_nodes = Hashtbl.Make (struct
  type t = int
  let equal (i : int) j = i = j
  let key_hash i = i lxor (i lsr 9)
  let hash = key_hash
end)

type traversal = {
  indexed : Ast.term Indexed_nodes.t Lazy.t;
  source : Ast.term list;
  vector : Ast.term array Lazy.t;
  nodes : Ast.term Inst_nodes.t Lazy.t;
  mutable reads : int;
  mutable last : Datatypes.nat;
  mutable depth : int;
}

let traversing = ref None
let within_inst args run =
  if not native_inst then run () else
  let prev = !traversing in
  traversing := Some { reads=0; source=args; vector=lazy (Array.of_list args);
    indexed=lazy (Indexed_nodes.create 32); nodes=lazy (Inst_nodes.create 32); last=Datatypes.O; depth=0 };
  Fun.protect ~finally:(fun () -> traversing := prev) run

(* Every unary successor occupies a heap block, so even the longest
   representable chain fits a native integer. No narrowing or wrap. *)
let rec index_of_nat n = function
  | Datatypes.O -> n
  | Datatypes.S k -> index_of_nat (n+1) k

let depth_at tr k =
  if k == tr.last then tr.depth else
  let d = match k with
    | Datatypes.S j when j == tr.last -> tr.depth + 1
    | _ -> index_of_nat 0 k in
  tr.last <- k; tr.depth <- d; d

let rec drop_index n i = match i with
  | Datatypes.S j when n > 0 -> drop_index (n-1) j
  | _ -> i

(* Keep the sign bit free. Overflow selects all arguments, including
   indices beyond the word. The extracted comparison uses arithmetic shift. *)
let read_position tr j =
  if j >= Sys.int_size - 1 then tr.reads <- -1
  else tr.reads <- tr.reads lor (1 lsl j)

(* The template representation admits open arguments. Direct insertion
   therefore depends on the selected argument and the current cutoff.
   InstArgumentReplay.select_exact covers mixed vectors as well. *)
let direct_args = Sys.getenv_opt "ROCQ4ALL_DIRECT_ARGS" = Some "1"
let closed_argument a = Ast.closedn Datatypes.O a

let inst_rel args k i keep lift_arg =
  let reference () =
    let rec offset k i = match k,i with
      | Datatypes.O, _ -> Some (index_of_nat 0 i)
      | Datatypes.S k, Datatypes.S i -> offset k i
      | _ -> None in
    match offset k i with
    | None -> keep i
    | Some j ->
        match Stdlib.List.nth_opt args j with
        | Some a -> lift_arg a
        | None -> keep (drop_index (Stdlib.List.length args) i) in
  match !traversing with
  | Some tr when args == tr.source ->
      let cutoff = depth_at tr k and index = index_of_nat 0 i in
      if memo_reads && cutoff <= index then read_position tr (index-cutoff);
      let vec = Lazy.force tr.vector in
      (* Audit the selected branch and exact source argument before
         lifting. Comparing reconstructed terms structurally would expand
         shared DAGs and could cost exponentially more than the lookup. *)
      if inst_audit then begin
        let actual = Ln_replay_policy.inst_index (Array.length vec) (Array.get vec)
          cutoff index (fun j -> Error j) (fun x -> Ok x) in
        let rec check k i j = match k,i with
          | Datatypes.S k, Datatypes.S i -> check k i j
          | Datatypes.S _, Datatypes.O -> actual = Error index
          | Datatypes.O, _ ->
              let rec select xs i = match xs,i with
                | [], _ -> actual = Error (index_of_nat 0 (drop_index (Stdlib.List.length args) j))
                | x::_, Datatypes.O -> (match actual with Ok y -> x == y | _ -> false)
                | _::xs, Datatypes.S i -> select xs i in
              select args i in
        if not (check k i i) then failwith "native instantiation mismatch"
      end;
      let keep_index j = keep (drop_index (index-j) i) in
      if direct_args then
        Ln_replay_policy.inst_select (Array.length vec) (Array.get vec)
          cutoff index keep_index closed_argument lift_arg
      else
        Ln_replay_policy.inst_index (Array.length vec) (Array.get vec)
          cutoff index keep_index lift_arg
  | _ -> reference ()

let spill_node tr term depth compute =
  let key = term, depth in
  let table = Lazy.force tr.nodes in
  match Inst_nodes.find_opt table key with
  | Some result -> result
  | None ->
      let result = compute () in
      if Inst_nodes.length table >= 131072 then Inst_nodes.clear table;
      Inst_nodes.replace table key result;
      result

let direct_node state tr term depth compute =
  let slots =
    if Array.length state.direct.cutoffs = 0 then (
      state.direct <- make_direct 128 term);
    state.direct in
  let ticket = intern_id term in
  let index = if ticket < 0 then hash term else ticket in
  let key = index lxor (depth * 65599) in
  let i = key land (Array.length slots.cutoffs - 1) in
  let owner = slots.owners.(i) == tr.source in
  if Recent_intern.DirectSubst.hit owner (slots.subjects.(i) == term)
       depth slots.cutoffs.(i)
  then slots.results.(i)
  else if owner && slots.cutoffs.(i) >= 0 then
    (* Preserve sharing even when many DAG nodes map to the same slot. *)
    spill_node tr term depth compute
  else (
    let result = compute () in
    (* Recursion may have completed a colliding node or grown the cache.
       Keep that entry and spill this completed answer in either case. *)
    if slots != state.direct ||
       (slots.owners.(i) == tr.source && slots.cutoffs.(i) >= 0) then (
      let table = Lazy.force tr.nodes in
      if Inst_nodes.length table >= 131072 then Inst_nodes.clear table;
      Inst_nodes.replace table (term,depth) result)
    else (
      (* Grow on a completed miss only. A hit never triggers eviction. *)
      let size = Array.length slots.cutoffs in
      let slots =
        if size < 65536 && slots.writes_since_growth >= size * 4 then (
          let fresh = make_direct (size * 8) term in
          state.direct <- fresh; fresh)
        else slots in
      let i = key land (Array.length slots.cutoffs - 1) in
      slots.cutoffs.(i) <- -1;
      slots.owners.(i) <- tr.source;
      slots.subjects.(i) <- term;
      slots.results.(i) <- result;
      slots.cutoffs.(i) <- depth;
      if Array.length slots.cutoffs < 65536 then
        slots.writes_since_growth <- slots.writes_since_growth + 1);
    result)

let inst_node state args k term compute =
  match !traversing with
  | Some tr when args == tr.source ->
      let depth = depth_at tr k in
      if direct_inst then direct_node state tr term depth compute else
      let id = if Local_intern.numbered && depth < 512 then intern_id term else -1 in
      if id >= 0 && id <= max_int lsr 9 then (
        let key = (id lsl 9) lor depth in
        let table = Lazy.force tr.indexed in
        match Indexed_nodes.find_opt table key with
        | Some result -> result
        | None ->
            let result = compute () in
            if Indexed_nodes.length table >= 131072 then Indexed_nodes.clear table;
            Indexed_nodes.replace table key result;
            result
      ) else
      spill_node tr term depth compute
  | _ -> cached_subst state args k term compute

(* The term-metadata pass replaces this with the exact cached cutoff. *)
let support_cutoff (_ : Ast.term) = None

let delayed_spine = Sys.getenv_opt "ROCQ4ALL_DELAYED_SPINE" = Some "1"

(* EmptySpineReplay.canonical_exact covers open terms too. A missing
   cutoff can indicate a noncanonical application, which needs mkApps. *)
let subst state arguments k term compute =
 if delayed_spine && arguments == [] && Stdlib.Option.is_some (support_cutoff term)
 then term else
 let compute () = reuse_term term (within_inst arguments compute) in
 if cacheable term then cached_subst state arguments k term compute else compute ()

let new_state () = { memo=new_memo 0; direct=empty_direct; writes=0;closed_terms=Hashtbl.create 7;supported_terms=Hashtbl.create 7;instances=Hashtbl.create 7;lifts=Hashtbl.create 7;substs=Hashtbl.create 7 }
let active : Ast.term state option ref = ref None
(* The recursive term comparison visits shared subtrees along every
   incoming edge. Only reuse completed answers within the current scope.
   A hash collision never establishes equality of either operand. *)
module Term_pairs = Hashtbl.Make (struct
  type t = Ast.term * Ast.term
  let equal (x,y) (x',y') = x == x' && y == y'
  let pair_hash (x,y) = Hashtbl.hash (hash x, hash y)
  let hash = pair_hash
end)

let comparisons = Term_pairs.create 256
let verify_comparisons = Sys.getenv_opt "ROCQ4ALL_WHNF_MEMO_CHECK" = Some "1"

let compare_terms x y reference =
  if !probing then charge ();
  if x == y then true else
  match !active with
  | None -> reference ()
  | Some _ ->
    match Term_pairs.find_opt comparisons (x,y) with
    | Some answer ->
        if verify_comparisons && reference () <> answer then
          failwith "syntax sharing: term comparison mismatch";
        answer
    | None ->
        let answer = reference () in
        if Term_pairs.length comparisons >= 262144 then Term_pairs.clear comparisons;
        Term_pairs.replace comparisons (x,y) answer;
        answer

let with_scope run = match !active with
 | Some _ -> run ()
 | None ->
     active := Some (new_state ());
     Fun.protect ~finally:(fun () -> active := None; Term_pairs.clear comparisons) (fun () -> Local_intern.with_scope run)

let with_state run = with_scope (fun () -> match !active with Some state -> run state | None -> assert false)
let node_rel source i = match source with
 | Ast.Rocq_tRel old_i as original when equal_nat old_i i -> original
 | _ -> Ast.Rocq_tRel i
let node_var source v = match source with
 | Ast.Rocq_tVar old_v as original when old_v == v -> original
 | _ -> Ast.Rocq_tVar v
let node_evar source i args = match source with
 | Ast.Rocq_tEvar (old_i, old_args) as original when old_args == args && equal_nat old_i i -> original
 | _ -> Ast.Rocq_tEvar (i, args)
let node_sort source s = match source with
 | Ast.Rocq_tSort old_s as original when old_s == s -> original
 | _ -> Ast.Rocq_tSort s
let node_cast source v kind ty = match source with
 | Ast.Rocq_tCast (old_v, old_kind, old_ty) as original when old_v == v && old_kind == kind && old_ty == ty -> original
 | _ -> Ast.Rocq_tCast (v, kind, ty)
let node_prod source na ty body = match source with
 | Ast.Rocq_tProd (old_na, old_ty, old_body) as original when old_na == na && old_ty == ty && old_body == body -> original
 | _ -> Ast.Rocq_tProd (na, ty, body)
let node_lambda source na ty body = match source with
 | Ast.Rocq_tLambda (old_na, old_ty, old_body) as original when old_na == na && old_ty == ty && old_body == body -> original
 | _ -> Ast.Rocq_tLambda (na, ty, body)
let node_letin source na value ty body = match source with
 | Ast.Rocq_tLetIn (old_na, old_value, old_ty, old_body) as original when old_na == na && old_value == value && old_ty == ty && old_body == body -> original
 | _ -> Ast.Rocq_tLetIn (na, value, ty, body)
let node_app source f args = match source with
 | Ast.Rocq_tApp (old_f, old_args) as original when old_f == f && old_args == args -> original
 | _ -> Ast.Rocq_tApp (f, args)
let node_const source key u = match source with
 | Ast.Rocq_tConst (old_key, old_u) as original when old_key == key && old_u == u -> original
 | _ -> Ast.Rocq_tConst (key, u)
let node_ind source ind u = match source with
 | Ast.Rocq_tInd (old_ind, old_u) as original when old_ind == ind && old_u == u -> original
 | _ -> Ast.Rocq_tInd (ind, u)
let node_construct source ind i u = match source with
 | Ast.Rocq_tConstruct (old_ind, old_i, old_u) as original when old_ind == ind && old_u == u && equal_nat old_i i -> original
 | _ -> Ast.Rocq_tConstruct (ind, i, u)
let node_case source ci p value branches = match source with
 | Ast.Rocq_tCase (old_ci, old_p, old_value, old_branches) as original when old_ci == ci && old_p == p && old_value == value && old_branches == branches -> original
 | _ -> Ast.Rocq_tCase (ci, p, value, branches)
let node_proj source p value = match source with
 | Ast.Rocq_tProj (old_p, old_value) as original when old_p == p && old_value == value -> original
 | _ -> Ast.Rocq_tProj (p, value)
let node_fix source defs i = match source with
 | Ast.Rocq_tFix (old_defs, old_i) as original when old_defs == defs && equal_nat old_i i -> original
 | _ -> Ast.Rocq_tFix (defs, i)
let node_cofix source defs i = match source with
 | Ast.Rocq_tCoFix (old_defs, old_i) as original when old_defs == defs && equal_nat old_i i -> original
 | _ -> Ast.Rocq_tCoFix (defs, i)
let node_int source n = match source with
 | Ast.Rocq_tInt old_n as original when old_n == n -> original
 | _ -> Ast.Rocq_tInt n
let node_float source n = match source with
 | Ast.Rocq_tFloat old_n as original when old_n == n -> original
 | _ -> Ast.Rocq_tFloat n
let node_string source s = match source with
 | Ast.Rocq_tString old_s as original when old_s == s -> original
 | _ -> Ast.Rocq_tString s
let node_array source u values default ty = match source with
 | Ast.Rocq_tArray (old_u, old_values, old_default, old_ty) as original when old_u == u && old_values == values && old_default == default && old_ty == ty -> original
 | _ -> Ast.Rocq_tArray (u, values, default, ty)
let node_nat source ind n = match source with
 | Ast.Rocq_tNat (old_ind, old_n) as original when old_ind == ind && old_n == n -> original
 | _ -> Ast.Rocq_tNat (ind, n)
let node_apps source f args = match args with [] -> f | _ -> (match f with Ast.Rocq_tApp _ -> Ast.mkApps f args | _ -> node_app source f args)

let smart_node_rel = node_rel
let smart_node_var = node_var
let smart_node_evar = node_evar
let smart_node_sort = node_sort
let smart_node_cast = node_cast
let smart_node_prod = node_prod
let smart_node_lambda = node_lambda
let smart_node_letin = node_letin
let smart_node_app = node_app
let smart_node_apps = node_apps
let smart_node_const = node_const
let smart_node_ind = node_ind
let smart_node_construct = node_construct
let smart_node_case = node_case
let smart_node_proj = node_proj
let smart_node_fix = node_fix
let smart_node_cofix = node_cofix
let smart_node_array = node_array
let smart_node_nat = node_nat
let rec nat_hash acc = function Datatypes.O -> acc | Datatypes.S n -> nat_hash (acc+1) n
let rec node_hash depth t =
 let h x = Hashtbl.hash_param 8 32 x in
 let child x = if depth=0 then 0 else node_hash (depth-1) x in
 let args xs = Stdlib.List.fold_left (fun acc x -> mix acc (child x)) 0 xs in
 let open Ast in match t with
 | Rocq_tRel i -> mix 1 (nat_hash 0 i)
 | Rocq_tVar n -> mix 2 (h n)
 | Rocq_tSort u -> mix 3 (h u)
 | Rocq_tConst(k,u) -> mix (mix 4 (Declaration_index_cache.hash_name k)) (h u)
 | Rocq_tInd(i,u) -> mix (mix 5 (Declaration_index_cache.hash_name i.Kernames.inductive_mind)) (h (i.Kernames.inductive_ind,u))
 | Rocq_tConstruct(i,k,u) -> mix (mix 6 (Declaration_index_cache.hash_name i.Kernames.inductive_mind)) (h (i.Kernames.inductive_ind,k,u))
 | Rocq_tApp(f,xs) -> mix (mix 7 (child f)) (args xs)
 | Rocq_tProd(n,a,b) -> mix (mix 8 (child a)) (child b)
 | Rocq_tLambda(n,a,b) -> mix (mix 9 (child a)) (child b)
 | Rocq_tLetIn(n,a,b,c) -> mix (mix (mix 10 (child a)) (child b)) (child c)
 | Rocq_tCast(a,k,b) -> mix (mix 11 (child a)) (child b)
 | Rocq_tProj(p,a) -> mix (mix 12 (h p)) (child a)
 | Rocq_tCase(i,p,a,bs) -> mix (mix (mix 13 (child p.preturn)) (child a)) (Stdlib.List.fold_left(fun acc b->mix acc(child b.bbody)) 0 bs)
 | Rocq_tFix(ds,i) -> mix 14 (Stdlib.List.fold_left(fun acc d->mix acc(child d.TemplateBasicAst.dbody)) 0 ds)
 | Rocq_tCoFix(ds,i) -> mix 15 (Stdlib.List.fold_left(fun acc d->mix acc(child d.TemplateBasicAst.dbody)) 0 ds)
 | Rocq_tEvar(i,xs) -> mix (mix 16 (h i)) (args xs)
 | Rocq_tArray(u,x,d,a) -> mix (mix 17 (args x)) (mix (child d) (child a))
 | Rocq_tNat(i,n) -> mix (mix 18 (Declaration_index_cache.hash_name i.Kernames.inductive_mind)) (h n)
 | Rocq_tStr(_,p,x) -> mix (mix 19 (h p)) (child x)
 | _ -> h t
(* Select the assignment once per root. Each subterm lookup is then
   keyed solely by physical identity, including below binders. *)
let with_instance state u run =
  match Hashtbl.find_opt state.instances u with
  | Some cache -> run cache
  | None ->
      if Hashtbl.length state.instances >= 64 then Hashtbl.clear state.instances;
      let cache = Instance_nodes.create 32 in
      Hashtbl.add state.instances u cache;
      run cache

(* LNReplayInstances.instance_inert_exact. Test the reference's own
   universe list, since even an empty assignment acts on level variables. *)
let instance_inert = function
  | Ast.Rocq_tRel _ | Ast.Rocq_tVar _ | Ast.Rocq_tConst (_,[])
  | Ast.Rocq_tInd (_,[]) | Ast.Rocq_tConstruct (_,_,[]) -> true
  | _ -> false

let instance_node cache term compute =
  if instance_inert term then term else
  match Instance_nodes.find_opt cache term with
  | Some result -> result
  | None ->
      let result = compute () in
      if Instance_nodes.length cache >= 16384 then Instance_nodes.clear cache;
      Instance_nodes.replace cache term result;
      result

let closed state k term compute =
 (* The lifting callback may encounter an open argument. When the metadata
    already decides closedness at zero, re-reading it through Ast.closedn
    is cheaper than hashing the term and searching a second cache. *)
 if not (cacheable term) ||
    (direct_args && k == Datatypes.O && Stdlib.Option.is_some (support_cutoff term))
 then compute () else
 let hash=Hashtbl.hash_param 20 80 (hash term,k) in
 let bucket=match Hashtbl.find_opt state.closed_terms hash with None->[]|Some xs->xs in
 match Stdlib.List.find_opt(fun(t,j,_)->t==term && equal_nat j k) bucket with
 | Some(_,_,result) -> result
 | None -> let result=compute () in
   if Hashtbl.length state.closed_terms > 8192 then Hashtbl.clear state.closed_terms;
   Hashtbl.replace state.closed_terms hash ((term,k,result)::(if Stdlib.List.length bucket<16 then bucket else []));result

(* Recursive witnesses compute the same Ast.lift and Ast.subst as their
   roots. Share their completed results across non-adjacent DAG edges too.
   A known cutoff makes Ast.closedn constant in the size of the subtree.
   TemplateSyntaxSharing.syntax_closed_lift justifies the identity case. *)
let node_lift state n k term compute =
 match support_cutoff term with
 | Some _ when Ast.closedn k term -> term
 | _ -> if cacheable term then cached_lift state n k term compute else compute ()

(* Record reads while computing a miss. Nested hits must contribute their
   own reads to the enclosing computation. Same-traversal spill entries
   have no read record, so conservatively require the entire vector. *)
let dependency_node state tr term depth compute =
  if Array.length state.memo.cells = 0 then state.memo <- new_memo 128;
  let cache = state.memo in
  let key = hash term lxor (depth * 65599) in
  let i = key land (Array.length cache.cells - 1) in
  match cache.cells.(i) with
  | Saved (t,d,s,m,result) when t == term && d = depth &&
      Ln_replay_policy.SubstReads.compatible (==) (==) m s tr.source ->
      tr.reads <- tr.reads lor m;
      result
  | Saved (_,_,s,_,_) when s == tr.source ->
      tr.reads <- -1;
      spill_node tr term depth compute
  | _ ->
      let outer = tr.reads in
      tr.reads <- (match term with
        | Ast.Rocq_tApp _ | Ast.Rocq_tLambda _ | Ast.Rocq_tProd _
        | Ast.Rocq_tCast _ | Ast.Rocq_tLetIn _ | Ast.Rocq_tProj _ -> 0
        | _ -> -1);
      match compute () with
      | exception exn -> tr.reads <- outer; raise exn
      | result ->
          let m = tr.reads in
          tr.reads <- outer lor m;
          (* Recursive calls can grow the arena or occupy our slot.
             Don't lose the only copy of a completed DAG edge. *)
          if cache != state.memo ||
             (match cache.cells.(i) with Saved (_,_,s,_,_) -> s == tr.source
                                       | Vacant -> false) then (
            let table = Lazy.force tr.nodes in
            if Inst_nodes.length table >= 131072 then Inst_nodes.clear table;
            Inst_nodes.replace table (term,depth) result)
          else (
            let size = Array.length cache.cells in
            if size < 65536 && cache.stores >= size * 2 then
              state.memo <- new_memo (size * 8);
            let dst = state.memo in
            dst.cells.(key land (Array.length dst.cells - 1)) <-
              Saved (term,depth,tr.source,m,result);
            if Array.length dst.cells < 65536 then dst.stores <- dst.stores + 1);
          result

let substitution_node state args k term compute =
  match !traversing with
  | Some tr when memo_reads && args == tr.source ->
      dependency_node state tr term (depth_at tr k) compute
  | _ -> inst_node state args k term compute

let node_subst state args k term compute =
 if cacheable term then substitution_node state args k term compute else compute ()

(* Only nonempty spines whose rigid head survives substitution unchanged.
   A changed, nested or empty application can require mkApps flattening.
   Numbered mode owns a separate interner and keeps its usual path. *)
let reuse_apps = Sys.getenv_opt "ROCQ4ALL_REUSE_APPS" = Some "1"
let app_bound (_ : Ast.term) = -1
let relative_slot (_ : int) : Ast.term option = None

(* The policy only keeps an index unchanged or lowers it by the length
   of the vector. A missing table entry can reuse the original unary tail. *)
let keep_relative source index result =
  if index = result then source else
  match relative_slot (result + 1) with
  | Some t -> t
  | None ->
      match source with
      | Ast.Rocq_tRel i -> Ast.Rocq_tRel (drop_index (index-result) i)
      | _ -> assert false

let shifted_relative depth = function
  | Ast.Rocq_tRel _ as t ->
      let bound = app_bound t in
      if bound > 0 && bound < max_int - depth
      then relative_slot (bound + depth) else None
  | _ -> None

(* InstArgumentReplay.inst_at_exact covers both open and closed arguments.
   The bound is index + 1. Only the exact source vector of this traversal
   may use its array. Record the same read as inst_rel, including misses. *)
let select_relative lift fallback state args k source i =
  match !traversing, source with
  | Some tr, Ast.Rocq_tRel j when direct_args && args == tr.source && i == j
                               && not inst_audit ->
      let bound = app_bound source in
      if bound <= 0 || bound = max_int then fallback state args k source i else
      let index = bound - 1 and depth = depth_at tr k in
      if memo_reads && index >= depth then read_position tr (index-depth);
      let vec = Lazy.force tr.vector in
      Ln_replay_policy.inst_at Array.get vec (Array.length vec) depth index
        keep_relative source shifted_relative lift state k Datatypes.O
  | _ -> fallback state args k source i

let map_rigid (_ : Ast.term) f xs transform =
  Ast.mkApps f (smart_map transform xs)

let app_subst recurse state args k term compute =
 if not (reuse_apps && !Local_intern.active && not Local_intern.numbered && k == Datatypes.O)
 then node_subst state args k term compute else
 match term, !traversing with
 | Ast.Rocq_tApp (((Ast.Rocq_tConst _ | Ast.Rocq_tConstruct _ | Ast.Rocq_tInd _) as head),
                  (_::_ as xs)), Some tr when args == tr.source ->
    substitution_node state args k term (fun () ->
      map_rigid term head xs (fun x ->
        let bound = app_bound x in
        if bound = 0 then x else
        match x with
        | Ast.Rocq_tRel _ when bound > 0 && bound < max_int && not inst_audit ->
            let vec = Lazy.force tr.vector in
            if bound <= Array.length vec then (
              if memo_reads then read_position tr (bound-1);
              vec.(bound-1))
            else recurse state args k x
        | _ -> recurse state args k x))
 | _ -> node_subst state args k term compute

(* Pass the unapplied traversal through the summary lookup. Only an
   unknown summary needs to evaluate it at this depth and term. *)
let supported_by reference state k term =
 if not(cacheable term) then reference k term else
 let hash=Hashtbl.hash_param 20 80 (hash term,k) in
 let bucket=match Hashtbl.find_opt state.supported_terms hash with None->[]|Some xs->xs in
 match Stdlib.List.find_opt(fun(t,j,_)->t==term && equal_nat j k) bucket with
 | Some(_,_,result) -> result
 | None -> let result=reference k term in
   if Hashtbl.length state.supported_terms > 8192 then Hashtbl.clear state.supported_terms;
   Hashtbl.replace state.supported_terms hash ((term,k,result)::(if Stdlib.List.length bucket<16 then bucket else []));result

let supported state k term compute =
  supported_by (fun _ _ -> compute ()) state k term

(* Each traversal owns a fresh table. Immutable nodes are shared only by
   physical identity. A hash collision cannot supply another node's answer. *)
module Cast_nodes = Hashtbl.Make(struct
  type t = Ast.term
  let equal a b = a == b
  let hash t = hash t
end)
let with_cast_nodes run = run (Cast_nodes.create 32)
(* CastCheck.canonical_string applies only to expansions constructed
   by the runtime. In the unmodified representation all are explicit. *)
let deferred_literal (_ : Ast.term) = false
let cast_node nodes term compute =
  if deferred_literal term then true else
  match Cast_nodes.find_opt nodes term with
  | Some result -> result
  | None ->
    let result = compute () in
    Cast_nodes.add nodes term result;
    result

(* Extracted DelayedSpine.apply_pending is justified for call_whnf by
   DelayedSpineReplay.delayed_exact. A different head callback may observe
   products. Keep its exact sequence of calls via apply_eager. *)
let product_body = function
  | Ast.Rocq_tProd (_, _, body) -> Some body
  | _ -> None

let apply_type whnf bind ret subst head context body args =
  let module D = Ln_replay_policy.DelayedSpine in
  if delayed_spine && head == whnf then
    D.apply_pending product_body subst (head context) bind ret [] body args
  else
    D.apply_eager product_body subst (head context) bind ret body args

let delayed_reduction = Sys.getenv_opt "ROCQ4ALL_DELAYED_REDUCTION" = Some "1"
