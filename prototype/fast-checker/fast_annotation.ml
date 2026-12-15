(* One cache per annotation root. The global environment is fixed within
   amemo. A result from a different skeleton can be reused only for the same
   term and complete local context. *)
module Terms = Hashtbl.Make (struct
  type t = Ast.term
  let equal a b = a == b
  let hash = Ast.cached_hash
end)

module Requests = Hashtbl.Make (struct
  type t = int * Ast.term
  let equal (i,a) (j,b) = i = j && a == b
  let hash (i,t) = i * 65599 lxor Ast.cached_hash t
end)

type t = {
  identity : bool Terms.t;
  answers : Ast.term Requests.t;
  contexts : Whnf_memo.scope Lazy.t;
}

(* Translation only interns contexts. Avoid allocating the full weak-head
   answer table for every annotation root. *)
let context_index () = lazy Whnf_memo.{
  environments = []; contexts = Declarations.create 16; next_context = 0;
  front = Array.make front_size ([], 0); front_position = 0;
  answers = Requests.create 1 }

let context_id index = function
  | [] -> 0
  | ctx -> Whnf_memo.context (Lazy.force index) ctx

let create () =
  { identity = Terms.create 32; answers = Requests.create 32;
    contexts = context_index () }

(* These atoms are returned as-is by step_annotate. An application is also
   unchanged when its spine is canonical and every child is unchanged.
   In particular, encoded projections have a variable head and cannot pass. *)
let rec unchanged cache = function
  | Ast.Rocq_tRel _ | Ast.Rocq_tSort _ | Ast.Rocq_tConst _ | Ast.Rocq_tInd _
  | Ast.Rocq_tConstruct _ | Ast.Rocq_tNat _ -> true
  | Ast.Rocq_tApp (_,_,f,xs) as term ->
      (match Terms.find_opt cache.identity term with
       | Some b -> b
       | None ->
           let b = xs <> [] && (match f with Ast.Rocq_tApp _ -> false | _ -> true) &&
             unchanged cache f &&
             Stdlib.List.for_all (unchanged cache) xs in
           Terms.add cache.identity term b;
           b)
  | _ -> false

let key cache ctx term =
  context_id cache.contexts ctx, term
let find cache key = Requests.find_opt cache.answers key
let add cache key result = Requests.replace cache.answers key result

(* Read the low bits of an expression or context stamp directly. Only the
   hash is bounded. Equality still checks every digit of wide sparse IDs. *)
let stamp_hash stamp =
  let rec digits acc bit = function
    | BinNums.Rocq_xH -> acc lor bit
    | _ when bit = 0 -> acc
    | BinNums.Rocq_xI p -> digits (acc lor bit) (bit lsl 1) p
    | BinNums.Rocq_xO p -> digits acc (bit lsl 1) p
  in digits 0 1 stamp land max_int

(* The extracted evaluator threads annotation results forward exactly once
   within a root. Keep the two original stamp keys and first-result policy. *)
module Annotations = Hashtbl.Make (struct
  type t = BinNums.positive * BinNums.positive
  let equal (a,b) (c,d) = (a == c || a = c) && (b == d || b = d)
  let hash (context, stamp) = (65599 * stamp_hash context) lxor stamp_hash stamp
end)
