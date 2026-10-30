(* Distributed under the terms of the MIT license. *)
(** * PROTOTYPE (lazy port, WP-B2): extraction of the benchmark drivers

    THROWAWAY BENCHMARK HARNESS ONLY.  Unverified glue, outside every
    proof and outside the theories.  This is NOT the checker's extraction
    (WP-E2, done elsewhere and reconciled separately); nothing here is
    meant to be reused by it.

    The directives are il2's (proof-lazy-vm-compute/il2/extract/Extract.v
    at 726cc743, lines 103-160 and 235-260, copied verbatim below between
    the markers), so the old and the new driver run on the same numerals
    ([nat], [positive], [N], [Z] as OCaml [int]) and the thunks are
    OCaml's [Lazy.t].  One change: the thunk's ghost is kept (no
    [Extraction Implicit ILLazyMachine.Tthunk [1]]), since the weak-head
    readback reads it.  Primitive types of [Ast.term] (never built by any
    row) are realised as [unit]-like stubs: see the end. *)
From Stdlib Require Import ZArith List Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ExtrOcamlNatInt ExtrOcamlZInt.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Import Ast AstUtils.
From IL2 Require Import Thunk ILLazyMachine.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts.
From MetaRocq.LazyLegacy Require Import TemplateConversionFuel TemplateConversionEngine.
From MetaRocq.Lazy Require Import LazyEngine ValueEngine ValueDriver.
From MetaRocq.LazyBench Require Import BenchProblems BenchAll.

Extract Inductive Equations.Init.sigma => "( * )" ["(,)"].
Extract Constant Equations.Init.pr1 => "fst".
Extract Constant Equations.Init.pr2 => "snd".
Extraction Inline Equations.Init.pr1 Equations.Init.pr2.

(* ---- begin il2 Extract.v:103-160 (numerals, bytes) ---- *)
(* numerals on int, beyond ExtrOcamlNatInt / ExtrOcamlZInt, and those two
   files' realisations again with [int] annotations: an unannotated
   [fun x y -> if x = y ...] or [Stdlib.max] is compiled as OCaml's
   polymorphic comparison ([caml_equal], [caml_lessthan], ...), not as an
   integer comparison. *)
Extract Inlined Constant Nat.add => "(+)".
Extract Inlined Constant Nat.mul => "( * )".
Extract Constant Nat.sub => "(fun (n : int) (m : int) -> if n <= m then 0 else n - m)".
Extract Constant Nat.pred => "(fun (n : int) -> if n <= 0 then 0 else n - 1)".
Extract Inlined Constant Nat.max => "(fun (n : int) (m : int) -> if n >= m then n else m)".
Extract Inlined Constant Nat.min => "(fun (n : int) (m : int) -> if n <= m then n else m)".
Extract Inlined Constant Nat.leb => "(fun (n : int) (m : int) -> n <= m)".
Extract Inlined Constant Nat.ltb => "(fun (n : int) (m : int) -> n < m)".
Extract Inlined Constant Nat.eqb => "(fun (n : int) (m : int) -> n = m)".
Extract Constant Nat.compare =>
  "(fun (n : int) (m : int) -> if n = m then Eq else if n < m then Lt else Gt)".

(* the same for Corelib's [Init.Nat] (a different constant from Stdlib's
   [PeanoNat.Nat.*], which [Include]s a copy of it) *)
Extract Inlined Constant Init.Nat.add => "(+)".
Extract Inlined Constant Init.Nat.mul => "( * )".
Extract Constant Init.Nat.sub => "(fun (n : int) (m : int) -> if n <= m then 0 else n - m)".
Extract Constant Init.Nat.pred => "(fun (n : int) -> if n <= 0 then 0 else n - 1)".
Extract Inlined Constant Init.Nat.max => "(fun (n : int) (m : int) -> if n >= m then n else m)".
Extract Inlined Constant Init.Nat.min => "(fun (n : int) (m : int) -> if n <= m then n else m)".
Extract Inlined Constant Init.Nat.leb => "(fun (n : int) (m : int) -> n <= m)".
Extract Inlined Constant Init.Nat.ltb => "(fun (n : int) (m : int) -> n < m)".
Extract Inlined Constant Init.Nat.eqb => "(fun (n : int) (m : int) -> n = m)".
Extract Constant Init.Nat.compare =>
  "(fun (n : int) (m : int) -> if n = m then Eq else if n < m then Lt else Gt)".

(* R7c (C47): the numerals' match realisations of ExtrOcamlNatInt and
   ExtrOcamlZInt again, with the branch functions applied [@inlined]:
   extraction applies the realisation to the branches as lambdas, and a
   branch whose body refers to an enclosing recursive function (every
   fuel match of the tree evaluator) is otherwise compiled as a closure
   allocated at every call.  The attribute is an inlining request; the
   OCaml semantics of the realisation is unchanged. *)
Extract Inductive nat => "int" [ "0" "Stdlib.Int.succ" ]
  "(fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))".
Extract Inductive positive => "int" [ "(fun p->1+2*p)" "(fun p->2*p)" "1" ]
  "(fun f2p1 f2p f1 p -> if p<=1 then (f1[@inlined]) () else if p mod 2 = 0 then (f2p[@inlined]) (p/2) else (f2p1[@inlined]) (p/2))".
Extract Inductive N => "int" [ "0" "" ]
  "(fun f0 fp n -> if n=0 then (f0[@inlined]) () else (fp[@inlined]) n)".
Extract Inductive Z => "int" [ "0" "" "(~-)" ]
  "(fun f0 fp fn z -> if z=0 then (f0[@inlined]) () else if z>0 then (fp[@inlined]) z else (fn[@inlined]) (-z))".

(* positive, N, Z as int (ExtrOcamlZInt's inductive directives, above) *)
Extract Inlined Constant Pos.to_nat => "(fun (p : int) -> p)".
Extract Inlined Constant Pos.of_succ_nat => "Stdlib.Int.succ".
Extract Inlined Constant Pos.eqb => "(fun (p : int) (q : int) -> p = q)".
Extract Inlined Constant Pos.eq_dec => "(fun (p : int) (q : int) -> p = q)".
Extract Constant Pos.pred => "(fun (p : int) -> if p <= 1 then 1 else p - 1)".
Extract Constant Pos.sub => "(fun (p : int) (q : int) -> if p <= q then 1 else p - q)".
Extract Constant Pos.min => "(fun (p : int) (q : int) -> if p <= q then p else q)".
Extract Constant Pos.max => "(fun (p : int) (q : int) -> if p >= q then p else q)".
Extract Constant Pos.compare =>
  "(fun (p : int) (q : int) -> if p = q then Eq else if p < q then Lt else Gt)".
Extract Constant Pos.compare_cont =>
  "(fun c (p : int) (q : int) -> if p = q then c else if p < q then Lt else Gt)".
Extract Inlined Constant PosDef.Pos.succ => "Stdlib.Int.succ".
Extract Inlined Constant PosDef.Pos.add => "(+)".
Extract Inlined Constant PosDef.Pos.mul => "( * )".
Extract Constant PosDef.Pos.compare =>
  "(fun (p : int) (q : int) -> if p = q then Eq else if p < q then Lt else Gt)".
Extract Constant PosDef.Pos.compare_cont =>
  "(fun c (p : int) (q : int) -> if p = q then c else if p < q then Lt else Gt)".
Extract Inlined Constant PosDef.Pos.eqb => "(fun (p : int) (q : int) -> p = q)".
Extract Constant N.pred => "(fun (n : int) -> if n <= 0 then 0 else n - 1)".
Extract Constant N.sub => "(fun (n : int) (m : int) -> if n <= m then 0 else n - m)".
Extract Constant N.min => "(fun (n : int) (m : int) -> if n <= m then n else m)".
Extract Constant N.max => "(fun (n : int) (m : int) -> if n >= m then n else m)".
Extract Constant N.compare =>
  "(fun (n : int) (m : int) -> if n = m then Eq else if n < m then Lt else Gt)".
Extract Inlined Constant N.eqb => "(fun (n : int) (m : int) -> n = m)".
Extract Constant Z.min => "(fun (n : int) (m : int) -> if n <= m then n else m)".
Extract Constant Z.max => "(fun (n : int) (m : int) -> if n >= m then n else m)".
Extract Constant Z.compare =>
  "(fun (n : int) (m : int) -> if n = m then Eq else if n < m then Lt else Gt)".
Extract Inlined Constant Z.eqb => "(fun (n : int) (m : int) -> n = m)".
Extract Inlined Constant Z.leb => "(fun (n : int) (m : int) -> n <= m)".
Extract Inlined Constant Z.ltb => "(fun (n : int) (m : int) -> n < m)".
Extract Inlined Constant Z.eq_dec => "(fun (n : int) (m : int) -> n = m)".

(* bytes: [Byte.byte] is an OCaml variant of 256 constant constructors
   x00 .. xff, represented as the immediates 0 .. 255 in that order;
   [ByteCompare.to_N] maps x_k to k, so both functions below compute
   [N.eqb]/[N.compare] of [to_N] on those integers *)
Extract Inlined Constant ByteCompare.eqb => "(fun (x : Byte.byte) (y : Byte.byte) -> x == y)".
Extract Constant ByteCompare.compare =>
  "(fun (x : Byte.byte) (y : Byte.byte) -> let x = (Obj.magic x : int) and y = (Obj.magic y : int) in if x = y then Eq else if x < y then Lt else Gt)".

(* ---- end il2 Extract.v numerals ---- *)

(* ---- begin il2 Extract.v:235-260 (thunks), ghost kept ---- *)
(* M2b (R7b, C41): the sealed suspensions ([Thunk.THUNK], il2/theories/Thunk.v)
   as OCaml's [Lazy.t].  The carrier is realised as an inductive (its
   constructor is [delay], its match is [Lazy.force]), so the extracted
   types agree everywhere and no [Obj.magic] bridge can arise; the three
   operations are realised directly ([pure] allocates no closure).
   Trusted: OCaml's [Lazy] contract — [Lazy.force (lazy e)] evaluates [e]
   at most once and returns its value thereafter, [Lazy.force
   (Lazy.from_val v)] is [v]; [Lazy.Undefined] (re-entrant forcing) is
   unreachable because the extracted evaluator builds no cyclic value
   (the global slots are built by dependency prefix).  R8b (C75): [delay]
   is [lazy (f ())], not [Lazy.from_fun f]: the latter allocates through
   a C call ([Obj.new_block]); flambda turns the former, applied to the
   extracted literal [fun _ -> e], into one closure and an inline block
   allocation (il2/bench/RESULTS.md, R8b C75). *)
(* R7c (trigger R7c-1): a thunk's ghost data (its global tag, payload
   code and environment) is an ordinary field that the evaluator never
   reads; it is dropped from the extracted value.  The extractor's
   SafeImplicits check (on by default) refuses any extracted code that
   would use it, so erasing it cannot change what the code computes;
   thunkseal checks that this directive is present. *)
(* WP-B2: NOT [Extraction Implicit ILLazyMachine.Tthunk [1]]: the weak-head
   readback [trbw] reads a thunk's ghost code and environment, so it is kept. *)

Extract Inductive Thunk.Thunk.thunk_ => "Lazy.t" ["Lazy.from_fun"] "(fun k t -> k (fun () -> Lazy.force t))".
Extract Inlined Constant Thunk.Thunk.delay => "(fun f -> lazy (f ()))".
Extract Inlined Constant Thunk.Thunk.force => "Lazy.force".
Extract Inlined Constant Thunk.Thunk.pure => "Lazy.from_val".

(* ---- end il2 Extract.v thunks ---- *)

(* WP-V1: names compared physically first, as Rocq's kernel does
   ([Names.KerName.equal]/[compare] test [==] before the structure):
   [bytestring.String.compare]/[eqb] answer at once on physically equal
   strings, otherwise walk them exactly as the extracted Rocq code does.
   Same answers (physical equality implies structural equality); applied
   to EVERY side (one extraction).  Trusted glue of the benchmark only. *)
Extract Constant bytestring.String.compare =>
  "(let rec cmp xs ys = if xs == ys then Eq else match xs, ys with
     | EmptyString, EmptyString -> Eq | EmptyString, _ -> Lt | _, EmptyString -> Gt
     | String (x, xs0), String (y, ys0) -> (match ByteCompare.compare x y with Eq -> cmp xs0 ys0 | c -> c)
   in cmp)".
Extract Constant bytestring.String.eqb =>
  "(let rec eq a b = a == b || (match a, b with
     | EmptyString, EmptyString -> true
     | String (x, xs), String (y, ys) -> x == y && eq xs ys
     | _, _ -> false) in eq)".

(* The primitive types of [Ast.term].  No row contains a primitive value
   ([tInt]/[tFloat]/[tString]/[tArray]), so these are never called on real
   data; the operations the extracted code mentions are stubs or OCaml's
   own operations.  Not trusted for anything beyond these benchmarks. *)
Extract Constant PrimInt63.int => "Stdlib.Int.t".
Extract Constant PrimFloat.float => "Stdlib.Float.t".
Extract Constant PrimString.string => "Stdlib.String.t".
Extract Constant PrimInt63.eqb => "(fun (x : int) (y : int) -> x = y)".
Extract Constant PrimInt63.land => "(fun (x : int) (y : int) -> x land y)".
Extract Constant PrimInt63.lsr => "(fun (x : int) (y : int) -> x lsr y)".
Extract Constant PrimFloat.ltb => "(fun (x : float) (y : float) -> x < y)".
Extract Constant PrimFloat.eqb => "(fun (x : float) (y : float) -> x = y)".
Extract Constant PrimFloat.div => "(fun (x : float) (y : float) -> x /. y)".
Extract Constant PrimFloat.abs => "(fun (x : float) -> abs_float x)".
Extract Constant PrimFloat.normfr_mantissa => "(fun _ -> failwith ""PrimFloat.normfr_mantissa"")".
Extract Constant PrimFloat.frshiftexp => "(fun _ -> failwith ""PrimFloat.frshiftexp"")".
Extract Constant PrimString.compare => "(fun _ _ -> failwith ""PrimString.compare"")".

Extraction Blacklist Classes config uGraph Universes Ast String List Nat Int
           UnivSubst Typing Checker Retyping OrderedType Logic Common Equality UnivSubst Numeral
           Uint63 Induction Monad Lazy.
Set Warnings "-extraction-opaque-accessed".
Set Warnings "-extraction-reserved-identifier".
Set Warnings "-extraction-logical-axiom".

Set Extraction Output Directory "extracted".

Separate Extraction
  run_old run_fuelold run_engine engine_compare old_engine lazy_engine skip_engine
  reduce_front reduce_run reduce_readback reduce
  run_value value_pre value_load_p value_run_p value_compare run_v4 v4_load_p v4_run_p
  run_vb vb_load_lazy vb_run_lazy vb_load_eager vb_run_eager
  run_vt vt_pre vt_load vt_run
  all_rows.
