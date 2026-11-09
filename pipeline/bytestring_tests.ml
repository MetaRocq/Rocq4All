(* Differential test of the trusted realization of bytestring.String
   (byte_string.ml, through the directives of Driver.v) against the plain
   extraction of the same Rocq functions (BytestringRef.v, module
   Bytestring_ref, where a string is the inductive EmptyString/String).

   Random ropes mix every representation: Empty, Cons, raw Cat (also with
   empty children), slices of Native and of Mapped storage at nonzero
   offsets, strings built by the smart constructors append and cons, and tails
   produced by the eliminator case.  Pairs are equal, prefixes of each other,
   empty, sharing a long prefix, or independent, with lengths across the
   256-byte boundary; slices of one storage cover the same offset and length
   (physically equal or not), the same offset with other lengths and equal
   content at different offsets.  compare, eqb, append, cons and substring
   are compared with the reference and with the native OCaml string. *)

module R = Bytestring_ref
module B = Byte_string

let failures = ref 0
let checks = ref 0
let check name ok =
  incr checks;
  if not ok then (incr failures; prerr_endline ("FAIL " ^ name))

let rec ref_of_string s i =
  if i = Stdlib.String.length s then R.String.EmptyString
  else R.String.String (s.[i], ref_of_string s (i + 1))
let to_ref s = ref_of_string s 0
let string_of_ref r =
  let b = Buffer.create 64 in
  let rec go = function R.String.EmptyString -> () | R.String.String (c, r) -> Buffer.add_char b c; go r in
  go r; Buffer.contents b
let rec ref_nat n = if n = 0 then R.O else R.S (ref_nat (n - 1))
let rec nat n = if n = 0 then Datatypes.O else Datatypes.S (nat (n - 1))
let sign n = if n < 0 then -1 else if n > 0 then 1 else 0
let of_ref_cmp = function R.Eq -> 0 | R.Lt -> -1 | R.Gt -> 1
let of_cmp = function Datatypes.Eq -> 0 | Datatypes.Lt -> -1 | Datatypes.Gt -> 1
let via_case s =
  let b = Buffer.create 64 in
  let rec loop s = B.case (fun () -> ()) (fun c rest -> Buffer.add_char b c; loop rest) s in
  loop s; Buffer.contents b

let random = Random.State.make [|20261030|]
let int n = Random.State.int random n
let byte () = match int 4 with
  | 0 -> 'a' | 1 -> 'b' | 2 -> Char.chr (if int 2 = 0 then 0 else 255) | _ -> Char.chr (int 256)
let content len = Stdlib.String.init len (fun _ -> byte ())
let pad () = content (int 5)

let mapped s =
  let a = Bigarray.Array1.create Bigarray.char Bigarray.c_layout (max 1 (Stdlib.String.length s)) in
  Stdlib.String.iteri (fun i c -> Bigarray.Array1.set a i c) s; B.Mapped a

(* A rope with the content [s], of random representation. *)
let rec rope s =
  let len = Stdlib.String.length s in
  if len = 0 then (match int 3 with 0 -> B.Empty | 1 -> B.of_string "" | _ -> B.Cat (B.Empty, B.Empty))
  else match int 9 with
  | 0 -> B.of_string s
  | 1 -> let p = pad () in B.Slice (B.Native (p ^ s ^ pad ()), Stdlib.String.length p, len)
  | 2 -> let p = pad () in B.Slice (mapped (p ^ s ^ pad ()), Stdlib.String.length p, len)
  | 3 -> B.Cons (s.[0], rope (Stdlib.String.sub s 1 (len - 1)))
  | 4 -> B.cons (s.[0], rope (Stdlib.String.sub s 1 (len - 1)))
  | 5 -> let k = int (len + 1) in B.Cat (rope (Stdlib.String.sub s 0 k), rope (Stdlib.String.sub s k (len - k)))
  | 6 | 7 -> let k = int (len + 1) in B.append (rope (Stdlib.String.sub s 0 k)) (rope (Stdlib.String.sub s k (len - k)))
  | _ -> B.case (fun () -> assert false) (fun _ tail -> tail) (rope (Stdlib.String.make 1 (byte ()) ^ s))

let lengths = [| 0; 1; 2; 5; 40; 255; 256; 257; 300; 511; 512; 513 |]
let some_length () = if int 2 = 0 then lengths.(int (Array.length lengths)) else int 600

(* A pair of contents in one of the relations above. *)
let pair () =
  let a = content (some_length ()) in
  match int 6 with
  | 0 -> a, a
  | 1 -> let k = int (Stdlib.String.length a + 1) in Stdlib.String.sub a 0 k, a
  | 2 -> let k = int (Stdlib.String.length a + 1) in a, Stdlib.String.sub a 0 k
  | 3 -> a, ""
  | 4 -> let k = int (Stdlib.String.length a + 1) in a, Stdlib.String.sub a 0 k ^ content (some_length ())
  | _ -> a, content (some_length ())

let compare_pair label sa sb ra rb =
  let expected = of_ref_cmp (R.String.compare (to_ref sa) (to_ref sb)) in
  check (label ^ ": reference is the byte order") (expected = sign (Stdlib.String.compare sa sb));
  check (label ^ ": compare") (sign (B.compare ra rb) = expected);
  check (label ^ ": extracted compare") (of_cmp (Bytestring.String.compare ra rb) = expected);
  check (label ^ ": eqb") (B.eqb ra rb = R.String.eqb (to_ref sa) (to_ref sb));
  check (label ^ ": extracted eqb") (Bytestring.String.eqb ra rb = (expected = 0))

let () =
  let samples = 20000 in
  for _ = 1 to samples do
    let sa, sb = pair () in
    let ra = rope sa and rb = rope sb in
    check "contents" (B.to_string ra = sa && via_case rb = sb);
    compare_pair "pair" sa sb ra rb;
    compare_pair "swapped" sb sa rb ra;
    compare_pair "self" sa sa ra ra;
    let expected = string_of_ref (R.String.append (to_ref sa) (to_ref sb)) in
    let app = B.append ra rb in
    check "append" (B.to_string app = expected && via_case app = expected);
    compare_pair "append" expected (sa ^ sb) app (rope (sa ^ sb));
    if sb <> "" then begin
      let c = sb.[0] and tail = B.case (fun () -> assert false) (fun _ t -> t) rb in
      check "cons" (via_case (B.cons (c, tail)) = sb);
      compare_pair "cons" sb sb (B.cons (c, tail)) rb
    end;
    let start = int (Stdlib.String.length sa + 10) and count = int 600 in
    check "substring" (B.to_string (Bytestring.String.substring (nat start) (nat count) ra) =
      string_of_ref (R.String.substring (ref_nat start) (ref_nat count) (to_ref sa)))
  done;
  (* Slices of one storage: the same offset and length (shared or not), the
     same offset with other lengths, equal content at other offsets. *)
  for _ = 1 to 2000 do
    let unit = content (1 + int 3) in
    let big = Stdlib.String.concat "" (Stdlib.List.init (1 + int 300) (fun _ -> unit)) in
    let n = Stdlib.String.length big in
    let storage = if int 2 = 0 then B.Native big else mapped big in
    let slice o l = if l = 0 then B.Empty else B.Slice (storage, o, l) in
    let o1 = int n in let l1 = int (n - o1 + 1) in
    let same = slice o1 l1 in
    let o2 = if int 2 = 0 then o1 else (o1 + Stdlib.String.length unit * int 3) mod (n + 1) in
    let l2 = if o2 = o1 && int 2 = 0 then l1 else int (n - o2 + 1) in
    let other = slice o2 l2 in
    let sa = Stdlib.String.sub big o1 l1 and sb = Stdlib.String.sub big o2 l2 in
    compare_pair "storage" sa sb same other;
    compare_pair "storage copy" sa sa same (slice o1 l1);
    compare_pair "storage shared" sa sa same same;
    compare_pair "storage vs native" sa sb same (B.of_string sb)
  done;
  if !failures > 0 then (Printf.printf "FAIL bytestring reference: %d of %d checks\n" !failures !checks; exit 1)
  else Printf.printf "PASS bytestring reference (%d checks, %d random rope pairs, 2000 storage pairs)\n" !checks samples
