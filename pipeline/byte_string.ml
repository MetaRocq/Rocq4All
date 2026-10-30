(* Trusted extraction representation of bytestring.String.t. Input slices
   share immutable storage; taking a tail never copies the remaining bytes.
   Cons and concatenation also represent strings built by extracted code. *)
type storage =
  | Native of string
  | Mapped of (char, Bigarray.int8_unsigned_elt, Bigarray.c_layout) Bigarray.Array1.t
type t = Empty | Slice of storage * int * int | Cons of char * t | Cat of t * t
let empty = Empty
let cons (c, s) = Cons (c, s)
let cat a b = match a, b with Empty, _ -> b | _, Empty -> a | _ -> Cat (a, b)
(* Bounded flattening on append: when both parts together have at most
   [flat_max] bytes they are copied into one native string, so short strings
   assembled by extracted code (names) are flat and compare by the slice
   fast paths below. Longer strings share their parts; [cons] stays a
   constructor, so building a string byte by byte allocates no copies. *)
let flat_max = 256
let get s i = match s with Native s -> Stdlib.String.get s i | Mapped a -> Bigarray.Array1.get a i
(* [bounded_length s k] is the length of [s] if it is at most [k], else -1. *)
let bounded_length s k =
  let rec go n = function
    | [] -> n
    | Empty :: rest -> go n rest
    | Cons (_, s) :: rest -> if n >= k then -1 else go (n + 1) (s :: rest)
    | Slice (_, _, l) :: rest -> if n + l > k then -1 else go (n + l) rest
    | Cat (a, b) :: rest -> go n (a :: b :: rest)
  in go 0 [s]
let blit_into dst pos s =
  let rec go pos = function
    | [] -> ()
    | Empty :: rest -> go pos rest
    | Cons (c, s) :: rest -> Bytes.unsafe_set dst pos c; go (pos + 1) (s :: rest)
    | Slice (Native x, o, l) :: rest -> Bytes.blit_string x o dst pos l; go (pos + l) rest
    | Slice (st, o, l) :: rest -> for i = 0 to l - 1 do Bytes.unsafe_set dst (pos + i) (get st (o + i)) done; go (pos + l) rest
    | Cat (a, b) :: rest -> go pos (a :: b :: rest)
  in go pos [s]
let[@inline never] append a b = match a, b with
  | Empty, _ -> b | _, Empty -> a
  | _ ->
      let la = bounded_length a flat_max in
      if la < 0 then Cat (a, b) else
      let lb = bounded_length b (flat_max - la) in
      if lb < 0 then Cat (a, b) else if la + lb = 0 then Empty else begin
        let d = Bytes.create (la + lb) in
        blit_into d 0 a; blit_into d la b;
        Slice (Native (Bytes.unsafe_to_string d), 0, la + lb)
      end
let of_string s = if Stdlib.String.length s = 0 then Empty else Slice (Native s, 0, Stdlib.String.length s)
let case nil next s =
  let suffix tail pending = match pending with
    | [] -> tail
    | _ -> Stdlib.List.fold_left (fun acc part -> cat part acc) Empty (Stdlib.List.rev (tail :: pending))
  in
  let rec descend pending = function
    | Empty -> (match pending with [] -> nil () | s :: rest -> descend rest s)
    | Cons (c, s) -> next c (suffix s pending)
    | Slice (s, off, len) ->
        let tail = if len = 1 then Empty else Slice (s, off + 1, len - 1) in
        next (get s off) (suffix tail pending)
    | Cat (a, b) -> descend (b :: pending) a
  in descend [] s
let iter f s =
  let rec loop = function
    | [] -> ()
    | Empty :: rest -> loop rest
    | Cons (c, s) :: rest -> f c; loop (s :: rest)
    | Cat (a, b) :: rest -> loop (a :: b :: rest)
    | Slice (s, off, len) :: rest ->
        for i = off to off + len - 1 do f (get s i) done; loop rest
  in loop [s]
(* Byte-wise lexicographic comparison and equality, walking both strings in
   lockstep over their slices instead of eliminating them one byte at a
   time: this is the trusted counterpart of [bytestring.String.compare] and
   [eqb], whose extracted definitions would otherwise go through [case]. *)
(* The first [n] bytes of two slices. Storage is immutable, so slices of one
   storage at one offset agree without reading; storages of one kind are
   compared by a direct loop, without dispatching on the kind per byte. *)
let compare_slices s1 o1 s2 o2 n =
  if s1 == s2 && o1 = o2 then 0 else match s1, s2 with
  | Native x, Native y ->
      let rec loop i = if i = n then 0 else
        let k = Char.compare (Stdlib.String.get x (o1 + i)) (Stdlib.String.get y (o2 + i)) in
        if k <> 0 then k else loop (i + 1) in loop 0
  | Mapped x, Mapped y ->
      let rec loop i = if i = n then 0 else
        let k = Char.compare (Bigarray.Array1.get x (o1 + i)) (Bigarray.Array1.get y (o2 + i)) in
        if k <> 0 then k else loop (i + 1) in loop 0
  | _ ->
      let rec loop i = if i = n then 0 else
        let k = Char.compare (get s1 (o1 + i)) (get s2 (o2 + i)) in if k <> 0 then k else loop (i + 1) in loop 0
let rec normalize = function
  | [] -> []
  | Empty :: rest -> normalize rest
  | Cat (a, b) :: rest -> normalize (a :: b :: rest)
  | l -> l
let rec compare_lists xs ys = match normalize xs, normalize ys with
  | [], [] -> 0 | [], _ -> -1 | _, [] -> 1
  | Cons (c, s) :: xr, Cons (d, t) :: yr ->
      let k = Char.compare c d in if k <> 0 then k else compare_lists (s :: xr) (t :: yr)
  | Cons (c, s) :: xr, Slice (st, o, l) :: yr ->
      let k = Char.compare c (get st o) in
      if k <> 0 then k else compare_lists (s :: xr) ((if l = 1 then Empty else Slice (st, o + 1, l - 1)) :: yr)
  | Slice (st, o, l) :: xr, Cons (d, t) :: yr ->
      let k = Char.compare (get st o) d in
      if k <> 0 then k else compare_lists ((if l = 1 then Empty else Slice (st, o + 1, l - 1)) :: xr) (t :: yr)
  | Slice (s1, o1, l1) :: xr, Slice (s2, o2, l2) :: yr ->
      let n = if l1 <= l2 then l1 else l2 in
      let k = compare_slices s1 o1 s2 o2 n in
      if k <> 0 then k else
        compare_lists ((if l1 = n then Empty else Slice (s1, o1 + n, l1 - n)) :: xr)
          ((if l2 = n then Empty else Slice (s2, o2 + n, l2 - n)) :: yr)
  | _, _ -> assert false
(* A string is equal to itself; two slices are compared without the lists. *)
let compare a b = if a == b then 0 else match a, b with
  | Slice (Native x, 0, l1), Slice (Native y, 0, l2)
    when l1 = Stdlib.String.length x && l2 = Stdlib.String.length y -> Stdlib.String.compare x y
  | Slice (s1, o1, l1), Slice (s2, o2, l2) ->
      let k = compare_slices s1 o1 s2 o2 (if l1 <= l2 then l1 else l2) in if k <> 0 then k else Stdlib.Int.compare l1 l2
  | _ -> compare_lists [a] [b]
let eqb a b = a == b || match a, b with
  | Slice (Native x, 0, l1), Slice (Native y, 0, l2)
    when l1 = Stdlib.String.length x && l2 = Stdlib.String.length y -> Stdlib.String.equal x y
  | Slice (_, _, l1), Slice (_, _, l2) when l1 <> l2 -> false
  | _ -> compare a b = 0
let to_string s = let b = Buffer.create 256 in iter (Buffer.add_char b) s; Buffer.contents b
let output oc s = iter (output_char oc) s

(* Copy into an unlinked private snapshot before mapping: validation and
   diagnostics must see the same bytes even if INPUT or OUTPUT is rewritten.
   The temporary file and descriptors are removed on every exit path. *)
let read_snapshot path =
  let temp, oc = Filename.open_temp_file "rocq4all-input-" ".ndjson" in
  Fun.protect ~finally:(fun () -> close_out_noerr oc; try Sys.remove temp with Sys_error _ -> ()) (fun () ->
    In_channel.with_open_bin path (fun ic ->
      let buf = Bytes.create 65536 in
      let rec copy () = let n = input ic buf 0 (Bytes.length buf) in
        if n <> 0 then (Stdlib.output oc buf 0 n; copy ())
      in copy ());
    flush oc;
    let fd = Unix.openfile temp [Unix.O_RDONLY] 0 in
    Fun.protect ~finally:(fun () -> Unix.close fd) (fun () ->
      let len = (Unix.fstat fd).Unix.st_size in
      if len = 0 then Empty else
        Slice (Mapped (Bigarray.array1_of_genarray
          (Unix.map_file fd Bigarray.char Bigarray.c_layout false [|len|])), 0, len)))
