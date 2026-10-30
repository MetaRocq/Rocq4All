(* RESULTS-load: environment padding for the scaling experiment.  [pad k head
   env] adds k copies of env's first declaration under fresh names
   (<name>_padI), before the environment (head = true: the most recent
   declarations, as when checking late in a big development; every lookup
   of a dependency walks past them) or after it (head = false). *)
let rec bs_app (a : Bytestring.String.t) (b : Bytestring.String.t) = match a with
  | Bytestring.String.EmptyString -> b
  | Bytestring.String.String (c, r) -> Bytestring.String.String (c, bs_app r b)
let bs_of_string s =
  let rec go i = if i = String.length s then Bytestring.String.EmptyString
    else Bytestring.String.String (Obj.magic (Char.code s.[i]), go (i + 1)) in go 0
let pad k head env =
  match env with
  | [] -> env
  | (kn, d) :: _ ->
    let extra = Stdlib.List.init k (fun i -> ((fst kn, bs_app (snd kn) (bs_of_string (Printf.sprintf "_pad%d" i))), d)) in
    if head then extra @ env else env @ extra
