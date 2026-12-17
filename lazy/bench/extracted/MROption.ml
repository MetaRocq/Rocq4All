open MRReflect

type __ = Obj.t

type ('a, 'p) on_some_or_none = __

(** val option_default : ('a1 -> 'a2) -> 'a1 option -> 'a2 -> 'a2 **)

let option_default f o b =
  match o with
  | Some x -> f x
  | None -> b

(** val map_option_out : 'a1 option list -> 'a1 list option **)

let rec map_option_out = function
| [] -> Some []
| hd :: tl ->
  (match hd with
   | Some hd0 ->
     (match map_option_out tl with
      | Some tl0 -> Some (hd0 :: tl0)
      | None -> None)
   | None -> None)

(** val reflect_option_default :
    ('a1 -> bool) -> ('a1 -> 'a2 reflectT) -> 'a1 option -> __ reflectT **)

let reflect_option_default _ hp = function
| Some a -> Obj.magic hp a
| None -> ReflectT (Obj.magic ())
