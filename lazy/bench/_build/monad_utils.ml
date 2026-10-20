
type __ = Obj.t
let __ = let rec f _ = Obj.repr f in Obj.repr f

type 'm rocq_Monad = { ret : (__ -> __ -> 'm);
                       bind : (__ -> __ -> 'm -> (__ -> 'm) -> 'm) }

(** val ret : 'a1 rocq_Monad -> 'a2 -> 'a1 **)

let ret monad x =
  Obj.magic monad.ret __ x

(** val bind : 'a1 rocq_Monad -> 'a1 -> ('a2 -> 'a1) -> 'a1 **)

let bind monad x x0 =
  Obj.magic monad.bind __ __ x x0

(** val option_monad : __ option rocq_Monad **)

let option_monad =
  { ret = (fun _ a -> Some a); bind = (fun _ _ m f ->
    match m with
    | Some a -> f a
    | None -> None) }

(** val monad_map : 'a1 rocq_Monad -> ('a2 -> 'a1) -> 'a2 list -> 'a1 **)

let rec monad_map m f = function
| [] -> ret m []
| x :: l0 ->
  bind m (f x) (fun x' ->
    bind m (monad_map m f l0) (fun l' -> ret m (x' :: l')))
