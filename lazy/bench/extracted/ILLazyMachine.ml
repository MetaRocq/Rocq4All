open BasicAst
open Datatypes
open GIdx
open IL
open ILMachine
open ILRed
open List0
open ListDef
open Nat0

type tvalue =
| Tclos of il * tvalue list
| Tpap of tvalue * tvalue list * bool
| Tfix of (((aname * il) * int) * il) list * tvalue list * int
| Tthunk of ((gidx option * il) * tvalue list) * tvalue Thunk.Thunk.thunk
| Tblock of gidx * int * il * tvalue list * tvalue list
| Tprod of aname * tvalue * tvalue
| Taccu of tatom * tvalue list
| Tbot
and tatom =
| TAid of gidx
| TActor of gidx
| TAclos of tvalue
| TAlet of aname * il * il * il * tvalue list
| TAfix of tvalue * tvalue
| TAproj of gidx * tvalue
| TAswitch of cinfo * il list * il * tvalue
   * ((aname * il option) list * il) list * tvalue list
| TAapp of tvalue

(** val force_val : tvalue -> tvalue **)

let force_val v = match v with
| Tthunk (_, th) -> Lazy.force th
| _ -> v

(** val tis_ctor : tvalue -> bool **)

let tis_ctor = function
| Tblock (_, _, _, _, _) -> true
| Taccu (t, _) -> (match t with
                   | TActor _ -> true
                   | _ -> false)
| _ -> false

(** val tctor_r : tvalue -> gidx **)

let tctor_r = function
| Tblock (r, _, _, _, _) -> r
| Taccu (t, _) -> (match t with
                   | TActor r -> r
                   | _ -> gidx_first)
| _ -> gidx_first

(** val len_is : 'a1 list -> int -> bool **)

let rec len_is l n =
  match l with
  | [] ->
    ((fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
       (fun _ -> true)
       (fun _ -> false)
       n)
  | _ :: l' ->
    ((fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
       (fun _ -> false)
       (fun n' -> len_is l' n')
       n)

(** val len_sum_is : 'a1 list -> int -> int -> bool **)

let rec len_sum_is l a b =
  (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
    (fun _ -> len_is l b)
    (fun a' -> match l with
               | [] -> false
               | _ :: l' -> len_sum_is l' a' b)
    a

(** val sum_len_is : int -> 'a1 list -> int -> int -> bool **)

let rec sum_len_is np fs a b =
  (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
    (fun _ -> len_sum_is fs a b)
    (fun np' ->
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ ->
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> false)
        (fun b' -> sum_len_is np' fs 0 b')
        b)
      (fun a' -> sum_len_is np' fs a' b)
      a)
    np

(** val ctor_n_is : tvalue -> int -> int -> bool **)

let ctor_n_is v a b =
  match v with
  | Tblock (_, np, _, _, fs) -> sum_len_is np fs a b
  | Taccu (t, args) ->
    (match t with
     | TActor _ -> len_sum_is args a b
     | _ ->
       ((fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
          (fun _ ->
          (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
            (fun _ -> true)
            (fun _ -> false)
            b)
          (fun _ -> false)
          a))
  | _ ->
    ((fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
       (fun _ ->
       (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
         (fun _ -> true)
         (fun _ -> false)
         b)
       (fun _ -> false)
       a)

(** val tfix_env_from :
    (((aname * il) * int) * il) list -> tvalue list -> int -> tvalue list **)

let rec tfix_env_from mfix rho k =
  (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
    (fun _ -> rho)
    (fun k' -> (Tfix (mfix, rho, k')) :: (tfix_env_from mfix rho k'))
    k

(** val tnest_arity : il -> int **)

let rec tnest_arity = function
| Ilam (_, _, b) -> Stdlib.Int.succ (tnest_arity b)
| _ -> 0

(** val tnest_body : il -> il **)

let rec tnest_body t = match t with
| Ilam (_, _, b) -> tnest_body b
| _ -> t

(** val app_head : il -> il **)

let rec app_head t = match t with
| Iapp (f, _) -> app_head f
| _ -> t

(** val tblock_pars : int -> il -> il list **)

let tblock_pars np t =
  (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
    (fun _ -> [])
    (fun _ -> firstn np (snd (spine t)))
    np

(** val spine_len_is : il -> int -> int -> bool **)

let rec spine_len_is t np ar =
  match t with
  | Iapp (f, _) ->
    ((fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
       (fun _ ->
       (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
         (fun _ -> false)
         (fun np' -> spine_len_is f np' 0)
         np)
       (fun ar' -> spine_len_is f np ar')
       ar)
  | _ ->
    ((fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
       (fun _ ->
       (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
         (fun _ -> true)
         (fun _ -> false)
         ar)
       (fun _ -> false)
       np)

(** val treplace : int -> 'a1 -> 'a1 list -> 'a1 list **)

let rec treplace n x l =
  (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
    (fun _ -> match l with
              | [] -> []
              | _ :: tl -> x :: tl)
    (fun n' -> match l with
               | [] -> []
               | y :: tl -> y :: (treplace n' x tl))
    n

type 'a ptrie =
| PLeaf
| PNode of 'a ptrie * 'a option * 'a ptrie

(** val pt_get : 'a1 ptrie -> int -> 'a1 option **)

let rec pt_get t p =
  match t with
  | PLeaf -> None
  | PNode (l, o, r) ->
    ((fun f2p1 f2p f1 p -> if p<=1 then (f1[@inlined]) () else if p mod 2 = 0 then (f2p[@inlined]) (p/2) else (f2p1[@inlined]) (p/2))
       (fun q -> pt_get r q)
       (fun q -> pt_get l q)
       (fun _ -> o)
       p)

(** val pt_set : 'a1 ptrie -> int -> 'a1 -> 'a1 ptrie **)

let rec pt_set t p a =
  match t with
  | PLeaf ->
    ((fun f2p1 f2p f1 p -> if p<=1 then (f1[@inlined]) () else if p mod 2 = 0 then (f2p[@inlined]) (p/2) else (f2p1[@inlined]) (p/2))
       (fun q -> PNode (PLeaf, None, (pt_set PLeaf q a)))
       (fun q -> PNode ((pt_set PLeaf q a), None, PLeaf))
       (fun _ -> PNode (PLeaf, (Some a), PLeaf))
       p)
  | PNode (l, o, r) ->
    ((fun f2p1 f2p f1 p -> if p<=1 then (f1[@inlined]) () else if p mod 2 = 0 then (f2p[@inlined]) (p/2) else (f2p1[@inlined]) (p/2))
       (fun q -> PNode (l, o, (pt_set r q a)))
       (fun q -> PNode ((pt_set l q a), o, r))
       (fun _ -> PNode (l, (Some a), r))
       p)

type gtab = tvalue ptrie

(** val gget : gtab -> gidx -> tvalue option **)

let gget =
  pt_get

(** val gset : gtab -> gidx -> tvalue -> gtab **)

let gset =
  pt_set

(** val is_bot : tvalue -> bool **)

let is_bot = function
| Tbot -> true
| _ -> false

(** val ctor_head : il -> gidx option **)

let ctor_head t =
  match app_head t with
  | Ictor r -> Some r
  | _ -> None

(** val botthunk : il -> tvalue list -> tvalue **)

let botthunk p e =
  Tthunk (((None, p), e), (Lazy.from_val Tbot))

(** val botthunks : il list -> tvalue list -> tvalue list **)

let rec botthunks ps e =
  match ps with
  | [] -> []
  | p :: ps' -> (botthunk p e) :: (botthunks ps' e)

(** val bind_ctx_bot :
    tvalue list -> (aname * il option) list -> tvalue list -> tvalue list **)

let rec bind_ctx_bot parv cx rf =
  match cx with
  | [] -> []
  | p :: cx' ->
    let (_, o) = p in
    (match o with
     | Some bd ->
       let s = bind_ctx_bot parv cx' rf in
       (botthunk bd (app s (rev parv))) :: s
     | None ->
       (match rf with
        | [] -> []
        | a :: rf' -> a :: (bind_ctx_bot parv cx' rf')))

(** val tpars_closed : il -> int -> bool **)

let rec tpars_closed t skip =
  match t with
  | Iapp (f, a) ->
    ((fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
       (fun _ -> (&&) (iclosed 0 a) (tpars_closed f 0))
       (fun k -> tpars_closed f k)
       skip)
  | _ -> true

(** val tblock_env : il -> int -> tvalue list -> tvalue list **)

let tblock_env t arity env =
  if tpars_closed t arity then [] else env

(** val trd : mreadings -> readings **)

let trd mr =
  mr.mr_rd

(** val iota_br :
    flags -> mreadings -> cinfo -> ((aname * il option) list * il) list ->
    tvalue -> ((aname * il option) list * il) option **)

let iota_br f mr ci brs sc =
  if (&&) ((&&) f.f_iota (tis_ctor sc))
       (gidx_eqb ((trd mr).cr_ind (tctor_r sc)) ci.ci_ind_i)
  then (match nth_error brs ((trd mr).cr_c (tctor_r sc)) with
        | Some br ->
          if ctor_n_is sc ci.ci_npar_i (iassum (fst br))
          then Some br
          else None
        | None -> None)
  else None

(** val proj_fires : flags -> mreadings -> gidx -> tvalue -> bool **)

let proj_fires f mr p sc =
  (&&)
    ((&&) ((&&) (f.f_proj p) (tis_ctor sc))
      (gidx_eqb ((trd mr).cr_ind (tctor_r sc)) ((trd mr).pr_ind p)))
    ((fun (n : int) (m : int) -> n = m) ((trd mr).cr_c (tctor_r sc)) 0)

(** val eval :
    flags -> mreadings -> int -> gtab -> il -> tvalue list -> tvalue list ->
    tvalue **)

let eval f mr =
  let rec eval0 fuel g t env args =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> Tbot)
      (fun n ->
      match t with
      | Irel i ->
        (match inth i env with
         | Some v -> apply0 n g v args
         | None -> Tbot)
      | Iatom g0 ->
        (match gget g g0 with
         | Some v -> apply0 n g v args
         | None -> Tbot)
      | Iprod (na, a, b) ->
        let vA = eval0 n g a env [] in
        if is_bot vA
        then Tbot
        else apply0 n g (Tprod (na, vA, (Tclos ((Ilam (na, a, b)), env))))
               args
      | Ilam (_, _, _) -> apply0 n g (Tclos (t, env)) args
      | Ilet (na, d, a, b) ->
        if f.f_zeta
        then let vd = eval0 n g d env [] in
             if is_bot vd then Tbot else eval0 n g b (vd :: env) args
        else apply0 n g (Taccu ((TAlet (na, d, a, b, env)), [])) args
      | Iapp (f0, a) ->
        (match ctor_head f0 with
         | Some r ->
           let sh = mr.mr_shape r in
           let np = fst sh in
           let ar = snd sh in
           if spine_len_is t np ar
           then (match evfields n g t ar env [] with
                 | Some fs ->
                   apply0 n g (Tblock (r, np, t, (tblock_env t ar env), fs))
                     args
                 | None -> Tbot)
           else (match evargs n g (snd (spine t)) env with
                 | Some vs -> eval0 n g (Ictor r) env (app vs args)
                 | None -> Tbot)
         | None ->
           let va = eval0 n g a env [] in
           if is_bot va then Tbot else eval0 n g f0 env (va :: args))
      | Ictor r ->
        if let sh = mr.mr_shape r in
           (fun (n : int) (m : int) -> n = m) ((+) (fst sh) (snd sh)) 0
        then apply0 n g (Tblock (r, 0, t, [], [])) args
        else apply0 n g (Taccu ((TActor r), [])) args
      | Icase (ci, pars, pr, c, brs) ->
        let sc = force_val (eval0 n g c env []) in
        if is_bot sc
        then Tbot
        else (match iota_br f mr ci brs sc with
              | Some p ->
                let (ctx, b) = p in
                let npar = ci.ci_npar_i in
                let fields =
                  match sc with
                  | Tclos (_, _) -> []
                  | Tpap (_, _, _) -> []
                  | Tfix (_, _, _) -> []
                  | Tthunk (_, _) -> []
                  | Tblock (_, np, bt, prho, fs) ->
                    if (fun (n : int) (m : int) -> n <= m) np npar
                    then skipn (sub npar np) fs
                    else app
                           (mkthunks0 n g (skipn npar (tblock_pars np bt))
                             prho)
                           fs
                  | Taccu (_, cargs) -> skipn npar cargs
                  | _ -> []
                in
                if has_let ctx
                then eval0 n g b
                       (app
                         (bind_ctx n g (mkthunks0 n g pars env) ctx
                           (rev fields))
                         env)
                       args
                else eval0 n g b (rev_append fields env) args
              | None ->
                apply0 n g (Taccu ((TAswitch (ci, pars, pr, sc, brs, env)),
                  [])) args)
      | Iproj (p, c) ->
        let sc = force_val (eval0 n g c env []) in
        if is_bot sc
        then Tbot
        else if proj_fires f mr p sc
             then let i = (+) ((trd mr).pr_npars p) ((trd mr).pr_arg p) in
                  (match sc with
                   | Tblock (_, np, bt, prho, fs) ->
                     if (fun (n : int) (m : int) -> n < m) i np
                     then (match nth_error (tblock_pars np bt) i with
                           | Some q -> apply0 n g (mkthunk0 n g q prho) args
                           | None ->
                             apply0 n g (Taccu ((TAproj (p, sc)), [])) args)
                     else (match nth_error fs (sub i np) with
                           | Some a -> apply0 n g a args
                           | None ->
                             apply0 n g (Taccu ((TAproj (p, sc)), [])) args)
                   | Taccu (_, cargs) ->
                     (match nth_error cargs i with
                      | Some a -> apply0 n g a args
                      | None -> apply0 n g (Taccu ((TAproj (p, sc)), [])) args)
                   | _ -> apply0 n g (Taccu ((TAproj (p, sc)), [])) args)
             else apply0 n g (Taccu ((TAproj (p, sc)), [])) args
      | Ifix (mfix, i) -> apply0 n g (Tfix (mfix, env, i)) args
      | Ithunk p -> apply0 n g (mkthunk0 n g p env) args
      | Iforce p -> apply0 n g (force_val (eval0 n g p env [])) args)
      fuel
  and evargs fuel g l env =
    match l with
    | [] -> Some []
    | a :: l' ->
      ((fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
         (fun _ -> None)
         (fun n ->
         let v = eval0 n g a env [] in
         if is_bot v
         then None
         else (match evargs n g l' env with
               | Some vs -> Some (v :: vs)
               | None -> None))
         fuel)
  and evfields fuel g t k env acc =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> Some acc)
      (fun k' ->
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match t with
        | Iapp (f0, a) ->
          let v = eval0 n g a env [] in
          if is_bot v then None else evfields n g f0 k' env (v :: acc)
        | _ -> None)
        fuel)
      k
  and mkthunk0 fuel g p e =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> botthunk p e)
      (fun n -> Tthunk (((None, p), e),
      ((fun f -> lazy (f ())) (fun _ -> force_val (eval0 n g p e [])))))
      fuel
  and mkthunks0 fuel g ps e =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> botthunks ps e)
      (fun n ->
      match ps with
      | [] -> []
      | p :: ps' -> (mkthunk0 n g p e) :: (mkthunks0 n g ps' e))
      fuel
  and bind_ctx fuel g parv cx rf =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> bind_ctx_bot parv cx rf)
      (fun n ->
      match cx with
      | [] -> []
      | p :: cx' ->
        let (_, o) = p in
        (match o with
         | Some bd ->
           let s = bind_ctx n g parv cx' rf in
           (mkthunk0 n g bd (app s (rev parv))) :: s
         | None ->
           (match rf with
            | [] -> []
            | a :: rf' -> a :: (bind_ctx n g parv cx' rf'))))
      fuel
  and apply0 fuel g v args = match args with
  | [] -> v
  | _ :: _ ->
    ((fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
       (fun _ -> Tbot)
       (fun n ->
       match v with
       | Tclos (t, rho) -> grab n g v t rho args false
       | Tpap (f0, pargs, skip) ->
         (match f0 with
          | Tclos (t, rho) ->
            if skip
            then eval0 n g (tnest_body t) rho (app pargs args)
            else grab n g f0 t rho (app pargs args) false
          | Tfix (mfix, rho, i) ->
            enter_fix n g f0 mfix rho i (app pargs args) skip
          | _ -> Tbot)
       | Tfix (mfix, rho, i) -> enter_fix n g v mfix rho i args false
       | Tthunk (_, th) -> apply0 n g (Lazy.force th) args
       | Tblock (r, np, bt, prho, fs) ->
         Taccu ((TActor r),
           (app (mkthunks0 n g (tblock_pars np bt) prho) (app fs args)))
       | Tprod (_, _, _) -> Taccu ((TAapp v), args)
       | Taccu (a, old) -> Taccu (a, (app old args))
       | Tbot -> Tbot)
       fuel)
  and grab fuel g fn t rho all skip =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> Tbot)
      (fun n ->
      match t with
      | Ilam (_, _, _) ->
        if f.f_beta
        then bind_nest n g fn t rho all all skip
        else Taccu ((TAclos fn), all)
      | _ -> eval0 n g t rho all)
      fuel
  and bind_nest fuel g fn t env rest all skip =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> Tbot)
      (fun n ->
      match t with
      | Ilam (_, _, b) ->
        (match rest with
         | [] -> Tpap (fn, all, skip)
         | a :: rest' -> bind_nest n g fn b (a :: env) rest' all skip)
      | _ -> eval0 n g t env rest)
      fuel
  and enter_fix fuel g fn mfix rho i all skip =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> Tbot)
      (fun n ->
      match nth_error mfix i with
      | Some d ->
        if skip
        then grab n g fn (fd_body d) (tfix_env_from mfix rho (length mfix))
               all true
        else let r = fd_rarg d in
             if (&&) ((&&) f.f_fix (fd_rel_ok d))
                  ((fun (n : int) (m : int) -> n < m) r (length all))
             then (match nth_error all r with
                   | Some t ->
                     (match t with
                      | Tthunk (_, th) ->
                        let w = Lazy.force th in
                        if is_bot w
                        then Tbot
                        else grabrec n g fn d
                               (tfix_env_from mfix rho (length mfix))
                               (treplace r w all)
                      | _ ->
                        grabrec n g fn d
                          (tfix_env_from mfix rho (length mfix)) all)
                   | None -> Tbot)
             else grabrec n g fn d (tfix_env_from mfix rho (length mfix)) all
      | None -> Tbot)
      fuel
  and grabrec fuel g fn d rho all =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> Tbot)
      (fun n ->
      let r = fd_rarg d in
      let t = fd_body d in
      if (&&)
           ((&&) ((&&) f.f_fix (fd_rel_ok d))
             ((fun (n : int) (m : int) -> n < m) r (length all)))
           (match nth_error all r with
            | Some a -> tis_ctor a
            | None -> false)
      then if (||) f.f_beta
                ((fun (n : int) (m : int) -> n = m) (tnest_arity t) 0)
           then grab n g fn t rho all true
           else Taccu ((TAclos (Tclos (t, rho))), all)
      else if (fun (n : int) (m : int) -> n <= m) (length all) r
           then Tpap (fn, all, false)
           else (match nth_error all r with
                 | Some recarg ->
                   Taccu ((TAfix (recarg, (Tpap (fn, (firstn r all),
                     true)))), (skipn (Stdlib.Int.succ r) all))
                 | None -> Tbot))
      fuel
  in eval0

(** val mkthunk :
    flags -> mreadings -> int -> gtab -> il -> tvalue list -> tvalue **)

let mkthunk f mr =
  let rec eval0 fuel g t env args =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> Tbot)
      (fun n ->
      match t with
      | Irel i ->
        (match inth i env with
         | Some v -> apply0 n g v args
         | None -> Tbot)
      | Iatom g0 ->
        (match gget g g0 with
         | Some v -> apply0 n g v args
         | None -> Tbot)
      | Iprod (na, a, b) ->
        let vA = eval0 n g a env [] in
        if is_bot vA
        then Tbot
        else apply0 n g (Tprod (na, vA, (Tclos ((Ilam (na, a, b)), env))))
               args
      | Ilam (_, _, _) -> apply0 n g (Tclos (t, env)) args
      | Ilet (na, d, a, b) ->
        if f.f_zeta
        then let vd = eval0 n g d env [] in
             if is_bot vd then Tbot else eval0 n g b (vd :: env) args
        else apply0 n g (Taccu ((TAlet (na, d, a, b, env)), [])) args
      | Iapp (f0, a) ->
        (match ctor_head f0 with
         | Some r ->
           let sh = mr.mr_shape r in
           let np = fst sh in
           let ar = snd sh in
           if spine_len_is t np ar
           then (match evfields n g t ar env [] with
                 | Some fs ->
                   apply0 n g (Tblock (r, np, t, (tblock_env t ar env), fs))
                     args
                 | None -> Tbot)
           else (match evargs n g (snd (spine t)) env with
                 | Some vs -> eval0 n g (Ictor r) env (app vs args)
                 | None -> Tbot)
         | None ->
           let va = eval0 n g a env [] in
           if is_bot va then Tbot else eval0 n g f0 env (va :: args))
      | Ictor r ->
        if let sh = mr.mr_shape r in
           (fun (n : int) (m : int) -> n = m) ((+) (fst sh) (snd sh)) 0
        then apply0 n g (Tblock (r, 0, t, [], [])) args
        else apply0 n g (Taccu ((TActor r), [])) args
      | Icase (ci, pars, pr, c, brs) ->
        let sc = force_val (eval0 n g c env []) in
        if is_bot sc
        then Tbot
        else (match iota_br f mr ci brs sc with
              | Some p ->
                let (ctx, b) = p in
                let npar = ci.ci_npar_i in
                let fields =
                  match sc with
                  | Tclos (_, _) -> []
                  | Tpap (_, _, _) -> []
                  | Tfix (_, _, _) -> []
                  | Tthunk (_, _) -> []
                  | Tblock (_, np, bt, prho, fs) ->
                    if (fun (n : int) (m : int) -> n <= m) np npar
                    then skipn (sub npar np) fs
                    else app
                           (mkthunks0 n g (skipn npar (tblock_pars np bt))
                             prho)
                           fs
                  | Taccu (_, cargs) -> skipn npar cargs
                  | _ -> []
                in
                if has_let ctx
                then eval0 n g b
                       (app
                         (bind_ctx n g (mkthunks0 n g pars env) ctx
                           (rev fields))
                         env)
                       args
                else eval0 n g b (rev_append fields env) args
              | None ->
                apply0 n g (Taccu ((TAswitch (ci, pars, pr, sc, brs, env)),
                  [])) args)
      | Iproj (p, c) ->
        let sc = force_val (eval0 n g c env []) in
        if is_bot sc
        then Tbot
        else if proj_fires f mr p sc
             then let i = (+) ((trd mr).pr_npars p) ((trd mr).pr_arg p) in
                  (match sc with
                   | Tblock (_, np, bt, prho, fs) ->
                     if (fun (n : int) (m : int) -> n < m) i np
                     then (match nth_error (tblock_pars np bt) i with
                           | Some q -> apply0 n g (mkthunk0 n g q prho) args
                           | None ->
                             apply0 n g (Taccu ((TAproj (p, sc)), [])) args)
                     else (match nth_error fs (sub i np) with
                           | Some a -> apply0 n g a args
                           | None ->
                             apply0 n g (Taccu ((TAproj (p, sc)), [])) args)
                   | Taccu (_, cargs) ->
                     (match nth_error cargs i with
                      | Some a -> apply0 n g a args
                      | None -> apply0 n g (Taccu ((TAproj (p, sc)), [])) args)
                   | _ -> apply0 n g (Taccu ((TAproj (p, sc)), [])) args)
             else apply0 n g (Taccu ((TAproj (p, sc)), [])) args
      | Ifix (mfix, i) -> apply0 n g (Tfix (mfix, env, i)) args
      | Ithunk p -> apply0 n g (mkthunk0 n g p env) args
      | Iforce p -> apply0 n g (force_val (eval0 n g p env [])) args)
      fuel
  and evargs fuel g l env =
    match l with
    | [] -> Some []
    | a :: l' ->
      ((fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
         (fun _ -> None)
         (fun n ->
         let v = eval0 n g a env [] in
         if is_bot v
         then None
         else (match evargs n g l' env with
               | Some vs -> Some (v :: vs)
               | None -> None))
         fuel)
  and evfields fuel g t k env acc =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> Some acc)
      (fun k' ->
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match t with
        | Iapp (f0, a) ->
          let v = eval0 n g a env [] in
          if is_bot v then None else evfields n g f0 k' env (v :: acc)
        | _ -> None)
        fuel)
      k
  and mkthunk0 fuel g p e =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> botthunk p e)
      (fun n -> Tthunk (((None, p), e),
      ((fun f -> lazy (f ())) (fun _ -> force_val (eval0 n g p e [])))))
      fuel
  and mkthunks0 fuel g ps e =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> botthunks ps e)
      (fun n ->
      match ps with
      | [] -> []
      | p :: ps' -> (mkthunk0 n g p e) :: (mkthunks0 n g ps' e))
      fuel
  and bind_ctx fuel g parv cx rf =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> bind_ctx_bot parv cx rf)
      (fun n ->
      match cx with
      | [] -> []
      | p :: cx' ->
        let (_, o) = p in
        (match o with
         | Some bd ->
           let s = bind_ctx n g parv cx' rf in
           (mkthunk0 n g bd (app s (rev parv))) :: s
         | None ->
           (match rf with
            | [] -> []
            | a :: rf' -> a :: (bind_ctx n g parv cx' rf'))))
      fuel
  and apply0 fuel g v args = match args with
  | [] -> v
  | _ :: _ ->
    ((fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
       (fun _ -> Tbot)
       (fun n ->
       match v with
       | Tclos (t, rho) -> grab n g v t rho args false
       | Tpap (f0, pargs, skip) ->
         (match f0 with
          | Tclos (t, rho) ->
            if skip
            then eval0 n g (tnest_body t) rho (app pargs args)
            else grab n g f0 t rho (app pargs args) false
          | Tfix (mfix, rho, i) ->
            enter_fix n g f0 mfix rho i (app pargs args) skip
          | _ -> Tbot)
       | Tfix (mfix, rho, i) -> enter_fix n g v mfix rho i args false
       | Tthunk (_, th) -> apply0 n g (Lazy.force th) args
       | Tblock (r, np, bt, prho, fs) ->
         Taccu ((TActor r),
           (app (mkthunks0 n g (tblock_pars np bt) prho) (app fs args)))
       | Tprod (_, _, _) -> Taccu ((TAapp v), args)
       | Taccu (a, old) -> Taccu (a, (app old args))
       | Tbot -> Tbot)
       fuel)
  and grab fuel g fn t rho all skip =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> Tbot)
      (fun n ->
      match t with
      | Ilam (_, _, _) ->
        if f.f_beta
        then bind_nest n g fn t rho all all skip
        else Taccu ((TAclos fn), all)
      | _ -> eval0 n g t rho all)
      fuel
  and bind_nest fuel g fn t env rest all skip =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> Tbot)
      (fun n ->
      match t with
      | Ilam (_, _, b) ->
        (match rest with
         | [] -> Tpap (fn, all, skip)
         | a :: rest' -> bind_nest n g fn b (a :: env) rest' all skip)
      | _ -> eval0 n g t env rest)
      fuel
  and enter_fix fuel g fn mfix rho i all skip =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> Tbot)
      (fun n ->
      match nth_error mfix i with
      | Some d ->
        if skip
        then grab n g fn (fd_body d) (tfix_env_from mfix rho (length mfix))
               all true
        else let r = fd_rarg d in
             if (&&) ((&&) f.f_fix (fd_rel_ok d))
                  ((fun (n : int) (m : int) -> n < m) r (length all))
             then (match nth_error all r with
                   | Some t ->
                     (match t with
                      | Tthunk (_, th) ->
                        let w = Lazy.force th in
                        if is_bot w
                        then Tbot
                        else grabrec n g fn d
                               (tfix_env_from mfix rho (length mfix))
                               (treplace r w all)
                      | _ ->
                        grabrec n g fn d
                          (tfix_env_from mfix rho (length mfix)) all)
                   | None -> Tbot)
             else grabrec n g fn d (tfix_env_from mfix rho (length mfix)) all
      | None -> Tbot)
      fuel
  and grabrec fuel g fn d rho all =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> Tbot)
      (fun n ->
      let r = fd_rarg d in
      let t = fd_body d in
      if (&&)
           ((&&) ((&&) f.f_fix (fd_rel_ok d))
             ((fun (n : int) (m : int) -> n < m) r (length all)))
           (match nth_error all r with
            | Some a -> tis_ctor a
            | None -> false)
      then if (||) f.f_beta
                ((fun (n : int) (m : int) -> n = m) (tnest_arity t) 0)
           then grab n g fn t rho all true
           else Taccu ((TAclos (Tclos (t, rho))), all)
      else if (fun (n : int) (m : int) -> n <= m) (length all) r
           then Tpap (fn, all, false)
           else (match nth_error all r with
                 | Some recarg ->
                   Taccu ((TAfix (recarg, (Tpap (fn, (firstn r all),
                     true)))), (skipn (Stdlib.Int.succ r) all))
                 | None -> Tbot))
      fuel
  in mkthunk0

(** val mkthunks :
    flags -> mreadings -> int -> gtab -> il list -> tvalue list -> tvalue list **)

let mkthunks f mr =
  let rec eval0 fuel g t env args =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> Tbot)
      (fun n ->
      match t with
      | Irel i ->
        (match inth i env with
         | Some v -> apply0 n g v args
         | None -> Tbot)
      | Iatom g0 ->
        (match gget g g0 with
         | Some v -> apply0 n g v args
         | None -> Tbot)
      | Iprod (na, a, b) ->
        let vA = eval0 n g a env [] in
        if is_bot vA
        then Tbot
        else apply0 n g (Tprod (na, vA, (Tclos ((Ilam (na, a, b)), env))))
               args
      | Ilam (_, _, _) -> apply0 n g (Tclos (t, env)) args
      | Ilet (na, d, a, b) ->
        if f.f_zeta
        then let vd = eval0 n g d env [] in
             if is_bot vd then Tbot else eval0 n g b (vd :: env) args
        else apply0 n g (Taccu ((TAlet (na, d, a, b, env)), [])) args
      | Iapp (f0, a) ->
        (match ctor_head f0 with
         | Some r ->
           let sh = mr.mr_shape r in
           let np = fst sh in
           let ar = snd sh in
           if spine_len_is t np ar
           then (match evfields n g t ar env [] with
                 | Some fs ->
                   apply0 n g (Tblock (r, np, t, (tblock_env t ar env), fs))
                     args
                 | None -> Tbot)
           else (match evargs n g (snd (spine t)) env with
                 | Some vs -> eval0 n g (Ictor r) env (app vs args)
                 | None -> Tbot)
         | None ->
           let va = eval0 n g a env [] in
           if is_bot va then Tbot else eval0 n g f0 env (va :: args))
      | Ictor r ->
        if let sh = mr.mr_shape r in
           (fun (n : int) (m : int) -> n = m) ((+) (fst sh) (snd sh)) 0
        then apply0 n g (Tblock (r, 0, t, [], [])) args
        else apply0 n g (Taccu ((TActor r), [])) args
      | Icase (ci, pars, pr, c, brs) ->
        let sc = force_val (eval0 n g c env []) in
        if is_bot sc
        then Tbot
        else (match iota_br f mr ci brs sc with
              | Some p ->
                let (ctx, b) = p in
                let npar = ci.ci_npar_i in
                let fields =
                  match sc with
                  | Tclos (_, _) -> []
                  | Tpap (_, _, _) -> []
                  | Tfix (_, _, _) -> []
                  | Tthunk (_, _) -> []
                  | Tblock (_, np, bt, prho, fs) ->
                    if (fun (n : int) (m : int) -> n <= m) np npar
                    then skipn (sub npar np) fs
                    else app
                           (mkthunks0 n g (skipn npar (tblock_pars np bt))
                             prho)
                           fs
                  | Taccu (_, cargs) -> skipn npar cargs
                  | _ -> []
                in
                if has_let ctx
                then eval0 n g b
                       (app
                         (bind_ctx n g (mkthunks0 n g pars env) ctx
                           (rev fields))
                         env)
                       args
                else eval0 n g b (rev_append fields env) args
              | None ->
                apply0 n g (Taccu ((TAswitch (ci, pars, pr, sc, brs, env)),
                  [])) args)
      | Iproj (p, c) ->
        let sc = force_val (eval0 n g c env []) in
        if is_bot sc
        then Tbot
        else if proj_fires f mr p sc
             then let i = (+) ((trd mr).pr_npars p) ((trd mr).pr_arg p) in
                  (match sc with
                   | Tblock (_, np, bt, prho, fs) ->
                     if (fun (n : int) (m : int) -> n < m) i np
                     then (match nth_error (tblock_pars np bt) i with
                           | Some q -> apply0 n g (mkthunk0 n g q prho) args
                           | None ->
                             apply0 n g (Taccu ((TAproj (p, sc)), [])) args)
                     else (match nth_error fs (sub i np) with
                           | Some a -> apply0 n g a args
                           | None ->
                             apply0 n g (Taccu ((TAproj (p, sc)), [])) args)
                   | Taccu (_, cargs) ->
                     (match nth_error cargs i with
                      | Some a -> apply0 n g a args
                      | None -> apply0 n g (Taccu ((TAproj (p, sc)), [])) args)
                   | _ -> apply0 n g (Taccu ((TAproj (p, sc)), [])) args)
             else apply0 n g (Taccu ((TAproj (p, sc)), [])) args
      | Ifix (mfix, i) -> apply0 n g (Tfix (mfix, env, i)) args
      | Ithunk p -> apply0 n g (mkthunk0 n g p env) args
      | Iforce p -> apply0 n g (force_val (eval0 n g p env [])) args)
      fuel
  and evargs fuel g l env =
    match l with
    | [] -> Some []
    | a :: l' ->
      ((fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
         (fun _ -> None)
         (fun n ->
         let v = eval0 n g a env [] in
         if is_bot v
         then None
         else (match evargs n g l' env with
               | Some vs -> Some (v :: vs)
               | None -> None))
         fuel)
  and evfields fuel g t k env acc =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> Some acc)
      (fun k' ->
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match t with
        | Iapp (f0, a) ->
          let v = eval0 n g a env [] in
          if is_bot v then None else evfields n g f0 k' env (v :: acc)
        | _ -> None)
        fuel)
      k
  and mkthunk0 fuel g p e =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> botthunk p e)
      (fun n -> Tthunk (((None, p), e),
      ((fun f -> lazy (f ())) (fun _ -> force_val (eval0 n g p e [])))))
      fuel
  and mkthunks0 fuel g ps e =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> botthunks ps e)
      (fun n ->
      match ps with
      | [] -> []
      | p :: ps' -> (mkthunk0 n g p e) :: (mkthunks0 n g ps' e))
      fuel
  and bind_ctx fuel g parv cx rf =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> bind_ctx_bot parv cx rf)
      (fun n ->
      match cx with
      | [] -> []
      | p :: cx' ->
        let (_, o) = p in
        (match o with
         | Some bd ->
           let s = bind_ctx n g parv cx' rf in
           (mkthunk0 n g bd (app s (rev parv))) :: s
         | None ->
           (match rf with
            | [] -> []
            | a :: rf' -> a :: (bind_ctx n g parv cx' rf'))))
      fuel
  and apply0 fuel g v args = match args with
  | [] -> v
  | _ :: _ ->
    ((fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
       (fun _ -> Tbot)
       (fun n ->
       match v with
       | Tclos (t, rho) -> grab n g v t rho args false
       | Tpap (f0, pargs, skip) ->
         (match f0 with
          | Tclos (t, rho) ->
            if skip
            then eval0 n g (tnest_body t) rho (app pargs args)
            else grab n g f0 t rho (app pargs args) false
          | Tfix (mfix, rho, i) ->
            enter_fix n g f0 mfix rho i (app pargs args) skip
          | _ -> Tbot)
       | Tfix (mfix, rho, i) -> enter_fix n g v mfix rho i args false
       | Tthunk (_, th) -> apply0 n g (Lazy.force th) args
       | Tblock (r, np, bt, prho, fs) ->
         Taccu ((TActor r),
           (app (mkthunks0 n g (tblock_pars np bt) prho) (app fs args)))
       | Tprod (_, _, _) -> Taccu ((TAapp v), args)
       | Taccu (a, old) -> Taccu (a, (app old args))
       | Tbot -> Tbot)
       fuel)
  and grab fuel g fn t rho all skip =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> Tbot)
      (fun n ->
      match t with
      | Ilam (_, _, _) ->
        if f.f_beta
        then bind_nest n g fn t rho all all skip
        else Taccu ((TAclos fn), all)
      | _ -> eval0 n g t rho all)
      fuel
  and bind_nest fuel g fn t env rest all skip =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> Tbot)
      (fun n ->
      match t with
      | Ilam (_, _, b) ->
        (match rest with
         | [] -> Tpap (fn, all, skip)
         | a :: rest' -> bind_nest n g fn b (a :: env) rest' all skip)
      | _ -> eval0 n g t env rest)
      fuel
  and enter_fix fuel g fn mfix rho i all skip =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> Tbot)
      (fun n ->
      match nth_error mfix i with
      | Some d ->
        if skip
        then grab n g fn (fd_body d) (tfix_env_from mfix rho (length mfix))
               all true
        else let r = fd_rarg d in
             if (&&) ((&&) f.f_fix (fd_rel_ok d))
                  ((fun (n : int) (m : int) -> n < m) r (length all))
             then (match nth_error all r with
                   | Some t ->
                     (match t with
                      | Tthunk (_, th) ->
                        let w = Lazy.force th in
                        if is_bot w
                        then Tbot
                        else grabrec n g fn d
                               (tfix_env_from mfix rho (length mfix))
                               (treplace r w all)
                      | _ ->
                        grabrec n g fn d
                          (tfix_env_from mfix rho (length mfix)) all)
                   | None -> Tbot)
             else grabrec n g fn d (tfix_env_from mfix rho (length mfix)) all
      | None -> Tbot)
      fuel
  and grabrec fuel g fn d rho all =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> Tbot)
      (fun n ->
      let r = fd_rarg d in
      let t = fd_body d in
      if (&&)
           ((&&) ((&&) f.f_fix (fd_rel_ok d))
             ((fun (n : int) (m : int) -> n < m) r (length all)))
           (match nth_error all r with
            | Some a -> tis_ctor a
            | None -> false)
      then if (||) f.f_beta
                ((fun (n : int) (m : int) -> n = m) (tnest_arity t) 0)
           then grab n g fn t rho all true
           else Taccu ((TAclos (Tclos (t, rho))), all)
      else if (fun (n : int) (m : int) -> n <= m) (length all) r
           then Tpap (fn, all, false)
           else (match nth_error all r with
                 | Some recarg ->
                   Taccu ((TAfix (recarg, (Tpap (fn, (firstn r all),
                     true)))), (skipn (Stdlib.Int.succ r) all))
                 | None -> Tbot))
      fuel
  in mkthunks0

(** val apply :
    flags -> mreadings -> int -> gtab -> tvalue -> tvalue list -> tvalue **)

let apply f mr =
  let rec eval0 fuel g t env args =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> Tbot)
      (fun n ->
      match t with
      | Irel i ->
        (match inth i env with
         | Some v -> apply0 n g v args
         | None -> Tbot)
      | Iatom g0 ->
        (match gget g g0 with
         | Some v -> apply0 n g v args
         | None -> Tbot)
      | Iprod (na, a, b) ->
        let vA = eval0 n g a env [] in
        if is_bot vA
        then Tbot
        else apply0 n g (Tprod (na, vA, (Tclos ((Ilam (na, a, b)), env))))
               args
      | Ilam (_, _, _) -> apply0 n g (Tclos (t, env)) args
      | Ilet (na, d, a, b) ->
        if f.f_zeta
        then let vd = eval0 n g d env [] in
             if is_bot vd then Tbot else eval0 n g b (vd :: env) args
        else apply0 n g (Taccu ((TAlet (na, d, a, b, env)), [])) args
      | Iapp (f0, a) ->
        (match ctor_head f0 with
         | Some r ->
           let sh = mr.mr_shape r in
           let np = fst sh in
           let ar = snd sh in
           if spine_len_is t np ar
           then (match evfields n g t ar env [] with
                 | Some fs ->
                   apply0 n g (Tblock (r, np, t, (tblock_env t ar env), fs))
                     args
                 | None -> Tbot)
           else (match evargs n g (snd (spine t)) env with
                 | Some vs -> eval0 n g (Ictor r) env (app vs args)
                 | None -> Tbot)
         | None ->
           let va = eval0 n g a env [] in
           if is_bot va then Tbot else eval0 n g f0 env (va :: args))
      | Ictor r ->
        if let sh = mr.mr_shape r in
           (fun (n : int) (m : int) -> n = m) ((+) (fst sh) (snd sh)) 0
        then apply0 n g (Tblock (r, 0, t, [], [])) args
        else apply0 n g (Taccu ((TActor r), [])) args
      | Icase (ci, pars, pr, c, brs) ->
        let sc = force_val (eval0 n g c env []) in
        if is_bot sc
        then Tbot
        else (match iota_br f mr ci brs sc with
              | Some p ->
                let (ctx, b) = p in
                let npar = ci.ci_npar_i in
                let fields =
                  match sc with
                  | Tclos (_, _) -> []
                  | Tpap (_, _, _) -> []
                  | Tfix (_, _, _) -> []
                  | Tthunk (_, _) -> []
                  | Tblock (_, np, bt, prho, fs) ->
                    if (fun (n : int) (m : int) -> n <= m) np npar
                    then skipn (sub npar np) fs
                    else app
                           (mkthunks0 n g (skipn npar (tblock_pars np bt))
                             prho)
                           fs
                  | Taccu (_, cargs) -> skipn npar cargs
                  | _ -> []
                in
                if has_let ctx
                then eval0 n g b
                       (app
                         (bind_ctx n g (mkthunks0 n g pars env) ctx
                           (rev fields))
                         env)
                       args
                else eval0 n g b (rev_append fields env) args
              | None ->
                apply0 n g (Taccu ((TAswitch (ci, pars, pr, sc, brs, env)),
                  [])) args)
      | Iproj (p, c) ->
        let sc = force_val (eval0 n g c env []) in
        if is_bot sc
        then Tbot
        else if proj_fires f mr p sc
             then let i = (+) ((trd mr).pr_npars p) ((trd mr).pr_arg p) in
                  (match sc with
                   | Tblock (_, np, bt, prho, fs) ->
                     if (fun (n : int) (m : int) -> n < m) i np
                     then (match nth_error (tblock_pars np bt) i with
                           | Some q -> apply0 n g (mkthunk0 n g q prho) args
                           | None ->
                             apply0 n g (Taccu ((TAproj (p, sc)), [])) args)
                     else (match nth_error fs (sub i np) with
                           | Some a -> apply0 n g a args
                           | None ->
                             apply0 n g (Taccu ((TAproj (p, sc)), [])) args)
                   | Taccu (_, cargs) ->
                     (match nth_error cargs i with
                      | Some a -> apply0 n g a args
                      | None -> apply0 n g (Taccu ((TAproj (p, sc)), [])) args)
                   | _ -> apply0 n g (Taccu ((TAproj (p, sc)), [])) args)
             else apply0 n g (Taccu ((TAproj (p, sc)), [])) args
      | Ifix (mfix, i) -> apply0 n g (Tfix (mfix, env, i)) args
      | Ithunk p -> apply0 n g (mkthunk0 n g p env) args
      | Iforce p -> apply0 n g (force_val (eval0 n g p env [])) args)
      fuel
  and evargs fuel g l env =
    match l with
    | [] -> Some []
    | a :: l' ->
      ((fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
         (fun _ -> None)
         (fun n ->
         let v = eval0 n g a env [] in
         if is_bot v
         then None
         else (match evargs n g l' env with
               | Some vs -> Some (v :: vs)
               | None -> None))
         fuel)
  and evfields fuel g t k env acc =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> Some acc)
      (fun k' ->
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ -> None)
        (fun n ->
        match t with
        | Iapp (f0, a) ->
          let v = eval0 n g a env [] in
          if is_bot v then None else evfields n g f0 k' env (v :: acc)
        | _ -> None)
        fuel)
      k
  and mkthunk0 fuel g p e =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> botthunk p e)
      (fun n -> Tthunk (((None, p), e),
      ((fun f -> lazy (f ())) (fun _ -> force_val (eval0 n g p e [])))))
      fuel
  and mkthunks0 fuel g ps e =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> botthunks ps e)
      (fun n ->
      match ps with
      | [] -> []
      | p :: ps' -> (mkthunk0 n g p e) :: (mkthunks0 n g ps' e))
      fuel
  and bind_ctx fuel g parv cx rf =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> bind_ctx_bot parv cx rf)
      (fun n ->
      match cx with
      | [] -> []
      | p :: cx' ->
        let (_, o) = p in
        (match o with
         | Some bd ->
           let s = bind_ctx n g parv cx' rf in
           (mkthunk0 n g bd (app s (rev parv))) :: s
         | None ->
           (match rf with
            | [] -> []
            | a :: rf' -> a :: (bind_ctx n g parv cx' rf'))))
      fuel
  and apply0 fuel g v args = match args with
  | [] -> v
  | _ :: _ ->
    ((fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
       (fun _ -> Tbot)
       (fun n ->
       match v with
       | Tclos (t, rho) -> grab n g v t rho args false
       | Tpap (f0, pargs, skip) ->
         (match f0 with
          | Tclos (t, rho) ->
            if skip
            then eval0 n g (tnest_body t) rho (app pargs args)
            else grab n g f0 t rho (app pargs args) false
          | Tfix (mfix, rho, i) ->
            enter_fix n g f0 mfix rho i (app pargs args) skip
          | _ -> Tbot)
       | Tfix (mfix, rho, i) -> enter_fix n g v mfix rho i args false
       | Tthunk (_, th) -> apply0 n g (Lazy.force th) args
       | Tblock (r, np, bt, prho, fs) ->
         Taccu ((TActor r),
           (app (mkthunks0 n g (tblock_pars np bt) prho) (app fs args)))
       | Tprod (_, _, _) -> Taccu ((TAapp v), args)
       | Taccu (a, old) -> Taccu (a, (app old args))
       | Tbot -> Tbot)
       fuel)
  and grab fuel g fn t rho all skip =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> Tbot)
      (fun n ->
      match t with
      | Ilam (_, _, _) ->
        if f.f_beta
        then bind_nest n g fn t rho all all skip
        else Taccu ((TAclos fn), all)
      | _ -> eval0 n g t rho all)
      fuel
  and bind_nest fuel g fn t env rest all skip =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> Tbot)
      (fun n ->
      match t with
      | Ilam (_, _, b) ->
        (match rest with
         | [] -> Tpap (fn, all, skip)
         | a :: rest' -> bind_nest n g fn b (a :: env) rest' all skip)
      | _ -> eval0 n g t env rest)
      fuel
  and enter_fix fuel g fn mfix rho i all skip =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> Tbot)
      (fun n ->
      match nth_error mfix i with
      | Some d ->
        if skip
        then grab n g fn (fd_body d) (tfix_env_from mfix rho (length mfix))
               all true
        else let r = fd_rarg d in
             if (&&) ((&&) f.f_fix (fd_rel_ok d))
                  ((fun (n : int) (m : int) -> n < m) r (length all))
             then (match nth_error all r with
                   | Some t ->
                     (match t with
                      | Tthunk (_, th) ->
                        let w = Lazy.force th in
                        if is_bot w
                        then Tbot
                        else grabrec n g fn d
                               (tfix_env_from mfix rho (length mfix))
                               (treplace r w all)
                      | _ ->
                        grabrec n g fn d
                          (tfix_env_from mfix rho (length mfix)) all)
                   | None -> Tbot)
             else grabrec n g fn d (tfix_env_from mfix rho (length mfix)) all
      | None -> Tbot)
      fuel
  and grabrec fuel g fn d rho all =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> Tbot)
      (fun n ->
      let r = fd_rarg d in
      let t = fd_body d in
      if (&&)
           ((&&) ((&&) f.f_fix (fd_rel_ok d))
             ((fun (n : int) (m : int) -> n < m) r (length all)))
           (match nth_error all r with
            | Some a -> tis_ctor a
            | None -> false)
      then if (||) f.f_beta
                ((fun (n : int) (m : int) -> n = m) (tnest_arity t) 0)
           then grab n g fn t rho all true
           else Taccu ((TAclos (Tclos (t, rho))), all)
      else if (fun (n : int) (m : int) -> n <= m) (length all) r
           then Tpap (fn, all, false)
           else (match nth_error all r with
                 | Some recarg ->
                   Taccu ((TAfix (recarg, (Tpap (fn, (firstn r all),
                     true)))), (skipn (Stdlib.Int.succ r) all))
                 | None -> Tbot))
      fuel
  in apply0

(** val whnf :
    flags -> mreadings -> int -> gtab -> il -> tvalue list -> tvalue **)

let whnf f mr fuel g t env =
  force_val (eval f mr fuel g t env [])

(** val tlink_slot :
    flags -> mreadings -> (gidx -> il) -> int -> gtab -> gidx -> tvalue **)

let tlink_slot f mr gcode fuel g g0 =
  if f.f_delta g0
  then Tthunk ((((Some g0), (gcode g0)), []),
         ((fun f -> lazy (f ())) (fun _ -> whnf f mr fuel g (gcode g0) [])))
  else Taccu ((TAid g0), [])

(** val tlink : flags -> mreadings -> (gidx -> il) -> int -> int -> gtab **)

let tlink f mr gcode ng fuel =
  fold_left (fun g g0 -> gset g g0 (tlink_slot f mr gcode fuel g g0))
    (gidx_seq ng) PLeaf
