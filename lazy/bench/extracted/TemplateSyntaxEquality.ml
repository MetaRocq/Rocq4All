open Ast0
open Kernames
open PCUICPrimitive
open Reflect
open ReflectEq
open TemplateBasicAst
open Universes0

(** val lazy_forallb2 :
    ('a1 -> 'a2 -> bool) -> 'a1 list -> 'a2 list -> bool **)

let rec lazy_forallb2 f l l' =
  match l with
  | [] -> (match l' with
           | [] -> true
           | _ :: _ -> false)
  | hd :: tl ->
    (match l' with
     | [] -> false
     | hd' :: tl' -> if f hd hd' then lazy_forallb2 f tl tl' else false)

(** val eqb_template_term : term -> term -> bool **)

let rec eqb_template_term x y =
  match x with
  | Rocq_tRel n -> (match y with
                    | Rocq_tRel m -> reflect_nat n m
                    | _ -> false)
  | Rocq_tVar n ->
    (match y with
     | Rocq_tVar m -> IdentOT.reflect_eq_string n m
     | _ -> false)
  | Rocq_tEvar (n, xs) ->
    (match y with
     | Rocq_tEvar (m, ys) ->
       if reflect_nat n m
       then lazy_forallb2 eqb_template_term xs ys
       else false
     | _ -> false)
  | Rocq_tSort s ->
    (match y with
     | Rocq_tSort s' -> Sort.reflect_eq_sort Universe.reflect_eq s s'
     | _ -> false)
  | Rocq_tCast (t, k, a) ->
    (match y with
     | Rocq_tCast (t', k', a') ->
       if if reflect_cast_kind k k' then eqb_template_term t t' else false
       then eqb_template_term a a'
       else false
     | _ -> false)
  | Rocq_tProd (na, a, b) ->
    (match y with
     | Rocq_tProd (na', a', b') ->
       if if reflect_aname na na' then eqb_template_term a a' else false
       then eqb_template_term b b'
       else false
     | _ -> false)
  | Rocq_tLambda (na, a, b) ->
    (match y with
     | Rocq_tLambda (na', a', b') ->
       if if reflect_aname na na' then eqb_template_term a a' else false
       then eqb_template_term b b'
       else false
     | _ -> false)
  | Rocq_tLetIn (na, b, a, t) ->
    (match y with
     | Rocq_tLetIn (na', b', a', t') ->
       if if if reflect_aname na na' then eqb_template_term b b' else false
          then eqb_template_term a a'
          else false
       then eqb_template_term t t'
       else false
     | _ -> false)
  | Rocq_tApp (f, args) ->
    (match y with
     | Rocq_tApp (f', args') ->
       if eqb_template_term f f'
       then lazy_forallb2 eqb_template_term args args'
       else false
     | _ -> false)
  | Rocq_tConst (c, u) ->
    (match y with
     | Rocq_tConst (c', u') ->
       if Kername.reflect_kername c c'
       then reflect_list Universe.reflect_eq u u'
       else false
     | _ -> false)
  | Rocq_tInd (i, u) ->
    (match y with
     | Rocq_tInd (i', u') ->
       if reflect_eq_inductive i i'
       then reflect_list Universe.reflect_eq u u'
       else false
     | _ -> false)
  | Rocq_tConstruct (i, k, u) ->
    (match y with
     | Rocq_tConstruct (i', k', u') ->
       if if reflect_eq_inductive i i' then reflect_nat k k' else false
       then reflect_list Universe.reflect_eq u u'
       else false
     | _ -> false)
  | Rocq_tCase (ci, p, c, brs) ->
    (match y with
     | Rocq_tCase (ci', p', c', brs') ->
       (&&)
         (if if (&&)
                  (if (&&)
                        (if reflect_case_info ci ci'
                         then lazy_forallb2 eqb_template_term p.pparams
                                p'.pparams
                         else false)
                        (reflect_list Universe.reflect_eq p.puinst p'.puinst)
                   then reflect_list reflect_aname p.pcontext p'.pcontext
                   else false)
                  (eqb_template_term p.preturn p'.preturn)
             then (match p.pinvert with
                   | Some l ->
                     (match p'.pinvert with
                      | Some l' -> lazy_forallb2 eqb_template_term l l'
                      | None -> false)
                   | None ->
                     (match p'.pinvert with
                      | Some _ -> false
                      | None -> true))
             else false
          then eqb_template_term c c'
          else false)
         (lazy_forallb2 (fun b b' ->
           (&&) (reflect_list reflect_aname b.bcontext b'.bcontext)
             (eqb_template_term b.bbody b'.bbody))
           brs brs')
     | _ -> false)
  | Rocq_tProj (pr, c) ->
    (match y with
     | Rocq_tProj (pr', c') ->
       if reflect_eq_projection pr pr' then eqb_template_term c c' else false
     | _ -> false)
  | Rocq_tFix (ds, n) ->
    (match y with
     | Rocq_tFix (ds', n') ->
       if reflect_nat n n'
       then lazy_forallb2 (fun d d' ->
              if (&&)
                   (if eqb_template_term d.dtype d'.dtype
                    then eqb_template_term d.dbody d'.dbody
                    else false)
                   (reflect_nat d.rarg d'.rarg)
              then reflect_aname d.dname d'.dname
              else false) ds ds'
       else false
     | _ -> false)
  | Rocq_tCoFix (ds, n) ->
    (match y with
     | Rocq_tCoFix (ds', n') ->
       if reflect_nat n n'
       then lazy_forallb2 (fun d d' ->
              if (&&)
                   (if eqb_template_term d.dtype d'.dtype
                    then eqb_template_term d.dbody d'.dbody
                    else false)
                   (reflect_nat d.rarg d'.rarg)
              then reflect_aname d.dname d'.dname
              else false) ds ds'
       else false
     | _ -> false)
  | Rocq_tInt i ->
    (match y with
     | Rocq_tInt i' -> reflect_prim_int i i'
     | _ -> false)
  | Rocq_tFloat f ->
    (match y with
     | Rocq_tFloat f' -> reflect_prim_float f f'
     | _ -> false)
  | Rocq_tString s ->
    (match y with
     | Rocq_tString s' -> reflect_eq_pstring s s'
     | _ -> false)
  | Rocq_tArray (u, xs, d, a) ->
    (match y with
     | Rocq_tArray (u', xs', d', a') ->
       if (&&)
            (if Universe.reflect_eq u u'
             then lazy_forallb2 eqb_template_term xs xs'
             else false)
            (eqb_template_term d d')
       then eqb_template_term a a'
       else false
     | _ -> false)
