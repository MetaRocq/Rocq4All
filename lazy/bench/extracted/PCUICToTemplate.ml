open All_Forall
open Ast0
open BasicAst
open CRelationClasses
open Classes0
open Datatypes
open Kernames
open ListDef
open MRList
open MROption
open MRProd
open MRReflect
open Nat0
open PCUICAst
open PCUICPrimitive
open PeanoNat
open PrimFloat
open PrimInt63
open PrimString
open Primitive
open ReflectEq
open Signature
open Specif
open TemplateBasicAst
open UnivConstraintType
open Universes0
open Bytestring
open Config0

type __ = Obj.t

module P = PCUICAst

module PE = PCUICEnvironment

module T = Ast0

module TE = Env

module TB = TemplateBasicAst

(** val trans_prim : (P.term -> T.term) -> P.term prim_val -> T.term **)

let trans_prim f p =
  match projT2 p with
  | Rocq_primIntModel i -> T.Rocq_tInt i
  | Rocq_primFloatModel x -> T.Rocq_tFloat x
  | Rocq_primStringModel s -> T.Rocq_tString s
  | Rocq_primArrayModel a ->
    T.Rocq_tArray (a.array_universe, (map f a.array_value),
      (f a.array_default), (f a.array_type))

(** val trans : P.term -> T.term **)

let rec trans = function
| P.Rocq_tRel n -> T.Rocq_tRel n
| P.Rocq_tVar i -> T.Rocq_tVar i
| P.Rocq_tEvar (n, args) -> T.Rocq_tEvar (n, (map trans args))
| P.Rocq_tSort s -> T.Rocq_tSort s
| P.Rocq_tProd (na, _, _, a, b) -> T.Rocq_tProd (na, (trans a), (trans b))
| P.Rocq_tLambda (na, _, _, a, _, b) ->
  T.Rocq_tLambda (na, (trans a), (trans b))
| P.Rocq_tLetIn (na, _, b, a, t1, _) ->
  T.Rocq_tLetIn (na, (trans b), (trans a), (trans t1))
| P.Rocq_tApp (_, _, _, _, _, f, a) -> T.mkApps (trans f) ((trans a) :: [])
| P.Rocq_tConst (kn, u) -> T.Rocq_tConst (kn, u)
| P.Rocq_tInd (ind, u, args) ->
  T.mkApps (T.Rocq_tInd (ind, u)) (map trans args)
| P.Rocq_tConstruct (ind, i, u, args) ->
  T.mkApps (T.Rocq_tConstruct (ind, i, u)) (map trans args)
| P.Rocq_tCase (ci, p, c, brs) ->
  T.Rocq_tCase (ci, { T.puinst = (P.puinst p); T.pparams =
    (map trans (P.pparams p)); T.pcontext =
    (map (fun c0 -> c0.BasicAst.decl_name) (P.pcontext p)); T.preturn =
    (trans (P.preturn p)); T.pinvert = (Some (map trans (P.pindices p))) },
    (trans c),
    (map (fun b -> { T.bcontext =
      (map (fun c0 -> c0.BasicAst.decl_name) (P.bcontext b)); T.bbody =
      (trans (P.bbody b)) }) brs))
| P.Rocq_tProj (pr, _, _, _, c) -> T.Rocq_tProj (pr, (trans c))
| P.Rocq_tFix (defs, i) ->
  T.Rocq_tFix
    ((map (fun d ->
       Obj.magic { TB.dname = d.BasicAst.dname; TB.dtype =
         (trans d.BasicAst.dtype); TB.dbody = (trans d.BasicAst.dbody);
         TB.rarg = d.BasicAst.rarg })
       defs),
    i)
| P.Rocq_tCoFix (defs, i) ->
  T.Rocq_tCoFix
    ((map (fun d ->
       Obj.magic { TB.dname = d.BasicAst.dname; TB.dtype =
         (trans d.BasicAst.dtype); TB.dbody = (trans d.BasicAst.dbody);
         TB.rarg = d.BasicAst.rarg })
       defs),
    i)
| P.Rocq_tPrim p -> trans_prim trans p

(** val trans_decl :
    (Sort.t, term) BasicAst.context_decl -> TE.context_decl **)

let trans_decl d =
  Obj.magic { TB.decl_name = d.BasicAst.decl_name; TB.decl_body =
    (option_map (Obj.magic trans) d.BasicAst.decl_body); TB.decl_type =
    (trans (Obj.magic d).BasicAst.decl_type) }

(** val trans_local : PE.context -> TE.context **)

let trans_local _UU0393_ =
  map trans_decl _UU0393_

(** val abstract_inductive_block :
    kername -> int -> int -> Instance.t -> T.term -> T.term **)

let rec abstract_inductive_block kn ninds k u = function
| T.Rocq_tRel i ->
  T.Rocq_tRel
    (if (fun (n : int) (m : int) -> n <= m) k i then (+) ninds i else i)
| T.Rocq_tEvar (n, args) ->
  T.Rocq_tEvar (n, (map (abstract_inductive_block kn ninds k u) args))
| T.Rocq_tCast (t1, ck, a) ->
  T.Rocq_tCast ((abstract_inductive_block kn ninds k u t1), ck,
    (abstract_inductive_block kn ninds k u a))
| T.Rocq_tProd (na, a, b) ->
  T.Rocq_tProd (na, (abstract_inductive_block kn ninds k u a),
    (abstract_inductive_block kn ninds (Stdlib.Int.succ k) u b))
| T.Rocq_tLambda (na, a, b) ->
  T.Rocq_tLambda (na, (abstract_inductive_block kn ninds k u a),
    (abstract_inductive_block kn ninds (Stdlib.Int.succ k) u b))
| T.Rocq_tLetIn (na, b, a, t1) ->
  T.Rocq_tLetIn (na, (abstract_inductive_block kn ninds k u b),
    (abstract_inductive_block kn ninds k u a),
    (abstract_inductive_block kn ninds (Stdlib.Int.succ k) u t1))
| T.Rocq_tApp (f, args) ->
  T.mkApps (abstract_inductive_block kn ninds k u f)
    (map (abstract_inductive_block kn ninds k u) args)
| T.Rocq_tInd (ind, ui) ->
  if (&&)
       ((&&) (Kername.reflect_kername ind.inductive_mind kn)
         ((fun (n : int) (m : int) -> n < m) ind.inductive_ind ninds))
       (reflect_list Universe.reflect_eq ui u)
  then T.Rocq_tRel ((+) k (sub ninds (Stdlib.Int.succ ind.inductive_ind)))
  else T.Rocq_tInd (ind, ui)
| T.Rocq_tCase (ci, p, c, brs) ->
  T.Rocq_tCase (ci, { T.puinst = (T.puinst p); T.pparams =
    (map (abstract_inductive_block kn ninds k u) (T.pparams p)); T.pcontext =
    (T.pcontext p); T.preturn =
    (abstract_inductive_block kn ninds ((+) (length (T.pcontext p)) k) u
      (T.preturn p));
    T.pinvert =
    (option_map (map (abstract_inductive_block kn ninds k u)) (T.pinvert p)) },
    (abstract_inductive_block kn ninds k u c),
    (map (fun b -> { T.bcontext = (T.bcontext b); T.bbody =
      (abstract_inductive_block kn ninds ((+) (length (T.bcontext b)) k) u
        (T.bbody b)) })
      brs))
| T.Rocq_tProj (pr, c) ->
  T.Rocq_tProj (pr, (abstract_inductive_block kn ninds k u c))
| T.Rocq_tFix (defs, i) ->
  T.Rocq_tFix
    ((map
       (Obj.magic TB.map_def (abstract_inductive_block kn ninds k u)
         (abstract_inductive_block kn ninds ((+) (length defs) k) u))
       defs),
    i)
| T.Rocq_tCoFix (defs, i) ->
  T.Rocq_tCoFix
    ((map
       (Obj.magic TB.map_def (abstract_inductive_block kn ninds k u)
         (abstract_inductive_block kn ninds ((+) (length defs) k) u))
       defs),
    i)
| T.Rocq_tArray (ui, elems, d, a) ->
  T.Rocq_tArray (ui, (map (abstract_inductive_block kn ninds k u) elems),
    (abstract_inductive_block kn ninds k u d),
    (abstract_inductive_block kn ninds k u a))
| x -> x

(** val abstract_block_context :
    kername -> int -> int -> Instance.t -> TE.context -> TE.context **)

let abstract_block_context kn ninds base u _UU0393_ =
  mapi (fun i d ->
    Obj.magic TB.map_decl
      (abstract_inductive_block kn ninds
        ((+) base (sub (Nat.pred (length _UU0393_)) i)) u)
      d)
    _UU0393_

(** val trans_constructor_body :
    kername -> int -> int -> Instance.t -> PE.constructor_body ->
    TE.constructor_body **)

let trans_constructor_body kn ninds npars u d =
  { TE.cstr_name = (PE.cstr_name d); TE.cstr_args =
    (abstract_block_context kn ninds npars u (trans_local (PE.cstr_args d)));
    TE.cstr_indices =
    (map (fun t0 ->
      Obj.magic abstract_inductive_block kn ninds
        ((+) npars (length (PE.cstr_args d))) u (trans (Obj.magic t0)))
      (PE.cstr_indices d));
    TE.cstr_type =
    (Obj.magic abstract_inductive_block kn ninds 0 u
      (trans (Obj.magic PE.cstr_type d)));
    TE.cstr_arity = (PE.cstr_arity d) }

(** val trans_projection_body : PE.projection_body -> TE.projection_body **)

let trans_projection_body d =
  { TE.proj_name = (PE.proj_name d); TE.proj_relevance =
    (PE.proj_relevance d); TE.proj_type = (Obj.magic trans (PE.proj_type d)) }

(** val trans_one_ind_body :
    kername -> int -> int -> Instance.t -> PE.one_inductive_body ->
    TE.one_inductive_body option **)

let trans_one_ind_body kn ninds npars u d =
  option_map (fun kelim -> { TE.ind_name = (PE.ind_name d); TE.ind_indices =
    (trans_local (PE.ind_indices d)); TE.ind_sort = (PE.ind_sort d);
    TE.ind_type = (Obj.magic trans (PE.ind_type d)); TE.ind_kelim = kelim;
    TE.ind_ctors =
    (map (trans_constructor_body kn ninds npars u) (PE.ind_ctors d));
    TE.ind_projs = (map trans_projection_body (PE.ind_projs d));
    TE.ind_relevance = (PE.ind_relevance d) }) (PE.ind_kelim d)

(** val trans_constant_body : PE.constant_body -> TE.constant_body **)

let trans_constant_body d =
  { TE.cst_type = (Obj.magic trans (PE.cst_type d)); TE.cst_body =
    (option_map (Obj.magic trans) (PE.cst_body d)); TE.cst_universes =
    (PE.cst_universes d); TE.cst_relevance = (PE.cst_relevance d) }

(** val trans_minductive_body :
    kername -> PE.mutual_inductive_body -> TE.mutual_inductive_body option **)

let trans_minductive_body kn d =
  option_map (fun bodies -> { TE.ind_finite = (PE.ind_finite d);
    TE.ind_npars = (PE.ind_npars d); TE.ind_params =
    (trans_local (PE.ind_params d)); TE.ind_bodies = bodies;
    TE.ind_universes = (PE.ind_universes d); TE.ind_variance =
    (PE.ind_variance d) })
    (map_option_out
      (map
        (trans_one_ind_body kn (length (PE.ind_bodies d))
          (length (PE.ind_params d))
          (Instance.of_level_instance
            (abstract_instance (PE.ind_universes d))))
        (PE.ind_bodies d)))

(** val trans_global_decl :
    kername -> PE.global_decl -> TE.global_decl option **)

let trans_global_decl kn = function
| PE.ConstantDecl d0 -> Some (TE.ConstantDecl (trans_constant_body d0))
| PE.InductiveDecl d0 ->
  option_map (fun x -> TE.InductiveDecl x) (trans_minductive_body kn d0)

(** val trans_global_decls :
    PE.global_declarations -> TE.global_declarations option **)

let trans_global_decls ds =
  map_option_out
    (map (fun kd ->
      option_map (fun d -> ((fst kd), d))
        (trans_global_decl (fst kd) (snd kd)))
      ds)
