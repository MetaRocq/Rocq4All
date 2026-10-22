open All_Forall
open Ast0
open BasicAst
open Classes0
open Datatypes
open IL
open ILLazyMachine
open Kernames
open LazyFront
open LazyIndex
open List0
open ListDef
open MRList
open MROption
open PrimFloat
open PrimInt63
open PrimString
open TemplateBasicAst
open TemplateConversion
open Universes0
open ValueDepth
open ValueSpec
open Bytestring

module T = Ast0

module E = Env

type hdl =
| HdCtor of int
| HdAtom of int

(** val memb0 : lists -> leaf -> bool **)

let memb0 ls = function
| Latom a ->
  (match a with
   | AHyp _ -> false
   | _ -> existsb (eqb_latom a) ls.l_atoms)
| Lctor (i, n, u) -> existsb (eq_ctor ((i, n), u)) ls.l_ctors
| Lind (i, b) -> existsb (eq_ind (i, b)) ls.l_inds
| Linst (u, o) -> existsb (eq_inst (u, o)) ls.l_insts
| Lproj p -> existsb (eq_proj p) ls.l_projs
| Lbad -> false

type dcode = T.term * ((int * il) * tvalue) option

(** val dc_mk :
    E.global_declarations -> lazy_prog -> (il -> tvalue) -> int -> T.term ->
    dcode **)

let dc_mk decls p0 susp k t0 =
  let lvl = front_level (Obj.magic decls) in
  if forallb (memb0 p0.lp_lists)
       (leaves_at lvl (Obj.magic decls) k (Obj.magic t0))
  then let c =
         trans_at (Obj.magic decls) (tb_at p0.lp_tb p0.lp_ng 0) lvl
           strict_policy k (Obj.magic t0)
       in
       if (&&) (iclosed k c) (ifix_ok c)
       then (t0, (Some ((k, c), (susp c))))
       else (t0, None)
  else (t0, None)

(** val dc_tel :
    E.global_declarations -> lazy_prog -> (il -> tvalue) -> E.context ->
    dcode list **)

let dc_tel decls p0 susp tel =
  mapi (fun j d -> dc_mk decls p0 susp j (Obj.magic decl_term d)) tel

type dentry = { de_decl_t : E.global_decl option Thunk.Thunk.thunk;
                de_tel_t : (E.context * dcode list) option Thunk.Thunk.thunk;
                de_rec_t : (E.context * dcode list) option Thunk.Thunk.thunk;
                de_ty_t : dcode option Thunk.Thunk.thunk;
                de_projs_t : dcode list Thunk.Thunk.thunk }

(** val de_decl : dentry -> E.global_decl option **)

let de_decl e =
  Lazy.force e.de_decl_t

(** val de_tel : dentry -> (E.context * dcode list) option **)

let de_tel e =
  Lazy.force e.de_tel_t

(** val de_rec : dentry -> (E.context * dcode list) option **)

let de_rec e =
  Lazy.force e.de_rec_t

(** val de_ty : dentry -> dcode option **)

let de_ty e =
  Lazy.force e.de_ty_t

(** val de_projs : dentry -> dcode list **)

let de_projs e =
  Lazy.force e.de_projs_t

(** val de_empty : dentry **)

let de_empty =
  { de_decl_t = (Lazy.from_val None); de_tel_t = (Lazy.from_val None);
    de_rec_t = (Lazy.from_val None); de_ty_t = (Lazy.from_val None);
    de_projs_t = (Lazy.from_val []) }

(** val mk_entry :
    E.global_declarations -> lazy_prog -> (il -> tvalue) -> hdl -> dentry **)

let mk_entry decls p0 susp h =
  let tel_of = fun tel -> (tel, (dc_tel decls p0 susp tel)) in
  (match h with
   | HdCtor r ->
     let (p, u) = p0.lp_tb.tb_ctor_of r in
     let (i, k) = p in
     { de_decl_t =
     ((fun f -> lazy (f ())) (fun _ ->
       Obj.magic template_lookup decls i.inductive_mind));
     de_tel_t =
     ((fun f -> lazy (f ())) (fun _ ->
       option_map (fun pat ->
         let (md, cd) = pat in
         tel_of (template_constructor_telescope i u md cd))
         (template_constructor (Obj.magic decls) i k)));
     de_rec_t = (Lazy.from_val None); de_ty_t = (Lazy.from_val None);
     de_projs_t = (Lazy.from_val []) }
   | HdAtom g ->
     (match p0.lp_tb.tb_atom_of g with
      | AConst (c, u) ->
        let d =
          (fun f -> lazy (f ())) (fun _ ->
            template_lookup (Obj.magic decls) c)
        in
        { de_decl_t = (Obj.magic d); de_tel_t = (Lazy.from_val None);
        de_rec_t = (Lazy.from_val None); de_ty_t =
        ((fun f -> lazy (f ())) (fun _ ->
          match Lazy.force d with
          | Some g0 ->
            (match g0 with
             | TemplateConversion.E.ConstantDecl cb ->
               Some
                 (dc_mk decls p0 susp 0
                   (subst_instance T.subst_instance_constr u
                     (Obj.magic E.cst_type cb)))
             | TemplateConversion.E.InductiveDecl _ -> None)
          | None -> None));
        de_projs_t = (Lazy.from_val []) }
      | AInd (i, u) ->
        let oi =
          (fun f -> lazy (f ())) (fun _ ->
            template_inductive (Obj.magic decls) i)
        in
        { de_decl_t =
        ((fun f -> lazy (f ())) (fun _ ->
          Obj.magic template_lookup decls i.inductive_mind));
        de_tel_t =
        ((fun f -> lazy (f ())) (fun _ ->
          option_map (fun pat ->
            let (md, id) = pat in
            tel_of (template_inductive_telescope u md id)) (Lazy.force oi)));
        de_rec_t =
        ((fun f -> lazy (f ())) (fun _ ->
          match Lazy.force oi with
          | Some p ->
            let (md, id) = p in
            option_map (fun cd ->
              tel_of (template_constructor_telescope i u md (Obj.magic cd)))
              (nth_error (E.ind_ctors (Obj.magic id)) 0)
          | None -> None));
        de_ty_t = (Lazy.from_val None); de_projs_t =
        ((fun f -> lazy (f ())) (fun _ ->
          match Lazy.force oi with
          | Some p ->
            let (md, id) = p in
            map (fun pd ->
              dc_mk decls p0 susp (Stdlib.Int.succ
                (E.ind_npars (Obj.magic md)))
                (subst_instance T.subst_instance_constr u
                  (Obj.magic E.proj_type pd)))
              (E.ind_projs (Obj.magic id))
          | None -> [])) }
      | _ -> de_empty))

type dcache = { dc_ctors : dentry Thunk.Thunk.thunk arr;
                dc_atoms : dentry Thunk.Thunk.thunk arr;
                dc_names : E.global_decl option Thunk.Thunk.thunk
                           EnvMap.EnvMap.t }

(** val dc_keys : lists -> kername list **)

let dc_keys ls =
  app
    (flat_map (fun a ->
      match a with
      | AConst (c, _) -> c :: []
      | AInd (i, _) -> i.inductive_mind :: []
      | _ -> []) ls.l_atoms)
    (map (fun x -> (fst x).inductive_mind) ls.l_inds)

(** val dc_names_of :
    E.global_declarations -> kername list -> E.global_decl option
    Thunk.Thunk.thunk EnvMap.EnvMap.t **)

let dc_names_of decls ks =
  fold_left (fun m c ->
    EnvMap.EnvMap.add c
      ((fun f -> lazy (f ())) (fun _ -> Obj.magic template_lookup decls c)) m)
    ks EnvMap.EnvMap.empty

(** val dc_build :
    E.global_declarations -> lazy_prog -> (il -> tvalue) -> dcache **)

let dc_build decls p0 susp =
  { dc_ctors =
    (arr_of
      (map (fun r ->
        (fun f -> lazy (f ())) (fun _ -> mk_entry decls p0 susp (HdCtor r)))
        (seq 0 (length p0.lp_lists.l_ctors))));
    dc_atoms =
    (arr_of
      (map (fun g ->
        (fun f -> lazy (f ())) (fun _ -> mk_entry decls p0 susp (HdAtom g)))
        (seq 0 p0.lp_ng)));
    dc_names = (dc_names_of decls (dc_keys p0.lp_lists)) }

(** val dc_entry : dcache -> (hdl -> dentry) -> hdl -> dentry **)

let dc_entry c fallback h = match h with
| HdCtor r ->
  (match arr_get c.dc_ctors r with
   | Some th -> Lazy.force th
   | None -> fallback h)
| HdAtom g ->
  (match arr_get c.dc_atoms g with
   | Some th -> Lazy.force th
   | None -> fallback h)

(** val dc_lookup :
    dcache -> E.global_declarations -> kername -> E.global_decl option **)

let dc_lookup c decls c0 =
  match EnvMap.EnvMap.lookup c0 c.dc_names with
  | Some th -> Lazy.force th
  | None -> Obj.magic template_lookup decls c0
