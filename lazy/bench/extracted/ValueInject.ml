open Ast0
open Datatypes
open IL
open ILLazyMachine
open LazyFront
open List0
open Nat0
open ValueInstance
open ValueView

(** val memb_at : lazy_prog -> int -> leaf -> bool **)

let memb_at p0 k l =
  let ix = p0.lp_ix in
  (match l with
   | Latom a ->
     (match a with
      | AHyp j ->
        (||) ((fun (n : int) (m : int) -> n < m) j k)
          (ix_has akey eqb_latom ix.ix_atoms (AHyp (sub j k)))
      | _ -> ix_has akey eqb_latom ix.ix_atoms a)
   | Lctor (i, n, u) -> ix_has ckey eq_ctor ix.ix_ctors ((i, n), u)
   | Lind (i, b) -> ix_has ikey eq_ind ix.ix_inds (i, b)
   | Linst (u, o) -> ix_has ukey eq_inst ix.ix_insts (u, o)
   | Lproj p -> ix_has pkey eq_proj ix.ix_projs p
   | Lbad -> false)

(** val icode : vprog -> int -> int -> term -> il **)

let icode p d k t =
  trans_at (Obj.magic p.vp_decls) (vtbd p d)
    (front_level (Obj.magic p.vp_decls)) strict_policy k (Obj.magic t)

(** val vinject : vprog -> int -> tvalue list -> term -> tvalue option **)

let vinject p d env t =
  let c = icode p d (length env) t in
  if (&&)
       ((&&)
         (forallb (memb_at p.vp_P (sub d (length p.vp_ctx)))
           (leaves_at (front_level (Obj.magic p.vp_decls))
             (Obj.magic p.vp_decls) (length env) (Obj.magic t)))
         (iclosed (length env) c))
       (ifix_ok c)
  then Some (vsusp p c env)
  else None
