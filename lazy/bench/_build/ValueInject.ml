open Ast0
open Datatypes
open IL
open ILLazyMachine
open LazyFront
open List0
open Nat0
open ValueInstance
open ValueView

(** val memb_at : lists -> int -> leaf -> bool **)

let memb_at ls k = function
| Latom a ->
  (match a with
   | AHyp j ->
     (||) ((fun (n : int) (m : int) -> n < m) j k)
       (existsb (eqb_latom (AHyp (sub j k))) ls.l_atoms)
   | _ -> existsb (eqb_latom a) ls.l_atoms)
| Lctor (i, n, u) -> existsb (eq_ctor ((i, n), u)) ls.l_ctors
| Lind (i, b) -> existsb (eq_ind (i, b)) ls.l_inds
| Linst (u, o) -> existsb (eq_inst (u, o)) ls.l_insts
| Lproj p -> existsb (eq_proj p) ls.l_projs
| Lbad -> false

(** val icode : vprog -> int -> int -> term -> il **)

let icode p d k t =
  trans_at (Obj.magic p.vp_decls) (vtbd p d)
    (front_level (Obj.magic p.vp_decls)) strict_policy k (Obj.magic t)

(** val vinject : vprog -> int -> tvalue list -> term -> tvalue option **)

let vinject p d env t =
  let c = icode p d (length env) t in
  if (&&)
       ((&&)
         (forallb (memb_at p.vp_P.lp_lists (sub d (length p.vp_ctx)))
           (leaves_at (front_level (Obj.magic p.vp_decls))
             (Obj.magic p.vp_decls) (length env) (Obj.magic t)))
         (iclosed (length env) c))
       (ifix_ok c)
  then Some (vsusp p c env)
  else None
