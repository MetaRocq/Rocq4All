(* Distributed under the terms of the MIT license. *)
(** * The structural guard computes

    Hand-built fixpoints over [nat] and over an [Acc]-like block whose only
    constructor takes a function into the block.  The guard accepts a block
    exactly when it has the shape of a recursor's minor premises
    ([PCUICFixShape.v]): the type of a definition is a product over the
    inductive, its body a [match] on the recursive argument, possibly under
    further binders passed on or changed by the calls, and every
    recursive call is on a recursive argument of the constructor, possibly
    applied, as in [Acc].  A deep match, a [let] or a call on the argument
    itself are rejected, as are a definition whose type is not a product over
    the inductive and every cofixpoint, and a match at another universe
    instance than the type of its scrutinee, or with a propositional return
    type for a non-propositional definition, a call at other indices than
    those of its recursive argument, and a call whose applications are
    propositional against the types.  So are a definition whose products
    are not all propositional or all informative as its result, a block
    mixing propositional and informative definitions or recursing at
    different universe instances, parameters mentioning the indices, index
    binders of other types than the indices, and an inductive whose
    constructors are recursive at other parameters.
    The other annotations are dummies:
    the guard does not read them. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICGuardSpec.
Set Default Goal Selector "!".

Definition g_name : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition g_sort := Sort.type0.
Definition g_dummy := tSort Sort.type0.

Definition nat_kn : kername := (MPfile ["StructuralGuard"], "nat").
Definition acc_kn : kername := (MPfile ["StructuralGuard"], "acc").
Definition vec_kn : kername := (MPfile ["StructuralGuard"], "vec").
Definition ivec_kn : kername := (MPfile ["StructuralGuard"], "ivec").
Definition ulst_kn : kername := (MPfile ["StructuralGuard"], "ulst").
Definition nlst_kn : kername := (MPfile ["StructuralGuard"], "nlst").

Definition body_with (name : ident) ctors : one_inductive_body :=
  {| ind_name := name; ind_indices := []; ind_sort := g_sort; ind_type := g_dummy;
     ind_type_sort := Sort.type1; ind_kelim := Some IntoAny; ind_ctors := ctors;
     ind_projs := []; ind_relevance := Relevant |}.

Definition block_with body : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 0; ind_params := []; ind_bodies := [body];
     ind_universes := Monomorphic_ctx; ind_variance := None |}.

Definition ctor (name : ident) (args : context) : constructor_body :=
  {| cstr_name := name; cstr_args := args; cstr_indices := [];
     cstr_type := g_dummy; cstr_arity := #|args| |}.

Definition g_inst := abstract_ind_instance (block_with (body_with "nat" [])).
Definition natT := tInd (mkInd nat_kn 0) g_inst [].
Definition accT := tInd (mkInd acc_kn 0) g_inst [].

(** [nat], and [acc] with [mk : (nat -> acc) -> acc]. *)
Definition nat_block :=
  block_with (body_with "nat" [ctor "O" []; ctor "S" [vass g_name g_sort natT]]).
Definition acc_block :=
  block_with (body_with "acc"
    [ctor "mk" [vass g_name g_sort (tProd g_name g_sort g_sort natT accT)]]).

(** [vec : nat -> Type] with [vnil : vec O] and [vcons n (v : vec n) : vec (S n)]. *)
Definition vecT i := tInd (mkInd vec_kn 0) g_inst [i].
Definition vec_block :=
  block_with
    {| ind_name := "vec"; ind_indices := [vass g_name g_sort natT]; ind_sort := g_sort;
       ind_type := g_dummy; ind_type_sort := Sort.type1; ind_kelim := Some IntoAny;
       ind_ctors :=
         [{| cstr_name := "vnil"; cstr_args := []; cstr_indices := [tConstruct (mkInd nat_kn 0) 0 g_inst []];
             cstr_type := g_dummy; cstr_arity := 0 |};
          {| cstr_name := "vcons"; cstr_args := [vass g_name g_sort (vecT (tRel 0)); vass g_name g_sort natT];
             cstr_indices := [tConstruct (mkInd nat_kn 0) 1 g_inst [tRel 1]];
             cstr_type := g_dummy; cstr_arity := 2 |}];
       ind_projs := []; ind_relevance := Relevant |}.

(** [ivec : Type -> nat -> Type], with a parameter and an index, and
    [inil A : ivec A O]. *)
Definition ivecT A i := tInd (mkInd ivec_kn 0) g_inst [A; i].
Definition ivec_block :=
  {| ind_finite := Finite; ind_npars := 1; ind_params := [vass g_name g_sort g_dummy];
     ind_bodies :=
       [{| ind_name := "ivec"; ind_indices := [vass g_name g_sort natT]; ind_sort := g_sort;
           ind_type := g_dummy; ind_type_sort := Sort.type1; ind_kelim := Some IntoAny;
           ind_ctors :=
             [{| cstr_name := "inil"; cstr_args := [];
                 cstr_indices := [tConstruct (mkInd nat_kn 0) 0 g_inst []];
                 cstr_type := g_dummy; cstr_arity := 0 |}];
           ind_projs := []; ind_relevance := Relevant |}];
     ind_universes := Monomorphic_ctx; ind_variance := None |}.

(** Lists with a parameter [A]: [ucons : ulst A -> ulst A], recursive at
    the parameter, and [ncons : nlst nat -> nlst A], recursive at another
    one. *)
Definition lst_block (kn : kername) (name : ident) (par : term) :=
  {| ind_finite := Finite; ind_npars := 1; ind_params := [vass g_name g_sort g_dummy];
     ind_bodies :=
       [{| ind_name := name; ind_indices := []; ind_sort := g_sort;
           ind_type := g_dummy; ind_type_sort := Sort.type1; ind_kelim := Some IntoAny;
           ind_ctors := [ctor "nil" []; ctor "cons" [vass g_name g_sort (tInd (mkInd kn 0) g_inst [par])]];
           ind_projs := []; ind_relevance := Relevant |}];
     ind_universes := Monomorphic_ctx; ind_variance := None |}.

Definition g_env : global_env :=
  add_global_decl
    (add_global_decl
      (add_global_decl
        (add_global_decl
          (add_global_decl (add_global_decl empty_global_env (nat_kn, InductiveDecl nat_block))
             (acc_kn, InductiveDecl acc_block))
          (vec_kn, InductiveDecl vec_block))
        (ivec_kn, InductiveDecl ivec_block))
      (ulst_kn, InductiveDecl (lst_block ulst_kn "ulst" (tRel 0))))
    (nlst_kn, InductiveDecl (lst_block nlst_kn "nlst" natT)).

Definition zero := tConstruct (mkInd nat_kn 0) 0 g_inst [].
Definition succ t := tConstruct (mkInd nat_kn 0) 1 g_inst [t].
Definition lam t := tLambda g_name g_sort g_sort g_dummy g_dummy t.
Definition app u v := tApp g_name g_sort g_sort g_dummy g_dummy u v.
Definition letin b t := tLetIn g_name g_sort b g_dummy t g_dummy.

Definition pred_of (ind : kername) :=
  {| pparams := []; pindices := []; psort := g_sort; puinst := g_inst;
     pcontext := [vass g_name g_sort g_dummy]; preturn := g_dummy |}.

(** [match c with O => zero | S m => s end] at the predicate [p]; [m] is
    [tRel 0] in [s]. *)
Definition case_nat_at p c s :=
  tCase (mk_case_info (mkInd nat_kn 0) 0 Relevant) p c
    [mk_branch [] zero; mk_branch [vass g_name g_sort natT] s].
Definition case_nat := case_nat_at (pred_of nat_kn).

(** [match c with mk h => s end]; [h] is [tRel 0] in [s]. *)
Definition case_acc c s :=
  tCase (mk_case_info (mkInd acc_kn 0) 0 Relevant) (pred_of acc_kn) c
    [mk_branch [vass g_name g_sort g_dummy] s].

(** A definition of type [forall x : I, I]. *)
Definition fix_on ty rarg body : mfixpoint :=
  [{| dname := g_name; dtype := tProd g_name g_sort g_sort ty ty; dbody := body;
      rarg := rarg; dsort := g_sort |}].
Definition fix1 := fix_on natT.
Definition fix_acc := fix_on accT.

(** [match c with vnil => zero | vcons m w => s end]; [w] is [tRel 0] and
    [m] is [tRel 1] in [s]. *)
Definition case_vec c s :=
  tCase (mk_case_info (mkInd vec_kn 0) 0 Relevant)
    {| pparams := []; pindices := [tRel 1]; psort := g_sort; puinst := g_inst;
       pcontext := [vass g_name g_sort g_dummy; vass g_name g_sort g_dummy]; preturn := g_dummy |} c
    [mk_branch [] zero; mk_branch [vass g_name g_sort g_dummy; vass g_name g_sort g_dummy] s].

(** A definition of type [forall (n : nat) (v : vec n), nat], recursive on [v]. *)
Definition fix_vec body : mfixpoint :=
  [{| dname := g_name; dtype := tProd g_name g_sort g_sort natT (tProd g_name g_sort g_sort (vecT (tRel 0)) natT);
      dbody := body; rarg := 1; dsort := g_sort |}].

(** A definition of type [forall x y : nat, nat]. *)
Definition fix2 rarg body : mfixpoint :=
  [{| dname := g_name; dtype := tProd g_name g_sort g_sort natT (tProd g_name g_sort g_sort natT natT);
      dbody := body; rarg := rarg; dsort := g_sort |}].

(** A definition of type [forall n : nat, nat], its codomain annotated [s]. *)
Definition def_nat s body : def sort term :=
  {| dname := g_name; dtype := tProd g_name g_sort s natT natT; dbody := body;
     rarg := 0; dsort := g_sort |}.

(** A definition of type [forall (P : _) (n : nat), P n], its codomains
    annotated [s1] and [s2], recursive on [n]. *)
Definition fix_rect s1 s2 body : mfixpoint :=
  [{| dname := g_name; dtype := tProd g_name g_sort s1 g_dummy (tProd g_name g_sort s2 natT g_dummy);
      dbody := body; rarg := 1; dsort := g_sort |}].

(** A match on a [nat] whose return type has sort [s]. *)
Definition case_nat_s s := case_nat_at
  {| pparams := []; pindices := []; psort := s; puinst := g_inst;
     pcontext := [vass g_name g_sort g_dummy]; preturn := g_dummy |}.

(** An application whose codomain is annotated [s]. *)
Definition app_s s u v := tApp g_name g_sort s g_dummy g_dummy u v.

(** [match c with inil => zero end] at the parameter [A]. *)
Definition case_ivec A c :=
  tCase (mk_case_info (mkInd ivec_kn 0) 1 Relevant)
    {| pparams := [A]; pindices := [tRel 1]; psort := g_sort; puinst := g_inst;
       pcontext := [vass g_name g_sort g_dummy; vass g_name g_sort g_dummy]; preturn := g_dummy |} c
    [mk_branch [] zero].

(** [len A l := match l with nil => O | cons t => len A t end] on the
    list [kn]; in the branch [t] is [tRel 0], [l] is [tRel 1], [A] is
    [tRel 2] and [len] is [tRel 3]. *)
Definition lst_len (kn : kername) :=
  [{| dname := g_name; dsort := g_sort; rarg := 1;
      dtype := tProd g_name g_sort g_sort g_dummy
                 (tProd g_name g_sort g_sort (tInd (mkInd kn 0) g_inst [tRel 0]) natT);
      dbody := lam (lam (tCase (mk_case_info (mkInd kn 0) 1 Relevant)
                 {| pparams := [tRel 1]; pindices := []; psort := g_sort; puinst := g_inst;
                    pcontext := [vass g_name g_sort g_dummy]; preturn := g_dummy |} (tRel 0)
                 [mk_branch [] zero;
                  mk_branch [vass g_name g_sort g_dummy] (app (app (tRel 3) (tRel 2)) (tRel 0))])) |}].

Definition accepts b mfix := GuardDef.structural_guard b g_env mfix.

(** [guard_dec] computes too, through the sealed signature. *)
Definition decides b mfix :=
  if guard_dec b (empty_ext g_env) [] mfix then true else false.

(** ** Accepted *)

(** [f n := match n with O => O | S m => f m end].  In the branch [m] is
    [tRel 0], [n] is [tRel 1] and [f] is [tRel 2]. *)
Definition structural := fix1 0 (lam (case_nat (tRel 0) (app (tRel 2) (tRel 0)))).
Example guard_accepts_structural : accepts Fix structural = true.
Proof. vm_compute. reflexivity. Qed.
Example guard_decides_structural : decides Fix structural = true.
Proof. vm_compute. reflexivity. Qed.

(** One obligation per constructor. *)
Example obligations_structural :
  option_map (@List.length _) (FixShape.fix_obligations g_env structural) = Some 2.
Proof. vm_compute. reflexivity. Qed.

(** [g a := match a with mk h => g (h O) end]: a functional recursive
    argument applied to its arguments is a recursive call. *)
Definition functional :=
  fix_acc 0 (lam (case_acc (tRel 0) (app (tRel 2) (app (tRel 0) zero)))).
Example guard_accepts_functional_argument : accepts Fix functional = true.
Proof. vm_compute. reflexivity. Qed.

(** [add n m := match n with O => O | S p => S (add p m) end]: a binder after
    the recursive argument, passed on unchanged.  In the branch [p] is
    [tRel 0], [m] is [tRel 1], [n] is [tRel 2] and [add] is [tRel 3]. *)
Definition add_like :=
  fix2 0 (lam (lam (case_nat (tRel 1) (succ (app (app (tRel 3) (tRel 0)) (tRel 1)))))).
Example guard_accepts_trailing_binder : accepts Fix add_like = true.
Proof. vm_compute. reflexivity. Qed.

(** [f n a := match n with O => O | S p => f p (S a) end]: an accumulator. *)
Definition accumulator :=
  fix2 0 (lam (lam (case_nat (tRel 1) (app (app (tRel 3) (tRel 0)) (succ (tRel 1)))))).
Example guard_accepts_accumulator : accepts Fix accumulator = true.
Proof. vm_compute. reflexivity. Qed.

(** [vlen n v := match v with vnil => O | vcons m w => vlen m w end]: a call
    at the index [m] of the type of [w].  In the branch [w] is [tRel 0], [m]
    is [tRel 1], [v] is [tRel 2], [n] is [tRel 3] and [vlen] is [tRel 4]. *)
Definition vlen := fix_vec (lam (lam (case_vec (tRel 0) (app (app (tRel 4) (tRel 1)) (tRel 0))))).
Example guard_accepts_indexed : accepts Fix vlen = true.
Proof. vm_compute. reflexivity. Qed.

(** [rect P n := match n with O => O | S m => rect P m end], a recursor
    with a fixed argument [P], into a type and, with every codomain and the
    calls propositional, into a proposition.  In the branch [m] is [tRel 0],
    [n] is [tRel 1], [P] is [tRel 2] and [rect] is [tRel 3]. *)
Definition rect := fix_rect g_sort g_sort
  (lam (lam (case_nat (tRel 0) (app (app (tRel 3) (tRel 2)) (tRel 0))))).
Example guard_accepts_rect : accepts Fix rect = true.
Proof. vm_compute. reflexivity. Qed.

Definition rect_prop := fix_rect sProp sProp
  (lam (lam (case_nat_s sProp (tRel 0) (app_s sProp (app_s sProp (tRel 3) (tRel 2)) (tRel 0))))).
Example guard_accepts_rect_prop : accepts Fix rect_prop = true.
Proof. vm_compute. reflexivity. Qed.

(** [even n := match n with O => O | S m => odd m end] and [odd] alike.
    In the branches [m] is [tRel 0], [n] is [tRel 1], [odd] is [tRel 2]
    and [even] is [tRel 3]. *)
Definition even_odd :=
  [def_nat g_sort (lam (case_nat (tRel 0) (app (tRel 2) (tRel 0))));
   def_nat g_sort (lam (case_nat (tRel 0) (app (tRel 3) (tRel 0))))].
Example guard_accepts_mutual : accepts Fix even_odd = true.
Proof. vm_compute. reflexivity. Qed.

(** [ilen A n v := match v with inil => O end] on [ivec A n]. *)
Definition ilen :=
  [{| dname := g_name; dsort := g_sort; rarg := 2;
      dtype := tProd g_name g_sort g_sort g_dummy (tProd g_name g_sort g_sort natT
                 (tProd g_name g_sort g_sort (ivecT (tRel 1) (tRel 0)) natT));
      dbody := lam (lam (lam (case_ivec (tRel 2) (tRel 0)))) |}].
Example guard_accepts_parameter : accepts Fix ilen = true.
Proof. vm_compute. reflexivity. Qed.

(** [len] on a list recursive at its parameter. *)
Example guard_accepts_uniform_list : accepts Fix (lst_len ulst_kn) = true.
Proof. vm_compute. reflexivity. Qed.

(** ** Rejected *)

(** [len] on a list whose constructor is recursive at another parameter:
    the induction hypothesis would be at the parameter of the match. *)
Example guard_rejects_nonuniform_list : accepts Fix (lst_len nlst_kn) = false.
Proof. vm_compute. reflexivity. Qed.

(** [vlen] with its index binder of type [acc] instead of [nat]. *)
Definition vlen_wrong_binder :=
  [{| dname := g_name; dtype := tProd g_name g_sort g_sort accT (tProd g_name g_sort g_sort (vecT (tRel 0)) natT);
      dbody := lam (lam (case_vec (tRel 0) (app (app (tRel 4) (tRel 1)) (tRel 0))));
      rarg := 1; dsort := g_sort |}].
Example guard_rejects_index_binder : accepts Fix vlen_wrong_binder = false.
Proof. vm_compute. reflexivity. Qed.

(** [rect] with the product over [P] into a proposition, while its result
    is not: the solution of a block is built for a propositional or for an
    informative motive. *)
Definition rect_mixed := fix_rect sProp g_sort
  (lam (lam (case_nat (tRel 0) (app (app (tRel 3) (tRel 2)) (tRel 0))))).
Example guard_rejects_mixed_products : accepts Fix rect_mixed = false.
Proof. vm_compute. reflexivity. Qed.

(** A block of a definition into a type and one into a proposition, each
    recursive on itself; each of them alone is accepted. *)
Definition structural_prop :=
  def_nat sProp (lam (case_nat_s sProp (tRel 0) (app_s sProp (tRel 2) (tRel 0)))).
Example guard_accepts_prop_alone : accepts Fix [structural_prop] = true.
Proof. vm_compute. reflexivity. Qed.
Definition mixed_block :=
  [def_nat g_sort (lam (case_nat (tRel 0) (app (tRel 3) (tRel 0))));
   def_nat sProp (lam (case_nat_s sProp (tRel 0) (app_s sProp (tRel 2) (tRel 0))))].
Example guard_rejects_mixed_block : accepts Fix mixed_block = false.
Proof. vm_compute. reflexivity. Qed.

(** A block whose definitions recurse on [nat] at different universe
    instances; the second alone is accepted. *)
Definition other_u := Instance.of_level_instance [Level.lzero].
Definition at_other_u :=
  {| dname := g_name; dsort := g_sort; rarg := 0;
     dtype := tProd g_name g_sort g_sort (tInd (mkInd nat_kn 0) other_u []) natT;
     dbody := lam (case_nat_at {| pparams := []; pindices := []; psort := g_sort; puinst := other_u;
                                  pcontext := [vass g_name g_sort g_dummy]; preturn := g_dummy |}
                    (tRel 0) (app (tRel 2) (tRel 0))) |}.
Example guard_accepts_other_instance_alone : accepts Fix [at_other_u] = true.
Proof. vm_compute. reflexivity. Qed.
Definition two_instances :=
  [def_nat g_sort (lam (case_nat (tRel 0) (app (tRel 3) (tRel 0))));
   at_other_u].
Example guard_rejects_two_instances : accepts Fix two_instances = false.
Proof. vm_compute. reflexivity. Qed.

(** [ilen] on [ivec n n]: the parameter mentions the index. *)
Definition ilen_dependent :=
  [{| dname := g_name; dsort := g_sort; rarg := 1;
      dtype := tProd g_name g_sort g_sort natT
                 (tProd g_name g_sort g_sort (ivecT (tRel 0) (tRel 0)) natT);
      dbody := lam (lam (case_ivec (tRel 1) (tRel 0))) |}].
Example guard_rejects_parameter_on_index : accepts Fix ilen_dependent = false.
Proof. vm_compute. reflexivity. Qed.

(** [vlen] calling itself at the index [n] of [v] instead of the index [m]
    of [w]. *)
Definition vlen_wrong_index :=
  fix_vec (lam (lam (case_vec (tRel 0) (app (app (tRel 4) (tRel 3)) (tRel 0))))).
Example guard_rejects_wrong_index : accepts Fix vlen_wrong_index = false.
Proof. vm_compute. reflexivity. Qed.

(** [structural] with a call whose application is annotated propositional,
    while the result type [nat] of the definition is not. *)
Definition propositional_call :=
  fix1 0 (lam (case_nat (tRel 0) (tApp g_name g_sort sProp g_dummy g_dummy (tRel 2) (tRel 0)))).
Example guard_rejects_propositional_call : accepts Fix propositional_call = false.
Proof. vm_compute. reflexivity. Qed.

(** [functional] with the application [h O] annotated propositional, while
    the codomain [acc] of [h] is not. *)
Definition propositional_argument :=
  fix_acc 0 (lam (case_acc (tRel 0)
    (app (tRel 2) (tApp g_name g_sort sProp g_dummy g_dummy (tRel 0) zero)))).
Example guard_rejects_propositional_argument : accepts Fix propositional_argument = false.
Proof. vm_compute. reflexivity. Qed.

(** [f n m := match m with S p => f p m end] with [rarg = 0]: the match is on
    the binder after the recursive argument. *)
Definition match_on_rest :=
  fix2 0 (lam (lam (case_nat (tRel 0) (app (app (tRel 3) (tRel 0)) (tRel 1))))).
Example guard_rejects_match_on_rest : accepts Fix match_on_rest = false.
Proof. vm_compute. reflexivity. Qed.

(** [f n := match n with S m => match m with S k => f k end end]: [k] is a
    subterm, but not an argument of the constructor matched on. *)
Definition deep :=
  fix1 0 (lam (case_nat (tRel 0) (case_nat (tRel 0) (app (tRel 3) (tRel 0))))).
Example guard_rejects_deep_match : accepts Fix deep = false.
Proof. vm_compute. reflexivity. Qed.

(** [f n := match n with S m => let k := m in f k end]. *)
Definition through_let :=
  fix1 0 (lam (case_nat (tRel 0) (letin (tRel 0) (app (tRel 3) (tRel 0))))).
Example guard_rejects_let : accepts Fix through_let = false.
Proof. vm_compute. reflexivity. Qed.

(** [structural] with a match at a universe instance the type of [n] does
    not have. *)
Definition other_instance :=
  fix1 0 (lam (case_nat_at {| pparams := []; pindices := []; psort := g_sort;
                              puinst := Instance.of_level_instance [Level.lzero];
                              pcontext := [vass g_name g_sort g_dummy]; preturn := g_dummy |}
                 (tRel 0) (app (tRel 2) (tRel 0)))).
Example guard_rejects_other_instance : accepts Fix other_instance = false.
Proof. vm_compute. reflexivity. Qed.

(** [structural] with a match whose return type is a proposition, while the
    result type [nat] of the definition is not. *)
Definition propositional_match :=
  fix1 0 (lam (case_nat_at {| pparams := []; pindices := []; psort := sProp; puinst := g_inst;
                              pcontext := [vass g_name g_sort g_dummy]; preturn := g_dummy |}
                 (tRel 0) (app (tRel 2) (tRel 0)))).
Example guard_rejects_propositional_match : accepts Fix propositional_match = false.
Proof. vm_compute. reflexivity. Qed.

(** The type of the definition is not a product over the inductive. *)
Definition untyped :=
  [{| dname := g_name; dtype := g_dummy; rarg := 0; dsort := g_sort;
      dbody := lam (case_nat (tRel 0) (app (tRel 2) (tRel 0))) |}].
Example guard_rejects_dummy_type : accepts Fix untyped = false.
Proof. vm_compute. reflexivity. Qed.

(** [f n := f n]. *)
Definition on_itself := fix1 0 (lam (app (tRel 1) (tRel 0))).
Example guard_rejects_call_on_argument : accepts Fix on_itself = false.
Proof. vm_compute. reflexivity. Qed.
Example guard_decides_call_on_argument : decides Fix on_itself = false.
Proof. vm_compute. reflexivity. Qed.

(** [f n := f (S n)]. *)
Definition on_bigger := fix1 0 (lam (app (tRel 1) (succ (tRel 0)))).
Example guard_rejects_call_on_bigger : accepts Fix on_bigger = false.
Proof. vm_compute. reflexivity. Qed.

(** [f n := match n with S m => f n end]: [n] is the argument, not a strict
    subterm of it. *)
Definition on_scrutinee := fix1 0 (lam (case_nat (tRel 0) (app (tRel 2) (tRel 1)))).
Example guard_rejects_call_on_scrutinee : accepts Fix on_scrutinee = false.
Proof. vm_compute. reflexivity. Qed.

(** [f n := match x with S m => f m end] for a variable [x] bound outside the
    fixpoint: matching on it gives no subterm of [n]. *)
Definition on_outer := fix1 0 (lam (case_nat (tRel 2) (app (tRel 2) (tRel 0)))).
Example guard_rejects_match_on_outer_variable : accepts Fix on_outer = false.
Proof. vm_compute. reflexivity. Qed.

(** [f n := f]: the recursive function unapplied. *)
Definition unapplied := fix1 0 (lam (tRel 1)).
Example guard_rejects_unapplied : accepts Fix unapplied = false.
Proof. vm_compute. reflexivity. Qed.

(** [f a n := match n with S m => f m end] with [rarg = 1]: the call is
    missing its recursive argument. *)
Definition under_applied :=
  fix1 1 (lam (lam (case_nat (tRel 0) (app (tRel 3) (tRel 0))))).
Example guard_rejects_under_applied : accepts Fix under_applied = false.
Proof. vm_compute. reflexivity. Qed.

(** A body without its [rarg + 1] leading lambdas. *)
Definition no_lambda := fix1 0 zero.
Example guard_rejects_missing_lambda : accepts Fix no_lambda = false.
Proof. vm_compute. reflexivity. Qed.

(** Every cofixpoint, even one the fixpoint guard accepts. *)
Example guard_rejects_cofix : accepts CoFix structural = false.
Proof. vm_compute. reflexivity. Qed.
Example guard_decides_cofix : decides CoFix structural = false.
Proof. vm_compute. reflexivity. Qed.
