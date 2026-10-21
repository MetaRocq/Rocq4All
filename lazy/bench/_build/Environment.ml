open All_Forall
open BasicAst
open CRelationClasses
open Classes0
open Datatypes
open Kernames
open List0
open ListDef
open MRList
open MRProd
open Primitive
open ReflectEq
open Signature
open Specif
open Universes0

type __ = Obj.t
let __ = let rec f _ = Obj.repr f in Obj.repr f

module type Term =
 sig
  type term

  type app_annot

  val mk_app_annot :
    aname -> Sort.t -> Sort.t -> term -> term -> term -> app_annot

  val aa_arg : app_annot -> term

  val map_annot_k : (int -> term -> term) -> int -> app_annot -> app_annot

  val test_annot_k : (int -> term -> bool) -> int -> app_annot -> bool

  val subst_instance_annot : app_annot rocq_UnivSubst

  val tRel : int -> term

  val tSort : Sort.t -> term

  val tProd : aname -> Sort.t -> Sort.t -> term -> term -> term

  val tLambda : aname -> Sort.t -> Sort.t -> term -> term -> term -> term

  val tLetIn : aname -> Sort.t -> term -> term -> term -> term -> term

  val tInd : inductive -> Instance.t -> term list -> term

  val tProj : projection -> Instance.t -> term list -> Sort.t -> term -> term

  val mkApps : term -> app_annot list -> term

  val lift : int -> int -> term -> term

  val subst : term list -> int -> term -> term

  val closedn : int -> term -> bool

  val noccur_between : int -> int -> term -> bool

  val no_ind_occ : kername -> term -> bool

  val subst_instance_constr : term rocq_UnivSubst
 end

module Retroknowledge =
 struct
  type t = { retro_int63 : kername option; retro_float64 : kername option;
             retro_string : kername option; retro_array : kername option }

  (** val retro_int63 : t -> kername option **)

  let retro_int63 t0 =
    t0.retro_int63

  (** val retro_float64 : t -> kername option **)

  let retro_float64 t0 =
    t0.retro_float64

  (** val retro_string : t -> kername option **)

  let retro_string t0 =
    t0.retro_string

  (** val retro_array : t -> kername option **)

  let retro_array t0 =
    t0.retro_array

  (** val empty : t **)

  let empty =
    { retro_int63 = None; retro_float64 = None; retro_string = None;
      retro_array = None }

  (** val merge : t -> t -> t **)

  let merge r1 r2 =
    { retro_int63 =
      (match r1.retro_int63 with
       | Some v -> Some v
       | None -> r2.retro_int63);
      retro_float64 =
      (match r1.retro_float64 with
       | Some v -> Some v
       | None -> r2.retro_float64);
      retro_string =
      (match r1.retro_string with
       | Some v -> Some v
       | None -> r2.retro_string);
      retro_array =
      (match r1.retro_array with
       | Some v -> Some v
       | None -> r2.retro_array) }
 end

module Environment =
 functor (T:Term) ->
 struct
  type judgment = (Sort.t, T.term) judgment_

  (** val vass :
      aname -> Sort.t -> T.term -> (Sort.t, T.term) context_decl **)

  let vass x s a =
    { decl_name = x; decl_body = None; decl_type = a; decl_sort = s }

  (** val vdef :
      aname -> Sort.t -> T.term -> T.term -> (Sort.t, T.term) context_decl **)

  let vdef x s t0 a =
    { decl_name = x; decl_body = (Some t0); decl_type = a; decl_sort = s }

  type context = (Sort.t, T.term) context_decl list

  type mark_context = relevance list

  (** val marks_of_context : context -> mark_context **)

  let marks_of_context l =
    map (fun d -> d.decl_name.binder_relevance) l

  (** val lift_decl :
      int -> int -> (Sort.t, T.term) context_decl -> (Sort.t, T.term)
      context_decl **)

  let lift_decl n k d =
    map_decl (T.lift n k) d

  (** val lift_context : int -> int -> context -> context **)

  let lift_context n k _UU0393_ =
    fold_context_k (fun k' -> T.lift n ((+) k' k)) _UU0393_

  (** val subst_context : T.term list -> int -> context -> context **)

  let subst_context s k _UU0393_ =
    fold_context_k (fun k' -> T.subst s ((+) k' k)) _UU0393_

  (** val subst_decl :
      T.term list -> int -> (Sort.t, T.term) context_decl -> (Sort.t, T.term)
      context_decl **)

  let subst_decl s k d =
    map_decl (T.subst s k) d

  (** val subst_telescope : T.term list -> int -> context -> context **)

  let subst_telescope s k _UU0393_ =
    mapi (fun k' decl -> map_decl (T.subst s ((+) k' k)) decl) _UU0393_

  (** val subst_instance_decl :
      (Sort.t, T.term) context_decl rocq_UnivSubst **)

  let subst_instance_decl u =
    map_decl_su (subst_instance subst_instance_sort u)
      (subst_instance T.subst_instance_constr u)

  (** val subst_instance_context : context rocq_UnivSubst **)

  let subst_instance_context u =
    map_context_su (subst_instance subst_instance_sort u)
      (subst_instance T.subst_instance_constr u)

  (** val set_binder_name :
      aname -> (Sort.t, T.term) context_decl -> (Sort.t, T.term) context_decl **)

  let set_binder_name na x =
    { decl_name = na; decl_body = x.decl_body; decl_type = x.decl_type;
      decl_sort = x.decl_sort }

  (** val context_assumptions : context -> int **)

  let rec context_assumptions = function
  | [] -> 0
  | d :: _UU0393_0 ->
    (match d.decl_body with
     | Some _ -> context_assumptions _UU0393_0
     | None -> Stdlib.Int.succ (context_assumptions _UU0393_0))

  (** val is_assumption_context : context -> bool **)

  let rec is_assumption_context = function
  | [] -> true
  | d :: _UU0393_0 ->
    (match d.decl_body with
     | Some _ -> false
     | None -> is_assumption_context _UU0393_0)

  (** val smash_context : context -> context -> context **)

  let rec smash_context _UU0393_ = function
  | [] -> _UU0393_
  | d :: _UU0393_'0 ->
    let { decl_name = _; decl_body = decl_body0; decl_type = _; decl_sort =
      _ } = d
    in
    (match decl_body0 with
     | Some b -> smash_context (subst_context (b :: []) 0 _UU0393_) _UU0393_'0
     | None -> smash_context (app _UU0393_ (d :: [])) _UU0393_'0)

  (** val extended_subst : context -> int -> T.term list **)

  let rec extended_subst _UU0393_ n =
    match _UU0393_ with
    | [] -> []
    | d :: vs ->
      (match d.decl_body with
       | Some b ->
         let s = extended_subst vs n in
         let b' = T.lift ((+) (context_assumptions vs) n) (length s) b in
         let b'0 = T.subst s 0 b' in b'0 :: s
       | None -> (T.tRel n) :: (extended_subst vs (Stdlib.Int.succ n)))

  (** val expand_lets_k : context -> int -> T.term -> T.term **)

  let expand_lets_k _UU0393_ k t0 =
    T.subst (extended_subst _UU0393_ 0) k
      (T.lift (context_assumptions _UU0393_) ((+) k (length _UU0393_)) t0)

  (** val expand_lets : context -> T.term -> T.term **)

  let expand_lets _UU0393_ t0 =
    expand_lets_k _UU0393_ 0 t0

  (** val expand_lets_k_ctx : context -> int -> context -> context **)

  let expand_lets_k_ctx _UU0393_ k _UU0394_ =
    subst_context (extended_subst _UU0393_ 0) k
      (lift_context (context_assumptions _UU0393_) ((+) k (length _UU0393_))
        _UU0394_)

  (** val expand_lets_ctx : context -> context -> context **)

  let expand_lets_ctx _UU0393_ _UU0394_ =
    expand_lets_k_ctx _UU0393_ 0 _UU0394_

  (** val fix_context : (Sort.t, T.term) mfixpoint -> context **)

  let fix_context m =
    rev (mapi (fun i d -> vass d.dname d.dsort (T.lift i 0 d.dtype)) m)

  type constructor_body = { cstr_name : ident; cstr_args : context;
                            cstr_indices : T.term list; cstr_type : T.term;
                            cstr_arity : int }

  (** val cstr_name : constructor_body -> ident **)

  let cstr_name c =
    c.cstr_name

  (** val cstr_args : constructor_body -> context **)

  let cstr_args c =
    c.cstr_args

  (** val cstr_indices : constructor_body -> T.term list **)

  let cstr_indices c =
    c.cstr_indices

  (** val cstr_type : constructor_body -> T.term **)

  let cstr_type c =
    c.cstr_type

  (** val cstr_arity : constructor_body -> int **)

  let cstr_arity c =
    c.cstr_arity

  type projection_body = { proj_name : ident; proj_relevance : relevance;
                           proj_type : T.term; proj_sort : Sort.t }

  (** val proj_name : projection_body -> ident **)

  let proj_name p =
    p.proj_name

  (** val proj_relevance : projection_body -> relevance **)

  let proj_relevance p =
    p.proj_relevance

  (** val proj_type : projection_body -> T.term **)

  let proj_type p =
    p.proj_type

  (** val proj_sort : projection_body -> Sort.t **)

  let proj_sort p =
    p.proj_sort

  (** val map_constructor_body :
      int -> (int -> T.term -> T.term) -> constructor_body -> constructor_body **)

  let map_constructor_body npars f c =
    { cstr_name = c.cstr_name; cstr_args =
      (fold_context_k (fun x -> f ((+) x npars)) c.cstr_args); cstr_indices =
      (map (f ((+) npars (length c.cstr_args))) c.cstr_indices); cstr_type =
      (f 0 c.cstr_type); cstr_arity = c.cstr_arity }

  (** val map_projection_body :
      int -> (int -> T.term -> T.term) -> projection_body -> projection_body **)

  let map_projection_body npars f c =
    { proj_name = c.proj_name; proj_relevance = c.proj_relevance; proj_type =
      (f (Stdlib.Int.succ npars) c.proj_type); proj_sort = c.proj_sort }

  type one_inductive_body = { ind_name : ident; ind_indices : context;
                              ind_sort : Sort.t; ind_type : T.term;
                              ind_type_sort : Sort.t;
                              ind_kelim : allowed_eliminations option;
                              ind_ctors : constructor_body list;
                              ind_projs : projection_body list;
                              ind_relevance : relevance }

  (** val ind_name : one_inductive_body -> ident **)

  let ind_name o =
    o.ind_name

  (** val ind_indices : one_inductive_body -> context **)

  let ind_indices o =
    o.ind_indices

  (** val ind_sort : one_inductive_body -> Sort.t **)

  let ind_sort o =
    o.ind_sort

  (** val ind_type : one_inductive_body -> T.term **)

  let ind_type o =
    o.ind_type

  (** val ind_type_sort : one_inductive_body -> Sort.t **)

  let ind_type_sort o =
    o.ind_type_sort

  (** val ind_kelim : one_inductive_body -> allowed_eliminations option **)

  let ind_kelim o =
    o.ind_kelim

  (** val ind_ctors : one_inductive_body -> constructor_body list **)

  let ind_ctors o =
    o.ind_ctors

  (** val ind_projs : one_inductive_body -> projection_body list **)

  let ind_projs o =
    o.ind_projs

  (** val ind_relevance : one_inductive_body -> relevance **)

  let ind_relevance o =
    o.ind_relevance

  (** val map_one_inductive_body :
      int -> (int -> T.term -> T.term) -> one_inductive_body ->
      one_inductive_body **)

  let map_one_inductive_body npars f m =
    let { ind_name = ind_name0; ind_indices = ind_indices0; ind_sort =
      ind_sort0; ind_type = ind_type0; ind_type_sort = ind_type_sort0;
      ind_kelim = ind_kelim0; ind_ctors = ind_ctors0; ind_projs = ind_projs0;
      ind_relevance = ind_relevance0 } = m
    in
    { ind_name = ind_name0; ind_indices =
    (fold_context_k (fun x -> f ((+) npars x)) ind_indices0); ind_sort =
    ind_sort0; ind_type = (f 0 ind_type0); ind_type_sort = ind_type_sort0;
    ind_kelim = ind_kelim0; ind_ctors =
    (map (map_constructor_body npars f) ind_ctors0); ind_projs =
    (map (map_projection_body npars f) ind_projs0); ind_relevance =
    ind_relevance0 }

  type mutual_inductive_body = { ind_finite : recursivity_kind;
                                 ind_npars : int; ind_params : context;
                                 ind_bodies : one_inductive_body list;
                                 ind_universes : universes_decl;
                                 ind_variance : Variance.t list option }

  (** val ind_finite : mutual_inductive_body -> recursivity_kind **)

  let ind_finite m =
    m.ind_finite

  (** val ind_npars : mutual_inductive_body -> int **)

  let ind_npars m =
    m.ind_npars

  (** val ind_params : mutual_inductive_body -> context **)

  let ind_params m =
    m.ind_params

  (** val ind_bodies : mutual_inductive_body -> one_inductive_body list **)

  let ind_bodies m =
    m.ind_bodies

  (** val ind_universes : mutual_inductive_body -> universes_decl **)

  let ind_universes m =
    m.ind_universes

  (** val ind_variance : mutual_inductive_body -> Variance.t list option **)

  let ind_variance m =
    m.ind_variance

  type constant_body = { cst_type : T.term; cst_body : T.term option;
                         cst_universes : universes_decl;
                         cst_relevance : relevance }

  (** val cst_type : constant_body -> T.term **)

  let cst_type c =
    c.cst_type

  (** val cst_body : constant_body -> T.term option **)

  let cst_body c =
    c.cst_body

  (** val cst_universes : constant_body -> universes_decl **)

  let cst_universes c =
    c.cst_universes

  (** val cst_relevance : constant_body -> relevance **)

  let cst_relevance c =
    c.cst_relevance

  (** val map_constant_body :
      (T.term -> T.term) -> constant_body -> constant_body **)

  let map_constant_body f decl =
    { cst_type = (f decl.cst_type); cst_body = (option_map f decl.cst_body);
      cst_universes = decl.cst_universes; cst_relevance = decl.cst_relevance }

  type global_decl =
  | ConstantDecl of constant_body
  | InductiveDecl of mutual_inductive_body

  (** val global_decl_rect :
      (constant_body -> 'a1) -> (mutual_inductive_body -> 'a1) -> global_decl
      -> 'a1 **)

  let global_decl_rect constantDecl inductiveDecl = function
  | ConstantDecl c -> constantDecl c
  | InductiveDecl m -> inductiveDecl m

  (** val global_decl_rec :
      (constant_body -> 'a1) -> (mutual_inductive_body -> 'a1) -> global_decl
      -> 'a1 **)

  let global_decl_rec constantDecl inductiveDecl = function
  | ConstantDecl c -> constantDecl c
  | InductiveDecl m -> inductiveDecl m

  (** val rocq_NoConfusionPackage_global_decl :
      global_decl rocq_NoConfusionPackage **)

  let rocq_NoConfusionPackage_global_decl =
    Build_NoConfusionPackage

  type global_declarations = (kername * global_decl) list

  type global_env = { universes : ContextSet.t;
                      declarations : global_declarations;
                      retroknowledge : Retroknowledge.t }

  (** val universes : global_env -> ContextSet.t **)

  let universes g =
    g.universes

  (** val declarations : global_env -> global_declarations **)

  let declarations g =
    g.declarations

  (** val retroknowledge : global_env -> Retroknowledge.t **)

  let retroknowledge g =
    g.retroknowledge

  (** val empty_global_env : global_env **)

  let empty_global_env =
    { universes = ContextSet.empty; declarations = []; retroknowledge =
      Retroknowledge.empty }

  (** val add_global_decl :
      global_env -> (kername * global_decl) -> global_env **)

  let add_global_decl _UU03a3_ decl =
    { universes = _UU03a3_.universes; declarations =
      (decl :: _UU03a3_.declarations); retroknowledge =
      _UU03a3_.retroknowledge }

  (** val set_declarations :
      global_env -> global_declarations -> global_env **)

  let set_declarations _UU03a3_ decls =
    { universes = _UU03a3_.universes; declarations = decls; retroknowledge =
      _UU03a3_.retroknowledge }

  (** val lookup_global :
      global_declarations -> kername -> global_decl option **)

  let rec lookup_global _UU03a3_ kn =
    match _UU03a3_ with
    | [] -> None
    | d :: tl ->
      if Kername.reflect_kername kn (fst d)
      then Some (snd d)
      else lookup_global tl kn

  (** val lookup_env : global_env -> kername -> global_decl option **)

  let lookup_env _UU03a3_ kn =
    lookup_global _UU03a3_.declarations kn

  (** val lookup_globals :
      global_declarations -> kername -> global_decl list **)

  let rec lookup_globals _UU03a3_ kn =
    match _UU03a3_ with
    | [] -> []
    | d :: tl ->
      let tl0 = lookup_globals tl kn in
      if Kername.reflect_kername kn (fst d) then (snd d) :: tl0 else tl0

  (** val lookup_envs : global_env -> kername -> global_decl list **)

  let lookup_envs _UU03a3_ kn =
    lookup_globals _UU03a3_.declarations kn

  type extends = (__, kername -> (global_decl list, __) sigT, __) and3

  type extends_decls = (__, kername -> (global_decl list, __) sigT, __) and3

  type extends_strictly_on_decls =
    (__, ((kername * global_decl) list, __) sigT, __) and3

  type strictly_extends_decls =
    (__, ((kername * global_decl) list, __) sigT, __) and3

  (** val strictly_extends_decls_extends_part_globals :
      (kername * global_decl) list -> (kername * global_decl) list ->
      ((kername * global_decl) list, __) sigT -> kername -> (global_decl
      list, __) sigT **)

  let strictly_extends_decls_extends_part_globals _ _ _UU2017_top_assumption_UU2017_ =
    let _UU2017_evar_0_UU2017_ = fun _UU2017_x_UU2017_ c -> Rocq_existT
      ((lookup_globals _UU2017_x_UU2017_ c), __)
    in
    (fun c ->
    let Rocq_existT (x, _) = _UU2017_top_assumption_UU2017_ in
    _UU2017_evar_0_UU2017_ x c)

  (** val strictly_extends_decls_extends_part :
      global_env -> global_env -> ((kername * global_decl) list, __) sigT ->
      kername -> (global_decl list, __) sigT **)

  let strictly_extends_decls_extends_part _UU03a3_ _UU03a3_' =
    strictly_extends_decls_extends_part_globals _UU03a3_.declarations
      _UU03a3_'.declarations

  (** val strictly_extends_decls_extends_decls :
      global_env -> global_env -> strictly_extends_decls -> extends_decls **)

  let strictly_extends_decls_extends_decls _UU03a3_ _UU03a3_' _UU2017_top_assumption_UU2017_ =
    let { universes = _; declarations = declarations0; retroknowledge = _ } =
      _UU03a3_
    in
    let { universes = universes0; declarations = declarations1;
      retroknowledge = retroknowledge0 } = _UU03a3_'
    in
    let _UU2017_evar_0_UU2017_ = fun _UU2017_p_UU2017_ -> Times3 (__,
      (strictly_extends_decls_extends_part { universes = universes0;
        declarations = declarations0; retroknowledge = retroknowledge0 }
        { universes = universes0; declarations = declarations1;
        retroknowledge = retroknowledge0 } _UU2017_p_UU2017_),
      __)
    in
    let Times3 (_, p0, _) = _UU2017_top_assumption_UU2017_ in
    _UU2017_evar_0_UU2017_ p0

  (** val strictly_extends_decls_extends_strictly_on_decls :
      global_env -> global_env -> strictly_extends_decls ->
      extends_strictly_on_decls **)

  let strictly_extends_decls_extends_strictly_on_decls _ _ = function
  | Times3 (_, s, _) -> Times3 (__, s, __)

  (** val extends_decls_extends :
      global_env -> global_env -> extends_decls -> extends **)

  let extends_decls_extends _ _ = function
  | Times3 (_, s, _) -> Times3 (__, s, __)

  (** val extends_strictly_on_decls_extends :
      global_env -> global_env -> extends_strictly_on_decls -> extends **)

  let extends_strictly_on_decls_extends _UU03a3_ _UU03a3_' _UU2017_top_assumption_UU2017_ =
    let _UU2017_evar_0_UU2017_ = fun _UU2017_p1_UU2017_ -> Times3 (__,
      (strictly_extends_decls_extends_part _UU03a3_ _UU03a3_'
        _UU2017_p1_UU2017_),
      __)
    in
    let Times3 (_, p0, _) = _UU2017_top_assumption_UU2017_ in
    _UU2017_evar_0_UU2017_ p0

  (** val strictly_extends_decls_extends_decls_subrel :
      (global_env, strictly_extends_decls, extends_decls) subrelation **)

  let strictly_extends_decls_extends_decls_subrel =
    strictly_extends_decls_extends_decls

  (** val strictly_extends_decls_extends_strictly_on_decls_subrel :
      (global_env, strictly_extends_decls, extends_strictly_on_decls)
      subrelation **)

  let strictly_extends_decls_extends_strictly_on_decls_subrel =
    strictly_extends_decls_extends_strictly_on_decls

  (** val extends_decls_extends_subrel :
      (global_env, extends_decls, extends) subrelation **)

  let extends_decls_extends_subrel =
    extends_decls_extends

  (** val extends_strictly_on_decls_extends_subrel :
      (global_env, extends_strictly_on_decls, extends) subrelation **)

  let extends_strictly_on_decls_extends_subrel =
    extends_strictly_on_decls_extends

  (** val strictly_extends_decls_extends_subrel :
      (global_env, strictly_extends_decls, extends) subrelation **)

  let strictly_extends_decls_extends_subrel x y x0 =
    extends_strictly_on_decls_extends x y
      (strictly_extends_decls_extends_strictly_on_decls x y x0)

  (** val strictly_extends_decls_refl :
      (global_env, strictly_extends_decls) rocq_Reflexive **)

  let strictly_extends_decls_refl _ =
    Times3 (__, (Rocq_existT ([], __)), __)

  (** val extends_decls_refl : (global_env, extends_decls) rocq_Reflexive **)

  let extends_decls_refl _ =
    Times3 (__, (fun _ -> Rocq_existT ([], __)), __)

  (** val extends_strictly_on_decls_refl :
      (global_env, extends_strictly_on_decls) rocq_Reflexive **)

  let extends_strictly_on_decls_refl _ =
    Times3 (__, (Rocq_existT ([], __)), __)

  (** val extends_refl : (global_env, extends) rocq_Reflexive **)

  let extends_refl _ =
    Times3 (__, (fun _ -> Rocq_existT ([], __)), __)

  (** val extends_decls_part_globals_refl :
      global_declarations -> kername -> (global_decl list, __) sigT **)

  let extends_decls_part_globals_refl _ _ =
    Rocq_existT ([], __)

  (** val extends_decls_part_refl :
      global_env -> kername -> (global_decl list, __) sigT **)

  let extends_decls_part_refl _UU03a3_ =
    extends_decls_part_globals_refl _UU03a3_.declarations

  (** val strictly_extends_decls_part_globals_refl :
      global_declarations -> ((kername * global_decl) list, __) sigT **)

  let strictly_extends_decls_part_globals_refl _ =
    Rocq_existT ([], __)

  (** val strictly_extends_decls_part_refl :
      global_env -> ((kername * global_decl) list, __) sigT **)

  let strictly_extends_decls_part_refl _UU03a3_ =
    strictly_extends_decls_part_globals_refl _UU03a3_.declarations

  (** val extends_decls_part_globals_trans :
      global_declarations -> global_declarations -> global_declarations ->
      (kername -> (global_decl list, __) sigT) -> (kername -> (global_decl
      list, __) sigT) -> kername -> (global_decl list, __) sigT **)

  let extends_decls_part_globals_trans _ _ _ h1 h2 c =
    let _UU2017__UU2017_top_assumption_UU2017_ = h1 c in
    let _UU2017_evar_0_UU2017_ =
      fun _UU2017_x_UU2017_ _UU2017__UU2017_top_assumption_UU2017_0 ->
      let _UU2017_evar_0_UU2017_ = fun _UU2017_x1_UU2017_ -> Rocq_existT
        ((app _UU2017_x1_UU2017_ _UU2017_x_UU2017_), __)
      in
      let Rocq_existT (x, _) = _UU2017__UU2017_top_assumption_UU2017_0 in
      _UU2017_evar_0_UU2017_ x
    in
    let Rocq_existT (x, _) = _UU2017__UU2017_top_assumption_UU2017_ in
    _UU2017_evar_0_UU2017_ x (h2 c)

  (** val extends_decls_part_trans :
      global_env -> global_env -> global_env -> (kername -> (global_decl
      list, __) sigT) -> (kername -> (global_decl list, __) sigT) -> kername
      -> (global_decl list, __) sigT **)

  let extends_decls_part_trans _UU03a3_ _UU03a3_' _UU03a3_'' =
    extends_decls_part_globals_trans _UU03a3_.declarations
      _UU03a3_'.declarations _UU03a3_''.declarations

  (** val strictly_extends_decls_part_globals_trans :
      global_declarations -> global_declarations -> global_declarations ->
      ((kername * global_decl) list, __) sigT -> ((kername * global_decl)
      list, __) sigT -> ((kername * global_decl) list, __) sigT **)

  let strictly_extends_decls_part_globals_trans _ _ _ _UU2017__UU2017_top_assumption_UU2017_ =
    let _UU2017_evar_0_UU2017_ =
      fun _UU2017_x_UU2017_ _UU2017__UU2017_top_assumption_UU2017_0 ->
      let _UU2017_evar_0_UU2017_ = fun _UU2017_x1_UU2017_ -> Rocq_existT
        ((app _UU2017_x1_UU2017_ _UU2017_x_UU2017_), __)
      in
      let Rocq_existT (x, _) = _UU2017__UU2017_top_assumption_UU2017_0 in
      _UU2017_evar_0_UU2017_ x
    in
    (fun _UU2017__UU2017_top_assumption_UU2017_0 ->
    let Rocq_existT (x, _) = _UU2017__UU2017_top_assumption_UU2017_ in
    _UU2017_evar_0_UU2017_ x _UU2017__UU2017_top_assumption_UU2017_0)

  (** val strictly_extends_decls_part_trans :
      global_env -> global_env -> global_env -> ((kername * global_decl)
      list, __) sigT -> ((kername * global_decl) list, __) sigT ->
      ((kername * global_decl) list, __) sigT **)

  let strictly_extends_decls_part_trans _UU03a3_ _UU03a3_' _UU03a3_'' =
    strictly_extends_decls_part_globals_trans _UU03a3_.declarations
      _UU03a3_'.declarations _UU03a3_''.declarations

  (** val strictly_extends_decls_trans :
      (global_env, strictly_extends_decls) rocq_Transitive **)

  let strictly_extends_decls_trans x y z x0 x1 =
    let { universes = _; declarations = declarations0; retroknowledge = _ } =
      x
    in
    let { universes = _; declarations = declarations1; retroknowledge = _ } =
      y
    in
    let { universes = _; declarations = declarations2; retroknowledge = _ } =
      z
    in
    let Times3 (_, s, _) = x0 in
    let Times3 (_, s0, _) = x1 in
    Times3 (__,
    (strictly_extends_decls_part_globals_trans declarations0 declarations1
      declarations2 s s0),
    __)

  (** val extends_decls_trans :
      (global_env, extends_decls) rocq_Transitive **)

  let extends_decls_trans x y z x0 x1 =
    let { universes = _; declarations = declarations0; retroknowledge = _ } =
      x
    in
    let { universes = _; declarations = declarations1; retroknowledge = _ } =
      y
    in
    let { universes = _; declarations = declarations2; retroknowledge = _ } =
      z
    in
    let Times3 (_, s, _) = x0 in
    let Times3 (_, s0, _) = x1 in
    Times3 (__,
    (extends_decls_part_globals_trans declarations0 declarations1
      declarations2 s s0),
    __)

  (** val extends_strictly_on_decls_trans :
      (global_env, extends_strictly_on_decls) rocq_Transitive **)

  let extends_strictly_on_decls_trans x y z x0 x1 =
    let { universes = _; declarations = declarations0; retroknowledge = _ } =
      x
    in
    let { universes = _; declarations = declarations1; retroknowledge = _ } =
      y
    in
    let { universes = _; declarations = declarations2; retroknowledge = _ } =
      z
    in
    let Times3 (_, s, _) = x0 in
    let Times3 (_, s0, _) = x1 in
    Times3 (__,
    (strictly_extends_decls_part_globals_trans declarations0 declarations1
      declarations2 s s0),
    __)

  (** val extends_trans : (global_env, extends) rocq_Transitive **)

  let extends_trans x y z x0 x1 =
    let { universes = _; declarations = declarations0; retroknowledge = _ } =
      x
    in
    let { universes = _; declarations = declarations1; retroknowledge = _ } =
      y
    in
    let { universes = _; declarations = declarations2; retroknowledge = _ } =
      z
    in
    let Times3 (_, s, _) = x0 in
    let Times3 (_, s0, _) = x1 in
    Times3 (__,
    (extends_decls_part_globals_trans declarations0 declarations1
      declarations2 s s0),
    __)

  (** val declared_kername_set : global_declarations -> KernameSet.t **)

  let declared_kername_set _UU03a3_ =
    fold_right KernameSet.add KernameSet.empty (map fst _UU03a3_)

  (** val merge_globals :
      global_declarations -> global_declarations -> global_declarations **)

  let merge_globals _UU03a3_ _UU03a3_' =
    let known_kns = declared_kername_set _UU03a3_ in
    app
      (filter (fun pat ->
        let (kn, _) = pat in negb (KernameSet.mem kn known_kns)) _UU03a3_')
      _UU03a3_

  (** val merge_global_envs : global_env -> global_env -> global_env **)

  let merge_global_envs _UU03a3_ _UU03a3_' =
    { universes = (ContextSet.union _UU03a3_.universes _UU03a3_'.universes);
      declarations =
      (merge_globals _UU03a3_.declarations _UU03a3_'.declarations);
      retroknowledge =
      (Retroknowledge.merge _UU03a3_.retroknowledge _UU03a3_'.retroknowledge) }

  (** val strictly_extends_decls_l_merge_globals :
      global_declarations -> global_declarations -> ((kername * global_decl)
      list, __) sigT **)

  let strictly_extends_decls_l_merge_globals _UU03a3_ _UU03a3_' =
    Rocq_existT
      ((filter (fun pat ->
         let (kn, _) = pat in
         negb (KernameSet.mem kn (declared_kername_set _UU03a3_))) _UU03a3_'),
      __)

  (** val extends_l_merge_globals :
      global_declarations -> global_declarations -> kername -> (global_decl
      list, __) sigT **)

  let extends_l_merge_globals _UU03a3_ _UU03a3_' c =
    Rocq_existT
      ((if negb (KernameSet.mem c (declared_kername_set _UU03a3_))
        then lookup_globals _UU03a3_' c
        else []),
      __)

  (** val extends_strictly_on_decls_l_merge :
      global_env -> global_env -> extends_strictly_on_decls **)

  let extends_strictly_on_decls_l_merge _UU03a3_ _UU03a3_' =
    Times3 (__,
      (strictly_extends_decls_l_merge_globals _UU03a3_.declarations
        _UU03a3_'.declarations),
      __)

  (** val extends_l_merge : global_env -> global_env -> extends **)

  let extends_l_merge _UU03a3_ _UU03a3_' =
    extends_strictly_on_decls_extends _UU03a3_
      (merge_global_envs _UU03a3_ _UU03a3_')
      (extends_strictly_on_decls_l_merge _UU03a3_ _UU03a3_')

  (** val extends_r_merge_globals :
      global_declarations -> global_declarations -> kername -> (global_decl
      list, __) sigT **)

  let extends_r_merge_globals _UU03a3_ _UU03a3_' c =
    let s =
      in_dec (eq_dec (rocq_ReflectEq_EqDec Kername.reflect_kername)) c
        (map fst _UU03a3_')
    in
    if s
    then Rocq_existT ([], __)
    else Rocq_existT ((lookup_globals _UU03a3_ c), __)

  (** val extends_r_merge : global_env -> global_env -> extends **)

  let extends_r_merge _UU03a3_ _UU03a3_' =
    Times3 (__,
      (extends_r_merge_globals _UU03a3_.declarations _UU03a3_'.declarations),
      __)

  (** val primitive_constant : global_env -> prim_tag -> kername option **)

  let primitive_constant _UU03a3_ = function
  | Rocq_primInt -> _UU03a3_.retroknowledge.Retroknowledge.retro_int63
  | Rocq_primFloat -> _UU03a3_.retroknowledge.Retroknowledge.retro_float64
  | Rocq_primString -> _UU03a3_.retroknowledge.Retroknowledge.retro_string
  | Rocq_primArray -> _UU03a3_.retroknowledge.Retroknowledge.retro_array

  (** val tImpl : Sort.t -> Sort.t -> T.term -> T.term -> T.term **)

  let tImpl sdom scodom dom codom =
    T.tProd { binder_name = Rocq_nAnon; binder_relevance =
      (relevance_of_family Sort.Rocq_fType) } sdom scodom dom
      (T.lift (Stdlib.Int.succ 0) 0 codom)

  (** val array_uctx : name list * UnivConstraintSet.t **)

  let array_uctx =
    ((Rocq_nAnon :: []), UnivConstraintSet.empty)

  type global_env_ext = global_env * universes_decl

  (** val fst_ctx : global_env_ext -> global_env **)

  let fst_ctx =
    fst

  (** val empty_ext : global_env -> global_env_ext **)

  let empty_ext _UU03a3_ =
    (_UU03a3_, Monomorphic_ctx)

  type program = global_env * T.term

  (** val mkLambda_or_LetIn :
      (Sort.t, T.term) context_decl -> T.term -> Sort.t -> T.term -> T.term **)

  let mkLambda_or_LetIn d t0 s t1 =
    match d.decl_body with
    | Some b -> T.tLetIn d.decl_name d.decl_sort b d.decl_type t1 t0
    | None -> T.tLambda d.decl_name d.decl_sort s d.decl_type t0 t1

  (** val type_of_lambda_or_LetIn :
      (Sort.t, T.term) context_decl -> (T.term * Sort.t) -> T.term * Sort.t **)

  let type_of_lambda_or_LetIn d ts =
    match d.decl_body with
    | Some b -> ((T.subst (b :: []) 0 (fst ts)), (snd ts))
    | None ->
      ((T.tProd d.decl_name d.decl_sort (snd ts) d.decl_type (fst ts)),
        (Sort.sort_of_product d.decl_sort (snd ts)))

  (** val it_type_of_lambda_or_LetIn :
      context -> (T.term * Sort.t) -> T.term * Sort.t **)

  let it_type_of_lambda_or_LetIn l ts =
    fold_left (fun acc d -> type_of_lambda_or_LetIn d acc) l ts

  (** val it_mkLambda_or_LetIn :
      context -> T.term -> Sort.t -> T.term -> T.term **)

  let it_mkLambda_or_LetIn l t0 s t1 =
    fst
      (fold_left (fun acc d ->
        ((mkLambda_or_LetIn d (fst (snd acc)) (snd (snd acc)) (fst acc)),
        (type_of_lambda_or_LetIn d (snd acc)))) l (t1, (t0, s)))

  (** val mkProd_or_LetIn :
      (Sort.t, T.term) context_decl -> Sort.t -> T.term -> T.term **)

  let mkProd_or_LetIn d s t0 =
    match d.decl_body with
    | Some b -> T.tLetIn d.decl_name d.decl_sort b d.decl_type t0 (T.tSort s)
    | None -> T.tProd d.decl_name d.decl_sort s d.decl_type t0

  (** val sort_of_prod_or_LetIn :
      (Sort.t, T.term) context_decl -> Sort.t -> Sort.t **)

  let sort_of_prod_or_LetIn d s =
    match d.decl_body with
    | Some _ -> s
    | None -> Sort.sort_of_product d.decl_sort s

  (** val it_sort_of_prod : context -> Sort.t -> Sort.t **)

  let it_sort_of_prod l s =
    fold_left (fun acc d -> sort_of_prod_or_LetIn d acc) l s

  (** val it_mkProd_or_LetIn : context -> Sort.t -> T.term -> T.term **)

  let it_mkProd_or_LetIn l s t0 =
    fst
      (fold_left (fun acc d -> ((mkProd_or_LetIn d (snd acc) (fst acc)),
        (sort_of_prod_or_LetIn d (snd acc)))) l (t0, s))

  (** val app_spine_tel :
      (Sort.t, T.term) context_decl list -> Sort.t -> T.term -> T.term list
      -> T.term list -> T.app_annot list **)

  let rec app_spine_tel _UU0394_t s t0 _UU03c3_ args =
    match _UU0394_t with
    | [] -> []
    | d :: _UU0394_t' ->
      (match d.decl_body with
       | Some b ->
         app_spine_tel _UU0394_t' s t0 ((T.subst _UU03c3_ 0 b) :: _UU03c3_)
           args
       | None ->
         (match args with
          | [] -> []
          | a :: args' ->
            (T.mk_app_annot d.decl_name d.decl_sort
              (it_sort_of_prod (rev _UU0394_t') s)
              (T.subst _UU03c3_ 0 d.decl_type)
              (T.subst _UU03c3_ (Stdlib.Int.succ 0)
                (it_mkProd_or_LetIn (rev _UU0394_t') s t0))
              a) :: (app_spine_tel _UU0394_t' s t0 (a :: _UU03c3_) args')))

  (** val app_spine :
      context -> Sort.t -> T.term -> T.term list -> T.app_annot list **)

  let app_spine _UU0394_ s t0 args =
    app_spine_tel (rev _UU0394_) s t0 [] args

  (** val reln :
      T.term list -> int -> (Sort.t, T.term) context_decl list -> T.term list **)

  let rec reln l p = function
  | [] -> l
  | c :: hyps ->
    let { decl_name = _; decl_body = decl_body0; decl_type = _; decl_sort =
      _ } = c
    in
    (match decl_body0 with
     | Some _ -> reln l ((+) p (Stdlib.Int.succ 0)) hyps
     | None -> reln ((T.tRel p) :: l) ((+) p (Stdlib.Int.succ 0)) hyps)

  (** val to_extended_list_k :
      (Sort.t, T.term) context_decl list -> int -> T.term list **)

  let to_extended_list_k _UU0393_ k =
    reln [] k _UU0393_

  (** val to_extended_list :
      (Sort.t, T.term) context_decl list -> T.term list **)

  let to_extended_list _UU0393_ =
    to_extended_list_k _UU0393_ 0

  (** val reln_alt : int -> context -> T.term list **)

  let rec reln_alt p = function
  | [] -> []
  | c :: _UU0393_0 ->
    let { decl_name = _; decl_body = decl_body0; decl_type = _; decl_sort =
      _ } = c
    in
    (match decl_body0 with
     | Some _ -> reln_alt ((+) p (Stdlib.Int.succ 0)) _UU0393_0
     | None -> (T.tRel p) :: (reln_alt ((+) p (Stdlib.Int.succ 0)) _UU0393_0))

  (** val arities_body : one_inductive_body -> one_inductive_body **)

  let arities_body idecl =
    { ind_name = idecl.ind_name; ind_indices = idecl.ind_indices; ind_sort =
      idecl.ind_sort; ind_type = idecl.ind_type; ind_type_sort =
      idecl.ind_type_sort; ind_kelim = None; ind_ctors = []; ind_projs = [];
      ind_relevance = idecl.ind_relevance }

  (** val arities_decl : mutual_inductive_body -> mutual_inductive_body **)

  let arities_decl mdecl =
    { ind_finite = mdecl.ind_finite; ind_npars = mdecl.ind_npars;
      ind_params = mdecl.ind_params; ind_bodies =
      (map arities_body mdecl.ind_bodies); ind_universes =
      mdecl.ind_universes; ind_variance = mdecl.ind_variance }

  (** val arities_env :
      global_env_ext -> kername -> mutual_inductive_body -> global_env_ext **)

  let arities_env _UU03a3_ kn mdecl =
    ((add_global_decl (fst _UU03a3_) (kn, (InductiveDecl
       (arities_decl mdecl)))),
      (snd _UU03a3_))

  (** val map_mutual_inductive_body :
      (int -> T.term -> T.term) -> mutual_inductive_body ->
      mutual_inductive_body **)

  let map_mutual_inductive_body f m =
    let { ind_finite = finite; ind_npars = ind_npars0; ind_params = ind_pars;
      ind_bodies = ind_bodies0; ind_universes = ind_universes0;
      ind_variance = ind_variance0 } = m
    in
    let pars = fold_context_k f ind_pars in
    { ind_finite = finite; ind_npars = ind_npars0; ind_params = pars;
    ind_bodies =
    (map (map_one_inductive_body (context_assumptions pars) f) ind_bodies0);
    ind_universes = ind_universes0; ind_variance = ind_variance0 }

  (** val projs :
      inductive -> int -> Instance.t -> T.term list -> Sort.t list -> int ->
      T.term list **)

  let rec projs ind npars u params sorts k =
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ -> [])
      (fun k' ->
      let s = match nth_error sorts k' with
              | Some s -> s
              | None -> Sort.type0
      in
      (T.tProj { proj_ind = ind; proj_npars = npars; proj_arg = k' } u params
        s (T.tRel 0)) :: (projs ind npars u params sorts k'))
      k

  type ('p, 'ps) rocq_All_decls =
  | Rocq_on_vass of aname * Sort.t * Sort.t * T.term * T.term * 'ps * 'p
  | Rocq_on_vdef of aname * Sort.t * Sort.t * T.term * T.term * T.term
     * T.term * 'ps * 'p * 'p

  (** val rocq_All_decls_rect :
      (aname -> Sort.t -> Sort.t -> T.term -> T.term -> 'a2 -> 'a1 -> 'a3) ->
      (aname -> Sort.t -> Sort.t -> T.term -> T.term -> T.term -> T.term ->
      'a2 -> 'a1 -> 'a1 -> 'a3) -> (Sort.t, T.term) context_decl -> (Sort.t,
      T.term) context_decl -> ('a1, 'a2) rocq_All_decls -> 'a3 **)

  let rocq_All_decls_rect on_vass on_vdef _ _ = function
  | Rocq_on_vass (na, s, s', t0, t', p, p0) -> on_vass na s s' t0 t' p p0
  | Rocq_on_vdef (na, s, s', b, t0, b', t', p, p0, p1) ->
    on_vdef na s s' b t0 b' t' p p0 p1

  (** val rocq_All_decls_rec :
      (aname -> Sort.t -> Sort.t -> T.term -> T.term -> 'a2 -> 'a1 -> 'a3) ->
      (aname -> Sort.t -> Sort.t -> T.term -> T.term -> T.term -> T.term ->
      'a2 -> 'a1 -> 'a1 -> 'a3) -> (Sort.t, T.term) context_decl -> (Sort.t,
      T.term) context_decl -> ('a1, 'a2) rocq_All_decls -> 'a3 **)

  let rocq_All_decls_rec on_vass on_vdef _ _ = function
  | Rocq_on_vass (na, s, s', t0, t', p, p0) -> on_vass na s s' t0 t' p p0
  | Rocq_on_vdef (na, s, s', b, t0, b', t', p, p0, p1) ->
    on_vdef na s s' b t0 b' t' p p0 p1

  type ('p, 'ps) rocq_All_decls_sig = ('p, 'ps) rocq_All_decls

  (** val rocq_All_decls_sig_pack :
      (Sort.t, T.term) context_decl -> (Sort.t, T.term) context_decl -> ('a1,
      'a2) rocq_All_decls -> ((Sort.t, T.term) context_decl * (Sort.t,
      T.term) context_decl) * ('a1, 'a2) rocq_All_decls **)

  let rocq_All_decls_sig_pack x x0 all_decls_var =
    (x,x0),all_decls_var

  (** val rocq_All_decls_Signature :
      (Sort.t, T.term) context_decl -> (Sort.t, T.term) context_decl ->
      (('a1, 'a2) rocq_All_decls, (Sort.t, T.term) context_decl * (Sort.t,
      T.term) context_decl, ('a1, 'a2) rocq_All_decls_sig) rocq_Signature **)

  let rocq_All_decls_Signature =
    rocq_All_decls_sig_pack

  (** val rocq_NoConfusionPackage_All_decls :
      (((Sort.t, T.term) context_decl * (Sort.t, T.term)
      context_decl) * ('a1, 'a2) rocq_All_decls) rocq_NoConfusionPackage **)

  let rocq_NoConfusionPackage_All_decls =
    Build_NoConfusionPackage

  type ('p, 'ps) rocq_All_decls_alpha =
  | Rocq_on_vass_alpha of name binder_annot * name binder_annot * Sort.t
     * Sort.t * T.term * T.term * 'ps * 'p
  | Rocq_on_vdef_alpha of name binder_annot * name binder_annot * Sort.t
     * Sort.t * T.term * T.term * T.term * T.term * 'ps * 'p * 'p

  (** val rocq_All_decls_alpha_rect :
      (name binder_annot -> name binder_annot -> Sort.t -> Sort.t -> T.term
      -> T.term -> __ -> 'a2 -> 'a1 -> 'a3) -> (name binder_annot -> name
      binder_annot -> Sort.t -> Sort.t -> T.term -> T.term -> T.term ->
      T.term -> __ -> 'a2 -> 'a1 -> 'a1 -> 'a3) -> (Sort.t, T.term)
      context_decl -> (Sort.t, T.term) context_decl -> ('a1, 'a2)
      rocq_All_decls_alpha -> 'a3 **)

  let rocq_All_decls_alpha_rect on_vass_alpha on_vdef_alpha _ _ = function
  | Rocq_on_vass_alpha (na, na', s, s', t0, t', p, p0) ->
    on_vass_alpha na na' s s' t0 t' __ p p0
  | Rocq_on_vdef_alpha (na, na', s, s', b, t0, b', t', p, p0, p1) ->
    on_vdef_alpha na na' s s' b t0 b' t' __ p p0 p1

  (** val rocq_All_decls_alpha_rec :
      (name binder_annot -> name binder_annot -> Sort.t -> Sort.t -> T.term
      -> T.term -> __ -> 'a2 -> 'a1 -> 'a3) -> (name binder_annot -> name
      binder_annot -> Sort.t -> Sort.t -> T.term -> T.term -> T.term ->
      T.term -> __ -> 'a2 -> 'a1 -> 'a1 -> 'a3) -> (Sort.t, T.term)
      context_decl -> (Sort.t, T.term) context_decl -> ('a1, 'a2)
      rocq_All_decls_alpha -> 'a3 **)

  let rocq_All_decls_alpha_rec on_vass_alpha on_vdef_alpha _ _ = function
  | Rocq_on_vass_alpha (na, na', s, s', t0, t', p, p0) ->
    on_vass_alpha na na' s s' t0 t' __ p p0
  | Rocq_on_vdef_alpha (na, na', s, s', b, t0, b', t', p, p0, p1) ->
    on_vdef_alpha na na' s s' b t0 b' t' __ p p0 p1

  type ('p, 'ps) rocq_All_decls_alpha_sig = ('p, 'ps) rocq_All_decls_alpha

  (** val rocq_All_decls_alpha_sig_pack :
      (Sort.t, T.term) context_decl -> (Sort.t, T.term) context_decl -> ('a1,
      'a2) rocq_All_decls_alpha -> ((Sort.t, T.term) context_decl * (Sort.t,
      T.term) context_decl) * ('a1, 'a2) rocq_All_decls_alpha **)

  let rocq_All_decls_alpha_sig_pack x x0 all_decls_alpha_var =
    (x,x0),all_decls_alpha_var

  (** val rocq_All_decls_alpha_Signature :
      (Sort.t, T.term) context_decl -> (Sort.t, T.term) context_decl ->
      (('a1, 'a2) rocq_All_decls_alpha, (Sort.t, T.term)
      context_decl * (Sort.t, T.term) context_decl, ('a1, 'a2)
      rocq_All_decls_alpha_sig) rocq_Signature **)

  let rocq_All_decls_alpha_Signature =
    rocq_All_decls_alpha_sig_pack

  (** val rocq_NoConfusionPackage_All_decls_alpha :
      (((Sort.t, T.term) context_decl * (Sort.t, T.term)
      context_decl) * ('a1, 'a2) rocq_All_decls_alpha) rocq_NoConfusionPackage **)

  let rocq_NoConfusionPackage_All_decls_alpha =
    Build_NoConfusionPackage

  (** val rocq_All_decls_impl :
      (Sort.t, T.term) context_decl -> (Sort.t, T.term) context_decl -> ('a1,
      'a3) rocq_All_decls -> (T.term -> T.term -> 'a1 -> 'a2) -> (Sort.t ->
      Sort.t -> 'a3 -> 'a4) -> ('a2, 'a4) rocq_All_decls **)

  let rocq_All_decls_impl _ _ ond h hs =
    match ond with
    | Rocq_on_vass (na, s, s', t0, t', p, p0) ->
      Rocq_on_vass (na, s, s', t0, t', (hs s s' p), (h t0 t' p0))
    | Rocq_on_vdef (na, s, s', b, t0, b', t', p, p0, p1) ->
      Rocq_on_vdef (na, s, s', b, t0, b', t', (hs s s' p), (h b b' p0),
        (h t0 t' p1))

  (** val rocq_All_decls_alpha_impl :
      (Sort.t, T.term) context_decl -> (Sort.t, T.term) context_decl -> ('a1,
      'a3) rocq_All_decls_alpha -> (T.term -> T.term -> 'a1 -> 'a2) ->
      (Sort.t -> Sort.t -> 'a3 -> 'a4) -> ('a2, 'a4) rocq_All_decls_alpha **)

  let rocq_All_decls_alpha_impl _ _ ond h hs =
    match ond with
    | Rocq_on_vass_alpha (na, na', s, s', t0, t', p, p0) ->
      Rocq_on_vass_alpha (na, na', s, s', t0, t', (hs s s' p), (h t0 t' p0))
    | Rocq_on_vdef_alpha (na, na', s, s', b, t0, b', t', p, p0, p1) ->
      Rocq_on_vdef_alpha (na, na', s, s', b, t0, b', t', (hs s s' p),
        (h b b' p0), (h t0 t' p1))

  (** val rocq_All_decls_to_alpha :
      (Sort.t, T.term) context_decl -> (Sort.t, T.term) context_decl -> ('a1,
      'a2) rocq_All_decls -> ('a1, 'a2) rocq_All_decls_alpha **)

  let rocq_All_decls_to_alpha _ _ = function
  | Rocq_on_vass (na, s, s', t0, t', p, p0) ->
    Rocq_on_vass_alpha (na, na, s, s', t0, t', p, p0)
  | Rocq_on_vdef (na, s, s', b, t0, b', t', p, p0, p1) ->
    Rocq_on_vdef_alpha (na, na, s, s', b, t0, b', t', p, p0, p1)

  type 'p rocq_All2_fold_over =
    ((Sort.t, T.term) context_decl, ((Sort.t, T.term) context_decl, (Sort.t,
    T.term) context_decl, 'p) rocq_All_over) rocq_All2_fold
 end
