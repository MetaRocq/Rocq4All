(* Distributed under the terms of the MIT license. *)
(** * LazyFront.v — the lazy engine's front end on [Ast.term] (WP-B1)

    il2's front end ([TransSyntax.v:50-160], [TransTables.v:263-520])
    restated on Rocq4All's erased Template syntax, the driver's data
    ([Ast.Env.global_declarations], [Ast.Env.context], [Ast.term]).
    Definitions only; the facts ([front_ok]) are WP-D2's.

    The pieces, in the order [lazy_front] runs them:

    - **Atoms** ([latom]): the IL's [Iatom g] entries.  A de Bruijn
      hypothesis [AHyp j] (the [j]-th declaration of [Γ]: a free [tRel k]
      at depth [d] is [AHyp (k - d)], replacing il2's named hypotheses
      and [TransOpen]), sorts, constants and inductives with their
      instance.  Only [AHyp] (let-bound) and [AConst] (with a body) have
      a δ body ([atom_body]): [lift (S j) 0 body] as the driver's [tRel]
      case and [cumul_rel], [subst_instance u body] as [cumul_delta].
    - **Branch contexts** ([case_view]): Template branches carry names
      only; a relevant case's let-bound fields come from the
      declaration's [cstr_args] exactly as the driver's
      [template_fields_context] computes them ([TemplateConversion.v:140],
      copied below as [lz_fields_context]), at the parameters given as
      de Bruijn indices, so the IL's [ictx_subst] substitutes the case's
      own parameters.  A case whose inductive is [Irrelevant], undeclared,
      or whose contexts cannot be built is **frozen**: its [ci_ind_i] is
      the table entry [(ind, true)], which no constructor's [cr_ind]
      equals, so [ih_iota] never fires (spec [ws_case_irrel]); the
      readback maps the alias back.
    - **[pinvert]** (Q3, encoding (a) of the plan): the stored indices
      are appended to the IL's parameter list (they live where the
      parameters do, [Ast.v:20-22]); the case's instance table entry is
      [(puinst, option_map length pinvert)], so the readback splits the
      list and tells [None] from [Some []].  The branch let-bodies refer
      to the parameters behind the indices ([lz_param_rels]).
    - **Casts** are stripped; **[tVar], [tEvar], primitives, arrays,
      cofixpoints** are declined (cofixpoints: W-PLAN §14, the checker's
      fallback checks such requests) (the leaf [Lbad], then [lazy_front = None]): they are
      untyped in Rocq4All ([PCUICTyping.v:270-312]).
    - **Applications**: [tApp f args] is the left fold of the binary
      [Iapp]; an argument (and a let's definition) is delayed by the
      policy ([lazy_policy], il2's [TransTables.lazy_policy]).
    - **The sweep** ([sweep], E1): what the goal reaches through δ bodies
      and declared types is found by one walk in the declarations' order
      (the goal, then [Γ] from its innermost declaration, then the
      environment from its most recent declaration), each declaration's
      atoms resolved when the walk reaches it; the atoms are numbered from
      the oldest declaration on, so on a well-founded environment a δ body
      mentions only smaller atoms ([tlink] builds slot [g] over the prefix
      [< g]) by construction: a reference the walk has passed is declined
      at the lookup that deduplicates it, never checked afterwards (until
      E1: a depth-first search, its post-order checked, il2's C35).
    - **Tables, readings, flags** (il2's [lazy_tables], [lazy_readings],
      [lazy_mreadings]): β, ζ, ι, fix on; δ exactly on the atoms with a
      body; every projection entry on.
    - **Constructors and inductives by their atom** (E1): constructor [k]
      of an inductive atom is that atom's [k]-th entry ([sctors],
      [lazy_tables]); no per-call set of constructors, no search.
    - **The checks** ([lazy_checks]): no declined leaf, every code
      [iscoped] (E1: no order check).

    Fix relevance (FixRel, WP-A2a): a fixpoint's types are translated
    with their binders' [aname]s, casts stripped, no laziness marker on
    the [Iprod]/[Ilet] telescope ([delay] wraps only application
    arguments and let definitions), so the [rarg]-th [Iprod] binder of
    [fd_type] (skipping [Ilet]s) carries the relevance that
    [template_fix_relevance] reads from [dtype]. *)

From Stdlib Require Import List Arith Lia PArith Bool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Lazy Require Import EnvMap.
From MetaRocq.Template Require Import Ast TemplateBasicAst.
From IL2 Require Import IL ILRed ILMachine.
From IL2 Require Import Thunk.
From MetaRocq.Lazy Require Import LazyIndex.
From MetaRocq.Lazy Require TemplateRed.
Import ListNotations.

Module T := Ast.
Module E := Ast.Env.
Module B := TemplateBasicAst.

Set Default Goal Selector "!".
Open Scope bool_scope.

Local Notation "'let*' x ':=' a 'in' b" :=
  (match a with Some x => b | None => None end) (at level 10, x pattern, a at level 100, b at level 200).

(** ** 1. The declarations, as [red1t] reads them

    The front end reads the declarations through C1's definitions
    ([TemplateRed.v]: [tred_lookup], [tred_inductive],
    [tred_branch_context]), so that the IL's ι and δ and [red1t]'s
    [rt_iota]/[rt_delta] read the same contexts and bodies by definition
    (WP-D1).  In particular a branch's fields are [tred_branch_context]'s:
    the block's inductives restored at the declaration's ABSTRACT
    instance, then [subst_instance] of the match's instance, then the
    parameters. *)

Definition lz_lookup : E.global_declarations -> kername -> option E.global_decl := TemplateRed.tred_lookup.

Definition lz_inductive : E.global_declarations -> inductive
    -> option (E.mutual_inductive_body * E.one_inductive_body) := TemplateRed.tred_inductive.

Definition lz_constructor (Σ : E.global_declarations) (ind : inductive) (k : nat)
  : option (E.mutual_inductive_body * E.constructor_body) :=
  let* (md, id) := lz_inductive Σ ind in
  option_map (fun cd => (md, cd)) (nth_error id.(E.ind_ctors) k).

(** The fields of a branch: [tred_branch_context], argument order of the
    driver's [template_fields_context]. *)
Definition lz_fields_context (ind : inductive) (inst : Instance.t) (md : E.mutual_inductive_body)
    (cd : E.constructor_body) (params : list T.term) (names : list aname) : option E.context :=
  TemplateRed.tred_branch_context ind md cd inst params names.

Lemma lz_fields_context_eq : forall ind inst md cd params names,
  lz_fields_context ind inst md cd params names = TemplateRed.tred_branch_context ind md cd inst params names.
Proof. reflexivity. Qed.

(** ** 2. Atoms and leaves *)

Inductive latom : Type :=
| AHyp   (j : nat)                          (** the [j]-th declaration of [Γ] *)
| ASort  (s : sort)
| AConst (c : kername) (u : Instance.t)
| AInd   (i : inductive) (u : Instance.t).

Definition eqb_relevance (r r' : relevance) : bool :=
  match r, r' with Relevant, Relevant | Irrelevant, Irrelevant => true | _, _ => false end.

Definition eqb_name (n n' : name) : bool :=
  match n, n' with nAnon, nAnon => true | nNamed i, nNamed i' => eqb i i' | _, _ => false end.

Definition eqb_aname (a a' : aname) : bool :=
  eqb_name a.(binder_name) a'.(binder_name) && eqb_relevance a.(binder_relevance) a'.(binder_relevance).

(** Equalities of names (WP-KP item 1a): the front end's lookups end
    in a successful equality test (the bucket's), which walks the whole
    name; [Kername.eqb] decides it through [Kername.compare]
    ([compare_cont], [reflect_prod] on pairs).  These test the same
    equality directly: the ident, the module path, string by string
    ([String.eqb]), then for an inductive its index first. *)
Fixpoint eqb_dirpath (d d' : list ident) : bool :=
  match d, d' with
  | [], [] => true
  | x :: d, y :: d' => String.eqb x y && eqb_dirpath d d'
  | _, _ => false
  end.

Fixpoint eqb_modpath (mp mp' : modpath) : bool :=
  match mp, mp' with
  | MPfile dp, MPfile dp' => eqb_dirpath dp dp'
  | MPbound dp id k, MPbound dp' id' k' => String.eqb id id' && Nat.eqb k k' && eqb_dirpath dp dp'
  | MPdot mp id, MPdot mp' id' => String.eqb id id' && eqb_modpath mp mp'
  | _, _ => false
  end.

Definition eqb_kn (kn kn' : kername) : bool :=
  String.eqb (snd kn) (snd kn') && eqb_modpath (fst kn) (fst kn').

Definition eqb_ind (i i' : inductive) : bool :=
  Nat.eqb (inductive_ind i) (inductive_ind i') && eqb_kn (inductive_mind i) (inductive_mind i').

Definition eqb_latom (a b : latom) : bool :=
  match a, b with
  | AHyp j, AHyp j' => Nat.eqb j j'
  | ASort s, ASort s' => eqb s s'
  | AConst c u, AConst c' u' => eqb_kn c c' && eqb u u'
  | AInd i u, AInd i' u' => eqb_ind i i' && eqb u u'
  | _, _ => false
  end.

(** The keys of the front end's maps ([LazyIndex]): a hint, never an
    identity (a collision only lengthens a bucket). *)
Definition akey (a : latom) : kername :=
  match a with
  | AHyp j => (MPfile ["#hyp"%bs], string_of_nat j)
  | AConst c _ => c
  | AInd i _ => inductive_mind i
  | ASort _ => (MPfile [], ""%bs)
  end.

Inductive leaf : Type :=
| Latom (a : latom)
| Lctor (i : inductive) (k : nat) (u : Instance.t)
| Lind  (i : inductive) (frozen : bool)
| Linst (u : Instance.t) (ninv : option nat)   (** the instance and the [pinvert] shape *)
| Lproj (p : projection)
| Lbad.                                        (** a declined constructor *)

(** ** 3. A case's view: its branch contexts, or frozen *)

(** The case's parameters as de Bruijn indices behind [m] stored indices:
    the first parameter outermost ([tRel (m + n - 1)]), the last at
    [tRel m].  In the IL the parameter list is [pparams ++ indices], and
    [ictx_subst] substitutes [List.rev] of it under the context. *)
Definition lz_param_rels (n m : nat) : list T.term :=
  List.rev (map (fun k => T.tRel (m + k)) (seq 0 n)).

Definition ninv (p : T.predicate T.term) : option nat := option_map (@List.length _) p.(T.pinvert).

Definition case_indices (p : T.predicate T.term) : list T.term :=
  match p.(T.pinvert) with Some l => l | None => [] end.

(** [Some ctxs]: the case is relevant and every branch's context (names
    from [bcontext], let bodies from the declaration, under the
    parameters and indices) was built.  [None]: frozen. *)
Definition case_view (Σ : E.global_declarations) (ci : case_info) (p : T.predicate T.term)
    (brs : list (T.branch T.term)) : option (list (list (aname * option T.term))) :=
  match lz_inductive Σ ci.(ci_ind) with
  | Some (md, id) =>
      match id.(E.ind_relevance) with
      | Relevant =>
          let pars := lz_param_rels #|p.(T.pparams)| #|case_indices p| in
          (fix go (k : nat) (brs : list (T.branch T.term)) :=
             match brs with
             | [] => Some []
             | br :: brs' =>
                 let* cd := nth_error id.(E.ind_ctors) k in
                 let* fields := lz_fields_context ci.(ci_ind) p.(T.puinst) md cd pars br.(T.bcontext) in
                 let* rest := go (S k) brs' in
                 Some (map (fun d => (d.(B.decl_name), d.(B.decl_body))) fields :: rest)
             end) 0 brs
      | Irrelevant => None
      end
  | None => None
  end.

Definition is_frozen {A} (cv : option A) : bool := match cv with Some _ => false | None => true end.

(** ** 4. Leaves

    [lvl] bounds the nesting of branch let-bodies read from the
    declarations (a let body of a constructor may contain a case whose
    context has let bodies, and so on; these terms are not subterms of
    the input).  [lazy_front] runs at [S #|Σ|]: on a well-founded
    environment a constructor's context mentions only older inductives,
    so the bound is never reached; reaching it is [Lbad]. *)

Definition ctx_leaves (f : nat -> T.term -> list leaf) (np : nat) (ctx : list (aname * option T.term)) : list leaf :=
  (fix go (ctx : list (aname * option T.term)) : list leaf :=
     match ctx with
     | [] => []
     | (_, Some b) :: ctx' => f (#|ctx'| + np) b ++ go ctx'
     | (_, None) :: ctx' => go ctx'
     end) ctx.

Fixpoint leaves_at (lvl : nat) (Σ : E.global_declarations) {struct lvl} : nat -> T.term -> list leaf :=
  fix lv (d : nat) (t : T.term) {struct t} : list leaf :=
  match t with
  | T.tRel k => if Nat.ltb k d then [] else [Latom (AHyp (k - d))]
  | T.tVar _ | T.tEvar _ _ | T.tInt _ | T.tFloat _ | T.tString _ | T.tArray _ _ _ _ | T.tCoFix _ _ => [Lbad]
  | T.tSort s => [Latom (ASort s)]
  | T.tCast t _ _ => lv d t
  | T.tProd _ A B | T.tLambda _ A B => lv d A ++ lv (S d) B
  | T.tLetIn _ b A t => lv d b ++ lv d A ++ lv (S d) t
  | T.tApp f args => lv d f ++ concat (map (lv d) args)
  | T.tConst c u => [Latom (AConst c u)]
  | T.tInd i u => [Latom (AInd i u)]
  | T.tConstruct i k u => [Lctor i k u; Lind i false]
  | T.tCase ci p c brs =>
      let cv := case_view Σ ci p brs in
      Lind ci.(ci_ind) (is_frozen cv) :: Linst p.(T.puinst) (ninv p) ::
      concat (map (lv d) p.(T.pparams)) ++
      match p.(T.pinvert) with Some l => concat (map (lv d) l) | None => [] end ++
      lv (#|p.(T.pcontext)| + d) p.(T.preturn) ++ lv d c ++
      concat (map (fun br => lv (#|br.(T.bcontext)| + d) br.(T.bbody)) brs) ++
      match cv with
      | Some ctxs =>
          match lvl with
          | 0 => [Lbad]
          | S l => concat (map (ctx_leaves (leaves_at l Σ) (#|p.(T.pparams)| + #|case_indices p|)) ctxs)
          end
      | None => []
      end
  | T.tProj p c => Lproj p :: Lind p.(proj_ind) false :: lv d c
  | T.tFix mfix _ => concat (map (fun df => lv d df.(B.dtype) ++ lv (#|mfix| + d) df.(B.dbody)) mfix)
  end.

(** [leaves_at] with an accumulator (B2's bottleneck 2, WP-V7 fix 1):
    the same list in the same order, [leaves_acc lvl Σ d t acc =
    leaves_at lvl Σ d t ++ acc] ([LazyFrontIx.leaves_acc_app]), in
    time linear in the term ([leaves_at] copies the children's lists at
    every node, quadratic in the depth).  The search ([closure_step],
    [closure]) runs this one; [leaves_at] stays the specification. *)

Definition ctx_leaves_acc (f : nat -> T.term -> list leaf -> list leaf) (np : nat)
  : list (aname * option T.term) -> list leaf -> list leaf :=
  fix go ctx acc :=
    match ctx with
    | [] => acc
    | (_, Some b) :: ctx' => f (#|ctx'| + np) b (go ctx' acc)
    | (_, None) :: ctx' => go ctx' acc
    end.

Fixpoint leaves_acc (lvl : nat) (Σ : E.global_declarations) {struct lvl}
  : nat -> T.term -> list leaf -> list leaf :=
  fix lv (d : nat) (t : T.term) (acc : list leaf) {struct t} : list leaf :=
  match t with
  | T.tRel k => if Nat.ltb k d then acc else Latom (AHyp (k - d)) :: acc
  | T.tVar _ | T.tEvar _ _ | T.tInt _ | T.tFloat _ | T.tString _ | T.tArray _ _ _ _ | T.tCoFix _ _ => Lbad :: acc
  | T.tSort s => Latom (ASort s) :: acc
  | T.tCast t _ _ => lv d t acc
  | T.tProd _ A B | T.tLambda _ A B => lv d A (lv (S d) B acc)
  | T.tLetIn _ b A t => lv d b (lv d A (lv (S d) t acc))
  | T.tApp f args =>
      lv d f ((fix go (l : list T.term) : list leaf :=
                 match l with [] => acc | a :: l' => lv d a (go l') end) args)
  | T.tConst c u => Latom (AConst c u) :: acc
  | T.tInd i u => Latom (AInd i u) :: acc
  | T.tConstruct i k u => Lctor i k u :: Lind i false :: acc
  | T.tCase ci p c brs =>
      let cv := case_view Σ ci p brs in
      let tail :=
        match cv with
        | Some ctxs =>
            match lvl with
            | 0 => Lbad :: acc
            | S l => fold_right (fun ctx acc => ctx_leaves_acc (leaves_acc l Σ)
                                   (#|p.(T.pparams)| + #|case_indices p|) ctx acc) acc ctxs
            end
        | None => acc
        end in
      let tail := (fix gob (bs : list (T.branch T.term)) : list leaf :=
                     match bs with
                     | [] => tail
                     | br :: bs' => lv (#|br.(T.bcontext)| + d) br.(T.bbody) (gob bs')
                     end) brs in
      let tail := lv (#|p.(T.pcontext)| + d) p.(T.preturn) (lv d c tail) in
      let tail := match p.(T.pinvert) with
                  | Some l => (fix go (l : list T.term) : list leaf :=
                                 match l with [] => tail | a :: l' => lv d a (go l') end) l
                  | None => tail
                  end in
      Lind ci.(ci_ind) (is_frozen cv) :: Linst p.(T.puinst) (ninv p) ::
      (fix go (l : list T.term) : list leaf :=
         match l with [] => tail | a :: l' => lv d a (go l') end) p.(T.pparams)
  | T.tProj p c => Lproj p :: Lind p.(proj_ind) false :: lv d c acc
  | T.tFix mfix _ =>
      let n := #|mfix| in
      (fix go (l : B.mfixpoint T.term) : list leaf :=
         match l with
         | [] => acc
         | df :: l' => lv d df.(B.dtype) (lv (n + d) df.(B.dbody) (go l'))
         end) mfix
  end.

(** ** 5. The tables *)

Definition dummy_ind : inductive := mkInd (MPfile [], ""%bs) 0.
Definition dummy_proj : projection := mkProjection dummy_ind 0 0.

Record tables : Type := mktables {
  tb_atom : latom -> gidx;                       (** WP-GIDX: binary indices *)
  tb_ctor : inductive -> nat -> Instance.t -> gidx;
  tb_ind  : inductive -> bool -> gidx;           (** [true]: the frozen alias *)
  tb_inst : Instance.t -> option nat -> gidx;
  tb_proj : projection -> gidx;
  tb_atom_of : gidx -> latom;                    (** the entries *)
  tb_ctor_of : gidx -> inductive * nat * Instance.t;
  tb_ind_of  : gidx -> inductive * bool;
  tb_inst_of : gidx -> Instance.t * option nat;
  tb_proj_of : gidx -> projection
}.

Definition ckey (x : inductive * nat * Instance.t) : kername := let '(i, _, _) := x in inductive_mind i.
(** The equalities test the cheap discriminating component first (WP-KP
    item 1a): a bucket holds the entries whose names share an ident, so
    the name usually agrees and is compared last. *)
Definition eq_ctor (x y : inductive * nat * Instance.t) : bool :=
  let '(i, k, u) := x in let '(i', k', u') := y in Nat.eqb k k' && eqb_ind i i' && eqb u u'.
Definition ikey (x : inductive * bool) : kername := inductive_mind (fst x).
Definition eq_ind (x y : inductive * bool) : bool := Bool.eqb (snd x) (snd y) && eqb_ind (fst x) (fst y).
Definition ukey (x : Instance.t * option nat) : kername := (MPfile [], ""%bs).
Definition eq_onat (o o' : option nat) : bool :=
  match o, o' with Some n, Some n' => Nat.eqb n n' | None, None => true | _, _ => false end.
Definition eq_inst (x y : Instance.t * option nat) : bool := eqb (fst x) (fst y) && eq_onat (snd x) (snd y).
Definition pkey (p : projection) : kername := inductive_mind (proj_ind p).
Definition eq_proj (p q : projection) : bool :=
  Nat.eqb (proj_arg p) (proj_arg q) && Nat.eqb (proj_npars p) (proj_npars q) && eqb_ind (proj_ind p) (proj_ind q).

(** The non-atom leaves, deduplicated (a list and its set per kind), and
    whether a declined leaf was met.  E1: [st_ctors] holds only the
    foreign constructors (off their inductive's range, ill-formed); a
    constructor is otherwise its inductive atom's entry ([lpass]). *)
Record lstate : Type := mklstate {
  st_ctors : list (inductive * nat * Instance.t) * aset (inductive * nat * Instance.t);
  st_inds  : list (inductive * bool) * aset (inductive * bool);
  st_insts : list (Instance.t * option nat) * aset (Instance.t * option nat);
  st_projs : list projection * aset projection;
  st_bad   : bool
}.

Definition st_empty : lstate :=
  mklstate ([], aset_empty) ([], aset_empty) ([], aset_empty) ([], aset_empty) false.

Definition st_leaf (S : lstate) (l : leaf) : lstate :=
  match l with
  | Latom _ => S
  | Lctor i k u => mklstate (ladd ckey eq_ctor (i, k, u) (st_ctors S)) (st_inds S) (st_insts S) (st_projs S) (st_bad S)
  | Lind i b => mklstate (st_ctors S) (ladd ikey eq_ind (i, b) (st_inds S)) (st_insts S) (st_projs S) (st_bad S)
  | Linst u o => mklstate (st_ctors S) (st_inds S) (ladd ukey eq_inst (u, o) (st_insts S)) (st_projs S) (st_bad S)
  | Lproj p => mklstate (st_ctors S) (st_inds S) (st_insts S) (ladd pkey eq_proj p (st_projs S)) (st_bad S)
  | Lbad => mklstate (st_ctors S) (st_inds S) (st_insts S) (st_projs S) true
  end.

(** A one-entry memo ([LazyFront.lpass], WP-KP item 1b): an entry equal
    to the last one met is skipped, since [st_leaf] of a member is the
    identity ([ladd]). *)
Definition memo_hit {A} (eqa : A -> A -> bool) (m : option A) (x : A) : bool :=
  match m with Some y => eqa y x | None => false end.

Definition leaf_atoms (ls : list leaf) : list latom :=
  flat_map (fun l => match l with Latom a => [a] | _ => [] end) ls.

(** The lists the tables are built from (E1): the atoms in the sweep's
    order (bodyless atoms first, then the declarations' atoms by position
    from the oldest, then the let-bound hypotheses from the outermost),
    per atom its constructor count ([l_nctors]: an inductive's, [0]
    otherwise), the constructors (each inductive atom's, in atom order,
    then the foreign ones: an ill-formed constructor leaf off its
    inductive's range), the other leaves in order of first occurrence. *)
Record lists : Type := mklists {
  l_atoms : list latom;
  l_nctors : list nat;
  l_ctors : list (inductive * nat * Instance.t);
  l_inds  : list (inductive * bool);
  l_insts : list (Instance.t * option nat);
  l_projs : list projection
}.

(** The membership data of the lists (WP-KP item 1c; E1: a constructor's
    through its entry in the array, found by [tb_ctor]): the membership
    tests of [inject] ([VGInject.memb_at]) read them, where they scanned
    the lists. *)
Record lindex : Type := mklindex {
  ix_atoms : index latom;
  ix_carr  : arr (inductive * nat * Instance.t);
  ix_inds  : index (inductive * bool);
  ix_insts : index (Instance.t * option nat);
  ix_projs : index projection
}.

Definition lindex_of (Ls : lists) : lindex :=
  mklindex (idx_of akey (l_atoms Ls)) (arr_of (l_ctors Ls)) (idx_of ikey (l_inds Ls))
           (idx_of ukey (l_insts Ls)) (idx_of pkey (l_projs Ls)).

(** Membership through an index: [true] iff [idx_find] finds [x]. *)
Definition ix_has {A} (key : A -> kername) (eqa : A -> A -> bool) (m : index A) (x : A) : bool :=
  match idx_find key eqa m x with Some _ => true | None => false end.

Definition find_or {A} (key : A -> kername) (eqa : A -> A -> bool) (m : index A) (x : A) (d : gidx) : gidx :=
  match idx_find key eqa m x with Some i => i | None => d end.

Definition get_or {A} (a : arr A) (n : gidx) (d : A) : A :=
  match arr_get a n with Some x => x | None => d end.

(** E1: an inductive atom's constructors, [(i, k, u)] for [k < n]
    (the kernel's [(ind, k)] addressing: constructor [k] of the atom). *)
Definition sctors (a : latom) (n : nat) : list (inductive * nat * Instance.t) :=
  match a with AInd i u => map (fun k => (i, k, u)) (seq 0 n) | _ => [] end.

(** Per atom, the index of its first constructor entry, and the index
    past the last atom's ([cend]: the first foreign entry). *)
Fixpoint cbases (b : gidx) (ns : list nat) : list gidx :=
  match ns with [] => [] | n :: ns' => b :: cbases (gidx_add_nat b n) ns' end.

Fixpoint cend (b : gidx) (ns : list nat) : gidx :=
  match ns with [] => b | n :: ns' => cend (gidx_add_nat b n) ns' end.

(** The structural entries' count ([cend] read in [nat]). *)
Definition nstruct (Ls : lists) : nat := fold_right plus 0 (l_nctors Ls).

(** An atom off the table is sent to [gidx_of_nat (length l_atoms)] (then
    [iscoped] fails); the other kinds to [gidx_first], as il2's
    [lazy_tables] (to [0]).  A constructor [(i, k, u)] (E1) is the entry
    [k] past its inductive atom's base when [k] is below the atom's count,
    else a foreign entry (by the index of the entries past [cend]); no
    search over an inductive's constructors. *)
Definition lazy_tables (Ls : lists) : tables :=
  let n := gidx_of_nat (length (l_atoms Ls)) in
  let ia := idx_of akey (l_atoms Ls) in let aa := arr_of (l_atoms Ls) in
  let cb := arr_of (cbases gidx_first (l_nctors Ls)) in let cn := arr_of (l_nctors Ls) in
  let ce := cend gidx_first (l_nctors Ls) in
  let ic := idx_fill ckey idx_empty ce (skipn (nstruct Ls) (l_ctors Ls)) in
  let ac := arr_of (l_ctors Ls) in
  let ii := idx_of ikey (l_inds Ls) in let ai := arr_of (l_inds Ls) in
  let iu := idx_of ukey (l_insts Ls) in let au := arr_of (l_insts Ls) in
  let ip := idx_of pkey (l_projs Ls) in let ap := arr_of (l_projs Ls) in
  mktables (fun a => find_or akey eqb_latom ia a n)
           (fun i k u =>
              let g := find_or akey eqb_latom ia (AInd i u) n in
              match arr_get cn g with
              | Some m => if Nat.ltb k m then gidx_add_nat (get_or cb g gidx_first) k
                          else find_or ckey eq_ctor ic (i, k, u) gidx_first
              | None => find_or ckey eq_ctor ic (i, k, u) gidx_first
              end)
           (fun i b => find_or ikey eq_ind ii (i, b) gidx_first)
           (fun u o => find_or ukey eq_inst iu (u, o) gidx_first)
           (fun p => find_or pkey eq_proj ip p gidx_first)
           (fun g => get_or aa g (AHyp 0))
           (fun r => get_or ac r (dummy_ind, 0, []))
           (fun k => get_or ai k (dummy_ind, false))
           (fun k => get_or au k ([], None))
           (fun q => get_or ap q dummy_proj).

(** The calculus's readings, precomputed per entry: a constructor's
    inductive is the entry [(ind, false)], never a frozen alias. *)
Definition lazy_readings (Ls : lists) (tb : tables) : readings :=
  let ci := arr_of (map (fun x => let '(i, k, _) := x in (tb_ind tb i false, k)) (l_ctors Ls)) in
  let pi := arr_of (map (fun p => (tb_ind tb (proj_ind p) false, proj_npars p, proj_arg p)) (l_projs Ls)) in
  mkreadings (fun r => fst (get_or ci r (gidx_first, 0)))
             (fun r => snd (get_or ci r (gidx_first, 0)))
             (fun q => fst (fst (get_or pi q (gidx_first, 0, 0))))
             (fun q => snd (fst (get_or pi q (gidx_first, 0, 0))))
             (fun q => snd (get_or pi q (gidx_first, 0, 0))).

(** The machine's readings: a constructor's parameters and fields, from
    the declarations (il2 C25: a wrong arity changes the object, not the
    decoding). *)
Definition ctor_shape (Σ : E.global_declarations) (x : inductive * nat * Instance.t) : nat * nat :=
  let '(i, k, _) := x in
  match lz_constructor Σ i k with Some (md, cd) => (md.(E.ind_npars), cd.(E.cstr_arity)) | None => (0, 0) end.

(** E1: an inductive atom's constructors' shapes, one declaration lookup
    per atom ([map (ctor_shape Σ) (sctors a n)], [sshapes_eq]). *)
Definition sshapes (Σ : E.global_declarations) (a : latom) (n : nat) : list (nat * nat) :=
  match a with
  | AInd i u =>
      match lz_inductive Σ i with
      | Some (md, id) => map (fun k => match nth_error id.(E.ind_ctors) k with
                                       | Some cd => (md.(E.ind_npars), cd.(E.cstr_arity)) | None => (0, 0) end) (seq 0 n)
      | None => repeat (0, 0) n
      end
  | _ => []
  end.

Definition lazy_mreadings (Σ : E.global_declarations) (Ls : lists) (rd : readings) : mreadings :=
  let mi := arr_of (concat (map (fun x => sshapes Σ (fst x) (snd x)) (combine (l_atoms Ls) (l_nctors Ls))) ++
                    map (ctor_shape Σ) (skipn (nstruct Ls) (l_ctors Ls))) in
  mkmreadings rd (fun r => get_or mi r (0, 0)).

(** ** 6. The translation *)

(** The laziness policy: il2's [lazy_policy] ([TransTables.v:413-418]):
    every argument and let definition is delayed except one that is
    already a value or an atom. *)
Definition policy := T.term -> bool.

Definition lazy_policy : policy :=
  fun a => match a with
           | T.tRel _ | T.tSort _ | T.tConst _ _ | T.tInd _ _ | T.tConstruct _ _ _
           | T.tLambda _ _ _ | T.tProd _ _ _ => false
           | _ => true
           end.

(** No marker: the branch let bodies (il2 C324) and the calculus's
    reading. *)
Definition strict_policy : policy := fun _ => false.

Definition delay (π : policy) (a : T.term) (p : il) : il := if π a then Ithunk p else p.

Definition cinfo_of (tb : tables) (ci : case_info) (p : T.predicate T.term) (frozen : bool) : cinfo :=
  mkcinfo (tb_ind tb ci.(ci_ind) frozen) ci.(ci_npar) ci.(ci_relevance) (tb_inst tb p.(T.puinst) (ninv p))
          p.(T.pcontext).

(** A branch context translated: a let body at its own depth (the outer
    declarations of the context, then the parameters and indices). *)
Definition ctx_trans (f : nat -> T.term -> il) (np : nat) (ctx : list (aname * option T.term))
  : list (aname * option il) :=
  (fix go (ctx : list (aname * option T.term)) : list (aname * option il) :=
     match ctx with
     | [] => []
     | (na, b) :: ctx' => (na, option_map (f (#|ctx'| + np)) b) :: go ctx'
     end) ctx.

(** The translation, constructor by constructor of [Ast.term] (at depth
    [d]: [d] binders of the input above the position):

    | [Ast.term]            | IL                                                        |
    |-----------------------|-----------------------------------------------------------|
    | [tRel k], [k < d]     | [Irel k]                                                  |
    | [tRel k], [k >= d]    | [Iatom (AHyp (k - d))] (δ iff [Γ]'s declaration has a body) |
    | [tSort s]             | [Iatom (ASort s)]                                         |
    | [tConst c u]          | [Iatom (AConst c u)] (δ iff [cst_body] is [Some])         |
    | [tInd i u]            | [Iatom (AInd i u)]                                        |
    | [tConstruct i k u]    | [Ictor (i, k, u)]                                         |
    | [tCast t _ _]         | the translation of [t]                                    |
    | [tProd]/[tLambda]     | [Iprod]/[Ilam], same [aname]                              |
    | [tLetIn na b A t]     | [Ilet na (delay b) A t]                                   |
    | [tApp f args]         | [mkIApps f (map delay args)]                              |
    | [tCase ci p c brs]    | [Icase] with [cinfo_of] ([(ind, frozen)], [ci_npar],      |
    |                       | [ci_relevance], [(puinst, ninv p)], [pcontext]), params   |
    |                       | [pparams ++ pinvert], [preturn], [c], contexts            |
    |                       | from [case_view] (frozen: names only), bodies             |
    | [tProj p c]           | [Iproj p c]                                               |
    | [tFix mfix i]         | [Ifix] (name, type, [rarg], body), same index             |
    | [tVar], [tEvar], [tInt], [tFloat], [tString], [tArray], [tCoFix] | declined ([Lbad]; [Iatom gidx_first]) |

    [delay] is [Ithunk] when [π] says so; nothing else is delayed (in
    particular no type of a fixpoint's telescope).  Branch let bodies
    are translated at [strict_policy], at level [lvl - 1]. *)

Section Trans.
Variable Σ : E.global_declarations.
Variable tb : tables.

Fixpoint trans_at (lvl : nat) (π : policy) {struct lvl} : nat -> T.term -> il :=
  fix tr (d : nat) (t : T.term) {struct t} : il :=
  match t with
  | T.tRel k => if Nat.ltb k d then Irel k else Iatom (tb_atom tb (AHyp (k - d)))
  | T.tVar _ | T.tEvar _ _ | T.tInt _ | T.tFloat _ | T.tString _ | T.tArray _ _ _ _ | T.tCoFix _ _ => Iatom gidx_first  (** declined *)
  | T.tSort s => Iatom (tb_atom tb (ASort s))
  | T.tCast t _ _ => tr d t
  | T.tProd na A B => Iprod na (tr d A) (tr (S d) B)
  | T.tLambda na A b => Ilam na (tr d A) (tr (S d) b)
  | T.tLetIn na b A t => Ilet na (delay π b (tr d b)) (tr d A) (tr (S d) t)
  | T.tApp f args => mkIApps (tr d f) (map (fun a => delay π a (tr d a)) args)
  | T.tConst c u => Iatom (tb_atom tb (AConst c u))
  | T.tInd i u => Iatom (tb_atom tb (AInd i u))
  | T.tConstruct i k u => Ictor (tb_ctor tb i k u)
  | T.tCase ci p c brs =>
      let cv := case_view Σ ci p brs in
      let bodies := map (fun br => tr (#|br.(T.bcontext)| + d) br.(T.bbody)) brs in
      let ctxs := match cv with
                  | Some ctxs =>
                      match lvl with
                      | 0 => map (fun br => map (fun na => (na, None)) br.(T.bcontext)) brs
                      | S l => map (ctx_trans (trans_at l strict_policy) (#|p.(T.pparams)| + #|case_indices p|)) ctxs
                      end
                  | None => map (fun br => map (fun na => (na, None)) br.(T.bcontext)) brs
                  end in
      Icase (cinfo_of tb ci p (is_frozen cv))
            (map (tr d) p.(T.pparams) ++ match p.(T.pinvert) with Some l => map (tr d) l | None => [] end)
            (tr (#|p.(T.pcontext)| + d) p.(T.preturn))
            (tr d c)
            (combine ctxs bodies)
  | T.tProj p c => Iproj (tb_proj tb p) (tr d c)
  | T.tFix mfix i =>
      Ifix (map (fun df => (df.(B.dname), tr d df.(B.dtype), df.(B.rarg), tr (#|mfix| + d) df.(B.dbody))) mfix) i
  end.

End Trans.

(** ** 7. δ bodies, declared types, and the sweep (E1) *)

Definition atom_body (Σ : E.global_declarations) (Γ : E.context) (a : latom) : option T.term :=
  match a with
  | AHyp j => match nth_error Γ j with Some d => option_map (T.lift (S j) 0) d.(B.decl_body) | None => None end
  | AConst c u =>
      match lz_lookup Σ c with
      | Some (E.ConstantDecl cb) => option_map (subst_instance u) cb.(E.cst_body)
      | _ => None
      end
  | _ => None
  end.

(** *** The declared types (WP-FFix)

    The driver reads declared types ([vneutral]'s constructor telescope,
    a constant's type, the singleton step's and the case step's fields,
    indices and predicate contexts) and [inject]s them; [inject] declines
    a term whose leaves are not table members.  So the closure also loads
    the leaves of the DECLARED TYPES of what it reaches, as the
    prototype's [vclosure] (ValueEngine.v §2): a constant's type, and for
    an inductive its block's arity, parameters, indices, constructors'
    types, fields and indices, together with the leaves the driver builds
    from the declaration itself (the block's inductives as the telescopes
    substitute them, the constructors, the frozen alias and the instance
    shapes of the singleton step's projections).  The kernel reads a
    declared type from the environment on demand; the verified instance
    fixes its atom numbering at load, so everything [inject] may meet is
    loaded first (the prototype's deviation, kept).

    Each term is read at the exact depth of its position in the
    declaration ([ctx_dterms]: a context declaration under the ones before
    it).  Two kinds of leaves are dropped from these lists: hypothesis
    atoms (a declared type is closed; the goal's context is not its
    context) and declined leaves (a declared type is never translated to
    code: a declined construct only makes [inject] decline that type at
    run time, as before). *)

(** The terms of a context, each with its depth: a declaration under
    the declarations after it in the list, above [np] binders. *)
Fixpoint ctx_dterms (np : nat) (ctx : E.context) : list (nat * T.term) :=
  match ctx with
  | [] => []
  | d :: ctx' =>
      match d.(B.decl_body) with Some b => [(#|ctx'| + np, b)] | None => [] end ++
      (#|ctx'| + np, d.(B.decl_type)) :: ctx_dterms np ctx'
  end.

(** The terms of one inductive body of a block: its arity, the block's
    parameters, its indices (under the parameters), per constructor its
    type (under the block's arities), fields (under the arities and the
    parameters) and indices (under the fields), per projection its type
    (under the parameters and the record). *)
Definition ind_dterms (md : E.mutual_inductive_body) (id : E.one_inductive_body) : list (nat * T.term) :=
  let nb := #|md.(E.ind_bodies)| in
  let np := #|md.(E.ind_params)| in
  (0, id.(E.ind_type)) :: ctx_dterms 0 md.(E.ind_params) ++ ctx_dterms np id.(E.ind_indices) ++
  concat (map (fun cd =>
     (nb, cd.(E.cstr_type)) :: ctx_dterms (nb + np) cd.(E.cstr_args) ++
     map (fun t => (nb + np + #|cd.(E.cstr_args)|, t)) cd.(E.cstr_indices)) id.(E.ind_ctors)) ++
  map (fun pd => (S md.(E.ind_npars), pd.(E.proj_type))) id.(E.ind_projs).

(** The block's inductives at the instance (the telescopes substitute
    them, [template_inductive_subst]). *)
Definition sib_atoms (md : E.mutual_inductive_body) (i : inductive) (u : Instance.t) : list latom :=
  map (fun k => AInd (mkInd i.(inductive_mind) k) u) (seq 0 #|md.(E.ind_bodies)|).

(** The leaves the driver builds from an inductive's declaration: its
    constructors (with their inductive), its frozen alias and the
    instance shapes of a case on it (the singleton step's projections,
    [template_make_projections], and its predicates), its projections. *)
Definition ind_marks (md : E.mutual_inductive_body) (i : inductive) (u : Instance.t)
    (id : E.one_inductive_body) : list leaf :=
  Lind i false :: Lind i true :: Linst u None :: Linst u (Some #|id.(E.ind_indices)|) ::
  concat (mapi (fun k _ => [Lctor i k u; Lind i false]) id.(E.ind_ctors)) ++
  concat (mapi (fun k _ => [Lproj (mkProjection i md.(E.ind_npars) k); Lind i false]) id.(E.ind_projs)).

(** An atom's declared terms, at its instance. *)
Definition atom_dterms (Σ : E.global_declarations) (a : latom) : list (nat * T.term) :=
  match a with
  | AConst c u =>
      match lz_lookup Σ c with
      | Some (E.ConstantDecl cb) => [(0, subst_instance u cb.(E.cst_type))]
      | _ => []
      end
  | AInd i u =>
      match lz_inductive Σ i with
      | Some (md, id) => map (fun x => (fst x, subst_instance u (snd x))) (ind_dterms md id)
      | None => []
      end
  | _ => []
  end.

Definition atom_marks (Σ : E.global_declarations) (a : latom) : list leaf :=
  match a with
  | AInd i u => match lz_inductive Σ i with Some (md, id) => ind_marks md i u id | None => [] end
  | _ => []
  end.

Definition type_leaf (l : leaf) : bool :=
  match l with Latom (AHyp _) | Lbad => false | _ => true end.

(** The leaves of an atom's declared types, by a leaves function [f]
    ([leaves_acc] when run, [leaves_at] in the proofs). *)
Definition atom_type_leaves (f : nat -> T.term -> list leaf) (Σ : E.global_declarations) (a : latom) : list leaf :=
  filter type_leaf (atom_marks Σ a ++ concat (map (fun x => f (fst x) (snd x)) (atom_dterms Σ a))).

(** The inductive of a constructor, of a case (its instance is the next
    leaf, [Linst]) and of a projection (monomorphic instance): the
    prototype's [extra_inds]. *)
Fixpoint leaf_inds (ls : list leaf) : list latom :=
  match ls with
  | [] => []
  | Lctor i _ u :: ls' => AInd i u :: leaf_inds ls'
  | Lind i _ :: Linst u _ :: ls' => AInd i u :: leaf_inds ls'
  | Lproj p :: ls' => AInd p.(proj_ind) [] :: leaf_inds ls'
  | _ :: ls' => leaf_inds ls'
  end.

Definition leaf_kids (ls : list leaf) : list latom := leaf_atoms ls ++ leaf_inds ls.

Definition same_mind (m : kername) (a : latom) : bool :=
  match a with AInd i _ => eqb i.(inductive_mind) m | _ => false end.

(** The children of an atom whose leaves (δ body and declared types) are
    [ls]: their atoms and inductives; for an inductive, its block's
    inductives at its instance and no other atom of its block (a block
    mentions itself; its other instances are not loaded). *)
Definition atom_kids (Σ : E.global_declarations) (a : latom) (ls : list leaf) : list latom :=
  match a with
  | AInd i u =>
      match lz_inductive Σ i with
      | Some (md, _) => sib_atoms md i u ++ filter (fun c => negb (same_mind i.(inductive_mind) c)) (leaf_kids ls)
      | None => leaf_kids ls
      end
  | _ => leaf_kids ls
  end.

(** The leaves of an atom whose δ body is [b] (none without one) and
    whose declared types are read from [Σ], by the linear walk. *)
Section Leaves.
Variable Σ : E.global_declarations.
Variable lvl : nat.

Definition body_leaves (b : option T.term) : list leaf :=
  match b with Some v => leaves_acc lvl Σ 0 v [] | None => [] end.

(** The leaves of an atom: its δ body's, then its declared types'. *)
Definition atom_leaves (c : latom) (b : option T.term) : list leaf :=
  let tl := atom_type_leaves (fun d t => leaves_acc lvl Σ d t []) Σ c in
  match b with Some v => leaves_acc lvl Σ 0 v tl | None => tl end.

End Leaves.

(** *** The sweep (E1, design E of [lazy/bench/RESULTS-load.md] §6)

    What the goal reaches through δ bodies and declared types is found
    by ONE walk in the declarations' order, not by a search: the goal's
    atoms are met first, then the context [Γ] from its innermost
    declaration, then the environment from its most recent declaration
    to its oldest.  A declaration's atoms (its name at every instance met
    so far; an inductive's whole block) are resolved when the walk reaches
    it, and only their children are then added, all of them older (an
    environment's body and types refer only to older declarations, a
    context's body to outer declarations: [wf Σ], [LazyFrontWf]).  The walk
    stops as soon as nothing is pending.  Emitting in walk order and
    consing gives the atoms from the oldest declaration on: a δ body's
    atoms are numbered below it, by construction (Rocq's kernel: the
    environment is well founded since every declaration was checked in
    its prefix, so [Environ]'s δ table needs no order check).

    The sweep keeps one map ([smap], keyed like the tables, [akey]) of the
    atoms met: pending ([true]: waiting for its declaration) or done,
    and for an inductive atom its constructor count (to address a
    constructor leaf as its inductive's [k]-th entry, [lpass]).

    Nothing is assumed of [Σ] for soundness: a child met after the walk
    passed its declaration (already done, or still pending when the walk
    ends) is either inert (no δ body, no leaves: an undeclared name, an
    unbound hypothesis) and numbered first, or the front end declines
    ([st_bad]); the test is the lookup that deduplicates the child.  On a
    well-founded environment it never declines ([LazyFrontTotal]).  The
    contents are read by name, as before ([atom_body], [atom_leaves]). *)

Definition is_somet {A} (o : option A) : bool := match o with Some _ => true | None => false end.

Definition smap : Type := amap latom (bool * nat).

Record sstate : Type := mksstate {
  ss_map   : smap;                           (** every atom met: (pending?, constructor count) *)
  ss_pend  : list latom;                     (** every atom met pending, last first *)
  ss_npend : nat;                            (** how many are still pending *)
  ss_low   : list latom;                     (** the bodyless atoms of no declaration, last first *)
  ss_out   : list (latom * option T.term);   (** resolved, with their δ bodies, last first *)
  ss_st    : lstate                          (** the other leaves (foreign constructors) *)
}.

(** An inductive atom's constructor count. *)
Definition anctors (Σ : E.global_declarations) (a : latom) : nat :=
  match a with
  | AInd i _ => match lz_inductive Σ i with Some (_, id) => #|id.(E.ind_ctors)| | None => 0 end
  | _ => 0
  end.

(** Sorts: no declaration, no δ body. *)
Definition low_kind (a : latom) : bool :=
  match a with ASort _ => true | _ => false end.

Definition gnamed (kn : kername) (a : latom) : bool :=
  match a with
  | AConst c _ => eqb_kn c kn
  | AInd i _ => eqb_kn (inductive_mind i) kn
  | _ => false
  end.

Definition sm_find (M : smap) (a : latom) : option (bool * nat) := am_find akey eqb_latom M a.

Definition st_setbad (S : lstate) : lstate := mklstate (st_ctors S) (st_inds S) (st_insts S) (st_projs S) true.

Definition ss_bad (s : sstate) : sstate :=
  mksstate (ss_map s) (ss_pend s) (ss_npend s) (ss_low s) (ss_out s) (st_setbad (ss_st s)).

Definition ss_setst (s : sstate) (S : lstate) : sstate :=
  mksstate (ss_map s) (ss_pend s) (ss_npend s) (ss_low s) (ss_out s) S.

(** A child [c] of an atom with a δ body ([hb]) or not: pending, met
    first now, or done.  A done child of a δ body is behind it in the
    walk: declined (unless bodyless of no declaration). *)
Definition kid_add (Σ : E.global_declarations) (hb : bool) (s : sstate) (c : latom) : sstate :=
  match sm_find (ss_map s) c with
  | Some (true, _) => s
  | Some (false, _) => if low_kind c || negb hb then s else ss_bad s
  | None =>
      if low_kind c then
        mksstate (am_add akey (ss_map s) c (false, 0)) (ss_pend s) (ss_npend s) (c :: ss_low s) (ss_out s) (ss_st s)
      else
        mksstate (am_add akey (ss_map s) c (true, anctors Σ c)) (c :: ss_pend s) (S (ss_npend s))
                 (ss_low s) (ss_out s) (ss_st s)
  end.

(** The constructor count the map holds for an inductive atom. *)
Definition ccount (M : smap) (i : inductive) (u : Instance.t) : nat :=
  match sm_find M (AInd i u) with Some (_, n) => n | None => 0 end.

(** The non-atom leaves, one at a time: a constructor below its
    inductive's count is that inductive's entry (nothing to record),
    else foreign; the others as [st_leaf]. *)
Definition lstep (M : smap) (S : lstate) (l : leaf) : lstate :=
  match l with
  | Latom _ => S
  | Lctor i k u => if Nat.ltb k (ccount M i u) then S else st_leaf S l
  | _ => st_leaf S l
  end.

(** [fold_left (lstep M)] with a memo of the last constructor's
    inductive (and its count) and of the last inductive leaf
    ([lpass_eq]): numerals, lists and strings meet the same ones in runs. *)
Fixpoint lpass (M : smap) (mc : option (inductive * Instance.t * nat)) (mi : option (inductive * bool))
    (ls : list leaf) (S : lstate) : lstate :=
  match ls with
  | [] => S
  | Lctor i k u :: ls' =>
      let n := match mc with
               | Some (i', u', n) => if eqb_ind i i' && eqb u u' then n else ccount M i u
               | None => ccount M i u
               end in
      lpass M (Some (i, u, n)) mi ls' (if Nat.ltb k n then S else st_leaf S (Lctor i k u))
  | Lind i b :: ls' =>
      if memo_hit eq_ind mi (i, b) then lpass M mc mi ls' S
      else lpass M mc (Some (i, b)) ls' (st_leaf S (Lind i b))
  | Latom _ :: ls' => lpass M mc mi ls' S
  | l :: ls' => lpass M mc mi ls' (st_leaf S l)
  end.

(** One atom, resolved with its δ body: its children, then its other
    leaves. *)
Definition sproc (Σ : E.global_declarations) (lvl : nat) (s : sstate) (ab : latom * option T.term) : sstate :=
  let ls := atom_leaves Σ lvl (fst ab) (snd ab) in
  let s := fold_left (kid_add Σ (is_somet (snd ab))) (atom_kids Σ (fst ab) ls) s in
  ss_setst s (lpass (ss_map s) None None ls (ss_st s)).

(** The goal's leaves [ls]: its children (nothing is done yet), its other
    leaves. *)
Definition sroot (Σ : E.global_declarations) (ls : list leaf) : sstate :=
  let s := fold_left (kid_add Σ false) (leaf_kids ls) (mksstate (am_empty) [] 0 [] [] st_empty) in
  ss_setst s (lpass (ss_map s) None None ls (ss_st s)).

(** Resolve, in one bucket, the pending atoms [P] selects: they become
    done (the group [fst]) in the new bucket ([snd]). *)
Fixpoint bres (P : latom -> bool) (b : list (latom * (bool * nat))) : list latom * list (latom * (bool * nat)) :=
  match b with
  | [] => ([], [])
  | (a, (p, n)) :: b' =>
      let '(g, nb) := bres P b' in
      if p && P a then (a :: g, (a, (false, n)) :: nb) else (g, (a, (p, n)) :: nb)
  end.

(** One round at a walk position: the pending atoms of bucket [k] that
    [P] selects are emitted with their δ bodies, then processed.  [None]:
    nothing to resolve. *)
Definition sround (Σ : E.global_declarations) (Γ : E.context) (lvl : nat) (P : latom -> bool) (k : ident)
    (s : sstate) : option sstate :=
  let '(g, nb) := bres P (am_bucket (ss_map s) k) in
  match g with
  | [] => None
  | _ =>
      let ab := map (fun a => (a, atom_body Σ Γ a)) g in
      Some (fold_left (sproc Σ lvl) ab
              (mksstate (am_put (ss_map s) k nb) (ss_pend s) (ss_npend s - #|g|) (ss_low s) (ab ++ ss_out s) (ss_st s)))
  end.

(** At a declaration [kn]: its pending atoms, then, once more, those its
    first round met.  The second round only serves [sib_atoms] (an
    inductive's block: the siblings of its inductives are at the same
    position).  An atom both rounds miss stays pending, falls into
    [sunres] and is declined unless [inert] ([lazy_checks]), so
    soundness never depends on the number of rounds. *)
Definition sround2 (Σ : E.global_declarations) (Γ : E.context) (lvl : nat) (kn : kername) (s : sstate) : sstate :=
  match sround Σ Γ lvl (gnamed kn) (snd kn) s with
  | None => s
  | Some s1 => match sround Σ Γ lvl (gnamed kn) (snd kn) s1 with None => s1 | Some s2 => s2 end
  end.

(** The context, from its innermost declaration ([AHyp j] at [j]). *)
Fixpoint shyps (Σ : E.global_declarations) (Γ : E.context) (lvl : nat) (j : nat) (Γr : E.context) (s : sstate) : sstate :=
  match Γr with
  | [] => s
  | _ :: Γr' =>
      shyps Σ Γ lvl (S j) Γr'
        (match sround Σ Γ lvl (eqb_latom (AHyp j)) (snd (akey (AHyp j))) s with Some s' => s' | None => s end)
  end.

(** The environment, from its most recent declaration, while an atom is
    pending. *)
Fixpoint sdecls (Σ : E.global_declarations) (Γ : E.context) (lvl : nat) (Σr : E.global_declarations) (s : sstate) : sstate :=
  match ss_npend s with
  | 0 => s
  | S _ =>
      match Σr with
      | [] => s
      | (kn, _) :: Σr' => sdecls Σ Γ lvl Σr' (sround2 Σ Γ lvl kn s)
      end
  end.

Definition sweep (Σ : E.global_declarations) (Γ : E.context) (lvl : nat) (ls : list leaf) : sstate :=
  sdecls Σ Γ lvl Σ (shyps Σ Γ lvl 0 Γ (sroot Σ ls)).

(** The atoms still pending after the walk (none, when it stopped early). *)
Definition sunres (s : sstate) : list latom :=
  match ss_npend s with
  | 0 => []
  | S _ => filter (fun a => match sm_find (ss_map s) a with Some (true, _) => true | _ => false end) (ss_pend s)
  end.

(** A pending atom left over is accepted when inert: no δ body, no leaves. *)
Definition inert (Σ : E.global_declarations) (Γ : E.context) (lvl : nat) (a : latom) : bool :=
  match atom_body Σ Γ a with
  | Some _ => false
  | None => match atom_leaves Σ lvl a None with [] => true | _ => false end
  end.

Definition ccount_at (M : smap) (a : latom) : nat := match sm_find M a with Some (_, n) => n | None => 0 end.

(** ** 8. The program and the front end *)

Record lazy_prog : Type := mklazyprog {
  lp_goal  : T.term;
  lp_lists : lists;
  lp_tb    : tables;
  lp_rd    : readings;
  lp_mr    : mreadings;
  lp_ng    : nat;                 (** the number of atoms *)
  lp_F     : flags;
  lp_body  : gidx -> option T.term; (** the δ body of an atom *)
  lp_gcode : gidx -> il;          (** its code (with laziness markers), [Irel 0] if none *)
  lp_glob  : gidx -> il;          (** the calculus's δ table: [strip] of the code *)
  lp_code  : il;                  (** the goal's code *)
  lp_ok    : bool;                (** [lazy_checks]'s answer *)
  lp_ix    : lindex;              (** the lists' indexes (WP-KP item 1c) *)
  lp_ix_eq : lp_ix = lindex_of lp_lists;  (** erased; pins [lp_ix] *)
  lp_ngi   : gidx;                (** WP-GIDX: the atom bound, binary *)
  lp_ngi_eq : lp_ngi = gidx_of_nat lp_ng  (** erased; pins [lp_ngi] *)
}.

(** E1: a constructor's membership through its entry, found by [tb_ctor]
    (no search over the inductive's constructors). *)
Definition ctor_memb (P : lazy_prog) (i : inductive) (n : nat) (u : Instance.t) : bool :=
  match arr_get (ix_carr (lp_ix P)) (tb_ctor (lp_tb P) i n u) with Some y => eq_ctor y (i, n, u) | None => false end.

Definition lazy_flags (body : gidx -> option T.term) : flags :=
  mkflags true true true true (fun g => match body g with Some _ => true | None => false end) (fun _ => true).

(** The fixpoint condition, hereditarily, with the branch let-bodies at
    the next level down (as [leaves_at] and [trans_at] read them). *)
Definition tele_okb (k : nat) (ty : T.term) : bool :=
  match TemplateRed.tred_telescope_binder k ty with Some _ => true | None => false end.

Fixpoint fixok_at (lvl : nat) (Σ : E.global_declarations) {struct lvl} : T.term -> bool :=
  fix fo (t : T.term) {struct t} : bool :=
  match t with
  | T.tCast t _ _ => fo t
  | T.tProd _ A B | T.tLambda _ A B => fo A && fo B
  | T.tLetIn _ b A t => fo b && fo A && fo t
  | T.tApp f args => fo f && forallb fo args
  | T.tCase ci p c brs =>
      forallb fo p.(T.pparams) && match p.(T.pinvert) with Some l => forallb fo l | None => true end &&
      fo p.(T.preturn) && fo c && forallb (fun br => fo br.(T.bbody)) brs &&
      match case_view Σ ci p brs with
      | Some ctxs =>
          match lvl with
          | 0 => true
          | S l => forallb (fun ctx => forallb (fun x => match snd x with Some b => fixok_at l Σ b | None => true end) ctx) ctxs
          end
      | None => true
      end
  | T.tProj _ c => fo c
  | T.tFix mfix i =>
      Nat.ltb i #|mfix| && forallb (fun d => tele_okb d.(B.rarg) d.(B.dtype) && fo d.(B.dtype) && fo d.(B.dbody)) mfix
  | _ => true
  end.

(** The decidable checks the WP-D theorems need: no declined leaf (nor
    a backward reference the sweep met, [kid_add], nor a leftover that is
    not inert, [inert]), the goal's code is scoped against the table
    ([iscoped]: closed, fixpoint indices in range, atoms below [ng]), and
    every δ body reached passes [fixok_at] ([fok]).  E1: no order check; a
    δ body's code mentions only older atoms by the sweep's construction
    ([LazyFrontFacts.po_below]).  E2: no per-slot code check either; a δ
    slot's code is scoped by [LazyFrontTotal.code_ok] from its leaves
    (no [Lbad], atoms below it) and [fok] ([LazyFrontFacts.po_scoped]),
    so the codes are not built here (they are [prog_of_sweep]'s
    suspensions). *)
Definition lazy_checks (bad : bool) (ng : gidx) (code : il) (fok : bool) : bool :=
  negb bad && iscoped ng 0 code && fok.

(** The level bound of the branch let-bodies' nesting ([leaves_at]). *)
Definition front_level (Σ : E.global_declarations) : nat := S #|Σ|.

(** The program of a finished sweep [s]: the atoms (the leftovers and
    the bodyless atoms first, then the resolved ones from the oldest
    declaration), the lists, tables, codes and checks. *)
Definition prog_of_sweep (s : sstate) (Σ : E.global_declarations) (Γ : E.context) (π : policy) (t : T.term) : lazy_prog :=
  let lvl := front_level Σ in
  let ur := sunres s in
  let ab := map (fun a => (a, None)) (ur ++ ss_low s) ++ ss_out s in
  let atoms := map fst ab in
  let ncs := map (ccount_at (ss_map s)) atoms in
  let St := ss_st s in
  let Ls := mklists atoms ncs (concat (map (fun x => sctors (fst x) (snd x)) (combine atoms ncs)) ++ fst (st_ctors St))
              (fst (st_inds St)) (fst (st_insts St)) (fst (st_projs St)) in
  let tb := lazy_tables Ls in
  let rd := lazy_readings Ls tb in
  let ng := length ab in
  let bodies := arr_of (map snd ab) in
  let body g := get_or bodies g None in
  (* E2: a δ slot's code is a suspension (kernel [cClosure.ml]'s
     [Table.lookup] / [value_of]: a constant's body is looked at when
     the constant is first unfolded), translated on first force and
     shared after (the realizer is [Lazy.t]).  Every slot has its own;
     no table over Σ (the slots are the atoms the sweep reached). *)
  let gth := arr_of (map (fun x => match snd x with
                                   | Some v => Thunk.delay (fun _ => trans_at Σ tb lvl π 0 v)
                                   | None => Thunk.pure (Irel 0) end) ab) in
  let gcode g := Thunk.force (get_or gth g (Thunk.pure (Irel 0))) in
  let code := trans_at Σ tb lvl π 0 t in
  let ngi := gidx_of_nat ng in
  let fok := forallb (fun x => match snd x with Some v => fixok_at lvl Σ v | None => true end) ab in
  mklazyprog t Ls tb rd (lazy_mreadings Σ Ls rd) ng (lazy_flags body) body gcode
    (fun g => strip (gcode g)) code
    (lazy_checks (st_bad St || negb (forallb (inert Σ Γ lvl) ur)) ngi code fok) (lindex_of Ls) eq_refl ngi eq_refl.

(** ** 9. The sweep over per-atom declaration lists (E3b infrastructure)

    Every name lookup above is [tred_lookup]: linear in [Σ], one per
    case's inductive, per δ body, per declared type, per constructor
    count.  This section states the sweep and the program over
    per-atom lists [ev a] (and per-inductive lists [iv i]): each reads
    as [Σ] for every name ([LazyFrontIx.lk_eq]), so the program is the
    one over [Σ] alone ([LazyFrontIx.prog_of_sweep_ix_eq]).

    The intended lists are SHORT: [fe_env lookup ns Σ], the declarations
    of the names an atom's declaration (or context body) mentions, found
    by [lookup], in front of [Σ].  They read as [Σ] as soon as [lookup]
    finds what [tred_lookup Σ] finds ([LazyFrontIx.fe_env_lk]);
    [mk_lazy_prog_lk] is that builder ([LazyFrontIx.mk_lazy_prog_lk_eq]).
    A name not in front falls through to [Σ] (slower, same answer).  The
    codes ([trans_at]) read [Σ]: the slot suspensions are closures, the
    program must be the one [prog_of_sweep] builds.

    The extracted builder [mk_lazy_prog] takes [ev a = iv i = Σ]: no
    index is built per call (a per-call index trades every call's cost
    for the deep-lookup calls', WP-urp-e3b).  E3B (after the PR) has the
    checker carry an index and passes its find as [lookup]. *)

(** The names a term mentions (constants, inductives of inductive
    types, constructors, cases and projections). *)
Fixpoint kns_acc (t : T.term) (s : KernameSet.t) {struct t} : KernameSet.t :=
  match t with
  | T.tRel _ | T.tVar _ | T.tSort _ | T.tInt _ | T.tFloat _ | T.tString _ => s
  | T.tEvar _ args => fold_left (fun s a => kns_acc a s) args s
  | T.tCast t _ ty => kns_acc t (kns_acc ty s)
  | T.tProd _ A B | T.tLambda _ A B => kns_acc A (kns_acc B s)
  | T.tLetIn _ b A t => kns_acc b (kns_acc A (kns_acc t s))
  | T.tApp f args => kns_acc f (fold_left (fun s a => kns_acc a s) args s)
  | T.tConst c _ => KernameSet.add c s
  | T.tInd i _ | T.tConstruct i _ _ => KernameSet.add i.(inductive_mind) s
  | T.tCase ci p c brs =>
      let s := fold_left (fun s a => kns_acc a s) p.(T.pparams) s in
      let s := match p.(T.pinvert) with Some l => fold_left (fun s a => kns_acc a s) l s | None => s end in
      let s := fold_left (fun s br => kns_acc br.(T.bbody) s) brs s in
      KernameSet.add ci.(ci_ind).(inductive_mind) (kns_acc p.(T.preturn) (kns_acc c s))
  | T.tProj p c => KernameSet.add p.(proj_ind).(inductive_mind) (kns_acc c s)
  | T.tFix mfix _ | T.tCoFix mfix _ => fold_left (fun s d => kns_acc d.(B.dtype) (kns_acc d.(B.dbody) s)) mfix s
  | T.tArray _ l def ty => fold_left (fun s a => kns_acc a s) l (kns_acc def (kns_acc ty s))
  end.

(** The names a declaration mentions: a constant's type and body, an
    inductive block's declared terms ([ind_dterms]). *)
Definition decl_kns (d : E.global_decl) (s : KernameSet.t) : KernameSet.t :=
  match d with
  | E.ConstantDecl cb =>
      kns_acc cb.(E.cst_type) (match cb.(E.cst_body) with Some b => kns_acc b s | None => s end)
  | E.InductiveDecl md =>
      fold_left (fun s id => fold_left (fun s x => kns_acc (snd x) s) (ind_dterms md id) s) md.(E.ind_bodies) s
  end.

Definition latom_kn (a : latom) : option kername :=
  match a with AConst c _ => Some c | AInd i _ => Some i.(inductive_mind) | _ => None end.

(** The declarations of the names [ns], found by [lookup], in front of [Σ]. *)
Definition fe_env (lookup : kername -> option E.global_decl) (ns : list kername) (Σ : E.global_declarations) :
    E.global_declarations :=
  fold_right (fun kn acc => match lookup kn with Some d => (kn, d) :: acc | None => acc end) Σ ns.

(** The short list an atom is processed over: its name and the names its
    declaration mentions (a hypothesis: its body's). *)
Definition atom_env (lookup : kername -> option E.global_decl) (Σ : E.global_declarations) (Γ : E.context)
    (a : latom) : E.global_declarations :=
  fe_env lookup (match a with
                 | AHyp j => match nth_error Γ j with
                             | Some d => match d.(B.decl_body) with
                                         | Some b => KernameSet.elements (kns_acc b KernameSet.empty)
                                         | None => []
                                         end
                             | None => []
                             end
                 | _ => match latom_kn a with
                        | Some kn => match lookup kn with
                                     | Some d => kn :: KernameSet.elements (decl_kns d KernameSet.empty)
                                     | None => []
                                     end
                        | None => []
                        end
                 end) Σ.

(** The goal's short list. *)
Definition term_env (lookup : kername -> option E.global_decl) (Σ : E.global_declarations) (t : T.term) :
    E.global_declarations :=
  fe_env lookup (KernameSet.elements (kns_acc t KernameSet.empty)) Σ.

(** An inductive's short list: its declaration. *)
Definition ind_env (lookup : kername -> option E.global_decl) (Σ : E.global_declarations) (i : inductive) :
    E.global_declarations :=
  fe_env lookup [i.(inductive_mind)] Σ.

(** The sweep of §7 with each atom processed over its short list [ev a]
    ([LazyFrontIx.sweep_ix_eq]: it is [sweep Σ] when every [ev a] reads
    as [Σ]).  The walk is the same walk over [Σ]. *)
Section SweepIx.
Variable ev : latom -> E.global_declarations.
Variable Γ : E.context.
Variable lvl : nat.

Definition sproc_ix (s : sstate) (x : latom * option T.term) : sstate :=
  sproc (ev (fst x)) lvl s x.

Definition sround_ix (P : latom -> bool) (k : ident) (s : sstate) : option sstate :=
  let '(g, nb) := bres P (am_bucket (ss_map s) k) in
  match g with
  | [] => None
  | _ =>
      let ab := map (fun a => (a, atom_body (ev a) Γ a)) g in
      Some (fold_left sproc_ix ab
              (mksstate (am_put (ss_map s) k nb) (ss_pend s) (ss_npend s - #|g|) (ss_low s) (ab ++ ss_out s) (ss_st s)))
  end.

Definition sround2_ix (kn : kername) (s : sstate) : sstate :=
  match sround_ix (gnamed kn) (snd kn) s with
  | None => s
  | Some s1 => match sround_ix (gnamed kn) (snd kn) s1 with None => s1 | Some s2 => s2 end
  end.

Fixpoint shyps_ix (j : nat) (Γr : E.context) (s : sstate) : sstate :=
  match Γr with
  | [] => s
  | _ :: Γr' =>
      shyps_ix (S j) Γr' (match sround_ix (eqb_latom (AHyp j)) (snd (akey (AHyp j))) s with Some s' => s' | None => s end)
  end.

Fixpoint sdecls_ix (Σr : E.global_declarations) (s : sstate) : sstate :=
  match ss_npend s with
  | 0 => s
  | S _ =>
      match Σr with
      | [] => s
      | (kn, _) :: Σr' => sdecls_ix Σr' (sround2_ix kn s)
      end
  end.

End SweepIx.

(** The machine's readings over the inductives' short lists. *)
Definition lazy_mreadings_ix (iv : inductive -> E.global_declarations) (Ls : lists) (rd : readings) : mreadings :=
  let mi := arr_of (concat (map (fun x => sshapes (match fst x with AInd i _ => iv i | _ => [] end) (fst x) (snd x))
                                (combine (l_atoms Ls) (l_nctors Ls))) ++
                    map (fun x => ctor_shape (iv (fst (fst x))) x) (skipn (nstruct Ls) (l_ctors Ls))) in
  mkmreadings rd (fun r => get_or mi r (0, 0)).

(** [prog_of_sweep] with the δ bodies' fixpoint checks, the leftovers'
    inertness and the machine's readings read over the short lists; the
    codes are [trans_at Σ]'s, as there ([LazyFrontIx.prog_of_sweep_ix_eq]). *)
Definition prog_of_sweep_ix (ev : latom -> E.global_declarations) (iv : inductive -> E.global_declarations)
    (s : sstate) (Σ : E.global_declarations) (Γ : E.context) (π : policy) (t : T.term) : lazy_prog :=
  let lvl := front_level Σ in
  let ur := sunres s in
  let ab := map (fun a => (a, None)) (ur ++ ss_low s) ++ ss_out s in
  let atoms := map fst ab in
  let ncs := map (ccount_at (ss_map s)) atoms in
  let St := ss_st s in
  let Ls := mklists atoms ncs (concat (map (fun x => sctors (fst x) (snd x)) (combine atoms ncs)) ++ fst (st_ctors St))
              (fst (st_inds St)) (fst (st_insts St)) (fst (st_projs St)) in
  let tb := lazy_tables Ls in
  let rd := lazy_readings Ls tb in
  let ng := length ab in
  let bodies := arr_of (map snd ab) in
  let body g := get_or bodies g None in
  let gth := arr_of (map (fun x => match snd x with
                                   | Some v => Thunk.delay (fun _ => trans_at Σ tb lvl π 0 v)
                                   | None => Thunk.pure (Irel 0) end) ab) in
  let gcode g := Thunk.force (get_or gth g (Thunk.pure (Irel 0))) in
  let code := trans_at Σ tb lvl π 0 t in
  let ngi := gidx_of_nat ng in
  let fok := forallb (fun x => match snd x with Some v => fixok_at lvl (ev (fst x)) v | None => true end) ab in
  mklazyprog t Ls tb rd (lazy_mreadings_ix iv Ls rd) ng (lazy_flags body) body gcode
    (fun g => strip (gcode g)) code
    (lazy_checks (st_bad St || negb (forallb (fun a => inert (ev a) Γ lvl a) ur)) ngi code fok) (lindex_of Ls) eq_refl ngi eq_refl.

(** The builder over the lists [Σt] (the goal's), [ev] and [iv]
    ([LazyFrontIx.mk_lazy_prog_at_eq]: the program over [Σ] alone when
    each reads as [Σ]). *)
Definition mk_lazy_prog_at (Σt : E.global_declarations) (ev : latom -> E.global_declarations)
    (iv : inductive -> E.global_declarations) (Σ : E.global_declarations) (Γ : E.context) (π : policy)
    (t : T.term) : lazy_prog :=
  let lvl := front_level Σ in
  let s0 := sroot Σt (leaves_acc lvl Σt 0 t []) in
  prog_of_sweep_ix ev iv (sdecls_ix ev Γ lvl Σ (shyps_ix ev Γ lvl 0 Γ s0)) Σ Γ π t.

(** The builder over the short lists of [lookup] (E3B: the find of the
    index the checker carries; [LazyFrontIx.mk_lazy_prog_lk_eq]).  Not
    extracted. *)
Definition mk_lazy_prog_lk (lookup : kername -> option E.global_decl) (Σ : E.global_declarations)
    (Γ : E.context) (π : policy) (t : T.term) : lazy_prog :=
  mk_lazy_prog_at (term_env lookup Σ t) (atom_env lookup Σ Γ) (ind_env lookup Σ) Σ Γ π t.

(** The builder: every list is [Σ] (today's linear [tred_lookup]; the
    program over [Σ], [LazyFrontIx.mk_lazy_prog_ix]). *)
Definition mk_lazy_prog (Σ : E.global_declarations) (Γ : E.context) (π : policy) (t : T.term) : lazy_prog :=
  mk_lazy_prog_at Σ (fun _ => Σ) (fun _ => Σ) Σ Γ π t.

(** The front end: [None] means declined (an untyped shape, or an
    ill-formed environment).  The [nat] is not read (E1: the sweep is a
    structural walk; it was the search's step bound). *)
Definition lazy_front (n : nat) (Σ : E.global_declarations) (Γ : E.context) (t : T.term) : option lazy_prog :=
  let P := mk_lazy_prog Σ Γ lazy_policy t in
  if lp_ok P then Some P else None.
