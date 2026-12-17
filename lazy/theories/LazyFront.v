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
      instance, and three atoms of the front end's own encodings:
      [ACofix] (the head of an inert cofixpoint, carrying what the
      readback needs), [AHole] (the domain of the cofix encoding's
      binders).  Only [AHyp] (let-bound) and [AConst] (with a body) have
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
    - **Cofixpoints** (Q2: inert): [tCoFix mfix i] is the atom
      [ACofix meta i] (δ off) applied to, per component, its type and its
      body under [#|mfix|] binders with domain [AHole]; never a
      constructor, never a fixpoint, never a δ redex, so no IL rule
      fires on its spine.  The cofix-under-projection step is the
      driver wrapper's (WP-B2).
    - **Casts** are stripped; **[tVar], [tEvar], primitives, arrays**
      are declined (the leaf [Lbad], then [lazy_front = None]): they are
      untyped in Rocq4All ([PCUICTyping.v:270-312]).
    - **Applications**: [tApp f args] is the left fold of the binary
      [Iapp]; an argument (and a let's definition) is delayed by the
      policy ([lazy_policy], il2's [TransTables.lazy_policy]).
    - **The δ closure** ([closure]): a depth-first search from the goal's
      atoms through the δ bodies, numbering atoms in post-order, so that
      on a well-founded environment a δ body mentions only smaller atoms
      ([tlink] builds slot [g] over the prefix [< g]); the order is
      CHECKED ([glob_below_b], il2's C35), not assumed.  The search runs
      under a step bound driven by the fuel ([closure_iter]: one chunk of
      [closure_bound] steps per [S], halving recursion with an early exit); running out is declined, never a semantics.
    - **Tables, readings, flags** (il2's [lazy_tables], [lazy_readings],
      [lazy_mreadings]): β, ζ, ι, fix on; δ exactly on the atoms with a
      body; every projection entry on.
    - **The checks** ([lazy_checks]): no declined leaf, the closure
      complete, every code [iscoped], the δ order.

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
| AInd   (i : inductive) (u : Instance.t)
| ACofix (meta : list (aname * nat)) (idx : nat)
  (** an inert cofixpoint's head: per component its name and [rarg] *)
| AHole.                                    (** the cofix encoding's binder domain *)

Definition eqb_relevance (r r' : relevance) : bool :=
  match r, r' with Relevant, Relevant | Irrelevant, Irrelevant => true | _, _ => false end.

Definition eqb_name (n n' : name) : bool :=
  match n, n' with nAnon, nAnon => true | nNamed i, nNamed i' => eqb i i' | _, _ => false end.

Definition eqb_aname (a a' : aname) : bool :=
  eqb_name a.(binder_name) a'.(binder_name) && eqb_relevance a.(binder_relevance) a'.(binder_relevance).

Fixpoint eqb_meta (m m' : list (aname * nat)) : bool :=
  match m, m' with
  | [], [] => true
  | (na, r) :: m, (na', r') :: m' => eqb_aname na na' && Nat.eqb r r' && eqb_meta m m'
  | _, _ => false
  end.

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
  | ACofix m i, ACofix m' i' => Nat.eqb i i' && eqb_meta m m'
  | AHole, AHole => true
  | _, _ => false
  end.

(** The keys of the front end's maps ([LazyIndex]): a hint, never an
    identity (a collision only lengthens a bucket). *)
Definition akey (a : latom) : kername :=
  match a with
  | AHyp j => (MPfile ["#hyp"%bs], string_of_nat j)
  | AConst c _ => c
  | AInd i _ => inductive_mind i
  | ACofix _ i => (MPfile ["#cofix"%bs], string_of_nat i)
  | ASort _ | AHole => (MPfile [], ""%bs)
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

(** The metadata of an inert cofixpoint. *)
Definition cofix_meta (mfix : B.mfixpoint T.term) : list (aname * nat) :=
  map (fun df => (df.(B.dname), df.(B.rarg))) mfix.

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
  | T.tVar _ | T.tEvar _ _ | T.tInt _ | T.tFloat _ | T.tString _ | T.tArray _ _ _ _ => [Lbad]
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
  | T.tCoFix mfix i =>
      Latom (ACofix (cofix_meta mfix) i) :: Latom AHole ::
      map (fun j => Latom (ACofix (cofix_meta mfix) j)) (seq 0 #|mfix|) ++
      concat (map (fun df => lv d df.(B.dtype) ++ lv (#|mfix| + d) df.(B.dbody)) mfix)
  end.

(** [leaves_at] with an accumulator (B2's bottleneck 2, WP-V7 fix 1):
    the same list in the same order, [leaves_acc lvl Σ d t acc =
    leaves_at lvl Σ d t ++ acc] ([LazyFrontFacts.leaves_acc_app]), in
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
  | T.tVar _ | T.tEvar _ _ | T.tInt _ | T.tFloat _ | T.tString _ | T.tArray _ _ _ _ => Lbad :: acc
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
  | T.tCoFix mfix i =>
      let n := #|mfix| in
      Latom (ACofix (cofix_meta mfix) i) :: Latom AHole ::
      map (fun j => Latom (ACofix (cofix_meta mfix) j)) (seq 0 n) ++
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
    whether a declined leaf was met. *)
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

(** [fold_left st_leaf] with a one-entry memo per kind (WP-KP item 1b):
    a constructor (an inductive) equal to the last one met is skipped,
    since [st_leaf] of a member is the identity ([ladd]); the memo test
    replaces the set's lookup.  Equal to [fold_left st_leaf]
    ([LazyFrontFacts.st_fold_eq]).  The leaves of a term meet the same
    constructor and inductive in runs (numerals, lists, vectors). *)
Definition memo_hit {A} (eqa : A -> A -> bool) (m : option A) (x : A) : bool :=
  match m with Some y => eqa y x | None => false end.

Fixpoint st_leaves (mc : option (inductive * nat * Instance.t)) (mi : option (inductive * bool))
    (ls : list leaf) (S : lstate) : lstate :=
  match ls with
  | [] => S
  | Lctor i k u :: ls' =>
      if memo_hit eq_ctor mc (i, k, u) then st_leaves mc mi ls' S
      else st_leaves (Some (i, k, u)) mi ls' (st_leaf S (Lctor i k u))
  | Lind i b :: ls' =>
      if memo_hit eq_ind mi (i, b) then st_leaves mc mi ls' S
      else st_leaves mc (Some (i, b)) ls' (st_leaf S (Lind i b))
  | l :: ls' => st_leaves mc mi ls' (st_leaf S l)
  end.

Definition st_fold (ls : list leaf) (S : lstate) : lstate := st_leaves None None ls S.

Definition leaf_atoms (ls : list leaf) : list latom :=
  flat_map (fun l => match l with Latom a => [a] | _ => [] end) ls.

(** The lists the tables are built from: the atoms in the closure's
    order, the other leaves in order of first occurrence. *)
Record lists : Type := mklists {
  l_atoms : list latom;
  l_ctors : list (inductive * nat * Instance.t);
  l_inds  : list (inductive * bool);
  l_insts : list (Instance.t * option nat);
  l_projs : list projection
}.

(** The indexes of the lists (WP-KP item 1c): the membership tests of
    [inject] ([VGInject.memb_at]) read them, where they scanned the lists. *)
Record lindex : Type := mklindex {
  ix_atoms : index latom;
  ix_ctors : index (inductive * nat * Instance.t);
  ix_inds  : index (inductive * bool);
  ix_insts : index (Instance.t * option nat);
  ix_projs : index projection
}.

Definition lindex_of (Ls : lists) : lindex :=
  mklindex (idx_of akey (l_atoms Ls)) (idx_of ckey (l_ctors Ls)) (idx_of ikey (l_inds Ls))
           (idx_of ukey (l_insts Ls)) (idx_of pkey (l_projs Ls)).

(** Membership through an index: [true] iff [idx_find] finds [x]. *)
Definition ix_has {A} (key : A -> kername) (eqa : A -> A -> bool) (m : index A) (x : A) : bool :=
  match idx_find key eqa m x with Some _ => true | None => false end.

Definition find_or {A} (key : A -> kername) (eqa : A -> A -> bool) (m : index A) (x : A) (d : gidx) : gidx :=
  match idx_find key eqa m x with Some i => i | None => d end.

Definition get_or {A} (a : arr A) (n : gidx) (d : A) : A :=
  match arr_get a n with Some x => x | None => d end.

(** An atom off the table is sent to [gidx_of_nat (length l_atoms)] (then
    [iscoped] fails); the other kinds to [gidx_first], as il2's
    [lazy_tables] (to [0]).  The only [nat] to [gidx] conversion of the
    tables: once per load. *)
Definition lazy_tables (Ls : lists) : tables :=
  let n := gidx_of_nat (length (l_atoms Ls)) in
  let ia := idx_of akey (l_atoms Ls) in let aa := arr_of (l_atoms Ls) in
  let ic := idx_of ckey (l_ctors Ls) in let ac := arr_of (l_ctors Ls) in
  let ii := idx_of ikey (l_inds Ls) in let ai := arr_of (l_inds Ls) in
  let iu := idx_of ukey (l_insts Ls) in let au := arr_of (l_insts Ls) in
  let ip := idx_of pkey (l_projs Ls) in let ap := arr_of (l_projs Ls) in
  mktables (fun a => find_or akey eqb_latom ia a n)
           (fun i k u => find_or ckey eq_ctor ic (i, k, u) gidx_first)
           (fun i b => find_or ikey eq_ind ii (i, b) gidx_first)
           (fun u o => find_or ukey eq_inst iu (u, o) gidx_first)
           (fun p => find_or pkey eq_proj ip p gidx_first)
           (fun g => get_or aa g AHole)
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

Definition lazy_mreadings (Σ : E.global_declarations) (Ls : lists) (rd : readings) : mreadings :=
  let mi := arr_of (map (ctor_shape Σ) (l_ctors Ls)) in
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

(** The cofix encoding's binders: [k] λs with domain [AHole]. *)
Fixpoint hole_lams (k : nat) (na : aname) (hole : il) (b : il) : il :=
  match k with 0 => b | S k => Ilam na hole (hole_lams k na hole b) end.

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
    | [tCoFix mfix i]       | [mkIApps (Iatom (ACofix meta i))] of (type, [#|mfix|] λs  |
    |                       | over [AHole], body) per component                         |
    | [tVar], [tEvar], [tInt], [tFloat], [tString], [tArray] | declined ([Lbad]; [Iatom gidx_first]) |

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
  | T.tVar _ | T.tEvar _ _ | T.tInt _ | T.tFloat _ | T.tString _ | T.tArray _ _ _ _ => Iatom gidx_first  (** declined *)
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
  | T.tCoFix mfix i =>
      mkIApps (Iatom (tb_atom tb (ACofix (cofix_meta mfix) i)))
        (concat (map (fun df => [delay π df.(B.dtype) (tr d df.(B.dtype));
                                 hole_lams #|mfix| df.(B.dname) (Iatom (tb_atom tb AHole))
                                   (tr (#|mfix| + d) df.(B.dbody))]) mfix))
  end.

End Trans.

(** ** 7. δ bodies and the closure *)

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

(** A frame of the depth-first search: the atom being expanded (with its
    body; [None] for the root, the goal) and its children not yet
    visited. *)
Record cstate : Type := mkcstate {
  cs_seen  : aset latom;
  cs_out   : list (latom * option T.term);       (** emitted, last first *)
  cs_stack : list (option (latom * option T.term) * list latom);
  cs_st    : lstate
}.

Definition cs_done (s : cstate) : bool := match cs_stack s with [] => true | _ => false end.

Section Closure.
Variable Σ : E.global_declarations.
Variable Γ : E.context.
Variable lvl : nat.

(** The leaves of an atom's δ body (none without one), by the linear
    walk. *)
Definition body_leaves (b : option T.term) : list leaf :=
  match b with Some v => leaves_acc lvl Σ 0 v [] | None => [] end.

(** The leaves of an atom: its δ body's, then its declared types'. *)
Definition atom_leaves (c : latom) (b : option T.term) : list leaf :=
  let tl := atom_type_leaves (fun d t => leaves_acc lvl Σ d t []) Σ c in
  match b with Some v => leaves_acc lvl Σ 0 v tl | None => tl end.

Definition closure_step (s : cstate) : cstate :=
  match cs_stack s with
  | [] => s
  | (fr, []) :: rest =>
      mkcstate (cs_seen s) (match fr with Some ab => ab :: cs_out s | None => cs_out s end) rest (cs_st s)
  | (fr, c :: cs) :: rest =>
      if aset_mem akey eqb_latom c (cs_seen s) then mkcstate (cs_seen s) (cs_out s) ((fr, cs) :: rest) (cs_st s)
      else
        let b := atom_body Σ Γ c in
        let ls := atom_leaves c b in
        mkcstate (aset_add akey c (cs_seen s)) (cs_out s)
                 ((Some (c, b), atom_kids Σ c ls) :: (fr, cs) :: rest)
                 (st_fold ls (cs_st s))
  end.

End Closure.

(** [p] steps at most, by halving, stopping as soon as [done] holds. *)
Fixpoint iter_until {A} (done : A -> bool) (f : A -> A) (p : positive) (s : A) : A :=
  match p with
  | xH => f s
  | xO q => let s' := iter_until done f q s in if done s' then s' else iter_until done f q s'
  | xI q =>
      let s0 := f s in
      if done s0 then s0 else
      let s' := iter_until done f q s0 in if done s' then s' else iter_until done f q s'
  end.

(** The step bound of the search: a bound, never a semantics (running
    out is declined).  [reduce]'s fuel [n] gives [n + 1] chunks of
    [closure_bound] = 2^30 steps (WP-D2 run 2; WP-V7 step 1b): monotone
    and unbounded in the fuel, so totality (L3, existential in the fuel)
    needs no size premise, and fuel monotonicity (L2) holds since a
    finished search gives the same state at every larger bound.  The
    fuel is consumed by MATCHING only, one chunk per [S] ([closure_iter]):
    no arithmetic on it, so the checker's cyclic fuel ([let rec f = S f])
    drives the search as any finite one (until WP-V7 the bound was
    [2^30 * (n + 1)] computed as a [positive] from the fuel, which walks
    it). *)
Definition closure_bound : positive := 1073741824.

Fixpoint closure_iter {A} (done : A -> bool) (f : A -> A) (n : nat) (s : A) : A :=
  let s' := iter_until done f closure_bound s in
  if done s' then s' else
  match n with 0 => s' | S n' => closure_iter done f n' s' end.

Definition closure (n : nat) (Σ : E.global_declarations) (Γ : E.context) (lvl : nat) (t : T.term) : cstate :=
  let ls := leaves_acc lvl Σ 0 t [] in
  let s0 := mkcstate aset_empty [] [(None, leaf_kids ls)] (st_fold ls st_empty) in
  if cs_done s0 then s0 else closure_iter cs_done (closure_step Σ Γ lvl) n s0.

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

Definition lazy_flags (body : gidx -> option T.term) : flags :=
  mkflags true true true true (fun g => match body g with Some _ => true | None => false end) (fun _ => true).

(** The decidable checks the WP-D theorems need: no declined leaf, the
    closure ran to the end, every code is scoped against the table
    ([iscoped]: closed, fixpoint indices in range, atoms below [ng]), and
    a δ body's code mentions only older atoms (il2's [glob_below_b],
    decided on the code: [strip] keeps the atoms). *)
Definition lazy_checks (bad done : bool) (ng : gidx) (code : il) (gcodes : list (option il)) : bool :=
  negb bad && done && iscoped ng 0 code &&
  (fix go (g : gidx) (l : list (option il)) : bool :=
     match l with
     | [] => true
     | None :: l' => go (gidx_succ g) l'
     | Some c :: l' => iscoped ng 0 c && forallb (fun g' => gidx_ltb g' g) (atoms_of c) && go (gidx_succ g) l'
     end) gidx_first gcodes.

(** The level bound of the branch let-bodies' nesting ([leaves_at]). *)
Definition front_level (Σ : E.global_declarations) : nat := S #|Σ|.

Definition mk_lazy_prog (n : nat) (Σ : E.global_declarations) (Γ : E.context) (π : policy) (t : T.term) : lazy_prog :=
  let lvl := front_level Σ in
  let C := closure n Σ Γ lvl t in
  let ab := List.rev (cs_out C) in
  let S := cs_st C in
  let Ls := mklists (map fst ab) (fst (st_ctors S)) (fst (st_inds S)) (fst (st_insts S)) (fst (st_projs S)) in
  let tb := lazy_tables Ls in
  let rd := lazy_readings Ls tb in
  let ng := length ab in
  let bodies := arr_of (map snd ab) in
  let body g := get_or bodies g None in
  let gcl := map (fun x => option_map (trans_at Σ tb lvl π 0) (snd x)) ab in
  let gcodes := arr_of (map (fun o => match o with Some c => c | None => Irel 0 end) gcl) in
  let gcode g := get_or gcodes g (Irel 0) in
  let code := trans_at Σ tb lvl π 0 t in
  let ngi := gidx_of_nat ng in
  mklazyprog t Ls tb rd (lazy_mreadings Σ Ls rd) ng (lazy_flags body) body gcode
    (fun g => strip (gcode g)) code
    (lazy_checks (st_bad S) (cs_done C) ngi code gcl) (lindex_of Ls) eq_refl ngi eq_refl.

(** The front end: [None] means declined (an untyped shape, an
    ill-formed environment, or the closure bound). *)
Definition lazy_front (n : nat) (Σ : E.global_declarations) (Γ : E.context) (t : T.term) : option lazy_prog :=
  let P := mk_lazy_prog n Σ Γ lazy_policy t in
  if lp_ok P then Some P else None.
