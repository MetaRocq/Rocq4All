(* Distributed under the terms of the MIT license. *)
(** * ValueEngine.v — the value-level engine's operations (WP-V1, definitions only)

    PROTOTYPE (WP-V1, the speed milestone M1'): definitions only, no
    proofs, no [Module] ascription (the proof WPs V2/V3 add [LazyValueM <:
    VALUE_ENGINE]).  The operations of [ValueSpec.VALUE_ENGINE]
    (VALUE_PLAN.md §2.2) on il2's tree values ([ILLazyMachine.tvalue]),
    each one an existing machine entry point at one of two flag values:

    | spec        | here                                   | kernel (cClosure/conversion) |
    |-------------|----------------------------------------|------------------------------|
    | [load]      | [vload] (goal LIST, δ+type closure)     | [create_tab], [inject]       |
    | [inject]    | [vinject] ([trans_at] + leaf check)     | [mk_clos]                    |
    | [fresh]     | [vfresh] ([Taccu (TAid (ng + k)) []])   | [FRel 1] + [el_lift]         |
    | [whnf]      | [vwhnf] (force; δ: [unfold1] loop)      | [whd_stack]                  |
    | [apply]     | [vapply] ([ILLazyMachine.apply])        | [get_args], [usubs_lift]     |
    | [unfold1]   | [vunfold1] (probe P2, memoised slots)   | [unfold_ref_with_args]       |
    | [view]      | [vview] (probe P1's [vspine])           | the [(fterm, stack)] pair    |
    | [plug]      | [vplug] (frames re-run)                 | [zip] + [knr]                |
    | [decode]    | [vdecode] (spec only, never run)        | [term_of_process]            |

    The δ discipline (plan §2.4).  A program is loaded in one of two
    MODES, fixed for all its values (a thunk forces at the flags of its
    creation, so mixing them would need a re-run per thunk):
    - LAZY (the kernel's: [vp_eager = false]): every value is computed at
      δ OFF ([nodelta] of the front end's flags: every constant and
      let-bound hypothesis is an accumulator, the kernel's [betaiotazeta]
      [whd_stack]); [vunfold1] performs ONE δ step at the blocking atom at
      the bottom of the spine, by applying that atom's memoised δ-off SLOT
      ([vp_slots], il2's [G_δ], the kernel's [Table]) to its arguments and
      re-running the frames above it; [vwhnf true] iterates it (the
      kernel's "full weak-head reduction" against a rigid term).
    - EAGER ([vp_eager = true]): every value is computed at δ ON (the
      front end's flags, the global slots linked by [tlink]); no value is
      ever δ-blocked, [vunfold1] always declines.  The δ-eager variant of
      the plan's knob: δ is the machine's, never the driver's.

    Hypotheses and binders are LEVELS (de Bruijn levels, bottom of [Γ] =
    0).  Hypothesis [j] of [Γ] stays the front end's atom [AHyp j] (level
    [#|Γ| - 1 - j]; a let-bound one keeps its δ body, the kernel's
    [RelKey]); a binder entered by the driver at depth [d >= #|Γ|] is the
    atom [ng + (d - #|Γ|)], above every table entry (no code mentions it,
    it has no body, [f_delta] is false there).  Deviation from plan §2.1
    (hypotheses renumbered to level atoms): not needed for execution, the
    view maps [AHyp j] to its level; V2 decides the proof-side encoding.

    The environment is translated once per problem ([vload]) and the δ
    closure is extended by the TYPES of what it reaches (constants'
    declared types, inductives' arities, constructors' types and
    contexts, projections' types: [atom_type_terms]), so that [vinject]
    (the driver's type reading) finds its leaves in the tables.  A term
    whose leaves are not all in the tables is declined by [vinject]
    ([None] = undecided upstream), never mistranslated.

    B2's bottleneck 2 (the quadratic [leaves_at]) is gone: [leaves_acc] is
    [leaves_at] with an accumulator (same list, same order:
    [leaves_at lvl Σ d t = leaves_acc lvl Σ d t []], V3's lemma). *)

From Stdlib Require Import List Arith PArith Bool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames EnvMap.
From MetaRocq.Template Require Import Ast AstUtils TemplateBasicAst.
From IL2 Require Import IL ILRed ILMachine Thunk ILLazyMachine.
From MetaRocq.Lazy Require Import LazyIndex LazyFront LazyReadback.
Import ListNotations.

Module T := Ast.
Module E := Ast.Env.
Module B := TemplateBasicAst.

Open Scope bool_scope.

Local Notation "'let*' x ':=' a 'in' b" :=
  (match a with Some x => b | None => None end) (at level 10, x pattern, a at level 100, b at level 200).

(** ** 1. [leaves_at] with an accumulator (B2 bottleneck 2) *)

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
      (fix go (l : B.mfixpoint T.term) : list leaf :=
         match l with
         | [] => acc
         | df :: l' => lv d df.(B.dtype) (lv (n + d) df.(B.dbody) (go l'))
         end) mfix
  end.

(** ** 2. The δ closure, extended by the declared types

    Il2's/B1's depth-first post-order search ([LazyFront.closure_step]),
    with one change: an atom's children are the leaves of its δ body AND
    of its declared types ([atom_type_terms]); a constructor, a case or a
    projection leaf adds its inductive as an atom ([extra_inds]), whose
    types then bring the constructors' types and contexts.  On a
    well-founded environment a type mentions only older declarations, so
    the post-order still puts every δ body after the atoms it mentions
    (the order is CHECKED by [vchecks], as B1's). *)

(** Declaration contexts are read at a depth above their binders: their
    own variables give no leaf. *)
Definition ctx_depth : nat := 64.

Definition decl_terms (ctx : E.context) : list T.term :=
  flat_map (fun d => match d.(B.decl_body) with Some b => [b; d.(B.decl_type)] | None => [d.(B.decl_type)] end) ctx.

Definition ind_type_terms (md : E.mutual_inductive_body) (i : inductive) (u : Instance.t)
    (id : E.one_inductive_body) : list T.term :=
  mapi (fun k _ => T.tInd (mkInd i.(inductive_mind) k) u) md.(E.ind_bodies) ++
  subst_instance u id.(E.ind_type) ::
  decl_terms (B.map_context (subst_instance u) md.(E.ind_params)) ++
  decl_terms (B.map_context (subst_instance u) id.(E.ind_indices)) ++
  concat (mapi (fun k cd =>
     T.tConstruct i k u :: subst_instance u cd.(E.cstr_type) ::
     decl_terms (B.map_context (subst_instance u) cd.(E.cstr_args)) ++
     map (subst_instance u) cd.(E.cstr_indices)) id.(E.ind_ctors)) ++
  map (fun pd => subst_instance u pd.(E.proj_type)) id.(E.ind_projs).

Definition atom_type_terms (Σ : E.global_declarations) (a : latom) : list T.term :=
  match a with
  | AConst c u =>
      match lz_lookup Σ c with
      | Some (E.ConstantDecl cb) => [subst_instance u cb.(E.cst_type)]
      | _ => []
      end
  | AInd i u =>
      match lz_lookup Σ i.(inductive_mind) with
      | Some (E.InductiveDecl md) =>
          match nth_error md.(E.ind_bodies) i.(inductive_ind) with
          | Some id => ind_type_terms md i u id
          | None => []
          end
      | _ => []
      end
  | _ => []
  end.

(** The inductive of a constructor, of a case (its instance is the next
    leaf, [Linst]) and of a projection (monomorphic instance). *)
Fixpoint extra_inds (ls : list leaf) : list latom :=
  match ls with
  | [] => []
  | Lctor i _ u :: ls' => AInd i u :: extra_inds ls'
  | Lind i _ :: Linst u _ :: ls' => AInd i u :: extra_inds ls'
  | Lproj p :: ls' => AInd p.(proj_ind) [] :: extra_inds ls'
  | _ :: ls' => extra_inds ls'
  end.

Definition child_atoms (ls : list leaf) : list latom := leaf_atoms ls ++ extra_inds ls.

Section VClosure.
Variable Σ : E.global_declarations.
Variable Γ : E.context.
Variable lvl : nat.

Definition atom_children (c : latom) : option T.term * list leaf :=
  let b := atom_body Σ Γ c in
  let ls0 := fold_right (fun t acc => leaves_acc lvl Σ ctx_depth t acc) [] (atom_type_terms Σ c) in
  let ls := match b with Some v => leaves_acc lvl Σ 0 v ls0 | None => ls0 end in
  (b, ls).

Definition vclosure_step (s : cstate) : cstate :=
  match cs_stack s with
  | [] => s
  | (fr, []) :: rest =>
      mkcstate (cs_seen s) (match fr with Some ab => ab :: cs_out s | None => cs_out s end) rest (cs_st s)
  | (fr, c :: cs) :: rest =>
      if aset_mem akey eqb_latom c (cs_seen s) then mkcstate (cs_seen s) (cs_out s) ((fr, cs) :: rest) (cs_st s)
      else
        let '(b, ls) := atom_children c in
        mkcstate (aset_add akey c (cs_seen s)) (cs_out s)
                 ((Some (c, b), child_atoms ls) :: (fr, cs) :: rest)
                 (fold_left st_leaf ls (cs_st s))
  end.
End VClosure.

(** The closure from all the goals' leaves at once. *)
Definition vclosure (p : positive) (Σ : E.global_declarations) (Γ : E.context) (lvl : nat)
    (goals : list T.term) : cstate :=
  let ls := fold_right (fun t acc => leaves_acc lvl Σ 0 t acc) [] goals in
  let s0 := mkcstate EnvMap.empty [] [(None, child_atoms ls)] (fold_left st_leaf ls st_empty) in
  if cs_done s0 then s0 else iter_until cs_done (vclosure_step Σ Γ lvl) p s0.

(** ** 3. The loaded program *)

Record vprog : Type := mkvprog {
  vp_Σ     : E.global_declarations;
  vp_lvl   : nat;
  vp_tb    : tables;
  vp_mr    : mreadings;
  vp_ng    : nat;                     (** table size = the first binder atom *)
  vp_nhyp  : nat;                     (** [#|Γ|] *)
  vp_body  : nat -> option T.term;    (** the δ body of an atom *)
  vp_gcode : nat -> il;
  vp_eager : bool;                    (** the mode (see the header) *)
  vp_F     : flags;                   (** the evaluation flags of the mode *)
  vp_G     : gtab;                    (** the global table at [vp_F] *)
  vp_slots : gtab;                    (** lazy mode: the memoised δ-off slots *)
  vp_atype : arr (Thunk.thunk (option tvalue));
    (** per atom: its declared type, injected once (memoised) *)
  vp_ctype : arr (Thunk.thunk (option tvalue));
    (** per constructor entry: its type *)
  vp_aind  : arr (Thunk.thunk (option (E.mutual_inductive_body * E.one_inductive_body)));
    (** per inductive atom: its declaration *)
  vp_cdecl : arr (Thunk.thunk (option (E.mutual_inductive_body * E.constructor_body)));
    (** per constructor entry: its declaration *)
  vp_Fon   : flags;                   (** δ on: the kernel's [all] flags *)
  vp_Gon   : gtab                     (** lazy mode: the global table at δ on (its slots
                                          are the δ-on values, the kernel's full [whd_stack]) *)
}.

Definition nodelta (F : flags) : flags :=
  mkflags (f_beta F) (f_zeta F) (f_iota F) (f_fix F) (fun _ => false) (f_proj F).

Definition has_body (P : vprog) (g : nat) : bool :=
  match vp_body P g with Some _ => true | None => false end.

(** The δ-off slot of each atom with a body: a suspension of its δ-off
    weak-head value (memoised once extracted, [Lazy.t]). *)
Definition mk_slots (F : flags) (mr : mreadings) (fuel : nat) (G : gtab) (gcode : nat -> il)
    (body : nat -> option T.term) (ng : nat) : gtab :=
  fold_left (fun S g =>
    match body g with
    | Some _ => gset S g (Tthunk (Some g, gcode g, []) (Thunk.delay (fun _ => whnf F mr fuel G (gcode g) [])))
    | None => S
    end) (seq 0 ng) PLeaf.

Definition vchecks (bad done : bool) (ng : nat) (codes : list il) (gcodes : list (option il)) : bool :=
  negb bad && done && forallb (iscoped ng 0) codes &&
  (fix go (g : nat) (l : list (option il)) : bool :=
     match l with
     | [] => true
     | None :: l' => go (S g) l'
     | Some c :: l' => iscoped ng 0 c && forallb (fun g' => Nat.ltb g' g) (atoms_of c) && go (S g) l'
     end) 0 gcodes.

(** ** 4. [inject], [fresh], [apply], [whnf], [unfold1] *)

(** Is a leaf an entry of the tables (exactly, not by the tables'
    defaults)?  Hypothesis atoms are not: an injected term is closed but
    for its environment. *)
Definition leaf_in (P : vprog) (l : leaf) : bool :=
  let tb := vp_tb P in
  match l with
  | Latom (AHyp _) => false
  | Latom a => Nat.ltb (tb_atom tb a) (vp_ng P)
  | Lctor i k u => eq_ctor (tb_ctor_of tb (tb_ctor tb i k u)) (i, k, u)
  | Lind i b => eq_ind (tb_ind_of tb (tb_ind tb i b)) (i, b)
  | Linst u o => eq_inst (tb_inst_of tb (tb_inst tb u o)) (u, o)
  | Lproj p => eq_proj (tb_proj_of tb (tb_proj tb p)) p
  | Lbad => false
  end.

(** [mk_clos]: a term of the environment closed by [env] (its [#|env|]
    free indices, [env]'s head is [tRel 0]), as a suspension. *)
Definition vinject (P : vprog) (n : nat) (env : list tvalue) (t : T.term) : option tvalue :=
  let d := #|env| in
  if forallb (leaf_in P) (leaves_acc (vp_lvl P) (vp_Σ P) d t []) then
    Some (mkthunk (vp_F P) (vp_mr P) n (vp_G P) (trans_at (vp_Σ P) (vp_tb P) (vp_lvl P) lazy_policy d t) env)
  else None.

(** The value of level [l]: a hypothesis's atom (its global slot, as the
    goals' code reads it) or a binder's fresh atom. *)
Definition level_value (P : vprog) (l : nat) : tvalue :=
  if Nat.ltb l (vp_nhyp P) then
    let g := tb_atom (vp_tb P) (AHyp (vp_nhyp P - 1 - l)) in
    if Nat.ltb g (vp_ng P) then match gget (vp_G P) g with Some v => v | None => Tbot end else Tbot
  else Taccu (TAid (vp_ng P + (l - vp_nhyp P))) [].

(** The spec's [inject P D env t] (v6): [t] at context depth [D], its
    indices beyond [env] the levels [D - 1], [D - 2], …, [0] (the
    environment extended by the context's levels, innermost first). *)
Definition vinject_at (P : vprog) (n D : nat) (env : list tvalue) (t : T.term) : option tvalue :=
  vinject P n (env ++ map (fun j => level_value P (D - 1 - j)) (seq 0 D)) t.

(** The declared types, injected once per program (memoised): an
    atom's ([template_infer_step]'s [tConst]/[tInd]/[tSort] cases) and a
    constructor entry's ([template_constructor_type], copied). *)
Definition vinductive_subst (ind : inductive) (inst : Instance.t) (md : E.mutual_inductive_body) : list T.term :=
  List.rev (mapi (fun k _ => T.tInd (mkInd ind.(inductive_mind) k) inst) md.(E.ind_bodies)).
Definition vconstructor_type (ind : inductive) (inst : Instance.t) (md : E.mutual_inductive_body)
    (cd : E.constructor_body) : T.term :=
  T.subst0 (vinductive_subst ind inst md) (subst_instance inst cd.(E.cstr_type)).

Definition atom_type (P : vprog) (n : nat) (a : latom) : option tvalue :=
  let Σ := vp_Σ P in
  match a with
  | AConst c u =>
      match lz_lookup Σ c with
      | Some (E.ConstantDecl cb) => vinject P n [] (subst_instance u cb.(E.cst_type))
      | _ => None
      end
  | AInd i u => let* (md, id) := lz_inductive Σ i in vinject P n [] (subst_instance u id.(E.ind_type))
  | ASort s => vinject P n [] (T.tSort (Sort.super s))
  | _ => None
  end.

Definition ctor_type (P : vprog) (n : nat) (x : inductive * nat * Instance.t) : option tvalue :=
  let '(i, k, u) := x in
  let* (md, cd) := lz_constructor (vp_Σ P) i k in
  vinject P n [] (vconstructor_type i u md cd).

(** [vload eager n Σ Γ goals]: the program and each goal's value at depth
    [#|Γ|] (a suspension of its code).  [None]: an untyped leaf, the
    closure bound, or the order check (as [lazy_front]). *)
Definition vload (eager : bool) (n : nat) (Σ : E.global_declarations) (Γ : E.context)
    (goals : list T.term) : option (vprog * list tvalue) :=
  let lvl := front_level Σ in
  let C := vclosure (front_bound n) Σ Γ lvl goals in
  let ab := List.rev (cs_out C) in
  let S := cs_st C in
  let Ls := mklists (map fst ab) (fst (st_ctors S)) (fst (st_inds S)) (fst (st_insts S)) (fst (st_projs S)) in
  let tb := lazy_tables Ls in
  let rd := lazy_readings Ls tb in
  let mr := lazy_mreadings Σ Ls rd in
  let ng := length ab in
  let bodies := arr_of (map snd ab) in
  let body g := get_or bodies g None in
  let gcl := map (fun x => option_map (trans_at Σ tb lvl lazy_policy 0) (snd x)) ab in
  let gcodes := arr_of (map (fun o => match o with Some c => c | None => Irel 0 end) gcl) in
  let gcode g := get_or gcodes g (Irel 0) in
  let codes := map (trans_at Σ tb lvl lazy_policy 0) goals in
  if vchecks (st_bad S) (cs_done C) ng codes gcl then
    let Fd := lazy_flags body in
    let F := if eager then Fd else nodelta Fd in
    let G := tlink F mr gcode ng n in
    let slots := if eager then PLeaf else mk_slots F mr n G gcode body ng in
    let Gon := if eager then G else tlink Fd mr gcode ng n in
    let P0 := mkvprog Σ lvl tb mr ng #|Γ| body gcode eager F G slots (arr_of []) (arr_of []) (arr_of []) (arr_of []) Fd Gon in
    let atype := arr_of (map (fun a => Thunk.delay (fun _ => atom_type P0 n a)) (l_atoms Ls)) in
    let ctype := arr_of (map (fun x => Thunk.delay (fun _ => ctor_type P0 n x)) (l_ctors Ls)) in
    let aind := arr_of (map (fun a => Thunk.delay (fun _ =>
                  match a with AInd i _ => lz_inductive Σ i | _ => None end)) (l_atoms Ls)) in
    let cdecl := arr_of (map (fun x => Thunk.delay (fun _ => let '(i, k, _) := x in lz_constructor Σ i k)) (l_ctors Ls)) in
    let P := mkvprog Σ lvl tb mr ng #|Γ| body gcode eager F G slots atype ctype aind cdecl Fd Gon in
    Some (P, map (fun c => mkthunk F mr n G c []) codes)
  else None.

(** The variable of the binder entered at depth [d] ([d >= #|Γ|]). *)
Definition vfresh (P : vprog) (d : nat) : tvalue := Taccu (TAid (vp_ng P + (d - vp_nhyp P))) [].

Definition vapply (P : vprog) (n : nat) (v : tvalue) (args : list tvalue) : tvalue :=
  apply (vp_F P) (vp_mr P) n (vp_G P) v args.

Definition veval (P : vprog) (n : nat) (t : il) (env : list tvalue) : tvalue :=
  eval (vp_F P) (vp_mr P) n (vp_G P) t env [].

Definition vthunk (P : vprog) (n : nat) (t : il) (env : list tvalue) : tvalue :=
  mkthunk (vp_F P) (vp_mr P) n (vp_G P) t env.

(** Is the [i]-th component of a block's recursive argument relevant
    (FixRel: an irrelevant one never fires, the fixpoint is a head). *)
Definition fix_rel (mfix : list (aname * il * nat * il)) (i : nat) : bool :=
  match nth_error mfix i with Some d => fd_rel_ok d | None => false end.

(** [unfold_ref_with_args] + [whd_stack betaiotazeta]: one δ step at the
    blocking atom at the bottom of the spine, the frames above it re-run
    (probe P2; prototype [unfold]/[unfold_in], il2proto.ml:970-1006). *)
Fixpoint vunfold1 (n : nat) (P : vprog) (v : tvalue) {struct n} : option tvalue :=
  match n with
  | 0 => None
  | S m =>
    let F := vp_F P in let mr := vp_mr P in let G := vp_G P in
    match v with
    | Tthunk _ th => vunfold1 m P (Thunk.force th)
    | Taccu (TAid g) args =>
        match gget (vp_slots P) g with
        | Some s => Some (force_val (apply F mr m G s args))
        | None => None
        end
    | Taccu (TAswitch ci pars pr sc brs env) args =>
        let* sc' := vunfold1 m P sc in
        Some (force_val (eval F mr m G (Icase ci pars pr (Irel (length env)) brs) (env ++ [sc']) args))
    | Taccu (TAproj p sc) args =>
        let* sc' := vunfold1 m P sc in
        Some (force_val (eval F mr m G (Iproj p (Irel 0)) [sc'] args))
    | Taccu (TAfix r (Tpap (Tfix mfix rho i) pre true)) args =>
        if fix_rel mfix i then
          let* r' := vunfold1 m P r in
          Some (force_val (apply F mr m G (Tfix mfix rho i) (pre ++ r' :: args)))
        else None
    | _ => None
    end
  end.

(** The kernel's full weak head against a rigid term ([whd_stack] at
    [all], [conversion.ml:583-603]): the blocking atom replaced by its
    δ-ON value (the slot of [vp_Gon]) and the frames above it re-run at δ
    ON, so the whole head chain is reduced by the machine at once (not one
    driver-level step per δ redex).  The suspensions this run creates
    force at δ on later (the kernel would force them at the flags of the
    later call: plan §8, deviation 13). *)
Fixpoint vunfold_on (n : nat) (P : vprog) (v : tvalue) {struct n} : option tvalue :=
  match n with
  | 0 => None
  | S m =>
    let F := vp_Fon P in let mr := vp_mr P in let G := vp_Gon P in
    match v with
    | Tthunk _ th => vunfold_on m P (Thunk.force th)
    | Taccu (TAid g) args =>
        if has_body P g then
          match gget G g with
          | Some s => Some (force_val (apply F mr m G s args))
          | None => None
          end
        else None
    | Taccu (TAswitch ci pars pr sc brs env) args =>
        let* sc' := vunfold_on m P sc in
        Some (force_val (eval F mr m G (Icase ci pars pr (Irel (length env)) brs) (env ++ [sc']) args))
    | Taccu (TAproj p sc) args =>
        let* sc' := vunfold_on m P sc in
        Some (force_val (eval F mr m G (Iproj p (Irel 0)) [sc'] args))
    | Taccu (TAfix r (Tpap (Tfix mfix rho i) pre true)) args =>
        if fix_rel mfix i then
          let* r' := vunfold_on m P r in
          Some (force_val (apply F mr m G (Tfix mfix rho i) (pre ++ r' :: args)))
        else None
    | _ => None
    end
  end.

(** [whd_stack]: [delta = false] the kernel's [betaiotazeta] (lazy mode:
    the forced value; eager mode: the same, δ is on), [delta = true] the
    full weak head ([vunfold_on] iterated: a δ-on run may still stop at a
    δ-off suspension it forces). *)
Fixpoint vunfold_all (n : nat) (P : vprog) (w : tvalue) {struct n} : option tvalue :=
  match n with
  | 0 => None
  | S m =>
      match vunfold_on m P w with
      | Some w' => if is_bot w' then None else vunfold_all m P w'
      | None => Some w
      end
  end.

(** WP-V6a S0 (PROTOTYPE ablation, plan §4 S0): the full weak head from
    the blocking atom inside one [unfold1], three ways.
    [vloop_with step]: [step] iterated until it declines (None if the
    first step declines, as [vunfold1]); [vunfold_off_loop] =
    [vloop_with vunfold1] (δ off, the nest re-descended per step),
    [vunfold_on_loop] = [vloop_with vunfold_on]. *)
Fixpoint vloop_cont (step : nat -> vprog -> tvalue -> option tvalue) (n : nat) (P : vprog)
    (w : tvalue) {struct n} : tvalue :=
  match n with
  | 0 => w
  | S m =>
      if is_bot w then w else
      match step m P w with
      | Some w' => vloop_cont step m P w'
      | None => w
      end
  end.

Definition vloop_with (step : nat -> vprog -> tvalue -> option tvalue) (n : nat) (P : vprog)
    (v : tvalue) : option tvalue :=
  match step n P v with
  | Some w => Some (vloop_cont step n P w)
  | None => None
  end.

Definition vunfold_off_loop : nat -> vprog -> tvalue -> option tvalue := vloop_with vunfold1.
Definition vunfold_on_loop : nat -> vprog -> tvalue -> option tvalue := vloop_with vunfold_on.

(** [vunfold_offz] (α with the frame zipper): the nest is descended once,
    its frames pushed; the bottom atom is stepped at δ off as long as it
    is a bodied atom, WITHOUT re-running the frames; when the bottom is
    no longer steppable the innermost frame is re-run (the three re-run
    expressions of [vunfold1], verbatim) if what is under it changed,
    and the loop continues on the result with the frames above.  Each
    zipper entry keeps the node it was pushed from ([orig]: returned as
    is when nothing under it moved) and [fresh] (its node differs from
    the sub-value its parent frame holds). *)
Inductive zfr : Type :=
| ZSw (ci : cinfo) (pars : list il) (pr : il) (brs : list (list (aname * option il) * il))
      (env : list tvalue) (args : list tvalue)
| ZProj (p : nat) (args : list tvalue)
| ZFix (mfix : list (aname * il * nat * il)) (rho : list tvalue) (i : nat) (pre : list tvalue)
       (args : list tvalue).

Definition zrerun (m : nat) (P : vprog) (f : zfr) (h : tvalue) : tvalue :=
  let F := vp_F P in let mr := vp_mr P in let G := vp_G P in
  match f with
  | ZSw ci pars pr brs env args =>
      force_val (eval F mr m G (Icase ci pars pr (Irel (length env)) brs) (env ++ [h]) args)
  | ZProj p args => force_val (eval F mr m G (Iproj p (Irel 0)) [h] args)
  | ZFix mfix rho i pre args => force_val (apply F mr m G (Tfix mfix rho i) (pre ++ h :: args))
  end.

(** [st]: has any δ step been taken; [ch]: the focus differs from the
    sub-value the top frame holds. *)
Fixpoint vzloop (n : nat) (P : vprog) (Z : list (zfr * tvalue * bool)) (w : tvalue)
    (ch st : bool) {struct n} : option tvalue :=
  match n with
  | 0 => None
  | S m =>
    let w := force_val w in
    if is_bot w then Some w else
    match w with
    | Taccu (TAid g) args =>
        match gget (vp_slots P) g with
        | Some s => vzloop m P Z (apply (vp_F P) (vp_mr P) m (vp_G P) s args) true true
        | None => vzpop m P Z w ch st
        end
    | Taccu (TAswitch ci pars pr sc brs env) args =>
        vzloop m P ((ZSw ci pars pr brs env args, w, ch) :: Z) sc false st
    | Taccu (TAproj p sc) args =>
        vzloop m P ((ZProj p args, w, ch) :: Z) sc false st
    | Taccu (TAfix r (Tpap (Tfix mfix rho i) pre true)) args =>
        if fix_rel mfix i then vzloop m P ((ZFix mfix rho i pre args, w, ch) :: Z) r false st
        else vzpop m P Z w ch st
    | _ => vzpop m P Z w ch st
    end
  end
with vzpop (n : nat) (P : vprog) (Z : list (zfr * tvalue * bool)) (w : tvalue)
    (ch st : bool) {struct n} : option tvalue :=
  match n with
  | 0 => None
  | S m =>
    match Z with
    | [] => if st then Some w else None
    | (f, orig, fr) :: Z' =>
        if ch then vzloop m P Z' (zrerun m P f w) true st
        else vzpop m P Z' orig fr st
    end
  end.

Definition vunfold_offz (n : nat) (P : vprog) (v : tvalue) : option tvalue :=
  if vp_eager P then None else vzloop n P [] v false false.

Definition vwhnf (delta : bool) (n : nat) (P : vprog) (v : tvalue) : option tvalue :=
  let w := force_val v in
  if is_bot w then None else
  if delta && negb (vp_eager P) then vunfold_all n P w else Some w.

(** ** 5. The view: the kernel's [(fterm, stack)] on a value *)

Inductive vhd : Type :=
| VSort (s : sort) (g : nat)
| VProd (na : aname) (dom : tvalue) (cod : tvalue)      (** [cod]: a closure of one argument *)
| VLam (fn : tvalue)                                     (** a λ value (applied with [vapply]) *)
| VInd (i : inductive) (u : Instance.t) (g : nat)
| VCtor (r : nat)                                        (** the constructor table entry *)
| VLevel (l : nat) (g : nat)                             (** the level and its atom *)
| VConst (c : kername) (u : Instance.t) (g : nat)
| VFix (mfix : list (aname * il * nat * il)) (rho : list tvalue) (idx : nat)
| VCoFix (meta : list (aname * nat)) (idx : nat) (g : nat)  (** the block is the first frame's arguments *)
| VCase (ci : cinfo) (pars : list il) (pr : il) (sc : tvalue)
        (brs : list (list (aname * option il) * il)) (env : list tvalue)
  (** a FROZEN case (the driver head [ws_case_irrel] when its inductive
      is irrelevant) *)
| VProjCoFix (p : nat) (sc : tvalue)                     (** the other driver head *)
| VOther.

(** The kernel's [stack_member]s, innermost first. *)
Inductive vfr : Type :=
| VFApp (args : list tvalue)
| VFCase (ci : cinfo) (pars : list il) (pr : il) (brs : list (list (aname * option il) * il)) (env : list tvalue)
| VFProj (p : nat)
| VFFix (fp : tvalue).   (** [Tpap fn before true]: the hole is the recursive argument *)

Definition cons_app (args : list tvalue) (K : list vfr) : list vfr :=
  match args with [] => K | _ => VFApp args :: K end.

Definition atom_head (P : vprog) (g : nat) : vhd :=
  if Nat.leb (vp_ng P) g then VLevel (vp_nhyp P + (g - vp_ng P)) g
  else match tb_atom_of (vp_tb P) g with
       | AHyp j => if Nat.ltb j (vp_nhyp P) then VLevel (vp_nhyp P - 1 - j) g else VOther
       | ASort s => VSort s g
       | AConst c u => VConst c u g
       | AInd i u => VInd i u g
       | ACofix meta i => VCoFix meta i g
       | AHole => VOther
       end.

Definition is_cofix_value (P : vprog) (v : tvalue) : bool :=
  match force_val v with
  | Taccu (TAid g) _ => Nat.ltb g (vp_ng P) && match tb_atom_of (vp_tb P) g with ACofix _ _ => true | _ => false end
  | _ => false
  end.

Definition case_frozen (P : vprog) (ci : cinfo) : bool := snd (tb_ind_of (vp_tb P) (ci_ind_i ci)).

(** Probe P1's [vspine], with the head read: the accumulator nest
    flattened; a frozen case and a projection of a cofixpoint are heads
    (the driver's), a fixpoint stuck on an IRRELEVANT recursive argument
    is a head too (FixRel: it never fires, the kernel's irrelevant marks
    would hide the argument; here the argument stays an argument, compared
    at its type, i.e. by irrelevance). *)
Fixpoint vspine (k : nat) (P : vprog) (v : tvalue) (acc : list vfr) {struct k} : vhd * list vfr :=
  match k with
  | 0 => (VOther, acc)
  | S k =>
  match v with
  | Tthunk _ th => vspine k P (Thunk.force th) acc
  | Taccu (TAswitch ci pars pr sc brs env) args =>
      if case_frozen P ci then (VCase ci pars pr sc brs env, cons_app args acc)
      else vspine k P sc (VFCase ci pars pr brs env :: cons_app args acc)
  | Taccu (TAproj p sc) args =>
      if is_cofix_value P sc then (VProjCoFix p sc, cons_app args acc)
      else vspine k P sc (VFProj p :: cons_app args acc)
  | Taccu (TAfix r fp) args =>
      match fp with
      | Tpap (Tfix mfix rho i) pre true =>
          if fix_rel mfix i then vspine k P r (VFFix fp :: cons_app args acc)
          else (VFix mfix rho i, cons_app (pre ++ r :: args) acc)
      | _ => (VOther, acc)
      end
  | Taccu (TAid g) args => (atom_head P g, cons_app args acc)
  | Taccu (TActor r) args => (VCtor r, cons_app args acc)
  | Taccu _ _ => (VOther, acc)
  | Tblock r np bt prho fs =>
      (VCtor r, cons_app (mkthunks (vp_F P) (vp_mr P) k (vp_G P) (tblock_pars np bt) prho ++ fs) acc)
  | Tclos (Ilam _ _ _) _ => (VLam v, acc)
  | Tclos _ _ => (VOther, acc)
  | Tpap (Tfix mfix rho i) args false => (VFix mfix rho i, cons_app args acc)
  | Tpap (Tclos _ _) _ false => (VLam v, acc)
  | Tpap _ _ _ => (VOther, acc)
  | Tfix mfix rho i => (VFix mfix rho i, acc)
  | Tprod na A B => (VProd na A B, acc)
  | Tbot => (VOther, acc)
  end
  end.

(** The spine depth bound of a view (a weak-head value's nest of frames). *)
Definition view_depth : nat := 1000000.

Definition vview (P : vprog) (v : tvalue) : vhd * list vfr := vspine view_depth P v [].

(** The head as a value (no frames). *)
Definition head_value (h : vhd) : tvalue :=
  match h with
  | VSort _ g | VInd _ _ g | VLevel _ g | VConst _ _ g | VCoFix _ _ g => Taccu (TAid g) []
  | VProd na A B => Tprod na A B
  | VLam fn => fn
  | VCtor r => Taccu (TActor r) []
  | VFix mfix rho i => Tfix mfix rho i
  | VCase ci pars pr sc brs env => Taccu (TAswitch ci pars pr sc brs env) []
  | VProjCoFix p sc => Taccu (TAproj p sc) []
  | VOther => Tbot
  end.

(** Probe P1's [vapp]/[vzip]: the stuck value of a head under frames,
    NOT re-run (the driver's dependent types read it: a motive's
    scrutinee, a projection's record). *)
Definition vapp (h : tvalue) (args : list tvalue) : tvalue :=
  match args with
  | [] => h
  | _ => match h with
         | Taccu a old => Taccu a (old ++ args)
         | _ => Tpap h args false
         end
  end.

(** [plug] = [zip] + [knr]: the frames re-run on a new head (innermost
    first), then forced. *)
Fixpoint vplug (n : nat) (P : vprog) (K : list vfr) (h : tvalue) : tvalue :=
  let F := vp_F P in let mr := vp_mr P in let G := vp_G P in
  match K with
  | [] => force_val h
  | VFApp args :: K => vplug n P K (apply F mr n G h args)
  | VFCase ci pars pr brs env :: K =>
      vplug n P K (eval F mr n G (Icase ci pars pr (Irel (length env)) brs) (env ++ [h]) [])
  | VFProj p :: K => vplug n P K (eval F mr n G (Iproj p (Irel 0)) [h] [])
  | VFFix (Tpap fn pre true) :: K => vplug n P K (apply F mr n G fn (pre ++ [h]))
  | VFFix _ :: _ => Tbot
  end.

(** ** 6. The fast test (the kernel's [fast_test]/[compare_under] on code
    and environment; il2 [fast_eq]): positive only, never forces. *)

Definition eqb_rel (a b : aname) : bool := eqb_relevance a.(binder_relevance) b.(binder_relevance).

Fixpoint il_eqb (t u : il) {struct t} : bool :=
  match t, u with
  | Irel i, Irel j => Nat.eqb i j
  | Iatom g, Iatom h => Nat.eqb g h
  | Iprod na A B, Iprod nb A' B' => eqb_rel na nb && il_eqb A A' && il_eqb B B'
  | Ilam na A b, Ilam nb A' b' => eqb_rel na nb && il_eqb A A' && il_eqb b b'
  | Ilet na d A b, Ilet nb d' A' b' => eqb_rel na nb && il_eqb d d' && il_eqb A A' && il_eqb b b'
  | Iapp f a, Iapp g b => il_eqb f g && il_eqb a b
  | Ictor r, Ictor s => Nat.eqb r s
  | Icase ci pars pr c brs, Icase cj pars' pr' c' brs' =>
      Nat.eqb (ci_ind_i ci) (ci_ind_i cj) && Nat.eqb (ci_npar_i ci) (ci_npar_i cj) &&
      Nat.eqb (ci_inst_i ci) (ci_inst_i cj) &&
      (fix go (l l' : list il) : bool :=
         match l, l' with [], [] => true | x :: l, y :: l' => il_eqb x y && go l l' | _, _ => false end) pars pars' &&
      il_eqb pr pr' && il_eqb c c' &&
      (fix gob (l l' : list (list (aname * option il) * il)) : bool :=
         match l, l' with
         | [], [] => true
         | (cx, b) :: l, (cy, b') :: l' =>
             Nat.eqb #|cx| #|cy| && il_eqb b b' && gob l l'
         | _, _ => false
         end) brs brs'
  | Iproj p c, Iproj q c' => Nat.eqb p q && il_eqb c c'
  | Ifix mfix i, Ifix mfix' j =>
      Nat.eqb i j &&
      (fix go (l l' : list (aname * il * nat * il)) : bool :=
         match l, l' with
         | [], [] => true
         | (na, ty, ra, b) :: l, (nb, ty', rb, b') :: l' =>
             eqb_rel na nb && Nat.eqb ra rb && il_eqb ty ty' && il_eqb b b' && go l l'
         | _, _ => false
         end) mfix mfix'
  | Ithunk p, Ithunk q => il_eqb p q
  | Iforce p, Iforce q => il_eqb p q
  | _, _ => false
  end.

Definition fix_code_eqb (m m' : list (aname * il * nat * il)) : bool := il_eqb (Ifix m 0) (Ifix m' 0).

Definition list_il_eqb (l l' : list il) : bool := forallb2 il_eqb l l'.

(** Two environments agree on the free variables of a code (the
    closure's capture: the rest of the environment is not read). *)
Definition env_agree (eqv : tvalue -> tvalue -> bool) (c : il) (e e' : list tvalue) : bool :=
  forallb (fun i => match nth_error e i, nth_error e' i with
                    | Some a, Some b => eqv a b
                    | None, None => true
                    | _, _ => false
                    end) (fvs 0 c).

Fixpoint vfast_eq (k : nat) (v w : tvalue) {struct k} : bool :=
  match k with
  | 0 => false
  | S k =>
    let fix vs (l l' : list tvalue) : bool :=
      match l, l' with [], [] => true | x :: l, y :: l' => vfast_eq k x y && vs l l' | _, _ => false end in
    match v, w with
    | Tthunk (Some g, _, _) _, Tthunk (Some h, _, _) _ => Nat.eqb g h
    | Tthunk (None, c, e) _, Tthunk (None, c', e') _ => il_eqb c c' && env_agree (vfast_eq k) c e e'
    | Tclos t e, Tclos t' e' => il_eqb t t' && env_agree (vfast_eq k) t e e'
    | Tfix m e i, Tfix m' e' j => Nat.eqb i j && fix_code_eqb m m' && env_agree (vfast_eq k) (Ifix m 0) e e'
    | Tpap f a b, Tpap f' a' b' => Bool.eqb b b' && vfast_eq k f f' && vs a a'
    | Tblock r np bt pe fs, Tblock r' np' bt' pe' fs' =>
        Nat.eqb r r' && Nat.eqb np np' && list_il_eqb (tblock_pars np bt) (tblock_pars np' bt') &&
        env_agree (vfast_eq k) (mkIApps (Irel 0) (tblock_pars np bt)) pe pe' && vs fs fs'
    | Tprod na A B, Tprod nb A' B' => eqb_rel na nb && vfast_eq k A A' && vfast_eq k B B'
    | Taccu a l, Taccu a' l' =>
        match a, a' with
        | TAid g, TAid h => Nat.eqb g h
        | TActor r, TActor s => Nat.eqb r s
        | TAproj p sc, TAproj q sc' => Nat.eqb p q && vfast_eq k sc sc'
        | TAfix r fp, TAfix r' fp' => vfast_eq k r r' && vfast_eq k fp fp'
        | TAswitch ci pars pr sc brs env, TAswitch ci' pars' pr' sc' brs' env' =>
            let c := Icase ci pars pr (Irel 0) brs in
            il_eqb c (Icase ci' pars' pr' (Irel 0) brs') &&
            vfast_eq k sc sc' && env_agree (vfast_eq k) c env env'
        | _, _ => false
        end && vs l l'
    | _, _ => false
    end
  end.

(** ** 7. The spec-shaped wrappers ([ValueSpec.VALUE_ENGINE]'s parameter
    types; the driver uses the operations above) *)

Definition prog := vprog.
Definition value := tvalue.

(** The lazy mode is the kernel's; [vload true] is the eager variant. *)
Definition load (n : nat) (Σ : E.global_declarations) (Γ : E.context) (goals : list T.term)
  : option (prog * list value) := vload false n Σ Γ goals.
Definition inject (P : prog) (d : nat) (env : list value) (t : T.term) : option value :=
  vinject P view_depth env t.
Definition fresh : prog -> nat -> value := vfresh.
Definition whnf (delta : bool) (n : nat) (P : prog) (v : value) : option value := vwhnf delta n P v.
Definition apply (n : nat) (P : prog) (v : value) (args : list value) : option value :=
  let w := vapply P n v args in if is_bot w then None else Some w.
Definition unfold1 (n : nat) (P : prog) (v : value) : option value := vunfold1 n P v.
Definition plug (n : nat) (P : prog) (K : list vfr) (v : value) : option value :=
  let w := vplug n P K v in if is_bot w then None else Some w.

(** [decode] (the semantics, never run by the driver): the weak-head
    readback [trbw] and [il_to_tterm] with the level clause: a binder
    atom [g >= ng] at context depth [D] (and [k] binders inside the
    read-back term) is [tRel (k + D - 1 - level)], a hypothesis [AHyp j]
    is [tRel (k + j + (D - #|Γ|))]. *)
Fixpoint il_levels (ng nhyp D : nat) (hyp : nat -> option nat) (k : nat) (t : il) {struct t} : il :=
  let lv := il_levels ng nhyp D hyp in
  match t with
  | Iatom g =>
      if Nat.leb ng g then Irel (k + D - 1 - (nhyp + (g - ng)))
      else match hyp g with Some j => Irel (k + j + (D - nhyp)) | None => t end
  | Irel _ | Ictor _ => t
  | Iprod na A B => Iprod na (lv k A) (lv (S k) B)
  | Ilam na A b => Ilam na (lv k A) (lv (S k) b)
  | Ilet na d A b => Ilet na (lv k d) (lv k A) (lv (S k) b)
  | Iapp f a => Iapp (lv k f) (lv k a)
  | Icase ci pars pr c brs =>
      Icase ci (map (lv k) pars) (lv (#|ci_pnames ci| + k) pr) (lv k c)
        (map (fun br => (fst br, lv (#|fst br| + k) (snd br))) brs)
  | Iproj p c => Iproj p (lv k c)
  | Ifix mfix i => Ifix (map (fun d => let '(na, ty, ra, b) := d in (na, lv k ty, ra, lv (#|mfix| + k) b)) mfix) i
  | Ithunk p => Ithunk (lv k p)
  | Iforce p => Iforce (lv k p)
  end.

Definition vdecode (P : prog) (D : nat) (v : value) : option T.term :=
  if is_bot v then None else
  let hyp g := match tb_atom_of (vp_tb P) g with AHyp j => Some j | _ => None end in
  option_map (fun u => il_to_tterm (vp_tb P) 0 (il_levels (vp_ng P) (vp_nhyp P) D hyp 0 u)) (trbw v).
Definition decode : prog -> nat -> value -> option T.term := vdecode.
