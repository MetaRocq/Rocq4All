(* Distributed under the terms of the MIT license. *)
(** * ValueDriver.v — the value-level conversion driver (WP-V1, definitions only)

    PROTOTYPE (WP-V1, M1'): unverified, definitions only.  The driver of
    VALUE_PLAN.md §2.3 on the operations of [ValueEngine] (the instance
    side of [ValueSpec.VALUE_ENGINE]), kernel-shaped, function by function
    (Rocq's [kernel/conversion.ml]):

    | here        | kernel                         | Rocq4All's term driver             |
    |-------------|--------------------------------|------------------------------------|
    | [vcompare]  | [ccnv] (+ typed η, SProp)      | [template_compare_with] + [_step]  |
    | [veqappr]   | [eqappr]: [whd_stack] δ off    | the head cases of [_step]          |
    | [veqwhnf]   | [eqwhnf]: flex/flex by oracle, | ([template_whnf] is δ-eager)       |
    |             | flex/rigid by full whnf        |                                    |
    | [vrigid]    | [eqwhnf]'s rigid cases         | [compare_heads]                    |
    | [vneutral]  | [convert_stacks]               | [template_compare_neutral]         |
    | [vframes]   | [compare_stacks] frame by frame| the [tApp]/[tCase]/[tProj] cases   |
    | [vinfer_head]| — (the kernel is untyped)     | [template_infer_step] at a head    |
    | [vreduce]   | [whd_stack] + the driver heads | [engine_whnf_step] (E1)            |
    | [vcase_step]| — ([FCaseInvert])              | [template_case_step]'s Irrelevant  |
    | [vcofix_step]| [knr] [FCoFix] under [Zproj]  | [template_whnf]'s projection rule  |

    Type-directed as Rocq4All's driver (plan §8, deviation 2): proof
    irrelevance is [Sort.is_sprop] of the comparison's sort, η is the
    product case of the TYPE (both sides applied to a fresh level), record
    η the type's inductive ([template_eta_record]); arguments are compared
    at the domains of the head's type (deviation 7).  Lazy δ as the
    kernel's: both sides at δ off; two flexible heads with the same key
    compare their stacks first, and on anything but [Some true] the ORACLE
    picks the side to unfold ONE step ([vunfold1]); a flexible head
    against a rigid one is fully reduced; two rigid heads are compared.
    The default oracle is the kernel's default ([Conv_oracle.oracle_order]
    with every constant at the default level and [l2r = false], i.e.
    [dep_order false]: a let-bound variable before a constant, otherwise
    the RIGHT side; [kernel_oracle]).

    [None] is "undecided" (budget, machine fuel, a declined injection, a
    shape this prototype does not compare, listed at each [None]), never a
    rejection.  Prototype limits (each answers [None], never a verdict):
    two case frames or two recursive blocks whose code+environment fail
    the fast test (the kernel compares them component-wise:
    [convert_stacks]'s [Zlcase], [convert_vect]); a cofixpoint head in a
    neutral spine; a singleton case whose branch context has a let. *)

From Stdlib Require Import List Arith PArith Bool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Template Require Import Ast AstUtils TemplateBasicAst.
From IL2 Require Import IL ILRed ILMachine Thunk ILLazyMachine.
From MetaRocq.Lazy Require Import LazyIndex LazyFront ValueEngine.
From MetaRocq.SafeChecker Require Import TemplateConversion.
Import ListNotations.
Import TemplateSyntacticComparison.

Module T := Ast.
Module E := Ast.Env.
Module B := TemplateBasicAst.

Open Scope bool_scope.

Local Notation "x &&? y" := (template_and x (fun _ => y)) (at level 45, right associativity).
Local Notation "'let*' x ':=' a 'in' b" :=
  (match a with Some x => b | None => None end) (at level 10, x pattern, a at level 100, b at level 200).

(** The kernel's default unfolding order ([Conv_oracle.dep_order] at
    [l2r = false]; [None] = a let-bound variable, the kernel's [RelKey]):
    [true] unfolds the LEFT side. *)
Definition kernel_oracle (k1 k2 : option kername) : bool :=
  match k1, k2 with
  | None, None => false
  | None, Some _ => true
  | Some _, None => false
  | Some _, Some _ => false
  end.

Section Driver.
Variable universes : template_universe_comparison.
Variable oracle : option kername -> option kername -> bool.
Variable P : vprog.

(** The typing context of the levels: the type of level [l] is at
    position [#|Γ| - 1 - l] (newest first, as [E.context]). *)
Definition vctx := list tvalue.

Definition level_type (Γ : vctx) (l : nat) : option tvalue := nth_error Γ (#|Γ| - 1 - l).

Definition fast (v w : tvalue) : bool := vfast_eq view_depth v w.
Definition fasts (l l' : list tvalue) : bool := forallb2 fast l l'.

(** A flexible head: a constant or let-bound variable with a body, in
    the lazy mode ([Some k], [k] the oracle's key). *)
Definition flex_key (h : vhd) : option (option kername) :=
  if vp_eager P then None else
  match h with
  | VConst c _ g => if has_body P g then Some (Some c) else None
  | VLevel _ g => if gidx_ltb g (vp_ngi P) && has_body P g then Some None else None
  | _ => None
  end.

Definition same_flex (h1 h2 : vhd) : bool :=
  match h1, h2 with
  | VConst c _ _, VConst c' _ _ => eqb c c'
  | VLevel l _, VLevel l' _ => Nat.eqb l l'
  | _, _ => false
  end.

Definition ctor_of (r : gidx) : inductive * nat * Instance.t := tb_ctor_of (vp_tb P) r.

(** The heads of two neutral spines ([convert_stacks]'s caller: equal
    keys and instances).  [None]: a head this prototype does not compare. *)
Definition vheads (h1 h2 : vhd) : option bool :=
  let icmp := template_instance_compare universes in
  match h1, h2 with
  | VLevel l _, VLevel l' _ => Some (Nat.eqb l l')
  | VConst c u _, VConst c' u' _ => if eqb c c' then icmp u u' else Some false
  | VInd i u _, VInd i' u' _ => if eqb i i' then icmp u u' else Some false
  | VCtor r, VCtor r' =>
      let '(i, k, u) := ctor_of r in let '(i', k', u') := ctor_of r' in
      if eqb i i' && Nat.eqb k k' then icmp u u' else Some false
  | VFix m rho i, VFix m' rho' i' =>
      (* the recursive blocks: the fast test only (prototype limit) *)
      if Nat.eqb i i' then (if fix_code_eqb m m' && env_agree fast (Ifix m 0) rho rho' then Some true else None) else Some false
  | VSort s _, VSort s' _ => template_sort_compare universes s s'
  | (VLam _ | VOther | VCase _ _ _ _ _ _ | VProjCoFix _ _ | VCoFix _ _ _), _ => None
  | _, (VLam _ | VOther | VCase _ _ _ _ _ _ | VProjCoFix _ _ | VCoFix _ _ _) => None
  | _, _ => Some false
  end.

(** The type of a head, unapplied ([template_infer_step] on the head;
    the declared types are the program's memoised injections). *)
Definition vinfer_head (n : nat) (Γ : vctx) (h : vhd) : option tvalue :=
  match h with
  | VLevel l _ => level_type Γ l
  | VConst _ _ g | VInd _ _ g | VSort _ g =>
      match arr_get (vp_atype P) g with Some th => Thunk.force th | None => None end
  | VCtor r => match arr_get (vp_ctype P) r with Some th => Thunk.force th | None => None end
  | VFix mfix rho i => let* d := nth_error mfix i in Some (vthunk P n (fd_type d) rho)
  | _ => None
  end.

Definition vind_decl (g : gidx) : option (E.mutual_inductive_body * E.one_inductive_body) :=
  match arr_get (vp_aind P) g with Some th => Thunk.force th | None => None end.

(** A case frame's parts: the fast test on code and environment (the
    component-wise comparison is a prototype limit: [None]). *)
Definition vcase_fast (ci : cinfo) (pars : list il) (pr : il) (brs : list (list (aname * option il) * il))
    (env : list tvalue) (ci' : cinfo) (pars' : list il) (pr' : il)
    (brs' : list (list (aname * option il) * il)) (env' : list tvalue) : option bool :=
  let c := Icase ci pars pr (Irel 0) brs in
  if il_eqb c (Icase ci' pars' pr' (Irel 0) brs') && env_agree fast c env env'
  then Some true else None.

(** The parameters and the stored indices of a case node, as values. *)
Definition case_split (n : nat) (ci : cinfo) (pars : list il) (env : list tvalue)
  : Instance.t * list tvalue * option (list tvalue) :=
  let '(u, o) := tb_inst_of (vp_tb P) (ci_inst_i ci) in
  let vs := map (fun c => vthunk P n c env) pars in
  match o with
  | Some m => let k := #|vs| - m in (u, firstn k vs, Some (skipn k vs))
  | None => (u, vs, None)
  end.

(** The cofixpoint under a projection unfolded ([template_whnf]'s
    projection rule, [template_unfold true]): the encoding's body of the
    component applied to the block's components, then the projection
    re-run on it. *)
Definition vcofix_step (n : nat) (p : gidx) (sc : tvalue) : option tvalue :=
  match force_val sc with
  | Taccu (TAid g) cargs =>
      if gidx_ltb g (vp_ngi P) then
      match tb_atom_of (vp_tb P) g with
      | ACofix meta i =>
          let m := #|meta| in
          let blk := firstn (2 * m) cargs in
          let rest := skipn (2 * m) cargs in
          let* body := nth_error cargs (2 * i + 1) in
          let comps := map (fun k => let g' := tb_atom (vp_tb P) (ACofix meta k) in
                                     if gidx_ltb g' (vp_ngi P) then Some (Taccu (TAid g') blk) else None) (seq 0 m) in
          if forallb (fun o => match o with Some _ => true | None => false end) comps then
            let comps := flat_map (fun o => match o with Some v => [v] | None => [] end) comps in
            let unfolded := vapply P n (vapply P n body comps) rest in
            Some (veval P n (Iproj p (Irel 0)) [unfolded])
          else None
      | _ => None
      end
      else None
  | _ => None
  end.

Definition ind_values (n : nat) (i : inductive) (u : Instance.t) (md : E.mutual_inductive_body)
  : option (list tvalue) :=
  let ts := List.rev (mapi (fun k _ => T.tInd (mkInd i.(inductive_mind) k) u) md.(E.ind_bodies)) in
  let vs := map (vinject P n []) ts in
  if forallb (fun o => match o with Some _ => true | None => false end) vs
  then Some (flat_map (fun o => match o with Some v => [v] | None => [] end) vs) else None.

(** The mutually recursive block, budget-fuelled as the term driver:
    budget [S n] runs the engine operations at machine fuel [n] and the
    recursive operations at budget [n]. *)
Fixpoint vreduce (fuel : nat) (Γ : vctx) (delta : bool) (v : tvalue) {struct fuel} : option tvalue :=
  match fuel with
  | 0 => None
  | S n =>
    let* w := vwhnf delta n P v in
    let '(h, K) := vview P w in
    match h with
    | VCase ci pars pr sc brs env =>
        match vcase_step n Γ ci pars pr sc brs env with
        | Some (Some h') => vreduce n Γ delta (vplug n P K h')
        | Some None => Some w
        | None => None
        end
    | VProjCoFix p sc =>
        let* h' := vcofix_step n p sc in vreduce n Γ delta (vplug n P K h')
    | _ => Some w
    end
  end

(** The singleton step on an irrelevant case ([template_case_step]'s
    [Irrelevant] branch, [engine_driver_step]): the guard compares the
    motive at the stored indices with the branch's type under the fields
    (fresh levels); the reduct binds the fields to their projections
    (frozen one-branch cases, as [template_make_projections]).  [Some
    None]: neutral. *)
with vcase_step (fuel : nat) (Γ : vctx) (ci : cinfo) (pars : list il) (pr : il) (sc : tvalue)
    (brs : list (list (aname * option il) * il)) (env : list tvalue) {struct fuel} : option (option tvalue) :=
  match fuel with
  | 0 => None
  | S n =>
    let Σ := vp_Σ P in
    let '(ind, _) := tb_ind_of (vp_tb P) (ci_ind_i ci) in
    let* (md, id) := lz_inductive Σ ind in
    match id.(E.ind_relevance) with
    | Relevant => None
    | Irrelevant =>
      match id.(E.ind_ctors), brs, id.(E.ind_kelim) with
      | [cd], [(ctx, body)], IntoAny =>
        if has_let ctx then None else
        let '(u, params, oinv) := case_split n ci pars env in
        let* indices := oinv in
        let* inds := ind_values n ind u md in
        let penv := List.rev params ++ inds in
        (* the fields: fresh levels, their types under the earlier ones *)
        let fix fields (ds : E.context) (Γ' : vctx) (lv : list tvalue) {struct ds}
            : option (vctx * list tvalue) :=
          match ds with
          | [] => Some (Γ', lv)
          | d :: ds' =>
              match d.(B.decl_body) with
              | Some _ => None
              | None =>
                  let* ty := vinject P n (List.rev lv ++ penv) (subst_instance u d.(B.decl_type)) in
                  let x := vfresh P #|Γ'| in
                  fields ds' (ty :: Γ') (lv ++ [x])
              end
          end in
        let* (Γ', flv) := fields (List.rev cd.(E.cstr_args)) Γ [] in
        let r := tb_ctor (vp_tb P) ind 0 u in
        if negb (eq_ctor (ctor_of r) (ind, 0, u)) then None else
        let cidx := map (fun t => vinject P n (List.rev flv ++ penv) (subst_instance u t)) cd.(E.cstr_indices) in
        if negb (forallb (fun o => match o with Some _ => true | None => false end) cidx) then None else
        let cidx := flat_map (fun o => match o with Some v => [v] | None => [] end) cidx in
        let ctor := Taccu (TActor r) (params ++ flv) in
        let result := vthunk P n pr (List.rev (indices ++ [sc]) ++ env) in
        let btype := vthunk P n pr (List.rev (cidx ++ [ctor]) ++ env) in
        let* guard := vtypes n Γ' result btype in
        (* soundness fix (V4 review): the fields' projections must be cases
           at the FIELD's type, relevance Irrelevant
           ([template_make_projections]); this prototype builds them only
           when there is no field (the reduct is then the branch itself) *)
        if negb (Nat.eqb #|flv| 0) then None else
        if guard then
          let m := #|flv| in
          let projs := map (fun j => Taccu (TAswitch ci pars pr sc [(ctx, Irel (m - 1 - j))] env) []) (seq 0 m) in
          let reduct := veval P n body (List.rev projs ++ env) in
          if fast reduct (Taccu (TAswitch ci pars pr sc brs env) []) then Some None else Some (Some reduct)
        else Some None
      | _, _, _ => Some None
      end
    end
  end

(** [ccnv] at a type: the fast test, SProp irrelevance, then the TYPE's
    head: η at a product, record η at a record, else [eqappr]. *)
with vcompare (fuel : nat) (Γ : vctx) (A : tvalue) (s : sort) (v1 v2 : tvalue) {struct fuel} : option bool :=
  match fuel with
  | 0 => None
  | S n =>
    if fast v1 v2 then Some true else
    if Sort.is_sprop s then Some true else
    let* A' := vreduce n Γ true A in
    match vview P A' with
    | (VProd na dom cod, []) =>
        let x := vfresh P #|Γ| in
        vcompare n (dom :: Γ) (vapply P n cod [x]) s (vapply P n v1 [x]) (vapply P n v2 [x])
    | (VInd i u g, K) =>
        let* (md, id) := vind_decl g in
        if template_eta_record id then
          let* cd := nth_error id.(E.ind_ctors) 0 in
          let* args := match K with [] => Some [] | [VFApp a] => Some a | _ => None end in
          let qs := map (fun k => let pr := mkProjection i md.(E.ind_npars) k in
                                  let q := tb_proj (vp_tb P) pr in
                                  if eq_proj (tb_proj_of (vp_tb P) q) pr then Some q else None)
                        (seq 0 #|id.(E.ind_projs)|) in
          if negb (forallb (fun o => match o with Some _ => true | None => false end) qs) then None else
          let qs := flat_map (fun o => match o with Some q => [q] | None => [] end) qs in
          let projs v := map (fun q => vthunk P n (Iproj q (Irel 0)) [v]) qs in
          vtelescope n Γ [] (template_constructor_telescope i u md cd) (args ++ projs v1) (args ++ projs v2)
        else veqappr n Γ v1 v2
    | ((VSort _ _ | VLevel _ _ | VConst _ _ _ | VFix _ _ _ | VCase _ _ _ _ _ _ | VProjCoFix _ _), _) =>
        veqappr n Γ v1 v2
    | _ => None
    end
  end

(** Types compared as types ([template_compare_types]: at a sort). *)
with vtypes (fuel : nat) (Γ : vctx) (A B : tvalue) {struct fuel} : option bool :=
  match fuel with
  | 0 => None
  | S n => if fast A B then Some true else veqappr n Γ A B
  end

(** A telescope ([template_compare_telescope]): each argument at its
    declaration's type under the left values before it. *)
with vtelescope (fuel : nat) (Γ : vctx) (values : list tvalue) (tel : E.context)
    (xs ys : list tvalue) {struct fuel} : option bool :=
  match fuel with
  | 0 => None
  | S n =>
    match tel with
    | [] => match xs, ys with [], [] => Some true | _, _ => Some false end
    | d :: tel =>
      match d.(B.decl_body) with
      | Some b => let* bv := vinject P n values b in vtelescope n Γ (bv :: values) tel xs ys
      | None =>
        match xs, ys with
        | x :: xs, y :: ys =>
            let* ty := vinject P n values d.(B.decl_type) in
            vcompare n Γ ty (template_relevance_sort d.(B.decl_name).(binder_relevance)) x y &&?
            vtelescope n Γ (x :: values) tel xs ys
        | _, _ => Some false
        end
      end
    end
  end

(** [eqappr]: both sides at δ off ([whd_stack betaiotazeta]) and the
    driver heads stepped, then [eqwhnf]. *)
with veqappr (fuel : nat) (Γ : vctx) (v1 v2 : tvalue) {struct fuel} : option bool :=
  match fuel with
  | 0 => None
  | S n =>
    let* w1 := vreduce n Γ false v1 in
    let* w2 := vreduce n Γ false v2 in
    veqwhnf n Γ w1 w2
  end

(** [eqwhnf]: lazy δ ([conversion.ml:440-481], [:583-603]). *)
with veqwhnf (fuel : nat) (Γ : vctx) (w1 w2 : tvalue) {struct fuel} : option bool :=
  match fuel with
  | 0 => None
  | S n =>
    let '(h1, K1) := vview P w1 in
    let '(h2, K2) := vview P w2 in
    match flex_key h1, flex_key h2 with
    | Some k1, Some k2 =>
        let r := if same_flex h1 h2 then vneutral n Γ h1 K1 h2 K2 else Some false in
        match r with
        | Some true => Some true
        | _ =>
          if oracle k1 k2 then
            let* w1' := vunfold1 n P w1 in
            let* w1' := vreduce n Γ false w1' in veqwhnf n Γ w1' w2
          else
            let* w2' := vunfold1 n P w2 in
            let* w2' := vreduce n Γ false w2' in veqwhnf n Γ w1 w2'
        end
    | Some _, None => let* w1' := vreduce n Γ true w1 in veqwhnf n Γ w1' w2
    | None, Some _ => let* w2' := vreduce n Γ true w2 in veqwhnf n Γ w1 w2'
    | None, None => vrigid n Γ h1 K1 h2 K2
    end
  end

(** [eqwhnf]'s rigid cases ([compare_heads]): sorts, products (domains as
    types, codomains under a fresh level), else the neutral comparison. *)
with vrigid (fuel : nat) (Γ : vctx) (h1 : vhd) (K1 : list vfr) (h2 : vhd) (K2 : list vfr) {struct fuel}
  : option bool :=
  match fuel with
  | 0 => None
  | S n =>
    match h1, h2 with
    | VSort s1 _, VSort s2 _ =>
        match K1, K2 with [], [] => template_sort_compare universes s1 s2 | _, _ => None end
    | VProd na d c, VProd nb d' c' =>
        match K1, K2 with
        | [], [] =>
          if eqb_rel na nb then
            vtypes n Γ d d' &&?
            (let x := vfresh P #|Γ| in vtypes n (d :: Γ) (vapply P n c [x]) (vapply P n c' [x]))
          else Some false
        | _, _ => None
        end
    | _, _ => vneutral n Γ h1 K1 h2 K2
    end
  end

(** [convert_stacks]: the heads, then the frames from the head outwards,
    each argument at the domain of the type so far. *)
with vneutral (fuel : nat) (Γ : vctx) (h1 : vhd) (K1 : list vfr) (h2 : vhd) (K2 : list vfr) {struct fuel}
  : option bool :=
  match fuel with
  | 0 => None
  | S n =>
    match vheads h1 h2 with
    | Some true =>
        (* inductives and constructors are saturated nodes (PCUIC [tInd]/
           [tConstruct]): their arguments walk the declared telescope
           ([cumul_Ind]/[cumul_Construct]; V4's block, review fix) *)
        let args K := match K with [] => Some [] | [VFApp a] => Some a | _ => None end in
        match h1 with
        | VInd i u g =>
            let* (md, id) := vind_decl g in
            let* a1 := args K1 in let* a2 := args K2 in
            vtelescope n Γ [] (template_inductive_telescope u md id) a1 a2
        | VCtor r =>
            let '(i, k, u) := ctor_of r in
            let* (md, cd) := match arr_get (vp_cdecl P) r with Some th => Thunk.force th | None => None end in
            let* a1 := args K1 in let* a2 := args K2 in
            vtelescope n Γ [] (template_constructor_telescope i u md cd) a1 a2
        | _ => let* ty := vinfer_head n Γ h1 in vframes n Γ ty (head_value h1) K1 K2
        end
    | r => r
    end
  end

with vframes (fuel : nat) (Γ : vctx) (ty cur : tvalue) (K1 K2 : list vfr) {struct fuel} : option bool :=
  match fuel with
  | 0 => None
  | S n =>
    match K1, K2 with
    | [], [] => Some true
    | VFApp xs :: K1', VFApp ys :: K2' =>
        if Nat.eqb #|xs| #|ys| then
          match vargs n Γ ty cur xs ys with
          | Some (Some (ty', cur')) => vframes n Γ ty' cur' K1' K2'
          | Some None => Some false
          | None => None
          end
        else Some false
    | VFProj p :: K1', VFProj q :: K2' =>
        if gidx_eqb p q then
          let* ty' := vproj_type n Γ ty p cur in
          vframes n Γ ty' (Taccu (TAproj p cur) []) K1' K2'
        else Some false
    | VFCase ci pars pr brs env :: K1', VFCase ci' pars' pr' brs' env' :: K2' =>
        if gidx_eqb (ci_ind_i ci) (ci_ind_i ci') then
          vcase_fast ci pars pr brs env ci' pars' pr' brs' env' &&?
          (let* ty' := vmotive n Γ ty ci pars pr env cur in
           vframes n Γ ty' (Taccu (TAswitch ci pars pr cur brs env) []) K1' K2')
        else Some false
    | VFFix fp :: K1', VFFix fp' :: K2' =>
        match fp, fp' with
        | Tpap (Tfix m rho i) pre true, Tpap (Tfix m' rho' i') pre' true =>
          if Nat.eqb i i' && Nat.eqb #|pre| #|pre'| then
            if fix_code_eqb m m' && env_agree fast (Ifix m 0) rho rho' then
              let* d := nth_error m i in
              match vargs n Γ (vthunk P n (fd_type d) rho) (Tfix m rho i) pre pre' with
              | Some (Some (ty1, _)) =>
                  let* ty1' := vreduce n Γ true ty1 in
                  match vview P ty1' with
                  | (VProd _ _ cod, []) =>
                      vframes n Γ (vapply P n cod [cur]) (Taccu (TAfix cur fp) []) K1' K2'
                  | _ => None
                  end
              | Some None => Some false
              | None => None
              end
            else None  (* the recursive blocks: fast test only (prototype limit) *)
          else Some false
        | _, _ => None
        end
    | _, _ => Some false
    end
  end

(** The arguments of an application frame at the products of [ty];
    [Some (Some (ty', cur'))]: all convertible, the type and the stuck
    value after them; [Some None]: a pair is not. *)
with vargs (fuel : nat) (Γ : vctx) (ty cur : tvalue) (xs ys : list tvalue) {struct fuel}
  : option (option (tvalue * tvalue)) :=
  match fuel with
  | 0 => None
  | S n =>
    match xs, ys with
    | [], [] => Some (Some (ty, cur))
    | x :: xs, y :: ys =>
        let* ty' := vreduce n Γ true ty in
        match vview P ty' with
        | (VProd na dom cod, []) =>
            match vcompare n Γ dom (template_relevance_sort na.(binder_relevance)) x y with
            | Some true => vargs n Γ (vapply P n cod [x]) (vapp cur [x]) xs ys
            | Some false => Some None
            | None => None
            end
        | _ => None
        end
    | _, _ => Some None
    end
  end

(** The type of a projection of [cur : ty] ([template_infer_step]'s
    [tProj]: [template_projection_type]). *)
with vproj_type (fuel : nat) (Γ : vctx) (ty : tvalue) (p : gidx) (cur : tvalue) {struct fuel} : option tvalue :=
  match fuel with
  | 0 => None
  | S n =>
    let* ty' := vreduce n Γ true ty in
    match vview P ty' with
    | (VInd i u g, K) =>
        let args := match K with [VFApp a] => a | _ => [] end in
        let pr := tb_proj_of (vp_tb P) p in
        if eqb i pr.(proj_ind) then
          let* (md, id) := vind_decl g in
          let* pd := nth_error id.(E.ind_projs) pr.(proj_arg) in
          vinject P n (cur :: List.rev (firstn pr.(proj_npars) args)) (subst_instance u pd.(E.proj_type))
        else None
    | _ => None
    end
  end

(** The motive applied to the indices and the scrutinee (the indices
    stored by [pinvert], else read off the scrutinee's type). *)
with vmotive (fuel : nat) (Γ : vctx) (ty : tvalue) (ci : cinfo) (pars : list il) (pr : il)
    (env : list tvalue) (cur : tvalue) {struct fuel} : option tvalue :=
  match fuel with
  | 0 => None
  | S n =>
    let '(_, _, oinv) := case_split n ci pars env in
    let* indices :=
      match oinv with
      | Some l => Some l
      | None =>
          let* ty' := vreduce n Γ true ty in
          match vview P ty' with
          | (VInd _ _ _, []) => Some []
          | (VInd _ _ _, [VFApp a]) => Some (skipn (ci_npar_i ci) a)
          | _ => None
          end
      end in
    Some (vthunk P n pr (List.rev (indices ++ [cur]) ++ env))
  end.

End Driver.

(** ** The entry point

    [Rocq4All]'s [template_compare_with] fast path first (on the input
    terms, before anything is loaded: the kernel's [fast_test] on the
    quoted terms), SProp irrelevance, then ONE load of the problem (the
    type, both sides, the context's types) and [vcompare]. *)

Definition value_goals (Γ : E.context) (A t u : T.term) : list T.term :=
  A :: t :: u :: mapi (fun j d => T.lift (S j) 0 d.(B.decl_type)) Γ.

Definition value_load (eager : bool) (fuel : nat) (Σ : E.global_declarations) (Γ : E.context)
    (A t u : T.term) : option (vprog * list tvalue) :=
  vload eager fuel Σ Γ (value_goals Γ A t u).

Definition value_run (universes : template_universe_comparison) (fuel : nat) (s : sort)
    (L : vprog * list tvalue) : option bool :=
  match L with
  | (P, vA :: vt :: vu :: hyps) => vcompare universes kernel_oracle P fuel hyps vA s vt vu
  | _ => None
  end.

Definition value_compare (eager : bool) (Σ : E.global_declarations) (universes : template_universe_comparison)
    (fuel : nat) (Γ : E.context) (A : T.term) (s : sort) (t u : T.term) : option bool :=
  if template_syntax_equal fuel t u then Some true else
  if Sort.is_sprop s then Some true else
  match value_load eager fuel Σ Γ A t u with
  | Some L => value_run universes fuel s L
  | None => None
  end.

(** The kernel's lazy δ, and the δ-eager variant (plan WP-V1 (b)). *)
Definition isconv_template_direct_value := value_compare false.
Definition isconv_template_direct_value_eager := value_compare true.
