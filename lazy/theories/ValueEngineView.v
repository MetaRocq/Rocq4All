(* Distributed under the terms of the MIT license. *)
(** * ValueEngineView.v — the engine's operations in [VALUE_ENGINE]'s shapes (spec v6.1; WP-V1)

    PROTOTYPE, definitions only.  [VALUE_OPS] is [ValueSpec.VALUE_ENGINE]
    without its invariant and clauses (the operations only); the modules
    [LazyValueOps] (values built at δ off, the kernel's lazy δ: [unfold1]
    is ONE δ-off step at the blocking atom), [EagerValueOps] (values built
    at δ on: [unfold1] only unfolds a cofixpoint under a projection) and
    the prototype extension [LazyOnValueOps] (values at δ off, [unfold1]
    the kernel's FULL weak head at δ on from the blocking atom,
    [ValueEngine.vunfold_on]) are the instances the proof WPs ascribe to
    [VALUE_ENGINE] (V3) and the benchmarks run V4's block on.

    [view] reads [ValueEngine.vview] in the spec's types: every child is a
    value; a closure of [k] arguments is a [Tclos] of a [k]-fold λ-nest
    over the code (domains [Irel 0]: [apply] binds a nest without reading
    its domains), a closure of [0] arguments the suspension of the code;
    a case's predicate names are the code's [ci_pnames].  Approximations
    (listed in VALUE_PLAN's WP-V1 notes): a branch context with lets is
    read as a closure of all its binders; a cofixpoint head is [HCoFix []
    idx] with its block in the first frame's arguments (B1's encoding); an
    unreadable value is [HCoFix [] 0] (every comparison declines it). *)

From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Template Require Import Ast TemplateBasicAst.
From IL2 Require Import IL ILRed ILMachine Thunk ILLazyMachine.
From MetaRocq.Lazy Require Import LazyFront ValueSpec ValueEngine.
Import ListNotations.

Local Notation "'let*' x ':=' a 'in' b" :=
  (match a with Some x => b | None => None end) (at level 10, x pattern, a at level 100, b at level 200).

Definition anon : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.

Fixpoint nlams (k : nat) (b : il) : il := match k with 0 => b | S k => Ilam anon (Irel 0) (nlams k b) end.

(** A closure of [k] arguments over [b] in [env]. *)
Definition vclos (P : vprog) (k : nat) (b : il) (env : list tvalue) : tvalue :=
  match k with 0 => vthunk P view_depth b env | _ => Tclos (nlams k b) env end.

Definition spec_case (P : vprog) (ci : cinfo) (pars : list il) (pr : il)
    (brs : list (list (aname * option il) * il)) (env : list tvalue)
  : case_info * Instance.t * list tvalue * option (list tvalue) * list aname * tvalue * list (list aname * tvalue) :=
  let tb := vp_tb P in
  let '(u, o) := tb_inst_of tb (ci_inst_i ci) in
  let vs := map (fun c => vthunk P view_depth c env) pars in
  let '(params, inv) :=
    match o with
    | Some m => let k := #|vs| - m in (firstn k vs, Some (skipn k vs))
    | None => (vs, None)
    end in
  ({| ci_ind := fst (tb_ind_of tb (ci_ind_i ci)); ci_npar := ci_npar_i ci; ci_relevance := ci_rel_i ci |},
   u, params, inv, ci_pnames ci, vclos P #|ci_pnames ci| pr env,
   map (fun br => (map fst (fst br), vclos P #|fst br| (snd br) env)) brs).

Definition spec_head (P : vprog) (h : vhd) : vhead tvalue :=
  match h with
  | VSort s _ => HSort s
  | VProd na A B => HProd na A B
  | VLam fn =>
      match fn with
      | Tclos (Ilam na A _) rho => HLambda na (vthunk P view_depth A rho) fn
      | _ => HLambda anon Tbot fn
      end
  | VInd i u _ => HInd i u
  | VCtor r => let '(i, k, u) := tb_ctor_of (vp_tb P) r in HConstruct i k u
  | VLevel l _ => HLevel l
  | VConst c u _ => HConst c u
  | VFix mfix rho i =>
      HFix (map (fun d => (fd_name d, vthunk P view_depth (fd_type d) rho, fd_rarg d,
                           vclos P #|mfix| (fd_body d) rho)) mfix) i
  | VCoFix _ i _ => HCoFix [] i
  | VCase ci pars pr sc brs env =>
      let '(ci', u, params, inv, pn, pred, brs') := spec_case P ci pars pr brs env in
      HCase ci' u params inv pn pred sc brs'
  | VProjCoFix _ _ | VOther => HCoFix [] 0
  end.

Definition spec_frame (P : vprog) (F : vfr) : vframe tvalue :=
  match F with
  | VFApp args => FApp args
  | VFCase ci pars pr brs env =>
      let '(ci', u, params, inv, pn, pred, brs') := spec_case P ci pars pr brs env in
      FCase ci' u params inv pn pred brs'
  | VFProj p => FProj (tb_proj_of (vp_tb P) p)
  | VFFix fp => FFix fp
  end.

(** A projection of a cofixpoint (the step [unfold1] takes) reads as the
    cofixpoint's head under its arguments and the projection frame. *)
Definition view (P : vprog) (v : tvalue) : vhead tvalue * list (vframe tvalue) :=
  match vview P v with
  | (VProjCoFix p sc, K) =>
      let '(h', K') := vview P sc in
      (spec_head P h', map (spec_frame P) K' ++ FProj (tb_proj_of (vp_tb P) p) :: map (spec_frame P) K)
  | (h, K) => (spec_head P h, map (spec_frame P) K)
  end.

Definition head (P : vprog) (v : tvalue) : tvalue := head_value (fst (vview P v)).

(** The cofixpoint under a projection unfolded ([template_whnf]'s
    projection rule): the encoding's body of the component applied to the
    block's components, the projection re-run on it, the frames above it
    re-run ([vplug]). *)
Definition vcofix_unfold (n : nat) (P : vprog) (p : gidx) (sc : tvalue) : option tvalue :=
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

Definition cofix_step (n : nat) (P : vprog) (v : tvalue) : option (option tvalue) :=
  match vview P v with
  | (VProjCoFix p sc, K) =>
      match vcofix_unfold n P p sc with
      | Some h => let w := vplug n P K h in if is_bot w then None else Some (Some w)
      | None => Some None
      end
  | _ => Some None
  end.

(** [unfold1] (v6.1): a δ step, else a cofixpoint under a projection,
    else rigid ([Some None]).  [step] is the δ step of the mode. *)
Definition unfold1_with (step : nat -> vprog -> tvalue -> option tvalue)
    (n : nat) (P : vprog) (v : tvalue) : option (option tvalue) :=
  let w := force_val v in
  if is_bot w then None else
  match step n P w with
  | Some w' => if is_bot w' then None else Some (Some w')
  | None => cofix_step n P w
  end.

(** [plug] on the spec's frames (re-run); a case frame cannot be re-run
    from values (its code is gone): declined (only the singleton step,
    which V4's block does not take, plugs). *)
Fixpoint splug (n : nat) (P : vprog) (K : list (vframe tvalue)) (h : tvalue) : option tvalue :=
  match K with
  | [] => let w := force_val h in if is_bot w then None else Some w
  | FApp args :: K => splug n P K (vapply P n h args)
  | FProj p :: K => splug n P K (veval P n (Iproj (tb_proj (vp_tb P) p) (Irel 0)) [h])
  | FFix (Tpap fn pre true) :: K => splug n P K (vapply P n fn (pre ++ [h]))
  | _ :: _ => None
  end.

Module Type VALUE_OPS.
Parameter prog : Type.
Parameter value : Type.
Parameter load : nat -> E.global_declarations -> E.context -> list T.term -> option (prog * list value).
Parameter inject : prog -> nat -> list value -> T.term -> option value.
Parameter fresh : prog -> nat -> value.
Parameter whnf : nat -> prog -> value -> option value.
Parameter apply : nat -> prog -> value -> list value -> option value.
Parameter unfold1 : nat -> prog -> value -> option (option value).
Parameter view : prog -> value -> vhead value * list (vframe value).
Parameter head : prog -> value -> value.
Parameter plug : nat -> prog -> list (vframe value) -> value -> option value.
Parameter fast : prog -> value -> value -> bool.
Parameter decode : prog -> nat -> value -> option T.term.
End VALUE_OPS.

Module LazyValueOps <: VALUE_OPS.
Definition prog := vprog.
Definition value := tvalue.
Definition load (n : nat) (Σ : E.global_declarations) (Γ : E.context) (goals : list T.term)
  : option (prog * list value) := vload false n Σ Γ goals.
Definition inject (P : prog) (d : nat) (env : list value) (t : T.term) : option value := vinject_at P view_depth d env t.
Definition fresh : prog -> nat -> value := vfresh.
Definition whnf (n : nat) (P : prog) (v : value) : option value := vwhnf false n P v.
Definition apply (n : nat) (P : prog) (v : value) (args : list value) : option value :=
  let w := vapply P n v args in if is_bot w then None else Some w.
Definition unfold1 : nat -> prog -> value -> option (option value) := unfold1_with vunfold1.
Definition view : prog -> value -> vhead value * list (vframe value) := view.
Definition head : prog -> value -> value := head.
Definition plug : nat -> prog -> list (vframe value) -> value -> option value := splug.
Definition fast (P : prog) (v w : value) : bool := vfast_eq view_depth v w.
Definition decode : prog -> nat -> value -> option T.term := vdecode.
End LazyValueOps.

(** The eager module differs in [load] only (the mode is the program's:
    [vunfold1] declines on an eager program).  [Include] cannot override a
    field, so the eager module is written out. *)
Module EagerValueOps <: VALUE_OPS.
Definition prog := vprog.
Definition value := tvalue.
Definition load (n : nat) (Σ : E.global_declarations) (Γ : E.context) (goals : list T.term)
  : option (prog * list value) := vload true n Σ Γ goals.
Definition inject := LazyValueOps.inject.
Definition fresh := LazyValueOps.fresh.
Definition whnf := LazyValueOps.whnf.
Definition apply := LazyValueOps.apply.
Definition unfold1 := LazyValueOps.unfold1.
Definition view := LazyValueOps.view.
Definition head := LazyValueOps.head.
Definition plug := LazyValueOps.plug.
Definition fast := LazyValueOps.fast.
Definition decode := LazyValueOps.decode.
End EagerValueOps.

(** Prototype extension (not the kernel's flex/flex discipline): every δ
    step is the full δ-on weak head from the blocking atom. *)
Module LazyOnValueOps <: VALUE_OPS.
Definition prog := vprog.
Definition value := tvalue.
Definition load := LazyValueOps.load.
Definition inject := LazyValueOps.inject.
Definition fresh := LazyValueOps.fresh.
Definition whnf := LazyValueOps.whnf.
Definition apply := LazyValueOps.apply.
Definition unfold1 : nat -> prog -> value -> option (option value) := unfold1_with vunfold_on.
Definition view := LazyValueOps.view.
Definition head := LazyValueOps.head.
Definition plug := LazyValueOps.plug.
Definition fast := LazyValueOps.fast.
Definition decode := LazyValueOps.decode.
End LazyOnValueOps.

(** WP-V6a S0 (PROTOTYPE ablation): [unfold1] as the full weak head from
    the blocking atom, δ off without zipper / δ off with the frame zipper
    / δ on, looped (ValueEngine.v, [vunfold_off_loop] etc.). *)

Module LazyOffLoopValueOps <: VALUE_OPS.
Definition prog := vprog.
Definition value := tvalue.
Definition load := LazyValueOps.load.
Definition inject := LazyValueOps.inject.
Definition fresh := LazyValueOps.fresh.
Definition whnf := LazyValueOps.whnf.
Definition apply := LazyValueOps.apply.
Definition unfold1 : nat -> prog -> value -> option (option value) := unfold1_with vunfold_off_loop.
Definition view := LazyValueOps.view.
Definition head := LazyValueOps.head.
Definition plug := LazyValueOps.plug.
Definition fast := LazyValueOps.fast.
Definition decode := LazyValueOps.decode.
End LazyOffLoopValueOps.

Module LazyOffZValueOps <: VALUE_OPS.
Definition prog := vprog.
Definition value := tvalue.
Definition load := LazyValueOps.load.
Definition inject := LazyValueOps.inject.
Definition fresh := LazyValueOps.fresh.
Definition whnf := LazyValueOps.whnf.
Definition apply := LazyValueOps.apply.
Definition unfold1 : nat -> prog -> value -> option (option value) := unfold1_with vunfold_offz.
Definition view := LazyValueOps.view.
Definition head := LazyValueOps.head.
Definition plug := LazyValueOps.plug.
Definition fast := LazyValueOps.fast.
Definition decode := LazyValueOps.decode.
End LazyOffZValueOps.

Module LazyOnLoopValueOps <: VALUE_OPS.
Definition prog := vprog.
Definition value := tvalue.
Definition load := LazyValueOps.load.
Definition inject := LazyValueOps.inject.
Definition fresh := LazyValueOps.fresh.
Definition whnf := LazyValueOps.whnf.
Definition apply := LazyValueOps.apply.
Definition unfold1 : nat -> prog -> value -> option (option value) := unfold1_with vunfold_on_loop.
Definition view := LazyValueOps.view.
Definition head := LazyValueOps.head.
Definition plug := LazyValueOps.plug.
Definition fast := LazyValueOps.fast.
Definition decode := LazyValueOps.decode.
End LazyOnLoopValueOps.
