(* Distributed under the terms of the MIT license. *)
(** * ValueEngineView.v — [ValueSpec.VALUE_ENGINE]'s [view], on the instance (WP-V1)

    PROTOTYPE, definitions only.  [ValueEngine.vview] reads a value as the
    kernel's [(fterm, stack)] with il2-shaped frames (code + environment);
    [view] here is the same reading in the spec's types ([vhead]/[vframe]
    of [ValueSpec], Part A): every child is a VALUE, a closure of [k]
    arguments is a [Tclos] of a [k]-fold λ-nest over the code (domains
    [Irel 0]: [apply] binds a nest without reading its domains), a
    closure of [0] arguments is the suspension of the code.

    Known approximations (spec v6 is being revised, VALUE_PLAN WP-V1
    notes): a branch context with let-bindings is read as a closure of all
    its binders (the instance binds lets by [bind_ctx], not as arguments);
    a cofixpoint head is [HCoFix [] idx] (its block is the first frame's
    arguments, ValueEngine's encoding); an unreadable value ([VOther]: fuel,
    a λ under a non-λ, ...) is [HCoFix [] 0], a head every comparison
    declines. *)

From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Template Require Import Ast TemplateBasicAst.
From IL2 Require Import IL ILRed ILMachine ILLazyMachine.
From MetaRocq.Lazy Require Import LazyFront ValueSpec ValueEngine.
Import ListNotations.

Definition anon : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.

Fixpoint nlams (k : nat) (b : il) : il := match k with 0 => b | S k => Ilam anon (Irel 0) (nlams k b) end.

(** A closure of [k] arguments over [b] in [env]. *)
Definition vclos (P : vprog) (k : nat) (b : il) (env : list tvalue) : tvalue :=
  match k with 0 => vthunk P view_depth b env | _ => Tclos (nlams k b) env end.

Definition spec_case (P : vprog) (ci : cinfo) (pars : list il) (pr : il)
    (brs : list (list (aname * option il) * il)) (env : list tvalue)
  : case_info * Instance.t * list tvalue * option (list tvalue) * tvalue * list (list aname * tvalue) :=
  let tb := vp_tb P in
  let '(u, o) := tb_inst_of tb (ci_inst_i ci) in
  let vs := map (fun c => vthunk P view_depth c env) pars in
  let '(params, inv) :=
    match o with
    | Some m => let k := #|vs| - m in (firstn k vs, Some (skipn k vs))
    | None => (vs, None)
    end in
  ({| ci_ind := fst (tb_ind_of tb (ci_ind_i ci)); ci_npar := ci_npar_i ci; ci_relevance := ci_rel_i ci |},
   u, params, inv, vclos P #|ci_pnames ci| pr env,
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
      let '(ci', u, params, inv, pred, brs') := spec_case P ci pars pr brs env in
      HCase ci' u params inv pred sc brs'
  | VProjCoFix p sc => HProjCoFix (tb_proj_of (vp_tb P) p) sc
  | VOther => HCoFix [] 0
  end.

Definition spec_frame (P : vprog) (F : vfr) : vframe tvalue :=
  match F with
  | VFApp args => FApp args
  | VFCase ci pars pr brs env =>
      let '(ci', u, params, inv, pred, brs') := spec_case P ci pars pr brs env in
      FCase ci' u params inv pred brs'
  | VFProj p => FProj (tb_proj_of (vp_tb P) p)
  | VFFix fp => FFix fp
  end.

Definition view (P : prog) (v : value) : vhead value * list (vframe value) :=
  let '(h, K) := vview P v in (spec_head P h, map (spec_frame P) K).

(** The eager-δ load (the plan's δ-eager knob, ValueEngine's header). *)
Definition load_eager (n : nat) (Σ : E.global_declarations) (Γ : E.context) (goals : list T.term)
  : option (prog * list value) := vload true n Σ Γ goals.
