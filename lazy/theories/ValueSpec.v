(* Distributed under the terms of the MIT license. *)
(** * ValueSpec.v — the VALUE-LEVEL interface of the lazy engine (spec v5)

    Sits next to [EngineSpec.v] (v4, the term-level [LAZY_ENGINE], which
    stays as reviewed); it does not replace it.  Why a second interface
    (the M1 numbers, `lazy/bench/RESULTS.md` on branch `lp-B2`): behind
    the term-level driver every layer of a value pays a front end, a run
    and a readback, O(n) per layer and O(n²) per value, so the engine that
    reduces [mul30] in 0.85 ms standalone takes 1051 ms behind the driver
    (the old driver: 8.6 ms).  The decision (user, 2026-10-20): ONE
    representation.  The environment and the goals are translated once
    ([load]); the driver compares MACHINE VALUES; nothing is read back at
    run time.  [decode] exists only here, as the semantics the clauses are
    stated against.

    References the interface follows, clause by clause (both are hard
    constraints of the design; every departure is listed at the end):
    - Rocq's kernel, `kernel/conversion.ml` and `kernel/cClosure.ml`:
      [whnf] is `whd_stack` (`cClosure.ml:2198`) at `betaiotazeta` with δ
      OFF ([delta = false], `conversion.ml:387-389`) or at `all` with δ ON
      ([delta = true], `conversion.ml:586-589`, "conversion to a rigid
      term implies full weak-head reduction"); [unfold1] is
      `unfold_ref_with_args` + `whd_stack` (`cClosure.ml:2228`,
      `conversion.ml:453-481`, one δ step at the head, decided AFTER the
      heads were compared); [view] is the `(fterm, stack)` pair `eqwhnf`
      matches on (`conversion.ml:393`; `fterm`, `cClosure.ml:83-106`;
      `stack_member`, `:199-209`); [fresh] is the `FRel 1` under
      `el_lift` that `eta_expand_stack` and the λ/Π cases push
      (`cClosure.ml:818-828`, `conversion.ml:537-580`); [apply] is
      `get_args`/`usubs_cons` (β, `cClosure.ml:798-816`) and the
      `mk_clos (usubs_lift e) c2` of the Π case; [inject] is `mk_clos`
      (`cClosure.ml:327`) on a term of the environment (a declared type,
      `inductive_subst`, `get_branch`); [plug] is `zip` (`cClosure.ml:686`)
      when the driver puts a stepped head back under its frames.
    - il2's tree machine, moved as is in WP-A1/A2 (`lazy/il2/`): the
      value type is [ILLazyMachine.tvalue] (`:67-103`; closures, paps,
      fixpoints, thunks with ghost code+environment, blocks, products,
      accumulators = the kernel's stacks nested inside the value,
      `Taccu (TAswitch …)`/`TAproj`/`TAfix`); [whnf] is
      [ILLazyMachine.whnf]/[apply]/[eval] (`:283-563`) at flags
      [ILRed.flags] with [f_delta] per atom; [decode] is the weak-head
      readback [LazyReadback.trbw] (`tdec`, `ILLazyDecode.v:30`) followed
      by [il_to_tterm], exactly what WP-D3/D4 proved sound; [fresh] is
      il2's fresh-variable accumulator `Taccu (TAid (base+k)) []`
      (`ILLazyRbSound`, the strong readback; il2's goal-C design, DESIGN.md
      §43 / PLAN-verify-conversion.md §3.2 "fresh variables/ctx_coh").
      il2's measured prototype of this very design (architecture B,
      `rocq-conv/kernel/il2proto.ml`, 0.48–1.18x of Rocq's kernel on whole
      libraries, RC0 packet) is the executable model of every operation.

    What the driver's proofs consume from these clauses: exactly what they
    consume from [LAZY_ENGINE] today, with the term boundary replaced by
    [decode]: the ORIGIN certificate of every head exposure (VL1, the
    analogue of L1 = `template_whnf_origin`), fuel independence (VL2 = L2)
    and totality under [SN] (VL3 = L3), plus the decode equations of the
    constructors the driver reads (VL4–VL8), each a [tdec] clause.

    Layout: the view types (A), the module type with its clauses (B), the
    departures from the two references (C). *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICLiftSubst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalInjectivity.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Lazy Require Import EngineSpec.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** ** Part A — the head view

    The kernel's `fterm` cases that `eqwhnf` distinguishes
    (`conversion.ml:393-797`), with the children as VALUES; the frames are
    the kernel's `stack_member`s (`cClosure.ml:199-209`; `Zshift`/`Zupdate`
    have no counterpart: values carry no lifts, and sharing is the thunk's).
    il2 nests the frames inside accumulators ([Taccu (TAswitch ci pars pr
    sc brs env) args] is `(head of sc, stack of sc ++ [Zcase; Zapp args])`);
    [view] flattens them, outermost frame LAST as `zip` consumes them. *)

Section View.
Context (value : Type).

Inductive vhead : Type :=
| HSort (s : sort)
  (** `FAtom (Sort s)`; il2: an [ASort] atom *)
| HProd (na : aname) (dom : value) (cod : value)
  (** `FProd (na, dom, cod, e)`; il2: [Tprod na vA (Tclos …)]; [cod] is a
      closure of one argument: [apply cod [x]] is the codomain at [x] *)
| HLambda (na : aname) (dom : value) (body : value)
  (** `FLambda`; il2: [Tclos (Ilam na A b) rho]; [body] a closure of one
      argument, as [cod] *)
| HInd (i : inductive) (u : Instance.t)
  (** `FInd`; il2: an [AInd] atom *)
| HConstruct (i : inductive) (k : nat) (u : Instance.t)
  (** `FConstruct` (its arguments are an [FApp] frame); il2: [Tblock]
      and [Taccu (TActor r)] *)
| HLevel (l : nat)
  (** `FRel`, as a de Bruijn LEVEL: the [l]-th binder of the context
      counted from the bottom; il2: [Taccu (TAid g) []] for a hypothesis
      atom or a fresh variable *)
| HConst (c : kername) (u : Instance.t)
  (** `FFlex (ConstKey …)`: a constant not unfolded (δ off, or no body);
      il2: [Taccu (TAid g)] with [g] a constant's atom *)
| HFix (mfix : list (aname * value * nat * value)) (idx : nat)
  (** `FFix` with the stack (the arguments are an [FApp] frame): each
      component's name, type (a value), recursive index and body (a
      closure of [#|mfix|] arguments, the block's binders); il2: [Tfix]
      and the under-applied [Tpap (Tfix …)] *)
| HCoFix (mfix : list (aname * value * nat * value)) (idx : nat)
  (** `FCoFix`; il2: the inert cofixpoint encoding of WP-B1 (Q2) *)
| HCase (ci : case_info) (u : Instance.t) (pars : list value)
    (pinv : option (list value)) (pred : value) (c : value)
    (brs : list (list aname * value))
  (** the two driver heads of [whne_s] ([ws_case_irrel]: a case on an
      IRRELEVANT inductive, which the engine never reduces) and nothing
      else: a case on a relevant inductive is an [FCase] frame on its
      scrutinee's head.  [pred] is a closure of [#|pcontext|] arguments
      (the return clause under its context), each branch a closure of its
      context's length; il2: a frozen [TAswitch] *)
| HProjCoFix (p : projection) (c : value)
  (** the other driver head ([ws_proj_cofix]): a projection of an
      applied cofixpoint, left to the driver's step (plan §10, Q2) *).

Inductive vframe : Type :=
| FApp (args : list value)
  (** `Zapp` *)
| FCase (ci : case_info) (u : Instance.t) (pars : list value)
    (pinv : option (list value)) (pred : value) (brs : list (list aname * value))
  (** `ZcaseT (ci, u, pms, p, br, e)` with the closures built, as
      `convert_stacks` builds them (`conversion.ml:838-854`); il2:
      [TAswitch] on a RELEVANT inductive *)
| FProj (p : projection)
  (** `Zproj` *)
| FFix (fixapp : value)
  (** `Zfix (fx, par)`: the fixpoint applied to the arguments before the
      recursive one, as one value ([fixapp]); the hole is the recursive
      argument; il2: [TAfix recarg (Tpap (Tfix …) before true)] *).

(** The frames' and heads' meaning, given the children's.  [decodes] is
    the pointwise [decode]; a closure of [k] arguments decodes to the
    λ-nest of its [k] binders (the [strip_lams] below reads the body:
    binder names and domains are the frame's own). *)
Fixpoint strip_lams (k : nat) (t : Ast.term) : option Ast.term :=
  match k with
  | 0 => Some t
  | S k => match t with Ast.tLambda _ _ b => strip_lams k b | _ => None end
  end.

End View.
Arguments HSort {value}. Arguments HProd {value}. Arguments HLambda {value}.
Arguments HInd {value}. Arguments HConstruct {value}. Arguments HLevel {value}.
Arguments HConst {value}. Arguments HFix {value}. Arguments HCoFix {value}.
Arguments HCase {value}. Arguments HProjCoFix {value}.
Arguments FApp {value}. Arguments FCase {value}. Arguments FProj {value}. Arguments FFix {value}.

(** ** Part B — the value-level engine *)

Module Type VALUE_ENGINE.

(** The loaded program (tables, the δ closure of the environment, the
    global slots) and the machine values.  Instance: [LazyFront.lazy_prog]
    extended by the level base, and [ILLazyMachine.tvalue]. *)
Parameter prog : Type.
Parameter value : Type.

(** VL0a.  [load n Σ Γ goals]: the environment and the goals translated
    ONCE per conversion problem; [None] on untyped shapes or the closure
    bound (as [LAZY_ENGINE.reduce]'s front end).  Every hypothesis of [Γ]
    is a level (bottom-up), a let-bound one with its body as the atom's δ
    body (the kernel's `RelKey`; il2's hypothesis atoms of WP-B1 renumbered
    bottom-up).  Instance: [LazyFront.lazy_front] over the goal list. *)
Parameter load : nat -> Ast.Env.global_declarations -> Ast.Env.context ->
  list Ast.term -> option (prog * list value).

(** VL0b.  [inject P d env t]: a term of the environment (a declared type,
    a constructor's or projection's type) closed by [env] for its [#|env|]
    free indices, at depth [d] (kernel: `mk_clos (usubs_consv env e) t`);
    [None] when [t] has a leaf the program does not know.  il2: [trans_at]
    at depth [#|env|] and a thunk [Tthunk (None, code, env)]. *)
Parameter inject : prog -> nat -> list value -> Ast.term -> option value.

(** [fresh P d]: the variable of the binder entered at depth [d] (kernel:
    `FRel 1` under `el_lift`; il2: `Taccu (TAid (base + k)) []`). *)
Parameter fresh : prog -> nat -> value.

(** VL1.  [whnf delta n P v]: weak-head normal form of a value at depth
    fuel [n] (kernel: `whd_stack` at `betaiotazeta` when [delta = false],
    at `all` when [delta = true]; il2: [ILLazyMachine.whnf] at flags
    [lazy_flags] with [f_delta] masked by [delta]).  [None] on fuel only. *)
Parameter whnf : bool -> nat -> prog -> value -> option value.

(** [apply n P v args]: the value applied (kernel: β through `get_args`,
    the Π codomain through `mk_clos (usubs_lift e)`; il2: [apply]).  The
    result is a value, not necessarily a weak head. *)
Parameter apply : nat -> prog -> value -> list value -> option value.

(** [unfold1 n P v]: ONE δ step at the blocking position of a neutral
    value (a constant or a let-bound level at the head of the spine, under
    the frames), then weak head at δ off (kernel: `unfold_ref_with_args`
    then `whd_stack` at `betaiotazeta`, `conversion.ml:453-481`; il2: the
    prototype's `unfold`/`unfold_in`, `il2proto.ml:970-1006`).  [None]:
    nothing to unfold (an opaque constant, an assumption, a rigid head),
    or fuel. *)
Parameter unfold1 : nat -> prog -> value -> option value.

(** [view P v]: the head and the frames of a weak-head value (kernel:
    the `(fterm, stack)` pair; il2: the accumulator nest flattened).  Only
    meaningful on an answer of [whnf]. *)
Parameter view : prog -> value -> vhead value * list (vframe value).

(** [plug n P K v]: the frames put back on a new head and re-run (kernel:
    `zip`, then the `knr` rows of the frames; il2: the prototype's
    `refresh`, `il2proto.ml:916-932`).  Used by the driver's own steps
    only (the singleton ι of an irrelevant case, the cofixpoint under a
    projection), as [TemplateConversionEngine.engine_plug]. *)
Parameter plug : nat -> prog -> list (vframe value) -> value -> option value.

(** [decode P d v]: the SEMANTICS — the erased term a value stands for, at
    context depth [d] (a level [l] reads back as [tRel (d - 1 - l)]).
    Never called at run time.  il2: [LazyReadback.trbw] then
    [il_to_tterm] with the level clause. *)
Parameter decode : prog -> nat -> value -> option Ast.term.

Definition decodes (P : prog) (d : nat) (vs : list value) : option (list Ast.term) :=
  monad_map (decode P d) vs.

(** The meaning of a view, from the meaning of its children.  A closure
    of [k] arguments means its λ-nest; [strip_lams] reads the body. *)
Definition decode_closure (P : prog) (d k : nat) (v : value) : option Ast.term :=
  match decode P d v with Some t => strip_lams k t | None => None end.

Definition decode_branches (P : prog) (d : nat) (brs : list (list aname * value))
  : option (list (Ast.branch Ast.term)) :=
  monad_map (fun '(names, b) =>
    match decode_closure P d #|names| b with
    | Some body => Some {| Ast.bcontext := names; Ast.bbody := body |}
    | None => None
    end) brs.

Definition decode_case (P : prog) (d : nat) (ci : case_info) (u : Instance.t)
  (pars : list value) (pinv : option (list value)) (pred : value)
  (c : Ast.term) (brs : list (list aname * value)) : option Ast.term :=
  match decodes P d pars, decode P d pred, decode_branches P d brs with
  | Some pars', Some pred', Some brs' =>
    (* the predicate closure's arity is its own: [strip_lams] on the whole
       nest; the instance's names are not compared by the driver *)
    let pinv' := match pinv with Some l => decodes P d l | None => Some [] end in
    match pinv' with
    | Some pinv'' =>
      Some (Ast.tCase ci {| Ast.pparams := pars'; Ast.puinst := u; Ast.pcontext := [];
                            Ast.preturn := pred'; Ast.pinvert := option_map (fun _ => pinv'') pinv |}
              c brs')
    | None => None
    end
  | _, _, _ => None
  end.

Definition decode_fix (P : prog) (d : nat) (mfix : list (aname * value * nat * value))
  : option (TemplateBasicAst.mfixpoint Ast.term) :=
  monad_map (fun '(na, ty, rarg, body) =>
    match decode P d ty, decode_closure P d #|mfix| body with
    | Some ty', Some body' =>
      Some {| TemplateBasicAst.dname := na; TemplateBasicAst.dtype := ty';
              TemplateBasicAst.dbody := body'; TemplateBasicAst.rarg := rarg |}
    | _, _ => None
    end) mfix.

Definition decode_head (P : prog) (d : nat) (h : vhead value) : option Ast.term :=
  match h with
  | HSort s => Some (Ast.tSort s)
  | HProd na dom cod =>
    match decode P d dom, decode_closure P d 1 cod with
    | Some A, Some B => Some (Ast.tProd na A B) | _, _ => None end
  | HLambda na dom body =>
    match decode P d dom, decode_closure P d 1 body with
    | Some A, Some b => Some (Ast.tLambda na A b) | _, _ => None end
  | HInd i u => Some (Ast.tInd i u)
  | HConstruct i k u => Some (Ast.tConstruct i k u)
  | HLevel l => if Nat.ltb l d then Some (Ast.tRel (d - 1 - l)) else None
  | HConst c u => Some (Ast.tConst c u)
  | HFix mfix idx => option_map (fun m => Ast.tFix m idx) (decode_fix P d mfix)
  | HCoFix mfix idx => option_map (fun m => Ast.tCoFix m idx) (decode_fix P d mfix)
  | HCase ci u pars pinv pred c brs =>
    match decode P d c with Some c' => decode_case P d ci u pars pinv pred c' brs | None => None end
  | HProjCoFix p c => option_map (Ast.tProj p) (decode P d c)
  end.

Definition decode_frame (P : prog) (d : nat) (F : vframe value) (x : Ast.term) : option Ast.term :=
  match F with
  | FApp args => option_map (Ast.mkApps x) (decodes P d args)
  | FCase ci u pars pinv pred brs => decode_case P d ci u pars pinv pred x brs
  | FProj p => Some (Ast.tProj p x)
  | FFix fixapp => option_map (fun f => Ast.mkApps f [x]) (decode P d fixapp)
  end.

(** Innermost frame first, as the kernel's `zip`. *)
Fixpoint decode_frames (P : prog) (d : nat) (K : list (vframe value)) (x : Ast.term) : option Ast.term :=
  match K with
  | [] => Some x
  | F :: K => match decode_frame P d F x with Some y => decode_frames P d K y | None => None end
  end.

Section Spec.
Context {cf : checker_flags} {Σ : global_env_ext}
  {declarations : Ast.Env.global_declarations}.

(** The premises are written into each clause ([EngineSpec]'s lesson:
    an [Axiom] in a Section keeps only the section variables it
    mentions). *)
Definition spec_env : Type :=
  wf Σ × Property1 Σ ×
  (trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).

(** "[v] is the value of the annotated term [t] at depth [d]": the one
    relation every clause is stated with.  Depth [d] is the length of the
    driver's whole context [Γ ,,, Δ] ([Γ] loaded, [Δ] the binders entered
    with [fresh]). *)
Definition means (P : prog) (d : nat) (v : value) (t : term) : Prop :=
  decode P d v = Some (trans t).

(** The ORIGIN certificate on values: the result is the value of an
    annotated term convertible to [t] (the analogue of
    [template_whnf_origin] / L1 without the [whnf_s] part). *)
Definition origin (P : prog) (Γ : context) (t : term) (A : term) (v' : value) : Type :=
  ∑ u, means P #|Γ| v' u × cumulSpec0 typing Σ Γ Conv t u A.

(** Weak-head normal modulo δ: [whnf_s], or a defined constant at the
    bottom of the neutral spine — what `whd_stack` at `betaiotazeta`
    guarantees (the kernel compares such heads first and unfolds only on
    mismatch, `conversion.ml:440-481`). *)
Inductive flex_head (Γ : context) : term -> Type :=
| fh_const c u decl body :
    declared_constant Σ c decl -> decl.(cst_body) = Some body -> flex_head Γ (tConst c u)
| fh_rel i decl body :
    nth_error Γ i = Some decl -> decl.(decl_body) = Some body -> flex_head Γ (tRel i)
| fh_app na sA sB A B f a : flex_head Γ f -> flex_head Γ (tApp na sA sB A B f a)
| fh_case ci p c brs : flex_head Γ c -> flex_head Γ (tCase ci p c brs)
| fh_proj p u pars s c : flex_head Γ c -> flex_head Γ (tProj p u pars s c)
| fh_fix mfix idx args narg fn a :
    unfold_fix mfix idx = Some (narg, fn) -> nth_error (map aa_arg args) narg = Some a ->
    flex_head Γ a -> flex_head Γ (mkApps (tFix mfix idx) args).

Definition whnf_d (delta : bool) (Γ : context) (u : term) : Type :=
  if delta then whnf_s Σ Γ u else (whnf_s Σ Γ u + flex_head Γ u).

(** VL0a.  What [load] means: each goal's value at depth [#|Γ|] is the
    goal.  Why the driver needs it: it is the only entry point; the
    verdict theorems start from the quoted problem.  Kernel: `inject`
    (`cClosure.ml:346`).  il2: [LazyFrontFacts]/[LazyFrontOk] (WP-D2,
    [front_ok]) and D3's [il_to_tterm_strip_trans]; the goals' closedness
    by [pfrag_typed] (D4).  Gap: the level numbering of hypotheses (a
    renaming of WP-B1's [AHyp]). *)
Axiom load_means : spec_env -> forall n Γ ts P vs,
  load n declarations (trans_local Γ) (map trans ts) = Some (P, vs) ->
  Forall2 (fun v t => means P #|Γ| v t) vs ts.

(** VL0b.  [inject]'s meaning: the term under the substitution of the
    environment's meanings (kernel: `mk_clos` + `subst_constr`,
    `cClosure.ml:475`; il2: [tdec]'s [td_thunk] clause, [dsubst]).  Why
    the driver needs it: declared types of constants, constructors, record
    projections and inductive telescopes are compared and instantiated
    ([template_compare_telescope], [template_projection_type],
    [template_infer_step]).  Gap: [trans_at] at a positive depth with the
    leaves checked against the tables (D2's [tbl_mem]); [t] closed except
    for [env]. *)
Axiom inject_means : spec_env -> forall P d env ts t v,
  decodes P d env = Some (map trans ts) ->
  inject P d env (trans t) = Some v ->
  means P d v (subst0 ts t).

(** [fresh]'s meaning: the binder entered at depth [d] is [tRel 0] at
    depth [d+1] and [tRel k] at depth [d+1+k].  Kernel: `FRel 1` with
    `el_lift`/`reloc_rel`.  il2: `Taccu (TAid (base+k)) []` read back as
    a variable ([ILLazyRbSound]); here: a new clause of [il_to_tterm] for
    atoms at or above the table's size. *)
Axiom fresh_means : forall P d d',
  d < d' -> decode P d' (fresh P d) = Some (Ast.tRel (d' - 1 - d)).

(** VL1.  Origin and head exposure, the analogue of L1: on the value of
    a typed term, [whnf] answers the value of a convertible term that is
    weak-head normal ([delta = true]: [whnf_s], the driver's two heads
    excepted as in L1) or weak-head normal modulo δ ([delta = false]).
    Why the driver needs it: it is the whole interface to the verdict
    theorems (the heads it compares).  Kernel: `whd_stack`'s contract
    ("assumes that appr1 and appr2 are in whnf", `conversion.ml:392`).
    il2: [ILLazySound.whnf_sound] (`:1665`) → [trbw_sound] (D3) →
    [ired_trans] (D1) → [reds_origin] (C3) → [il_to_tterm_strip_trans]
    (D3) → [trbw_whnf_t] (D3) → [whnf_s_origin] (C3), the chain of
    [LazyEngineImpl.reduce_origin_proof] with the front end's facts
    replaced by [load]'s.  Gaps: (i) the chain at depth [d] with level
    atoms (a tables record [tb_d] whose hypothesis entries are the
    levels; [front_ok]'s leaf facts for atoms without a body), (ii)
    [delta = false]: [ired] is monotone in the flags, and D3's [ihnf]
    with the δ-off atoms gives [flex_head]. *)
Axiom whnf_origin : spec_env -> forall delta n P Γ t A v v',
  typing Σ Γ t A -> means P #|Γ| v t ->
  whnf delta n P v = Some v' ->
  ∥ ∑ u, means P #|Γ| v' u × cumulSpec0 typing Σ Γ Conv t u A × whnf_d delta Γ u ∥.

(** VL1b.  [apply]: the value of the application.  Why the driver needs
    it: η ([template_compare_step]'s product case applies both sides to
    [tRel 0]), the codomain at an argument ([template_apply_type],
    [template_compare_telescope]'s [subst0]), the recursive block's bodies
    under their binders, and the predicate and branches of a case under
    their contexts.  Kernel: `get_args` (β), `mk_clos (usubs_lift e) c2`.
    il2: [ILLazySound.apply_sound] (`:1651`, [ired] of [mkIApps T as]). *)
Axiom apply_means : spec_env -> forall n P Γ f args A v vs v',
  typing Σ Γ (mkApps f args) A -> means P #|Γ| v f ->
  Forall2 (fun v a => means P #|Γ| v a) vs (map aa_arg args) ->
  apply n P v vs = Some v' ->
  ∥ origin P Γ (mkApps f args) A v' ∥.

(** VL1c.  [unfold1]: one δ step, the result's head exposed at δ off.
    Why the driver needs it: lazy δ, the kernel's "compare, then unfold
    by the oracle" (`conversion.ml:451-481`): on typed terms a [Some
    false] is issued only when no side unfolds ([None] on both).
    Kernel: `unfold_ref_with_args` + `whd_stack`.  il2: [ih_delta]
    (`ILRed.v:170`) at the blocking position, then [whnf_sound] /
    [apply_sound] for the re-run frames; new executable code (the
    prototype's `unfold`, 40 lines) and its lemma. *)
Axiom unfold1_means : spec_env -> forall n P Γ t A v v',
  typing Σ Γ t A -> means P #|Γ| v t ->
  unfold1 n P v = Some v' ->
  ∥ ∑ u, means P #|Γ| v' u × cumulSpec0 typing Σ Γ Conv t u A × whnf_d false Γ u ∥.

(** VL1d.  [unfold1] declines only on a rigid or opaque head: on the
    value of a typed term whose head is a defined constant or let-bound
    variable, it answers.  Why the driver needs it: completeness of the
    lazy-δ loop ([Some false] after both sides declined is a rejection
    of two [whnf_s] terms, the case the term-level completeness proof
    already handles). *)
Axiom unfold1_progress : spec_env -> SN Σ -> forall P Γ t A v,
  typing Σ Γ t A -> means P #|Γ| v t -> flex_head Γ t ->
  exists n v', unfold1 n P v = Some v'.

(** VL4.  The view decodes the value: the frames applied to the head are
    the term (kernel: `term_of_process` = `term_of_fconstr ∘ zip`,
    `cClosure.ml:713`; il2: [tdec]'s clauses [td_accu], [tda_switch],
    [tda_proj], [tda_fix], [td_blk], [td_clos], [td_prod], [td_fix]).  Why
    the driver needs it: every comparison reads heads and children.  Gap:
    the flattening of the accumulator nest and the closures built for the
    case frame's predicate and branches (new definitions, equational
    lemmas on [trbw]). *)
Axiom view_means : forall P d v u h K,
  decode P d v = Some u ->
  view P v = (h, K) ->
  exists x, decode_head P d h = Some x /\ decode_frames P d K x = Some u.

(** VL4b.  A weak-head value's view is a head that is not a frame's
    redex: on the value of a [whnf_s] term the head is rigid or one of
    the two driver heads, and a [FCase] frame sits on a relevant inductive
    (what the driver reads to pick its own step).  Stated through the
    decode of VL4: the driver reasons on [u]'s shape ([whnf_s] inversion),
    so no separate clause is needed; recorded here for the record. *)

(** VL5.  [plug]: the frames put back.  Why the driver needs it: its two
    heads are stepped by the driver ([engine_driver_step]) and the result
    is plugged under its frames and sent back to [whnf]
    ([TemplateConversionEngine.engine_whnf_step]).  Kernel: `zip` (pure).
    il2: a re-run of the frames' rules on the new head ([eval] of the
    frame's code on the new scrutinee; [apply] for [FApp]/[FFix]). *)
Axiom plug_means : spec_env -> forall n P Γ K x t u A v,
  decode_frames P #|Γ| K (trans t) = Some (trans u) ->
  typing Σ Γ u A -> means P #|Γ| x t ->
  plug n P K x = Some v ->
  ∥ origin P Γ u A v ∥.

(** VL2.  Fuel monotonicity, the analogue of L2 ([template_direct_fuel_
    consistent]): a bigger fuel gives a value with the SAME meaning (not
    the same value: its thunks may be further evaluated; [decode] does
    not read a suspension's state, [trbw_mono]).  il2: [ILLazyMono.eval_mono]
    (`:535`) with the order [tle], and D3's [trbw_mono]. *)
Axiom whnf_mono : forall delta n n' P d v v' u,
  n <= n' -> whnf delta n P v = Some v' -> decode P d v' = Some u ->
  exists v'', whnf delta n' P v = Some v'' /\ decode P d v'' = Some u.
Axiom apply_mono : forall n n' P d v vs v' u,
  n <= n' -> apply n P v vs = Some v' -> decode P d v' = Some u ->
  exists v'', apply n' P v vs = Some v'' /\ decode P d v'' = Some u.
Axiom unfold1_mono : forall n n' P d v v' u,
  n <= n' -> unfold1 n P v = Some v' -> decode P d v' = Some u ->
  exists v'', unfold1 n' P v = Some v'' /\ decode P d v'' = Some u.
Axiom load_mono : forall n n' Γ ts P vs,
  n <= n' -> load n declarations Γ ts = Some (P, vs) ->
  exists P' vs', load n' declarations Γ ts = Some (P', vs') /\
    forall d, map (decode P' d) vs' = map (decode P d) vs.

(** VL3.  Totality on typed input under [SN], the analogue of L3: the
    driver has no other reducer.  il2: [ILLazyTerm.eval_halts] on
    [sn_cred_code] (D1) from [acc_red1t] (C3), as [reduce_total_proof];
    [load] is total on typed input (D2's [lazy_front_total] over the goal
    list). *)
Axiom load_total : spec_env -> forall Γ ts As,
  All2 (fun t A => typing Σ Γ t A) ts As ->
  exists n P vs, load n declarations (trans_local Γ) (map trans ts) = Some (P, vs).
Axiom whnf_total : spec_env -> SN Σ -> forall delta P Γ t A v,
  typing Σ Γ t A -> means P #|Γ| v t ->
  exists n v', whnf delta n P v = Some v'.
Axiom apply_total : spec_env -> SN Σ -> forall P Γ f args A v vs,
  typing Σ Γ (mkApps f args) A -> means P #|Γ| v f ->
  Forall2 (fun v a => means P #|Γ| v a) vs (map aa_arg args) ->
  exists n v', apply n P v vs = Some v'.

End Spec.
End VALUE_ENGINE.

(** ** Part C — departures from the two references, and why

    From Rocq's kernel (`conversion.ml`, `cClosure.ml`):
    1. No `Zshift`/`Zupdate`/`FLIFT`: values carry no explicit lifts (de
       Bruijn levels for binders, closures for everything else) and the
       sharing the update marks provide is the thunk's (`Lazy.t` at
       extraction); the kernel's `fast_test`/`compare_under` on `FCLOS`
       (code + environment) is available on thunks through their ghost.
    2. No relevance marks (`FIrrelevant`, `skip_irrelevant_stack`,
       `irr_flex`): Rocq4All's conversion is TYPED ([cumulSpec0] at a
       type and a sort; [template_compare_with] decides proof irrelevance
       by [Sort.is_sprop s] of the common type's sort); η is type-directed
       too ([template_compare_step]'s product case) — so [whnf] needs no
       relevance oracle, only [apply]/[fresh].  Record η by the type's
       inductive ([template_eta_record]) as today.
    3. The unfolding oracle is a parameter of the DRIVER, not of the
       engine: VL1c is sound for any order; the oracle enters as a
       `kername -> kername -> bool` the driver consults, as `Conv_oracle`
       does (`conversion.ml:466`).
    4. FixRel: a fixpoint is not unfolded on an irrelevant recursive
       argument (WP-A2, user decision Q1; the kernel has no such rule).
    5. `FCaseInvert` (SProp case inversion) has no counterpart: Rocq4All's
       [cumul_iota_irrel] is the driver's singleton step on [HCase].
    6. Cofixpoints are inert values unfolded by the driver under a
       projection only (plan §10, Q2); the kernel unfolds under case too
       (`knr` `FCoFix`), which Rocq4All's theory forbids.

    From il2 (`lazy/il2/`, `il2proto.ml`, DESIGN.md §43):
    7. Hypotheses are level ATOMS (WP-B1's [AHyp] renumbered from the
       bottom), not the prototype's `ALevel`/`ARelDef` constructors: no
       new [tatom] constructor, so [ILLazyMachine]/[ILLazySound] are
       untouched; binder levels are atoms at or above the table's size.
    8. No in-place δ write-back (il2's C291, the `CELL`): v1 keeps the
       sealed [Thunk]; [unfold1] returns the new value and the driver
       keeps it (the kernel's `Zupdate` effect is lost across sharers).
       Measured first (plan WP-V1), promoted to a verified refinement
       only if the numbers ask for it, as il2's plan §6 (b) rules.
    9. No universe/relevance oracles inside the engine: the driver's
       [template_universe_comparison] stays where it is.
    10. [decode] is weak-head ([trbw], D3), not il2's strong `trb`. *)
