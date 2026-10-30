(* Distributed under the terms of the MIT license. *)
(** * ValueSpec.v — the VALUE-LEVEL interface of the lazy engine (spec v6.15)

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
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

    v6 (2026-10-21) replaces v5 after WP-V2 (`lazy/gates/WP-V2.md` §4) and
    WP-V4 (`lazy/gates/WP-V4.md` §2) found v5 unsatisfiable or unprovable:
    - G4/G5 (V2): v5's clauses quantified over EVERY value whose readback
      is the term, and over every context of the right length.  A thunk
      whose suspension does not match its ghost decodes right and forces
      to anything; and [fresh] at two contexts of equal length with
      different let bodies forced [O ≅ S O].  v6 states every operational
      clause under an abstract REPRESENTATION INVARIANT [holds P Γ v t]
      ("v is a value of the program P standing for t at Γ"), which only
      [load], [inject], [fresh] and the operations produce, and under
      [ctx_ok P Γ] ("Γ is the loaded context extended by assumptions").
      The instance is V2's [vrep_at] (`ValueOrigin.v`), whose theorems
      [load_rep1] + [load_means1] (VL0a), [vrep_weaken] (G1) are these
      clauses.
    - A thunk forces at the flags of its creation, so [whnf] cannot choose
      δ for an existing value: v6's [whnf] has no δ flag and exposes a
      head modulo δ ([whnf_s + flex_head]); the kernel's "full weak-head
      reduction with all δ" (`conversion.ml:586-589`) is the driver's
      loop of [unfold1] until it answers [Some None] (VL1c/VL1d).  Whether
      values are BUILT at δ on or off is the instance's (two instances,
      measured by WP-V1).
    - G1 (V4): weakening under binders, [holds_lift] (and [decode] must
      refuse a level at or above the depth).
    - G2 (V4): the view's CLOSURES (a codomain, a λ body, a block's bodies,
      a case's predicate and branches) get their own predicate
      [holds_clos] and two clauses: entered with fresh levels, or
      instantiated by a held value.
    - G3 (V4, a bug): case frames and heads carry the predicate context's
      names; [decode_case] uses them and the closure's BODY.
    - G6 (V4): no operation unfolded a cofixpoint.  v6 folds the
      cofixpoint-under-projection step into [unfold1] (the kernel's `knr`
      `FCoFix` row restricted to `Zproj`, Rocq4All's [cumul_cofix_proj]),
      so [HProjCoFix] disappears and the driver keeps ONE head of its own,
      the irrelevant case.
    - V1's fast test on thunk code + environment gets a clause ([fast],
      the kernel's `fast_test`/`compare_under`, `conversion.ml:307-370`).
    v6.1 (the review of v6): [ctx_ok]/[holds]/[holds_clos] take the
    declarations and [Σ] (G7: V2's [vrep_at] is stated over them, so no
    instance existed for predicates blind to them); [view]/[plug]/[head]
    are stated on WEAK-HEAD values only ([whnf n P v = Some v]: a loaded
    [tLetIn] thunk has no view); [head] added (the kernel's `hd`, for
    fixpoint/cofixpoint heads and the typed frame walk).
    v6.2 (WP-V3 run 1, `WP-V2.md` §8): G11 — the view's children are
    stated for the ANNOTATED subterms of the parent's term ([view_of]:
    the kernel's `(hd, stk)` read against the annotated term, one rule per
    head and frame), not for every typed term with the right erasure
    (that needed "equal erasures ⇒ convertible", outside the driver set);
    [head_holds] is folded into it, [plug_holds] takes [frames_of].  G10 —
    [inject_holds] takes [t] typed under the environment's telescope and
    [subslet] of the environment's meanings.  G8/G9 — totality is stated
    for the LOADED goals, relative to the load fuel (a suspension keeps
    the fuel of its creation, so a held value may be undefined at every
    later fuel; the kernel has no fuel at all), with [wf_local Σ Γ]; the
    other totality clauses go (no driver theorem consumes them: the
    verdicts are "iff on decided answers", as E1's).
    v6.3 (the review of v6.2): [app_frame] — an unapplied inductive or
    constructor has an empty argument frame ([view_of … (HInd i u) []]
    has a derivation); [holds_conv_ctx] — a held value is held in a
    convertible context (V4's product case; instance:
    [context_conversion_typing]); [closure_subst_holds] — a closure
    instantiated by held values along a [subslet] (k-ary; the one-binder
    [closure_inst_holds] is its k = 1 instance and is dropped); the LIMIT
    on let-bound case contexts recorded as such (C4).
    v6.4 (WP-V3 run 2, `WP-V2.md` §9; user, 2026-10-21): [view_means]
    takes [spec_env] (its proof reads typing through [wf Σ]); G12 — the
    cofixpoint-under-projection step moves from [unfold1] INTO [whnf], as
    the kernel's `knr` `FCoFix` row under `Zproj` (`cClosure.ml:1900-1910`):
    a weak head then never has a cofixpoint under a projection at a
    blocking position ([head_exposed]), which the instance's componentwise
    inversion of the annotated reduction on a stuck spine needs, and
    [unfold1] is δ only (simpler for V4's loop and for V3's
    [unfold1_rigid]).  The instance's front end must allocate the
    encoding atoms of EVERY component of a mutual cofixpoint block (plan
    WP-M-d, a WP-B1 change).  This interface is an INTERNAL proof
    interface: the review surface is the checker's final theorem
    ([template_direct_verdict_value], the old driver's statement) and its
    [Print Assumptions]; no clause here may carry [DeepNormalizationIn] or
    the comparison hypotheses.
    v6.5 (WP-V3 run 3, `WP-V2.md` §10): G14 — [fh_fix]/[ch_fix] require the
    recursive argument to be RELEVANT ([isSortRel aa_sdom Relevant]): on an
    irrelevant one the application is neutral ([ws_fix_irrel], FixRel) and
    il2 never forces it ([twa_fix]), so [unfold1] rightly declines; G13 —
    [unfold1_mono] equates the decodes under the premise that the smaller
    fuel's decodes ([trbw_mono] has no converse).
    v6.6 (WP-V3 run 4, M-b; user, 2026-10-21): [inject_holds] concludes
    in the ORIGIN form of [apply_holds]/[closure_subst_holds] (a held
    witness convertible to [subst0 ts t]), not [holds] of [subst0 ts t]:
    with [rep_t] witnesses and [red1a] freezing annotations the exact
    form forces the mixed substitution [msubst rs ts t], whose typing is
    blocked by the guard axioms; in origin form the witness is the uniform
    [subst0 rs t] (typed by the ordinary substitution lemma, [guard_inst]
    applies), related to [subst0 ts t] by [typing_subst_congr_list] on
    [conv_subslet] (V3's "third way").  For that witness to satisfy
    [subslet] at a let of [Ξ] the environment's value there must be the
    let body's thunk over the environment below it ([env_lets]: the
    kernel's `esubst_of_context` builds those entries itself; [inject]
    does not see [Ξ]).  The C4 LIMIT extends to [view_of]: [case_of]
    asks for the predicate's and branches' closures only at let-free
    contexts (the driver answers [None] on let-bearing ones; PROVISIONAL,
    to revisit at Fable's review, 2026-10-26).
    v6.6.1 (V4''): the environment is held at Ξ's ASSUMPTION positions
    only ([env_holds]); at a let the value is [inject]'s thunk, which by
    [inject_holds] itself has only an origin, never [holds] of
    [subst0 ts_rest b], so v6.6's [Forall2] over all positions could not
    be discharged by the driver's telescope walk.
    v6.7 (WP-V3, G15, the shape of G14): [fh_case]/[ch_case] require the
    case's inductive to be RELEVANT ([declared_inductive] +
    [ind_relevance = Relevant], as [ws_case] against [ws_case_irrel]).
    il2 freezes an irrelevant case without forcing its scrutinee and
    [whnf_s] accepts it whatever the scrutinee, so [unfold1] rightly
    declines on [tCase ci p (tConst c) brs] (irrelevant [ci_ind], [c]
    with a body) and [unfold1_rigid]/[head_exposed] were false; the
    irrelevant case is the driver's OWN head ([HCase]: the singleton step,
    the componentwise comparison), so the driver needs δ/cofix exposure
    only through relevant cases.  PROVISIONAL with v6.6 (Fable's review,
    2026-10-26).
    v6.8 (WP-V4'', `WP-V4.md` LIMITs; decided without Fable at the user's
    instruction, to review when Fable is back): [plug_prefix_holds] — an
    innermost PREFIX [K1] of a view's frames plugged on a held head.  The
    driver's frame walk ([vframes], as `convert_stacks`, from the head
    outwards) needs the spine's value [cur] after a stuck [FCase]/[FFix]
    frame (the next projection's or case's type, [vargs]); [inject] takes
    terms and the frame carries closures, so no other operation builds it.
    [plug_holds] is its [K2 = []] instance, kept for its call sites.
    v6.9 (WP-V3 run 7; option (a), user, without Fable): both plug
    clauses take [frames_letfree] of the [frames_of] derivation (every
    plugged [FCase] frame has let-free predicate and branch contexts).
    Under C4 [case_of] gives a let-bearing case's closures only under
    [assumptions], so [frames_of] does not tie the term's [preturn] to
    the frame's predicate value, and [plug] re-runs the VALUE's case: an
    empty inductive with a let among its indices, a held stuck [match x
    return bool], a typed [match x return nat] through [frames_of], and
    no origin at the plugged term exists.  The driver plugs only on
    let-free cases (it answers [None] under C4), so completeness on
    let-free contexts is kept.  Lifting C4 later (b): drop [case_of]'s
    [assumptions] guards, with closures that bind lets as the kernel's
    `esubst_of_context` does.
    v6.10 (WP-V5; user, without Fable): fuel independence on weak heads.
    [whnf_fix] — a value that is its own weak head at some fuel is the
    answer of [whnf] at every fuel that answers: the driver's
    [vneutral]/[vsingleton] re-take the weak head at their own fuel (for
    the plug clauses), and [whnf_mono] equates decodes only, so the
    re-taken VIEW could differ ([HConst c] with a body against an axiom's
    head) and a head mismatch would answer [Some false] on convertible
    inputs.  [unfold1_rigid]'s weak-head premise takes its own fuel [m]
    (the δ loop knows only ∃ m; rigidity is a property of the forced
    value's blocking atom).
    v6.11 (tooling, no semantic change): [case_of] and [block_of] live in
    the named universe [value_u]; with fresh levels, [Module _ <:
    VALUE_ENGINE] ran out of memory in [Subtyping.check_inductive]
    (constructors using Type-valued definitions at a non-uniform term
    argument; lv-V2 `lazy/gates/repro/subtyping_blowup.v`, packet §13).
    v6.12 (WP-V5 §5; user, without Fable): a fixpoint head is read by its
    own rule [vo_fix] ([ho_fix] goes), which records that the leading
    application run of its frames stops before the recursive argument or
    has it IRRELEVANT ([fix_lead_ok], G14's FixRel form, as
    [ws_fix_short]/[ws_fix_irrel]).  Under FixRel a fixpoint on an
    irrelevant recursive argument never unfolds (il2's [fix_rel_ok =
    false], e.g. well-founded recursion on an SProp [Acc]), so the
    instance's [HFix] has arguments reaching past the index; with
    [ho_fix] + [fr_app] nothing told the driver that such a neutral is
    [whne_s], and it never rejected it (V5's completeness loss).
    v6.13 (WP-V2 §14, LazyValueM; user, without Fable): [unfold1_progress]
    concludes [unfold1 n P v <> Some None] (no [SN] premise): "steps at
    some fuel" is false for a lazy instance sharing the value's thunks
    (a thunk keeps its creation fuel, so after a load at the smallest
    answering fuel the unfolded body forces an argument to [Tbot] at
    every later fuel); fuel totality comes from reloading at a larger
    fuel ([load_total] + the mono clauses), as for [whnf].
    v6.14 (WP-V6a, prose only; no clause changes): the instance's
    [unfold1] is the kernel's flex-vs-rigid step, [unfold_ref_with_args]
    followed by [whd_stack] at ALL flags (`conversion.ml:584-591`; il2's
    [unfold_full]): the blocking atom's memoised δ-ON weak head (a δ-on
    link table built at [load]: the kernel's [ref_value_cache]), the
    frames above re-run by the machine at δ on, looped until rigid
    ([VGUnfold1]); the driver's loop iterates it fewer times.  Departures
    7 and 9 below rewritten accordingly.
    v6.14-split (WP-V7 step 1 on v6.13, merged with v6.14; tooling, no clause changes): the module
    type is split in two.  [VALUE_OPS] holds the operations and the
    decode definitions (everything the driver EXECUTES); [VALUE_ENGINE]
    includes it and adds [ctx_ok]/[holds]/[holds_clos] and the clauses.
    Why: the driver block is extracted as a functor application, and an
    extracted functor's parameter signature is extracted whole; the
    clauses' [case_of]/[block_of] (a [Type]-annotated product of [Prop]s)
    and the [typing]-indexed [frames_of] cannot be extracted
    ([ValueDriverBlock.v] is the block over [VALUE_OPS]).

    References the interface follows, clause by clause (both are hard
    constraints; every departure is listed at the end):
    - Rocq's kernel, `kernel/conversion.ml` and `kernel/cClosure.ml`:
      [whnf] is `whd_stack` at `betaiotazeta` (`cClosure.ml:2198`,
      `conversion.ml:387-389`); [unfold1] is `unfold_ref_with_args` +
      `whd_stack` (`cClosure.ml:2228`, `conversion.ml:453-481`: one δ step
      at the head, AFTER the heads were compared) and `knr`'s cofix row
      under `Zproj` (`cClosure.ml:1900-1910`); [view] is the `(fterm,
      stack)` pair `eqwhnf` matches on (`conversion.ml:393`; `fterm`,
      `cClosure.ml:83-106`; `stack_member`, `:199-209`); [fresh] is the
      `FRel 1` under `el_lift` of the λ/Π cases (`conversion.ml:537-580`,
      `cClosure.ml:818-828`); [apply] is `get_args`/`usubs_cons` (β,
      `cClosure.ml:798-816`) and `mk_clos (usubs_lift e) c2` (the Π
      codomain), and on a view's closure `convert_under_context`'s
      `mk_clos e1 c1` under `usubs_liftn` (`conversion.ml:881-898`);
      [inject] is `mk_clos` (`cClosure.ml:327`) on a term of the
      environment; [plug] is `zip` (`cClosure.ml:686`); [fast] is
      `fast_test`.
    - il2's tree machine, moved as is (`lazy/il2/`): [value] is
      [ILLazyMachine.tvalue] (`:67-103`), [whnf]/[apply] are
      [force_val]/[apply]/[eval] (`:104`, `:283-563`), [holds] is V2's
      [vrep]: [ILLazyInv.twf] at the value's flags and a decoding
      ([ILLazyDecode.tdec], `:30`) that is the code of a typed term
      convertible to [t]; [decode] is D3's [trbw] + [il_to_tterm] through
      V2's tables-at-depth [tb_at]; [fresh] is il2's fresh-variable
      accumulator (`ILLazyRbSound`; goal C, DESIGN.md §43,
      PLAN-verify-conversion.md §3.2); il2's measured prototype of this
      design (`rocq-conv/kernel/il2proto.ml`, 0.48–1.18x of Rocq's kernel)
      is the executable model.

    v6.15 (WP-KP item 2; equations plus one implication, [decl_handle];
    no [holds]/[decode] change):
    DECLARATION VIEWS on values.  Per constructor layer the driver read
    the declaration by name ([template_lookup]: a list scan comparing
    kernel names), rebuilt the declared telescope
    ([template_constructor_telescope]/[template_inductive_telescope]) and
    translated each declared type at run time ([inject]).  The kernel
    does none of this: an `fconstr` carries its own key (`FFlex
    (ConstKey …)`, `FConstruct (pctor, args)`, `FInd`) and declarations
    are reached by `Table.lookup` (`cClosure.ml:452`, O(1), memoised);
    il2 reaches them through its atom tables (il2proto's `intern`).  v6.15
    adds four operations with the same role ([lookup], [decl_of], [tele],
    [dinject]) and a handle comparison ([decl_handle], the kernel's
    pointer equality on keys before `eq_constant_key`); each clause is an
    equation with a term-level lookup or with [inject], so an instance may
    precompute them at [load] (the cache of the atom and constructor
    tables) or compute them on demand.  Why VALUES are the keys: the view
    carries names, not table entries; a value carries the entry it was
    built from (il2's [Tblock r], [TAid g]).

    Layout: the view types (A), the module type (B), the departures (C). *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.Common Require Import config BasicAst Universes Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICLiftSubst PCUICTyping PCUICCumulativitySpec PCUICSubslet.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalInjectivity.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion.
From MetaRocq.LazyLegacy Require TemplateConversionFuel.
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
    [view] flattens them, innermost frame FIRST, as `zip` consumes them
    (probe `lazy/bench/ValueProbe.v`, [vspine]/[vzip]). *)

Section View.
Context (value : Type).

Inductive vhead : Type :=
| HSort (s : sort)
  (** `FAtom (Sort s)`; il2: an [ASort] atom *)
| HProd (na : aname) (dom : value) (cod : value)
  (** `FProd (na, dom, cod, e)`; il2: [Tprod na vA (Tclos …)]; [cod] is a
      closure of one binder *)
| HLambda (na : aname) (dom : value) (body : value)
  (** `FLambda`; il2: [Tclos (Ilam na A b) rho]; [body] a closure of one
      binder *)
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
  (** `FFix` (the arguments are an [FApp] frame): each component's name,
      type (a value), recursive index and body (a closure of [#|mfix|]
      binders, the block's); il2: [Tfix] and the under-applied
      [Tpap (Tfix …)] *)
| HCoFix (mfix : list (aname * value * nat * value)) (idx : nat)
  (** `FCoFix`; il2: the inert cofixpoint encoding of WP-B1 (Q2).  Under
      a projection frame it is [unfold1]'s step, not a head of the
      driver's. *)
| HCase (ci : case_info) (u : Instance.t) (pars : list value)
    (pinv : option (list value)) (pnames : list aname) (pred : value) (c : value)
    (brs : list (list aname * value))
  (** THE driver head ([whne_s]'s [ws_case_irrel]): a case on an
      IRRELEVANT inductive, which the engine never reduces (Rocq4All's
      [cumul_iota_irrel] is a conversion question).  A case on a relevant
      inductive is an [FCase] frame on its scrutinee's head.  [pnames] are
      the predicate context's names ([pcontext]); [pred] is a closure of
      [#|pnames|] binders (the return clause under its context), each
      branch a closure of its context's length; il2: a frozen [TAswitch] *).

Inductive vframe : Type :=
| FApp (args : list value)
  (** `Zapp` *)
| FCase (ci : case_info) (u : Instance.t) (pars : list value)
    (pinv : option (list value)) (pnames : list aname) (pred : value)
    (brs : list (list aname * value))
  (** `ZcaseT (ci, u, pms, p, br, e)` with the closures built, as
      `convert_stacks` builds them (`conversion.ml:838-854`); il2:
      [TAswitch] on a RELEVANT inductive *)
| FProj (p : projection)
  (** `Zproj` *)
| FFix (fixapp : value)
  (** `Zfix (fx, par)`: the fixpoint applied to the arguments before the
      recursive one, as one value; the hole is the recursive argument;
      il2: [TAfix recarg (Tpap (Tfix …) before true)] *).

(** The body of a λ-nest of [k] binders. *)
Fixpoint strip_lams (k : nat) (t : Ast.term) : option Ast.term :=
  match k with
  | 0 => Some t
  | S k => match t with Ast.tLambda _ _ b => strip_lams k b | _ => None end
  end.

End View.
Arguments HSort {value}. Arguments HProd {value}. Arguments HLambda {value}.
Arguments HInd {value}. Arguments HConstruct {value}. Arguments HLevel {value}.
Arguments HConst {value}. Arguments HFix {value}. Arguments HCoFix {value}.
Arguments HCase {value}.
Arguments FApp {value}. Arguments FCase {value}. Arguments FProj {value}. Arguments FFix {value}.

(** *** Declaration views (v6.15)

    A declaration reference names a declared object BY A VALUE whose view
    exposes it (kernel: the key inside the `fconstr`, `FConstruct
    (pctor, _)`, `FInd`, `FFlex (ConstKey _)`; il2: the table entry the
    value was built from):
    - [DCtor w]: the constructor at [w]'s head; its declared telescope is
      the parameters then the fields ([template_constructor_telescope]);
    - [DInd w]: the inductive at [w]'s head; parameters then indices
      ([template_inductive_telescope]);
    - [DRec w]: the record at [w]'s head, as its first constructor's
      telescope (record η, [template_compare_step]);
    - [DConstTy w]: the declared type of the constant at [w]'s head;
    - [DProjTy w p]: the declared type of the [p]-th projection of the
      record at [w]'s head. *)
Inductive dref (value : Type) : Type :=
| DCtor (w : value) | DInd (w : value) | DRec (w : value)
| DConstTy (w : value) | DProjTy (w : value) (p : nat).
Arguments DCtor {value}. Arguments DInd {value}. Arguments DRec {value}.
Arguments DConstTy {value}. Arguments DProjTy {value}.

(** The declaration a head names ([None]: no declaration). *)
Definition head_name {value} (h : vhead value) : option kername :=
  match h with
  | HConst c _ => Some c
  | HInd i _ => Some i.(inductive_mind)
  | HConstruct i _ _ => Some i.(inductive_mind)
  | _ => None
  end.

(** What the kernel's key equality decides on a head (the name and the
    constructor index; universe instances are compared separately, as
    `convert_instances` after `eq_ind`/`eq_constant_key`). *)
Inductive hkey : Type :=
| KConst (c : kername) | KInd (i : inductive) | KCtor (i : inductive) (k : nat).

Definition vhead_key {value} (h : vhead value) : option hkey :=
  match h with
  | HConst c _ => Some (KConst c)
  | HInd i _ => Some (KInd i)
  | HConstruct i k _ => Some (KCtor i k)
  | _ => None
  end.

(** The term a telescope entry contributes: a let's body, an assumption's
    type ([template_compare_telescope] injects exactly these). *)
Definition decl_term (d : Ast.Env.context_decl) : Ast.term :=
  match d.(TemplateBasicAst.decl_body) with Some b => b | None => d.(TemplateBasicAst.decl_type) end.

(** An assumption-only context extension (the binders [fresh] enters). *)
Definition assumptions (Δ : context) : Prop := Forall (fun d => decl_body d = None) Δ.

(** ** Part B — the value-level engine *)

(** v6.11: the universe of [case_of]/[block_of] (see the header). *)
Universe value_u.

Module Type VALUE_OPS.

(** The loaded program (tables, the δ closure of the environment, the
    global slots, the loaded context) and the machine values.  Instance:
    [LazyFront.lazy_prog] with the loaded context, and
    [ILLazyMachine.tvalue]. *)
Parameter prog : Type.
Parameter value : Type.

(** VL0a.  [load n Σ Γ goals]: the environment and the goals translated
    ONCE per conversion problem; [None] on untyped shapes or the closure
    bound (as [LAZY_ENGINE.reduce]'s front end).  Each goal value is the
    THUNK of its code (kernel: `inject`), not its run.  Instance:
    [LazyFront.lazy_front] over the goal list (V2's [vload1] per goal). *)
Parameter load : nat -> Ast.Env.global_declarations -> Ast.Env.context ->
  list Ast.term -> option (prog * list value).

(** VL0b.  [inject P d env t]: a term of the environment (a declared type,
    a constructor's or projection's type) closed by [env] for its [#|env|]
    free indices, at depth [d] (kernel: `mk_clos (usubs_consv env e) t`);
    [None] when [t] has a leaf the program does not know.  il2: [trans_at]
    at depth [#|env|] and a thunk [Tthunk (None, code, env)].  [env] has
    one value per index, let positions of the telescope included; there
    the caller passes [inject]'s own thunk of the let body over the
    environment below it ([env_lets], v6.6; kernel: `esubst_of_context`,
    which builds the let entries from the context). *)
Parameter inject : prog -> nat -> list value -> Ast.term -> option value.

(** [fresh P d]: the variable of the binder entered at depth [d] (kernel:
    `FRel 1` under `el_lift`; il2: `Taccu (TAid (base + k)) []`, V2's
    [tb_at_level]). *)
Parameter fresh : prog -> nat -> value.

(** VL1.  [whnf n P v]: the weak-head normal form of a value at depth
    fuel [n], at the flags the value was built with (kernel: `whd_stack`
    at `betaiotazeta` with `fCOFIX`: `knr`'s `FCoFix` row fires under a
    `Zproj` frame, `cClosure.ml:1900-1910`; il2: [force_val], V2's
    [vwhnf], followed by the cofixpoint-under-projection steps at the
    blocking position — v6.4, G12).  [None] on fuel only. *)
Parameter whnf : nat -> prog -> value -> option value.

(** [apply n P v args]: the value applied (kernel: β through `get_args`,
    a closure through `mk_clos` on its body; il2: [apply]/[eval]).  The
    result is a value, not necessarily a weak head. *)
Parameter apply : nat -> prog -> value -> list value -> option value.

(** [unfold1 n P v]: a δ step at the blocking position of a weak-head
    value, under its frames — a constant or let-bound level with a body
    (kernel: `unfold_ref_with_args`, `conversion.ml:453-481`; il2: the
    prototype's `unfold`/`unfold_in`, `il2proto.ml:970-1006`) — then weak
    head again ([whnf], cofixpoint steps included); v6.14: the instance
    takes the weak head at all flags from there (`conversion.ml:584-591`,
    il2's `unfold_full`), several δ steps per call.  [None]: fuel.
    [Some None]: nothing to unfold (an opaque constant, an assumption, a
    rigid head): the value is rigid.  [Some (Some v')]: stepped. *)
Parameter unfold1 : nat -> prog -> value -> option (option value).

(** [view P v]: the head and the frames of a weak-head value (kernel:
    the `(fterm, stack)` pair; il2: the accumulator nest flattened).  Only
    meaningful on an answer of [whnf]. *)
Parameter view : prog -> value -> vhead value * list (vframe value).

(** ARCH-S (lazy/gates/ARCH-PLAN.md §3): [is_whnf P v], the value is its own
    weak head — a fuel-free witness carried with a value the driver got from
    [whnf] (kernel: an [fconstr] in head-normal form; `whd_stack` on it is
    the identity, `cClosure.ml`'s [knh]/[knr] return at once).  The view and
    plug clauses read a view on it ([view_holds], [plug_holds], ...), so the
    driver hands the weak head and its view down from [Dreduce] instead of
    re-taking them at each step's own fuel.  Instance: the weak head at
    every fuel ([forall n, whnf n P v = Some v]; on a held value: not a
    thunk, not [Tbot], no cofixpoint step left, [VGIdem.whnfc_is_whnf_nohs]). *)
Parameter is_whnf : prog -> value -> Prop.

(** [head P v]: the head of a weak-head value as a value of its own (kernel:
    the `hd` of `whd_stack`'s `(hd, stk)`, the fconstr `eqappr` matches on;
    il2: the bottom of the accumulator nest, a block without its frames).
    Why the driver needs it: the typed frame walk carries the value of the
    spine so far (the scrutinee of a projection or case frame's type), and a
    fixpoint or cofixpoint head has no other value. *)
Parameter head : prog -> value -> value.

(** v6.15: declaration views.  [lookup P c]: the declaration of [c]
    (kernel: `lookup_constant`/`lookup_mind` in the environment; il2:
    the loaded tables, then the declarations).  [decl_of P w]: the
    declaration [w]'s head names and a HANDLE, a number equal for two
    values only if their heads have equal keys ([decl_handle]; kernel:
    the shared key of two `fconstr`s, compared physically before by
    name).  [tele P r]: the declared telescope of [r] ([dref]).
    [dinject P r j d env]: [inject P d env] of the [j]-th entry's term
    ([decl_term]) of [r]'s telescope, or of the declared type for
    [DConstTy]/[DProjTy] at [j = 0] (kernel: `mk_clos` of the declared
    term; an instance may precompute the code, the δ-off translation
    being independent of the depth for a term of the environment). *)
Parameter lookup : prog -> kername -> option Ast.Env.global_decl.
Parameter decl_of : prog -> value -> option (positive * Ast.Env.global_decl).
Parameter tele : prog -> dref value -> option Ast.Env.context.
Parameter dinject : prog -> dref value -> nat -> nat -> list value -> option value.

(** [plug n P K v]: the frames put back on a new head and re-run (kernel:
    `zip`, then the `knr` rows of the frames; il2: the prototype's
    `refresh`, `il2proto.ml:916-932`).  Used by the driver's own step only
    (the singleton ι of an irrelevant case, [cumul_iota_irrel]), as
    [TemplateConversionEngine.engine_plug]. *)
Parameter plug : nat -> prog -> list (vframe value) -> value -> option value.

(** [fast P v w]: the kernel's `fast_test` (`conversion.ml:364-370`:
    `compare_under` on code + environment of two `FCLOS`); il2: the
    prototype's `fast_eq` on thunks' ghost.  [true] only when the two
    values read back the same. *)
Parameter fast : prog -> value -> value -> bool.

(** [decode P d v]: the SEMANTICS — the erased term a value stands for, at
    context depth [d] (a level [l] reads back as [tRel (d - 1 - l)], and
    a level at or above [d] does NOT read back: G1).  Never called at run
    time.  il2: [LazyReadback.trbw] then [il_to_tterm] through V2's
    [tb_at (lp_tb P) (lp_ng P) (d - d0)]. *)
Parameter decode : prog -> nat -> value -> option Ast.term.

(** The pointwise decode, and the meaning of a view from its children's
    (the kernel's `term_of_process` = `term_of_fconstr ∘ zip`,
    `cClosure.ml:713`).  A closure of [k] binders decodes to its λ-nest;
    [strip_lams] reads the body (G3: [preturn] is the BODY, [pcontext] the
    frame's names). *)
Definition decodes (P : prog) (d : nat) (vs : list value) : option (list Ast.term) :=
  monad_map (decode P d) vs.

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
  (pars : list value) (pinv : option (list value)) (pnames : list aname) (pred : value)
  (c : Ast.term) (brs : list (list aname * value)) : option Ast.term :=
  match decodes P d pars, decode_closure P d #|pnames| pred, decode_branches P d brs with
  | Some pars', Some pred', Some brs' =>
    let pinv' := match pinv with Some l => decodes P d l | None => Some [] end in
    match pinv' with
    | Some pinv'' =>
      Some (Ast.tCase ci {| Ast.pparams := pars'; Ast.puinst := u; Ast.pcontext := pnames;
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
  | HCase ci u pars pinv pnames pred c brs =>
    match decode P d c with
    | Some c' => decode_case P d ci u pars pinv pnames pred c' brs
    | None => None
    end
  end.

Definition decode_frame (P : prog) (d : nat) (F : vframe value) (x : Ast.term) : option Ast.term :=
  match F with
  | FApp args => option_map (Ast.mkApps x) (decodes P d args)
  | FCase ci u pars pinv pnames pred brs => decode_case P d ci u pars pinv pnames pred x brs
  | FProj p => Some (Ast.tProj p x)
  | FFix fixapp => option_map (fun f => Ast.mkApps f [x]) (decode P d fixapp)
  end.

(** Innermost frame first, as the kernel's `zip`. *)
Fixpoint decode_frames (P : prog) (d : nat) (K : list (vframe value)) (x : Ast.term) : option Ast.term :=
  match K with
  | [] => Some x
  | F :: K => match decode_frame P d F x with Some y => decode_frames P d K y | None => None end
  end.

(** The fresh levels for the binders of an (assumption-only) context
    entered at depth [d], first argument first (the outermost binder
    first, as [apply] takes them). *)
Definition fresh_args (P : prog) (d : nat) (Δ : context) : list value :=
  map (fun i => fresh P (d + i)) (seq 0 #|Δ|).

End VALUE_OPS.

Module Type VALUE_ENGINE.
Include VALUE_OPS.

(** The representation invariant and the context discipline (abstract;
    the clauses below are the only way to obtain them).  They take the
    declarations (and, for [holds], the annotated environment) explicitly
    (v6.1, review G7): V2's [vrep_at] is stated over [Σ] and [decls], and
    the instance's [prog] records its declarations.  Instance (V2):
    [ctx_ok decls P Γ := ∃ Δ, Γ = Γ0(P) ,,, Δ ∧ assumptions Δ] for the
    loaded context [Γ0(P)]; [holds Σ decls P Γ v t := ctx_ok decls P Γ ∧
    ∃ δ, vrep_at P Γ δ v t ∧ decode P #|Γ| v = Some (trans t)] ([vrep]:
    [twf] at the flags the value was built with, and a [tdec] that is the
    strict code of a typed term convertible to [t],
    `ValueOrigin.v:236-241`); [holds_clos Σ decls P Γ c Δ b]: [c] is a
    closure whose body under the [#|Δ|] binders of [Δ] holds [b] at
    [Γ ,,, Δ] (every clause that consumes it is a statement about [apply],
    so the instance may define it as such). *)
Parameter ctx_ok : Ast.Env.global_declarations -> prog -> context -> Prop.
Parameter holds : forall {cf : checker_flags} {gc : GuardChecker}, global_env_ext -> Ast.Env.global_declarations ->
  prog -> context -> value -> term -> Prop.
Parameter holds_clos : forall {cf : checker_flags} {gc : GuardChecker}, global_env_ext -> Ast.Env.global_declarations ->
  prog -> context -> value -> context -> term -> Prop.

Section Spec.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  {declarations : Ast.Env.global_declarations}.

Local Notation ctx_ok := (ctx_ok declarations).
Local Notation holds := (@holds cf _ Σ declarations).
Local Notation holds_clos := (@holds_clos cf _ Σ declarations).

(** The premises are written into each clause ([EngineSpec]'s lesson:
    an [Axiom] in a Section keeps only the section variables it
    mentions). *)
#[using="gcc"] Definition spec_env : Type :=
  wf Σ × Property1 Σ ×
  StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations.

(** The guard checker's correctness [gcc] is a section variable that no
    clause mentions, but the instances' proofs use it (typing metatheory);
    [spec_env] carries it ([using]), and [under_guard] does for a clause
    without [spec_env] premise, so that the clause is generalized over
    [gcc] as its proof in the instance is.  [under_guard P] is [P]. *)
#[using="gcc"] Definition under_guard (P : Type) : Type := P.

(** The ORIGIN certificate on values: the result holds an annotated term
    convertible to [t] (the analogue of [template_whnf_origin] / L1
    without the normality part). *)
Definition origin (P : prog) (Γ : context) (t : term) (A : term) (v' : value) : Type :=
  ∑ u, holds P Γ v' u × cumulSpec0 typing Σ Γ Conv t u A.

(** A defined constant or let-bound variable at the bottom of the neutral
    spine: the δ-redex `whd_stack` at `betaiotazeta` leaves in place (the
    kernel compares such heads first, `conversion.ml:440-481`).  V2's
    [vflex_head], constructor for constructor, with v6.5's relevance
    premise on the fixpoint rule (FixRel, as [ws_fix_stuck]/[ws_fix_irrel]
    split): a fixpoint blocked on an IRRELEVANT recursive argument is a
    rigid head, whatever that argument is; and v6.7's on the case rule
    (G15, as [ws_case]/[ws_case_irrel] split): a case of an IRRELEVANT
    inductive is frozen by il2 with its scrutinee unforced, the driver's
    own head ([HCase]), whatever the scrutinee is. *)
Inductive flex_head (Γ : context) : term -> Type :=
| fh_const c u decl body :
    declared_constant Σ c decl -> decl.(cst_body) = Some body -> flex_head Γ (tConst c u)
| fh_rel i decl body :
    nth_error Γ i = Some decl -> decl.(decl_body) = Some body -> flex_head Γ (tRel i)
| fh_app na sA sB A B f a : flex_head Γ f -> flex_head Γ (tApp na sA sB A B f a)
| fh_case ci p c brs mdecl idecl :
    declared_inductive Σ ci.(ci_ind) mdecl idecl -> idecl.(ind_relevance) = Relevant ->
    flex_head Γ c -> flex_head Γ (tCase ci p c brs)
| fh_proj p u pars s c : flex_head Γ c -> flex_head Γ (tProj p u pars s c)
| fh_fix mfix idx args narg fn arg :
    unfold_fix mfix idx = Some (narg, fn) -> nth_error args narg = Some arg ->
    isSortRel arg.(aa_sdom) Relevant ->
    flex_head Γ arg.(aa_arg) -> flex_head Γ (mkApps (tFix mfix idx) args).

(** A projection of an applied cofixpoint at the bottom of the spine
    ([whne_s]'s [ws_proj_cofix]): [unfold1]'s other redex.  Through
    relevant cases and relevant recursive arguments only (G14, G15). *)
Inductive cofix_head (Γ : context) : term -> Type :=
| ch_proj_cofix p u pars s mfix idx args :
    cofix_head Γ (tProj p u pars s (mkApps (tCoFix mfix idx) args))
| ch_app na sA sB A B f a : cofix_head Γ f -> cofix_head Γ (tApp na sA sB A B f a)
| ch_case ci p c brs mdecl idecl :
    declared_inductive Σ ci.(ci_ind) mdecl idecl -> idecl.(ind_relevance) = Relevant ->
    cofix_head Γ c -> cofix_head Γ (tCase ci p c brs)
| ch_proj p u pars s c : cofix_head Γ c -> cofix_head Γ (tProj p u pars s c)
| ch_fix mfix idx args narg fn arg :
    unfold_fix mfix idx = Some (narg, fn) -> nth_error args narg = Some arg ->
    isSortRel arg.(aa_sdom) Relevant ->
    cofix_head Γ arg.(aa_arg) -> cofix_head Γ (mkApps (tFix mfix idx) args).

(** What a weak head exposes (v6.4): [whnf_s] (the driver's irrelevant
    case excepted, as L1) or a δ-redex at the bottom of the spine, and in
    either case no cofixpoint under a projection at the bottom ([whnf]
    fired it). *)
Definition head_exposed (Γ : context) (u : term) : Type :=
  (whnf_s Σ Γ u + flex_head Γ u) × (cofix_head Γ u -> False).

(** *** The invariant's own clauses *)

(** [holds] lives in a context the program knows, and its decode is the
    term: [means] of v5 is now a consequence.  Instance: by definition. *)
Axiom holds_ctx : forall P Γ v t, holds P Γ v t -> ctx_ok P Γ.
Axiom holds_means : forall P Γ v t, holds P Γ v t -> decode P #|Γ| v = Some (trans t).

(** The context discipline: the loaded context, and its extensions by
    assumptions, are the program's; nothing else is.  Why the driver
    needs it: this is what excludes V2's G5 ([fresh] at two contexts of
    equal length with different let bodies).  Instance: V2's
    [prog_at_ext]. *)
Axiom ctx_ok_load : forall n Γ ts P vs,
  load n declarations (trans_local Γ) (map trans ts) = Some (P, vs) -> ctx_ok P Γ.
Axiom ctx_ok_push : forall P Γ na s A, ctx_ok P Γ -> ctx_ok P (Γ ,, vass na s A).

(** G1.  Weakening: a value of depth [d] is a value of depth [d + k]
    standing for the lifted term.  Why the driver needs it: η and the
    binder cases carry values under binders (the domains it stores, the
    codomain closure, the sides themselves).  Kernel: `el_lift`.
    Instance: V2's [vrep_weaken] + [decode_lift] ([tb_at_shift],
    [tr_lift2]). *)
Axiom holds_lift : spec_env -> forall P Γ Δ v t,
  holds P Γ v t -> assumptions Δ -> wf_local Σ (Γ ,,, Δ) ->
  holds P (Γ ,,, Δ) v (lift0 #|Δ| t).

(** C2 (v6.3).  A held value is held in a convertible context of the
    program (the driver's product case enters the binder with the LEFT
    side's domain and compares the right side there).  Instance:
    [context_conversion_typing] (`PCUICContextConversionTyp.v`) on the
    witness's typing; the value is unchanged. *)
Axiom holds_conv_ctx : spec_env -> forall P Γ Γ' v t,
  holds P Γ v t -> ctx_ok P Γ' -> wf_local Σ Γ' -> conv_ctx Σ Γ' Γ ->
  holds P Γ' v t.

(** *** Producing held values *)

(** VL0a.  What [load] means: each goal's value holds the goal (typed,
    as [load_total] already asked: an untyped goal may decode
    differently, V2 §4).  Kernel: `inject`.  Instance: V2's [load_rep1] +
    [load_means1] per goal, over D2's [front_ok] for the goal list. *)
Axiom load_holds : spec_env -> forall n Γ ts As P vs,
  All2 (fun t A => typing Σ Γ t A) ts As ->
  load n declarations (trans_local Γ) (map trans ts) = Some (P, vs) ->
  Forall2 (fun v t => holds P Γ v t) vs ts.

(** VL0b.  [inject]'s meaning: the term under the substitution of the
    environment's meanings (kernel: `mk_clos` + `subst_constr`,
    `cClosure.ml:475`; il2: [td_thunk], [dsubst]).  Why the driver needs
    it: declared types of constants, constructors, projections and
    inductive telescopes are compared and instantiated
    ([template_compare_telescope], [template_projection_type],
    [template_infer_step]).  v6.2 (G10): [t] is typed under the telescope
    [Ξ] that the environment instantiates ([subslet]: the declared types
    are typed in their declaration contexts, which the driver has), so
    that the instance's convertible witnesses go through
    [typing_subst_congr].  Instance: V2's [load_rep1] proof is the
    template (a thunk of the code over a held environment).
    v6.6: ORIGIN form, as [apply_holds]/[closure_subst_holds].  The exact
    form ([holds P Γ v (subst0 ts t)]) would need, for [rep_t] witnesses
    [rs] of [env] and [red1a] freezing annotations, the MIXED substitution
    [msubst rs ts t] as the witness, whose typing is blocked by the guard
    axioms; here the witness is the uniform [subst0 rs t] (the ordinary
    substitution lemma types it, [guard_inst] applies), convertible to
    [subst0 ts t] by [typing_subst_congr_list] on [conv_subslet] (V3's
    third way, WP-V3 run 4).  [env_lets]: at a let of [Ξ] the value is
    [inject]'s thunk of the let body's code over the values below it, so
    its witness is exactly [subst0 rs b] and [rs] is a [subslet] of [Ξ]
    (the held value's own witness, only convertible to [subst0 ts b], is
    not used); the driver's telescope walk builds them so
    ([vtelescope]), and the kernel too (`esubst_of_context`).
    v6.6.1 ([env_holds]): the values are held at Ξ's ASSUMPTION
    positions only; a let's value is [inject]'s thunk, which has only an
    origin ([holds] of a term convertible to [subst0 ts_rest b]), so
    holding it at [subst0 ts_rest b] itself could not be discharged.  Let
    positions are covered by [env_lets] + [subslet].  Satisfiable: the
    instance builds [rs] from the last binder of [Ξ]: at an assumption
    the held value's witness ([cumulSpec0]-convertible to [ts_i]), at a
    let [subst0 rs_rest b] (the decode of [env_lets]' thunk); [rs] is a
    [subslet] of [Ξ] (assumptions retyped by [typing_subst_congr], lets
    exact) and [conv_subslet] to [ts]. *)
Definition env_holds (P : prog) (Γ Ξ : context) (env : list value) (ts : list term) : Prop :=
  #|env| = #|ts| /\
  forall i d v t, nth_error Ξ i = Some d -> decl_body d = None ->
    nth_error env i = Some v -> nth_error ts i = Some t -> holds P Γ v t.

Definition env_lets (P : prog) (d : nat) (Ξ : context) (env : list value) : Prop :=
  forall i decl b, nth_error Ξ i = Some decl -> decl_body decl = Some b ->
    nth_error env i = inject P d (skipn (S i) env) (trans b).

Axiom inject_holds : spec_env -> forall P Γ env ts Ξ t T v,
  ctx_ok P Γ -> env_holds P Γ Ξ env ts -> env_lets P #|Γ| Ξ env ->
  subslet Σ Γ ts Ξ -> typing Σ (Γ ,,, Ξ) t T ->
  inject P #|Γ| env (trans t) = Some v ->
  ∥ origin P Γ (subst0 ts t) (subst0 ts T) v ∥.

(** [fresh]: the binder entered at depth [#|Γ|] is [tRel 0] in the
    extended context.  Kernel: `FRel 1` with `el_lift`.  Instance: the
    level atom is [twf] (no body, [twa_id]) and decodes through
    [tb_at_level]. *)
Axiom fresh_holds : under_guard (forall P Γ na s A,
  ctx_ok P Γ -> wf_local Σ (Γ ,, vass na s A) ->
  holds P (Γ ,, vass na s A) (fresh P #|Γ|) (tRel 0)).

(** *** The operations *)

(** VL1.  Origin and head exposure, the analogue of L1: on a held value
    of a typed term, [whnf] answers a held value of a convertible term
    that is weak-head normal modulo δ ([whnf_s], the driver's head
    excepted as in L1, or a δ-redex at the bottom of the spine).  Why the
    driver needs it: it is the whole interface to the verdict theorems
    (the heads it compares).  Kernel: `whd_stack`'s contract
    (`conversion.ml:392`).  Values built at δ on answer [whnf_s], at δ
    off [whnf_s + vflex_head]; the cofixpoint steps by [rt_cofix_proj]'s
    origin ([cofix_projection_comparison_sound], as E1), iterated. *)
Axiom whnf_holds : spec_env -> forall n P Γ t A v v',
  typing Σ Γ t A -> holds P Γ v t ->
  whnf n P v = Some v' ->
  ∥ ∑ u, holds P Γ v' u × cumulSpec0 typing Σ Γ Conv t u A × head_exposed Γ u ∥.

(** An answer of [whnf] is its own weak head (il2: [force_val] of a
    forced, well-formed value is itself). *)
Axiom whnf_idem : under_guard (forall P Γ t n v v',
  holds P Γ v t -> whnf n P v = Some v' -> whnf n P v' = Some v').

(** v6.10.  Fuel independence of a weak head: a value that is its own
    weak head at fuel [m] is [whnf]'s answer at every fuel [n] that
    answers.  Why the driver needs it: [vneutral]/[vsingleton] take the
    weak head again at their own fuel (the plug clauses ask for [whnf n P
    v = Some v] at the plug's fuel) and their verdicts read its VIEW;
    [whnf_mono] equates decodes only, so without this a re-taken head
    could view differently (a δ-blocked [HConst] against another head)
    and answer [Some false] on convertible inputs (V5).  Kernel: no fuel
    (`whd_stack` on a whnf is the identity).  Instance: forcing a forced
    value does not read the fuel, so two answering fuels give one answer
    ([whnfc_mono_eq] both ways; C0 deleted the cofixpoint loop); no
    [holds] needed.  Not the
    [n = m] instance of [whnf_idem] (that one starts from an arbitrary
    value), which stays. *)
Axiom whnf_fix : forall n m P v v',
  whnf m P v = Some v -> whnf n P v = Some v' -> v' = v.

(** ARCH-S: an answer of [whnf] on a held value is a weak head ([is_whnf]),
    and a weak head is [whnf]'s answer on itself at every fuel (kernel:
    `whd_stack` on a head-normal [fconstr] is the identity, no fuel).
    Instance: [whnf_idem]'s proof (a forced well-formed value is not a
    thunk, the cofixpoint loop exited) at every fuel ([vwhnf'] reads no
    fuel). *)
Axiom whnf_is_whnf : under_guard (forall P Γ t n v w,
  holds P Γ v t -> whnf n P v = Some w -> is_whnf P w).
Axiom is_whnf_whnf : forall n P w, is_whnf P w -> whnf n P w = Some w.

(** VL1b.  [apply] on held values: the value of the application.  Why
    the driver needs it: η ([template_compare_step]'s product case applies
    both sides to the fresh variable).  Kernel: `get_args`.  il2:
    [ILLazySound.apply_sound] (`:1651`, [ired] of [mkIApps T as]). *)
Axiom apply_holds : spec_env -> forall n P Γ f args A v vs v',
  typing Σ Γ (mkApps f args) A -> holds P Γ v f ->
  Forall2 (fun v a => holds P Γ v a) vs (map aa_arg args) ->
  apply n P v vs = Some v' ->
  ∥ origin P Γ (mkApps f args) A v' ∥.

(** G2a.  A closure of the view ENTERED: applied to the fresh levels of
    its binders it holds its body in the extended context.  Why the
    driver needs it: λ bodies, Π codomains, a block's bodies, a case's
    return clause and branches are compared under their binders
    ([template_compare_step]'s products, [template_compare_recursive_block],
    the case branch of [template_compare_neutral_level]).  Kernel:
    `convert_under_context` (`conversion.ml:881-898`: `mk_clos` of the
    body under `usubs_liftn n`, relevances pushed).  il2: [apply] of the
    closure = [eval] of the body under the environment extended by the
    levels ([apply_sound], [td_clos]).  **LIMIT (C4, v6.3): assumption-only
    contexts.**  A let-bound [Δ] — [case_branch_context] with let-bound
    constructor fields ([cstr_args]), [case_predicate_context] with
    let-bound indices ([ind_indices]) — cannot be entered by this clause,
    and Rocq4All has no [expand_lets] conversion lemma to state another;
    the value driver answers [None] on such cases (the term driver
    handles them through [inst_case_branch_context]).  The kernel
    substitutes a context's lets away (`esubst_of_context`).  v6.6: the
    LIMIT extends to [view_of] ([case_of] gives these closures only at
    let-free contexts; PROVISIONAL, revisit at Fable's review,
    2026-10-26). *)
Axiom closure_enter_holds : spec_env -> forall n P Γ Δ c b B v',
  holds_clos P Γ c Δ b -> assumptions Δ -> wf_local Σ (Γ ,,, Δ) ->
  typing Σ (Γ ,,, Δ) b B ->
  apply n P c (fresh_args P #|Γ| Δ) = Some v' ->
  ∥ origin P (Γ ,,, Δ) b B v' ∥.

(** G2b (v6.3, C3).  A closure INSTANTIATED by held values: the body
    under the substitution, the values typed along the closure's context
    ([subslet], the arguments first argument first as [apply] takes them,
    the substitution last-bound first).  Why the driver needs it: the
    codomain at an argument ([template_apply_type]'s [subst0 [a] B], the
    domains along an application spine, the telescope walk), η's type,
    a case's return clause at the indices and scrutinee, a branch at the
    fields (the singleton step).  Kernel: `mk_clos (usubs_consn …) c`.
    il2: [apply_sound] + [dsubst].  The one-binder form of v6.2
    ([closure_inst_holds]: [Δ = [vass na s A]], [vs = [va]]) is the
    [k = 1] instance ([subslet Σ Γ [a] [vass na s A]] is [typing Σ Γ a
    A], [subst0 (rev [a]) B] is [B {0 := a}]) and is dropped. *)
Axiom closure_subst_holds : spec_env -> forall n P Γ Δ c b vs ts C v',
  holds_clos P Γ c Δ b -> Forall2 (fun v t => holds P Γ v t) vs ts ->
  subslet Σ Γ (List.rev ts) Δ -> typing Σ Γ (subst0 (List.rev ts) b) C ->
  apply n P c vs = Some v' -> ∥ origin P Γ (subst0 (List.rev ts) b) C v' ∥.

(** VL1c.  [unfold1]'s step: one δ step at the blocking position, then
    weak head.  Why the driver needs it: lazy δ, the kernel's "compare,
    then unfold by the oracle" (`conversion.ml:451-481`); "full weak-head
    reduction" is this clause iterated.  Instance: [ih_delta]
    (`ILRed.v:170`) at the blocking position, then [whnf_holds]'s chain
    for the re-run frames; v6.14: the δ-on run's reduction (the body's
    memoised δ-on weak head, the frames re-run at δ on, looped) is in the
    conversion, the answer's witness is its decoding. *)
Axiom unfold1_holds : spec_env -> forall n P Γ t A v v',
  typing Σ Γ t A -> holds P Γ v t ->
  unfold1 n P v = Some (Some v') ->
  ∥ ∑ u, holds P Γ v' u × cumulSpec0 typing Σ Γ Conv t u A × head_exposed Γ u ∥.

(** VL1d.  [unfold1] declines ([Some None]) only on a RIGID weak head: its
    term is [whnf_s] with no δ-redex at the bottom of its spine (and, as
    every weak head, no cofixpoint under a projection there).  Why the driver needs it: the exit of the δ
    loop is a [whnf_s] head whose only remaining driver step is the
    irrelevant case; a [Some false] on two such heads is the case the
    term-level completeness proof handles (V5).  Instance: V2's
    [ihnf_nodelta_split] (the readback at δ off is [ihnf] at δ on, hence
    [whnf_s], or [iflex], which [unfold1] does not decline on).  v6.10:
    the weak-head premise at its own fuel [m] (the driver's δ loop knows
    only that some fuel fixed the value; rigidity is a property of the
    forced value's blocking atom, not of the fuel). *)
Axiom unfold1_rigid : spec_env -> forall n m P Γ t A v,
  typing Σ Γ t A -> holds P Γ v t -> whnf m P v = Some v ->
  unfold1 n P v = Some None ->
  ∥ whnf_s Σ Γ t × (flex_head Γ t -> False) ∥.

(** VL1d'.  Progress: on a held weak head with a δ-redex at the bottom,
    [unfold1] does not decline — a decline is never for lack of a body
    (it may still run out of fuel, [None]).  Instance: the blocking atom
    has a body ([fh_delta]).  v6.13: no longer "steps at some fuel" (and
    no [SN] premise): a lazy instance's thunks keep their creation fuel,
    so at a fixed program an unfolded body may force a shared argument
    to [Tbot] at every fuel, and repairing that on the instance side costs
    a traversal per unfold against the kernel's O(1).  Fuel totality
    comes from reloading at a larger fuel ([load_total] + the mono
    clauses), as for [whnf].  The clause is the contrapositive of
    [unfold1_rigid] (same premises, independent fuels); it is kept as the
    driver-facing statement.  No driver theorem consumes it (V5). *)
Axiom unfold1_progress : spec_env -> forall n m P Γ t A v,
  typing Σ Γ t A -> holds P Γ v t -> whnf m P v = Some v ->
  flex_head Γ t ->
  unfold1 n P v <> Some None.

(** VL4.  The view decodes the value: the frames applied to the head are
    the term (kernel: `term_of_process`; il2: [tdec]'s clauses [td_accu],
    [tda_switch], [tda_proj], [tda_fix], [td_blk], [td_clos], [td_prod],
    [td_fix]).  Instance: the flattening ([vspine]) and the closures built
    for a case frame's predicate and branches (equational lemmas on
    [trbw]). *)
Axiom view_means : spec_env -> forall P Γ t v h K,
  holds P Γ v t -> is_whnf P v -> view P v = (h, K) ->
  exists x, decode_head P #|Γ| h = Some x /\ decode_frames P #|Γ| K x = Some (trans t).

(** VL4b (v6.2, G11).  The view read against the ANNOTATED term: the
    kernel's `(hd, stk)` with the children holding the parent's own
    subterms.  [frames_of x K t]: plugging the frames [K] (innermost
    first) on a hole standing for [x] gives [t]; [head_of x h]: the head
    [h] is the annotated term [x]; [view_of t h K hv]: the view of [t]
    with [hv] the head value ([head P v]).  Why the driver needs it: it
    compares the children at the parent's annotated subterms (the
    codomain at [vass na sA A], a branch under [case_branch_context], a
    block's body under [fix_context]) — the typed facts of
    [TemplateConversionLevel*] are about these subterms, and a child that
    merely has the same erasure would need "equal erasures ⇒ convertible"
    (DeepNormalizationIn, outside the driver set).  A saturated inductive
    or constructor node has no head value of its own (its arguments are
    the first [FApp] frame; V4 packet §4).  The annotations of the frames'
    nodes are existential: the instance chooses them (its witness's). *)
(** A case's children: parameters, indices, the return clause under the
    predicate context, the branches under their contexts.  **LIMIT (C4
    extended, v6.6; PROVISIONAL, revisit at Fable's review, 2026-10-26):**
    the closures are given only at let-free contexts ([assumptions]); a
    let-bearing predicate context (let-bound [ind_indices]) or branch
    context (let-bound [cstr_args]) is the C4 case on which the value
    driver answers [None], so the instance's case closures need not bind
    lets (the kernel's `esubst_of_context` would); on let-free contexts
    nothing changes and the driver stays complete there. *)
Definition case_of (P : prog) (Γ : context) (ci : case_info) (p : predicate term) (brs : list (branch term))
  (mdecl : mutual_inductive_body) (idecl : one_inductive_body)
  (pars pinvs : list value) (pred : value) (brs' : list (list aname * value)) : Type@{value_u} :=
  Forall2 (fun v a => holds P Γ v a) pars p.(pparams) ×
  Forall2 (fun v a => holds P Γ v a) pinvs p.(pindices) ×
  (assumptions (case_predicate_context ci.(ci_ind) mdecl idecl p) ->
   holds_clos P Γ pred (case_predicate_context ci.(ci_ind) mdecl idecl p) p.(preturn)) ×
  (#|brs'| = #|brs|) ×
  (forall i names b br cdecl,
     nth_error brs' i = Some (names, b) -> nth_error brs i = Some br ->
     nth_error idecl.(ind_ctors) i = Some cdecl ->
     names = map decl_name br.(bcontext) /\
     (assumptions (case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl) ->
      holds_clos P Γ b (case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl) br.(bbody))).

Inductive frames_of (P : prog) (Γ : context) (x : term) : list (vframe value) -> term -> Type :=
| fr_nil : frames_of P Γ x [] x
| fr_app vs args K t :
    Forall2 (fun v a => holds P Γ v a) vs (map aa_arg args) ->
    frames_of P Γ (mkApps x args) K t -> frames_of P Γ x (FApp vs :: K) t
| fr_proj p u pars s K t :
    frames_of P Γ (tProj p u pars s x) K t -> frames_of P Γ x (FProj p :: K) t
| fr_fix fixapp na sA sB A B f K t :
    holds P Γ fixapp f ->
    frames_of P Γ (tApp na sA sB A B f x) K t -> frames_of P Γ x (FFix fixapp :: K) t
| fr_case ci p brs mdecl idecl pars pinvs pred brs' K t :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    case_of P Γ ci p brs mdecl idecl pars pinvs pred brs' ->
    frames_of P Γ (tCase ci p x brs) K t ->
    frames_of P Γ x (FCase ci p.(puinst) pars (Some pinvs) (map decl_name p.(pcontext)) pred brs' :: K) t.

(** A recursive block's components: the types held, the bodies closures
    under the block's context. *)
Definition block_of (P : prog) (Γ : context) (mfix : list (aname * value * nat * value))
  (mfix' : mfixpoint) : Type@{value_u} :=
  #|mfix| = #|mfix'| /\
  forall i na ty ra b d,
    nth_error mfix i = Some (na, ty, ra, b) -> nth_error mfix' i = Some d ->
    na = d.(dname) /\ ra = d.(rarg) /\ holds P Γ ty d.(dtype) /\
    holds_clos P Γ b (fix_context mfix') d.(dbody).

Inductive head_of (P : prog) (Γ : context) : term -> vhead value -> Type :=
| ho_sort s : head_of P Γ (tSort s) (HSort s)
| ho_prod na sA sB A B dom cod :
    holds P Γ dom A -> holds_clos P Γ cod [vass na sA A] B ->
    head_of P Γ (tProd na sA sB A B) (HProd na dom cod)
| ho_lambda na sA sB A B b dom body :
    holds P Γ dom A -> holds_clos P Γ body [vass na sA A] b ->
    head_of P Γ (tLambda na sA sB A B b) (HLambda na dom body)
| ho_level l : l < #|Γ| -> head_of P Γ (tRel (#|Γ| - 1 - l)) (HLevel l)
| ho_const c u : head_of P Γ (tConst c u) (HConst c u)
| ho_cofix mfix mfix' idx : block_of P Γ mfix mfix' -> head_of P Γ (tCoFix mfix' idx) (HCoFix mfix idx)
| ho_case ci p c brs mdecl idecl pars pinvs pred cv brs' :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    case_of P Γ ci p brs mdecl idecl pars pinvs pred brs' -> holds P Γ cv c ->
    head_of P Γ (tCase ci p c brs) (HCase ci p.(puinst) pars (Some pinvs) (map decl_name p.(pcontext)) pred cv brs').

(** The arguments of the leading application run of a [frames_of]
    derivation (every [fr_app] before the first other frame), in order. *)
Fixpoint frames_lead_args {P Γ x K t} (D : frames_of P Γ x K t) {struct D} : list app_annot :=
  match D with
  | fr_app _ args _ _ _ D' => args ++ frames_lead_args D'
  | _ => []
  end.

(** v6.12.  A fixpoint's leading arguments are below its recursive index
    or have it IRRELEVANT: the shapes of a fixpoint that il2 leaves
    neutral (FixRel; [ws_fix_short]/[ws_fix_irrel], G14's form), the
    relevant case being an [FFix] frame. *)
Definition fix_lead_ok (mfix : mfixpoint) (idx : nat) (args : list app_annot) : Prop :=
  forall narg fn arg, unfold_fix mfix idx = Some (narg, fn) -> nth_error args narg = Some arg ->
    isSortRel arg.(aa_sdom) Irrelevant.

(** An unapplied inductive or constructor has no argument frame. *)
Definition app_frame (vs : list value) (K : list (vframe value)) : list (vframe value) :=
  match vs with [] => K | _ => FApp vs :: K end.

Inductive view_of (P : prog) (Γ : context) (t : term) : vhead value -> list (vframe value) -> value -> Type :=
| vo_head x B h K hv :
    head_of P Γ x h -> typing Σ Γ x B -> holds P Γ hv x ->
    frames_of P Γ x K t -> view_of P Γ t h K hv
| vo_ind i u args vs K hv :
    Forall2 (fun v a => holds P Γ v a) vs args ->
    frames_of P Γ (tInd i u args) K t -> view_of P Γ t (HInd i u) (app_frame vs K) hv
| vo_construct i k u args vs K hv :
    Forall2 (fun v a => holds P Γ v a) vs args ->
    frames_of P Γ (tConstruct i k u args) K t -> view_of P Γ t (HConstruct i k u) (app_frame vs K) hv
(** v6.12: a fixpoint head with its block, and its leading arguments
    [fix_lead_ok] (replaces [ho_fix] under [vo_head]). *)
| vo_fix mfix mfix' idx B K hv (D : frames_of P Γ (tFix mfix' idx) K t) :
    block_of P Γ mfix mfix' -> typing Σ Γ (tFix mfix' idx) B -> holds P Γ hv (tFix mfix' idx) ->
    fix_lead_ok mfix' idx (frames_lead_args D) -> view_of P Γ t (HFix mfix idx) K hv.

(** The view of a held weak-head value is a view of its annotated term,
    with [head P v] the head value (its own weak head).  Instance (V3):
    an annotated-reduction invariant (the witness [r] with [r →*a t],
    componentwise on the weak-head spine) in place of a conversion;
    [head]: the bottom of the accumulator nest, a subvalue of a [twf]
    value. *)
Axiom view_holds : spec_env -> forall P Γ v t h K,
  holds P Γ v t -> is_whnf P v -> view P v = (h, K) ->
  ∥ view_of P Γ t h K (head P v) ∥ /\ is_whnf P (head P v).

(** The plugged frames' case contexts are let-free (v6.9): at every
    [fr_case] of a [frames_of] derivation, the predicate context and each
    branch context are [assumptions] — the C4 LIMIT on the plug side.
    Instance: V3's [case_extra]/[fr_extra] (`ValuePlugHolds.v`). *)
Definition case_letfree (ci : case_info) (p : predicate term) (brs : list (branch term))
  (mdecl : mutual_inductive_body) (idecl : one_inductive_body) : Prop :=
  assumptions (case_predicate_context ci.(ci_ind) mdecl idecl p) /\
  forall i br cdecl, nth_error brs i = Some br -> nth_error idecl.(ind_ctors) i = Some cdecl ->
    assumptions (case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl).

Fixpoint frames_letfree {P Γ x K t} (D : frames_of P Γ x K t) {struct D} : Prop :=
  match D with
  | fr_nil => True
  | fr_app _ _ _ _ _ D' => frames_letfree D'
  | fr_proj _ _ _ _ _ _ D' => frames_letfree D'
  | fr_fix _ _ _ _ _ _ _ _ _ _ D' => frames_letfree D'
  | fr_case ci p brs mdecl idecl _ _ _ _ _ _ _ _ D' =>
      case_letfree ci p brs mdecl idecl /\ frames_letfree D'
  end.
(** D5′ drop (WP-urp-u8fix): the decode of a case frame on any scrutinee is
    the translation of its PCUIC case node ([decode_frame] slots the
    scrutinee into the frame's decoded parameters, predicate and branches).
    The driver derives it from [view_means] at every case frame of a view,
    let-bearing or not ([ValueDriverSoundD.frames_decoded_of]). *)
Definition case_decodes (P : prog) (Γ : context) (ci : case_info) (p : predicate term) (brs : list (branch term))
  (F : vframe value) : Prop :=
  forall y, decode_frame P #|Γ| F (trans y) = Some (trans (tCase ci p y brs)).

Fixpoint frames_decoded {P Γ x K t} (D : frames_of P Γ x K t) {struct D} : Prop :=
  match D with
  | fr_nil => True
  | fr_app _ _ _ _ _ D' => frames_decoded D'
  | fr_proj _ _ _ _ _ _ D' => frames_decoded D'
  | fr_fix _ _ _ _ _ _ _ _ _ _ D' => frames_decoded D'
  | fr_case ci p brs _ _ pars pinvs pred brs' _ _ _ _ D' =>
      case_decodes P Γ ci p brs (FCase ci p.(puinst) pars (Some pinvs) (map decl_name p.(pcontext)) pred brs') /\
      frames_decoded D'
  end.

(** VL5.  [plug]: the frames of a held weak-head value put back on a held
    head.  Why the driver needs it: its own step (the singleton ι of an
    irrelevant case) is plugged under its frames and sent back to [whnf]
    ([TemplateConversionEngine.engine_whnf_step]).  Kernel: `zip`
    (pure).  il2: a re-run of the frames' rules on the new head ([eval]
    of the frame's code on the new scrutinee; [apply] for [FApp]/[FFix]).
    v6.2: the plugged term is read through [frames_of] (the driver
    derives it with the frames' own annotations, as [view_of] gave them;
    [cumul_typing] types it).  v6.9 restricted it to let-free case frames
    ([frames_letfree], C4); D5′ drop (WP-urp-u8fix): any case frame, the
    derivation [frames_decoded] (each case frame decodes, on any scrutinee,
    to its node's translation; [view_means] gives it for a view's frames)
    — the kernel's [knr] keeps the whole stack after [FCaseInvert]. *)
Axiom plug_holds : spec_env -> forall n P Γ v t h K x t0' t' A v',
  holds P Γ v t -> is_whnf P v -> view P v = (h, K) ->
  holds P Γ x t0' -> forall (D : frames_of P Γ t0' K t'), frames_decoded D -> typing Σ Γ t' A ->
  plug n P K x = Some v' -> ∥ origin P Γ t' A v' ∥.

(** VL5' (v6.8).  [plug] on an innermost PREFIX of the frames: the view's
    frames are [K1 ++ K2] (innermost first) and [K1] is plugged on a held
    [x].  Why the driver needs it: its frame walk ([vframes], the
    kernel's `convert_stacks`, `conversion.ml:800`, which consumes the two
    stacks from the head outwards) carries the value [cur] of the spine
    so far, and after an [FCase]/[FFix] frame that value is the head
    plugged into the frames walked — the kernel's `zip` of the stack's
    consumed part (`cClosure.ml:686`); [inject] builds it only from terms,
    and these frames carry closures.  [plug_holds] is the [K2 = []]
    instance (kept so that its call sites stand).  Instance: V3's
    frame-by-frame [plug_prefix_holds] (`ValuePlugHolds.v`) over frames
    satisfying [vframe_ok], which every frame of a held forced value's
    view, hence of [K1], satisfies; [FCase] re-runs the case from the
    readback codes.  v6.9: on let-free case frames only
    ([frames_letfree], C4). *)
Axiom plug_prefix_holds : spec_env -> forall n P Γ v t h K1 K2 x t0' t1 A v',
  holds P Γ v t -> is_whnf P v -> view P v = (h, K1 ++ K2) ->
  holds P Γ x t0' -> forall (D : frames_of P Γ t0' K1 t1), frames_letfree D -> typing Σ Γ t1 A ->
  plug n P K1 x = Some v' -> ∥ origin P Γ t1 A v' ∥.

(** VL5″ (WP-Q Q3, review F1).  [plug] on an outermost SUFFIX of the
    frames: the view's frames are [K1 ++ K2] and [K2] is plugged on a held
    [x].  Why the driver needs it: the quotient step ([vquot]) replaces the
    eliminator spine (the head and the leading application frames [K1]) by
    its reduct and plugs the frames beyond the application run ([K2]: the
    kernel's [whnf_core] continuing on the reduct under the rest of the
    stack).  Instance: [plug_prefix_holds]'s proof on the other half of
    [view_frames_ok]'s [Forall_app]; any case frame, the derivation
    [frames_decoded] as [plug_holds] (D5′ drop, WP-urp-u8fix). *)
Axiom plug_suffix_holds : spec_env -> forall n P Γ v t h K1 K2 x t0' t2 A v',
  holds P Γ v t -> is_whnf P v -> view P v = (h, K1 ++ K2) ->
  holds P Γ x t0' -> forall (D : frames_of P Γ t0' K2 t2), frames_decoded D -> typing Σ Γ t2 A ->
  plug n P K2 x = Some v' -> ∥ origin P Γ t2 A v' ∥.

(** The fast test is sound: [true] only on values that read back the
    same (then [template_syntactic_sound] gives the conversion, as for
    the term driver's own fast path).  Kernel: `fast_test`. *)
Axiom fast_decode : forall P d v w,
  fast P v w = true -> decode P d v = decode P d w.

(** *** Fuel independence (VL2, the analogue of L2) and totality (VL3,
    the analogue of L3) *)

(** A bigger fuel gives a value with the SAME meaning (not the same
    value: its thunks may be further evaluated; [decode] does not read a
    suspension's state, [trbw_mono]).  il2: [ILLazyMono.eval_mono]
    (`:535`) with the order [tle], and D3's [trbw_mono]. *)
Axiom whnf_mono : forall n n' P d v v' u,
  n <= n' -> whnf n P v = Some v' -> decode P d v' = Some u ->
  exists v'', whnf n' P v = Some v'' /\ decode P d v'' = Some u.
Axiom apply_mono : forall n n' P d v vs v' u,
  n <= n' -> apply n P v vs = Some v' -> decode P d v' = Some u ->
  exists v'', apply n' P v vs = Some v'' /\ decode P d v'' = Some u.
Axiom unfold1_mono : forall n n' P d v r,
  n <= n' -> unfold1 n P v = Some r ->
  exists r', unfold1 n' P v = Some r' /\
    match r, r' with
    | None, None => True
    | Some v', Some v'' => forall u, decode P d v' = Some u -> decode P d v'' = Some u
    | _, _ => False
    end.
Axiom plug_mono : forall n n' P d K x v' u,
  n <= n' -> plug n P K x = Some v' -> decode P d v' = Some u ->
  exists v'', plug n' P K x = Some v'' /\ decode P d v'' = Some u.
Axiom load_mono : forall n n' Γ ts P vs,
  n <= n' -> load n declarations Γ ts = Some (P, vs) ->
  exists P' vs', load n' declarations Γ ts = Some (P', vs') /\
    forall d, map (decode P' d) vs' = map (decode P d) vs.

(** Totality (VL3, v6.2: G8/G9).  Relative to the load fuel, for the
    LOADED goals: a suspension keeps the depth fuel of its creation (il2's
    machine; the kernel has no fuel), so a value loaded at a small fuel is
    held yet forces to no value at any later fuel; what is true is that
    from some fuel on, loading succeeds and every goal's weak head is
    defined.  [wf_local Σ Γ] is asked explicitly (G9: an empty goal list
    has no typing to give it).  No verdict theorem consumes totality
    (E1's and V4's are "iff on decided answers"); it is the engine's own
    L3 analogue: il2's [eval_halts] on [sn_cred_code] (D1) from
    [acc_red1t] (C3), as M2's [reduce_total_proof] did; [load] total on typed input
    (D2's [lazy_front_total] over the goal list).  For cofix-free
    requests ([request_cofree], W-PLAN §14): the front end declines a
    cofixpoint. *)
Axiom load_total : spec_env -> SN Σ -> forall Γ ts As,
  wf_local Σ Γ -> All2 (fun t A => typing Σ Γ t A) ts As ->
  request_cofree declarations (trans_local Γ) (map trans ts) ->
  exists n0, forall n, n0 <= n ->
    exists P vs, load n declarations (trans_local Γ) (map trans ts) = Some (P, vs) /\
      Forall (fun v => exists v', whnf n P v = Some v') vs.

(** *** Declaration views (v6.15): equations only

    Each operation equals a term-level lookup in [declarations] or an
    [inject] of a declared term; none constrains [holds].  The handle
    clause is the only one that is not an equation: equal handles, equal
    keys (a cache indexed by table entries satisfies it because an entry
    determines its key). *)
Axiom lookup_eq : forall P Γ c, ctx_ok P Γ ->
  lookup P c = TemplateConversion.template_lookup declarations c.
Axiom decl_of_eq : forall P Γ w h K c, ctx_ok P Γ -> view P w = (h, K) -> head_name h = Some c ->
  exists r, decl_of P w = option_map (fun D => (r, D)) (TemplateConversion.template_lookup declarations c).
Axiom decl_handle : forall P v w h K h' K' r D D' k k',
  view P v = (h, K) -> view P w = (h', K') ->
  decl_of P v = Some (r, D) -> decl_of P w = Some (r, D') ->
  vhead_key h = Some k -> vhead_key h' = Some k' -> k = k'.
Axiom tele_ctor : forall P Γ w i k u K, ctx_ok P Γ -> view P w = (HConstruct i k u, K) ->
  tele P (DCtor w) = option_map (fun '(md, cd) => TemplateConversion.template_constructor_telescope i u md cd)
    (TemplateConversion.template_constructor declarations i k).
Axiom tele_ind : forall P Γ w i u K, ctx_ok P Γ -> view P w = (HInd i u, K) ->
  tele P (DInd w) = option_map (fun '(md, id) => TemplateConversion.template_inductive_telescope u md id)
    (TemplateConversion.template_inductive declarations i).
Axiom tele_rec : forall P Γ w i u K, ctx_ok P Γ -> view P w = (HInd i u, K) ->
  tele P (DRec w) =
    match TemplateConversion.template_inductive declarations i with
    | Some (md, id) => option_map (fun cd => TemplateConversion.template_constructor_telescope i u md cd)
        (nth_error id.(Ast.Env.ind_ctors) 0)
    | None => None
    end.
Axiom dinject_tele : forall P r tel j decl d env,
  tele P r = Some tel -> nth_error tel j = Some decl ->
  dinject P r j d env = inject P d env (decl_term decl).
Axiom dinject_const : forall P Γ w c u K cb d env, ctx_ok P Γ -> view P w = (HConst c u, K) ->
  TemplateConversion.template_lookup declarations c = Some (Ast.Env.ConstantDecl cb) ->
  dinject P (DConstTy w) 0 d env = inject P d env (subst_instance u cb.(Ast.Env.cst_type)).
Axiom dinject_proj : forall P Γ w i u K md id p pd d env, ctx_ok P Γ -> view P w = (HInd i u, K) ->
  TemplateConversion.template_inductive declarations i = Some (md, id) ->
  nth_error id.(Ast.Env.ind_projs) p = Some pd ->
  dinject P (DProjTy w p) 0 d env = inject P d env (subst_instance u pd.(Ast.Env.proj_type)).

End Spec.
End VALUE_ENGINE.

(** ** Satisfiability, in short (the plan's §2.6 has the argument)

    - V2's G5 is excluded: [fresh_holds] needs [ctx_ok P (Γ ,, vass …)],
      which [ctx_ok_load]/[ctx_ok_push] give only for the LOADED context
      extended by assumptions; two contexts of equal length with
      different let bodies are not both the program's.
    - The clauses are not vacuous for the driver: [load_total] +
      [load_holds] + [holds_means] force every typed problem to load into
      held values decoding to its sides; [whnf_total]/[whnf_holds] force
      answers.  An instance with [holds := False] or [ctx_ok := False]
      cannot prove [load_holds]/[ctx_ok_load] unless [load] never
      answers, against [load_total].  WP-V4's acceptance soundness is
      carried by [holds] alone: its invariant was [means] + the GAPS;
      every GAP is now a clause ([holds_lift] = G1,
      [closure_enter_holds]/[closure_inst_holds] = G2, [decode_case] with
      names = G3, [unfold1] on cofixpoints = G6, [fast_decode]).
    - V2's instance satisfies the clauses it proved:
      [load_holds] is [load_rep1] + [load_means1], [holds_lift] is
      [vrep_weaken] (+ G1 on [vdecode]), [ctx_ok] is the [assumptions Δ]
      premise of its theorems, [holds_means] is the definition. *)

(** ** Part C — departures from the two references, and why

    From Rocq's kernel (`conversion.ml`, `cClosure.ml`):
    1. No `Zshift`/`Zupdate`/`FLIFT`: values carry no explicit lifts (de
       Bruijn levels for binders, closures for everything else) and the
       sharing the update marks provide is the thunk's (`Lazy.t` at
       extraction); the kernel's `fast_test` is [fast].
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
    6. Cofixpoints are inert values; [whnf] unfolds one under a
       projection only (plan §10, Q2; v6.4, G12); the kernel unfolds under
       case too (`knr` `FCoFix`), which Rocq4All's theory forbids.
    7. [whnf] has no δ flag: a thunk forces at the flags of its creation
       (il2's machine).  "Full weak-head reduction with all δ"
       (`conversion.ml:586-589`) is (v6.14) the instance's [unfold1]: a
       δ-on machine run from the blocking atom, looped; a δ-off
       suspension the run meets stays blocked and is stepped by the next
       round (the kernel re-decides δ at every `knr`); the driver's
       [unfold1] loop ends at VL1d.

    From il2 (`lazy/il2/`, `il2proto.ml`, DESIGN.md §43):
    8. Hypotheses are B1's [AHyp] atoms read through V2's tables-at-depth
       [tb_at] (no renumbering, no new [tatom] constructor); binder levels
       are atoms at or above the table's size.
    9. δ write-back (il2's C291, the kernel's `Zupdate`; v6.14, WP-V6a):
       the table write-back is kept (the δ-on link table's suspensions,
       memoised per program: each constant's δ-on weak head is computed
       once) and the compared side's update is the driver's functional
       threading ([unfold1] returns the new value, the driver continues
       with it).  NOT kept: the update seen by OTHER sharers of a thunk
       (il2's `unfold_in`/`t_dnorm`, the kernel's `Zupdate` into shared
       `FCLOS` cells): it needs an identity per thunk, i.e. a store
       threaded through the machine (the heap machine), and il2's
       "silent" `CELL` (in-place write under a functional model) is
       unsound for this driver (two reads of one expression are equal in
       every proof).  Recorded as a LIMIT with its measured ceiling
       (`lazy/gates/WP-V6a.md`).
    10. No universe/relevance oracles inside the engine: the driver's
        [template_universe_comparison] stays where it is.
    11. [decode] is weak-head ([trbw], D3), not il2's strong `trb`.
    12. The invariant [holds] is abstract in the interface (il2's goal-C
        plan states [conv_sound] directly on [tdec]/[twf]); the driver's
        proofs then never unfold the instance.
    13. (v6.15) Declaration views are reached through a VALUE ([dref]),
        not through a key of the view: the kernel's `fconstr` is its own
        key and `Table.lookup` is memoised per environment; here the
        loaded program's tables play the table's role and are fixed at
        [load] (the atom numbering is), so an instance precomputes them
        there.  The driver stays TYPED (plan WP-KP F7): the telescopes
        are the declared ones, only their lookup and translation are
        cached; the kernel's untyped `convert_stacks` on constructor
        arguments is not adopted. *)
