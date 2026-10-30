(* Distributed under the terms of the MIT license. *)
(** * ValueDriverTree.v — the value driver's thirteen functions as fuel-free [lorec] bodies (WP-U7d)

    [LAZY_URP_NOFUEL.md] §1.2–1.3, §3 WP-U7d; interface [lazy/gates/WP-U7a.md].

    ** The body
    [drbody O U oracle m P c : lorec ecall eresult (drresult c)] is the body of the
    call [Cdr U oracle m P c] ([ValueCall.drcall]): the text of
    [ValueDriverBlock.vreduce] ... [vargs] with [match fuel] removed, every
    nested driver call an [o_rec (Cdr U oracle m P c')], every fuelled op an
    [o_rec] of its [ecall] constructor ([Cwhnf], [Capply], [Cunfold1],
    [Cplug]).  U7e's [ebody] has the clause
    [| Cdr U oracle m P c => drbody O U oracle m P c] for the op table [O] below.

    ** WP-U7f3b (§2.6 D1–D5): the mode [m] (D2): [true] is the entry block
    ([ValueDriverBlock L (VGuard1 L)]), whose singleton guard is the call
    [Cdr U oracle false P (Dtypes …)] ([guardT]); [false] is the guard's block
    ([ValueDriverBlock L (VGuard0 L)]), whose guard is the fast test.  [Deqappr],
    [Deqwhnf], [Drigid] carry [rec] (D1, [veta_t]); [vno_fields] (D3)
    and the flex test of [Dreduce]'s δ loop (D4) as in the block.

    The ops that peel no fuel come from a table [O : optree] (U7c writes
    the instance; one table for both engines, dispatching on [pp_delta]):
    - tree fragments (their values hold suspensions at the program fuel,
      i.e. [o_lazy LTop] calls): [ot_inject], [ot_dinject], [ot_view];
    - plain functions: [ot_fresh], [ot_head], [ot_lookup], [ot_decl_of],
      [ot_tele], [ot_fast].
    [vtelescope]'s injector is first-order ([ValueCall.injector]); [injT]
    interprets it.

    ** WP-Q Q3 (LAZY_URP_NOFUEL §2.14 U4/U5): quotients and D7
    [Dquot Γv w] is [ValueDriverBlock.vquot]: the quotient step on a rigid
    weak head, [Some (Some r)] stepped (the plugged reduct), [Some None] no
    step, [None] unknown.  [Dreduce]'s rigid end ([stuck]: [unfold1] answers
    rigid at δ on, or δ off) is [Dquot], then [Dreduce Γv delta r] on a step,
    else [Dsingleton Γv delta w]; [Dsingleton] carries [delta] (D7: the
    singleton step also at δ on) and reduces its reduct at it.  [Dquot]'s
    only driver child is the matched node, [Dreduce Γv true a].  Executor's choice (WP-Q Q3):
    the δ loop and the singleton stay in [Dreduce]'s body after a [Dquot]
    that answers [option (option value)] ("stepped / no step"), so
    [Dreduce]'s rows keep their shape and [Dquot] needs no [delta].

    ** WP-Q Q7 (LAZY_URP_NOFUEL §2.14 U5, Q-R2): stuck eliminator spines
    [Dqnode Γv a] is [ValueDriverBlock.vqnode]: the node check of a stuck
    quotient eliminator spine (the matched node [a] reduced, [Dreduce Γv
    true a], its weak head a neutral that is no [Quot.mk] spine on a plain
    view, its own eliminator spine's node checked again, [Dqnode Γv b]).
    [vplain] no longer reads constants; a rejection ([vreject_t], in
    [Deqwhnf] and [Dneutral]) and [Dcompare]'s type test ([vqok_t]) call
    [Dqnode] on the matched node of a view that is an eliminator spine
    ([vquot_node]).

    ** The one structural change: [vframes]' plug fuel (ValueCall [Dframes])
    [ValueDriverBlock.vframes] carries [m], the fuel at which [vcase_frame]
    plugs ([L.plug m]); [vneutral] passes its own inner fuel, the walk keeps
    it.  A tree has no fuel to store.  [Dframes] instead carries [pl], the
    plugs of every prefix [firstn i K1] (i = 0 .. #|K1|) of the walked
    value's raw view frames, as DEFERRED calls [o_lazy LDepth (Cplug ...)]
    created in [vneutral]'s body ([plugsT]); an [LDepth] call made in the
    body of a call at depth [S n] runs at depth [n] = the [m] the fuelled
    block uses.  [vcase_frame] forces the entry at index
    [#|Kw ++ firstn 1 Kr|] (the walk keeps [Kw ++ Kr] constant).  Hence
    the fuel interpretation equals [vframes] LITERALLY ([plugs_ok],
    [Rsim]'s [s_frames]); no monotonicity is needed.  Cost: [#|K1| + 1]
    suspensions per neutral comparison with frames (never forced unless a
    case frame is reached); domain (U7f): the deferred plugs of the
    prefixes of a weak head's own frames must terminate (the domain is
    strong).

    ** Literal equalities (file [ValueDriverTreeEq.v], functor [ValueDriverTreeEq (L)])
    For [L := LazyValueOperations] / [EagerValueOperations] ([D :=
    ValueDriverBlock L], convertible to [BL]/[BE]), a body [f] with
    [f (Cdr U oracle m P c) = drbody O U oracle m P c], a program [P'] whose
    ops agree with the table and the op calls ([ops_agree], hypotheses
    U7e discharges from U7b/U7c's equalities):
    - [driver_sim]: [Rsim n (f_fuel f ebot N n)] for every [n], i.e.
      [f_fuel f ebot N n (Cdr U oracle (strip P') (Dcompare Γv A s v1 v2)) =
       D.vcompare U oracle P' n Γv A s v1 v2] and the eleven companions
      ([Dframes]: under [plugs_ok m ...], for the fuelled [m]);
    - [value_compare_f_eq]: [value_compare_f N = D.value_compare … N]
      (the syntactic test at fuel [N], as [D]);
    - [value_compare_tf_cases]: the fuel-free entry's text with a
      syntactic test [seq] sound for the fuelled one
      ([template_syntax_equal_s], U7c): the shortcut's acceptance, or the
      driver path's answer [value_compare_nos … N].
    Concrete instances at the end of [ValueDriverTreeEq.v] ([BL], [BE]).
    [value_compare_tf]/[value_compare_f] (end of this file): the entry's text
    with [f_fuel f ebot N N] for [computational_pfix ebody]. *)
From Stdlib Require Import List PArith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.SafeChecker Require Import TemplateConversion.
From MetaRocq.SafeChecker Require TemplateConversionPartial.
From MetaRocq.Common Require Environment.
From IL2 Require Thunk ILLazyMachine.
From MetaRocq.Lazy Require Import ValueSpec PartialLazy PartialLazyFuel ValueCall.
From MetaRocq.Lazy Require TemplateSyntacticShortcut.
Import ListNotations.

Set Default Goal Selector "!".


Local Abbreviation Tr X := (lorec ecall eresult X).
Local Abbreviation thunk := Thunk.Thunk.thunk.

(** ** The op table (U7c's instance) *)

Record optree : Type := mkoptree {
  ot_inject  : pprog -> nat -> list tvalue -> Ast.term -> Tr (option tvalue);
  ot_dinject : pprog -> dref tvalue -> nat -> nat -> list tvalue -> Tr (option tvalue);
  ot_view    : pprog -> tvalue -> Tr vview;
  ot_fresh   : pprog -> nat -> tvalue;
  ot_head    : pprog -> tvalue -> tvalue;
  ot_lookup  : pprog -> kername -> option Ast.Env.global_decl;
  ot_decl_of : pprog -> tvalue -> option (positive * Ast.Env.global_decl);
  ot_tele    : pprog -> dref tvalue -> option Ast.Env.context;
  ot_fast    : pprog -> tvalue -> tvalue -> bool
}.

(** ** The block's helpers that read no program (copies of [ValueDriverBlock]'s, on [tvalue]) *)

Definition vflex (h : vhead tvalue) : option (kername + nat) :=
  match h with HConst c _ => Some (inl c) | HLevel l => Some (inr l) | _ => None end.

Definition vkey_eqb (k k' : kername + nat) : bool :=
  match k, k' with
  | inl c, inl c' => eqb c c' | inr l, inr l' => Nat.eqb l l' | _, _ => false
  end.

Definition level_type (Γv : list tvalue) (l : nat) : option tvalue := nth_error Γv (#|Γv| - 1 - l).

Fixpoint vnorm (K : list (vframe tvalue)) : list (vframe tvalue) :=
  match K with
  | [] => []
  | FApp xs :: K =>
    match vnorm K with
    | FApp ys :: K' => FApp (xs ++ ys) :: K'
    | K' => FApp xs :: K'
    end
  | F :: K => F :: vnorm K
  end.

Definition vsplit_args (K : list (vframe tvalue)) : option (list tvalue) :=
  match K with [] => Some [] | [FApp a] => Some a | _ => None end.

Fixpoint vapp_run (K : list (vframe tvalue)) : list (vframe tvalue) * list (vframe tvalue) :=
  match K with
  | FApp xs :: K => let '(a, b) := vapp_run K in (FApp xs :: a, b)
  | _ => ([], K)
  end.

Definition vrels (m off : nat) : list Ast.term := map (fun i => Ast.tRel (off + m - 1 - i)) (seq 0 m).

Definition vno_lets (ctx : Ast.Env.context) : bool :=
  forallb (fun d => match d.(TemplateBasicAst.decl_body) with None => true | Some _ => false end) ctx.

Definition vframe_lets_ok
  (ind : inductive -> option (Ast.Env.mutual_inductive_body * Ast.Env.one_inductive_body))
  (F : vframe tvalue) : bool :=
  match F with
  | FCase ci _ _ _ _ _ _ =>
    match ind ci.(ci_ind) with
    | Some (md, id) =>
      vno_lets md.(Ast.Env.ind_params) && vno_lets id.(Ast.Env.ind_indices)
        && forallb (fun cd => vno_lets cd.(Ast.Env.cstr_args)) id.(Ast.Env.ind_ctors)
    | None => false
    end
  | _ => true
  end.

Definition vplain_frame
  (ind : inductive -> option (Ast.Env.mutual_inductive_body * Ast.Env.one_inductive_body))
  (F : vframe tvalue) : bool :=
  match F with
  | FFix _ => false
  | FApp [] => false
  | FCase _ _ _ None _ _ _ => false
  | FCase ci _ _ (Some _) _ _ _ =>
    match ind ci.(ci_ind) with
    | Some (_, id) => match id.(Ast.Env.ind_relevance) with Relevant => true | Irrelevant => false end
    | None => false
    end
  | _ => true
  end.

(** WP-Q Q3/Q7: the quotient helpers ([ValueDriverBlock]'s [vframe_args],
    [vapp_args], [vquot_matched], [vquot_node], [vnode_head]). *)
Definition vframe_args (F : vframe tvalue) : list tvalue := match F with FApp xs => xs | _ => [] end.

Definition vapp_args (K : list (vframe tvalue)) : list tvalue := concat (map vframe_args K).

Definition vquot_matched (cb : Ast.Env.constant_body) : option nat :=
  match cb.(Ast.Env.cst_quot) with
  | Some Environment.QuotLift => Some 5
  | Some Environment.QuotInd => Some 4
  | _ => None
  end.

Definition vquot_node (cst : kername -> option Ast.Env.constant_body) (hK : vview) : option tvalue :=
  match hK with
  | (HConst c _, K) =>
    match cst c with
    | Some cb =>
      match vquot_matched cb with
      | Some k => nth_error (vapp_args (fst (vapp_run K))) k
      | None => None
      end
    | None => None
    end
  | _ => None
  end.

Definition vplain_head (h : vhead tvalue) (K : list (vframe tvalue)) : bool :=
  match h with
  | HCase _ _ _ _ _ _ _ _ => false
  | _ => true
  end.

Definition vplain
  (ind : inductive -> option (Ast.Env.mutual_inductive_body * Ast.Env.one_inductive_body))
  (hK : vhead tvalue * list (vframe tvalue)) : bool :=
  vplain_head (fst hK) (snd hK) && forallb (vplain_frame ind) (snd hK).

Definition vnode_head (cst : kername -> option Ast.Env.constant_body) (h : vhead tvalue) : bool :=
  match h with
  | HLevel _ | HFix _ _ => true
  | HConst c _ =>
    match cst c with
    | Some cb => match cb.(Ast.Env.cst_quot) with Some Environment.QuotMk => false | _ => true end
    | None => true
    end
  | _ => false
  end.

Definition vframe_kind (F : vframe tvalue) : nat :=
  match F with FApp _ => 0 | FCase _ _ _ _ _ _ _ => 1 | FProj _ => 2 | FFix _ => 3 end.

Definition value_goals (Γ : Ast.Env.context) (A t u : Ast.term) : list Ast.term :=
  A :: t :: u :: mapi (fun j d => Ast.lift (S j) 0 d.(TemplateBasicAst.decl_type)) Γ.

(** ** The block's helpers that read the program, over the op they read *)

Definition vdecl_ind_g (decl_of : tvalue -> option (positive * Ast.Env.global_decl)) (w : tvalue) (i : inductive)
  : option (Ast.Env.mutual_inductive_body * Ast.Env.one_inductive_body) :=
  match decl_of w with
  | Some (_, Ast.Env.InductiveDecl md) =>
    option_map (fun id => (md, id)) (nth_error md.(Ast.Env.ind_bodies) i.(inductive_ind))
  | _ => None
  end.

Definition vinductive_g (lookup : kername -> option Ast.Env.global_decl) (i : inductive)
  : option (Ast.Env.mutual_inductive_body * Ast.Env.one_inductive_body) :=
  match lookup i.(inductive_mind) with
  | Some d =>
    match d with
    | Ast.Env.InductiveDecl md => option_map (fun id => (md, id)) (nth_error md.(Ast.Env.ind_bodies) i.(inductive_ind))
    | _ => None
    end
  | None => None
  end.

(** WP-Q Q3: [ValueDriverBlock.vconstant] and [vquot_mk], over the op they read. *)
Definition vconstant_g (lookup : kername -> option Ast.Env.global_decl) (c : kername) : option Ast.Env.constant_body :=
  match lookup c with Some (Ast.Env.ConstantDecl cb) => Some cb | _ => None end.

Definition vquot_mk_g (decl_of : tvalue -> option (positive * Ast.Env.global_decl)) (a : tvalue) (ha : vview)
  : option tvalue :=
  match ha with
  | (HConst _ _, Ka) =>
    match vsplit_args (vnorm Ka), decl_of a with
    | Some [_; _; m3], Some (_, Ast.Env.ConstantDecl cb) =>
      match cb.(Ast.Env.cst_quot) with Some Environment.QuotMk => Some m3 | _ => None end
    | _, _ => None
    end
  | _ => None
  end.

Definition vsame_g (decl_of : tvalue -> option (positive * Ast.Env.global_decl)) (w1 w2 : tvalue) : bool :=
  match decl_of w1, decl_of w2 with
  | Some (r, _), Some (r', _) => Pos.eqb r r'
  | _, _ => false
  end.

Definition vkey_same_g (decl_of : tvalue -> option (positive * Ast.Env.global_decl)) (w1 w2 : tvalue)
  (k k' : kername + nat) : bool :=
  match k, k' with
  | inl c, inl c' => if vsame_g decl_of w1 w2 then true else eqb c c'
  | _, _ => vkey_eqb k k'
  end.

Definition vfresh_env_g (fresh : nat -> tvalue) (d o : nat) : list tvalue :=
  List.rev (map (fun j => fresh (d + j)) (seq 0 o)).

(** WP-U7f3b (§2.6 D1, D3): [ValueDriverBlock]'s [vno_reject], [vctor], [vno_fields]. *)
Definition vno_reject (r : option bool) : option bool :=
  match r with Some false => None | r => r end.

Definition vctor (hK : vview) : bool := match fst hK with HConstruct _ _ _ => true | _ => false end.

Definition vno_fields (ctx : Ast.Env.context) : bool := match ctx with [] => true | _ => false end.

(** D1 (§2.6 addendum 4, the kernel's finiteness guard of
    [eta_expand_ind_stack], [cClosure.ml:955]): no record η at a coinductive
    record; [negb (isCoFinite r)], as the measure's [peta]. *)
Definition vnot_cofinite (r : recursivity_kind) : bool := match r with CoFinite => false | _ => true end.

(** WP-U7f3b D6: [ValueDriverBlock.vd6], over the [decl_of] it reads. *)
Definition vd6_g (decl_of : tvalue -> option (positive * Ast.Env.global_decl)) (A' : tvalue) (hA : vview) : option bool :=
  match hA with
  | (HSort _, _) | (HLevel _, _) | (HConst _ _, _) => Some false
  | (HInd i _, _) =>
    match vdecl_ind_g decl_of A' i with
    | Some (_, id) => if template_eta_record id then None else Some false
    | None => None
    end
  | _ => None
  end.

(** ** Tree combinators *)

Definition bindO {X Y} (t : Tr (option X)) (k : X -> Tr (option Y)) : Tr (option Y) :=
  orec_bind t (fun o => match o with Some x => k x | None => o_ret None end).

Definition andT (a : Tr (option bool)) (b : unit -> Tr (option bool)) : Tr (option bool) :=
  orec_bind a (fun x => match x with Some true => b tt | Some false => o_ret (Some false) | None => o_ret None end).

Fixpoint mapT {X Y} (g : X -> Tr (option Y)) (l : list X) : Tr (option (list Y)) :=
  match l with
  | [] => o_ret (Some [])
  | x :: l => bindO (g x) (fun y => bindO (mapT g l) (fun ys => o_ret (Some (y :: ys))))
  end.

Definition whnfT {Y} (P : pprog) (v : tvalue) (k : tvalue -> Tr (option Y)) : Tr (option Y) :=
  o_rec (Cwhnf P v) (fun o : option tvalue => match o with Some w => k w | None => o_ret None end).

Definition applyT {Y} (P : pprog) (v : tvalue) (vs : list tvalue) (k : tvalue -> Tr (option Y)) : Tr (option Y) :=
  o_rec (Capply P v vs) (fun o : option tvalue => match o with Some w => k w | None => o_ret None end).

Definition plugT {Y} (P : pprog) (K : list (vframe tvalue)) (h : tvalue) (k : tvalue -> Tr (option Y)) : Tr (option Y) :=
  o_rec (Cplug P K h) (fun o : option tvalue => match o with Some w => k w | None => o_ret None end).

(** The deferred plugs of the prefixes [firstn i K], [i = j .. j + k - 1]. *)
Fixpoint mkplugs (P : pprog) (h : tvalue) (K : list (vframe tvalue)) (j k : nat) : Tr (list (thunk (option tvalue))) :=
  match k with
  | 0 => o_ret []
  | S k => o_lazy LDepth (Cplug P (firstn j K) h) (fun th =>
             orec_bind (mkplugs P h K (S j) k) (fun l => o_ret (th :: l)))
  end.

Section Body.
Context (O : optree) (U : template_universe_comparison)
  (oracle : kername + nat -> kername + nat -> bool) (m : bool) (P : pprog).

Local Abbreviation fresh := (ot_fresh O P).
Local Abbreviation lookup := (ot_lookup O P).
Local Abbreviation decl_of := (ot_decl_of O P).
Local Abbreviation inject := (ot_inject O P).

Definition callR (c : drcall) : Tr (drresult c) := o_tail (Cdr U oracle m P c) eq_refl.

(** WP-U7f3b (§2.6 D2): the singleton guard.  At [m = true] (the entry
    block, [ValueDriverBlock.VGuard1]) the types comparison of the guard's
    block ([m = false]); at [m = false] the fast test, else [None]
    ([ValueDriverBlock.VGuard0]): a guard inside a guard falls back. *)
Definition guardT (Γv : list tvalue) (A B : tvalue) : Tr (option bool) :=
  if m then o_rec (Cdr U oracle false P (Dtypes Γv A B)) o_ret
  else o_ret (if ot_fast O P A B then Some true else None).

Definition plugsT (w : tvalue) (K : list (vframe tvalue)) : Tr (list (thunk (option tvalue))) :=
  mkplugs P (ot_head O P w) K 0 (S #|K|).

(** WP-Q Q7: [ValueDriverBlock.vqok] at the node check [Dqnode], and
    [ValueDriverBlock.vreject] over it. *)
Definition vqok_t (Γv : list tvalue) (hK : vview) : Tr (option bool) :=
  match vquot_node (vconstant_g lookup) hK with
  | Some a => callR (Dqnode Γv a)
  | None => o_ret (Some true)
  end.

Definition vreject_t (Γv : list tvalue) (hK1 hK2 : vview) (r : option bool) : Tr (option bool) :=
  match r with
  | Some false =>
    if vplain (vinductive_g lookup) hK1 && vplain (vinductive_g lookup) hK2 then
      orec_bind (vqok_t Γv hK1) (fun q1 : option bool =>
      orec_bind (vqok_t Γv hK2) (fun q2 : option bool =>
      o_ret (match q1, q2 with Some true, Some true => Some false | _, _ => None end)))
    else o_ret None
  | r => o_ret r
  end.

Definition injT (inj : injector) (j d : nat) (env : list tvalue) : Tr (option tvalue) :=
  match inj with
  | IjOf tel => match nth_error tel j with Some decl => inject d env (decl_term decl) | None => o_ret None end
  | IjDecl r => ot_dinject O P r j d env
  end.

Definition vprojs_t (d : nat) (ind : inductive) (npars count : nat) (v : tvalue) : Tr (option (list tvalue)) :=
  mapT (fun k => inject d [v] (Ast.tProj (mkProjection ind npars k) (Ast.tRel 0))) (seq 0 count).

(** §2.6 addendum 4: [ValueDriverBlock.vprefill]. *)
Fixpoint vprefill_t (r : dref tvalue) (d j : nat) (values : list tvalue) (tel : Ast.Env.context)
  (xs : list tvalue) : Tr (option (list tvalue)) :=
  match tel with
  | [] => o_ret (Some values)
  | decl :: tel =>
    match decl.(TemplateBasicAst.decl_body) with
    | Some _ => bindO (ot_dinject O P r j d values) (fun bv => vprefill_t r d (S j) (bv :: values) tel xs)
    | None => match xs with x :: xs => vprefill_t r d (S j) (x :: values) tel xs | [] => o_ret None end
    end
  end.

Fixpoint vfield_types_t (d : nat) (pars : list tvalue) (fields : Ast.Env.context) : Tr (option (list tvalue)) :=
  match fields with
  | [] => o_ret (Some [])
  | dcl :: rest =>
    bindO (inject (d + #|rest|) (vfresh_env_g fresh d #|rest| ++ List.rev pars) dcl.(TemplateBasicAst.decl_type)) (fun ty =>
    bindO (vfield_types_t d pars rest) (fun tys => o_ret (Some (ty :: tys))))
  end.

Definition vpred_types_t (d : nat) (ci : case_info) (u : Instance.t) (md : Ast.Env.mutual_inductive_body)
  (id : Ast.Env.one_inductive_body) (pars : list tvalue) (pn : list aname) : Tr (option (list tvalue)) :=
  match template_predicate_context ci md id
    {| Ast.puinst := u; Ast.pparams := vrels #|pars| 0; Ast.pcontext := pn;
       Ast.preturn := Ast.tRel 0; Ast.pinvert := None |} with
  | Some pctx => vfield_types_t d pars pctx
  | None => o_ret None
  end.

Definition vbranch_type_t (d : nat) (ci : case_info) (u : Instance.t) (md : Ast.Env.mutual_inductive_body)
  (cd : Ast.Env.constructor_body) (k : nat) (pars : list tvalue) (pred : tvalue) (names : list aname)
  : Tr (option (list tvalue * tvalue)) :=
  let m := #|pars| in
  match template_fields_context ci.(ci_ind) u md cd (vrels m 0) names with
  | None => o_ret None
  | Some fields =>
  let kf := #|fields| in
  bindO (vfield_types_t d pars fields) (fun tys =>
  match template_parameter_values md u (vrels m 0) with
  | None => o_ret None
  | Some values =>
  let envR := vfresh_env_g fresh d kf ++ List.rev pars in
  bindO (mapT (fun t => inject (d + kf) envR (Ast.subst values kf
    (Ast.subst (template_inductive_subst ci.(ci_ind) u md)
      (#|md.(Ast.Env.ind_params)| + kf) (subst_instance u t)))) cd.(Ast.Env.cstr_indices)) (fun idx =>
  bindO (inject (d + kf) envR (Ast.mkApps (Ast.tConstruct ci.(ci_ind) k u)
    (map (Ast.lift kf 0) (vrels m 0) ++ template_context_arguments fields 0))) (fun cstr =>
  applyT P pred (idx ++ [cstr]) (fun vr => o_ret (Some (tys, vr)))))
  end)
  end.

Fixpoint vbranches_t (Γv : list tvalue) (ci : case_info) (u : Instance.t) (md : Ast.Env.mutual_inductive_body)
  (ctors : list Ast.Env.constructor_body) (pars : list tvalue) (pred : tvalue)
  (k : nat) (bs1 bs2 : list (list aname * tvalue)) {struct bs1} : Tr (option bool) :=
  match bs1, bs2 with
  | [], [] => o_ret (Some true)
  | (names, b1) :: bs1, (_, b2) :: bs2 =>
    match nth_error ctors k with
    | None => o_ret None
    | Some cd =>
    bindO (vbranch_type_t #|Γv| ci u md cd k pars pred names) (fun '(tys, vty) =>
    let ys := map (fun j => fresh (#|Γv| + j)) (seq 0 #|tys|) in
    applyT P b1 ys (fun v1 =>
    applyT P b2 ys (fun v2 =>
    andT (callR (Dcompare (tys ++ Γv) vty (template_relevance_sort ci.(ci_relevance)) v1 v2)) (fun _ =>
      vbranches_t Γv ci u md ctors pars pred (S k) bs1 bs2))))
    end
  | _, _ => o_ret (Some false)
  end.

Definition vcase_step_t (Γv : list tvalue)
  (ci : case_info) (u : Instance.t) (pars inv : list tvalue) (pn : list aname) (pred c : tvalue)
  (brs : list (list aname * tvalue))
  (ci' : case_info) (u' : Instance.t) (pars' inv' : list tvalue) (pred' c' : tvalue)
  (brs' : list (list aname * tvalue)) (w : tvalue) (K1 K2 : list (vframe tvalue))
  (pl : list (thunk (option tvalue))) : Tr (option bool) :=
  if eqb ci ci' then
    match vinductive_g lookup ci.(ci_ind) with
    | None => o_ret None
    | Some (md, id) =>
    if vno_lets md.(Ast.Env.ind_params) && vno_lets id.(Ast.Env.ind_indices)
       && forallb (fun cd => vno_lets cd.(Ast.Env.cstr_args)) id.(Ast.Env.ind_ctors) then
      let d := #|Γv| in
      andT (o_ret (U.(template_instance_compare) u u')) (fun _ =>
      andT (callR (Dtelescope Γv [] (template_inductive_telescope u md id)
              (IjOf (template_inductive_telescope u md id)) 0 (pars ++ inv) (pars' ++ inv'))) (fun _ =>
      bindO (inject d (List.rev (pars ++ inv))
          (Ast.mkApps (Ast.tInd ci.(ci_ind) u) (vrels (#|pars| + #|inv|) 0))) (fun ity =>
      andT (callR (Dcompare Γv ity (subst_instance u id.(Ast.Env.ind_sort)) c c')) (fun _ =>
      bindO (vpred_types_t d ci u md id pars pn) (fun ptys =>
      let xs := map (fun j => fresh (d + j)) (seq 0 #|ptys|) in
      applyT P pred xs (fun r1 =>
      applyT P pred' xs (fun r2 =>
      andT (callR (Dtypes (ptys ++ Γv) r1 r2)) (fun _ =>
      andT (vbranches_t Γv ci u md id.(Ast.Env.ind_ctors) pars pred 0 brs brs') (fun _ =>
      applyT P pred (inv ++ [c]) (fun ty =>
      callR (Dframes Γv w [] K1 ty (ot_head O P w) (vnorm K1) (vnorm K2) pl)))))))))))
    else o_ret None
    end
  else o_ret (Some false).

Definition vcase_frame_t (Γv : list tvalue) (w : tvalue) (Kw Kr : list (vframe tvalue)) (cur : tvalue)
  (ci : case_info) (u : Instance.t) (pars inv : list tvalue) (pn : list aname) (pred : tvalue)
  (brs : list (list aname * tvalue))
  (ci' : case_info) (u' : Instance.t) (pars' inv' : list tvalue) (pred' : tvalue)
  (brs' : list (list aname * tvalue)) (K1 K2 : list (vframe tvalue))
  (pl : list (thunk (option tvalue))) : Tr (option bool) :=
  if eqb ci ci' then
    match vinductive_g lookup ci.(ci_ind) with
    | None => o_ret None
    | Some (md, id) =>
    if vno_lets md.(Ast.Env.ind_params) && vno_lets id.(Ast.Env.ind_indices)
       && forallb (fun cd => vno_lets cd.(Ast.Env.cstr_args)) id.(Ast.Env.ind_ctors) then
      let d := #|Γv| in
      andT (o_ret (U.(template_instance_compare) u u')) (fun _ =>
      andT (callR (Dtelescope Γv [] (template_inductive_telescope u md id)
              (IjOf (template_inductive_telescope u md id)) 0 (pars ++ inv) (pars' ++ inv'))) (fun _ =>
      bindO (vpred_types_t d ci u md id pars pn) (fun ptys =>
      let xs := map (fun j => fresh (d + j)) (seq 0 #|ptys|) in
      applyT P pred xs (fun r1 =>
      applyT P pred' xs (fun r2 =>
      andT (callR (Dtypes (ptys ++ Γv) r1 r2)) (fun _ =>
      andT (vbranches_t Γv ci u md id.(Ast.Env.ind_ctors) pars pred 0 brs brs') (fun _ =>
      applyT P pred (inv ++ [cur]) (fun ty =>
      let Kw' := Kw ++ firstn 1 Kr in
      match nth_error pl #|Kw'| with
      | None => o_ret None
      | Some th =>
        match Thunk.Thunk.force th with
        | None => o_ret None
        | Some cur' => callR (Dframes Γv w Kw' (skipn 1 Kr) ty cur' K1 K2 pl)
        end
      end))))))))
    else o_ret None
    end
  else o_ret (Some false).

Fixpoint vblock_types_t (Γv : list tvalue) (ds es : list (aname * tvalue * nat * tvalue)) : Tr (option bool) :=
  match ds, es with
  | [], [] => o_ret (Some true)
  | (na, ty, r, _) :: ds, (na', ty', r', _) :: es =>
    if Nat.eqb r r' && eqb na.(binder_relevance) na'.(binder_relevance) then
      andT (callR (Dtypes Γv ty ty')) (fun _ => vblock_types_t Γv ds es)
    else o_ret (Some false)
  | _, _ => o_ret (Some false)
  end.

Fixpoint vblock_bodies_t (Γv' xs : list tvalue) (ds es : list (aname * tvalue * nat * tvalue)) : Tr (option bool) :=
  match ds, es with
  | [], [] => o_ret (Some true)
  | (na, ty, _, b) :: ds, (_, _, _, b') :: es =>
    applyT P b xs (fun v1 =>
    applyT P b' xs (fun v2 =>
    andT (callR (Dcompare Γv' ty (template_relevance_sort na.(binder_relevance)) v1 v2)) (fun _ =>
      vblock_bodies_t Γv' xs ds es)))
  | _, _ => o_ret (Some false)
  end.

(** WP-U7f3b D6: [ValueDriverBlock.vbare] and [vleaf]. *)
Definition vbare_t (v : tvalue) : Tr (option nat) :=
  whnfT P v (fun w =>
  orec_bind (ot_view O P w) (fun hw =>
  match hw with
  | (HLevel l, []) =>
    o_rec (Cunfold1 P w) (fun o : option (option tvalue) =>
      match o with Some None => o_ret (Some l) | _ => o_ret None end)
  | _ => o_ret None
  end)).

Definition vleaf_t (A' : tvalue) (hA : vview) (v1 v2 : tvalue) : Tr (option (option bool)) :=
  orec_bind (vbare_t v1) (fun o1 =>
  orec_bind (vbare_t v2) (fun o2 =>
  match o1, o2 with
  | Some l, Some l' => o_ret (Some (if Nat.eqb l l' then Some true else vd6_g decl_of A' hA))
  | _, _ => o_ret None
  end)).

(** WP-U7f3b (§2.6 D1): [ValueDriverBlock.veta], record η against a constructor. *)
Definition veta_t (Γv : list tvalue) (left : bool) (wc wo : tvalue) (hKc : vview) : Tr (option bool) :=
  match hKc with
  | (HConstruct i _ _, K) =>
    match vdecl_ind_g decl_of wc i with
    | None => o_ret None
    | Some (md, id) =>
      if template_eta_record id && vnot_cofinite md.(Ast.Env.ind_finite) then
        match ot_tele O P (DCtor wc) with
        | None => o_ret None
        | Some tl =>
        match vsplit_args (vnorm K) with
        | None => o_ret None
        | Some a =>
        bindO (vprojs_t #|Γv| i md.(Ast.Env.ind_npars) #|id.(Ast.Env.ind_projs)| wo) (fun p =>
        bindO (vprefill_t (DCtor wc) #|Γv| 0 [] (firstn #|md.(Ast.Env.ind_params)| tl)
          (firstn md.(Ast.Env.ind_npars) a)) (fun pv =>
        let f := skipn md.(Ast.Env.ind_npars) a in
        orec_bind (callR (Dtelescope Γv pv (skipn #|md.(Ast.Env.ind_params)| tl) (IjDecl (DCtor wc))
            #|md.(Ast.Env.ind_params)| (if left then f else p) (if left then p else f)))
          (fun r : option bool => o_ret (match r with Some true => Some true | _ => None end))))
        end
        end
      else o_ret None
    end
  | _ => o_ret None
  end.

(** *** The thirteen bodies *)

Definition drbody (c : drcall) : Tr (drresult c) :=
  match c return Tr (drresult c) with
  | Dreduce Γv delta v =>
    (* WP-Q Q3 / D7 (§2.14 U4): the rigid end of the δ loop ([stuck]) takes
       the quotient step, then the singleton step, at either [delta] *)
    (* ARCH-S: ONE weak head and ONE view per stuck point, handed to the
       driver's steps and returned (the kernel's [whd_stack]'s [(hd, stk)]) *)
    whnfT P v (fun w =>
    orec_bind (ot_view O P w) (fun hw =>
    let stuck (_ : unit) : Tr (option (tvalue * vview)) :=
      orec_bind (callR (Dquot Γv w hw)) (fun o : option (option tvalue) =>
        match o with
        | Some (Some r) => callR (Dreduce Γv delta r)
        | Some None => callR (Dsingleton Γv delta w hw)
        | None => o_ret None
        end) in
    if delta then
      match vflex (fst hw) with
      | Some _ =>
        o_rec (Cunfold1 P w) (fun o : option (option tvalue) =>
          match o with
          | Some (Some w') => callR (Dreduce Γv delta w')
          | Some None => stuck tt
          | None => o_ret None
          end)
      | None => stuck tt
      end
    else stuck tt))

  | Dquot Γv w hK =>
    (* WP-Q Q3: [ValueDriverBlock.vquot] (§2.14 U4); ARCH-S: [w] a weak head, [hK] its view *)
    match hK with
    | (HConst _ u, K) =>
      match decl_of w with
      | Some (_, Ast.Env.ConstantDecl cb) =>
        match vquot_matched cb with
        | None => o_ret (Some None)
        | Some matched =>
          let '(apps, K') := vapp_run K in
          let args := vapp_args apps in
          match nth_error args matched with
          | None => o_ret (Some None)
          | Some a =>
            match TemplateConversionPartial.TemplatePartial.template_quot_relevance cb u matched with
            | Some Relevant =>
              orec_bind (callR (Dreduce Γv true a)) (fun oa : option (tvalue * vview) =>
              match oa with
              | None => o_ret None
              | Some (a', ha) =>
                match vquot_mk_g decl_of a' ha, nth_error args 3 with
                | Some m3, Some fn =>
                  (* any frames, as [Dsingleton] (D5′ drop) *)
                  applyT P fn (m3 :: skipn (S matched) args) (fun r =>
                  plugT P K' r (fun r' => o_ret (Some (Some r'))))
                | _, _ => o_ret (Some None)
                end
              end)
            | _ => o_ret (Some None)
            end
          end
        end
      | _ => o_ret (Some None)
      end
    | _ => o_ret (Some None)
    end

  | Dqnode Γv a =>
    (* WP-Q Q7: [ValueDriverBlock.vqnode] *)
    bindO (callR (Dreduce Γv true a)) (fun '(a', ha) =>
    if vnode_head (vconstant_g lookup) (fst ha) && vplain (vinductive_g lookup) ha then
      match vquot_node (vconstant_g lookup) ha with
      | Some b => callR (Dqnode Γv b)
      | None => o_ret (Some true)
      end
    else o_ret (Some false))

  | Dsingleton Γv delta w hK =>
    (* ARCH-S: [w] a weak head, [hK] its view *)
    match hK with
    | (HCase ci u pars (Some inv) pn pred c [(names, b)], K) =>
      match vinductive_g lookup ci.(ci_ind) with
      | None => o_ret None
      | Some (md, id) =>
      match id.(Ast.Env.ind_relevance), id.(Ast.Env.ind_ctors), id.(Ast.Env.ind_kelim) with
      | Irrelevant, [cd], IntoAny =>
        if vno_lets md.(Ast.Env.ind_params) && vno_lets id.(Ast.Env.ind_indices)
           && vno_fields cd.(Ast.Env.cstr_args) then
          let m := #|pars| in
          let ninv := #|inv| in
          let d := #|Γv| in
          match template_fields_context ci.(ci_ind) u md cd (vrels m 0) names with
          | None => o_ret None
          | Some fields =>
          let k := #|fields| in
          bindO (vfield_types_t d pars fields) (fun tys =>
          match template_parameter_values md u (vrels m 0) with
          | None => o_ret None
          | Some values =>
          let envR := vfresh_env_g fresh d k ++ List.rev pars in
          bindO (mapT (fun t => inject (d + k) envR (Ast.subst values k
            (Ast.subst (template_inductive_subst ci.(ci_ind) u md)
              (#|md.(Ast.Env.ind_params)| + k) (subst_instance u t)))) cd.(Ast.Env.cstr_indices)) (fun idx =>
          bindO (inject (d + k) envR (Ast.mkApps (Ast.tConstruct ci.(ci_ind) 0 u)
            (map (Ast.lift k 0) (vrels m 0) ++ template_context_arguments fields 0))) (fun cstr =>
          applyT P pred (inv ++ [c]) (fun vl =>
          applyT P pred (idx ++ [cstr]) (fun vr =>
          (* ARCH-K: no guard on an index-free singleton (Rocq's [case_inversion]) *)
          bindO (match id.(Ast.Env.ind_indices) with
                 | [] => o_ret (Some true)
                 | _ => guardT (tys ++ Γv) vl vr
                 end) (fun guard =>
          if template_constructor_fields_are_proofs cd && guard then
            let envP := c :: List.rev inv ++ List.rev pars in
            let parsP := vrels m (S ninv) in
            match template_fields_context ci.(ci_ind) u md cd parsP names with
            | None => o_ret None
            | Some fieldsP =>
            let pP := {| Ast.puinst := u; Ast.pparams := parsP; Ast.pcontext := pn;
                         Ast.preturn := Ast.tRel 0; Ast.pinvert := Some (vrels ninv 1) |} in
            let projs := template_make_projections ci pP (Ast.tRel 0)
              (map TemplateBasicAst.decl_name cd.(Ast.Env.cstr_args)) #|fieldsP| fieldsP in
            bindO (mapT (inject d envP) projs) (fun pvs =>
            applyT P b (List.rev pvs) (fun r =>
            plugT P K r (fun r' => callR (Dreduce Γv delta r'))))
            end
          else o_ret (Some (w, hK)))))))
          end)
          end
        else o_ret None
      | _, _, _ => o_ret (Some (w, hK))
      end
      end
    | _ => o_ret (Some (w, hK))
    end

  | Dcompare Γv A s v1 v2 =>
    if ot_fast O P v1 v2 then o_ret (Some true) else
    if Sort.is_sprop s then o_ret (Some true) else
    bindO (callR (Dreduce Γv true A)) (fun '(A', hA) =>
    if negb (vplain (vinductive_g lookup) hA) then o_ret None else
    bindO (vqok_t Γv hA) (fun qA =>
    if negb qA then o_ret None else
    orec_bind (vleaf_t A' hA v1 v2) (fun lf =>
    match lf with
    | Some r => o_ret r
    | None =>
    match hA with
    | (HProd na dom cod, []) =>
      let x := fresh #|Γv| in
      applyT P v1 [x] (fun w1 =>
      applyT P v2 [x] (fun w2 =>
      applyT P cod [x] (fun c =>
      callR (Dcompare (dom :: Γv) c s w1 w2))))
    | (HInd i u, K) =>
      match vdecl_ind_g decl_of A' i with
      | None => o_ret None
      | Some (md, id) =>
      if template_eta_record id then
        orec_bind (callR (Deqappr true Γv v1 v2)) (fun r : option bool => o_ret (vno_reject r))
      else callR (Deqappr false Γv v1 v2)
      end
    | _ => callR (Deqappr false Γv v1 v2)
    end
    end)))

  | Dtypes Γv A B =>
    if ot_fast O P A B then o_ret (Some true) else callR (Deqappr false Γv A B)

  | Dtelescope Γv values tel inj j xs ys =>
    match tel with
    | [] => match xs, ys with [], [] => o_ret (Some true) | _, _ => o_ret (Some false) end
    | d :: tel =>
      match d.(TemplateBasicAst.decl_body) with
      | Some _ => bindO (injT inj j #|Γv| values) (fun bv =>
                    callR (Dtelescope Γv (bv :: values) tel inj (S j) xs ys))
      | None =>
        match xs, ys with
        | x :: xs, y :: ys =>
          bindO (injT inj j #|Γv| values) (fun ty =>
          andT (callR (Dcompare Γv ty (template_relevance_sort d.(TemplateBasicAst.decl_name).(binder_relevance)) x y))
            (fun _ => callR (Dtelescope Γv (x :: values) tel inj (S j) xs ys)))
        | _, _ => o_ret (Some false)
        end
      end
    end

  | Deqappr rec Γv v1 v2 =>
    bindO (callR (Dreduce Γv false v1)) (fun '(w1, hK1) =>
    bindO (callR (Dreduce Γv false v2)) (fun '(w2, hK2) =>
    callR (Deqwhnf rec Γv w1 w2 hK1 hK2)))

  | Deqwhnf rec Γv w1 w2 hK1 hK2 =>
    (* ARCH-S: the views come with the weak heads ([Dreduce]'s answers) *)
    let left (_ : unit) : Tr (option (option (option bool))) :=
      o_rec (Cunfold1 P w1) (fun o : option (option tvalue) =>
        match o with
        | Some (Some w1') => orec_bind (bindO (callR (Dreduce Γv false w1')) (fun '(w1'', hK1'') => callR (Deqwhnf rec Γv w1'' w2 hK1'' hK2)))
                               (fun res => o_ret (Some (Some res)))
        | Some None => o_ret (Some None)
        | None => o_ret None
        end) in
    let right (_ : unit) : Tr (option (option (option bool))) :=
      o_rec (Cunfold1 P w2) (fun o : option (option tvalue) =>
        match o with
        | Some (Some w2') => orec_bind (bindO (callR (Dreduce Γv false w2')) (fun '(w2'', hK2'') => callR (Deqwhnf rec Γv w1 w2'' hK1 hK2'')))
                               (fun res => o_ret (Some (Some res)))
        | Some None => o_ret (Some None)
        | None => o_ret None
        end) in
    match vflex (fst hK1), vflex (fst hK2) with
    | Some k1, Some k2 =>
      let unfold_one (_ : unit) : Tr (option bool) :=
        orec_bind (if oracle k1 k2 then left tt else right tt) (fun o =>
        match o with
        | Some (Some r) => o_ret r
        | Some None =>
          orec_bind (if oracle k1 k2 then right tt else left tt) (fun o' =>
          match o' with
          | Some (Some r) => o_ret r
          | Some None => callR (Dneutral Γv w1 w2 hK1 hK2)
          | None => o_ret None
          end)
        | None => o_ret None
        end) in
      if vkey_same_g decl_of w1 w2 k1 k2 then
        orec_bind (callR (Dneutral Γv w1 w2 hK1 hK2)) (fun o : option bool =>
          match o with Some true => o_ret (Some true) | _ => unfold_one tt end)
      else unfold_one tt
    | Some _, None =>
      orec_bind (left tt) (fun o =>
        match o with
        | Some (Some r) => o_ret r
        | Some None => if rec && vctor hK2 then veta_t Γv false w2 w1 hK2 else vreject_t Γv hK1 hK2 (Some false)
        | None => o_ret None end)
    | None, Some _ =>
      orec_bind (right tt) (fun o =>
        match o with
        | Some (Some r) => o_ret r
        | Some None => if rec && vctor hK1 then veta_t Γv true w1 w2 hK1 else vreject_t Γv hK1 hK2 (Some false)
        | None => o_ret None end)
    | None, None => callR (Drigid rec Γv w1 w2 hK1 hK2)
    end

  | Drigid rec Γv w1 w2 hK1 hK2 =>
    match hK1, hK2 with
    | (HSort s1, []), (HSort s2, []) => o_ret (U.(template_sort_compare) s1 s2)
    | (HProd na dom cod, []), (HProd na' dom' cod', []) =>
      if eqb na.(binder_relevance) na'.(binder_relevance) then
        andT (callR (Dtypes Γv dom dom')) (fun _ =>
          let x := fresh #|Γv| in
          applyT P cod [x] (fun c1 =>
          applyT P cod' [x] (fun c2 =>
          callR (Dtypes (dom :: Γv) c1 c2))))
      else o_ret (Some false)
    | _, _ =>
      if rec && xorb (vctor hK1) (vctor hK2) then
        (if vctor hK1 then veta_t Γv true w1 w2 hK1 else veta_t Γv false w2 w1 hK2)
      else callR (Dneutral Γv w1 w2 hK1 hK2)
    end

  | Dneutral Γv w1 w2 hK1 hK2 =>
    (* ARCH-S: [w1] a weak head, no weak head re-taken *)
    orec_bind (
    match hK1, hK2 with
    | (HLevel l, K1), (HLevel l', K2) =>
      if Nat.eqb l l' then
        match level_type Γv l with
        | None => o_ret None
        | Some ty =>
          orec_bind (plugsT w1 K1) (fun pl =>
          callR (Dframes Γv w1 [] K1 ty (ot_head O P w1) (vnorm K1) (vnorm K2) pl))
        end
      else o_ret (Some false)
    | (HConst c u, K1), (HConst c' u', K2) =>
      if (if vsame_g decl_of w1 w2 then true else eqb c c') then
        andT (o_ret (U.(template_instance_compare) u u')) (fun _ =>
          match decl_of w1 with
          | None => o_ret None
          | Some (_, d) =>
          match d with
          | Ast.Env.ConstantDecl _ =>
            bindO (ot_dinject O P (DConstTy w1) 0 #|Γv| []) (fun ty =>
            orec_bind (plugsT w1 K1) (fun pl =>
            callR (Dframes Γv w1 [] K1 ty (ot_head O P w1) (vnorm K1) (vnorm K2) pl)))
          | _ => o_ret None
          end
          end)
      else o_ret (Some false)
    | (HInd i u, K1), (HInd i' u', K2) =>
      if (if vsame_g decl_of w1 w2 then true else eqb i i') then
        andT (o_ret (U.(template_instance_compare) u u')) (fun _ =>
          match ot_tele O P (DInd w1) with
          | None => o_ret None
          | Some tel =>
          match vsplit_args (vnorm K1) with
          | None => o_ret None
          | Some a1 =>
          match vsplit_args (vnorm K2) with
          | None => o_ret None
          | Some a2 => callR (Dtelescope Γv [] tel (IjDecl (DInd w1)) 0 a1 a2)
          end
          end
          end)
      else o_ret (Some false)
    | (HConstruct i k u, K1), (HConstruct i' k' u', K2) =>
      if (if vsame_g decl_of w1 w2 then true else eqb i i' && Nat.eqb k k') then
        andT (o_ret (U.(template_instance_compare) u u')) (fun _ =>
          match ot_tele O P (DCtor w1) with
          | None => o_ret None
          | Some tel =>
          match vsplit_args (vnorm K1) with
          | None => o_ret None
          | Some a1 =>
          match vsplit_args (vnorm K2) with
          | None => o_ret None
          | Some a2 => callR (Dtelescope Γv [] tel (IjDecl (DCtor w1)) 0 a1 a2)
          end
          end
          end)
      else o_ret (Some false)
    | (HSort s1, []), (HSort s2, []) => o_ret (U.(template_sort_compare) s1 s2)
    | (HFix m1 i1, K1), (HFix m2 i2, K2) | (HCoFix m1 i1, K1), (HCoFix m2 i2, K2) =>
      if Nat.eqb i1 i2 then
        andT (callR (Dblock Γv m1 m2)) (fun _ =>
          match nth_error m1 i1 with
          | None => o_ret None
          | Some d =>
          let '(_, ty, _, _) := d in
          orec_bind (plugsT w1 K1) (fun pl =>
          callR (Dframes Γv w1 [] K1 ty (ot_head O P w1) (vnorm K1) (vnorm K2) pl))
          end)
      else o_ret (Some false)
    | (HCase ci u pars (Some inv) pn pred c brs, K1), (HCase ci' u' pars' (Some inv') _ pred' c' brs', K2) =>
      orec_bind (plugsT w1 K1) (fun pl =>
      vcase_step_t Γv ci u pars inv pn pred c brs ci' u' pars' inv' pred' c' brs' w1 K1 K2 pl)
    | _, _ => o_ret (Some false)
    end) (fun res => vreject_t Γv hK1 hK2 res)

  | Dblock Γv m1 m2 =>
    let xs := map (fun i => fresh (#|Γv| + i)) (seq 0 #|m1|) in
    let Γv' := List.rev (map (fun '(_, ty, _, _) => ty) m1) ++ Γv in
    andT (vblock_types_t Γv m1 m2) (fun _ => vblock_bodies_t Γv' xs m1 m2)

  | Dframes Γv w Kw Kr ty cur K1 K2 pl =>
    match K1, K2 with
    | [], [] => o_ret (Some true)
    | FApp xs :: K1, FApp ys :: K2 =>
      if Nat.eqb #|xs| #|ys| then
        orec_bind (callR (Dargs Γv ty cur xs ys)) (fun o : option (option (tvalue * tvalue)) =>
        match o with
        | Some (Some (ty', cur')) =>
          let '(Ks, Kr') := vapp_run Kr in callR (Dframes Γv w (Kw ++ Ks) Kr' ty' cur' K1 K2 pl)
        | Some None => o_ret (Some false)
        | None => o_ret None
        end)
      else o_ret (Some false)
    | FProj p :: K1, FProj q :: K2 =>
      if eqb p q then
        bindO (callR (Dreduce Γv true ty)) (fun '(ty', hv) =>
        match hv with
        | (HInd i u, K) =>
          match vsplit_args (vnorm K) with
          | None => o_ret None
          | Some args =>
          match vdecl_ind_g decl_of ty' i with
          | None => o_ret None
          | Some (md, id) =>
          match nth_error id.(Ast.Env.ind_projs) p.(proj_arg) with
          | None => o_ret None
          | Some pd =>
          bindO (ot_dinject O P (DProjTy ty' p.(proj_arg)) 0 #|Γv|
                   (cur :: List.rev (firstn p.(proj_npars) args))) (fun pty =>
          bindO (inject #|Γv| [cur] (Ast.tProj p (Ast.tRel 0))) (fun cur' =>
          callR (Dframes Γv w (Kw ++ firstn 1 Kr) (skipn 1 Kr) pty cur' K1 K2 pl)))
          end
          end
          end
        | _ => o_ret None
        end)
      else o_ret (Some false)
    | FCase ci u pars (Some inv) pn pred brs :: K1, FCase ci' u' pars' (Some inv') _ pred' brs' :: K2 =>
      vcase_frame_t Γv w Kw Kr cur ci u pars inv pn pred brs ci' u' pars' inv' pred' brs' K1 K2 pl
    | [], _ :: _ | _ :: _, [] => o_ret (Some false)
    | F :: _, G :: _ =>
      o_ret (if vplain_frame (vinductive_g lookup) F && vplain_frame (vinductive_g lookup) G
                && negb (Nat.eqb (vframe_kind F) (vframe_kind G))
             then Some false else None)
    end

  | Dargs Γv ty cur xs ys =>
    match xs, ys with
    | [], [] => o_ret (Some (Some (ty, cur)))
    | x :: xs, y :: ys =>
      bindO (callR (Dreduce Γv true ty)) (fun '(ty', hv) =>
      match hv with
      | (HProd na dom cod, []) =>
        orec_bind (callR (Dcompare Γv dom (template_relevance_sort na.(binder_relevance)) x y)) (fun o : option bool =>
        match o with
        | Some true =>
          applyT P cod [x] (fun ty2 =>
          applyT P cur [x] (fun cur2 =>
          callR (Dargs Γv ty2 cur2 xs ys)))
        | Some false => o_ret (Some None)
        | None => o_ret None
        end)
      | _ => o_ret None
      end)
    | _, _ => o_ret (Some None)
    end
  end.

End Body.

(** ** The entry, fuel interpreted (U7e's [value_compare_p] with [f_fuel f ebot N N] for
    [computational_pfix ebody]).  [seq] is the syntactic test: U7e's fuel-free entry uses
    [template_syntax_equal_s] (U7c); [value_compare_f] uses the fuelled one at [N], as
    [ValueDriverBlock.value_compare]. *)
Definition value_compare_tf (f : forall c : ecall, Tr (eresult c)) (seq : Ast.term -> Ast.term -> bool)
  (delta : bool) (N : nat) (decls : Ast.Env.global_declarations) (U : template_universe_comparison)
  (oracle : kername + nat -> kername + nat -> bool) (Γ : Ast.Env.context) (A : Ast.term) (s : sort)
  (t u : Ast.term) : option bool :=
  if seq t u then Some true else
  if Sort.is_sprop s then Some true else
  match PartialLazyFuel.f_fuel f ebot N N (Cload delta decls Γ (value_goals Γ A t u)) with
  | Some (P, vA :: vt :: vu :: hyps) => PartialLazyFuel.f_fuel f ebot N N (Cdr U oracle true P (Dcompare hyps vA s vt vu))
  | _ => None
  end.

Definition value_compare_f (f : forall c : ecall, Tr (eresult c)) (delta : bool) (N : nat) :=
  value_compare_tf f (TemplateSyntacticShortcut.TemplateSyntacticComparison.template_syntax_equal N) delta N.

(** The entry without the syntactic test (the driver path): [value_compare_tf] is
    [if seq t u then Some true else value_compare_tnos …] ([value_compare_tf_split]). *)
Definition value_compare_tnos (f : forall c : ecall, Tr (eresult c)) (delta : bool) (N : nat)
  (decls : Ast.Env.global_declarations) (U : template_universe_comparison)
  (oracle : kername + nat -> kername + nat -> bool) (Γ : Ast.Env.context) (A : Ast.term) (s : sort)
  (t u : Ast.term) : option bool :=
  if Sort.is_sprop s then Some true else
  match PartialLazyFuel.f_fuel f ebot N N (Cload delta decls Γ (value_goals Γ A t u)) with
  | Some (P, vA :: vt :: vu :: hyps) => PartialLazyFuel.f_fuel f ebot N N (Cdr U oracle true P (Dcompare hyps vA s vt vu))
  | _ => None
  end.

Lemma value_compare_tf_split f seq delta N decls U oracle Γ A s t u :
  value_compare_tf f seq delta N decls U oracle Γ A s t u =
  if seq t u then Some true else value_compare_tnos f delta N decls U oracle Γ A s t u.
Proof. reflexivity. Qed.
