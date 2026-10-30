(* Distributed under the terms of the MIT license. *)
(** * LazyFrontGrules.v — the k-machine's readings from the declarations (ARCH-B, front part)

    [lazy/gates/ARCH-PLAN.md] §1, §4 (ARCH-B); [lazy/gates/WP-urp-arch-a.md]
    §5.  The kernel-faithful machine ([IL2.ILLazyMachine]) reads the
    declarations through [grules] as il2's machine reads them through
    [readings]; this file builds [grules] from the declarations, as
    [LazyFront.lazy_readings] / [lazy_mreadings] build theirs, over the same
    table lists ([lists]): [gr_sing] per inductive table entry ([l_inds]),
    [gr_quot] per atom ([l_atoms]).

    - **[gr_sing]** ([sing_body]): the conditions under which the driver's
      singleton step ([ValueDriverBlock.vsingleton], [ValueDriverTree]'s
      [Dsingleton]) enters its step, read off the same declaration: the
      inductive [Irrelevant], exactly one constructor, eliminating
      [IntoAny], no let in the parameters and the indices, and a
      constructor without fields ([vno_lets], [vno_fields]: the kernel's
      [case_inversion], "no binders / lets at all in the unique branch").
      The shape: [ss_npars] the declared [ind_npars], [ss_nidx] the number
      of declared indices (the driver skips the guard exactly when the
      indices are [[]], Rocq's [Array.is_empty indices]).  The driver's
      further test [template_constructor_fields_are_proofs] holds on a
      field-less constructor ([LazyFrontGrulesFacts.sing_body_fields]).
      A let-bearing singleton reads [None]: the driver declines there
      (its LIMIT), the machine leaves the case stuck.  The table entry's
      [frozen] bit is not read: an [Irrelevant] inductive's cases are all
      frozen ([LazyFront.case_view]), so the machine's [ci_ind_i] of such a
      case is the alias [(ind, true)]; the [(ind, false)] entry of an
      irrelevant inductive is a constructor's [cr_ind] only, never a case's.
    - **[gr_quot]** ([quot_role]): the declared quotient KIND of a constant
      atom [AConst c u] ([cst_quot], as [vquot_matched] and [vquot_mk]),
      [QuotMk ↦ QRmk]; [QuotLift ↦ QRlift] and [QuotInd ↦ QRind] only when
      the matched binder (position 5, resp. 4) of the eliminator's declared
      type at [u] is [Relevant] ([template_quot_relevance], the driver's
      [Dquot] test, verbatim); [QuotType] and everything else [None].  On a
      well-formed environment the relevance test always passes
      ([LazyFrontGrulesFacts.quot_role_declared]).
    - **Cost.** One [Thunk] per entry, as [vload]'s [vp_aind]: a reading is
      computed (one declaration lookup) on first use, once.  No recursion
      of its own, no fuel. *)

From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Common Require Environment.
From MetaRocq.Template Require Import Ast TemplateBasicAst.
From MetaRocq.SafeChecker Require TemplateConversionPartial.
From IL2 Require Import IL ILRed ILMachine Thunk ILLazyMachine.
From MetaRocq.Lazy Require Import LazyIndex LazyFront.
Import ListNotations.

Module T := Ast.
Module E := Ast.Env.
Module B := TemplateBasicAst.

Set Default Goal Selector "!".
Open Scope bool_scope.

(** ** 1. Singleton shapes *)

(** A context without let ([ValueDriverTree.vno_lets]). *)
Definition lz_no_lets (ctx : E.context) : bool :=
  forallb (fun d => match d.(B.decl_body) with None => true | Some _ => false end) ctx.

(** A constructor without fields ([ValueDriverTree.vno_fields]). *)
Definition lz_no_fields (ctx : E.context) : bool := match ctx with [] => true | _ => false end.

(** The singleton shape of a declared inductive body: [vsingleton]'s
    match on [(ind_relevance, ind_ctors, ind_kelim)] and its let test. *)
Definition sing_body (md : E.mutual_inductive_body) (id : E.one_inductive_body) : option sing_shape :=
  match id.(E.ind_relevance), id.(E.ind_ctors), id.(E.ind_kelim) with
  | Irrelevant, [cd], IntoAny =>
      if lz_no_lets md.(E.ind_params) && lz_no_lets id.(E.ind_indices) && lz_no_fields cd.(E.cstr_args)
      then Some (mksing md.(E.ind_npars) #|id.(E.ind_indices)|)
      else None
  | _, _, _ => None
  end.

(** The reading of an inductive table entry (its [frozen] bit unread). *)
Definition sing_decl (Σ : E.global_declarations) (x : inductive * bool) : option sing_shape :=
  match lz_inductive Σ (fst x) with
  | Some (md, id) => sing_body md id
  | None => None
  end.

(** ** 2. Quotient roles *)

(** The role of a constant body at instance [u]: [Dquot]'s kind and
    relevance tests, [vquot_mk]'s kind test. *)
Definition quot_role (cb : E.constant_body) (u : Instance.t) : option qrole :=
  match cb.(E.cst_quot) with
  | Some Environment.QuotMk => Some QRmk
  | Some Environment.QuotLift =>
      match TemplateConversionPartial.TemplatePartial.template_quot_relevance cb u 5 with
      | Some Relevant => Some QRlift
      | _ => None
      end
  | Some Environment.QuotInd =>
      match TemplateConversionPartial.TemplatePartial.template_quot_relevance cb u 4 with
      | Some Relevant => Some QRind
      | _ => None
      end
  | _ => None
  end.

(** The reading of an atom: a constant's declared role; nothing else. *)
Definition quot_atom (Σ : E.global_declarations) (a : latom) : option qrole :=
  match a with
  | AConst c u =>
      match lz_lookup Σ c with
      | Some (E.ConstantDecl cb) => quot_role cb u
      | _ => None
      end
  | _ => None
  end.

(** ** 3. The readings *)

(** Per entry a suspension of its reading; off the lists: nothing. *)
Definition front_grules (Σ : E.global_declarations) (Ls : lists) : grules :=
  let si := arr_of (map (fun x => Thunk.delay (fun _ => sing_decl Σ x)) (l_inds Ls)) in
  let qa := arr_of (map (fun a => Thunk.delay (fun _ => quot_atom Σ a)) (l_atoms Ls)) in
  mkgrules (fun k => Thunk.force (get_or si k (Thunk.pure None)))
           (fun g => Thunk.force (get_or qa g (Thunk.pure None))).
