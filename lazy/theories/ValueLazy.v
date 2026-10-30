(* Distributed under the terms of the MIT license. *)
(** * ValueLazy.v — the lazy-δ instance [LazyValueM] of [ValueSpec.VALUE_ENGINE]

    The module [LazyValueM] is the value-level engine of spec v6.13
    ([ValueSpec.v], module type [VALUE_ENGINE]), built from the
    flag-generic instance files [VG*.v] at δ off (WP-V2.md §14, D1):
    the program carries [vp_delta = false], every suspension runs at
    [vF P = nodelta lp_F], and [unfold1] is the kernel's
    [unfold_ref_with_args] + [whd_stack] ([VGUnfold1.vunfold1]: the
    blocking bodied atom replaced by its body's δ-off value, the frames
    above re-run, then [vwhnfc]).

    Instance:
    - [prog] = [VGInstance.vprog], [value] = [ILLazyMachine.tvalue];
    - [load] = [VGInstance.vload false], [inject] = [VGInject.vinject],
      [fresh] = [VGInstance.vfresh];
    - [whnf] = [VGWhnf.vwhnfc], [apply] = [VGOps.vapply],
      [unfold1] = [VGUnfold1.vunfold1];
    - [view] = [VGView.vview], [head] = [VGSteps.vhead_val],
      [plug] = [VGSteps.vplug];
    - [fast] = [VGOps.vfast], [decode] = [VGInstance.vdec],
      [ctx_ok] = [VGInstance.vctx_ok];
    - [holds] = [VGInstance.vholds], [holds_clos] = [VGInject.vholds_clos],
      both SEALED as in [ValueEager.v] (same reason: the elimination
      schemes of [frames_of]/[head_of]/[view_of]).

    The text is [ValueEager.v]'s over the [VG*] names, except:
    - the load clauses ([ctx_ok_load], [load_holds], [load_mono],
      [load_total]) instantiate the generic [delta] with [false];
    - [whnf_holds] and [unfold1_holds]: the generic results answer
      [(whnf_s + vflex_head) × ¬vcofix_head]; [exposed_of] turns that into
      [head_exposed]: the answer [u] is typed ([cumul_typing] on the
      conversion), so [VGFlex.vflex_split] splits [vflex_head u] into
      [whnf_s u] or [ValueWhnf.vflex7 u], and [vflex7] is the module's
      [flex_head] ([o_flex_head]); [cofix_head] goes to [VGWhnf]'s mirror
      ([cofix_head_v]);
    - [unfold1_rigid] is [VGUnfold1.unfold1c_rigid] (through
      [flex_head_v] into [VGWhnf.vflex7]), [unfold1_progress] its
      contrapositive (v6.13: no [SN]), [unfold1_mono] is
      [VGUnfold1.unfold1c_mono].

    - [view_holds] is [VGViewHolds.view_holds_c] through the mirror
      adapters (as in [ValueEager.v]; the spec's [value_u] annotation on
      [case_of]/[block_of] is kept).

    The ascription [LazyValueM_check] closes the file. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICLiftSubst PCUICTyping PCUICCumulativitySpec PCUICSubslet.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalInjectivity.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Lazy Require Import EngineSpec ValueSpec.
From MetaRocq.SafeChecker Require TemplateConversion.
From MetaRocq.LazyLegacy Require TemplateConversionFuel.
From MetaRocq.Lazy Require VGDecl.
From IL2 Require ILLazyMachine.
From MetaRocq.PCUIC Require PCUICAnnotatedCumulTyping.
From MetaRocq.Lazy Require ValueOrigin ValueWhnf VGInstance VGOps VGView VGSteps VGWhnf VGInject VGClosHolds VGPlugHolds
  VGViewHolds VGLoadTotal VGIdem VGHeadFixed VGFlex VGUnfold1.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** WP-V7: the operations alone ([ValueSpec.VALUE_OPS]), so that the
    driver block can be applied to them and extracted ([ValueDriverBlock]):
    a functor argument is extracted whole, and [LazyValueM] also holds the
    clauses' [case_of]/[frames_of], which extraction refuses.  [LazyValueM]
    includes them. *)
Module LazyValueOperations.

Definition prog : Type := VGInstance.vprog.
Definition value : Type := ILLazyMachine.tvalue.
Definition load : nat -> Ast.Env.global_declarations -> Ast.Env.context ->
  list Ast.term -> option (prog * list value) := VGInstance.vload false.
Definition inject : prog -> nat -> list value -> Ast.term -> option value := VGInject.vinject.
Definition fresh : prog -> nat -> value := VGInstance.vfresh.
Definition whnf : nat -> prog -> value -> option value := VGWhnf.vwhnfc.
Definition apply : nat -> prog -> value -> list value -> option value := VGOps.vapply.
Definition unfold1 : nat -> prog -> value -> option (option value) := VGUnfold1.vunfold1.
Definition view : prog -> value -> vhead value * list (vframe value) := VGView.vview.
(** ARCH-S: a weak head, at every fuel ([whnf] reads no fuel on a forced value). *)
Definition is_whnf (P : prog) (w : value) : Prop := forall n, whnf n P w = Some w.
Definition head : prog -> value -> value := VGSteps.vhead_val.
(** v6.15: declaration views ([VGDecl]: the value's table entry as handle). *)
Definition lookup : prog -> kername -> option Ast.Env.global_decl := VGDecl.vlookup.
Definition decl_of : prog -> value -> option (positive * Ast.Env.global_decl) := VGDecl.vdecl_of.
Definition tele : prog -> dref value -> option Ast.Env.context := VGDecl.vtele.
Definition dinject : prog -> dref value -> nat -> nat -> list value -> option value := VGDecl.vdinject.
Definition plug : nat -> prog -> list (vframe value) -> value -> option value := VGSteps.vplug.
Definition fast : prog -> value -> value -> bool := VGOps.vfast.
Definition decode : prog -> nat -> value -> option Ast.term := VGInstance.vdec.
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
Fixpoint decode_frames (P : prog) (d : nat) (K : list (vframe value)) (x : Ast.term) : option Ast.term :=
  match K with
  | [] => Some x
  | F :: K => match decode_frame P d F x with Some y => decode_frames P d K y | None => None end
  end.
Definition fresh_args (P : prog) (d : nat) (Δ : context) : list value :=
  map (fun i => fresh P (d + i)) (seq 0 #|Δ|).
End LazyValueOperations.

Module LazyValueM.
Include LazyValueOperations.
Definition ctx_ok : Ast.Env.global_declarations -> prog -> context -> Prop := VGInstance.vctx_ok.
(** [holds] and [holds_clos] are [VGInstance.vholds] and
    [VGInject.vholds_clos] behind opaque seals ([holds_def],
    [holds_clos_def]).  With the transparent bodies, generating the
    elimination schemes of [frames_of]/[head_of]/[view_of] (the module
    type's, which the module must provide) unfolds them (their decodes,
    [trans_at], [vapply]): 20-60 s per inductive and out of memory
    (> 12 GB) at [view_of].  Both are parameters of the module type, so the
    seal is invisible to its clients. *)
Lemma holds_sealed : { f : forall (cf : checker_flags) (gc : GuardChecker), global_env_ext -> Ast.Env.global_declarations ->
    prog -> context -> value -> term -> Prop | f = @VGInstance.vholds }.
Proof. exists @VGInstance.vholds. reflexivity. Qed.

Lemma holds_clos_sealed : { f : forall (cf : checker_flags) (gc : GuardChecker), global_env_ext -> Ast.Env.global_declarations ->
    prog -> context -> value -> context -> term -> Prop | f = @VGInject.vholds_clos }.
Proof. exists @VGInject.vholds_clos. reflexivity. Qed.

Definition holds : forall {cf : checker_flags} {gc : GuardChecker}, global_env_ext -> Ast.Env.global_declarations ->
  prog -> context -> value -> term -> Prop := proj1_sig holds_sealed.
Definition holds_clos : forall {cf : checker_flags} {gc : GuardChecker}, global_env_ext -> Ast.Env.global_declarations ->
  prog -> context -> value -> context -> term -> Prop := proj1_sig holds_clos_sealed.

Lemma holds_def : @holds = @VGInstance.vholds.
Proof. exact (proj2_sig holds_sealed). Qed.
Lemma holds_clos_def : @holds_clos = @VGInject.vholds_clos.
Proof. exact (proj2_sig holds_clos_sealed). Qed.

Section Spec.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  {declarations : Ast.Env.global_declarations}.
Local Notation ctx_ok := (ctx_ok declarations).
Local Notation holds := (@holds cf _ Σ declarations).
Local Notation holds_clos := (@holds_clos cf _ Σ declarations).
#[using="gcc"] Definition spec_env : Type :=
  wf Σ × Property1 Σ ×
  StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations.
#[using="gcc"] Definition under_guard (P : Type) : Type := P.
Definition origin (P : prog) (Γ : context) (t : term) (A : term) (v' : value) : Type :=
  ∑ u, holds P Γ v' u × cumulSpec0 typing Σ Γ Conv t u A.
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
Definition head_exposed (Γ : context) (u : term) : Type :=
  (whnf_s Σ Γ u + flex_head Γ u) × (cofix_head Γ u -> False).
(** Adapters: the instance's mirror inductives are the module's
    [flex_head]/[cofix_head], constructor for constructor:
    [flex_head_v] into [VGWhnf.vflex7] ([unfold1_rigid]), [o_flex_head]
    from [ValueWhnf.vflex7] ([VGFlex.vflex_split]'s answer), and
    [cofix_head_v]/[v_cofix_head] with [VGWhnf.vcofix_head]. *)
Fixpoint flex_head_v {Γ t} (X : flex_head Γ t) : VGWhnf.vflex7 Σ Γ t :=
  match X with
  | fh_const c u decl body H1 H2 => VGWhnf.vf_const Σ Γ c u decl body H1 H2
  | fh_rel i decl body H1 H2 => VGWhnf.vf_rel Σ Γ i decl body H1 H2
  | fh_app na sA sB A B f a X => VGWhnf.vf_app Σ Γ na sA sB A B f a (flex_head_v X)
  | fh_case ci p c brs mdecl idecl H1 H2 X => VGWhnf.vf_case Σ Γ ci p c brs mdecl idecl H1 H2 (flex_head_v X)
  | fh_proj p u pars s c X => VGWhnf.vf_proj Σ Γ p u pars s c (flex_head_v X)
  | fh_fix mfix idx args narg fn arg H1 H2 H3 X => VGWhnf.vf_fix Σ Γ mfix idx args narg fn arg H1 H2 H3 (flex_head_v X)
  end.

Fixpoint o_flex_head {Γ t} (X : ValueWhnf.vflex7 Σ Γ t) : flex_head Γ t :=
  match X with
  | ValueWhnf.vf_const c u decl body H1 H2 => fh_const Γ c u decl body H1 H2
  | ValueWhnf.vf_rel i decl body H1 H2 => fh_rel Γ i decl body H1 H2
  | ValueWhnf.vf_app na sA sB A B f a X => fh_app Γ na sA sB A B f a (o_flex_head X)
  | ValueWhnf.vf_case ci p c brs mdecl idecl H1 H2 X => fh_case Γ ci p c brs mdecl idecl H1 H2 (o_flex_head X)
  | ValueWhnf.vf_proj p u pars s c X => fh_proj Γ p u pars s c (o_flex_head X)
  | ValueWhnf.vf_fix mfix idx args narg fn arg H1 H2 H3 X => fh_fix Γ mfix idx args narg fn arg H1 H2 H3 (o_flex_head X)
  end.

Fixpoint cofix_head_v {Γ t} (X : cofix_head Γ t) : VGWhnf.vcofix_head Σ Γ t :=
  match X with
  | ch_proj_cofix p u pars s mfix idx args => VGWhnf.vch_proj_cofix Σ Γ p u pars s mfix idx args
  | ch_app na sA sB A B f a X => VGWhnf.vch_app Σ Γ na sA sB A B f a (cofix_head_v X)
  | ch_case ci p c brs mdecl idecl H1 H2 X => VGWhnf.vch_case Σ Γ ci p c brs mdecl idecl H1 H2 (cofix_head_v X)
  | ch_proj p u pars s c X => VGWhnf.vch_proj Σ Γ p u pars s c (cofix_head_v X)
  | ch_fix mfix idx args narg fn arg H1 H2 H3 X => VGWhnf.vch_fix Σ Γ mfix idx args narg fn arg H1 H2 H3 (cofix_head_v X)
  end.

Fixpoint v_cofix_head {Γ t} (X : VGWhnf.vcofix_head Σ Γ t) : cofix_head Γ t :=
  match X with
  | VGWhnf.vch_proj_cofix p u pars s mfix idx args => ch_proj_cofix Γ p u pars s mfix idx args
  | VGWhnf.vch_app na sA sB A B f a X => ch_app Γ na sA sB A B f a (v_cofix_head X)
  | VGWhnf.vch_case ci p c brs mdecl idecl H1 H2 X => ch_case Γ ci p c brs mdecl idecl H1 H2 (v_cofix_head X)
  | VGWhnf.vch_proj p u pars s c X => ch_proj Γ p u pars s c (v_cofix_head X)
  | VGWhnf.vch_fix mfix idx args narg fn arg H1 H2 H3 X => ch_fix Γ mfix idx args narg fn arg H1 H2 H3 (v_cofix_head X)
  end.

(** The generic engine's answer [(whnf_s + vflex_head) × ¬vcofix_head]
    on the right of a typed conversion is [head_exposed]. *)
Lemma exposed_of (wfΣ : wf Σ) Γ t u A : cumulSpec0 typing Σ Γ Conv t u A ->
  (whnf_s Σ Γ u + ValueOrigin.vflex_head Σ Γ u) × (VGWhnf.vcofix_head Σ Γ u -> False) ->
  head_exposed Γ u.
Proof.
  intros c [Hx Hch]. split; [|intros X; exact (Hch (cofix_head_v X))].
  destruct Hx as [Hnf|Hf]; [left; exact Hnf|].
  pose proof (snd (PCUICAnnotatedCumulTyping.cumul_typing wfΣ Γ Conv t u A c)) as hu.
  destruct (VGFlex.vflex_split wfΣ Γ u A hu Hf) as [Hnf|H7]; [left; exact Hnf|right; exact (o_flex_head H7)].
Qed.

(** Adapters: the module's decoders are [VGView]'s [xdecode_*] at
    [vdec P] (the same bodies over the same [decode]). *)
Lemma decode_frame_x P d F x : decode_frame P d F x = VGView.xdecode_frame (VGInstance.vdec P) d F x.
Proof. destruct F; reflexivity. Qed.

Lemma decode_head_x P d h : decode_head P d h = VGView.xdecode_head (VGInstance.vdec P) d h.
Proof. destruct h; reflexivity. Qed.

Lemma decode_frames_x P d K x : decode_frames P d K x = VGView.xdecode_frames (VGInstance.vdec P) d K x.
Proof.
  induction K as [|F K IH] in x |- *; cbn [decode_frames VGView.xdecode_frames]; [reflexivity|].
  rewrite decode_frame_x. destruct (VGView.xdecode_frame (VGInstance.vdec P) d F x); [apply IH|reflexivity].
Qed.

(** The seals, opened (every clause's proof starts here). *)
Local Ltac unseal := try unfold origin; try unfold fresh_args;
  rewrite ?holds_def, ?holds_clos_def.

Theorem holds_ctx : forall P Γ v t, holds P Γ v t -> ctx_ok P Γ.
Proof.
  unseal.
  exact VGInstance.holds_ctx.
Qed.
Theorem holds_means : forall P Γ v t, holds P Γ v t -> decode P #|Γ| v = Some (trans t).
Proof.
  unseal.
  exact VGInstance.holds_means.
Qed.
Theorem ctx_ok_load : forall n Γ ts P vs,
  load n declarations (trans_local Γ) (map trans ts) = Some (P, vs) -> ctx_ok P Γ.
Proof.
  unseal.
  exact (VGInstance.ctx_ok_load false).
Qed.
Theorem ctx_ok_push : forall P Γ na s A, ctx_ok P Γ -> ctx_ok P (Γ ,, vass na s A).
Proof.
  unseal.
  exact VGInstance.ctx_ok_push.
Qed.
Theorem holds_lift : spec_env -> forall P Γ Δ v t,
  holds P Γ v t -> assumptions Δ -> wf_local Σ (Γ ,,, Δ) ->
  holds P (Γ ,,, Δ) v (lift0 #|Δ| t).
Proof.
  unseal.
  exact VGInstance.holds_lift.
Qed.
Theorem holds_conv_ctx : spec_env -> forall P Γ Γ' v t,
  holds P Γ v t -> ctx_ok P Γ' -> wf_local Σ Γ' -> conv_ctx Σ Γ' Γ ->
  holds P Γ' v t.
Proof.
  unseal.
  exact VGInstance.holds_conv_ctx.
Qed.
Theorem load_holds : spec_env -> forall n Γ ts As P vs,
  All2 (fun t A => typing Σ Γ t A) ts As ->
  load n declarations (trans_local Γ) (map trans ts) = Some (P, vs) ->
  Forall2 (fun v t => holds P Γ v t) vs ts.
Proof.
  unseal.
  intros HS. exact (VGInstance.load_holds HS false).
Qed.
Definition env_holds (P : prog) (Γ Ξ : context) (env : list value) (ts : list term) : Prop :=
  #|env| = #|ts| /\
  forall i d v t, nth_error Ξ i = Some d -> decl_body d = None ->
    nth_error env i = Some v -> nth_error ts i = Some t -> holds P Γ v t.
Definition env_lets (P : prog) (d : nat) (Ξ : context) (env : list value) : Prop :=
  forall i decl b, nth_error Ξ i = Some decl -> decl_body decl = Some b ->
    nth_error env i = inject P d (skipn (S i) env) (trans b).
Theorem inject_holds : spec_env -> forall P Γ env ts Ξ t T v,
  ctx_ok P Γ -> env_holds P Γ Ξ env ts -> env_lets P #|Γ| Ξ env ->
  subslet Σ Γ ts Ξ -> typing Σ (Γ ,,, Ξ) t T ->
  inject P #|Γ| env (trans t) = Some v ->
  ∥ origin P Γ (subst0 ts t) (subst0 ts T) v ∥.
Proof.
  unseal.
  unfold env_holds, env_lets. rewrite ?holds_def. intros HS. exact (VGInject.inject_holds (Σ := Σ) (declarations := declarations) HS).
Qed.
Theorem fresh_holds : forall P Γ na s A,
  ctx_ok P Γ -> wf_local Σ (Γ ,, vass na s A) ->
  holds P (Γ ,, vass na s A) (fresh P #|Γ|) (tRel 0).
Proof using gcc.
  unseal.
  exact VGInstance.fresh_holds.
Qed.
Theorem whnf_holds : spec_env -> forall n P Γ t A v v',
  typing Σ Γ t A -> holds P Γ v t ->
  whnf n P v = Some v' ->
  ∥ ∑ u, holds P Γ v' u × cumulSpec0 typing Σ Γ Conv t u A × head_exposed Γ u ∥.
Proof.
  unseal.
  intros HS n P Γ t A v v' ht Hh E.
  destruct (VGWhnf.whnfc_holds (Σ := Σ) (declarations := declarations) HS n P Γ t A v v' ht Hh E)
    as [_ [(u & Hu & c & Hx)]].
  constructor. exists u. split; [exact Hu|]. split; [exact c|].
  exact (exposed_of (fst HS) Γ t u A c Hx).
Qed.
Theorem whnf_idem : forall P Γ t n v v',
  holds P Γ v t -> whnf n P v = Some v' -> whnf n P v' = Some v'.
Proof.
  unseal.
  exact VGIdem.whnfc_idem_nohs.
Qed.
Theorem whnf_fix : forall n m P v v',
  whnf m P v = Some v -> whnf n P v = Some v' -> v' = v.
Proof.
  unseal.
  exact VGWhnf.whnfc_fix.
Qed.
Theorem whnf_is_whnf : forall P Γ t n v w,
  holds P Γ v t -> whnf n P v = Some w -> is_whnf P w.
Proof.
  unseal.
  intros P Γ t n v w Hh E. exact (VGIdem.whnfc_is_whnf_nohs P Γ t n v w Hh E).
Qed.
Theorem is_whnf_whnf : forall n P w, is_whnf P w -> whnf n P w = Some w.
Proof. intros n P w E. exact (E n). Qed.
Theorem apply_holds : spec_env -> forall n P Γ f args A v vs v',
  typing Σ Γ (mkApps f args) A -> holds P Γ v f ->
  Forall2 (fun v a => holds P Γ v a) vs (map aa_arg args) ->
  apply n P v vs = Some v' ->
  ∥ origin P Γ (mkApps f args) A v' ∥.
Proof.
  unseal.
  exact VGOps.apply_holds.
Qed.
Theorem closure_enter_holds : spec_env -> forall n P Γ Δ c b B v',
  holds_clos P Γ c Δ b -> assumptions Δ -> wf_local Σ (Γ ,,, Δ) ->
  typing Σ (Γ ,,, Δ) b B ->
  apply n P c (fresh_args P #|Γ| Δ) = Some v' ->
  ∥ origin P (Γ ,,, Δ) b B v' ∥.
Proof.
  unseal.
  exact VGInject.closure_enter_holds.
Qed.
Theorem closure_subst_holds : spec_env -> forall n P Γ Δ c b vs ts C v',
  holds_clos P Γ c Δ b -> Forall2 (fun v t => holds P Γ v t) vs ts ->
  subslet Σ Γ (List.rev ts) Δ -> typing Σ Γ (subst0 (List.rev ts) b) C ->
  apply n P c vs = Some v' -> ∥ origin P Γ (subst0 (List.rev ts) b) C v' ∥.
Proof.
  unseal.
  exact VGInject.closure_subst_holds.
Qed.
Theorem unfold1_holds : spec_env -> forall n P Γ t A v v',
  typing Σ Γ t A -> holds P Γ v t ->
  unfold1 n P v = Some (Some v') ->
  ∥ ∑ u, holds P Γ v' u × cumulSpec0 typing Σ Γ Conv t u A × head_exposed Γ u ∥.
Proof.
  unseal.
  intros HS n P Γ t A v v' ht Hh E.
  destruct (VGUnfold1.unfold1c_holds (Σ := Σ) (declarations := declarations) HS n P Γ t A v v' ht Hh E)
    as [(u & Hu & c & Hx)].
  constructor. exists u. split; [exact Hu|]. split; [exact c|].
  exact (exposed_of (fst HS) Γ t u A c Hx).
Qed.
Theorem unfold1_rigid : spec_env -> forall n m P Γ t A v,
  typing Σ Γ t A -> holds P Γ v t -> whnf m P v = Some v ->
  unfold1 n P v = Some None ->
  ∥ whnf_s Σ Γ t × (flex_head Γ t -> False) ∥.
Proof.
  unseal.
  intros HS n m P Γ t A v ht Hh E1 E2.
  destruct (VGUnfold1.unfold1c_rigid (Σ := Σ) (declarations := declarations) HS n m P Γ t A v ht Hh E1 E2)
    as [[Hnf Hf]].
  constructor. split; [exact Hnf|]. intros X. exact (Hf (flex_head_v X)).
Qed.
Theorem unfold1_progress : spec_env -> forall n m P Γ t A v,
  typing Σ Γ t A -> holds P Γ v t -> whnf m P v = Some v ->
  flex_head Γ t -> unfold1 n P v <> Some None.
Proof.
  intros HS n m P Γ t A v ht Hh E Hf E'.
  destruct (unfold1_rigid HS n m P Γ t A v ht Hh E E') as [[_ Hr]]. exact (Hr Hf).
Qed.
Theorem view_means : spec_env -> forall P Γ t v h K,
  holds P Γ v t -> is_whnf P v -> view P v = (h, K) ->
  exists x, decode_head P #|Γ| h = Some x /\ decode_frames P #|Γ| K x = Some (trans t).
Proof.
  unseal.
  intros HS P Γ t v h K Hh E Hv.
  destruct (VGWhnf.view_means_c (Σ := Σ) (declarations := declarations) HS 0 P Γ t v h K Hh (E 0) Hv) as (x & E1 & E2).
  exists x. rewrite decode_head_x, decode_frames_x. split; [exact E1|exact E2].
Qed.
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
Fixpoint frames_lead_args {P Γ x K t} (D : frames_of P Γ x K t) {struct D} : list app_annot :=
  match D with
  | fr_app _ args _ _ _ D' => args ++ frames_lead_args D'
  | _ => []
  end.
Definition fix_lead_ok (mfix : mfixpoint) (idx : nat) (args : list app_annot) : Prop :=
  forall narg fn arg, unfold_fix mfix idx = Some (narg, fn) -> nth_error args narg = Some arg ->
    isSortRel arg.(aa_sdom) Irrelevant.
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
| vo_fix mfix mfix' idx B K hv (D : frames_of P Γ (tFix mfix' idx) K t) :
    block_of P Γ mfix mfix' -> typing Σ Γ (tFix mfix' idx) B -> holds P Γ hv (tFix mfix' idx) ->
    fix_lead_ok mfix' idx (frames_lead_args D) -> view_of P Γ t (HFix mfix idx) K hv.
(** Adapters for [view_holds]: [VGViewHolds]' mirror inductives
    (over the unsealed [vholds]/[vholds_clos]) into the module's, built
    by [fix]/[match] (the mirrors have no elimination schemes). *)
Lemma holds_m {P Γ v t} : VGInstance.vholds Σ declarations P Γ v t -> holds P Γ v t.
Proof. rewrite holds_def. exact (fun h => h). Qed.

Lemma holds_clos_m {P Γ c Δ b} : VGInject.vholds_clos Σ declarations P Γ c Δ b -> holds_clos P Γ c Δ b.
Proof. rewrite holds_clos_def. exact (fun h => h). Qed.

Lemma Forall2_holds_m {P Γ vs ts} :
  Forall2 (fun v a => VGInstance.vholds Σ declarations P Γ v a) vs ts -> Forall2 (fun v a => holds P Γ v a) vs ts.
Proof. induction 1; constructor; [apply holds_m|]; assumption. Qed.

Definition case_of_m {P Γ ci p brs mdecl idecl pars pinvs pred brs'}
  (X : VGViewHolds.vcase_of Σ declarations P Γ ci p brs mdecl idecl pars pinvs pred brs') :
  case_of P Γ ci p brs mdecl idecl pars pinvs pred brs' :=
  let '(H1, (H2, (H3, (H4, H5)))) := X in
  (Forall2_holds_m H1, (Forall2_holds_m H2, (fun a => holds_clos_m (H3 a), (H4,
    fun i names b br cdecl E1 E2 E3 =>
      match H5 i names b br cdecl E1 E2 E3 with
      | conj Hn Hb => conj Hn (fun a => holds_clos_m (Hb a))
      end)))).

Definition block_of_m {P Γ mfix mfix'} (X : VGViewHolds.vblock_of Σ declarations P Γ mfix mfix') :
  block_of P Γ mfix mfix' :=
  match X with
  | conj El H => conj El (fun i na ty ra b d E1 E2 =>
      match H i na ty ra b d E1 E2 with
      | conj Hn (conj Hr (conj Ht Hb)) => conj Hn (conj Hr (conj (holds_m Ht) (holds_clos_m Hb)))
      end)
  end.

Fixpoint frames_m {P Γ x K t} (D : VGViewHolds.vframes_of Σ declarations P Γ x K t) {struct D} : frames_of P Γ x K t :=
  match D with
  | VGViewHolds.vfr_nil => fr_nil P Γ x
  | VGViewHolds.vfr_app vs args K t H D' => fr_app P Γ x vs args K t (Forall2_holds_m H) (frames_m D')
  | VGViewHolds.vfr_proj p u pars s K t D' => fr_proj P Γ x p u pars s K t (frames_m D')
  | VGViewHolds.vfr_fix fixapp na sA sB A B f K t H D' =>
      fr_fix P Γ x fixapp na sA sB A B f K t (holds_m H) (frames_m D')
  | VGViewHolds.vfr_case ci p brs mdecl idecl pars pinvs pred brs' K t Hd Hc D' =>
      fr_case P Γ x ci p brs mdecl idecl pars pinvs pred brs' K t Hd (case_of_m Hc) (frames_m D')
  end.

Fixpoint frames_lead_m {P Γ x K t} (D : VGViewHolds.vframes_of Σ declarations P Γ x K t) {struct D} :
  frames_lead_args (frames_m D) = VGViewHolds.vframes_lead_args Σ declarations D :=
  match D as D0 return frames_lead_args (frames_m D0) = VGViewHolds.vframes_lead_args Σ declarations D0 with
  | VGViewHolds.vfr_app vs args K t H D' => f_equal (app args) (frames_lead_m D')
  | _ => eq_refl
  end.

Definition head_of_m {P Γ x h} (X : VGViewHolds.vhead_of Σ declarations P Γ x h) : head_of P Γ x h :=
  match X with
  | VGViewHolds.vho_sort s => ho_sort P Γ s
  | VGViewHolds.vho_prod na sA sB A B dom cod H1 H2 => ho_prod P Γ na sA sB A B dom cod (holds_m H1) (holds_clos_m H2)
  | VGViewHolds.vho_lambda na sA sB A B b dom body H1 H2 =>
      ho_lambda P Γ na sA sB A B b dom body (holds_m H1) (holds_clos_m H2)
  | VGViewHolds.vho_level l H => ho_level P Γ l H
  | VGViewHolds.vho_const c u => ho_const P Γ c u
  | VGViewHolds.vho_cofix mfix mfix' idx H => ho_cofix P Γ mfix mfix' idx (block_of_m H)
  | VGViewHolds.vho_case ci p c brs mdecl idecl pars pinvs pred cv brs' Hd Hc Hv =>
      ho_case P Γ ci p c brs mdecl idecl pars pinvs pred cv brs' Hd (case_of_m Hc) (holds_m Hv)
  end.

Definition view_of_m {P Γ t h K hv} (X : VGViewHolds.vview_of Σ declarations P Γ t h K hv) : view_of P Γ t h K hv :=
  match X with
  | VGViewHolds.vvo_head x B h K hv Hh ht Hv D => vo_head P Γ t x B h K hv (head_of_m Hh) ht (holds_m Hv) (frames_m D)
  | VGViewHolds.vvo_ind i u args vs K hv H D => vo_ind P Γ t i u args vs K hv (Forall2_holds_m H) (frames_m D)
  | VGViewHolds.vvo_construct i k u args vs K hv H D =>
      vo_construct P Γ t i k u args vs K hv (Forall2_holds_m H) (frames_m D)
  | VGViewHolds.vvo_fix mfix mfix' idx B K hv D Hb ht Hv Hl =>
      vo_fix P Γ t mfix mfix' idx B K hv (frames_m D) (block_of_m Hb) ht (holds_m Hv)
        (eq_rect_r (fix_lead_ok mfix' idx) Hl (frames_lead_m D))
  end.

(** [view_holds]: [VGViewHolds.view_holds_c] (both modes; at δ off the
    witness chain is δ-free, R1-nb), over the module's inductives. *)
Theorem view_holds : spec_env -> forall P Γ v t h K,
  holds P Γ v t -> is_whnf P v -> view P v = (h, K) ->
  ∥ view_of P Γ t h K (head P v) ∥ /\ is_whnf P (head P v).
Proof.
  intros HS P Γ v t h K Hh E Hv. rewrite holds_def in Hh.
  destruct (VGViewHolds.view_holds_c (Σ := Σ) (declarations := declarations) HS 0 P Γ v t h K Hh (E 0) Hv) as [[D] _].
  split; [constructor; exact (view_of_m D)|].
  intros n. exact (proj2 (VGViewHolds.view_holds_c (Σ := Σ) (declarations := declarations) HS n P Γ v t h K Hh (E n) Hv)).
Qed.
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
(** Adapters for the plug clauses: the module's [frames_of] (over the
    sealed [holds]) into [VGPlugHolds]' mirror [pframes_of] (over
    [vholds]), keeping [frames_letfree]. *)
Lemma holds_v {P Γ v t} : holds P Γ v t -> VGInstance.vholds Σ declarations P Γ v t.
Proof. rewrite holds_def. exact (fun h => h). Qed.

Lemma holds_clos_v {P Γ c Δ b} : holds_clos P Γ c Δ b -> VGInject.vholds_clos Σ declarations P Γ c Δ b.
Proof. rewrite holds_clos_def. exact (fun h => h). Qed.

Lemma Forall2_holds_v {P Γ vs ts} :
  Forall2 (fun v a => holds P Γ v a) vs ts -> Forall2 (fun v a => VGInstance.vholds Σ declarations P Γ v a) vs ts.
Proof. induction 1; constructor; [apply holds_v|]; assumption. Qed.

Lemma case_of_p {P Γ ci p brs mdecl idecl pars pinvs pred brs'} :
  case_of P Γ ci p brs mdecl idecl pars pinvs pred brs' ->
  VGPlugHolds.pcase_of Σ declarations P Γ ci p brs mdecl idecl pars pinvs pred brs'.
Proof.
  intros (H1 & H2 & H3 & H4 & H5).
  refine (Forall2_holds_v H1, (Forall2_holds_v H2, (fun a => holds_clos_v (H3 a), (H4, _)))).
  intros i names b br cdecl E1 E2 E3. destruct (H5 i names b br cdecl E1 E2 E3) as [Hn Hb].
  split; [exact Hn|]. intros a. exact (holds_clos_v (Hb a)).
Qed.

Fixpoint frames_p {P Γ x K t} (D : frames_of P Γ x K t) {struct D} : VGPlugHolds.pframes_of Σ declarations P Γ x K t :=
  match D with
  | fr_nil => VGPlugHolds.pfr_nil Σ declarations P Γ x
  | fr_app vs args K t H D' => VGPlugHolds.pfr_app Σ declarations P Γ x vs args K t (Forall2_holds_v H) (frames_p D')
  | fr_proj p u pars s K t D' => VGPlugHolds.pfr_proj Σ declarations P Γ x p u pars s K t (frames_p D')
  | fr_fix fixapp na sA sB A B f K t H D' =>
      VGPlugHolds.pfr_fix Σ declarations P Γ x fixapp na sA sB A B f K t (holds_v H) (frames_p D')
  | fr_case ci p brs mdecl idecl pars pinvs pred brs' K t Hd Hc D' =>
      VGPlugHolds.pfr_case Σ declarations P Γ x ci p brs mdecl idecl pars pinvs pred brs' K t Hd (case_of_p Hc) (frames_p D')
  end.

Lemma letfree_p : forall P Γ x K t (D : frames_of P Γ x K t), frames_letfree D -> VGPlugHolds.frames_letfree (frames_p D).
Proof.
  fix IH 6. intros P Γ x K t D. destruct D as [|vs args K t H D|p u pars s K t D|fixapp na sA sB A B f K t H D
    |ci p brs mdecl idecl pars pinvs pred brs' K t Hd Hc D]; cbn [frames_letfree frames_p VGPlugHolds.frames_letfree].
  - intros _. exact I.
  - exact (IH _ _ _ _ _ D).
  - exact (IH _ _ _ _ _ D).
  - exact (IH _ _ _ _ _ D).
  - intros [Hl HD]. split; [exact Hl|exact (IH _ _ _ _ _ D HD)].
Qed.

Lemma decoded_p : forall P Γ x K t (D : frames_of P Γ x K t), frames_decoded D -> VGPlugHolds.frames_decoded (frames_p D).
Proof.
  fix IH 6. intros P Γ x K t D. destruct D as [|vs args K t H D|p u pars s K t D|fixapp na sA sB A B f K t H D
    |ci p brs mdecl idecl pars pinvs pred brs' K t Hd Hc D]; cbn [frames_decoded frames_p VGPlugHolds.frames_decoded].
  - intros _. exact I.
  - exact (IH _ _ _ _ _ D).
  - exact (IH _ _ _ _ _ D).
  - exact (IH _ _ _ _ _ D).
  - intros [Hl HD]. split; [|exact (IH _ _ _ _ _ D HD)]. intros y. rewrite <- decode_frame_x. exact (Hl y).
Qed.

Theorem plug_holds : spec_env -> forall n P Γ v t h K x t0' t' A v',
  holds P Γ v t -> is_whnf P v -> view P v = (h, K) ->
  holds P Γ x t0' -> forall (D : frames_of P Γ t0' K t'), frames_decoded D -> typing Σ Γ t' A ->
  plug n P K x = Some v' -> ∥ origin P Γ t' A v' ∥.
Proof.
  unseal.
  intros HS n P Γ v t h K x t0' t' A v' Hh E Hv Hx D HD ht Ep.
  exact (VGPlugHolds.plug_holds_c HS n P Γ v t h K x t0' t' A v' Hh (E n) Hv Hx (frames_p D) (decoded_p _ _ _ _ _ D HD) ht Ep).
Qed.
Theorem plug_prefix_holds : spec_env -> forall n P Γ v t h K1 K2 x t0' t1 A v',
  holds P Γ v t -> is_whnf P v -> view P v = (h, K1 ++ K2) ->
  holds P Γ x t0' -> forall (D : frames_of P Γ t0' K1 t1), frames_letfree D -> typing Σ Γ t1 A ->
  plug n P K1 x = Some v' -> ∥ origin P Γ t1 A v' ∥.
Proof.
  unseal.
  intros HS n P Γ v t h K1 K2 x t0' t1 A v' Hh E Hv Hx D HD ht Ep.
  exact (VGPlugHolds.plug_prefix_holds_c HS n P Γ v t h K1 K2 x t0' t1 A v' Hh (E n) Hv Hx (frames_p D) (letfree_p _ _ _ _ _ D HD) ht Ep).
Qed.
Theorem plug_suffix_holds : spec_env -> forall n P Γ v t h K1 K2 x t0' t2 A v',
  holds P Γ v t -> is_whnf P v -> view P v = (h, K1 ++ K2) ->
  holds P Γ x t0' -> forall (D : frames_of P Γ t0' K2 t2), frames_decoded D -> typing Σ Γ t2 A ->
  plug n P K2 x = Some v' -> ∥ origin P Γ t2 A v' ∥.
Proof.
  unseal.
  intros HS n P Γ v t h K1 K2 x t0' t2 A v' Hh E Hv Hx D HD ht Ep.
  exact (VGPlugHolds.plug_suffix_holds_c HS n P Γ v t h K1 K2 x t0' t2 A v' Hh (E n) Hv Hx (frames_p D) (decoded_p _ _ _ _ _ D HD) ht Ep).
Qed.
Theorem fast_decode : forall P d v w,
  fast P v w = true -> decode P d v = decode P d w.
Proof.
  unseal.
  exact VGOps.fast_decode.
Qed.
Theorem whnf_mono : forall n n' P d v v' u,
  n <= n' -> whnf n P v = Some v' -> decode P d v' = Some u ->
  exists v'', whnf n' P v = Some v'' /\ decode P d v'' = Some u.
Proof.
  unseal.
  exact VGWhnf.whnfc_mono.
Qed.
Theorem apply_mono : forall n n' P d v vs v' u,
  n <= n' -> apply n P v vs = Some v' -> decode P d v' = Some u ->
  exists v'', apply n' P v vs = Some v'' /\ decode P d v'' = Some u.
Proof.
  unseal.
  exact VGOps.apply_mono.
Qed.
Theorem unfold1_mono : forall n n' P d v r,
  n <= n' -> unfold1 n P v = Some r ->
  exists r', unfold1 n' P v = Some r' /\
    match r, r' with
    | None, None => True
    | Some v', Some v'' => forall u, decode P d v' = Some u -> decode P d v'' = Some u
    | _, _ => False
    end.
Proof.
  unseal.
  exact VGUnfold1.unfold1c_mono.
Qed.
Theorem plug_mono : forall n n' P d K x v' u,
  n <= n' -> plug n P K x = Some v' -> decode P d v' = Some u ->
  exists v'', plug n' P K x = Some v'' /\ decode P d v'' = Some u.
Proof.
  unseal.
  exact VGSteps.plug_mono.
Qed.
Theorem load_mono : forall n n' Γ ts P vs,
  n <= n' -> load n declarations Γ ts = Some (P, vs) ->
  exists P' vs', load n' declarations Γ ts = Some (P', vs') /\
    forall d, map (decode P' d) vs' = map (decode P d) vs.
Proof.
  unseal.
  exact (VGOps.load_mono false declarations).
Qed.
Theorem load_total : spec_env -> SN Σ -> forall Γ ts As,
  wf_local Σ Γ -> All2 (fun t A => typing Σ Γ t A) ts As ->
  request_cofree declarations (trans_local Γ) (map trans ts) ->
  exists n0, forall n, n0 <= n ->
    exists P vs, load n declarations (trans_local Γ) (map trans ts) = Some (P, vs) /\
      Forall (fun v => exists v', whnf n P v = Some v') vs.
Proof.
  unseal.
  intros HS sn. exact (VGLoadTotal.load_total_c HS sn false).
Qed.
(** v6.15: the declaration views ([VGDecl]). *)
Theorem lookup_eq : forall P Γ c, ctx_ok P Γ ->
  lookup P c = TemplateConversion.template_lookup declarations c.
Proof. exact (@VGDecl.vlookup_eq declarations). Qed.
Theorem decl_of_eq : forall P Γ w h K c, ctx_ok P Γ -> view P w = (h, K) -> head_name h = Some c ->
  exists r, decl_of P w = option_map (fun D => (r, D)) (TemplateConversion.template_lookup declarations c).
Proof. exact (@VGDecl.vdecl_of_eq declarations). Qed.
Theorem decl_handle : forall P v w h K h' K' r D D' k k',
  view P v = (h, K) -> view P w = (h', K') ->
  decl_of P v = Some (r, D) -> decl_of P w = Some (r, D') ->
  vhead_key h = Some k -> vhead_key h' = Some k' -> k = k'.
Proof. exact VGDecl.vdecl_handle. Qed.
Theorem tele_ctor : forall P Γ w i k u K, ctx_ok P Γ -> view P w = (HConstruct i k u, K) ->
  tele P (DCtor w) = option_map (fun '(md, cd) => TemplateConversion.template_constructor_telescope i u md cd)
    (TemplateConversion.template_constructor declarations i k).
Proof. exact (@VGDecl.vtele_ctor declarations). Qed.
Theorem tele_ind : forall P Γ w i u K, ctx_ok P Γ -> view P w = (HInd i u, K) ->
  tele P (DInd w) = option_map (fun '(md, id) => TemplateConversion.template_inductive_telescope u md id)
    (TemplateConversion.template_inductive declarations i).
Proof. exact (@VGDecl.vtele_ind declarations). Qed.
Theorem tele_rec : forall P Γ w i u K, ctx_ok P Γ -> view P w = (HInd i u, K) ->
  tele P (DRec w) =
    match TemplateConversion.template_inductive declarations i with
    | Some (md, id) => option_map (fun cd => TemplateConversion.template_constructor_telescope i u md cd)
        (nth_error id.(Ast.Env.ind_ctors) 0)
    | None => None
    end.
Proof. exact (@VGDecl.vtele_rec declarations). Qed.
Theorem dinject_tele : forall P r tel j decl d env,
  tele P r = Some tel -> nth_error tel j = Some decl ->
  dinject P r j d env = inject P d env (decl_term decl).
Proof. exact VGDecl.vdinject_tele. Qed.
Theorem dinject_const : forall P Γ w c u K cb d env, ctx_ok P Γ -> view P w = (HConst c u, K) ->
  TemplateConversion.template_lookup declarations c = Some (Ast.Env.ConstantDecl cb) ->
  dinject P (DConstTy w) 0 d env = inject P d env (subst_instance u cb.(Ast.Env.cst_type)).
Proof. exact (@VGDecl.vdinject_const declarations). Qed.
Theorem dinject_proj : forall P Γ w i u K md id p pd d env, ctx_ok P Γ -> view P w = (HInd i u, K) ->
  TemplateConversion.template_inductive declarations i = Some (md, id) ->
  nth_error id.(Ast.Env.ind_projs) p = Some pd ->
  dinject P (DProjTy w p) 0 d env = inject P d env (subst_instance u pd.(Ast.Env.proj_type)).
Proof. exact (@VGDecl.vdinject_proj declarations). Qed.
End Spec.

End LazyValueM.

(** The ascription: [LazyValueM] is a [VALUE_ENGINE]. *)
Module LazyValueM_check : VALUE_ENGINE := LazyValueM.

Print Assumptions LazyValueM_check.view_holds.
Print Assumptions LazyValueM_check.whnf_holds.
Print Assumptions LazyValueM_check.unfold1_holds.
Print Assumptions LazyValueM_check.load_holds.
