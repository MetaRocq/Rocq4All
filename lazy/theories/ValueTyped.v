(* Distributed under the terms of the MIT license. *)
(** * ValueTyped.v — the kernel's value invariant, typed: [vty] (W-PLAN §3, packet W0)

    [vty Γ v t A : Type] — "the value [v] has the STRUCTURAL term [t] of type [A] at [Γ]".  The
    kernel's [to_constr] invariant ([cClosure.ml:512–524]): a closure is its CODE, typed in its
    binding context [Γ ,,, Δ], plus its ENVIRONMENT, a substitution typed value by value ([vtys]);
    its term is the instance [subst0 s t0], never the thing typed.  Spine forms (paps,
    accumulators) are applications of typed pieces; saturated nodes ([tInd]/[tConstruct] carry all
    their arguments) are nodes; [vty_cumul] is the [type_Cumul] of values.

    Codes ([code_at]): the IL code [c] of a value built at [Γ] is, up to the laziness markers
    ([strip]), the front end's translation at depth [d] (the number of environment slots) with the
    tables at [#|Γ|] ([tbd #|Γ|], [ValueDepth.tb_at] in the instances), its leaves in the program's
    ([Ld #|Γ|]).  Free variables of [Γ] are atoms ([AHyp]); the codes never mention [Γ]'s indices.

    Deviations from the plan's table (W-PLAN §3.1), named:
    - [vtys] has LET slots ([vtys_def]): the ζ row ([eval b (vd :: env)]) and the ι row's
      [bind_ctx] put let values in environments; the slot's value is convertible to the instance of
      the let's body (the eager engine evaluates every body, the lazy one every product's domain,
      so it is a reduct, not the instance).  The substitution lemma and P2 for such environments
      are [ValueTypedSubst.csub_typing]/[csub_conv].
    - The thunk clause (§3.3) relates the forced value's term to the thunk's by CONVERSION, not by a
      [reds_nb] chain: conversion is stable under weakening ([vty_lift]) and context conversion
      ([vty_ctx_conv]), a [red1a_nb] chain is not (a [rn_rel] step reads [Γ]'s let bodies, and the
      base has no renaming lemma for [red1a_nb]).  The untyped chain for the measure is [rredc]'s
      first half, built by the op side (W3).  Global thunks carry the same clause (δ).
    - [vty_prod]: the codomain closure's code is the PRODUCT's own pair [Ilam na A B] (the machine's
      [Tprod na vA (Tclos (Ilam na A B) env)], [ILLazyMachine.v:412]), not [Ilam na (Iatom _) B].
    - [va_switch]: the case's code with ANY scrutinee code ([TAswitch] stores none); the term is the
      instance with the forced scrutinee's term in place ([set_scrut]).
    - [va_proj]: the projection's identity is tied to the table by a code at depth 1 ([tProj … (tRel 0)]).
    - No cofixpoint accumulators: the front declines cofixpoints (W-PLAN §14, C0). *)

From Stdlib Require Import List Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICLiftSubst
  PCUICAnnotatedSpine PCUICAlphaAdmissible PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require Import GIdx IL ILDecode ILMachine ILLazyMachine ILLazyDecode ILLazyInv Thunk.
From MetaRocq.Lazy Require Import LazyGuard Red1aNb ValueTypedSubst.
From MetaRocq.Lazy Require LazyFront LazyReflect OriginSyntactic.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
Import ListNotations.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** The case node with its scrutinee replaced (the stuck match's term). *)
Definition set_scrut (t c : term) : term :=
  match t with tCase ci p _ brs => tCase ci p c brs | _ => t end.

(** The atoms a free [TAid] stands for: a variable of [Γ], a sort, a constant. *)
Definition is_atom_term (t : term) : bool :=
  match t with tRel _ | tSort _ | tConst _ _ => true | _ => false end.

Section Typed.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} (Σ : global_env_ext).
Context (decls : Ast.Env.global_declarations) (tbd : nat -> LazyFront.tables) (Ld : nat -> LazyFront.leaf -> Prop).

Local Abbreviation lvl := (LazyFront.front_level decls).

(** The strict translation of [t] at depth [d] with the tables of [Γ]. *)
Definition tsd (Γ : context) (d : nat) (t : term) : il :=
  LazyFront.trans_at decls (tbd #|Γ|) lvl LazyFront.strict_policy d (trans t).

(** [c] is the code of [t0] under [d] environment slots, markers erased, leaves the program's, no
    marker at an application head ([nmh], W2-WIRING-PLAN §2.3: the front delays only arguments, let
    definitions and fix types, never a head). *)
Definition code_at (Γ : context) (d : nat) (c : il) (t0 : term) : Prop :=
  strip c = tsd Γ d t0 /\ Forall (Ld #|Γ|) (LazyFront.leaves_at lvl decls d (trans t0)) /\ nmh c = true.

Local Notation conv Γ t u A := (cumulSpec0 typing Σ Γ Conv t u A).

Inductive vty (Γ : context) : tvalue -> term -> term -> Type :=
| vty_clos c rho Δ s t0 A :
    vtys Γ rho s Δ -> code_at Γ #|Δ| c t0 -> is_lam c = true -> Σ ;;; Γ ,,, Δ |- t0 : A ->
    vty Γ (Tclos c rho) (subst0 s t0) (subst0 s A)
| vty_fix mfix rho i Δ s mfix0 A :
    vtys Γ rho s Δ -> code_at Γ #|Δ| (Ifix mfix i) (tFix mfix0 i) -> Σ ;;; Γ ,,, Δ |- tFix mfix0 i : A ->
    vty Γ (Tfix mfix rho i) (subst0 s (tFix mfix0 i)) (subst0 s A)
| vty_thunk p e th Δ s t0 A :
    vtys Γ e s Δ -> code_at Γ #|Δ| p t0 -> Σ ;;; Γ ,,, Δ |- t0 : A ->
    (** the thunk clause ([ILLazyInv.tw_thunk], typed) *)
    (Thunk.force th = Tbot) +
    (∑ t', vty Γ (Thunk.force th) t' (subst0 s A) × (is_thunk (Thunk.force th) = false) ×
           conv Γ (subst0 s t0) t' (subst0 s A)) ->
    vty Γ (Tthunk (None, p, e) th) (subst0 s t0) (subst0 s A)
| vty_gthunk g p e th t A :
    is_atom_term t = true -> code_at Γ 0 (Iatom g) t -> Σ ;;; Γ |- t : A ->
    (Thunk.force th = Tbot) +
    (∑ t', vty Γ (Thunk.force th) t' A × (is_thunk (Thunk.force th) = false) × conv Γ t t' A) ->
    vty Γ (Tthunk (Some g, p, e) th) t A
| vty_pap f args skip tf Tf spine A :
    vty Γ f tf Tf -> vspine Γ args spine -> Σ ;;; Γ |- mkApps tf spine : A ->
    vty Γ (Tpap f args skip) (mkApps tf spine) A
| vty_block r np bt prho fs Δ s ps0 fts ind k u A :
    code_at Γ 0 (Ictor r) (tConstruct ind k u []) -> vtys Γ prho s Δ ->
    All2 (fun p p0 => code_at Γ #|Δ| p p0 × ∑ T, Σ ;;; Γ ,,, Δ |- p0 : T) (tblock_pars np bt) ps0 ->
    vargs Γ fs fts ->
    Σ ;;; Γ |- tConstruct ind k u (map (subst0 s) ps0 ++ fts) : A ->
    #|tblock_pars np bt| = np ->
    vty Γ (Tblock r np bt prho fs) (tConstruct ind k u (map (subst0 s) ps0 ++ fts)) A
| vty_prod na vA cA A B rho Δ s A0 B0 sA sB :
    vty Γ vA cA (tSort sA) -> vtys Γ rho s Δ ->
    code_at Γ #|Δ| (Iprod na A B) (tProd na sA sB A0 B0) ->
    Σ ;;; Γ ,,, Δ |- tProd na sA sB A0 B0 : tSort (Sort.sort_of_product sA sB) ->
    conv Γ (subst0 s A0) cA (tSort sA) ->
    vty Γ (Tprod na vA (Tclos (Ilam na A B) rho))
        (tProd na sA sB cA (subst s 1 B0)) (tSort (Sort.sort_of_product sA sB))
| vty_accu a args ta spine A :
    vatom Γ a ta -> vspine Γ args spine -> Σ ;;; Γ |- mkApps ta spine : A ->
    vty Γ (Taccu a args) (mkApps ta spine) A
| vty_accu_ind g args ind u ts A :
    code_at Γ 0 (Iatom g) (tInd ind u []) -> vargs Γ args ts -> Σ ;;; Γ |- tInd ind u ts : A ->
    vty Γ (Taccu (TAid g) args) (tInd ind u ts) A
| vty_accu_ctor r args ind k u ts A :
    code_at Γ 0 (Ictor r) (tConstruct ind k u []) -> vargs Γ args ts -> Σ ;;; Γ |- tConstruct ind k u ts : A ->
    vty Γ (Taccu (TActor r) args) (tConstruct ind k u ts) A
| vty_cumul v t A B s :
    vty Γ v t A -> Σ ;;; Γ |- B : tSort s -> conv Γ A B (tSort s) ->
    vty Γ v t B

(** The head of a neutral spine.  No rule for [TAapp]: a product is never applied
    (W-PLAN P5, [prod_not_applied]). *)
with vatom (Γ : context) : tatom -> term -> Type :=
| va_id g t A : is_atom_term t = true -> code_at Γ 0 (Iatom g) t -> Σ ;;; Γ |- t : A -> vatom Γ (TAid g) t
| va_clos v t A : vty Γ v t A -> vatom Γ (TAclos v) t
| va_let na d A b rho Δ s t0 T :
    vtys Γ rho s Δ -> code_at Γ #|Δ| (Ilet na d A b) t0 -> Σ ;;; Γ ,,, Δ |- t0 : T ->
    vatom Γ (TAlet na d A b rho) (subst0 s t0)
| va_fix r fp tr Tr tfp Tfp a :
    vty Γ r tr Tr -> vty Γ fp tfp Tfp -> a.(aa_arg) = tr ->
    vatom Γ (TAfix r fp) (mkApps tfp [a])
| va_proj p v t T pr u pars sp :
    vty Γ v t T -> code_at Γ 1 (Iproj p (Irel 0)) (tProj pr u pars sp (tRel 0)) ->
    vatom Γ (TAproj p v) (tProj pr u pars sp t)
| va_switch ci pars pr c v brs rho Δ s t0 T tv Tv :
    vtys Γ rho s Δ -> code_at Γ #|Δ| (Icase ci pars pr c brs) t0 -> Σ ;;; Γ ,,, Δ |- t0 : T ->
    vty Γ v tv Tv ->
    vatom Γ (TAswitch ci pars pr v brs rho) (set_scrut (subst0 s t0) tv)

(** The environment, value by value: an assumption slot typed at the instance of its type, a let
    slot moreover convertible to the instance of its body. *)
with vtys (Γ : context) : list tvalue -> list term -> context -> Type :=
| vtys_nil : vtys Γ [] [] []
| vtys_ass v vs a s Δ na sA A :
    vtys Γ vs s Δ -> vty Γ v a (subst0 s A) ->
    vtys Γ (v :: vs) (a :: s) (Δ ,, vass na sA A)
| vtys_def v vs a s Δ na sA d A :
    vtys Γ vs s Δ -> vty Γ v a (subst0 s A) -> conv Γ (subst0 s d) a (subst0 s A) ->
    vtys Γ (v :: vs) (a :: s) (Δ ,, vdef na sA d A)

(** A spine's arguments: each value's term is the argument's, typed at the annotation's domain. *)
with vspine (Γ : context) : list tvalue -> list (app_annot_ term) -> Type :=
| vsp_nil : vspine Γ [] []
| vsp_cons v vs a spine :
    vty Γ v a.(aa_arg) a.(aa_dom) -> vspine Γ vs spine -> vspine Γ (v :: vs) (a :: spine)

(** A node's arguments (fields of a block, arguments of a saturated node): plain terms. *)
with vargs (Γ : context) : list tvalue -> list term -> Type :=
| vargs_nil : vargs Γ [] []
| vargs_cons v vs t ts T : vty Γ v t T -> vargs Γ vs ts -> vargs Γ (v :: vs) (t :: ts).

End Typed.

(** ** Every structural term is typed: the substitution lemma ([csub_typing]) at the closures,
    the node's own premise at the spines and nodes (W-PLAN §3.5). *)

Section Typing.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ)
  {decls : Ast.Env.global_declarations} {tbd : nat -> LazyFront.tables} {Ld : nat -> LazyFront.leaf -> Prop}.

Local Abbreviation vty := (vty Σ decls tbd Ld).
Local Abbreviation vtys := (vtys Σ decls tbd Ld).

Fixpoint vty_typing {Γ v t A} (h : vty Γ v t A) {struct h} : Σ ;;; Γ |- t : A
with vtys_csub {Γ vs s Δ} (h : vtys Γ vs s Δ) {struct h} : csub (Σ := Σ) Γ s s Δ.
Proof.
  - destruct h as [c rho Δ s t0 A hs hc hl ht|mfix rho i Δ s mfix0 A hs hc ht|p e th Δ s t0 A hs hc ht hth
      |g p e th t A ha hc ht hth|f args skip tf Tf spine A hf hsp ht|r np bt prho fs Δ s ps0 fts ind k u A hc hs hps hfs ht hnp
      |na vA cA A B rho Δ s A0 B0 sA sB hA hs hc ht hcA|a args ta spine A ha hsp ht|g args ind u ts A hc hts ht
      |r args ind k u ts A hc hts ht|v t A B s h hB hAB].
    + exact (csub_typing wfΣ hInj (vtys_csub _ _ _ _ hs) ht).
    + exact (csub_typing wfΣ hInj (vtys_csub _ _ _ _ hs) ht).
    + exact (csub_typing wfΣ hInj (vtys_csub _ _ _ _ hs) ht).
    + exact ht.
    + exact ht.
    + exact ht.
    + pose proof (hp := csub_typing wfΣ hInj (vtys_csub _ _ _ _ hs) ht). cbn [subst] in hp.
      exact (conv_r wfΣ (prod_dom_conv wfΣ hp hcA)).
    + exact ht.
    + exact ht.
    + exact ht.
    + exact (type_Cumul Σ Γ _ _ _ _ (vty_typing _ _ _ _ h) hB hAB).
  - destruct h as [|v vs a s Δ na sA A hs hv|v vs a s Δ na sA d A hs hv hd].
    + constructor.
    + apply csub_ass; [exact (vtys_csub _ _ _ _ hs)|exact (conv_refl (vty_typing _ _ _ _ hv))].
    + apply csub_def; [exact (vtys_csub _ _ _ _ hs)|exact hd|exact (conv_refl (vty_typing _ _ _ _ hv))].
Qed.

End Typing.

(** ** The decoding of a value is the code of its structural term ([vty_tdec]); the leaves of the
    structural term are the program's ([vty_leaves]).  The key law: the translation commutes with
    substitution ([LazyReflect.tr_subst], W-PLAN §2 fact 6). *)

Section Tdec.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  {decls : Ast.Env.global_declarations} {tbd : nat -> LazyFront.tables} {Ld : nat -> LazyFront.leaf -> Prop}.

Local Abbreviation vty := (vty Σ decls tbd Ld).
Local Abbreviation vtys := (vtys Σ decls tbd Ld).
Local Abbreviation vatom := (vatom Σ decls tbd Ld).
Local Abbreviation vspine := (vspine Σ decls tbd Ld).
Local Abbreviation vargs := (vargs Σ decls tbd Ld).
Local Abbreviation tsd := (tsd decls tbd).
Local Abbreviation code_at := (code_at decls tbd Ld).

Lemma tsd_subst Γ s m t :
  tsd Γ m (subst s m t) = isubst (map (tsd Γ 0) s) m (tsd Γ (m + #|s|) t).
Proof.
  unfold tsd. rewrite OriginSyntactic.tred_trans_subst.
  pose proof (e := LazyReflect.tr_subst decls (tbd #|Γ|) (LazyFront.front_level decls) (trans t) (map trans s) m 0).
  rewrite !Nat.add_0_r, length_map, map_map in e. apply e.
  apply forallb_forall. intros x _. apply LazyReflect.iclosed_tr.
Qed.

Lemma tsd_mkApps Γ d f spine :
  tsd Γ d (mkApps f spine) = mkIApps (tsd Γ d f) (map (fun a => tsd Γ d a.(aa_arg)) spine).
Proof. unfold tsd. rewrite trans_mkApps, LazyReflect.tr_mkApps, map_map. reflexivity. Qed.

Lemma tsd_construct Γ d ind k u ts :
  tsd Γ d (tConstruct ind k u ts) = mkIApps (tsd Γ d (tConstruct ind k u [])) (map (tsd Γ d) ts).
Proof. unfold tsd. cbn [trans]. rewrite LazyReflect.tr_mkApps, map_map. reflexivity. Qed.

Lemma tsd_ind Γ d ind u ts :
  tsd Γ d (tInd ind u ts) = mkIApps (tsd Γ d (tInd ind u [])) (map (tsd Γ d) ts).
Proof. unfold tsd. cbn [trans]. rewrite LazyReflect.tr_mkApps, map_map. reflexivity. Qed.

Lemma code_closed {Γ d c t0} : code_at Γ d c t0 -> iclosed d c = true.
Proof. intros [e _]. rewrite <- iclosed_strip, e. apply LazyReflect.iclosed_tr. Qed.

(** The instance's code is the code closed by the environment's codes. *)
Lemma code_inst {Γ d c t0 s} : code_at Γ d c t0 -> #|s| = d ->
  dsubst (map (tsd Γ 0) s) 0 c = tsd Γ 0 (subst0 s t0).
Proof. intros [e _] <-. unfold dsubst. rewrite e, tsd_subst. reflexivity. Qed.

Lemma vtys_length {Γ vs s Δ} : vtys Γ vs s Δ -> (#|vs| = #|s|) * (#|s| = #|Δ|).
Proof.
  induction 1 as [|? ? ? ? ? ? ? ? _ [IH IH'] _|? ? ? ? ? ? ? ? ? _ [IH IH'] _ _]; cbn;
    [split; reflexivity| |]; split; f_equal; assumption.
Qed.

Lemma dsubst_case es k ci pars pr c brs :
  dsubst es k (Icase ci pars pr c brs) =
  Icase ci (map (dsubst es k) pars) (dsubst es (#|ci_pnames ci| + k) pr) (dsubst es k c)
    (map (fun br => (dctx (fst br), dsubst es (#|fst br| + k) (snd br))) brs).
Proof.
  unfold dsubst, dctx. cbn [strip isubst]. f_equal.
  - rewrite !map_map. reflexivity.
  - rewrite !map_map. apply map_ext. intros [ctx b]. cbn. rewrite length_map. reflexivity.
Qed.

Lemma tsd_set_scrut Γ t tv :
  (exists ci p c brs, t = tCase ci p c brs) ->
  tsd Γ 0 (set_scrut t tv) =
  match tsd Γ 0 t with Icase ci pars pr _ brs => Icase ci pars pr (tsd Γ 0 tv) brs | x => x end.
Proof.
  intros (ci & p & c & brs & ->). unfold tsd. cbn [set_scrut trans]. rewrite !LazyReflect.tr_case. reflexivity.
Qed.

Lemma mkIApps_case f l ci pars pr c brs : mkIApps f l = Icase ci pars pr c brs -> l = [] /\ f = Icase ci pars pr c brs.
Proof.
  revert f. induction l as [|a l IH]; intros f e; [split; [reflexivity|exact e]|].
  cbn in e. destruct (IH _ e) as [-> e']. discriminate e'.
Qed.

(** A term whose code is a match is a match. *)
Lemma tsd_case_shape Γ d t0 ci pars pr c brs :
  tsd Γ d t0 = Icase ci pars pr c brs -> ∑ ci0 p0 c0 brs0, t0 = tCase ci0 p0 c0 brs0.
Proof.
  unfold tsd. intros e. destruct t0; cbn [trans] in e; autorewrite with tr in e; try discriminate e.
  all: try first [ do 4 eexists; reflexivity
             | (destruct (Nat.ltb _ _); discriminate e)
             | (rewrite LazyReflect.tr_mkApps in e; destruct (mkIApps_case _ _ _ _ _ _ _ e) as [e1 e2];
                first [discriminate e1|discriminate e2])
             | (match goal with p : prim_val term |- _ => destruct p as [? []]; cbn in e;
                  autorewrite with tr in e; discriminate e end)
             | (rewrite LazyReflect.tr_cofix in e; discriminate e) ].
  - destruct prim as [tg pm]; destruct pm; cbn in e; autorewrite with tr in e; discriminate e.
Qed.

Fixpoint vty_tdec {Γ v t A} (h : vty Γ v t A) {struct h} : tdec v (tsd Γ 0 t)
with vatom_tdec {Γ a t} (h : vatom Γ a t) {struct h} : tdec_atom a (tsd Γ 0 t)
with vtys_tdecs {Γ vs s Δ} (h : vtys Γ vs s Δ) {struct h} : tdecs vs (map (tsd Γ 0) s)
with vspine_tdecs {Γ vs spine} (h : vspine Γ vs spine) {struct h} : tdecs vs (map (fun a => tsd Γ 0 a.(aa_arg)) spine)
with vargs_tdecs {Γ vs ts} (h : vargs Γ vs ts) {struct h} : tdecs vs (map (tsd Γ 0) ts).
Proof.
  - destruct h as [c rho Δ s t0 A hs hc hl ht|mfix rho i Δ s mfix0 A hs hc ht|p e th Δ s t0 A hs hc ht hth
      |g p e th t A ha hc ht hth|f args skip tf Tf spine A hf hsp ht|r np bt prho fs Δ s ps0 fts ind k u A hc hs hps hfs ht hnp
      |na vA cA A B rho Δ s A0 B0 sA sB hA hs hc ht hcA|a args ta spine A ha hsp ht|g args ind u ts A hc hts ht
      |r args ind k u ts A hc hts ht|v t A B s h hB hAB].
    + destruct (vtys_length hs) as [l1 l2].
      rewrite <- (code_inst (s := s) hc l2). apply td_clos; [exact (vtys_tdecs _ _ _ _ hs)| |exact hl].
      rewrite l1, l2. exact (code_closed hc).
    + destruct (vtys_length hs) as [l1 l2].
      rewrite <- (code_inst (s := s) hc l2). apply td_fix; [exact (vtys_tdecs _ _ _ _ hs)| |].
      * rewrite l1, l2. exact (code_closed hc).
      * destruct (inversion_tFix (wfΣ := wfΣ) ht) as (decl & _ & _ & hn & _).
        destruct hc as [e _]. unfold tsd in e. cbn [trans strip] in e. rewrite LazyReflect.tr_fix in e.
        injection e as e. apply (f_equal (@length _)) in e. rewrite !length_map in e. rewrite e.
        apply nth_error_Some. congruence.
    + destruct (vtys_length hs) as [l1 l2].
      rewrite <- (code_inst (s := s) hc l2). apply td_thunk; [exact (vtys_tdecs _ _ _ _ hs)|].
      rewrite l1, l2. exact (code_closed hc).
    + destruct hc as [eg _]. cbn [strip] in eg. rewrite <- eg. apply td_gthunk.
    + rewrite tsd_mkApps. apply td_pap; [exact (vty_tdec _ _ _ _ hf)|exact (vspine_tdecs _ _ _ hsp)].
    + destruct (vtys_length hs) as [l1 l2].
      rewrite tsd_construct. destruct hc as [ec _]. cbn [strip] in ec. rewrite <- ec, map_app, map_map.
      replace (map (fun x => tsd Γ 0 (subst0 s x)) ps0) with (map (dsubst (map (tsd Γ 0) s) 0) (tblock_pars np bt)).
      * apply td_blk; [exact (vtys_tdecs _ _ _ _ hs)| |exact (vargs_tdecs _ _ _ hfs)].
        rewrite l1, l2. clear -hps. induction hps as [|p p0 ps ps0' [hc0 _] _ IH]; [reflexivity|].
        cbn [forallb]. rewrite (code_closed hc0), IH. reflexivity.
      * clear -hps l2. induction hps as [|p p0 ps ps0' [hc0 _] _ IH]; [reflexivity|].
        cbn [map]. rewrite (code_inst hc0 l2), IH. reflexivity.
    + destruct (vtys_length hs) as [l1 l2].
      pose proof (hcl := code_closed hc).
      destruct hc as [e hL]. unfold tsd in e. cbn [strip trans] in e. rewrite LazyReflect.tr_prod in e.
      injection e as eA eB.
      unfold tsd. cbn [trans]. rewrite LazyReflect.tr_prod. fold (tsd Γ 0 cA).
      change (LazyFront.trans_at decls (tbd #|Γ|) (LazyFront.front_level decls) LazyFront.strict_policy 1 (trans (subst s 1 B0)))
        with (tsd Γ 1 (subst s 1 B0)).
      rewrite tsd_subst.
      eapply td_prod; [exact (vty_tdec _ _ _ _ hA)|].
      assert (hcl' : iclosed #|rho| (Ilam na A B) = true).
      { rewrite l1, l2. cbn [iclosed] in hcl |- *. exact hcl. }
      pose proof (hd := td_clos (Ilam na A B) rho _ (vtys_tdecs _ _ _ _ hs) hcl' eq_refl).
      unfold dsubst in hd. cbn [strip isubst] in hd. rewrite eB in hd.
      unfold tsd. rewrite l2. exact hd.
    + rewrite tsd_mkApps. apply td_accu; [exact (vatom_tdec _ _ _ ha)|exact (vspine_tdecs _ _ _ hsp)].
    + rewrite tsd_ind. destruct hc as [e _]. cbn [strip] in e. rewrite <- e.
      apply td_accu; [apply tda_id|exact (vargs_tdecs _ _ _ hts)].
    + rewrite tsd_construct. destruct hc as [e _]. cbn [strip] in e. rewrite <- e.
      apply td_accu; [apply tda_ctor|exact (vargs_tdecs _ _ _ hts)].
    + exact (vty_tdec _ _ _ _ h).
  - destruct h as [g t A hat hc ht|v t A hv|na d A b rho Δ s t0 T hs hc ht|r fp tr Tr tfp Tfp a hr hfp ea
      |p v t T pr u pars sp hv hc|ci pars pr c v brs rho Δ s t0 T tv Tv hs hc ht hv].
    + destruct hc as [ec _]. cbn [strip] in ec. rewrite <- ec. apply tda_id.
    + apply tda_clos. exact (vty_tdec _ _ _ _ hv).
    + destruct (vtys_length hs) as [l1 l2].
      rewrite <- (code_inst (s := s) hc l2). apply tda_let; [exact (vtys_tdecs _ _ _ _ hs)|].
      rewrite l1, l2. exact (code_closed hc).
    + rewrite tsd_mkApps. cbn [map mkIApps]. rewrite ea.
      apply tda_fix; [exact (vty_tdec _ _ _ _ hr)|exact (vty_tdec _ _ _ _ hfp)].
    + destruct hc as [ec _]. unfold tsd in ec. cbn [strip trans] in ec.
      rewrite LazyReflect.tr_proj, LazyReflect.tr_rel in ec. cbn in ec. injection ec as ->.
      unfold tsd. cbn [trans]. rewrite LazyReflect.tr_proj. apply tda_proj. exact (vty_tdec _ _ _ _ hv).
    + destruct (vtys_length hs) as [l1 l2].
      pose proof (hcl := code_closed hc).
      pose proof (ei := code_inst (s := s) hc l2).
      destruct hc as [ec _]. cbn [strip] in ec.
      destruct (tsd_case_shape _ _ _ _ _ _ _ _ (eq_sym ec)) as (ci0 & p0 & c0 & brs0 & ->).
      rewrite tsd_set_scrut; [|cbn [subst]; do 4 eexists; reflexivity].
      rewrite <- ei, dsubst_case.
      replace (Icase ci (map (dsubst (map (tsd Γ 0) s) 0) pars) (dsubst (map (tsd Γ 0) s) (#|ci_pnames ci| + 0) pr)
                 (tsd Γ 0 tv)
                 (map (fun br => (dctx (fst br), dsubst (map (tsd Γ 0) s) (#|fst br| + 0) (snd br))) brs))
        with (switch_term (map (tsd Γ 0) s) ci pars pr (tsd Γ 0 tv) brs).
      * apply tda_switch; [exact (vty_tdec _ _ _ _ hv)|exact (vtys_tdecs _ _ _ _ hs)|].
        unfold switch_closed. rewrite l1, l2. cbn [iclosed] in hcl |- *.
        rewrite !Bool.andb_true_iff in hcl |- *. destruct hcl as [[[h1 h2] _] h4]. tauto.
      * unfold switch_term, dbrs. rewrite Nat.add_0_r. f_equal. apply map_ext. intros br. rewrite Nat.add_0_r. reflexivity.
  - destruct h as [|v vs a s Δ na sA A hs hv|v vs a s Δ na sA d A hs hv hd]; cbn [map].
    + constructor.
    + constructor; [exact (vty_tdec _ _ _ _ hv)|exact (vtys_tdecs _ _ _ _ hs)].
    + constructor; [exact (vty_tdec _ _ _ _ hv)|exact (vtys_tdecs _ _ _ _ hs)].
  - destruct h as [|v vs a spine hv hs]; cbn [map].
    + constructor.
    + constructor; [exact (vty_tdec _ _ _ _ hv)|exact (vspine_tdecs _ _ _ hs)].
  - destruct h as [|v vs t ts T hv hs]; cbn [map].
    + constructor.
    + constructor; [exact (vty_tdec _ _ _ _ hv)|exact (vargs_tdecs _ _ _ hs)].
Qed.

Local Abbreviation lv := (LazyFront.leaves_at (LazyFront.front_level decls) decls).

Lemma fapp {X} (P : X -> Prop) l l' : Forall P l -> Forall P l' -> Forall P (l ++ l').
Proof. intros h h'. induction h; cbn; [exact h'|constructor; assumption]. Qed.

Lemma Forall_app_inv {X} (P : X -> Prop) l l' : Forall P (l ++ l') -> Forall P l /\ Forall P l'.
Proof. induction l as [|x l IH]; cbn; intros h; [split; [constructor|exact h]|]. inversion h; subst.
  destruct (IH H2). split; [constructor|]; assumption. Qed.

Lemma lv_trans_subst (Γ : context) (s : list term) m (t : term) :
  Forall (fun a => Forall (Ld #|Γ|) (lv 0 (trans a))) s -> Forall (Ld #|Γ|) (lv (m + #|s|) (trans t)) ->
  Forall (Ld #|Γ|) (lv m (trans (subst s m t))).
Proof.
  intros hs ht. rewrite OriginSyntactic.tred_trans_subst.
  pose proof (e := LazyReflect.lv_subst (LazyFront.front_level decls) decls (Ld #|Γ|) (trans t) (map trans s) m 0).
  rewrite !Nat.add_0_r, length_map in e. apply e; [|exact ht].
  apply Forall_map. exact hs.
Qed.

Lemma lv_trans_mkApps d f spine :
  lv d (trans (mkApps f spine)) = lv d (trans f) ++ concat (map (fun a => lv d (trans a.(aa_arg))) spine).
Proof. rewrite trans_mkApps, LazyReflect.lv_mkApps, map_map. reflexivity. Qed.

Lemma lv_case_scrut P d ci p (c c' : Ast.term) brs :
  Forall P (lv d (Ast.tCase ci p c brs)) -> Forall P (lv d c') -> Forall P (lv d (Ast.tCase ci p c' brs)).
Proof.
  rewrite !LazyReflect.lv_case. intros h1 h2. inversion h1 as [|? ? ha h1']; subst. inversion h1' as [|? ? hb h3]; subst.
  constructor; [exact ha|]. constructor; [exact hb|].
  apply Forall_app_inv in h3 as [x1 h3]. apply Forall_app_inv in h3 as [x2 h3]. apply Forall_app_inv in h3 as [x3 h3].
  apply Forall_app_inv in h3 as [_ h3].
  apply fapp; [exact x1|]. apply fapp; [exact x2|].
  apply fapp; [exact x3|]. apply fapp; [exact h2|exact h3].
Qed.

Fixpoint vty_leaves {Γ v t A} (h : vty Γ v t A) {struct h} : Forall (Ld #|Γ|) (lv 0 (trans t))
with vatom_leaves {Γ a t} (h : vatom Γ a t) {struct h} : Forall (Ld #|Γ|) (lv 0 (trans t))
with vtys_leaves {Γ vs s Δ} (h : vtys Γ vs s Δ) {struct h} : Forall (fun a => Forall (Ld #|Γ|) (lv 0 (trans a))) s
with vspine_leaves {Γ vs spine} (h : vspine Γ vs spine) {struct h} :
  Forall (fun a => Forall (Ld #|Γ|) (lv 0 (trans a.(aa_arg)))) spine
with vargs_leaves {Γ vs ts} (h : vargs Γ vs ts) {struct h} : Forall (fun a => Forall (Ld #|Γ|) (lv 0 (trans a))) ts.
Proof.
  - destruct h as [c rho Δ s t0 A hs hc hl ht|mfix rho i Δ s mfix0 A hs hc ht|p e th Δ s t0 A hs hc ht hth
      |g p e th t A ha hc ht hth|f args skip tf Tf spine A hf hsp ht|r np bt prho fs Δ s ps0 fts ind k u A hc hs hps hfs ht hnp
      |na vA cA A B rho Δ s A0 B0 sA sB hA hs hc ht hcA|a args ta spine A ha hsp ht|g args ind u ts A hc hts ht
      |r args ind k u ts A hc hts ht|v t A B s h hB hAB].
    + destruct (vtys_length hs) as [_ l2]. apply (lv_trans_subst Γ s 0); [exact (vtys_leaves _ _ _ _ hs)|].
      rewrite l2. exact (proj1 (proj2 hc)).
    + destruct (vtys_length hs) as [_ l2]. apply (lv_trans_subst Γ s 0); [exact (vtys_leaves _ _ _ _ hs)|].
      rewrite l2. exact (proj1 (proj2 hc)).
    + destruct (vtys_length hs) as [_ l2]. apply (lv_trans_subst Γ s 0); [exact (vtys_leaves _ _ _ _ hs)|].
      rewrite l2. exact (proj1 (proj2 hc)).
    + exact (proj1 (proj2 hc)).
    + rewrite lv_trans_mkApps. apply fapp; [exact (vty_leaves _ _ _ _ hf)|].
      apply Forall_concat, Forall_map. exact (vspine_leaves _ _ _ hsp).
    + destruct (vtys_length hs) as [_ l2]. pose proof (h0 := proj1 (proj2 hc)).
      cbn [trans] in h0 |- *. rewrite LazyReflect.lv_mkApps in h0 |- *. cbn [concat map] in h0. rewrite ?app_nil_r in h0.
      apply fapp; [exact h0|]. apply Forall_concat, Forall_map. rewrite map_app. apply fapp.
      * clear -hps l2 vtys_leaves hs. apply Forall_map. induction hps as [|p p0 ps ps0' [hc0 _] _ IH]; constructor; [|exact IH].
        apply (lv_trans_subst Γ s 0); [exact (vtys_leaves _ _ _ _ hs)|]. rewrite l2. exact (proj1 (proj2 hc0)).
      * apply Forall_map. exact (vargs_leaves _ _ _ hfs).
    + destruct (vtys_length hs) as [_ l2]. pose proof (h0 := proj1 (proj2 hc)). cbn [trans] in h0 |- *.
      rewrite LazyReflect.lv_prod in h0 |- *. apply Forall_app_inv in h0 as [_ hB0]. apply fapp.
      * exact (vty_leaves _ _ _ _ hA).
      * apply (lv_trans_subst Γ s 1); [exact (vtys_leaves _ _ _ _ hs)|]. rewrite l2. exact hB0.
    + rewrite lv_trans_mkApps. apply fapp; [exact (vatom_leaves _ _ _ ha)|].
      apply Forall_concat, Forall_map. exact (vspine_leaves _ _ _ hsp).
    + pose proof (h0 := proj1 (proj2 hc)). cbn [trans] in h0 |- *. rewrite LazyReflect.lv_mkApps in h0 |- *.
      cbn [concat map] in h0. rewrite ?app_nil_r in h0. apply fapp; [exact h0|].
      apply Forall_concat, Forall_map, Forall_map. exact (vargs_leaves _ _ _ hts).
    + pose proof (h0 := proj1 (proj2 hc)). cbn [trans] in h0 |- *. rewrite LazyReflect.lv_mkApps in h0 |- *.
      cbn [concat map] in h0. rewrite ?app_nil_r in h0. apply fapp; [exact h0|].
      apply Forall_concat, Forall_map, Forall_map. exact (vargs_leaves _ _ _ hts).
    + exact (vty_leaves _ _ _ _ h).
  - destruct h as [g t A hat hc ht|v t A hv|na d A b rho Δ s t0 T hs hc ht|r fp tr Tr tfp Tfp a hr hfp ea
      |p v t T pr u pars sp hv hc|ci pars pr c v brs rho Δ s t0 T tv Tv hs hc ht hv].
    + exact (proj1 (proj2 hc)).
    + exact (vty_leaves _ _ _ _ hv).
    + destruct (vtys_length hs) as [_ l2]. apply (lv_trans_subst Γ s 0); [exact (vtys_leaves _ _ _ _ hs)|].
      rewrite l2. exact (proj1 (proj2 hc)).
    + rewrite lv_trans_mkApps. cbn [map concat]. rewrite ea, app_nil_r. apply fapp;
      [exact (vty_leaves _ _ _ _ hfp)|exact (vty_leaves _ _ _ _ hr)].
    + pose proof (h0 := proj1 (proj2 hc)). cbn [trans] in h0 |- *. rewrite LazyReflect.lv_proj in h0 |- *.
      rewrite Forall_cons_iff in h0 |- *. rewrite Forall_cons_iff in h0 |- *.
      destruct h0 as [h1 [h2 _]]. split; [exact h1|]. split; [exact h2|]. exact (vty_leaves _ _ _ _ hv).
    + destruct (vtys_length hs) as [_ l2].
      assert (hl : Forall (Ld #|Γ|) (lv 0 (trans (subst0 s t0)))).
      { apply (lv_trans_subst Γ s 0); [exact (vtys_leaves _ _ _ _ hs)|]. rewrite l2. exact (proj1 (proj2 hc)). }
      destruct hc as [ec _]. cbn [strip] in ec.
      destruct (tsd_case_shape _ _ _ _ _ _ _ _ (eq_sym ec)) as (ci0 & p0 & c0 & brs0 & ->).
      cbn [subst set_scrut] in hl |- *. cbn [trans] in hl |- *.
      exact (lv_case_scrut _ _ _ _ _ _ _ hl (vty_leaves _ _ _ _ hv)).
  - destruct h as [|v vs a s Δ na sA A hs hv|v vs a s Δ na sA d A hs hv hd].
    + constructor.
    + constructor; [exact (vty_leaves _ _ _ _ hv)|exact (vtys_leaves _ _ _ _ hs)].
    + constructor; [exact (vty_leaves _ _ _ _ hv)|exact (vtys_leaves _ _ _ _ hs)].
  - destruct h as [|v vs a spine hv hs].
    + constructor.
    + constructor; [exact (vty_leaves _ _ _ _ hv)|exact (vspine_leaves _ _ _ hs)].
  - destruct h as [|v vs t ts T hv hs].
    + constructor.
    + constructor; [exact (vty_leaves _ _ _ _ hv)|exact (vargs_leaves _ _ _ hs)].
Qed.

End Tdec.
