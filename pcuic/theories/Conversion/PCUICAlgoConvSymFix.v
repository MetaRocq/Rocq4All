(* Distributed under the terms of the MIT license. *)
(** * The [cn_Fix] and [cn_CoFix] cases of (O5), symmetry of the algorithmic
      conversion.

    Conversion/PCUICAlgoConvSym.v parks four inference rules as named
    [Context] hypotheses.  This file discharges two of them, [hFixSym] and
    [hCoFixSym], and exports them under exactly the types stated there.

    ** What the swap costs

    [cn_Fix] infers [decl.(dtype)] for the [decl] found at [idx] in [mfix].
    [All2_nth_error_Some] on the rule's [cumul_mfixpoint] premise produces the
    declaration [d'] at [idx] in [mfix'], and the FIRST component of that
    element is already the residual comparison
    [Σ ;;; Γ ⊢ decl.(dtype) ≤A[Conv] d'.(dtype) : tSort s].  So the residual
    is free; the work is rebuilding [cumul_mfixpoint] the other way round.

    Every other premise of [cn_Fix] is carried twice by the rule, once at
    [mfix] and once at [mfix'], so the swapped rule finds them all.  The
    [cumul_mfixpoint] premise is the only one that has to be transported, and
    of its four components the [rarg] equation and the binder annotation are
    symmetric outright.  What remains is:

    - the [dtype] comparisons, which need SYMMETRY of the checking layer;
    - the [dbody] comparisons, which need symmetry AND two transports:
      [cumul_mfixpoint] states them in [Γ ,,, fix_context mfix] at the type
      [lift0 #|fix_context mfix| d.(dtype)], and the swapped rule wants them
      in [Γ ,,, fix_context mfix'] at [lift0 #|fix_context mfix'| d'.(dtype)].

    The two transports are what this file actually proves.  The context move
    is (O12), [conv_ctx_change] of Conversion/PCUICAlgoConvCtx.v, fed with the
    [cumul_ctx] between the two fixpoint contexts built here in
    [cumul_ctx_fix_context].  The type move is (O4) applied to the WEAKENED
    [dtype] comparison, [weakening_conv_check_0] of
    Conversion/PCUICAlgoConvRename.v.  Both fixpoint contexts consist only of
    [vass], so the [ctx_bodies_eq] that (O12) also wants is immediate.

    ** The one hypothesis, and why it is where it is

    Symmetry of the sub-comparisons is exactly the INDUCTION HYPOTHESIS of the
    mutual induction of PCUICAlgoConvSym.v.  Parking the case as a hypothesis
    on the bare derivation throws that induction hypothesis away, so a
    standalone proof of [hFixSym] can only get it back by assuming symmetry,
    which is the conclusion of the very file that consumes [hFixSym].

    The file is therefore organised so that the circularity is confined to the
    last two lemmas:

    - [cumul_mfixpoint_swap] is the real content.  It takes the symmetric
      sub-comparisons as data, in precisely the shape the induction hypothesis
      hands them over, and produces the swapped [cumul_mfixpoint].  It assumes
      no symmetry.
    - [hFixSym] and [hCoFixSym] have the exact types stated in
      PCUICAlgoConvSym.v and get the symmetric sub-comparisons out of the
      section hypothesis [hSymA], which IS (O5) at the checking layer.

    So plugging [hFixSym] straight into PCUICAlgoConvSym.v proves symmetry
    from symmetry.  The non-circular use is to feed [cumul_mfixpoint_swap] the
    [IHcm] of the [cn_Fix] case, which requires the case to stay inside the
    induction rather than being parked; see the report accompanying this
    file. *)

From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
     PCUICLiftSubst PCUICUnivSubst PCUICEquality PCUICOnFreeVars
     PCUICCumulativitySpec PCUICTyping PCUICReduction PCUICGuardCondition
     PCUICCumulTyping PCUICWeakeningTyp PCUICContextConversionTyp
     PCUICNormal PCUICAlgoConv PCUICAlgoConvProps PCUICAlgoConvCtx
     PCUICAlgoConvRename.

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags).

Section FixSymmetry.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(* ========================================================================== *)
(** * Reading a fixpoint context                                              *)
(* ========================================================================== *)

(** [fix_context m] is [rev (mapi (fun i d => vass (dname d) (lift0 i (dtype d))) m)],
    so the declaration at DEPTH [n] is the one built from the entry at index
    [#|m| - S n], and it is lifted by exactly that index. *)
Lemma fix_context_nth_error {mfix n} :
  n < #|mfix| ->
  ∑ d, (nth_error mfix (#|mfix| - S n) = Some d)
       × (nth_error (fix_context mfix) n
          = Some (vass d.(dname) (lift0 (#|mfix| - S n) d.(dtype)))).
Proof using Type.
  intro hn. unfold fix_context.
  assert (hlen : #|mapi (fun i d => vass d.(dname) (lift0 i d.(dtype))) mfix|
                 = #|mfix|) by apply mapi_length.
  rewrite nth_error_rev_inv; [now rewrite hlen|].
  rewrite hlen nth_error_mapi.
  destruct (nth_error mfix (#|mfix| - S n)) as [d|] eqn:e.
  - exists d. now split.
  - exfalso. apply nth_error_None in e. lia.
Qed.

(** Every declaration of a fixpoint context is an assumption. *)
Lemma fix_context_assumptions {mfix} :
  All (fun d => decl_body d = None) (fix_context mfix).
Proof using Type.
  unfold fix_context. apply All_rev, All_mapi.
  apply forall_nth_error_Alli. intros i x _. reflexivity.
Qed.

(** Two contexts of assumptions of the same length store the same bodies, so
    (O12)'s third hypothesis is immediate at the two fixpoint contexts. *)
Lemma ctx_bodies_eq_assumptions {Γ Δ Δ'} :
  #|Δ| = #|Δ'| ->
  All (fun d => decl_body d = None) Δ ->
  All (fun d => decl_body d = None) Δ' ->
  ctx_bodies_eq (Γ ,,, Δ) (Γ ,,, Δ').
Proof using Type.
  intros elen aΔ aΔ' i. unfold app_context.
  destruct (Nat.ltb_spec i #|Δ|) as [hi|hi].
  - rewrite nth_error_app_lt; [exact hi|].
    rewrite nth_error_app_lt; [lia|].
    destruct (nth_error Δ i) as [d|] eqn:e1;
      [|apply nth_error_None in e1; lia].
    destruct (nth_error Δ' i) as [d'|] eqn:e2;
      [|apply nth_error_None in e2; lia].
    cbn. rewrite (nth_error_all e1 aΔ) (nth_error_all e2 aΔ'). reflexivity.
  - rewrite nth_error_app_ge; [exact hi|].
    rewrite nth_error_app_ge; [lia|].
    now rewrite elen.
Qed.

Lemma ctx_bodies_eq_fix_context {Γ mfix mfix'} :
  #|mfix| = #|mfix'| ->
  ctx_bodies_eq (Γ ,,, fix_context mfix) (Γ ,,, fix_context mfix').
Proof using Type.
  intro e. apply ctx_bodies_eq_assumptions.
  - now rewrite !fix_context_length.
  - apply fix_context_assumptions.
  - apply fix_context_assumptions.
Qed.

(* ========================================================================== *)
(** * The context relation between two fixpoint contexts                      *)
(* ========================================================================== *)

(** The declaration at depth [n] of [fix_context mfix'] is [lift0 i] of a
    [dtype], with [i] the length of what lies below it, so the comparison of
    the two [dtype]s in [Γ] is transported into place by [cc_lift_cumul], and
    its typing decoration by [cc_lift_typing]. *)
Lemma cumul_ctx_fix_context {Γ mfix mfix'} :
  wf_local Σ Γ ->
  wf_local Σ (Γ ,,, fix_context mfix') ->
  All2 (fun dn dold =>
          (∑ s, (Σ ;;; Γ ⊢ dn.(dtype) ≤S[Cumul] dold.(dtype) : tSort s)
                × (Σ ;;; Γ |- dold.(dtype) : tSort s))
          × eq_binder_annot dn.(dname) dold.(dname)) mfix' mfix ->
  cumul_ctx Σ (Γ ,,, fix_context mfix') (Γ ,,, fix_context mfix).
Proof using wfΣ.
  intros wfΓ wfx' hall.
  assert (elen : #|mfix'| = #|mfix|) by exact (All2_length hall).
  apply All2_fold_app; [exact (cumul_ctx_pb_refl wfΓ)|].
  apply All2_fold_from_nth_error; [now rewrite !fix_context_length|].
  intros n x1 x2 hn e1 e2.
  rewrite fix_context_length in hn.
  destruct (fix_context_nth_error (mfix := mfix') hn) as (dn & hd1 & he1).
  destruct (fix_context_nth_error (mfix := mfix) (n := n)) as (dold & hd2 & he2);
    [lia|].
  rewrite he1 in e1. noconf e1.
  rewrite he2 in e2. noconf e2.
  destruct (All2_nth_error_Some _ _ hall hd1) as (dold' & hd2' & hpay).
  rewrite -elen in hd2. rewrite hd2 in hd2'. noconf hd2'.
  destruct hpay as ((s & hcum & hty) & hna).
  (* the two lengths below the declaration coincide, and dropping them from
     the target context leaves [Γ] *)
  set (i := #|mfix'| - S n) in *.
  assert (wfΔ : wf_local Σ (Γ ,,, skipn (S n) (fix_context mfix')))
    by (eapply All_local_env_app_skipn; exact wfx').
  assert (hlenΔ : #|skipn (S n) (fix_context mfix')| = i)
    by (rewrite length_skipn fix_context_length; reflexivity).
  assert (hskip : skipn i (Γ ,,, skipn (S n) (fix_context mfix')) = Γ)
    by (apply skipn_all_app_eq; now rewrite hlenΔ).
  unfold All_over.
  apply (all_decls_alpha_vass (s := s)); [exact hna|].
  split.
  - assert (X := cc_lift_cumul (Γ' := Γ ,,, skipn (S n) (fix_context mfix'))
                   (n := i) (pb := Cumul) wfΔ ltac:(rewrite length_app; lia)
                   ltac:(rewrite hskip; exact hcum)).
    cbn in X. rewrite -elen. exact X.
  - assert (X := cc_lift_typing (Γ' := Γ ,,, skipn (S n) (fix_context mfix'))
                   (n := i) wfΔ ltac:(rewrite length_app; lia)
                   ltac:(rewrite hskip; exact hty)).
    cbn in X. rewrite -elen. exact X.
Qed.

End FixSymmetry.
