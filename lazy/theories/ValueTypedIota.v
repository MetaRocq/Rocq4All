(* Distributed under the terms of the MIT license. *)
(** * ValueTypedIota.v — the ι branch's environment and [iota_red] (review finding F2, W-PLAN P8)

    The machine runs a branch with let binders through [Ebind_ctx] ([ILKTree.kev_case_tail]): the
    branch body [b] is evaluated under [bs ++ env], where [bs] is built innermost declaration
    first — an assumption takes the next field of [rev fields], a let binder becomes a thunk of
    its body [bd] under [s ++ rev parv] ([s] the slots built so far, [parv] the parameters'
    thunks).  On terms this is [ILRed.ictx_subst], i.e. PCUIC's [context_subst]: the slots are
    INTERLEAVED in the context's order, they are not [args ++ letvals].  The identity the ι row
    needs is therefore

      [subst0 S b = subst0 (rev fields) (expand_lets Δ b)]   when [context_subst Δ fields S],

    which is upstream's [context_subst_subst_expand_lets] (k = 0).  Here:

    - [bctx_subst]: [ILRed.ictx_subst] on PCUIC terms (raw branch context, parameters substituted
      in each let body); [bctx_subst_context_subst]: it is the [context_subst] of the instantiated
      context [subst_context (rev pars) 0 Δ]; [iota_branch_subst], [iota_branch_env] (with the
      case's own environment [σ] below the slots) and [iota_red_bctx_subst] (= [iota_red]);
    - the conversion form, compatible with [csub]: [let_exact Δ s] replaces each let slot of [s]
      by the exact instance of its body; [csub_let_exact]: [csub Γ s s' Δ] gives
      [csub Γ (let_exact Δ s) s' Δ]; [iota_csub_conv]: for [Γ ,,, Δ ⊢ b : T], the machine's
      instance [subst0 s' b] is convertible to [subst0 (rev (ass_args Δ s)) (expand_lets Δ b)],
      the [iota_red] shape, [ass_args Δ s] being the assumption slots (outermost first);
      [iota_csub_typing]: that reduct is typed. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICLiftSubst
  PCUICCases PCUICContextSubst PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.Lazy Require Import LazyGuard ValueTypedSubst.
From Equations.Prop Require Import DepElim.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** ** The syntactic identity *)

(** [ILRed.ictx_subst] on PCUIC terms: [Δ] the raw branch context (its let bodies see the earlier
    declarations, then the parameters), [rf] the fields innermost first. *)
Fixpoint bctx_subst (pars : list term) (Δ : context) (rf : list term) : list term :=
  match Δ with
  | [] => []
  | d :: Δ' =>
    match decl_body d with
    | Some bd => let s := bctx_subst pars Δ' rf in subst0 (s ++ List.rev pars) bd :: s
    | None => match rf with
              | a :: rf' => a :: bctx_subst pars Δ' rf'
              | [] => []
              end
    end
  end.

(** A let slot's term: the machine's thunk environment [s ++ rev parv] against the instantiated
    context's body. *)
Lemma let_slot_inst s pars bd : subst0 (s ++ List.rev pars) bd = subst0 s (subst (List.rev pars) #|s| bd).
Proof. rewrite subst_app_simpl. now rewrite ?Nat.add_0_r. Qed.

Lemma bctx_subst_context_subst pars Δ rf :
  context_assumptions Δ = #|rf| ->
  context_subst (subst_context (List.rev pars) 0 Δ) (List.rev rf) (bctx_subst pars Δ rf).
Proof.
  induction Δ as [|[na [bd|] A sA] Δ IH] in rf |- *; intros hl; rewrite ?subst_context_snoc.
  - destruct rf; [constructor|discriminate].
  - cbn in hl |- *. specialize (IH rf hl).
    pose proof (e := context_subst_length IH). rewrite subst_context_length in e.
    rewrite let_slot_inst, <- e, Nat.add_0_r. now constructor.
  - destruct rf as [|a rf]; [discriminate|]. cbn in hl |- *. injection hl as hl.
    now constructor; apply IH.
Qed.

Lemma bctx_subst_length pars Δ rf : context_assumptions Δ = #|rf| -> #|bctx_subst pars Δ rf| = #|Δ|.
Proof.
  intro h. rewrite <- (context_subst_length (bctx_subst_context_subst pars Δ rf h)).
  now rewrite subst_context_length.
Qed.

(** The machine's branch instance IS [iota_red]'s, slots exact. *)
Theorem iota_branch_subst pars Δ rf b :
  context_assumptions Δ = #|rf| ->
  subst0 (bctx_subst pars Δ rf) b = subst0 rf (expand_lets (subst_context (List.rev pars) 0 Δ) b).
Proof.
  intro h. rewrite (context_subst_subst_expand_lets _ _ _ b 0 (bctx_subst_context_subst pars Δ rf h)).
  now rewrite List.rev_involutive.
Qed.

(** With the case's environment [σ] below the slots ([Eeval G b (bs ++ env)]): the branch body of
    the case node's instance is [subst σ #|Δ| b]. *)
Corollary iota_branch_env pars Δ rf σ b :
  context_assumptions Δ = #|rf| ->
  subst0 (bctx_subst pars Δ rf ++ σ) b
  = subst0 rf (expand_lets (subst_context (List.rev pars) 0 Δ) (subst σ #|Δ| b)).
Proof.
  intro h. rewrite subst_app_simpl, ?Nat.add_0_r, (bctx_subst_length pars Δ rf h).
  now apply iota_branch_subst.
Qed.

Corollary iota_red_bctx_subst npar p args br :
  context_assumptions (bcontext br) = #|skipn npar args| ->
  iota_red npar p args br
  = subst0 (bctx_subst (pparams p) (subst_instance (puinst p) (bcontext br)) (List.rev (skipn npar args))) (bbody br).
Proof.
  intro h. unfold iota_red, inst_case_branch_context, inst_case_context.
  rewrite iota_branch_subst; [|now rewrite context_assumptions_subst_instance, List.length_rev].
  reflexivity.
Qed.

(** ** Let slots exact, assumption slots as given *)

Fixpoint let_exact (Δ : context) (s : list term) : list term :=
  match Δ, s with
  | d :: Δ', a :: s' =>
    match decl_body d with
    | Some bd => subst0 (let_exact Δ' s') bd :: let_exact Δ' s'
    | None => a :: let_exact Δ' s'
    end
  | _, _ => []
  end.

(** The assumption slots, outermost first ([context_subst]'s instance). *)
Fixpoint ass_args (Δ : context) (s : list term) : list term :=
  match Δ, s with
  | d :: Δ', a :: s' =>
    match decl_body d with
    | Some _ => ass_args Δ' s'
    | None => ass_args Δ' s' ++ [a]
    end
  | _, _ => []
  end.

Lemma let_exact_context_subst Δ s : #|s| = #|Δ| -> context_subst Δ (ass_args Δ s) (let_exact Δ s).
Proof.
  induction Δ as [|[na [bd|] A sA] Δ IH] in s |- *; destruct s as [|a s]; intros h; try discriminate.
  - constructor.
  - cbn. constructor. apply IH. cbn in h; lia.
  - cbn. constructor. apply IH. cbn in h; lia.
Qed.

(** The machine's slots, read back: [bctx_subst]'s assumption slots are the fields. *)
Lemma ass_args_bctx_subst pars Δ rf :
  context_assumptions Δ = #|rf| -> ass_args Δ (bctx_subst pars Δ rf) = List.rev rf.
Proof.
  induction Δ as [|[na [bd|] A sA] Δ IH] in rf |- *; intros h.
  - destruct rf; [reflexivity|discriminate].
  - cbn in h |- *. now apply IH.
  - destruct rf as [|a rf]; [discriminate|]. cbn in h |- *. injection h as h. now rewrite IH.
Qed.

Section IotaConv.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ).

Local Abbreviation conv Γ t u A := (cumulSpec0 typing Σ Γ Conv t u A).

Lemma wf_local_tl {Γ d} : wf_local Σ (Γ ,, d) -> wf_local Σ Γ.
Proof. intro h. depelim h; assumption. Qed.

(** Two conversions in a row, the second retyped at the first's type. *)
Lemma conv_then {Γ t u w A B} : conv Γ t u A -> conv Γ u w B -> conv Γ t w A.
Proof. intros c c'. exact (conv_trans wfΣ c (conv_at wfΣ c' (conv_r wfΣ c))). Qed.

Theorem csub_let_exact {Γ s s' Δ} :
  wf_local Σ (Γ ,,, Δ) -> csub (Σ := Σ) Γ s s' Δ -> csub (Σ := Σ) Γ (let_exact Δ s) s' Δ.
Proof.
  intros wf h. induction h as [|s s' Δ na sA A a a' h IH ca|s s' Δ na sA d A a a' h IH cd ca].
  - constructor.
  - cbn. specialize (IH (wf_local_tl wf)).
    pose proof (hA := unlift_TypUniv (wf_local_vass_inv wf)).
    pose proof (c1 := csub_conv wfΣ hInj IH _ _ hA). pose proof (c2 := csub_conv wfΣ hInj h _ _ hA).
    cbn [subst] in c1, c2.
    pose proof (cA := conv_then c2 (conv_sym c1)).
    pose proof (ha := type_Cumul Σ Γ a _ _ sA (conv_l wfΣ ca) (conv_r wfΣ cA) cA).
    constructor; [exact IH|exact (conv_at wfΣ ca ha)].
  - cbn. specialize (IH (wf_local_tl wf)).
    pose proof (hd := unlift_TermTyp (wf_local_vdef_inv wf)).
    pose proof (e1 := csub_conv wfΣ hInj IH _ _ hd). pose proof (e2 := csub_conv wfΣ hInj h _ _ hd).
    constructor; [exact IH|exact (conv_refl (conv_l wfΣ e1))|].
    exact (conv_then (conv_then (conv_then e1 (conv_sym e2)) cd) ca).
Qed.

(** The ι row's conversion: the machine's branch instance against [iota_red]'s shape. *)
Theorem iota_csub_conv {Γ s s' Δ b T} :
  csub (Σ := Σ) Γ s s' Δ -> typing Σ (Γ ,,, Δ) b T ->
  conv Γ (subst0 s' b) (subst0 (List.rev (ass_args Δ s)) (expand_lets Δ b)) (subst0 s T).
Proof.
  intros h hb.
  pose proof (hE := csub_let_exact (typing_wf_local hb) h).
  pose proof (c := csub_conv wfΣ hInj hE b T hb).
  rewrite (context_subst_subst_expand_lets _ _ _ b 0 (let_exact_context_subst Δ s (fst (csub_length h)))) in c.
  exact (conv_at wfΣ (conv_sym c) (csub_typing_r wfΣ hInj h hb)).
Qed.

(** The typed version: the [iota_red]-shaped reduct is typed at the instance of the branch type. *)
Corollary iota_csub_typing {Γ s s' Δ b T} :
  csub (Σ := Σ) Γ s s' Δ -> typing Σ (Γ ,,, Δ) b T ->
  typing Σ Γ (subst0 (List.rev (ass_args Δ s)) (expand_lets Δ b)) (subst0 s T).
Proof. intros h hb. exact (conv_r wfΣ (iota_csub_conv h hb)). Qed.

End IotaConv.
