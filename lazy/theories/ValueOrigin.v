(* Distributed under the terms of the MIT license. *)
(** * ValueOrigin.v — VL1 ([whnf_origin]) at depth, on level atoms (WP-V2)

    The value-level engine's [whnf] ([ValueSpec.VALUE_ENGINE.whnf]) is the
    machine's forcing of a value, at one of two flag sets of one program:
    δ on ([lp_F P]) or δ off ([nodelta (lp_F P)]).  VL1 asks for the
    ORIGIN of its answer: the decode of the result is a typed term
    convertible to the input's meaning and weak-head normal ([whnf_s]),
    resp. weak-head normal modulo δ at δ off.

    This file:

    - Part 1, [ired_mono_flags]: the IL calculus is monotone in the flags
      (by induction on [cred]/[ihead]), for the δ-off variant.
    - Part 2, [force_origin]: the verified lazy-port chain of
      [LazyEngineImpl.reduce_origin_proof] (L1) generalised from "the run
      of the goal's code" to "the forcing of ANY well-formed value whose
      decoding is the code of a typed term", over ANY tables and context
      satisfying WP-D2's [front_ok].  Every link is reused verbatim:
      [ILLazySound.force_val_sound] (A2), [trbw_sound] (D3),
      [LazyReflect.ired_trans] (D1), [reds_origin] (C3),
      [il_to_tterm_strip_trans] (D3), [trbw_whnf_t] with D4's obligations
      ([LazyEngineFrag.obl_*], [LazyEngineTyped.typed_*]),
      [whnf_s_origin] (C3).
    - Part 3, the tables-at-depth device [tb_at]: a context [Γ ,,, Δ] of
      depth [d] whose hypotheses are LEVEL atoms is presented to D1/D3/C3
      as an ordinary tables record whose [tb_atom (AHyp j)] is the atom of
      level [d - 1 - j]; the binders of [Δ] are atoms without a body.  The
      decode at depth [d] is [il_to_tterm (tb_at … d) 0 ∘ trbw], so the
      level clause of the plan's [il_to_tterm'] IS D3's [AHyp] clause,
      read through [tb_at].
    - Part 4, the value engine's [whnf] (the plan's §2.2 definition,
      isolated in [vwhnf] so that V1's [ValueEngine.whnf] re-targets it by
      [reflexivity]) and VL1 for it ([vwhnf_origin]), for values whose
      decoding is canonical (Part 5 of the packet: the spec gap).

    See [lazy/gates/WP-V2.md] for the statements, the spec gaps found, and
    the remainder. *)

From Stdlib Require Import List Arith Lia Relations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICConversionChain PCUICAnnotatedTypingUnique PCUICAnnotatedCumulTyping PCUICClosedTyp PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalInjectivity.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require IL ILRed ILMachine ILDecode ILLazyMachine ILLazyDecode ILLazyInv ILLazySound.
From MetaRocq.Lazy Require EngineSpec LazyEngine LazyFrontRaw LazyFrontWf LazyEngineImpl OriginSyntactic OriginReady.
From MetaRocq.SafeChecker Require TemplateConversionFoundations.
From MetaRocq.PCUIC Require PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCaseComplete.
From MetaRocq.PCUIC Require PCUICLiftSubst.
From IL2 Require Thunk.
From IL2 Require Import GIdx.
From MetaRocq.Lazy Require Import TemplateRed Normalization.
From MetaRocq.Lazy Require LazyFront LazyReflect LazyReadback LazyReadbackFacts LazyReadbackTrans LazyReadbackWhnf
  LazyFrontOk LazyEngineFrag LazyEngineTyped LazyEngineProofs LazyFrontEnv LazyFrontFacts ValueDepth.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** ** Part 1 — the calculus is monotone in the flags *)

Section FlagsMono.
Import IL ILRed.

(** [F'] has every rule [F] has. *)
Definition flags_le (F F' : flags) : Prop :=
  (f_beta F = true -> f_beta F' = true) /\ (f_zeta F = true -> f_zeta F' = true) /\
  (f_iota F = true -> f_iota F' = true) /\ (f_fix F = true -> f_fix F' = true) /\
  (forall g, f_delta F g = true -> f_delta F' g = true) /\
  (forall p, f_proj F p = true -> f_proj F' p = true).

Variables (rd : readings) (glob : gidx -> il).

Lemma ihead_mono_flags F F' : flags_le F F' -> forall t u, ihead rd glob F t u -> ihead rd glob F' t u.
Proof.
  intros (Hb & Hz & Hi & Hf & Hd & Hp) t u H. destruct H.
  - apply ih_beta; auto.
  - apply ih_zeta; auto.
  - eapply ih_iota; eauto.
  - eapply ih_proj; eauto.
  - eapply ih_fix; eauto.
  - apply ih_delta; auto.
Qed.

Lemma cred_mono_flags F F' : flags_le F F' -> forall t u, cred rd glob F t u -> cred rd glob F' t u.
Proof.
  intros Hle t u H. induction H; try (econstructor; eassumption).
  apply cr_head; [|assumption]. eapply ihead_mono_flags; eassumption.
Qed.

Theorem ired_mono_flags F F' : flags_le F F' -> forall t u, ired rd glob F t u -> ired rd glob F' t u.
Proof.
  intros Hle t u H. induction H as [x y Hs|x|x y z _ IH1 _ IH2].
  - apply rt_step. eapply cred_mono_flags; eassumption.
  - apply rt_refl.
  - eapply rt_trans; eassumption.
Qed.

(** The two flag sets of one program: δ off is below δ on. *)
Definition nodelta (F : flags) : flags :=
  mkflags (f_beta F) (f_zeta F) (f_iota F) (f_fix F) (fun _ => false) (f_proj F).

Lemma flags_le_refl F : flags_le F F.
Proof. unfold flags_le. repeat split; auto. Qed.

Lemma nodelta_le F : flags_le (nodelta F) F.
Proof. unfold flags_le, nodelta; cbn. repeat split; auto; discriminate. Qed.

Corollary ired_nodelta F t u : ired rd glob (nodelta F) t u -> ired rd glob F t u.
Proof. apply ired_mono_flags, nodelta_le. Qed.

End FlagsMono.

(** ** Part 1b — the invariant across flag parameters (WP-V6a, G-mix)

    [ILLazyInv.twf F dA Ft]: no clause reads [f_delta F] (the machine
    reads δ only in [tlink_slot]); the non-δ rules of [F] are those of
    [nodelta F] by computation.  So the invariant moves along an equal
    [nodelta], fewer allowed-blocked atoms and bigger thunk flags. *)

Section TwfFlags.
Import IL ILRed ILMachine ILLazyMachine ILLazyDecode ILLazyInv.
Variables (mr : mreadings) (glob : gidx -> il).
Variables (F1 F2 : flags) (dA1 dA2 : gidx -> bool) (Ft1 Ft2 : flags).
Hypothesis Hnd : nodelta F1 = nodelta F2.
Hypothesis HdA : forall g, dA1 g = false -> dA2 g = false.
Hypothesis HFt_d : forall g, f_delta Ft1 g = true -> f_delta Ft2 g = true.
Hypothesis HFt_r : forall t u, ired (mr_rd mr) glob Ft1 t u -> ired (mr_rd mr) glob Ft2 t u.

Lemma nd_pap : forall f args skip, pap_ok F1 f args skip -> pap_ok F2 f args skip.
Proof.
  intros f args skip. change (pap_ok (nodelta F1) f args skip -> pap_ok (nodelta F2) f args skip).
  rewrite Hnd. exact id.
Qed.
Lemma nd_beta : f_beta F1 = f_beta F2.
Proof. change (f_beta (nodelta F1) = f_beta (nodelta F2)). rewrite Hnd. reflexivity. Qed.
Lemma nd_zeta : f_zeta F1 = f_zeta F2.
Proof. change (f_zeta (nodelta F1) = f_zeta (nodelta F2)). rewrite Hnd. reflexivity. Qed.
Lemma nd_fix : f_fix F1 = f_fix F2.
Proof. change (f_fix (nodelta F1) = f_fix (nodelta F2)). rewrite Hnd. reflexivity. Qed.
Lemma nd_iota : forall ci brs v, iota_br F1 mr ci brs v = iota_br F2 mr ci brs v.
Proof.
  intros. change (iota_br (nodelta F1) mr ci brs v = iota_br (nodelta F2) mr ci brs v). rewrite Hnd. reflexivity.
Qed.
Lemma nd_proj : forall p v, proj_fires F1 mr p v = proj_fires F2 mr p v.
Proof.
  intros. change (proj_fires (nodelta F1) mr p v = proj_fires (nodelta F2) mr p v). rewrite Hnd. reflexivity.
Qed.

Fixpoint twf_flags (v : tvalue) (H : twf F1 dA1 Ft1 mr glob v) {struct H} : twf F2 dA2 Ft2 mr glob v
with twf_atom_flags (a : tatom) (H : twf_atom F1 dA1 Ft1 mr glob a) {struct H} : twf_atom F2 dA2 Ft2 mr glob a.
Proof.
  - destruct H as [t rho Hrho Hc Hf Hl|f args skip Hf Hargs Hp|mfix rho i Hrho Hc Hf|og p e th He Hog Hth
                  |r np bt prho fs Hp Hfs H1 H2 H3 H4 H5|na vA t rho HA HB|a args Ha Hargs].
    + constructor; [|exact Hc|exact Hf|exact Hl].
      exact ((fix go l (Hl : Forall (twf F1 dA1 Ft1 mr glob) l) : Forall (twf F2 dA2 Ft2 mr glob) l :=
          match Hl with Forall_nil => Forall_nil _ | Forall_cons x l Hx Hl' => Forall_cons _ (twf_flags x Hx) (go l Hl') end) rho Hrho).
    + constructor; [exact (twf_flags f Hf)| |exact (nd_pap f args skip Hp)].
      exact ((fix go l (Hl : Forall (twf F1 dA1 Ft1 mr glob) l) : Forall (twf F2 dA2 Ft2 mr glob) l :=
          match Hl with Forall_nil => Forall_nil _ | Forall_cons x l Hx Hl' => Forall_cons _ (twf_flags x Hx) (go l Hl') end) args Hargs).
    + constructor; [|exact Hc|exact Hf].
      exact ((fix go l (Hl : Forall (twf F1 dA1 Ft1 mr glob) l) : Forall (twf F2 dA2 Ft2 mr glob) l :=
          match Hl with Forall_nil => Forall_nil _ | Forall_cons x l Hx Hl' => Forall_cons _ (twf_flags x Hx) (go l Hl') end) rho Hrho).
    + apply tw_thunk.
      * exact ((fix go l (Hl : Forall (twf F1 dA1 Ft1 mr glob) l) : Forall (twf F2 dA2 Ft2 mr glob) l :=
          match Hl with Forall_nil => Forall_nil _ | Forall_cons x l Hx Hl' => Forall_cons _ (twf_flags x Hx) (go l Hl') end) e He).
      * destruct og as [g|]; [exact (HFt_d g Hog)|exact Hog].
      * destruct Hth as [Hb|(Hw & Hnt & Hd)]; [left; exact Hb|right].
        split; [exact (twf_flags _ Hw)|]. split; [exact Hnt|].
        intros T HT. destruct (Hd T HT) as (u & Hu & Hr). exists u. split; [exact Hu|exact (HFt_r _ _ Hr)].
    + constructor; [| |exact H1|exact H2|exact H3|exact H4|exact H5].
      * exact ((fix go l (Hl : Forall (twf F1 dA1 Ft1 mr glob) l) : Forall (twf F2 dA2 Ft2 mr glob) l :=
          match Hl with Forall_nil => Forall_nil _ | Forall_cons x l Hx Hl' => Forall_cons _ (twf_flags x Hx) (go l Hl') end) prho Hp).
      * exact ((fix go l (Hl : Forall (twf F1 dA1 Ft1 mr glob) l) : Forall (twf F2 dA2 Ft2 mr glob) l :=
          match Hl with Forall_nil => Forall_nil _ | Forall_cons x l Hx Hl' => Forall_cons _ (twf_flags x Hx) (go l Hl') end) fs Hfs).
    + constructor; [exact (twf_flags _ HA)|exact (twf_flags _ HB)].
    + constructor; [exact (twf_atom_flags a Ha)|].
      exact ((fix go l (Hl : Forall (twf F1 dA1 Ft1 mr glob) l) : Forall (twf F2 dA2 Ft2 mr glob) l :=
          match Hl with Forall_nil => Forall_nil _ | Forall_cons x l Hx Hl' => Forall_cons _ (twf_flags x Hx) (go l Hl') end) args Hargs).
  - destruct H as [g Hg|r|t rho Hb Hc|na d A b rho Hz Hrho Hc Hf|r mfix rho i args d Hr Hfx Hargs Ed Hlen Hrel
                  |p v Hv Hnt Hpf|ci pars pr v brs rho Hv Hnt Hio Hrho Hcl Hfo|na vA vB Hp].
    + constructor. exact (HdA g Hg).
    + constructor.
    + constructor; [rewrite <- nd_beta; exact Hb|exact (twf_flags _ Hc)].
    + constructor; [rewrite <- nd_zeta; exact Hz| |exact Hc|exact Hf].
      exact ((fix go l (Hl : Forall (twf F1 dA1 Ft1 mr glob) l) : Forall (twf F2 dA2 Ft2 mr glob) l :=
          match Hl with Forall_nil => Forall_nil _ | Forall_cons x l Hx Hl' => Forall_cons _ (twf_flags x Hx) (go l Hl') end) rho Hrho).
    + econstructor; [exact (twf_flags _ Hr)|exact (twf_flags _ Hfx)| |exact Ed|exact Hlen|].
      * exact ((fix go l (Hl : Forall (twf F1 dA1 Ft1 mr glob) l) : Forall (twf F2 dA2 Ft2 mr glob) l :=
          match Hl with Forall_nil => Forall_nil _ | Forall_cons x l Hx Hl' => Forall_cons _ (twf_flags x Hx) (go l Hl') end) args Hargs).
      * rewrite <- nd_fix. exact Hrel.
    + constructor; [exact (twf_flags _ Hv)|exact Hnt|]. rewrite <- nd_proj. exact Hpf.
    + constructor; [exact (twf_flags _ Hv)|exact Hnt|rewrite <- nd_iota; exact Hio| |exact Hcl|exact Hfo].
      exact ((fix go l (Hl : Forall (twf F1 dA1 Ft1 mr glob) l) : Forall (twf F2 dA2 Ft2 mr glob) l :=
          match Hl with Forall_nil => Forall_nil _ | Forall_cons x l Hx Hl' => Forall_cons _ (twf_flags x Hx) (go l Hl') end) rho Hrho).
    + constructor. exact (twf_flags _ Hp).
Qed.

Lemma twfs_flags : forall l, Forall (twf F1 dA1 Ft1 mr glob) l -> Forall (twf F2 dA2 Ft2 mr glob) l.
Proof. intros l H. induction H; constructor; [exact (twf_flags _ H)|exact IHForall]. Qed.

Lemma gtab_ok_flags : forall G, gtab_ok F1 dA1 Ft1 mr glob G -> gtab_ok F2 dA2 Ft2 mr glob G.
Proof. intros G HG g v E. destruct (HG g v E) as [Hw Hd]. split; [exact (twf_flags v Hw)|exact Hd]. Qed.

End TwfFlags.

Lemma nodelta_idem F : nodelta (nodelta F) = nodelta F.
Proof. reflexivity. Qed.

(** The three uses: [F] and [nodelta F] are interchangeable as machine
    flags ([twf_delta_irrel]); a value of the evaluator's own invariant
    at [F' ≤ F] (δ only) is one with any atom blocked and thunks at [F]
    ([twf_lift]). *)
Corollary twf_delta_irrel mr glob F dA Ft v :
  ILLazyInv.twf (nodelta F) dA Ft mr glob v <-> ILLazyInv.twf F dA Ft mr glob v.
Proof. split; apply twf_flags; first [reflexivity | exact (fun g h => h) | exact (fun t u h => h)]. Qed.

(** ** Part 2 — the origin of a forced value (the L1 chain, generalised)

    [reduce_origin_proof] runs the goal's code [lp_code P] and reads the
    answer back.  Here the input is any well-formed value [v] ([twf])
    whose decoding ([tdec], the evaluator's semantics, which reads the
    thunks' ghosts) is the code of a typed term [s]; the tables, the
    readings and the context are any for which WP-D2's [front_ok] holds
    and [s]'s leaves are in the program's leaf predicate.  That is the
    shape every value of the value engine has once the tables are read at
    the right depth (Part 3). *)

Section Core.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  {decls : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(declarations) = Some decls).

Local Abbreviation lvl := (LazyFront.front_level decls).

Lemma pfrag_of' {Γ t A} : typing Σ Γ t A -> LazyFrontOk.pfrag decls (trans t) = true.
Proof. intros h. exact (LazyEngineTyped.pfrag_trans wfΣ Γ t A h decls translated). Qed.

Variables (Γ : context) (tb : LazyFront.tables) (rd : ILRed.readings) (glob : GIdx.gidx -> IL.il) (F : ILRed.flags)
  (body : GIdx.gidx -> option Ast.term) (L : LazyFront.leaf -> Prop) (mr : ILMachine.mreadings).
Hypothesis FO : LazyFrontOk.front_ok decls (trans_local Γ) lvl tb rd glob F body L.
Hypothesis Emr : ILMachine.mr_rd mr = rd.

(** The code of a source term at the tables (the strict translation:
    [strip] erases the laziness markers, [LazyReflect.strip_tr]). *)
Definition canon (t : Ast.term) : IL.il := LazyFront.trans_at decls tb lvl LazyFront.strict_policy 0 t.

Lemma canon_strip π t : IL.strip (LazyFront.trans_at decls tb lvl π 0 t) = canon t.
Proof. apply LazyReflect.strip_tr. Qed.

(** The readback of a canonical code is its source (D3). *)
Lemma canon_back {Γ' w B} : typing Σ Γ' w B -> Forall L (LazyFront.leaves_at lvl decls 0 (trans w)) ->
  LazyReadback.il_to_tterm tb 0 (canon (trans w)) = trans w.
Proof.
  intros hw HL. unfold canon. rewrite <- (canon_strip LazyFront.strict_policy).
  apply LazyReadbackTrans.il_to_tterm_strip_trans; [exact (LazyFrontOk.pfrag_tfront_clean _ _ (pfrag_of' hw))|].
  apply (LazyFrontOk.front_ok_LIs _ _ _ _ _ _ _ _ _ FO). intros l Hl. eapply Forall_forall; eauto.
Qed.

(** Many IL steps from a canonical code reflect into [red1t] steps from
    its source, which keep the type (D1 + C3). *)
Lemma canon_ired {s A U} : typing Σ Γ s A -> Forall L (LazyFront.leaves_at lvl decls 0 (trans s)) ->
  ILRed.ired rd glob F (canon (trans s)) U ->
  ∥ ∑ w, (U = canon (trans w)) × cumulSpec0 typing Σ Γ Conv s w A × typing Σ Γ w A ×
      (Forall L (LazyFront.leaves_at lvl decls 0 (trans w))) ∥.
Proof.
  intros hs HL HR. pose proof (LazyFrontOk.front_ok_hyps _ _ _ _ _ _ _ _ _ FO) as FH.
  unfold canon in HR. rewrite <- (canon_strip LazyFront.strict_policy) in HR.
  destruct (LazyReflect.ired_trans decls (trans_local Γ) lvl _ _ _ _ _ FH LazyFront.strict_policy (trans s) U
    (LazyFrontOk.pfrag_rfrag _ _ (pfrag_of' hs)) HL HR) as (t' & Hred & -> & _ & HL').
  destruct (LazyEngineTyped.reds_origin wfΣ hInj translated hs Hred) as [[w [ew [cw hw]]]]. subst t'.
  constructor. exists w. rewrite canon_strip. split; [reflexivity|]. split; [exact cw|]. split; [exact hw|exact HL'].
Qed.

(** The normality half: the readback of a forced well-formed value whose
    readback is a canonical code is [whnf_s] at its source (D3 + D4's
    obligations + C3).  [F] has β, ζ, fix on ([front_ok]: [lazy_flags]). *)
Lemma canon_whnf {w B x} : typing Σ Γ w B -> Forall L (LazyFront.leaves_at lvl decls 0 (trans w)) ->
  ILLazyInv.twf F (ILRed.f_delta F) F mr glob x -> ILLazyInv.is_thunk x = false -> LazyReadback.trbw x = Some (canon (trans w)) ->
  ∥ EngineSpec.whnf_s Σ Γ w ∥.
Proof.
  intros hw HL' Hw Ht Hu.
  pose proof (pfrag_of' hw) as pfw.
  pose proof (LazyFrontOk.fo_flags _ _ _ _ _ _ _ _ _ FO) as EF.
  assert (Hnf : ∥ whnf_t decls (trans_local Γ) (LazyReadback.il_to_tterm tb 0 (canon (trans w))) ∥).
  { apply (LazyReadbackWhnf.trbw_whnf_t decls (trans_local Γ) tb F mr glob x);
      [rewrite EF; reflexivity|rewrite EF; reflexivity|rewrite EF; reflexivity|exact Hw|exact Ht|exact Hu| | | |].
    - apply (LazyEngineFrag.obl_atoms _ _ _ _ _ _ _ _ _ FO _ pfw HL').
      + eapply LazyEngineTyped.typed_rel; eassumption.
      + eapply LazyEngineTyped.typed_sort; eassumption.
      + eapply LazyEngineTyped.typed_const; eassumption.
    - eapply LazyEngineFrag.obl_prod.
      all: first [exact pfw | exact HL' | (eapply LazyEngineTyped.typed_prod; eassumption)].
    - exact (LazyEngineFrag.obl_case _ _ _ _ _ _ _ _ _ FO _ pfw HL').
    - rewrite Emr. apply (LazyEngineFrag.obl_neu _ _ _ _ _ _ _ _ _ FO _ pfw HL').
      + eapply LazyEngineTyped.typed_case; eassumption.
      + eapply LazyEngineTyped.typed_proj; eassumption.
      + eapply LazyEngineTyped.typed_fix_arg; eassumption. }
  rewrite (canon_back hw HL') in Hnf. destruct Hnf as [Hnf].
  constructor. exact (whnf_s_origin wfΣ hInj translated Γ w B hw Hnf).
Qed.

(** **The step**: forcing, at flags [F'] below [F] (δ on: [F' = F]; δ
    off: [F' = nodelta F]), a well-formed value whose decoding is the
    code of a typed [s] gives (i) a forced value whose decoding is the
    code of a reduct [r] of [s] and (ii) a readback that is the code of a
    reduct [u] of [r]; both typed at [s]'s type and convertible to it.
    The two reducts are NOT the same term in general: the readback reads
    a partial application β-reduced ([trbw_pap]), the decoding does not
    ([td_pap]) — (i) is what the next forcing starts from. *)
Lemma force_step F' (Hle : flags_le F' F) s B v x :
  typing Σ Γ s B -> Forall L (LazyFront.leaves_at lvl decls 0 (trans s)) ->
  ILLazyInv.twf F' (ILRed.f_delta F') F' mr glob v -> ILLazyDecode.tdec v (canon (trans s)) ->
  ILLazyMachine.force_val v <> ILLazyMachine.Tbot ->
  LazyReadback.trbw (ILLazyMachine.force_val v) = Some x ->
  (ILLazyInv.twf F' (ILRed.f_delta F') F' mr glob (ILLazyMachine.force_val v) /\ ILLazyInv.is_thunk (ILLazyMachine.force_val v) = false) /\
  ∥ ∑ r u, (ILLazyDecode.tdec (ILLazyMachine.force_val v) (canon (trans r)) /\ x = canon (trans u) /\
        Forall L (LazyFront.leaves_at lvl decls 0 (trans r)) /\ Forall L (LazyFront.leaves_at lvl decls 0 (trans u))) ×
      cumulSpec0 typing Σ Γ Conv s r B × cumulSpec0 typing Σ Γ Conv r u B × typing Σ Γ r B × typing Σ Γ u B ∥.
Proof.
  intros hs HL Hw Hd Hne Hx.
  destruct (ILLazySound.force_val_sound F' (ILRed.f_delta F') F' mr glob v Hw Hne) as (Hw' & Hnt & Hfd).
  split; [split; [exact Hw'|exact (LazyEngineProofs.not_thunk _ Hnt)]|].
  destruct (Hfd _ Hd) as (U & HU & HR1).
  destruct (LazyReadbackFacts.trbw_sound F' (ILRed.f_delta F') F' mr glob _ U x Hw' HU Hx) as [HR2 _].
  rewrite Emr in HR1, HR2.
  apply (ired_mono_flags rd glob F' F Hle) in HR1, HR2.
  destruct (canon_ired hs HL HR1) as [[r [-> [cr [hr HLr]]]]].
  destruct (canon_ired hr HLr HR2) as [[u [-> [cu [hu HLu]]]]].
  constructor. exists r, u. split; [auto|]. auto.
Qed.

(** **The representation invariant** a value of the value engine keeps:
    well formed at the flags it is forced at, and its DECODING (not only
    its readback) is the code of a typed term convertible to the term it
    stands for.  [load] establishes it with [s := t]; [force_step]
    preserves it (with [s := r]). *)
Definition vrep_t (v : ILLazyMachine.tvalue) (t : term) : Type :=
  ∑ s B, (ILLazyDecode.tdec v (canon (trans s)) /\ Forall L (LazyFront.leaves_at lvl decls 0 (trans s))) ×
    cumulSpec0 typing Σ Γ Conv s t B.

Definition vrep (F' : ILRed.flags) (v : ILLazyMachine.tvalue) (t : term) : Prop :=
  ILLazyInv.twf F' (ILRed.f_delta F') F' mr glob v /\ ∥ vrep_t v t ∥.

Lemma vrep_canon F' v t A : typing Σ Γ t A -> ILLazyInv.twf F' (ILRed.f_delta F') F' mr glob v ->
  ILLazyDecode.tdec v (canon (trans t)) -> Forall L (LazyFront.leaves_at lvl decls 0 (trans t)) -> vrep F' v t.
Proof.
  intros ht Hw Hd HL. split; [exact Hw|]. constructor. exists t, A. split; [auto|].
  exact (cumul_Refl typing Σ Γ Conv t A ht).
Qed.

(** Conversion from a term of type [A] through the invariant's witness
    (typed at some [B]) back at [A]: uniqueness of typing (the annotated
    syntax's [typing_unique_path]) moves the conversion along. *)
Lemma conv_at {t A s B u} : typing Σ Γ t A -> cumulSpec0 typing Σ Γ Conv s t B ->
  cumulSpec0 typing Σ Γ Conv s u B -> cumulSpec0 typing Σ Γ Conv t u A.
Proof.
  intros ht c1 c2. pose proof (fst (cumul_typing wfΣ Γ Conv s t B c1)) as hs.
  pose proof (snd (cumul_typing wfΣ Γ Conv s t B c1)) as htB.
  apply (conversion_along_cumul_path Γ Conv t u B A (typing_unique_path wfΣ Γ t B A htB ht)).
  eapply cumul_Trans; [exact (wf_local_closed_context (typing_wf_local ht))| |exact c2].
  exact (cumul_Sym typing Σ Γ Conv s t B c1).
Qed.

(** **The core theorem at δ on** (VL1's [delta = true] case on a value
    with the invariant): the readback of the forced value is the image of
    a [whnf_s] term convertible to [t] at [t]'s type, and the forced value
    keeps the invariant for it. *)
Theorem force_origin t A v x :
  typing Σ Γ t A -> vrep F v t ->
  ILLazyMachine.force_val v <> ILLazyMachine.Tbot ->
  LazyReadback.trbw (ILLazyMachine.force_val v) = Some x ->
  ∥ ∑ u, (LazyReadback.il_to_tterm tb 0 x = trans u) × cumulSpec0 typing Σ Γ Conv t u A ×
      EngineSpec.whnf_s Σ Γ u × typing Σ Γ u A × vrep_t (ILLazyMachine.force_val v) u ∥ /\
  ILLazyInv.twf F (ILRed.f_delta F) F mr glob (ILLazyMachine.force_val v).
Proof.
  intros ht [Hw [(s & B & [Hd HL] & cst)]] Hne Hx.
  pose proof (fst (cumul_typing wfΣ Γ Conv s t B cst)) as hs.
  destruct (force_step F (flags_le_refl F) s B v x hs HL Hw Hd Hne Hx)
    as [[Hw' Hnt] [(r & u & (Hdr & -> & HLr & HLu) & csr & cru & hr & hu)]].
  split; [|exact Hw'].
  destruct (canon_whnf hu HLu Hw' Hnt Hx) as [Hnf].
  constructor. exists u. split; [exact (canon_back hu HLu)|].
  split; [exact (conv_at ht cst (cumul_Trans typing Σ Γ Conv s r u B (wf_local_closed_context (typing_wf_local ht)) csr cru))|].
  split; [exact Hnf|]. split.
  - pose proof (snd (cumul_typing wfΣ Γ Conv t u A (conv_at ht cst (cumul_Trans typing Σ Γ Conv s r u B (wf_local_closed_context (typing_wf_local ht)) csr cru)))) as huA.
    exact huA.
  - exists r, B. split; [split; assumption|exact cru].
Qed.

(** **At δ off: the origin half.**  A value built by a δ-off run is well
    formed at [nodelta F] and forces at [nodelta F]; [force_step] with
    [nodelta_le] gives the convertible typed reduct and keeps the
    invariant (at [nodelta F]).  The normality half at δ off
    ([whnf_d false] = [whnf_s] or [flex_head]) is the remainder (packet,
    §5). *)
Theorem force_origin_off t A v x :
  typing Σ Γ t A -> vrep (nodelta F) v t ->
  ILLazyMachine.force_val v <> ILLazyMachine.Tbot ->
  LazyReadback.trbw (ILLazyMachine.force_val v) = Some x ->
  ∥ ∑ u, (LazyReadback.il_to_tterm tb 0 x = trans u) × (x = canon (trans u)) ×
      cumulSpec0 typing Σ Γ Conv t u A × typing Σ Γ u A × vrep_t (ILLazyMachine.force_val v) u ∥ /\
  ILLazyInv.twf (nodelta F) (ILRed.f_delta (nodelta F)) (nodelta F) mr glob (ILLazyMachine.force_val v) /\
  ILLazyInv.is_thunk (ILLazyMachine.force_val v) = false.
Proof.
  intros ht [Hw [(s & B & [Hd HL] & cst)]] Hne Hx.
  pose proof (fst (cumul_typing wfΣ Γ Conv s t B cst)) as hs.
  destruct (force_step (nodelta F) (nodelta_le F) s B v x hs HL Hw Hd Hne Hx)
    as [[Hw' Hnt] [(r & u & (Hdr & -> & HLr & HLu) & csr & cru & hr & hu)]].
  split; [|split; assumption].
  pose proof (conv_at ht cst (cumul_Trans typing Σ Γ Conv s r u B (wf_local_closed_context (typing_wf_local ht)) csr cru)) as ctu.
  constructor. exists u. split; [exact (canon_back hu HLu)|]. split; [reflexivity|].
  split; [exact ctu|]. split; [exact (snd (cumul_typing wfΣ Γ Conv t u A ctu))|].
  exists r, B. split; [split; assumption|exact cru].
Qed.

End Core.


(** ** Part 4 — the value engine's [whnf] and VL1 on it

    The plan's §2.2 definitions, isolated so that WP-V1's [ValueEngine.v]
    re-targets them by [reflexivity]: a program [P] (a [lazy_prog] whose
    hypothesis atoms are levels, plus the level base) and its tables at
    each depth [tbd d] (Part 3's [tb_at]).  [whnf] at either flag set is
    the forcing of the value: a thunk's suspension runs the machine at
    the flags captured at its creation (plan §2.4), so the flag set is the
    VALUE's, recorded by the invariant ([vrep F] or [vrep (nodelta F)]).
    The [delta_loop] of §2.2 (δ on, on a δ-off value: [unfold1] iterated)
    is VL1c's (WP-V3); on a value built at δ on it is the identity. *)

Section Engine.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  {decls : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(declarations) = Some decls).

Local Abbreviation lvl := (LazyFront.front_level decls).

Variables (P : LazyFront.lazy_prog) (tbd : nat -> LazyFront.tables).

(** [decode P d] (plan §2.1): D3's readback, then [il_to_tterm] at the
    tables of depth [d]. *)
Definition vdecode (d : nat) (v : ILLazyMachine.tvalue) : option Ast.term :=
  match LazyReadback.trbw v with
  | Some x => Some (LazyReadback.il_to_tterm (tbd d) 0 x)
  | None => None
  end.

(** [whnf delta n P v] on a value built at the flag set [delta] selects. *)
Definition vwhnf (delta : bool) (n : nat) (v : ILLazyMachine.tvalue) : option ILLazyMachine.tvalue :=
  let w := ILLazyMachine.force_val v in
  if ILLazyMachine.is_bot w then None else Some w.

Definition vflags (delta : bool) : ILRed.flags :=
  if delta then LazyFront.lp_F P else nodelta (LazyFront.lp_F P).

(** The program's facts at the context [Γ] (depth [#|Γ|]): WP-D2's
    [front_ok] for the tables at that depth.  [load] gives them at the
    loaded context; Part 3 at every assumption extension of it. *)
Definition prog_at (Γ : context) (L : LazyFront.leaf -> Prop) : Prop :=
  LazyFrontOk.front_ok decls (trans_local Γ) lvl (tbd #|Γ|) (LazyFront.lp_rd P) (LazyFront.lp_glob P)
    (LazyFront.lp_F P) (LazyFront.lp_body P) L /\
  ILMachine.mr_rd (LazyFront.lp_mr P) = LazyFront.lp_rd P.

Definition vrep_at (Γ : context) (L : LazyFront.leaf -> Prop) (delta : bool) (v : ILLazyMachine.tvalue) (t : term) : Prop :=
  @vrep cf Σ decls Γ (tbd #|Γ|) (LazyFront.lp_glob P) L (LazyFront.lp_mr P) (vflags delta) v t.

Lemma vrep_twf {Γ L delta v t} : vrep_at Γ L delta v t -> ILLazyInv.twf (vflags delta) (ILRed.f_delta (vflags delta)) (vflags delta) (LazyFront.lp_mr P) (LazyFront.lp_glob P) v.
Proof. intros [H _]. exact H. Qed.

(** **VL1 at δ on**, [ValueSpec.whnf_origin]'s conclusion verbatim, under
    the representation invariant (packet §4: the spec gap), and the
    invariant re-established for the answer. *)
Theorem vwhnf_origin_on n Γ L t A v v' :
  prog_at Γ L -> vrep_at Γ L true v t ->
  typing Σ Γ t A -> vdecode #|Γ| v = Some (trans t) ->
  vwhnf true n v = Some v' ->
  ∥ ∑ u, (vdecode #|Γ| v' = Some (trans u)) × cumulSpec0 typing Σ Γ Conv t u A × EngineSpec.whnf_s Σ Γ u ∥ /\
  (exists u, vdecode #|Γ| v' = Some (trans u) /\ vrep_at Γ L true v' u).
Proof.
  intros [FO Emr] Hr ht _ Hw. unfold vwhnf in Hw.
  destruct (ILLazyMachine.is_bot (ILLazyMachine.force_val v)) eqn:Eb; [discriminate|]. injection Hw as <-.
  pose proof (ILLazySound.is_bot_false _ Eb) as Hne.
  pose proof (ILLazySound.force_val_sound _ _ _ _ _ v (vrep_twf Hr) Hne) as (Hw' & _ & _).
  destruct (LazyEngineProofs.trbw_total _ _ _ _ _ _ Hw') as [x Hx].
  destruct (force_origin wfΣ hInj translated Γ (tbd #|Γ|) (LazyFront.lp_rd P) (LazyFront.lp_glob P) (LazyFront.lp_F P)
    (LazyFront.lp_body P) L (LazyFront.lp_mr P) FO Emr t A v x ht Hr Hne Hx) as [[(u & Eu & ctu & hnf & hu & rep)] Hw''].
  unfold vdecode. rewrite Hx, Eu. split.
  - constructor. exists u. split; [reflexivity|]. split; assumption.
  - exists u. split; [reflexivity|]. split; [exact Hw''|constructor; exact rep].
Qed.

(** **VL1 at δ off, origin half**: the answer means a typed term
    convertible to [t]; the invariant is kept.  (The [whnf_d false]
    normality is the remainder, packet §5.) *)
Theorem vwhnf_origin_off n Γ L t A v v' :
  prog_at Γ L -> vrep_at Γ L false v t ->
  typing Σ Γ t A -> vdecode #|Γ| v = Some (trans t) ->
  vwhnf false n v = Some v' ->
  ∥ ∑ u, (vdecode #|Γ| v' = Some (trans u)) × cumulSpec0 typing Σ Γ Conv t u A ∥ /\
  (exists u, vdecode #|Γ| v' = Some (trans u) /\ vrep_at Γ L false v' u).
Proof.
  intros [FO Emr] Hr ht _ Hw. unfold vwhnf in Hw.
  destruct (ILLazyMachine.is_bot (ILLazyMachine.force_val v)) eqn:Eb; [discriminate|]. injection Hw as <-.
  pose proof (ILLazySound.is_bot_false _ Eb) as Hne.
  pose proof (ILLazySound.force_val_sound _ _ _ _ _ v (vrep_twf Hr) Hne) as (Hw' & _ & _).
  destruct (LazyEngineProofs.trbw_total _ _ _ _ _ _ Hw') as [x Hx].
  destruct (force_origin_off wfΣ hInj translated Γ (tbd #|Γ|) (LazyFront.lp_rd P) (LazyFront.lp_glob P) (LazyFront.lp_F P)
    (LazyFront.lp_body P) L (LazyFront.lp_mr P) FO Emr t A v x ht Hr Hne Hx) as [[(u & Eu & _ & ctu & hu & rep)] [Hw'' _]].
  unfold vdecode. rewrite Hx, Eu. split.
  - constructor. exists u. split; [reflexivity|]. exact ctu.
  - exists u. split; [reflexivity|]. split; [exact Hw''|constructor; exact rep].
Qed.

End Engine.

(** ** Part 5 — the device applied: VL1 at every depth of a loaded program

    [load] gives WP-D2's facts at the loaded context [Γ0] (for the
    front end of WP-B1: [lazy_front_ok] and [front_facts]: the tables
    invert the members, the members' atoms are below [lp_ng], atoms at
    or above [lp_ng] have no body).  The value engine reads a value at
    the depth [#|Γ0 ,,, Δ|] with the tables [tb_at (lp_tb P) (lp_ng P)
    #|Δ|] ([ValueDepth]); [front_ok_at] gives [prog_at] there for every
    assumption extension [Δ] (the binders [fresh] enters), so VL1 holds
    at every such depth. *)

Section Loaded.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  {decls : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(declarations) = Some decls).

Local Abbreviation lvl := (LazyFront.front_level decls).

Variables (P : LazyFront.lazy_prog) (Γ0 : context) (L0 : LazyFront.leaf -> Prop).
Hypothesis HE : LazyFrontEnv.env_ok decls.
Hypothesis FO0 : LazyFrontOk.front_ok decls (trans_local Γ0) lvl (LazyFront.lp_tb P) (LazyFront.lp_rd P)
  (LazyFront.lp_glob P) (LazyFront.lp_F P) (LazyFront.lp_body P) L0.
Hypothesis Emr : ILMachine.mr_rd (LazyFront.lp_mr P) = LazyFront.lp_rd P.
Hypothesis Hng : forall a, L0 (LazyFront.Latom a) -> gidx_to_nat (LazyFront.tb_atom (LazyFront.lp_tb P) a) < LazyFront.lp_ng P.
Hypothesis Hbody : forall g, LazyFront.lp_ng P <= gidx_to_nat g -> LazyFront.lp_body P g = None.

(** The tables at depth [d] (the loaded context is depth [#|Γ0|]). *)
Definition tbd (d : nat) : LazyFront.tables := ValueDepth.tb_at (LazyFront.lp_tb P) (gidx_of_nat (LazyFront.lp_ng P)) (d - #|Γ0|).

(** The leaves at depth [d]. *)
Definition Ld (d : nat) : LazyFront.leaf -> Prop := ValueDepth.L_at L0 (d - #|Γ0|).

Definition assumptions (Δ : context) : Prop := Forall (fun d => decl_body d = None) Δ.

Lemma trans_local_app Δ : trans_local (Γ0 ,,, Δ) = trans_local Δ ++ trans_local Γ0.
Proof. unfold trans_local, app_context. apply map_app. Qed.

Lemma trans_assumptions Δ : assumptions Δ -> Forall (fun d => TemplateBasicAst.decl_body d = None) (trans_local Δ).
Proof.
  unfold assumptions, trans_local. induction 1 as [|d Δ Hd _ IH]; cbn; constructor; [|exact IH].
  cbn. rewrite Hd. reflexivity.
Qed.

Lemma depth_ext Δ : #|Γ0 ,,, Δ| - #|Γ0| = #|Δ|.
Proof. rewrite app_context_length. lia. Qed.

(** **The device at work**: the program's facts at every assumption
    extension of the loaded context. *)
Theorem prog_at_ext Δ : assumptions Δ -> prog_at (decls := decls) P tbd (Γ0 ,,, Δ) (Ld #|Γ0 ,,, Δ|).
Proof.
  intros HΔ. split; [|exact Emr]. unfold tbd, Ld. rewrite depth_ext, trans_local_app.
  apply (ValueDepth.front_ok_at decls (trans_local Γ0) lvl _ _ _ _ _ L0 (LazyFront.lp_ng P) HE FO0 Hng Hbody).
  - unfold trans_local. apply length_map.
  - exact (trans_assumptions Δ HΔ).
Qed.

(** **VL1 at depth, δ on.**  At every assumption extension [Γ0 ,,, Δ]
    (the driver's context after entering binders with [fresh]), with the
    decode at that depth: [whnf_origin]'s conclusion, and the invariant
    kept. *)
Theorem whnf_origin_at Δ n t A v v' :
  assumptions Δ ->
  vrep_at (Σ := Σ) (decls := decls) P tbd (Γ0 ,,, Δ) (Ld #|Γ0 ,,, Δ|) true v t ->
  typing Σ (Γ0 ,,, Δ) t A -> vdecode tbd #|Γ0 ,,, Δ| v = Some (trans t) ->
  vwhnf true n v = Some v' ->
  ∥ ∑ u, (vdecode tbd #|Γ0 ,,, Δ| v' = Some (trans u)) × cumulSpec0 typing Σ (Γ0 ,,, Δ) Conv t u A ×
      EngineSpec.whnf_s Σ (Γ0 ,,, Δ) u ∥ /\
  (exists u, vdecode tbd #|Γ0 ,,, Δ| v' = Some (trans u) /\ vrep_at (Σ := Σ) (decls := decls) P tbd (Γ0 ,,, Δ) (Ld #|Γ0 ,,, Δ|) true v' u).
Proof.
  intros HΔ. apply (vwhnf_origin_on wfΣ hInj translated P tbd). exact (prog_at_ext Δ HΔ).
Qed.

(** **VL1 at depth, δ off, origin half.** *)
Theorem whnf_origin_at_off Δ n t A v v' :
  assumptions Δ ->
  vrep_at (Σ := Σ) (decls := decls) P tbd (Γ0 ,,, Δ) (Ld #|Γ0 ,,, Δ|) false v t ->
  typing Σ (Γ0 ,,, Δ) t A -> vdecode tbd #|Γ0 ,,, Δ| v = Some (trans t) ->
  vwhnf false n v = Some v' ->
  ∥ ∑ u, (vdecode tbd #|Γ0 ,,, Δ| v' = Some (trans u)) × cumulSpec0 typing Σ (Γ0 ,,, Δ) Conv t u A ∥ /\
  (exists u, vdecode tbd #|Γ0 ,,, Δ| v' = Some (trans u) /\ vrep_at (Σ := Σ) (decls := decls) P tbd (Γ0 ,,, Δ) (Ld #|Γ0 ,,, Δ|) false v' u).
Proof.
  intros HΔ. apply (vwhnf_origin_off wfΣ hInj translated P tbd). exact (prog_at_ext Δ HΔ).
Qed.

(** **Weakening**: a value keeps its invariant under more binders, for
    the lifted term (the driver uses values of an outer context under the
    binders it enters: η, products, branches).  The value is unchanged;
    only its reading moves ([tb_at_shift]). *)
Theorem vrep_weaken Δ Δ' delta v t :
  wf_local Σ (Γ0 ,,, Δ ,,, Δ') ->
  vrep_at (Σ := Σ) (decls := decls) P tbd (Γ0 ,,, Δ) (Ld #|Γ0 ,,, Δ|) delta v t ->
  vrep_at (Σ := Σ) (decls := decls) P tbd (Γ0 ,,, Δ ,,, Δ') (Ld #|Γ0 ,,, Δ ,,, Δ'|) delta v (lift0 #|Δ'| t).
Proof.
  intros wfx [Hw [(s & B & [Hd HL] & cst)]]. split; [exact Hw|]. constructor.
  pose proof (fst (cumul_typing wfΣ _ Conv s t B cst)) as hs.
  assert (Ek : #|Γ0 ,,, Δ ,,, Δ'| - #|Γ0| = (#|Δ'| + (#|Γ0 ,,, Δ| - #|Γ0|))%nat) by (rewrite !app_context_length; lia).
  exists (lift0 #|Δ'| s), (lift0 #|Δ'| B). split; [split|].
  - unfold canon, tbd. rewrite Ek, OriginSyntactic.tred_trans_lift.
    rewrite (ValueDepth.tr_lift2 decls HE _ _ (ValueDepth.tb_at_agree2 _ _ _ _) _ _ _ _ _ _
      (ValueDepth.tb_at_shift (LazyFront.lp_tb P) (gidx_of_nat (LazyFront.lp_ng P)) _ #|Δ'|)).
    exact Hd.
  - unfold Ld. rewrite Ek, OriginSyntactic.tred_trans_lift, (ValueDepth.lv_lift_sh decls HE _ _ 0).
    apply LazyReflect.Forall_map_intro. apply Forall_forall. intros l Hl. apply ValueDepth.L_at_shift.
    exact (proj1 (Forall_forall _ _) HL l Hl).
  - exact (@PCUICWeakeningTyp.weakening_cumulSpec0 cf Σ wfΣ (Γ0 ,,, Δ) [] Δ' Conv s t B wfx
      (wf_local_closed_context (typing_wf_local hs)) cst).
Qed.

End Loaded.

(** ** Part 6 — [load] for one goal (VL0a's single-goal case) and the
    invariant established

    The value of a loaded goal is the THUNK of its code (plan §2.2's
    [inject] shape: [Tthunk (None, code, env)] with the run as its
    suspension), so that its decoding is the goal itself, not a reduct:
    [load_means] asks [decode = trans t] exactly.  The program is WP-B1's
    front end ([reduce_front]); WP-V1's [load] over a goal list is the
    same per goal (the closure started from all their leaves). *)

Definition vgoal (n : nat) (P : LazyFront.lazy_prog) : ILLazyMachine.tvalue :=
  ILLazyMachine.Tthunk (None, LazyFront.lp_code P, []) (Thunk.Thunk.delay (fun _ => LazyEngine.reduce_run n P)).

Definition vload1 (n : nat) (Σ : Ast.Env.global_declarations) (Γ : Ast.Env.context) (t : Ast.term)
  : option (LazyFront.lazy_prog * ILLazyMachine.tvalue) :=
  match LazyEngine.reduce_front n Σ Γ t with
  | Some P => Some (P, vgoal n P)
  | None => None
  end.

Lemma vload1_inv n Σ Γ t P v : vload1 n Σ Γ t = Some (P, v) ->
  LazyEngine.reduce_front n Σ Γ t = Some P /\ v = vgoal n P.
Proof.
  unfold vload1. destruct (LazyEngine.reduce_front n Σ Γ t) as [P'|]; [|discriminate].
  intros E. injection E as <- <-. auto.
Qed.

Lemma L_at_0 (L : LazyFront.leaf -> Prop) l : L l -> ValueDepth.L_at L 0 l.
Proof.
  intros H. pose proof (ValueDepth.L_at_lsh L 0 l H) as H'.
  destruct l as [[j| | | | |]| | | | |]; try exact H'. cbn in H' |- *. rewrite Nat.add_0_r in H'. exact H'.
Qed.

Section Load1.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  {decls : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(declarations) = Some decls).
Hypothesis Henv : LazyFrontRaw.env_raw decls.

Local Abbreviation lvl := (LazyFront.front_level decls).

Variables (n : nat) (Γ : context) (t A : term) (P : LazyFront.lazy_prog) (v : ILLazyMachine.tvalue).
Hypothesis ht : typing Σ Γ t A.
Hypothesis Hl : vload1 n decls (trans_local Γ) (trans t) = Some (P, v).

Local Abbreviation L0 := (LazyFrontFacts.tbl_mem (LazyFront.lp_lists P)).

Lemma l1_front : LazyEngine.reduce_front n decls (trans_local Γ) (trans t) = Some P.
Proof. exact (proj1 (vload1_inv _ _ _ _ _ _ Hl)). Qed.

Lemma l1_v : v = vgoal n P.
Proof. exact (proj2 (vload1_inv _ _ _ _ _ _ Hl)). Qed.

Lemma l1_FF : LazyFrontFacts.front_facts decls (trans_local Γ) (trans t) P.
Proof. exact (LazyEngineProofs.reduce_front_facts _ _ _ _ _ l1_front). Qed.

Lemma l1_EF : LazyFrontOk.env_front decls (trans_local Γ).
Proof. exact (LazyEngineImpl.front_env wfΣ translated Henv Γ (typing_wf_local ht)). Qed.

(** The facts [Section Loaded] assumes, for this program. *)
Lemma l1_FO : LazyFrontOk.front_ok decls (trans_local Γ) lvl (LazyFront.lp_tb P) (LazyFront.lp_rd P)
  (LazyFront.lp_glob P) (LazyFront.lp_F P) (LazyFront.lp_body P) L0.
Proof. exact (LazyEngineProofs.reduce_front_ok _ _ _ _ _ l1_EF l1_front). Qed.

Lemma l1_HE : LazyFrontEnv.env_ok decls.
Proof. exact (LazyFrontOk.env_front_env_ok _ _ l1_EF). Qed.

Lemma l1_mr : ILMachine.mr_rd (LazyFront.lp_mr P) = LazyFront.lp_rd P.
Proof. exact (LazyFrontFacts.fo_mr _ _ _ _ l1_FF). Qed.

Lemma l1_ng : forall a, L0 (LazyFront.Latom a) -> gidx_to_nat (LazyFront.tb_atom (LazyFront.lp_tb P) a) < LazyFront.lp_ng P.
Proof. exact (LazyFrontFacts.fo_atom_lt _ _ _ _ l1_FF). Qed.

Lemma l1_body : forall g, LazyFront.lp_ng P <= gidx_to_nat g -> LazyFront.lp_body P g = None.
Proof.
  intros g Hg. rewrite (LazyFrontFacts.fo_body _ _ _ _ l1_FF). destruct (Nat.ltb_spec (gidx_to_nat g) (LazyFront.lp_ng P)); [lia|reflexivity].
Qed.

Local Abbreviation tbd := (tbd P Γ).
Local Abbreviation Ld := (Ld Γ L0).

Lemma l1_prog : prog_at (decls := decls) P tbd Γ (Ld #|Γ|).
Proof.
  exact (prog_at_ext P Γ L0 l1_HE l1_FO l1_mr l1_ng l1_body [] (Forall_nil _)).
Qed.

Lemma l1_scoped : IL.iscoped (gidx_of_nat (LazyFront.lp_ng P)) 0 (LazyFront.lp_code P) = true.
Proof. exact (LazyFrontFacts.fo_scoped _ _ _ _ l1_FF). Qed.

(** The goal's code is the canonical code of [t] at the tables of the
    loaded depth. *)
Lemma l1_code : IL.strip (LazyFront.lp_code P) = canon (decls := decls) (tbd #|Γ|) (trans t).
Proof.
  rewrite (LazyFrontFacts.fo_code _ _ _ _ l1_FF), LazyReflect.strip_tr. unfold canon, tbd, ValueOrigin.tbd.
  rewrite Nat.sub_diag.
  rewrite <- (PCUICLiftSubst.lift0_id t 0) at 2. rewrite OriginSyntactic.tred_trans_lift.
  symmetry. apply (ValueDepth.tr_lift2 decls l1_HE _ _ (ValueDepth.tb_at_agree _ _ 0)).
  apply ValueDepth.tb_at_lift.
Qed.

Lemma l1_leaves : Forall (Ld #|Γ|) (LazyFront.leaves_at lvl decls 0 (trans t)).
Proof.
  apply Forall_forall. intros l Hl'. unfold Ld, ValueOrigin.Ld. rewrite Nat.sub_diag. apply L_at_0.
  exact (LazyFrontFacts.fo_mem_goal _ _ _ _ l1_FF l Hl').
Qed.

Lemma l1_tdec : ILLazyDecode.tdec v (canon (decls := decls) (tbd #|Γ|) (trans t)).
Proof.
  rewrite l1_v, <- l1_code. unfold vgoal.
  replace (IL.strip (LazyFront.lp_code P)) with (ILDecode.dsubst [] 0 (LazyFront.lp_code P))
    by (unfold ILDecode.dsubst; apply IL.isubst_nil).
  constructor; [constructor|]. exact (LazyEngineProofs.code_closed P l1_scoped).
Qed.

(** **VL0a, one goal**: the loaded value means the goal. *)
Theorem load_means1 : vdecode tbd #|Γ| v = Some (trans t).
Proof.
  unfold vdecode. rewrite l1_v. unfold vgoal. rewrite LazyReadbackFacts.trbw_thunk, LazyReadbackFacts.trbws_nil.
  replace (ILDecode.dsubst [] 0 (LazyFront.lp_code P)) with (canon (decls := decls) (tbd #|Γ|) (trans t)).
  - f_equal. destruct l1_prog as [FO _].
    exact (canon_back wfΣ translated Γ (tbd #|Γ|) _ _ _ _ _ FO ht l1_leaves).
  - rewrite <- l1_code. unfold ILDecode.dsubst. symmetry. apply IL.isubst_nil.
Qed.

(** **The invariant established**: the loaded value is well formed at δ
    on and decodes (as [tdec]) to the canonical code of the goal. *)
Theorem load_rep1 : vrep_at (Σ := Σ) (decls := decls) P tbd Γ (Ld #|Γ|) true v t.
Proof.
  apply (vrep_canon _ _ _ _ _ _ _ _ A ht); [|exact l1_tdec|exact l1_leaves].
  rewrite l1_v. unfold vgoal, vflags.
  pose proof l1_scoped as Hs.
  constructor; [constructor|split; [exact (LazyEngineProofs.code_closed P Hs)|exact (LazyEngineProofs.code_fix P Hs)]|].
  rewrite Thunk.Thunk.force_delay. unfold LazyEngine.reduce_run.
  set (w := ILLazyMachine.whnf _ _ _ _ _ _).
  destruct (ILLazyMachine.is_bot w) eqn:Eb.
  - left. destruct w; try discriminate. reflexivity.
  - right. pose proof (ILLazySound.is_bot_false _ Eb) as Hne.
    destruct (ILLazySound.whnf_sound _ _ _ _ _ (fun t u h => h) n _ _ [] (LazyEngineProofs.link_ok P (LazyFrontFacts.fo_gcode_ok _ _ _ _ l1_FF) n)
      (Forall_nil _) (LazyEngineProofs.code_closed P Hs) (LazyEngineProofs.code_fix P Hs) Hne) as (Hw & Hnt & Hd).
    split; [exact Hw|]. split; [exact (LazyEngineProofs.not_thunk _ Hnt)|].
    intros T HT. inversion HT as [| | |p0 e0 th0 es Hes Hc0 E1 E2| | | |]; subst.
    inversion Hes; subst. exact (Hd [] ILLazyDecode.tds_nil).
Qed.

End Load1.

(** ** Part 7 — δ off, the normality half: the IL split

    At [nodelta F] the readback of a forced value is head normal for the
    δ-less calculus ([trbw_hnf]).  [ihnf] depends on δ in one rule only
    ([ihn_atom]), so such a head normal form is either head normal at [F]
    (and then [whnf_s], by D3's [ihnf_whnf_t] with D4's obligations,
    exactly as at δ on), or it has a δ-atom at its BLOCKING position: the
    bottom of a spine, of a projection's or a match's scrutinee, or of a
    fixpoint's recursive argument ([iflex], the IL image of [flex_head]). *)

Section Flex.
Import IL ILRed.
Variables (rd : readings) (F : flags).

Inductive iflex : il -> Prop :=
| ifl_atom g args : f_delta F g = true -> iflex (mkIApps (Iatom g) args)
| ifl_proj p c args : iflex c -> iflex (mkIApps (Iproj p c) args)
| ifl_case ci pars pr c brs args : iflex c -> iflex (mkIApps (Icase ci pars pr c brs) args)
| ifl_fix mfix i d args a :
    nth_error mfix i = Some d -> nth_error args (fd_rarg d) = Some a -> iflex a ->
    iflex (mkIApps (Ifix mfix i) args).

Theorem ihnf_nodelta_split x :
  LazyReadbackFacts.ihnf rd (nodelta F) x -> LazyReadbackFacts.ihnf rd F x \/ iflex x.
Proof.
  induction 1 as [na A b|na A B args|r args|g args Hg|mfix i d args Ed Hl|mfix i d args Ed Hr Hl
    |mfix i d args a Ed Ea Ha IHa Hnc|p c args Hc IHc Hrh|ci pars pr c brs args Hc IHc Hrh].
  - left. constructor.
  - left. constructor.
  - left. constructor.
  - destruct (f_delta F g) eqn:Eg; [right; constructor; exact Eg|left; constructor; exact Eg].
  - left. econstructor; eassumption.
  - left. eapply LazyReadbackFacts.ihn_fix_irrel; eassumption.
  - destruct IHa as [IHa|IHa]; [left; eapply LazyReadbackFacts.ihn_fix_stuck; eassumption|right; eapply ifl_fix; eassumption].
  - destruct IHc as [IHc|IHc]; [left; apply LazyReadbackFacts.ihn_proj; [exact IHc|exact Hrh]|right; constructor; exact IHc].
  - destruct IHc as [IHc|IHc]; [left; apply LazyReadbackFacts.ihn_case; [exact IHc|exact Hrh]|right; constructor; exact IHc].
Qed.

End Flex.

Section CoreOff.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  {decls : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(declarations) = Some decls).

Local Abbreviation lvl := (LazyFront.front_level decls).

Variables (Γ : context) (tb : LazyFront.tables) (rd : ILRed.readings) (glob : GIdx.gidx -> IL.il) (F : ILRed.flags)
  (body : GIdx.gidx -> option Ast.term) (L : LazyFront.leaf -> Prop) (mr : ILMachine.mreadings).
Hypothesis FO : LazyFrontOk.front_ok decls (trans_local Γ) lvl tb rd glob F body L.
Hypothesis Emr : ILMachine.mr_rd mr = rd.

(** [canon_whnf] from head normality at [F] directly (the δ-off value is
    not [twf] at [F]: [twa_id]). *)
Lemma canon_whnf_ihnf {w B} : typing Σ Γ w B -> Forall L (LazyFront.leaves_at lvl decls 0 (trans w)) ->
  LazyReadbackFacts.ihnf rd F (canon (decls := decls) tb (trans w)) -> ∥ EngineSpec.whnf_s Σ Γ w ∥.
Proof.
  intros hw HL' Hi.
  pose proof (pfrag_of' wfΣ translated hw) as pfw.
  assert (Hnf : ∥ whnf_t decls (trans_local Γ) (LazyReadback.il_to_tterm tb 0 (canon (decls := decls) tb (trans w))) ∥).
  { apply (LazyReadbackWhnf.ihnf_whnf_t decls (trans_local Γ) tb rd F); [| | | |exact Hi].
    - apply (LazyEngineFrag.obl_atoms _ _ _ _ _ _ _ _ _ FO _ pfw HL').
      + eapply LazyEngineTyped.typed_rel; eassumption.
      + eapply LazyEngineTyped.typed_sort; eassumption.
      + eapply LazyEngineTyped.typed_const; eassumption.
    - eapply LazyEngineFrag.obl_prod.
      all: first [exact pfw | exact HL' | (eapply LazyEngineTyped.typed_prod; eassumption)].
    - exact (LazyEngineFrag.obl_case _ _ _ _ _ _ _ _ _ FO _ pfw HL').
    - apply (LazyEngineFrag.obl_neu _ _ _ _ _ _ _ _ _ FO _ pfw HL').
      + eapply LazyEngineTyped.typed_case; eassumption.
      + eapply LazyEngineTyped.typed_proj; eassumption.
      + eapply LazyEngineTyped.typed_fix_arg; eassumption. }
  rewrite (canon_back wfΣ translated Γ tb rd glob F body L FO hw HL') in Hnf. destruct Hnf as [Hnf].
  constructor. exact (whnf_s_origin wfΣ hInj translated Γ w B hw Hnf).
Qed.

(** **δ off, the core with the normality split**: the answer's source is
    [whnf_s], or its code has a δ-atom at the blocking position.  (The
    transfer of the second case to [flex_head] on the source is the
    remainder, packet §5.) *)
Theorem force_origin_off_split t A v x :
  typing Σ Γ t A -> @vrep cf Σ decls Γ tb glob L mr (nodelta F) v t ->
  ILLazyMachine.force_val v <> ILLazyMachine.Tbot ->
  LazyReadback.trbw (ILLazyMachine.force_val v) = Some x ->
  ∥ ∑ u, (LazyReadback.il_to_tterm tb 0 x = trans u) × cumulSpec0 typing Σ Γ Conv t u A × typing Σ Γ u A ×
      (EngineSpec.whnf_s Σ Γ u + (iflex F (canon (decls := decls) tb (trans u)) /\ x = canon (decls := decls) tb (trans u) /\
                                   Forall L (LazyFront.leaves_at lvl decls 0 (trans u)))) ×
      @vrep_t cf Σ decls Γ tb L (ILLazyMachine.force_val v) u ∥.
Proof.
  intros ht [Hw [(s & B & [Hd HL] & cst)]] Hne Hx.
  pose proof (fst (cumul_typing wfΣ Γ Conv s t B cst)) as hs.
  destruct (force_step wfΣ hInj translated Γ tb rd glob F body L mr FO Emr (nodelta F) (nodelta_le F) s B v x hs HL Hw Hd Hne Hx)
    as [[Hw' Hnt] [(r & u & (Hdr & -> & HLr & HLu) & csr & cru & hr & hu)]].
  pose proof (conv_at wfΣ Γ ht cst (cumul_Trans typing Σ Γ Conv s r u B (wf_local_closed_context (typing_wf_local ht)) csr cru)) as ctu.
  pose proof (snd (cumul_typing wfΣ Γ Conv t u A ctu)) as huA.
  pose proof (LazyFrontOk.fo_flags _ _ _ _ _ _ _ _ _ FO) as EF.
  assert (Hih : LazyReadbackFacts.ihnf (ILMachine.mr_rd mr) (nodelta F) (canon (decls := decls) tb (trans u))).
  { refine (LazyReadbackFacts.trbw_hnf (nodelta F) (nodelta F) (ILRed.f_delta (nodelta F)) (nodelta F) mr glob _ _ _ (fun g h => h) eq_refl (fun p => eq_refl) (ILLazyMachine.force_val v) _ Hw' Hnt Hx); rewrite EF; reflexivity. }
  rewrite Emr in Hih.
  pose proof (canon_back wfΣ translated Γ tb rd glob F body L FO hu HLu) as Eu.
  destruct (ihnf_nodelta_split rd F _ Hih) as [Hi|Hfl].
  - destruct (canon_whnf_ihnf hu HLu Hi) as [Hnf].
    constructor. exists u. split; [exact Eu|]. split; [exact ctu|]. split; [exact huA|]. split; [left; exact Hnf|].
    exists r, B. split; [split; assumption|exact cru].
  - constructor. exists u. split; [exact Eu|]. split; [exact ctu|].
    split; [exact huA|]. split; [right; split; [exact Hfl|split; [reflexivity|exact HLu]]|].
    exists r, B. split; [split; assumption|exact cru].
Qed.

End CoreOff.

(** ** Part 8 — the δ-blocked code is [flex_head] on its source

    [vflex_head] is [ValueSpec]'s [flex_head] (Part B, [Section Spec]),
    constructor for constructor, outside the module type.  The transfer
    inverts the strict translation at each blocking position (D4's
    [ts_atom_spine], [ts_spine_inv], [ts_inv_proj]/[ts_inv_case]/
    [ts_inv_fix]) and the erasure ([origin_spine], [tred_*_inv]), and reads
    the δ body off the table facts ([fh_delta]): a δ-atom at the bottom is
    a defined constant or a let-bound variable. *)

Inductive vflex_head {cf : checker_flags} (Σ : global_env_ext) (Γ : context) : term -> Type :=
| vfh_const c u decl body :
    declared_constant Σ c decl -> decl.(cst_body) = Some body -> vflex_head Σ Γ (tConst c u)
| vfh_rel i decl body :
    nth_error Γ i = Some decl -> decl.(decl_body) = Some body -> vflex_head Σ Γ (tRel i)
| vfh_app na sA sB A B f a : vflex_head Σ Γ f -> vflex_head Σ Γ (tApp na sA sB A B f a)
| vfh_case ci p c brs : vflex_head Σ Γ c -> vflex_head Σ Γ (tCase ci p c brs)
| vfh_proj p u pars s c : vflex_head Σ Γ c -> vflex_head Σ Γ (tProj p u pars s c)
| vfh_fix mfix idx args narg fn a :
    unfold_fix mfix idx = Some (narg, fn) -> nth_error (map aa_arg args) narg = Some a ->
    vflex_head Σ Γ a -> vflex_head Σ Γ (mkApps (tFix mfix idx) args).

Lemma vfh_mkApps {cf : checker_flags} Σ Γ f spine : vflex_head Σ Γ f -> vflex_head Σ Γ (mkApps f spine).
Proof.
  induction spine as [|a spine IH] in f |- *; intros H; cbn; [exact H|]. apply IH. unfold mkApp. apply vfh_app. exact H.
Qed.

Section Transfer.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  {decls : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(declarations) = Some decls).

Local Abbreviation lvl := (LazyFront.front_level decls).

Variables (Γ : context) (tb : LazyFront.tables) (rd : ILRed.readings) (glob : GIdx.gidx -> IL.il) (F : ILRed.flags)
  (body : GIdx.gidx -> option Ast.term) (L : LazyFront.leaf -> Prop).
Hypothesis FO : LazyFrontOk.front_ok decls (trans_local Γ) lvl tb rd glob F body L.

Local Abbreviation ts := (LazyFront.trans_at decls tb lvl LazyFront.strict_policy).

Lemma leaf_delta a : L (LazyFront.Latom a) -> ILRed.f_delta F (LazyFront.tb_atom tb a) = true ->
  LazyReflect.is_some (LazyFront.atom_body decls (trans_local Γ) a) = true.
Proof.
  intros HL Hd. rewrite <- (LazyReflect.fh_delta _ _ _ _ _ _ _ _ (LazyFrontOk.front_ok_hyps _ _ _ _ _ _ _ _ _ FO) a HL). exact Hd.
Qed.

Theorem iflex_flex c : iflex F c -> forall w B, typing Σ Γ w B ->
  Forall L (LazyFront.leaves_at lvl decls 0 (trans w)) -> c = canon (decls := decls) tb (trans w) ->
  ∥ vflex_head Σ Γ w ∥.
Proof.
  induction 1 as [g args Hg|p c args Hc IH|ci pars pr c brs args Hc IH|mfix i d args a Ed Ea Ha IH];
    intros w B hw HL Ec; pose proof (pfrag_of' wfΣ translated hw) as pfw;
    pose proof (LazyFrontOk.pfrag_rfrag _ _ pfw) as rfw; unfold canon in Ec.
  - (* a δ-atom at the bottom of the spine *)
    destruct (LazyEngineFrag.ts_atom_spine decls tb lvl 0 (trans w) g args rfw (eq_sym Ec))
      as (th & targs & Et & Hna & Hfh & [(Eh & _ & Hnc)|(mfix & idx & -> & Eg & _)]).
    + pose proof HL as HL'. rewrite Et, LazyReflect.lv_mkApps in HL'. apply Forall_app in HL' as [HLh _].
      destruct (LazyEngineFrag.ts_atom_head decls tb lvl 0 th g Hfh Hna Hnc Eh) as
        [(k & -> & _ & ->)|[(s & -> & ->)|[(c & u & -> & ->)|(i & u & -> & ->)]]].
      * rewrite LazyReflect.lv_rel in HLh. cbn in HLh. inversion HLh as [|? ? HLk _]; subst. rewrite Nat.sub_0_r in *.
        pose proof (leaf_delta _ HLk Hg) as Eb. cbn in Eb. unfold trans_local in Eb. rewrite nth_error_map in Eb.
        destruct (nth_error Γ k) as [decl|] eqn:Ek; cbn in Eb; [|discriminate].
        destruct (decl_body decl) as [b|] eqn:Ebd; cbn in Eb; [|discriminate].
        destruct (LazyEngineTyped.origin_spine hw Et eq_refl I) as [h [spine [U [-> [eh _]]]]].
        rewrite (OriginSyntactic.tred_rel_inv eh). constructor. apply vfh_mkApps. exact (vfh_rel _ _ _ _ _ Ek Ebd).
      * rewrite LazyReflect.lv_sort in HLh. inversion HLh as [|? ? HLk _]; subst.
        pose proof (leaf_delta _ HLk Hg) as Eb. discriminate.
      * rewrite LazyReflect.lv_const in HLh. inversion HLh as [|? ? HLk _]; subst.
        pose proof (leaf_delta _ HLk Hg) as Eb.
        destruct (LazyEngineTyped.origin_spine hw Et eq_refl I) as [h [spine [U [-> [eh [_ hh]]]]]].
        rewrite (OriginSyntactic.tred_const_inv eh) in hh |- *.
        destruct (PCUICAlphaAdmissible.inversion_tConst (wfΣ := wfΣ) hh) as [decl [_ [hd _]]].
        pose proof (TemplateConversionFoundations.TemplateConversionEnvironment.template_declared_constant wfΣ translated c decl hd) as Etl.
        cbn in Eb. unfold LazyFront.lz_lookup in Eb. rewrite LazyEngineTyped.tred_lookup_template, Etl in Eb. cbn in Eb.
        destruct (cst_body decl) as [b|] eqn:Ebd; cbn in Eb; [|discriminate].
        constructor. apply vfh_mkApps. exact (vfh_const _ _ _ _ _ _ hd Ebd).
      * rewrite LazyReflect.lv_ind in HLh. inversion HLh as [|? ? HLk _]; subst.
        pose proof (leaf_delta _ HLk Hg) as Eb. discriminate.
    + rewrite Et, LazyReflect.lv_mkApps, LazyReflect.lv_cofix in HL. inversion HL as [|? ? HLk _]; subst.
      pose proof (leaf_delta _ HLk Hg) as Eb. discriminate.
  - (* a projection on a δ-blocked scrutinee *)
    destruct (LazyEngineFrag.ts_spine_inv decls tb lvl 0 (trans w) (IL.Iproj p c) args rfw
      ltac:(intros ? ? ?; discriminate) ltac:(intros ? ?; discriminate) (eq_sym Ec)) as (th & targs & Et & Hna & Eh & _).
    rewrite Et in pfw, HL.
    destruct (LazyEngineFrag.tpos_mkApps_inv decls lvl L th targs Hna pfw HL) as (pfh & HLh & _).
    destruct (LazyEngineFrag.ts_inv_proj decls tb lvl 0 th p c (LazyFrontOk.pfrag_rfrag _ _ pfh) Eh) as (pr & c0 & -> & -> & _).
    destruct (LazyEngineTyped.origin_spine hw Et eq_refl I) as [h [spine [U [-> [eh [_ hh]]]]]].
    destruct (OriginSyntactic.tred_proj_inv eh) as (u & pars & s & c1 & -> & ->).
    destruct (PCUICAlphaAdmissible.inversion_tProj (wfΣ := wfΣ) hh) as [md [id [cd [pd [_ [_ [hc _]]]]]]].
    rewrite LazyReflect.lv_proj in HLh. inversion HLh as [|? ? _ HLh']; subst. inversion HLh' as [|? ? _ HLc]; subst.
    destruct (IH _ _ hc HLc eq_refl) as [Hf]. constructor. apply vfh_mkApps. apply vfh_proj. exact Hf.
  - (* a match on a δ-blocked scrutinee *)
    destruct (LazyEngineFrag.ts_spine_inv decls tb lvl 0 (trans w) (IL.Icase ci pars pr c brs) args rfw
      ltac:(intros ? ? ?; discriminate) ltac:(intros ? ?; discriminate) (eq_sym Ec)) as (th & targs & Et & Hna & Eh & _).
    rewrite Et in pfw, HL.
    destruct (LazyEngineFrag.tpos_mkApps_inv decls lvl L th targs Hna pfw HL) as (pfh & HLh & _).
    destruct (LazyEngineFrag.ts_inv_case decls tb lvl 0 th ci pars pr c brs (LazyFrontOk.pfrag_rfrag _ _ pfh) Eh)
      as (ci0 & p0 & c0 & brs0 & -> & -> & _).
    destruct (LazyEngineTyped.origin_spine hw Et eq_refl I) as [h [spine [U [-> [eh [_ hh]]]]]].
    destruct (OriginSyntactic.tred_case_inv eh) as (p1 & c1 & brs1 & -> & _ & -> & _).
    pose proof (PCUICNormalCaseComplete.typing_case_scrutinee hh) as hc.
    assert (HLc : Forall L (LazyFront.leaves_at lvl decls 0 (trans c1))).
    { apply Forall_forall. intros l Hl. apply (proj1 (Forall_forall _ _) HLh). rewrite LazyReflect.lv_case.
      right; right. rewrite !in_app_iff. auto 6. }
    destruct (IH _ _ hc HLc eq_refl) as [Hf]. constructor. apply vfh_mkApps. apply vfh_case. exact Hf.
  - (* a fixpoint on a δ-blocked recursive argument *)
    destruct (LazyEngineFrag.ts_spine_inv decls tb lvl 0 (trans w) (IL.Ifix mfix i) args rfw
      ltac:(intros ? ? ?; discriminate) ltac:(intros ? ?; discriminate) (eq_sym Ec)) as (th & targs & Et & Hna & Eh & ->).
    rewrite Et in pfw, HL.
    destruct (LazyEngineFrag.tpos_mkApps_inv decls lvl L th targs Hna pfw HL) as (pfh & HLh & HLargs).
    destruct (LazyReflect.ts_inv_fix decls tb lvl 0 th mfix i (LazyFrontOk.pfrag_rfrag _ _ pfh) Eh) as (mfix0 & -> & ->).
    rewrite nth_error_map in Ed. destruct (nth_error mfix0 i) as [df|] eqn:Edf; cbn in Ed; [|discriminate].
    injection Ed as <-. cbn [IL.fd_rarg] in Ea.
    rewrite nth_error_map in Ea. destruct (nth_error targs (TemplateBasicAst.rarg df)) as [x|] eqn:Ex; cbn in Ea; [|discriminate].
    injection Ea as <-.
    destruct (LazyEngineTyped.origin_spine hw Et eq_refl I) as [h [spine [U [-> [eh [es hh]]]]]].
    destruct (OriginSyntactic.tred_fix_inv eh) as (mfix1 & -> & ->).
    rewrite nth_error_map in Edf. destruct (nth_error mfix1 i) as [d1|] eqn:Ed1; cbn in Edf; [|discriminate].
    injection Edf as <-. cbn [TemplateBasicAst.rarg OriginSyntactic.tred_erased_def] in Ex.
    rewrite <- es, nth_error_map in Ex. destruct (nth_error spine (rarg d1)) as [arg|] eqn:Earg; cbn in Ex; [|discriminate].
    injection Ex as <-.
    pose proof (fst (OriginReady.spine_argument_typing hw Earg)) as harg.
    assert (HLx : Forall L (LazyFront.leaves_at lvl decls 0 (trans (aa_arg arg)))).
    { rewrite <- es in HLargs. apply Forall_map_inv in HLargs || idtac.
      exact (proj2 (proj1 (Forall_forall _ _) HLargs arg (nth_error_In _ _ Earg))). }
    destruct (IH _ _ harg HLx eq_refl) as [Hf]. constructor.
    apply (vfh_fix Σ Γ mfix1 i spine (rarg d1) (subst0 (fix_subst mfix1) (dbody d1)) (aa_arg arg)); [|rewrite nth_error_map, Earg; reflexivity|exact Hf].
    unfold unfold_fix. rewrite Ed1. reflexivity.
Qed.

End Transfer.

(** At depth, on the engine's [whnf]: VL1 at δ off with the normality
    split ([whnf_s] or a δ-blocked code). *)
Section LoadedOff.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  {decls : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(declarations) = Some decls).

Local Abbreviation lvl := (LazyFront.front_level decls).

Variables (P : LazyFront.lazy_prog) (Γ0 : context) (L0 : LazyFront.leaf -> Prop).
Hypothesis HE : LazyFrontEnv.env_ok decls.
Hypothesis FO0 : LazyFrontOk.front_ok decls (trans_local Γ0) lvl (LazyFront.lp_tb P) (LazyFront.lp_rd P)
  (LazyFront.lp_glob P) (LazyFront.lp_F P) (LazyFront.lp_body P) L0.
Hypothesis Emr : ILMachine.mr_rd (LazyFront.lp_mr P) = LazyFront.lp_rd P.
Hypothesis Hng : forall a, L0 (LazyFront.Latom a) -> gidx_to_nat (LazyFront.tb_atom (LazyFront.lp_tb P) a) < LazyFront.lp_ng P.
Hypothesis Hbody : forall g, LazyFront.lp_ng P <= gidx_to_nat g -> LazyFront.lp_body P g = None.

Local Abbreviation tbd := (tbd P Γ0).
Local Abbreviation Ld := (Ld Γ0 L0).

Theorem whnf_origin_at_off_split Δ n t A v v' :
  assumptions Δ ->
  vrep_at (Σ := Σ) (decls := decls) P tbd (Γ0 ,,, Δ) (Ld #|Γ0 ,,, Δ|) false v t ->
  typing Σ (Γ0 ,,, Δ) t A -> vdecode tbd #|Γ0 ,,, Δ| v = Some (trans t) ->
  vwhnf false n v = Some v' ->
  ∥ ∑ u, (vdecode tbd #|Γ0 ,,, Δ| v' = Some (trans u)) × cumulSpec0 typing Σ (Γ0 ,,, Δ) Conv t u A ×
      (EngineSpec.whnf_s Σ (Γ0 ,,, Δ) u +
       (iflex (LazyFront.lp_F P) (canon (decls := decls) (tbd #|Γ0 ,,, Δ|) (trans u)) /\
        LazyReadback.trbw v' = Some (canon (decls := decls) (tbd #|Γ0 ,,, Δ|) (trans u)) /\
        Forall (Ld #|Γ0 ,,, Δ|) (LazyFront.leaves_at lvl decls 0 (trans u)))) ∥.
Proof.
  intros HΔ Hr ht _ Hw. destruct (prog_at_ext P Γ0 L0 HE FO0 Emr Hng Hbody Δ HΔ) as [FO Emr'].
  unfold vwhnf in Hw.
  destruct (ILLazyMachine.is_bot (ILLazyMachine.force_val v)) eqn:Eb; [discriminate|]. injection Hw as <-.
  pose proof (ILLazySound.is_bot_false _ Eb) as Hne.
  pose proof (ILLazySound.force_val_sound _ _ _ _ _ v (vrep_twf _ _ Hr) Hne) as (Hw' & _ & _).
  destruct (LazyEngineProofs.trbw_total _ _ _ _ _ _ Hw') as [x Hx].
  destruct (force_origin_off_split wfΣ hInj translated (Γ0 ,,, Δ) (tbd #|Γ0 ,,, Δ|) (LazyFront.lp_rd P) (LazyFront.lp_glob P)
    (LazyFront.lp_F P) (LazyFront.lp_body P) (Ld #|Γ0 ,,, Δ|) (LazyFront.lp_mr P) FO Emr' t A v x ht Hr Hne Hx)
    as [(u & Eu & ctu & _ & hnf & _)].
  constructor. exists u. unfold vdecode. rewrite Hx, Eu. split; [reflexivity|]. split; [exact ctu|].
  destruct hnf as [hnf|[Hfl [Ex HLu]]]; [left; exact hnf|right; split; [exact Hfl|split; [rewrite Ex; reflexivity|exact HLu]]].
Qed.

(** **VL1 at depth, δ off, in full**: [ValueSpec.whnf_origin]'s
    conclusion at [delta = false] ([whnf_d false Γ u = whnf_s Γ u +
    flex_head Γ u]), under the invariant. *)
Theorem whnf_origin_at_off_full Δ n t A v v' :
  assumptions Δ ->
  vrep_at (Σ := Σ) (decls := decls) P tbd (Γ0 ,,, Δ) (Ld #|Γ0 ,,, Δ|) false v t ->
  typing Σ (Γ0 ,,, Δ) t A -> vdecode tbd #|Γ0 ,,, Δ| v = Some (trans t) ->
  vwhnf false n v = Some v' ->
  ∥ ∑ u, (vdecode tbd #|Γ0 ,,, Δ| v' = Some (trans u)) × cumulSpec0 typing Σ (Γ0 ,,, Δ) Conv t u A ×
      (EngineSpec.whnf_s Σ (Γ0 ,,, Δ) u + vflex_head Σ (Γ0 ,,, Δ) u) ∥.
Proof.
  intros HΔ Hr ht Hd Hw. destruct (prog_at_ext P Γ0 L0 HE FO0 Emr Hng Hbody Δ HΔ) as [FO _].
  destruct (whnf_origin_at_off_split Δ n t A v v' HΔ Hr ht Hd Hw) as [(u & Eu & ctu & hnf)].
  destruct hnf as [hnf|(Hfl & _ & HLu)].
  - constructor. exists u. split; [exact Eu|]. split; [exact ctu|]. left; exact hnf.
  - pose proof (snd (cumul_typing wfΣ _ Conv t u A ctu)) as hu.
    destruct (iflex_flex wfΣ translated (Γ0 ,,, Δ) (tbd #|Γ0 ,,, Δ|) _ _ _ _ _ FO _ Hfl u A hu HLu eq_refl) as [Hf].
    constructor. exists u. split; [exact Eu|]. split; [exact ctu|]. right; exact Hf.
Qed.

End LoadedOff.
