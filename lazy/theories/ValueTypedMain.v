(* Distributed under the terms of the MIT license. *)
(** * W2w-A: the closure typing through the lazy machine

    W1's typed machine ([ILLazyTyped], section [TypedNb]: [R := ired_nb], [gr_none], [hk_none])
    instantiated with [ValueTypedFam.vfam]/[vrows]:
    - [vt_eval], [vt_apply], [vt_whnf], [vt_force_val]: a typed call ([ceval]/[capply]) that does
      not fail returns a value typed at the call's type, at a term convertible to the call's term;
    - [vt_tlink]: the linked global table is typed ([slot_ok] at every slot) at every assumption
      extension [Γ0 ,,, Δ] of the loaded context, from [Hgcode]/[HδInd];
    - [vsusp_force_typed] (W3-PLAN §1.3): the force clause of a suspension
      [Tthunk (None, c, env) (delay (whnf … c env))] (VGView's [vsusp]);
      [vsusp_vty]: the suspension is a typed value;
    - [vclos_force_typed] (R10): VGView's [vclos k c env] is a typed value, stated on its unfolding
      with the closure body [b] ([lams k (Iforce c)] in VGView) abstracted by its two facts.

    Section hypotheses: those of [ValueTypedFam] ([hNoBad], [hshape], [hproj], [hiota]), W1's [HFt_d]/[HFt_r]/[HdA] (machine side), and for [vt_tlink]
    [Hgcode]/[HδInd] (W2-WIRING §4). *)

From Stdlib Require Import List Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICLiftSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.Template Require Ast TemplateBasicAst.
From IL2 Require Import GIdx IL ILRed ILDecode ILMachine ILLazyMachine ILLazyDecode ILLazyInv ILLazyTyped Thunk.
From IL2 Require ILLazySound.
From MetaRocq.Lazy Require Import LazyGuard Red1aNb ValueTypedSubst ValueTyped ValueTypedReadback
  ValueTypedRowsEval ValueTypedRowsCase ValueTypedRowsIota ValueTypedFam.
From MetaRocq.Lazy Require LazyFront.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
Import ListNotations.
Local Open Scope type_scope.
Local Arguments Thunk.force : simpl never.

Section Main.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ).
Context (decls : Ast.Env.global_declarations) (tbd : nat -> LazyFront.tables) (Ld : nat -> LazyFront.leaf -> Prop).
Hypothesis hNoBad : forall n, ~ Ld n LazyFront.Lbad.
Context (F : flags) (mr : mreadings).

Local Abbreviation vty := (vty Σ decls tbd Ld).
Local Abbreviation vtys := (vtys Σ decls tbd Ld).
Local Abbreviation code_at := (code_at decls tbd Ld).
Local Abbreviation ceval := (ceval (Σ := Σ) decls tbd Ld).
Local Abbreviation capply := (capply (Σ := Σ) decls tbd Ld).
Local Abbreviation ccase := (ValueTypedRowsCase.ccase (Σ := Σ) decls tbd Ld).
Local Abbreviation conv Γ t u A := (cumulSpec0 typing Σ Γ Conv t u A).
Local Abbreviation rs := (rs (Σ := Σ)).
Local Abbreviation ltf := (ltf (Σ := Σ) decls tbd Ld).

(** Row hypotheses (W3i), as in [ValueTypedFam]. *)
Hypothesis hshape : forall r, ctor_shape_ok (Σ := Σ) decls tbd Ld r (mr_npars mr r) (mr_arity mr r).
Hypothesis hproj : forall p r, proj_ok decls tbd Ld (mr_rd mr) p r.
Hypothesis hiota : iota_ok (Σ := Σ) decls tbd Ld mr.


(** W1's machine-side hypotheses ([TypedNb]). *)
Variables (dA : gidx -> bool) (Ft : flags) (glob : gidx -> il).
Hypothesis HFt_d : forall g, f_delta F g = true -> f_delta Ft g = true.
Hypothesis HFt_r : forall t u, ired_nb (mr_rd mr) glob F t u -> ired_nb (mr_rd mr) glob Ft t u.
Hypothesis HdA : forall g, f_delta F g = false -> dA g = false.

Local Abbreviation twf := (ILLazyInv.twf_nb F dA Ft mr glob).
Local Abbreviation gtab_ok := (ILLazyInv.gtab_ok_nb F dA Ft mr glob).
Local Abbreviation eval := (eval F mr gr_none hk_none).
Local Abbreviation apply := (apply F mr gr_none hk_none).
Local Abbreviation whnf := (whnf F mr gr_none hk_none).

Local Abbreviation fam Γ := (vfam (Σ := Σ) decls tbd Ld Γ).
Local Abbreviation rows Γ := (vrows wfΣ hInj decls tbd Ld hNoBad F mr hshape hproj hiota Γ).

(** The typed global table at [Γ]. *)
Definition gtyped_at (Γ : context) (G : gtab) : Type := ILLazyTyped.gtyped (fam Γ) G.

Section AtGamma.
Context (Γ : context).

Theorem vt_eval n G t env args T R : gtab_ok G -> Forall twf env -> Forall twf args ->
  iclosed (length env) t = true -> ifix_ok t = true -> gtyped_at Γ G ->
  ceval Γ t env args T R -> eval n G t env args <> Tbot ->
  ∑ t', vty Γ (eval n G t env args) t' R × conv Γ T t' R.
Proof.
  intros hG he ha hc hf hGt h hn.
  exact (eval_typed_nb F dA Ft mr glob HFt_r (fam Γ) (rows Γ) n G t env args (T, R) hG he ha hc hf hGt h hn).
Qed.

Theorem vt_apply n G v args T R : gtab_ok G -> twf v -> Forall twf args -> gtyped_at Γ G ->
  capply Γ v args T R -> apply n G v args <> Tbot ->
  ∑ t', vty Γ (apply n G v args) t' R × conv Γ T t' R.
Proof.
  intros hG hv ha hGt h hn.
  exact (apply_typed_nb F dA Ft mr glob HFt_r (fam Γ) (rows Γ) n G v args (T, R) hG hv ha hGt
           (ap_of_capply decls tbd Ld Γ (x := (T, R)) h) hn).
Qed.

Theorem vt_whnf n G t env T R : gtab_ok G -> Forall twf env ->
  iclosed (length env) t = true -> ifix_ok t = true -> gtyped_at Γ G ->
  ceval Γ t env [] T R -> whnf n G t env <> Tbot ->
  ∑ t', vty Γ (whnf n G t env) t' R × conv Γ T t' R.
Proof.
  intros hG he hc hf hGt h hn.
  exact (whnf_typed_nb F dA Ft mr glob HFt_r (fam Γ) (rows Γ) n G t env (T, R) hG he hc hf hGt h hn).
Qed.

Theorem vt_force_val v t A : vty Γ v t A -> force_val v <> Tbot ->
  ∑ t', vty Γ (force_val v) t' A × conv Γ t t' A.
Proof.
  intros h hn.
  exact (force_val_typed F mr gr_none hk_none (fam Γ) (rows Γ) (t, A) v
           (val_of_vty_refl wfΣ hInj decls tbd Ld Γ (x := (t, A)) h) hn).
Qed.

(** ** The case/projection dispatch at a forced scrutinee (W3u-a)

    [ILLazyTyped.case_dispatch_typed_nb]/[proj_dispatch_typed_nb] at [vfam]/[vrows], with the
    [case_k]/[proj_k] premise built by [vr_case_k]/[vr_proj_k] from a typed [ccase]/[cproj]
    call at a reduct [T'] of the call's term [T] (W3-UNFOLD-PLAN, il2 item). The term [c] is a
    placeholder scrutinee: only the closedness side conditions of [Icase … c brs] mention it. *)

Theorem vt_case_dispatch n G ci pars pr c brs env args sc T R T' : gtab_ok G -> Forall twf env -> Forall twf args ->
  iclosed (length env) (Icase ci pars pr c brs) = true -> ifix_ok (Icase ci pars pr c brs) = true ->
  twf sc -> gtyped_at Γ G -> Σ ;;; Γ |- T : R -> rs Γ T T' ->
  ccase Γ ci pars pr c brs env sc args T' R -> tblock_ok sc ->
  case_dispatch F mr gr_none hk_none n G ci pars pr brs env args sc <> Tbot ->
  ∑ t', vty Γ (case_dispatch F mr gr_none hk_none n G ci pars pr brs env args sc) t' R × conv Γ T t' R.
Proof.
  intros hG he ha hc hf hsc hGt ht r hcc hb hn.
  exact (case_dispatch_typed_nb F dA Ft mr glob HFt_r (fam Γ) (rows Γ) n G ci pars pr c brs env args (T, R) sc
           hG hGt he ha hc hf hsc
           (vr_case_k wfΣ hInj decls tbd Ld F mr hiota Γ n G ci pars pr c brs env args (T, R) sc T' ht r hcc hb) hn).
Qed.

Theorem vt_proj_dispatch n G p args sc T R T' : gtab_ok G -> Forall twf args -> twf sc -> gtyped_at Γ G ->
  Σ ;;; Γ |- T : R -> rs Γ T T' -> cproj (Σ := Σ) decls tbd Ld Γ p sc args T' R ->
  proj_dispatch F mr gr_none hk_none n G p args sc <> Tbot ->
  ∑ t', vty Γ (proj_dispatch F mr gr_none hk_none n G p args sc) t' R × conv Γ T t' R.
Proof.
  intros hG ha hsc hGt ht r hc hn.
  exact (proj_dispatch_typed_nb F dA Ft mr glob HFt_r (fam Γ) (rows Γ) n G p args (T, R) sc
           hG hGt ha hsc (vr_proj_k wfΣ hInj decls tbd Ld F mr hproj Γ p args (T, R) sc T' ht r hc) hn).
Qed.

(** ** Suspensions (W3-PLAN §1.3) and [vclos] closures (R10) *)

Definition susp n G c env : tvalue :=
  Tthunk (None, c, env) (Thunk.delay (fun _ => whnf n G c env)).

Theorem vsusp_force_typed n G c env T0 R0 : gtab_ok G -> Forall twf env ->
  iclosed (length env) c = true -> ifix_ok c = true -> gtyped_at Γ G -> ceval Γ c env [] T0 R0 ->
  (whnf n G c env = Tbot) +
  ∑ t', vty Γ (whnf n G c env) t' R0 × (is_thunk (whnf n G c env) = false) × conv Γ T0 t' R0.
Proof.
  intros hG he hc hf hGt h.
  destruct (is_bot (whnf n G c env)) eqn:eb;
    [left; exact (ILLazySound.is_bot_true _ eb)|right; apply ILLazySound.is_bot_false in eb; rename eb into hn].
  destruct (vt_whnf n G c env T0 R0 hG he hc hf hGt h hn) as (t' & hv & cv).
  exists t'. split; [exact hv|split; [|exact cv]].
  destruct (ILLazySound.whnf_sound_nb F dA Ft mr glob HFt_r n G c env hG he hc hf hn) as (_ & hnt & _).
  destruct (whnf n G c env) eqn:E; try reflexivity. exfalso. destruct p as [[og p] e0]. exact (hnt _ _ eq_refl).
Qed.

Lemma vsusp_tk_ok n G c env : gtab_ok G -> Forall twf env ->
  iclosed (length env) c = true -> ifix_ok c = true -> gtyped_at Γ G ->
  ILLazyTyped.tk_ok (fam Γ) c env (Thunk.delay (fun _ => whnf n G c env)).
Proof.
  intros hG he hc hf hGt x h. rewrite Thunk.force_delay.
  destruct (vsusp_force_typed n G c env x.1 x.2 hG he hc hf hGt h) as [e|(t' & hv & hnt & cv)];
    [left; exact e|right]. split; [exists t'; split; [exact hv|exact cv]|exact hnt].
Qed.

Theorem vsusp_vty n G c env Δ s t0 A : gtab_ok G -> Forall twf env ->
  iclosed (length env) c = true -> ifix_ok c = true -> gtyped_at Γ G ->
  vtys Γ env s Δ -> code_at Γ #|Δ| c t0 -> Σ ;;; Γ ,,, Δ |- t0 : A ->
  vty Γ (susp n G c env) (subst0 s t0) (subst0 s A).
Proof.
  intros hG he hc hf hGt hs hcode ht. unfold susp.
  eapply (vty_thunk Σ decls tbd Ld); [exact hs|exact hcode|exact ht|]. rewrite Thunk.force_delay.
  exact (vsusp_force_typed n G c env _ _ hG he hc hf hGt (ceval_sub0 wfΣ hInj decls tbd Ld hs hcode ht)).
Defined.

(** W3b-5: [vsusp_vty] at any thunk forcing to the machine's run ([susp]'s thunk up to [Thunk.delay]). *)
Theorem vthunk_vty n G c env th Δ s t0 A : gtab_ok G -> Forall twf env ->
  iclosed (length env) c = true -> ifix_ok c = true -> gtyped_at Γ G -> Thunk.force th = whnf n G c env ->
  vtys Γ env s Δ -> code_at Γ #|Δ| c t0 -> Σ ;;; Γ ,,, Δ |- t0 : A ->
  vty Γ (Tthunk (None, c, env) th) (subst0 s t0) (subst0 s A).
Proof.
  intros hG he hc hf hGt Eth hs hcode ht.
  eapply (vty_thunk Σ decls tbd Ld); [exact hs|exact hcode|exact ht|]. rewrite Eth.
  exact (vsusp_force_typed n G c env _ _ hG he hc hf hGt (ceval_sub0 wfΣ hInj decls tbd Ld hs hcode ht)).
Defined.

(** R10: VGView's [vclos k c env = match k with 0 => vsusp c env | _ => Tclos (lams k (Iforce c)) env end],
    with [b := lams k (Iforce c)]: [b] is [Iforce c] at [k = 0] and a λ otherwise. *)
Theorem vclos_force_typed n G k c b env Δ s t0 A : gtab_ok G -> Forall twf env ->
  iclosed (length env) c = true -> ifix_ok c = true -> gtyped_at Γ G ->
  (k = 0 -> b = Iforce c) -> (k <> 0 -> is_lam b = true) ->
  vtys Γ env s Δ -> code_at Γ #|Δ| b t0 -> Σ ;;; Γ ,,, Δ |- t0 : A ->
  vty Γ (match k with 0 => susp n G c env | S _ => Tclos b env end) (subst0 s t0) (subst0 s A).
Proof.
  intros hG he hc hf hGt hb0 hbl hs hcode ht. destruct k as [|k].
  - rewrite (hb0 eq_refl) in hcode.
    exact (vsusp_vty n G c env Δ s t0 A hG he hc hf hGt hs (snd (code_unmark decls tbd Ld) hcode) ht).
  - exact (vty_clos Σ decls tbd Ld _ _ _ _ _ _ _ hs hcode (hbl ltac:(discriminate)) ht).
Qed.

End AtGamma.

(** ** The linked global table *)

(** [Hgcode] (corrected in W3i, WP-urp-w3i §3) ranges over the assumption extensions
    [Γ0 ,,, Δ] of the loaded context [Γ0]: over every [Γ] it is false at a [tRel], since
    the gcode of a hypothesis atom is the let-body of [Γ0]'s entry, and an arbitrary [Γ]
    need not carry that let.  This is ValueInstance's [vctx_ok] shape. *)
Variable gcode : gidx -> il.
Variable Γ0 : context.
Hypothesis Hgcode : forall Δ, Forall (fun d => decl_body d = None) Δ ->
  forall g t A, f_delta F g = true -> is_atom_term t = true ->
  code_at (Γ0 ,,, Δ) 0 (Iatom g) t -> Σ ;;; Γ0 ,,, Δ |- t : A ->
  ∑ t1, reds_nb Σ (Γ0 ,,, Δ) t t1 × code_at (Γ0 ,,, Δ) 0 (gcode g) t1.
Hypothesis HδInd : forall Γ g ind u, code_at Γ 0 (Iatom g) (tInd ind u []) -> f_delta F g = false.

Theorem vt_tlink Δ ng mfuel : Forall (fun d => decl_body d = None) Δ ->
  (forall g, gidx_to_nat g < ng -> f_delta F g = true ->
     strip (gcode g) = glob g /\ iscoped (gidx_of_nat ng) 0 (gcode g) = true) ->
  gtyped_at (Γ0 ,,, Δ) (tlink F mr gr_none hk_none gcode ng mfuel).
Proof.
  intros hΔ hcode. set (Γ := Γ0 ,,, Δ).
  apply (tlink_typed_nb F dA Ft mr glob HFt_d HFt_r HdA (fam Γ) (rows Γ) gcode ng mfuel hcode).
  - intros g p e th _ hd htk. split.
    + intros t A isat hc ht. destruct (Hgcode Δ hΔ g t A hd isat hc ht) as (t1 & r & hc1).
      pose proof (ht1 := snd (reds_nb_cumul wfΣ hInj ht r)).
      pose proof (he := ceval_closed decls tbd Ld hc1 ht1).
      exact (row_gslot wfΣ hInj decls tbd Ld isat hc ht r (tk_clause decls tbd Ld Γ htk he)).
    + intros ind u hc. rewrite (HδInd Γ g ind u hc) in hd. discriminate.
  - intros g _ hd. split.
    + intros t A _ hc ht. exact (row_atom_free wfΣ hInj decls tbd Ld hNoBad (ceval_closed decls tbd Ld hc ht)).
    + intros ind u _. reflexivity.
Qed.

End Main.
