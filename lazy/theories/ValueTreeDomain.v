(* Distributed under the terms of the MIT license. *)
(** * ValueTreeDomain.v — the driver's domain by [wf_tcalls] induction (WP-U7f3c phase 2, items (a), (b), (d))
    Gate [lazy/gates/WP-U7f3c.md], "Phase 2, domain induction".

    §1 [tres]: the results of a tree fragment of [ebody] (the [orec_graph]
       of a fragment that is not a call), and the [comp_domain] rules for
       [orec_bind], [bindO], [andT], [mapT].
    §2 THE INTERFACE to the op-domain packet (worktree [urp-u7f3g], file
       [ValueTreeOpsDomain.v]): the facts about the NON-driver calls of
       [drbody] this file uses, each a closed [Definition H_*_spec : Prop]
       (so it can be proved there and passed here).  They are the
       fuel-free versions of the existing reduct-form clauses
       ([VGReduct.whnf_red], [vunfold1_d_red1] + [upath_vview],
       [apply_red], [VGReductPlug.plug_red], [VGInject.inject_holds],
       [ValueTreeWit.CL_wit]): DOMAIN of the call or fragment plus the
       witness of every result.  STABLE: do not change without notice.
    §3 onwards: the induction. *)
From Stdlib Require Import List Arith Lia Relations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping PCUICCumulativitySpec PCUICSubslet.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.Template Require Ast TemplateBasicAst AstUtils.
From MetaRocq.SafeChecker Require TemplateConversion.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require Thunk ILLazyMachine.
From MetaRocq.Lazy Require EngineSpec LazyFront LazyEngine.
From MetaRocq.Lazy Require Import PartialLazy ValueCall VGTree ValueDriverTree ValueTreeEngine.
From MetaRocq.Lazy Require Import ValueSpec VGInstance VGInject VGReduct VGReductPlug.
From MetaRocq.Lazy Require VGDecl VGViewHolds ValueTreeMeasure ValueTreeTotal ValueTreeLazy.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
From MetaRocq.PCUIC Require Import PCUICAnnotatedCumulTyping PCUICClosedTyp PCUICWeakeningTyp.
From MetaRocq.PCUIC Require PCUICAlphaAdmissible PCUICConversionBoundary PCUICCaseInstantiation PCUICSigmaCalculus.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate PCUICNormalComplete PCUICNormalComparisonInduction.
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp.
From MetaRocq.SafeChecker Require TemplateElaborationCompleteness.
From MetaRocq.Lazy Require ValueTypedChain ValueTypedFrame ValueRep Red1aK Red1aKNoIdx Red1aKTyping ValueTreeCore Red1aOrdK ValueOrigin VGSteps.
From IL2 Require ILLazyInv ILLazyDecode ILDecode ILRed.
From MetaRocq.SafeChecker Require TemplateConversionSplitNeutrals PCUICConversionCongruence.
From MetaRocq.SafeChecker Require TemplateConversionSimulations TemplateConversionFoundations TemplateConversionAgreements.
From MetaRocq.LazyLegacy Require TemplateConversionAgreementsFuel TemplateConversionFoundationsFuel.
From MetaRocq.PCUIC Require PCUICAnnotatedSpine PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique.
From MetaRocq.PCUIC.Conversion Require PCUICComputationalNormalSound PCUICNormalSound.

Set Default Goal Selector "!".
Import ListNotations.
(* The load order changed with F2 (the tree no longer Requires the block), so a
   legacy file's global [Arguments existT [A] P x _] can win; restore the default. *)
#[local] Arguments existT {A P} _ _.

Module SB := ValueTreeLazy.NL.V.B.

(** ** 1. Results of tree fragments *)

Local Abbreviation G := (graph ebody).
Local Abbreviation Dom := (domain ebody).
Local Abbreviation CD := (comp_domain ebody).

(** [tres t v]: the fragment [t] of [ebody] answers [v] (every call on the
    way answering by [ebody]'s graph). *)
Inductive tres {C} : tree C -> C -> Prop :=
| tres_ret x : tres (o_ret x) x
| tres_rec x k v w : G x v -> tres (k v) w -> tres (o_rec x k) w
| tres_lazy m x k v w : G x v -> tres (k (Thunk.Thunk.pure v)) w -> tres (o_lazy m x k) w
| tres_tail x (e : eresult x = C) v w : G x v -> tres (o_ret (tcast e v)) w -> tres (o_tail x e) w.


(** ** 2. The interface: facts about the non-driver calls *)

Section Iface.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect}
  {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Context (Q : vprog).
(** The witness relation (LAZY_URP_NOFUEL §2.9 (3)): the Iface is stated for an
    arbitrary [wit]; the lazy root reads it at [ValueTreeGood.gwit Q] ([rwit Q]
    plus goodness of the value), the frozen [rwit] proofs at [rwit Q]. *)
Context (wit : context -> tvalue -> term -> Prop).
Local Abbreviation P := (strip_lazy Q).
Local Abbreviation rred := (rred (Σ := Σ)).
Local Abbreviation rred1 := (rred1 (Σ := Σ)).
(** The Iface's reduct relation at the machine-chain positions (W3-PLAN §1, W3d-1): [rredc], a chain
    and its conversion at the source's types ([ValueTypedChain]). *)
Local Abbreviation rredc := (ValueTypedChain.rredc (Σ := Σ)).
Local Abbreviation lvl := (LazyFront.front_level declarations).
Local Abbreviation canonQ Γ t := (ValueOrigin.canon (decls := declarations) (vtbd Q #|Γ|) (trans t)).
Local Abbreviation twfQ := (ILLazyInv.twf (vF Q) (ILRed.f_delta (vF Q)) (LazyFront.lp_F (vp_P Q))
  (LazyFront.lp_mr (vp_P Q)) (LazyFront.lp_glob (vp_P Q))).

(** A closure of [#|Δ|] binders over the body [b].  A closure value is
    context-free (its code and environment mention no context: [tdec] has
    none, the kernel's [FLambda (bd, e)] is applied wherever it sits), so
    its application conjunct holds at every assumption extension [Γ ,,, R]
    for the lifted body ([ValueDriverSoundE.case_lifts]'s shape; the op side
    proves it by one core lemma at an arbitrary context, [code_lift]).
    Applied at [Γ ,,, R] to witnesses [vs] of a substitution [rev ts] for
    [lift_context #|R| 0 Δ] it is defined and every answer is a witness of
    a reduct of [subst0 (rev ts) (lift #|R| #|Δ| b)]; applied to the fresh
    levels of [Δ] it is defined and every answer is a witness of a
    [red1a]-reduct of [b] ([ValueTreeWit.CL_wit]).  (WP-urp-u7v repair kept:
    the closure itself is NOT asked to witness the λ-nest.) *)
Definition clos_wit (Γ Δ : context) (cl : tvalue) (b : term) : Prop :=
  (forall R, assumptions R -> wf_local Σ (Γ ,,, R) ->
   forall vs ts, Forall2 (fun v t => wit (Γ ,,, R) v t) vs ts ->
   subslet Σ (Γ ,,, R) (List.rev ts) (lift_context #|R| 0 Δ) ->
   (exists C, ∥ typing Σ (Γ ,,, R) (subst0 (List.rev ts) (lift #|R| #|Δ| b)) C ∥) ->
   Dom (Capply P cl vs) /\
   forall w, G (Capply P cl vs) (Some w) ->
     exists r, wit (Γ ,,, R) w r /\
       rredc (Γ ,,, R) (subst0 (List.rev ts) (lift #|R| #|Δ| b)) r) /\
  (assumptions Δ -> wf_local Σ (Γ ,,, Δ) -> (exists B, ∥ typing Σ (Γ ,,, Δ) b B ∥) ->
   Dom (Capply P cl (vfresh_args Q #|Γ| Δ)) /\
   forall w, G (Capply P cl (vfresh_args Q #|Γ| Δ)) (Some w) ->
     exists r, wit (Γ ,,, Δ) w r /\ rredc (Γ ,,, Δ) b r).

(** The [R = []] instance: the pre-§2.11 application conjunct, verbatim. *)
Lemma clos_wit_app {Γ Δ cl b} : clos_wit Γ Δ cl b ->
  forall vs ts, Forall2 (fun v t => wit Γ v t) vs ts -> subslet Σ Γ (List.rev ts) Δ ->
  (exists C, ∥ typing Σ Γ (subst0 (List.rev ts) b) C ∥) ->
  Dom (Capply P cl vs) /\
  forall w, G (Capply P cl vs) (Some w) -> exists r, wit Γ w r /\ rredc Γ (subst0 (List.rev ts) b) r.
Proof.
  intros [h _] vs ts hw sl (C & [tC]).
  specialize (h [] (Forall_nil _) (typing_wf_local tC) vs ts hw).
  change #|@nil context_decl| with 0 in h. rewrite lift0_context, lift0_id in h.
  exact (h sl (ex_intro _ C (sq tC))).
Qed.

(** The codes of a case frame or case head built by the view on a stuck
    switch [(ci_c, pars_c, pr_c, brs_c, rho)]: the predicate closure carries
    the switch code ([VGSteps.case_code], what [plug_frame] re-runs on a new
    head), [rho] is well formed and decodes to [es], and the switch code on
    any scrutinee code is the canonical code of the PCUIC case node on that
    scrutinee ([ILLazyDecode.tda_switch]; let-agnostic: the ghost decoding
    reads no binder context).  The typed half (W3-PLUGX-PLAN P2) is the data of
    [ValueTyped.va_switch] for the parent switch atom: [rho] satisfies the
    values' invariant and is typed by a substitution [s] for some [Δ], under which
    the switch code (on some scrutinee code [c]) is the code of a typed term.
    (LAZY_URP_NOFUEL §2.10.) *)
Definition case_code_wit (Γ : context) (ci : case_info) (p : predicate term) (brs : list (branch term))
  (pred : tvalue) : Prop :=
  exists ci_c pars_c pr_c brs_c rho es,
    VGSteps.case_code pred = Some (ci_c, pars_c, pr_c, brs_c, rho) /\
    Forall twfQ rho /\ ILLazyDecode.tdecs rho es /\
    (forall x, ILDecode.switch_term es ci_c pars_c pr_c (canonQ Γ x) brs_c = canonQ Γ (tCase ci p x brs)) /\
    Forall (vtwf Q) rho /\
    ∥ ∑ c Δ s t0 T, ValueTyped.vtys Σ (vp_decls Q) (vtbd Q) (vL Q) Γ rho s Δ
        × ValueTyped.code_at (vp_decls Q) (vtbd Q) (vL Q) Γ #|Δ| (IL.Icase ci_c pars_c pr_c c brs_c) t0
        × typing Σ (Γ ,,, Δ) t0 T ∥.

(** [VGViewHolds.vcase_of] on exact witnesses, plus the frame's code. *)
Definition rcase_of (Γ : context) (ci : case_info) (p : predicate term) (brs : list (branch term))
  (mdecl : mutual_inductive_body) (idecl : one_inductive_body)
  (pars pinvs : list tvalue) (pred : tvalue) (brs' : list (list aname * tvalue)) : Prop :=
  Forall2 (fun v a => wit Γ v a) pars p.(pparams) /\
  Forall2 (fun v a => wit Γ v a) pinvs p.(pindices) /\
  clos_wit Γ (case_predicate_context ci.(ci_ind) mdecl idecl p) pred p.(preturn) /\
  #|brs'| = #|brs| /\
  (forall i names b br cdecl,
     nth_error brs' i = Some (names, b) -> nth_error brs i = Some br ->
     nth_error idecl.(ind_ctors) i = Some cdecl ->
     names = map decl_name br.(bcontext) /\
     clos_wit Γ (case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl) b br.(bbody)) /\
  case_code_wit Γ ci p brs pred.

(** [VGViewHolds.vframes_of] on exact witnesses (innermost frame first). *)
Inductive xframes_of (Γ : context) (x : term) : list (vframe tvalue) -> term -> Prop :=
| xfr_nil : xframes_of Γ x [] x
| xfr_app vs args K t :
    Forall2 (fun v a => wit Γ v a) vs (map aa_arg args) ->
    xframes_of Γ (mkApps x args) K t -> xframes_of Γ x (FApp vs :: K) t
| xfr_proj p u pars s K t :
    xframes_of Γ (tProj p u pars s x) K t -> xframes_of Γ x (FProj p :: K) t
| xfr_fix fixapp na sA sB A B f K t :
    wit Γ fixapp f ->
    xframes_of Γ (tApp na sA sB A B f x) K t -> xframes_of Γ x (FFix fixapp :: K) t
| xfr_case ci p brs mdecl idecl pars pinvs pred brs' K t :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    rcase_of Γ ci p brs mdecl idecl pars pinvs pred brs' ->
    xframes_of Γ (tCase ci p x brs) K t ->
    xframes_of Γ x (FCase ci p.(puinst) pars (Some pinvs) (map decl_name p.(pcontext)) pred brs' :: K) t.

(** [VGViewHolds.vblock_of] on exact witnesses. *)
Definition rblock_of (Γ : context) (mfix : list (aname * tvalue * nat * tvalue)) (mfix' : mfixpoint) : Prop :=
  #|mfix| = #|mfix'| /\
  forall i na ty ra b d,
    nth_error mfix i = Some (na, ty, ra, b) -> nth_error mfix' i = Some d ->
    na = d.(dname) /\ ra = d.(rarg) /\ wit Γ ty d.(dtype) /\ clos_wit Γ (fix_context mfix') b d.(dbody).

(** [VGViewHolds.vhead_of] on exact witnesses. *)
Inductive rhead_of (Γ : context) : term -> vhead tvalue -> Prop :=
| rho_sort s : rhead_of Γ (tSort s) (HSort s)
| rho_prod na sA sB A B dom cod :
    wit Γ dom A -> clos_wit Γ [vass na sA A] cod B ->
    rhead_of Γ (tProd na sA sB A B) (HProd na dom cod)
(** The λ head: its domain only.  The body closure is the λ value itself
    ([pspine_t]), witnessed by [head_wit]; applying it is [H_apply]'s matter
    (a curried λ applied to one argument is a pap, WP-urp-u7vw), and no row
    applies it: λ meets λ only under [Dcompare]'s Π-η on the values. *)
| rho_lambda na sA sB A B b dom body :
    wit Γ dom A ->
    rhead_of Γ (tLambda na sA sB A B b) (HLambda na dom body)
| rho_level l : l < #|Γ| -> rhead_of Γ (tRel (#|Γ| - 1 - l)) (HLevel l)
| rho_const c u : rhead_of Γ (tConst c u) (HConst c u)
| rho_cofix mfix mfix' idx : rblock_of Γ mfix mfix' -> rhead_of Γ (tCoFix mfix' idx) (HCoFix mfix idx)
| rho_case ci p c brs mdecl idecl pars pinvs pred cv brs' :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    rcase_of Γ ci p brs mdecl idecl pars pinvs pred brs' -> wit Γ cv c ->
    rhead_of Γ (tCase ci p c brs) (HCase ci p.(puinst) pars (Some pinvs) (map decl_name p.(pcontext)) pred cv brs').

(** A plug endpoint: typed, its leaves loaded (what [rwit] gives of the
    viewed witness; what [H_plug] reads of the term it plugs towards). *)
Definition endpoint_ok (Γ : context) (t : term) : Prop :=
  (exists T, ∥ typing Σ Γ t T ∥) /\
  Forall (vL Q #|Γ|) (LazyFront.leaves_at lvl declarations 0 (trans t)).

(** The head value of a view on a head [x] with frames [K]: [hv] witnesses
    [x0] reducing to [x] (a partial application witnesses the redex, [x] the
    λ its readback is; otherwise [x0 = x]), and [K] around [x0] is the
    viewed witness itself, [t0 = r], typed with loaded leaves — no let
    guard (FINDING 4 of WP-U7f3c/urp-u7f3r). *)
Definition head_wit (Γ : context) (hv : tvalue) (x : term) (K : list (vframe tvalue)) : Prop :=
  exists x0 t0, wit Γ hv x0 /\ rredc Γ x0 x /\ xframes_of Γ x0 K t0 /\ endpoint_ok Γ t0.

(** [VGViewHolds.vview_of] on exact witnesses: [t] is the frames [K]
    around a head [x] of the view's head; [hv] (the head value) is as
    [head_wit]. *)
Inductive rview_of (Γ : context) (t : term) : vhead tvalue -> list (vframe tvalue) -> tvalue -> Prop :=
| rvo_head x h K hv :
    rhead_of Γ x h -> head_wit Γ hv x K -> xframes_of Γ x K t ->
    rview_of Γ t h K hv
| rvo_ind i u args vs K hv :
    Forall2 (fun v a => wit Γ v a) vs args ->
    xframes_of Γ (tInd i u args) K t -> rview_of Γ t (HInd i u) (VGViewHolds.vapp_frame vs K) hv
| rvo_construct i k u args vs K hv :
    Forall2 (fun v a => wit Γ v a) vs args ->
    xframes_of Γ (tConstruct i k u args) K t -> rview_of Γ t (HConstruct i k u) (VGViewHolds.vapp_frame vs K) hv
| rvo_fix mfix mfix' idx K hv :
    rblock_of Γ mfix mfix' -> wit Γ hv (tFix mfix' idx) ->
    xframes_of Γ (tFix mfix' idx) K t -> endpoint_ok Γ t ->
    rview_of Γ t (HFix mfix idx) K hv.

(** A view of the weak head [w] read on the witness [r]: a reduct [r0] of
    [r] (the view may force a suspended head) is viewed exactly; the head
    value is [ot_head]'s.  [r0] is a plug endpoint (typed, its leaves
    loaded): the frames of the view around another head are plugged
    towards ([H_plug]) — the singleton step under any frames (D5 drop,
    LAZY_URP_NOFUEL §2.13; op side [ValueTreeGoodViewExact.XV]). *)
Definition view_wit (Γ : context) (w : tvalue) (r : term) (hK : vview) : Prop :=
  exists r0, rredc Γ r r0 /\ rview_of Γ r0 (fst hK) (snd hK) (phead_val P w) /\ endpoint_ok Γ r0.

(** **H_whnf** ([whnf_red]). *)
Definition H_whnf_spec : Prop :=
  forall Γ v r, wit Γ v r ->
    Dom (Cwhnf P v) /\ forall w, G (Cwhnf P v) (Some w) -> exists r', wit Γ w r' /\ rredc Γ r r'.

(** (ARCH-S: [H_whnf_idem_spec] deleted — no row re-takes the weak head of a weak head; [Dreduce]
    returns the weak head WITH its view, [PostC]'s [tres (pview_t P w) hK].) *)

(** **H_view** (the view of a weak head, read on any witness of it).  Premise on the [whnf] INPUT
    [v] (a witness at some context; urp-u7v5 [ValueTreeGoodViewWit.H_view_spec_false]: without it the
    spec is false at a nested thunk; coordinator's repair (b), urp-u7f3t). *)
Definition H_view_spec : Prop :=
  forall Γ v w r, (exists Γ' r', wit Γ' v r') -> G (Cwhnf P v) (Some w) -> wit Γ w r ->
    CD (pview_t P w) /\ forall hK, tres (pview_t P w) hK -> view_wit Γ w r hK.

(** **H_wit_lift** (weakening a witness under assumptions) and **H_fresh**
    (the fresh levels of [Δ] are witnesses of its variables). *)
Definition H_wit_lift_spec : Prop :=
  forall Γ Δ v r, wit Γ v r -> assumptions Δ -> wf_local Σ (Γ ,,, Δ) ->
    wit (Γ ,,, Δ) v (lift0 #|Δ| r).

Definition H_fresh_spec : Prop :=
  forall Γ Δ i, vctx_ok declarations Q Γ -> assumptions Δ -> wf_local Σ (Γ ,,, Δ) -> i < #|Δ| ->
    wit (Γ ,,, Δ) (vfresh Q (#|Γ| + i)) (tRel (#|Δ| - 1 - i)).

(** **H_unfold1** ([vunfold1_d_red], and [vunfold1_d_red1] + [upath_vview] on a flexible view).
    The reduct is an [rredc] (W3d-3: the head δ/fix step is non-block); the strictness clause is the
    chain half ([VGReduct.rred1a]: one [red1a] step then [reds_a], the measure's; GF-3 s4). *)
Definition H_unfold1_spec : Prop :=
  forall Γ w r, wit Γ w r ->
    Dom (Cunfold1 P w) /\
    forall w', G (Cunfold1 P w) (Some (Some w')) ->
      exists r', wit Γ w' r' /\ rredc Γ r r' /\
        (forall hK, tres (pview_t P w) hK -> vflex (fst hK) <> None -> VGReduct.rred1a (Σ := Σ) Γ r r').

(** **H_bare** (the D6 leaf's [vbare_t] on an assumption variable). *)
Definition H_bare_spec : Prop :=
  forall Γ v i d, wit Γ v (tRel i) -> nth_error Γ i = Some d -> d.(decl_body) = None ->
    Dom (Cwhnf P v) /\
    forall o, G (Cwhnf P v) o -> exists w, o = Some w /\ wit Γ w (tRel i) /\
      CD (pview_t P w) /\ (forall hK, tres (pview_t P w) hK -> hK = (HLevel (#|Γ| - 1 - i), [])) /\
      Dom (Cunfold1 P w) /\ (forall o', G (Cunfold1 P w) o' -> o' = Some None).

(** **H_apply** ([apply_red]). *)
Definition H_apply_spec : Prop :=
  forall Γ f args A v vs, typing Σ Γ (mkApps f args) A -> wit Γ v f ->
    Forall2 (fun v a => wit Γ v a) vs (map aa_arg args) ->
    Dom (Capply P v vs) /\
    forall v', G (Capply P v vs) (Some v') -> exists r', wit Γ v' r' /\ rredc Γ (mkApps f args) r'.

(** The values of the application and fixpoint frames are witnessed (what
    [ap_good] needs of a frame's [Eapply], WP-urp-u7w; implied by
    [xframes_of Γ x K t], lemma [xframes_frames_wit]). *)
Definition frames_wit (Γ : context) (K : list (vframe tvalue)) : Prop :=
  Forall (fun F => match F with
                   | FApp vs => Forall (fun v => exists a, wit Γ v a) vs
                   | FFix f => exists a, wit Γ f a
                   | _ => True end) K.

(** **H_plug** ([plug_red] on the view's own frames, let-bearing case frames
    included: [case_code_wit] gives the re-run code; WP-urp-u7v3 option (a),
    LAZY_URP_NOFUEL §2.10; [H_plug_dom_spec] is its [proj1] and is deleted). *)
Definition H_plug_spec : Prop :=
  forall Γ x K t h, xframes_of Γ x K t -> endpoint_ok Γ t -> wit Γ h x ->
    Dom (Cplug P K h) /\
    forall v', G (Cplug P K h) (Some v') -> exists r', wit Γ v' r' /\ rredc Γ t r'.

(** The injection environment: entry [i] a witness of [ts_i] itself (W3-PLAN §1, route (C): the
    kernel's closure carries the substitution, no reducts). *)
Definition env_wit (Γ : context) (env : list tvalue) (ts : list term) : Prop :=
  Forall2 (wit Γ) env ts.

(** **H_inject** ([inject_holds]): the injected value witnesses the kernel's closure term [subst0 ts t]
    itself (W3-PLAN §1 route (C); no reduct). *)
Definition H_inject_spec : Prop :=
  forall Γ env ts Ξ t T, vctx_ok declarations Q Γ -> env_wit Γ env ts ->
    subslet Σ Γ ts Ξ -> typing Σ (Γ ,,, Ξ) t T ->
    CD (pinject_t P #|Γ| env (trans t)) /\
    forall v, tres (pinject_t P #|Γ| env (trans t)) (Some v) -> wit Γ v (subst0 ts t).

(** **H_dinject**: a declaration injection whose code is the injection of
    [trans t] ([VGDecl.vdinject_tele], [vdinject_const], [vdinject_proj]). *)
Definition H_dinject_spec : Prop :=
  forall Γ rf j env ts Ξ t T,
    (forall d env', VGDecl.vdinject Q rf j d env' = VGInject.vinject Q d env' (trans t)) ->
    vctx_ok declarations Q Γ -> env_wit Γ env ts ->
    subslet Σ Γ ts Ξ -> typing Σ (Γ ,,, Ξ) t T ->
    CD (pdinject_t P rf j #|Γ| env) /\
    forall v, tres (pdinject_t P rf j #|Γ| env) (Some v) -> wit Γ v (subst0 ts t).

(** **H_tele** (LAZY_URP_NOFUEL §2.9 (4), for [Dneutral]'s [HInd]/[HConstruct]
    telescopes): on a viewed witness, [ot_tele] is the declaration's
    template telescope, and each entry's declaration injection is the
    injection of the entry's term (the premise of [H_dinject_spec]).  The
    constructor telescope takes the inductive too
    ([TemplateConversion.template_constructor_telescope i u md cd], as
    [VGDecl.vtele_ctor]). *)
Definition H_tele_spec : Prop :=
  forall Γ w r hK, wit Γ w r -> tres (pview_t P w) hK ->
    (forall i u, fst hK = HInd i u ->
       ot_tele otree P (DInd w) = option_map (fun '(md, id) => TemplateConversion.template_inductive_telescope u md id)
                                   (TemplateConversion.template_inductive (vp_decls Q) i) /\
       forall tel j decl, ot_tele otree P (DInd w) = Some tel -> nth_error tel j = Some decl ->
         forall d env, VGDecl.vdinject Q (DInd w) j d env = VGInject.vinject Q d env (decl_term decl)) /\
    (forall i k u, fst hK = HConstruct i k u ->
       ot_tele otree P (DCtor w) = option_map (fun '(md, cd) => TemplateConversion.template_constructor_telescope i u md cd)
                                   (TemplateConversion.template_constructor (vp_decls Q) i k) /\
       forall tel j decl, ot_tele otree P (DCtor w) = Some tel -> nth_error tel j = Some decl ->
         forall d env, VGDecl.vdinject Q (DCtor w) j d env = VGInject.vinject Q d env (decl_term decl)).

(** ******************************************************************
    **H_dconst** and **H_dproj** (WP-U7f3c phase 2, finding 3; added by
    the coordinator's decision of 2026-10-24, OPEN on the op side: the
    packet U7f3i′ discharges them TOGETHER WITH [H_tele]).  The analogues
    of [VGDecl.vdinject_const] and [VGDecl.vdinject_proj] (the fuelled
    [L.dinject_proj] of [ValueDriverSoundC.lv_frames_step]) on a viewed
    witness, read through the tree engine's [ot_decl_of]: the declaration
    the driver finds is the template environment's, and the declaration
    injection of the constant's type / the projection's type is the
    injection of that type (the premise of [H_dinject_spec]).  Used by
    [Dneutral]'s [HConst] head and [Dframes]'s [FProj] frames.
    ****************************************************************** *)
Definition H_dconst_spec : Prop :=
  forall Γ w r hK, wit Γ w r -> tres (pview_t P w) hK ->
    forall c u, fst hK = HConst c u ->
    forall k cb, ot_decl_of otree P w = Some (k, Ast.Env.ConstantDecl cb) ->
      TemplateConversion.template_lookup (vp_decls Q) c = Some (Ast.Env.ConstantDecl cb) /\
      forall d env, VGDecl.vdinject Q (DConstTy w) 0 d env =
                    VGInject.vinject Q d env (subst_instance u cb.(Ast.Env.cst_type)).

Definition H_dproj_spec : Prop :=
  forall Γ w r hK, wit Γ w r -> tres (pview_t P w) hK ->
    forall i u, fst hK = HInd i u ->
    forall md id, vdecl_ind_g (ot_decl_of otree P) w i = Some (md, id) ->
      TemplateConversion.template_inductive (vp_decls Q) i = Some (md, id) /\
      forall p pd, nth_error id.(Ast.Env.ind_projs) p = Some pd ->
      forall d env, VGDecl.vdinject Q (DProjTy w p) 0 d env =
                    VGInject.vinject Q d env (subst_instance u pd.(Ast.Env.proj_type)).

(** **H_dcons** (WP-U7f3c phase 2, urp-u7f3u; coordinator's decision of
    2026-10-24, OPEN on the op side, packet urp-u7op): the constructor-head
    analogue of [H_dproj_spec]'s first conjunct.  On a viewed witness whose
    head is a constructor of [i], the inductive declaration the driver reads
    through [ot_decl_of] ([vdecl_ind_g], as [veta_t]) is the template
    environment's (the fuelled [L.decl_of_eq] of
    [ValueDriverSoundB.veta_sound]).  Used by [veta_ok] (eta for records). *)
Definition H_dcons_spec : Prop :=
  forall Γ w r hK, wit Γ w r -> tres (pview_t P w) hK ->
    forall i k u, fst hK = HConstruct i k u ->
    forall md id, vdecl_ind_g (ot_decl_of otree P) w i = Some (md, id) ->
      TemplateConversion.template_inductive (vp_decls Q) i = Some (md, id).

(** **H_handle** (WP-U7f3c phase 2, urp-u7f3o; OPEN on the op side, with
    [H_tele]/[H_dconst]/[H_dproj]): the tree analogue of [VGDecl.vdecl_handle]
    ([ValueSpec.decl_handle], the fuelled [vsame_key]): two viewed values with
    the same declaration handle have equal head keys.  Read by [Dneutral]'s
    [vsame_g] shortcut ([HConst]/[HInd]/[HConstruct]). *)
Definition H_handle_spec : Prop :=
  forall Γ Γ' v w r r' h K h' K' n D D' k k',
    wit Γ v r -> wit Γ' w r' -> tres (pview_t P v) (h, K) -> tres (pview_t P w) (h', K') ->
    ot_decl_of otree P v = Some (n, D) -> ot_decl_of otree P w = Some (n, D') ->
    vhead_key h = Some k -> vhead_key h' = Some k' -> k = k'.

(** The driver's context of values against [Γ]: entry [i] of [Γv] (the
    type of de Bruijn index [i]) is a witness of a term convertible to
    [Γ]'s [i]-th type, lifted ([ValueDriverSound.vctx_ok]'s clause, on
    witnesses). *)
Definition ctx_wit (Γv : list tvalue) (Γ : context) : Prop :=
  forall i v decl, nth_error Γv i = Some v -> nth_error Γ i = Some decl ->
    exists T s, wit Γ v T /\ ∥ cumulSpec0 typing Σ Γ Conv (lift0 (S i) decl.(decl_type)) T (tSort s) ∥.

Definition ctx_rel (Γv : list tvalue) (Γ : context) : Prop :=
  #|Γv| = #|Γ| /\ vctx_ok declarations Q Γ /\ ∥ wf_local Σ Γ ∥ /\ ctx_wit Γv Γ.

(** **H_verdict** (the soundness of an accepted child, WP-U7f3c phase 2,
    "FINDING"): a [Dtypes] / [Dcompare] call answering [Some true] on
    witnesses accepted convertible witnesses.  Discharged for the lazy
    instance by transfer to the fuelled verdicts ([ValueTreeVerdict.v]). *)
Definition H_vtypes_spec (U : TemplateConversion.template_universe_comparison)
  (oracle : kername + nat -> kername + nat -> bool) : Prop :=
  forall m Γv Γ A B rA rB T, ctx_rel Γv Γ -> wit Γ A rA -> wit Γ B rB -> typing Σ Γ rA T ->
    G (Cdr U oracle m P (Dtypes Γv A B)) (Some true) -> ∥ cumulSpec0 typing Σ Γ Conv rA rB T ∥.

Definition H_vcompare_spec (U : TemplateConversion.template_universe_comparison)
  (oracle : kername + nat -> kername + nat -> bool) : Prop :=
  forall m Γv Γ vA s v1 v2 rA s' r1 r2, ctx_rel Γv Γ -> wit Γ vA rA -> typing Σ Γ rA (tSort s') ->
    Sort.is_sprop s = Sort.is_sprop s' -> wit Γ v1 r1 -> wit Γ v2 r2 -> typing Σ Γ r1 rA -> typing Σ Γ r2 rA ->
    G (Cdr U oracle m P (Dcompare Γv vA s v1 v2)) (Some true) -> ∥ cumulSpec0 typing Σ Γ Conv r1 r2 rA ∥.

End Iface.

(** ** 2b. Frames, syntactically (generic in [wit]; LAZY_URP_NOFUEL §2.13, D5 drop)

    The frames of a view around a head [x] are term contexts: the same
    frames around another head [y] ([xframes_swap]) keep the endpoint's
    frame leaves, and a [red1a_k] step (or [red1a] steps) of the head is
    one of the endpoint (the kernel's reduction under the evaluation
    context: [rk_app_l]/[rk_proj_c]/[rk_app_r]/[rk_case_scr]). *)
Section FramesSyn.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect}
  {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Context (Q : vprog) (wit : context -> tvalue -> term -> Prop).
Local Abbreviation LV Γ t := (Forall (vL Q #|Γ|) (LazyFront.leaves_at (LazyFront.front_level declarations) declarations 0 (trans t))).
Local Abbreviation xfr := (xframes_of (Σ := Σ) (declarations := declarations) Q wit).
Local Abbreviation rred := (rred (Σ := Σ)).

Lemma xframes_leaves_g {Γ x K t} : xfr Γ x K t -> LV Γ t -> LV Γ x.
Proof.
  induction 1 as [|x vs args K t hvs fo ih|x p u pars s K t fo ih|x fixapp na sA sB A B f K t hf fo ih
    |x ci p brs mdecl idecl pars pinvs pred brs' K t hd hc fo ih]; intros HL; [exact HL| | | |];
    specialize (ih HL); apply Forall_forall; intros l Hl; apply (proj1 (Forall_forall _ _) ih).
  - rewrite trans_mkApps, LazyReflect.lv_mkApps. apply in_app_iff. left. exact Hl.
  - cbn [trans]. rewrite LazyReflect.lv_proj. right; right. exact Hl.
  - cbn [trans]. rewrite LazyReflect.lv_mkApps. apply in_app_iff. right. cbn. rewrite app_nil_r. exact Hl.
  - cbn [trans]. rewrite LazyReflect.lv_case. right; right. rewrite !in_app_iff. auto 6.
Qed.

Lemma red1a_k_mkApps_l {Γ} args : forall a b, Red1aK.red1a_k Σ Γ a b -> Red1aK.red1a_k Σ Γ (mkApps a args) (mkApps b args).
Proof.
  induction args as [|[na sA sB A B y] args ih]; intros a b r; [exact r|].
  cbn [mkApps mkApp]. apply ih. exact (Red1aK.rk_app_l _ _ _ _ _ _ _ _ _ _ r).
Qed.

Lemma red1a_kn_mkApps_l {Γ} args : forall a b, Red1aNb.red1a_kn Σ Γ a b -> Red1aNb.red1a_kn Σ Γ (mkApps a args) (mkApps b args).
Proof.
  induction args as [|[na sA sB A B y] args ih]; intros a b r; [exact r|].
  cbn [mkApps mkApp]. apply ih. exact (Red1aNb.rkn_app_l _ _ _ _ _ _ _ _ _ _ r).
Qed.

Lemma red1a_mkApps_l_g {Γ} args : forall a b, EngineSpec.red1a Σ Γ a b -> EngineSpec.red1a Σ Γ (mkApps a args) (mkApps b args).
Proof.
  induction args as [|[na sA sB A B y] args ih]; intros a b r; [exact r|].
  cbn [mkApps mkApp]. apply ih. cbn. exact (EngineSpec.ra_app_l _ _ _ _ _ _ _ _ _ _ r).
Qed.

Lemma red1a_nb_mkApps_l_g {Γ} args : forall a b, Red1aNb.red1a_nb Σ Γ a b -> Red1aNb.red1a_nb Σ Γ (mkApps a args) (mkApps b args).
Proof.
  induction args as [|[na sA sB A B y] args ih]; intros a b r; [exact r|].
  cbn [mkApps mkApp]. apply ih. cbn. exact (Red1aNb.rn_app_l _ _ _ _ _ _ _ _ _ _ r).
Qed.

Lemma reds_cong_g {Γ} (C : term -> term) : (forall a b, Red1aNb.red1a_nb Σ Γ a b -> Red1aNb.red1a_nb Σ Γ (C a) (C b)) ->
  forall a b, rred Γ a b -> rred Γ (C a) (C b).
Proof.
  intros hC a b [r]. constructor. induction r as [t|t u w r _ IH]; [apply Red1aNb.rnb_refl|].
  exact (Red1aNb.rnb_step _ _ _ _ _ (hC _ _ r) IH).
Qed.

(** The same frames around another head. *)
Lemma xframes_swap {Γ x K t} : xfr Γ x K t -> forall y, exists t', xfr Γ y K t' /\
  (LV Γ t -> LV Γ y -> LV Γ t') /\
  (∥ Red1aK.red1a_k Σ Γ x y ∥ -> ∥ Red1aK.red1a_k Σ Γ t t' ∥) /\
  (rred Γ x y -> rred Γ t t').
Proof.
  induction 1 as [|x vs args K t hvs fo ih|x p u pars s K t fo ih|x fixapp na sA sB A B f K t hf fo ih
    |x ci p brs mdecl idecl pars pinvs pred brs' K t hd hc fo ih]; intros z.
  - exists z. split; [constructor|]. split; [intros _ h; exact h|]. split; intros h; exact h.
  - destruct (ih (mkApps z args)) as (t' & fo' & L' & K' & R').
    exists t'. split; [econstructor; eassumption|]. split; [|split].
    + intros LVt LVz. apply (L' LVt). pose proof (xframes_leaves_g fo LVt) as LVx.
      rewrite trans_mkApps, LazyReflect.lv_mkApps in LVx |- *. apply List.Forall_app in LVx as [_ LVa].
      apply (proj2 (List.Forall_app _ _ _)). split; assumption.
    + intros [r]. apply K'. constructor. exact (red1a_k_mkApps_l args _ _ r).
    + intros r. apply R'. exact (reds_cong_g (fun y => mkApps y args) (red1a_nb_mkApps_l_g args) _ _ r).
  - destruct (ih (tProj p u pars s z)) as (t' & fo' & L' & K' & R').
    exists t'. split; [econstructor; eassumption|]. split; [|split].
    + intros LVt LVz. apply (L' LVt). pose proof (xframes_leaves_g fo LVt) as LVx.
      cbn [trans] in LVx |- *. rewrite LazyReflect.lv_proj in LVx |- *.
      apply Forall_cons_iff in LVx as [l1 LVx]. apply Forall_cons_iff in LVx as [l2 _].
      constructor; [exact l1|]. constructor; [exact l2|exact LVz].
    + intros [r]. apply K'. constructor. exact (Red1aK.rk_proj_c _ _ _ _ _ _ _ _ r).
    + intros r. apply R'. exact (reds_cong_g (fun y => tProj p u pars s y) (fun a b r => Red1aNb.rn_proj_c _ _ _ _ _ _ _ _ r) _ _ r).
  - destruct (ih (tApp na sA sB A B f z)) as (t' & fo' & L' & K' & R').
    exists t'. split; [econstructor; eassumption|]. split; [|split].
    + intros LVt LVz. apply (L' LVt). pose proof (xframes_leaves_g fo LVt) as LVx.
      cbn [trans] in LVx |- *. rewrite LazyReflect.lv_mkApps in LVx |- *. cbn [map concat] in LVx |- *.
      rewrite app_nil_r in LVx |- *. apply List.Forall_app in LVx as [LVf _]. apply (proj2 (List.Forall_app _ _ _)). split; assumption.
    + intros [r]. apply K'. constructor. exact (Red1aK.rk_app_r _ _ _ _ _ _ _ _ _ _ r).
    + intros r. apply R'.
      exact (reds_cong_g (fun y => tApp na sA sB A B f y) (fun a b r => Red1aNb.rn_app_r _ _ _ _ _ _ _ _ _ _ r) _ _ r).
  - destruct (ih (tCase ci p z brs)) as (t' & fo' & L' & K' & R').
    exists t'. split; [econstructor; eassumption|]. split; [|split].
    + intros LVt LVz. apply (L' LVt). pose proof (xframes_leaves_g fo LVt) as LVx.
      cbn [trans] in LVx |- *. rewrite LazyReflect.lv_case in LVx |- *.
      rewrite Forall_forall in LVx, LVz |- *. intros l hl.
      destruct hl as [h|[h|h]]; [apply LVx; left; exact h|apply LVx; right; left; exact h|].
      rewrite !in_app_iff in h.
      destruct h as [h|[h|[h|[h|[h|h]]]]];
        try (apply LVx; right; right; rewrite !in_app_iff; tauto).
      exact (LVz l h).
    + intros [r]. apply K'. constructor. exact (Red1aK.rk_case_scr _ _ _ _ _ _ _ r).
    + intros r. apply R'.
      exact (reds_cong_g (fun y => tCase ci p y brs) (fun a b r => Red1aNb.rn_case_scr _ _ _ _ _ _ _ r) _ _ r).
Qed.

(** Two heads at once, the same frames around both (the singleton's [K[tCase] →rk_sing K[bbody] →* K[x1]]:
    one step, then reductions, along one and the same frame terms). *)
Lemma xframes_swap2 {Γ x K t} : xfr Γ x K t -> forall y z, exists ty tz, xfr Γ y K ty /\ xfr Γ z K tz /\
  (∥ Red1aNb.red1a_kn Σ Γ x y ∥ -> ∥ Red1aNb.red1a_kn Σ Γ t ty ∥) /\
  (rred Γ y z -> rred Γ ty tz) /\
  (wf Σ -> ValueTypedChain.rredc (Σ := Σ) Γ y z -> ValueTypedChain.rredc (Σ := Σ) Γ ty tz) /\
  (LV Γ t -> LV Γ z -> LV Γ tz).
Proof.
  induction 1 as [|x vs args K t hvs fo ih|x p u pars s K t fo ih|x fixapp na sA sB A B f K t hf fo ih
    |x ci p brs mdecl idecl pars pinvs pred brs' K t hd hc fo ih]; intros y z.
  - exists y, z. split; [constructor|]. split; [constructor|]. split; [intros h; exact h|]. split; [intros h; exact h|]. split; [intros _ h; exact h|].
    intros _ h; exact h.
  - destruct (ih (mkApps y args) (mkApps z args)) as (ty & tz & fy & fz & K' & R' & C' & L').
    exists ty, tz. split; [econstructor; eassumption|]. split; [econstructor; eassumption|]. split; [|split; [|split]].
    + intros [r]. apply K'. constructor. exact (red1a_kn_mkApps_l args _ _ r).
    + intros r. apply R'. exact (reds_cong_g (fun y => mkApps y args) (red1a_nb_mkApps_l_g args) _ _ r).
    + intros w r. apply (C' w). exact (ValueTypedFrame.rredc_mkApps_l w args r).
    + intros LVt LVz. apply (L' LVt). pose proof (xframes_leaves_g fo LVt) as LVx.
      rewrite trans_mkApps, LazyReflect.lv_mkApps in LVx |- *. apply List.Forall_app in LVx as [_ LVa].
      apply (proj2 (List.Forall_app _ _ _)). split; assumption.
  - destruct (ih (tProj p u pars s y) (tProj p u pars s z)) as (ty & tz & fy & fz & K' & R' & C' & L').
    exists ty, tz. split; [econstructor; eassumption|]. split; [econstructor; eassumption|]. split; [|split; [|split]].
    + intros [r]. apply K'. constructor. exact (Red1aNb.rkn_proj_c _ _ _ _ _ _ _ _ r).
    + intros r. apply R'. exact (reds_cong_g (fun y => tProj p u pars s y) (fun a b r => Red1aNb.rn_proj_c _ _ _ _ _ _ _ _ r) _ _ r).
    + intros w r. apply (C' w). exact (ValueTypedFrame.rredc_proj w r).
    + intros LVt LVz. apply (L' LVt). pose proof (xframes_leaves_g fo LVt) as LVx.
      cbn [trans] in LVx |- *. rewrite LazyReflect.lv_proj in LVx |- *.
      apply Forall_cons_iff in LVx as [l1 LVx]. apply Forall_cons_iff in LVx as [l2 _].
      constructor; [exact l1|]. constructor; [exact l2|exact LVz].
  - destruct (ih (tApp na sA sB A B f y) (tApp na sA sB A B f z)) as (ty & tz & fy & fz & K' & R' & C' & L').
    exists ty, tz. split; [econstructor; eassumption|]. split; [econstructor; eassumption|]. split; [|split; [|split]].
    + intros [r]. apply K'. constructor. exact (Red1aNb.rkn_app_r _ _ _ _ _ _ _ _ _ _ r).
    + intros r. apply R'.
      exact (reds_cong_g (fun y => tApp na sA sB A B f y) (fun a b r => Red1aNb.rn_app_r _ _ _ _ _ _ _ _ _ _ r) _ _ r).
    + intros w r. apply (C' w). exact (ValueTypedFrame.rredc_app_r w r).
    + intros LVt LVz. apply (L' LVt). pose proof (xframes_leaves_g fo LVt) as LVx.
      cbn [trans] in LVx |- *. rewrite LazyReflect.lv_mkApps in LVx |- *. cbn [map concat] in LVx |- *.
      rewrite app_nil_r in LVx |- *. apply List.Forall_app in LVx as [LVf _].
      apply (proj2 (List.Forall_app _ _ _)). split; assumption.
  - destruct (ih (tCase ci p y brs) (tCase ci p z brs)) as (ty & tz & fy & fz & K' & R' & C' & L').
    exists ty, tz. split; [econstructor; eassumption|]. split; [econstructor; eassumption|]. split; [|split; [|split]].
    + intros [r]. apply K'. constructor. exact (Red1aNb.rkn_case_scr _ _ _ _ _ _ _ r).
    + intros r. apply R'.
      exact (reds_cong_g (fun y => tCase ci p y brs) (fun a b r => Red1aNb.rn_case_scr _ _ _ _ _ _ _ r) _ _ r).
    + intros w r. apply (C' w). exact (ValueTypedFrame.rredc_case w r).
    + intros LVt LVz. apply (L' LVt). pose proof (xframes_leaves_g fo LVt) as LVx.
      cbn [trans] in LVx |- *. rewrite LazyReflect.lv_case in LVx |- *.
      rewrite Forall_forall in LVx, LVz |- *. intros l hl.
      destruct hl as [h|[h|h]]; [apply LVx; left; exact h|apply LVx; right; left; exact h|].
      rewrite !in_app_iff in h.
      destruct h as [h|[h|[h|[h|[h|h]]]]];
        try (apply LVx; right; right; rewrite !in_app_iff; tauto).
      exact (LVz l h).
Qed.

(** The frames as a term context (WP-Q Q5: the quotient step reduces the matched node INSIDE the
    eliminator spine, then steps the spine, then reduces the reduct, all under the view's outer frames
    [K']; one and the same context [C] carries the three, [xframes_swap]'s existential would not). *)
Lemma xframes_ctx {Γ x K t} : xfr Γ x K t -> exists C : term -> term, t = C x /\
  (forall y, xfr Γ y K (C y)) /\
  (forall a b, ∥ Red1aNb.red1a_kn Σ Γ a b ∥ -> ∥ Red1aNb.red1a_kn Σ Γ (C a) (C b) ∥) /\
  (forall a b, ∥ Red1aNb.red1a_nb Σ Γ a b ∥ -> ∥ Red1aNb.red1a_nb Σ Γ (C a) (C b) ∥) /\
  (wf Σ -> forall a b, ValueTypedChain.rredc (Σ := Σ) Γ a b -> ValueTypedChain.rredc (Σ := Σ) Γ (C a) (C b)) /\
  (forall y, LV Γ t -> LV Γ y -> LV Γ (C y)).
Proof.
  induction 1 as [|x vs args K t hvs fo ih|x p u pars s K t fo ih|x fixapp na sA sB A B f K t hf fo ih
    |x ci p brs mdecl idecl pars pinvs pred brs' K t hd hc fo ih].
  - exists (fun y => y). split; [reflexivity|]. split; [intros y; constructor|]. split; [auto|]. split; [auto|]. split; [intros _ a b h; exact h|].
    intros y _ h; exact h.
  - destruct ih as (C & -> & fC & kC & rC & cC & lC).
    exists (fun y => C (mkApps y args)). split; [reflexivity|]. split; [|split; [|split; [|split]]].
    + intros y. econstructor; [exact hvs|exact (fC _)].
    + intros a b [r]. exact (kC _ _ (sq (red1a_kn_mkApps_l args _ _ r))).
    + intros a b [r]. exact (rC _ _ (sq (red1a_nb_mkApps_l_g args _ _ r))).
    + intros w a b r. exact (cC w _ _ (ValueTypedFrame.rredc_mkApps_l w args r)).
    + intros y LVt LVy. apply (lC _ LVt). pose proof (xframes_leaves_g fo LVt) as LVx.
      rewrite trans_mkApps, LazyReflect.lv_mkApps in LVx |- *. apply List.Forall_app in LVx as [_ LVa].
      apply (proj2 (List.Forall_app _ _ _)). split; assumption.
  - destruct ih as (C & -> & fC & kC & rC & cC & lC).
    exists (fun y => C (tProj p u pars s y)). split; [reflexivity|]. split; [|split; [|split; [|split]]].
    + intros y. econstructor. exact (fC _).
    + intros a b [r]. exact (kC _ _ (sq (Red1aNb.rkn_proj_c _ _ _ _ _ _ _ _ r))).
    + intros a b [r]. exact (rC _ _ (sq (Red1aNb.rn_proj_c _ _ _ _ _ _ _ _ r))).
    + intros w a b r. exact (cC w _ _ (ValueTypedFrame.rredc_proj w r)).
    + intros y LVt LVy. apply (lC _ LVt). pose proof (xframes_leaves_g fo LVt) as LVx.
      cbn [trans] in LVx |- *. rewrite LazyReflect.lv_proj in LVx |- *.
      apply Forall_cons_iff in LVx as [l1 LVx]. apply Forall_cons_iff in LVx as [l2 _].
      constructor; [exact l1|]. constructor; [exact l2|exact LVy].
  - destruct ih as (C & -> & fC & kC & rC & cC & lC).
    exists (fun y => C (tApp na sA sB A B f y)). split; [reflexivity|]. split; [|split; [|split; [|split]]].
    + intros y. econstructor; [exact hf|exact (fC _)].
    + intros a b [r]. exact (kC _ _ (sq (Red1aNb.rkn_app_r _ _ _ _ _ _ _ _ _ _ r))).
    + intros a b [r]. exact (rC _ _ (sq (Red1aNb.rn_app_r _ _ _ _ _ _ _ _ _ _ r))).
    + intros w a b r. exact (cC w _ _ (ValueTypedFrame.rredc_app_r w r)).
    + intros y LVt LVy. apply (lC _ LVt). pose proof (xframes_leaves_g fo LVt) as LVx.
      cbn [trans] in LVx |- *. rewrite LazyReflect.lv_mkApps in LVx |- *. cbn [map concat] in LVx |- *.
      rewrite app_nil_r in LVx |- *. apply List.Forall_app in LVx as [LVf _].
      apply (proj2 (List.Forall_app _ _ _)). split; assumption.
  - destruct ih as (C & -> & fC & kC & rC & cC & lC).
    exists (fun y => C (tCase ci p y brs)). split; [reflexivity|]. split; [|split; [|split; [|split]]].
    + intros y. econstructor; [exact hd|exact hc|exact (fC _)].
    + intros a b [r]. exact (kC _ _ (sq (Red1aNb.rkn_case_scr _ _ _ _ _ _ _ r))).
    + intros a b [r]. exact (rC _ _ (sq (Red1aNb.rn_case_scr _ _ _ _ _ _ _ r))).
    + intros w a b r. exact (cC w _ _ (ValueTypedFrame.rredc_case w r)).
    + intros y LVt LVy. apply (lC _ LVt). pose proof (xframes_leaves_g fo LVt) as LVx.
      cbn [trans] in LVx |- *. rewrite LazyReflect.lv_case in LVx |- *.
      rewrite Forall_forall in LVx, LVy |- *. intros l hl.
      destruct hl as [h|[h|h]]; [apply LVx; left; exact h|apply LVx; right; left; exact h|].
      rewrite !in_app_iff in h.
      destruct h as [h|[h|[h|[h|[h|h]]]]];
        try (apply LVx; right; right; rewrite !in_app_iff; tauto).
      exact (LVy l h).
Qed.

(** A frame stack around a variable is empty of non-application frames: the head is the variable. *)
Lemma mkApps_rel_inv x : forall args i, mkApps x args = tRel i -> x = tRel i.
Proof.
  intros args. induction args as [|a args ih] in x |- *; intros i e; [exact e|].
  cbn in e. pose proof (ih _ _ e) as e'. unfold mkApp in e'. discriminate e'.
Qed.

Lemma xframes_rel_inv {Γ x K t} : xfr Γ x K t -> forall i, t = tRel i -> x = tRel i.
Proof.
  induction 1 as [|x vs args K t hvs fo ih|x p u pars s K t fo ih|x fixapp na sA sB A B f K t hf fo ih
    |x ci p brs mdecl idecl pars pinvs pred brs' K t hd hc fo ih]; intros i e.
  - exact e.
  - exact (mkApps_rel_inv _ _ _ (ih i e)).
  - discriminate (ih i e).
  - discriminate (ih i e).
  - discriminate (ih i e).
Qed.

(** Splitting a frame stack. *)
Lemma xframes_app_split {Γ} : forall K1 K2 x t, xfr Γ x (K1 ++ K2) t -> exists y, xfr Γ x K1 y /\ xfr Γ y K2 t.
Proof.
  induction K1 as [|F K1 ih]; intros K2 x t h; [exists x; split; [constructor|exact h]|].
  cbn in h. inversion h; subst;
    match goal with H : xfr Γ _ (K1 ++ K2) t |- _ => destruct (ih _ _ _ H) as (y & f1 & f2) end;
    exists y; (split; [econstructor; eassumption|exact f2]).
Qed.

End FramesSyn.

(** The op facts that read [wit] in premises only hold for a smaller witness
    relation (the frozen [rwit] proofs give the [gwit] readings). *)
Section IfaceSub.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect}
  {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Context (Q : vprog) (wit wit' : context -> tvalue -> term -> Prop) (sub : forall Γ v r, wit Γ v r -> wit' Γ v r).

Lemma H_tele_sub : H_tele_spec Q wit' -> H_tele_spec Q wit.
Proof. intros h Γ w r hK hw. exact (h Γ w r hK (sub _ _ _ hw)). Qed.
Lemma H_dconst_sub : H_dconst_spec Q wit' -> H_dconst_spec Q wit.
Proof. intros h Γ w r hK hw. exact (h Γ w r hK (sub _ _ _ hw)). Qed.
Lemma H_dproj_sub : H_dproj_spec Q wit' -> H_dproj_spec Q wit.
Proof. intros h Γ w r hK hw. exact (h Γ w r hK (sub _ _ _ hw)). Qed.
Lemma H_dcons_sub : H_dcons_spec Q wit' -> H_dcons_spec Q wit.
Proof. intros h Γ w r hK hw. exact (h Γ w r hK (sub _ _ _ hw)). Qed.
Lemma H_handle_sub : H_handle_spec Q wit' -> H_handle_spec Q wit.
Proof. intros h Γ Γ' v w r r' hd K h' K' n D D' k k' hv hw. exact (h Γ Γ' v w r r' hd K h' K' n D D' k k' (sub _ _ _ hv) (sub _ _ _ hw)). Qed.

Lemma ctx_rel_sub Γv Γ : ctx_rel (Σ := Σ) (declarations := declarations) Q wit Γv Γ ->
  ctx_rel (Σ := Σ) (declarations := declarations) Q wit' Γv Γ.
Proof.
  intros (h1 & h2 & h3 & h4). split; [exact h1|]. split; [exact h2|]. split; [exact h3|].
  intros i v decl e1 e2. destruct (h4 i v decl e1 e2) as (T & s & hw & hc). exists T, s. split; [exact (sub _ _ _ hw)|exact hc].
Qed.

Lemma H_vtypes_sub U oracle : H_vtypes_spec (Σ := Σ) (declarations := declarations) Q wit' U oracle ->
  H_vtypes_spec (Σ := Σ) (declarations := declarations) Q wit U oracle.
Proof.
  intros h m Γv Γ A B rA rB T hc hA hB. exact (h m Γv Γ A B rA rB T (ctx_rel_sub Γv Γ hc) (sub _ _ _ hA) (sub _ _ _ hB)).
Qed.

Lemma H_vcompare_sub U oracle : H_vcompare_spec (Σ := Σ) (declarations := declarations) Q wit' U oracle ->
  H_vcompare_spec (Σ := Σ) (declarations := declarations) Q wit U oracle.
Proof.
  intros h m Γv Γ vA s v1 v2 rA s' r1 r2 hc hA tA es h1 h2.
  exact (h m Γv Γ vA s v1 v2 rA s' r1 r2 (ctx_rel_sub Γv Γ hc) (sub _ _ _ hA) tA es (sub _ _ _ h1) (sub _ _ _ h2)).
Qed.

End IfaceSub.

(** ** 1b. Rules for [tres] and [comp_domain] *)

Section Rules.

Lemma tres_of_graph {a} (o : tree (eresult a)) v : orec_graph ebody o v -> tres o v.
Proof.
  induction 1; [constructor|econstructor; eauto|econstructor; eauto|eapply tres_tail; eauto].
Qed.

Lemma tres_dr {U oracle m P c v} : G (Cdr U oracle m P c) v -> tres (drbody otree U oracle m P c) v.
Proof. intros h. exact (tres_of_graph _ _ h). Qed.

Lemma dom_dr U oracle m P c : CD (drbody otree U oracle m P c) -> Dom (Cdr U oracle m P c).
Proof. intros h. apply compute_domain. exact h. Qed.

Lemma tres_ret_inv {C} (x w : C) : tres (o_ret x) w -> x = w.
Proof.
  intros e. refine (match e in tres t r return match t with o_ret x => x = r | _ => True end with
    tres_ret _ => eq_refl | _ => I end).
Qed.

Lemma tres_rec_inv {C} x (k : eresult x -> tree C) w : tres (o_rec x k) w -> exists v, G x v /\ tres (k v) w.
Proof.
  intros e. refine (match e in tres t r return
    match t with o_rec x k => exists v, G x v /\ tres (k v) r | _ => True end with
    tres_rec _ _ _ _ h1 h2 => ex_intro _ _ (conj h1 h2) | _ => I end).
Qed.

Lemma tres_lazy_inv {C} m x (k : Thunk.Thunk.thunk (eresult x) -> tree C) w :
  tres (o_lazy m x k) w -> exists v, G x v /\ tres (k (Thunk.Thunk.pure v)) w.
Proof.
  intros e. refine (match e in tres t r return
    match t with o_lazy _ x k => exists v, G x v /\ tres (k (Thunk.Thunk.pure v)) r | _ => True end with
    tres_lazy _ _ _ _ _ h1 h2 => ex_intro _ _ (conj h1 h2) | _ => I end).
Qed.

Lemma tres_tail_inv {C} x (e : eresult x = C) w : tres (o_tail x e) w -> exists v, G x v /\ tcast e v = w.
Proof.
  intros h. refine (match h in tres t r return
    match t with o_tail x e => exists v, G x v /\ tcast e v = r | _ => True end with
    tres_tail _ _ _ _ h1 h2 => ex_intro _ _ (conj h1 (tres_ret_inv _ _ h2)) | _ => I end).
Qed.

Lemma tres_bind {C D} (t : tree C) (k : C -> tree D) w :
  tres (orec_bind t k) w -> exists v, tres t v /\ tres (k v) w.
Proof.
  induction t as [x|x k' IH|m x k' IH|x e] in w |- *; cbn.
  - intros h. exists x. split; [constructor|exact h].
  - intros h. destruct (tres_rec_inv _ _ _ h) as (v & hv & hk).
    destruct (IH v w hk) as (v' & h1 & h2). exists v'. split; [econstructor; eauto|exact h2].
  - intros h. destruct (tres_lazy_inv _ _ _ _ h) as (v & hv & hk).
    destruct (IH _ w hk) as (v' & h1 & h2). exists v'. split; [econstructor; eauto|exact h2].
  - intros h. destruct (tres_rec_inv _ _ _ h) as (v & hv & hk).
    exists (tcast e v). split; [eapply tres_tail; [exact hv|constructor]|exact hk].
Qed.

Lemma cd_bind {C D} (t : tree C) (k : C -> tree D) :
  CD t -> (forall v, tres t v -> CD (k v)) -> CD (orec_bind t k).
Proof.
  induction t as [x|x k' IH|m x k' IH|x e]; cbn.
  - intros _ h. apply h. constructor.
  - intros [hd hk] h. split; [exact hd|]. intros v hv. apply IH; [exact (hk v hv)|].
    intros w hw. apply h. econstructor; eauto.
  - intros [hd hk] h. split; [exact hd|]. intros v hv. apply IH; [exact (hk v hv)|].
    intros w hw. apply h. econstructor; eauto.
  - intros [hd _] h. split; [exact hd|]. intros v hv. apply h.
    eapply tres_tail; [exact hv|constructor].
Qed.

Lemma cd_rec x {C} (k : eresult x -> tree C) : Dom x -> (forall v, G x v -> CD (k v)) -> CD (o_rec x k).
Proof. intros h1 h2. split; assumption. Qed.

Lemma cd_bindO {X Y} (t : tree (option X)) (k : X -> tree (option Y)) :
  CD t -> (forall x, tres t (Some x) -> CD (k x)) -> CD (bindO t k).
Proof.
  intros h1 h2. apply cd_bind; [exact h1|]. intros [x|] hx; [exact (h2 x hx)|exact I].
Qed.

Lemma tres_bindO {X Y} (t : tree (option X)) (k : X -> tree (option Y)) w :
  tres (bindO t k) (Some w) -> exists x, tres t (Some x) /\ tres (k x) (Some w).
Proof.
  intros h. destruct (tres_bind _ _ _ h) as ([x|] & h1 & h2); [eauto|].
  apply tres_ret_inv in h2. discriminate.
Qed.

Lemma tres_det {C} (t : tree C) v w : tres t v -> tres t w -> v = w.
Proof.
  intros h. revert w. induction h as [x|x k v0 w0 hg _ IH|m x k v0 w0 hg _ IH|x e v0 w0 hg h0 _]; intros w' h'.
  - exact (tres_ret_inv _ _ h').
  - destruct (tres_rec_inv _ _ _ h') as (v1 & h1 & h2).
    assert (v0 = v1) as <- by (eapply graph_functional; eassumption). exact (IH _ h2).
  - destruct (tres_lazy_inv _ _ _ _ h') as (v1 & h1 & h2).
    assert (v0 = v1) as <- by (eapply graph_functional; eassumption). exact (IH _ h2).
  - destruct (tres_tail_inv _ _ _ h') as (v1 & h1 & <-).
    assert (v0 = v1) as <- by (eapply graph_functional; eassumption).
    exact (eq_sym (tres_ret_inv _ _ h0)).
Qed.

Lemma tres_andT_true (a : tree (option bool)) (b : unit -> tree (option bool)) :
  tres (andT a b) (Some true) -> tres a (Some true) /\ tres (b tt) (Some true).
Proof.
  intros h. destruct (tres_bind _ _ _ h) as (x & h1 & h2).
  destruct x as [[|]|]; cbn in h2; [split; assumption|apply tres_ret_inv in h2; discriminate|apply tres_ret_inv in h2; discriminate].
Qed.

Lemma cd_andT (a : tree (option bool)) (b : unit -> tree (option bool)) :
  CD a -> (tres a (Some true) -> CD (b tt)) -> CD (andT a b).
Proof.
  intros h1 h2. apply cd_bind; [exact h1|]. intros [[|]|] hx; cbn; [exact (h2 hx)|exact I|exact I].
Qed.

Lemma cd_whnfT {Y} P v (k : tvalue -> tree (option Y)) :
  Dom (Cwhnf P v) -> (forall w, G (Cwhnf P v) (Some w) -> CD (k w)) -> CD (whnfT P v k).
Proof. intros h1 h2. split; [exact h1|]. intros [w|] hw; [exact (h2 w hw)|exact I]. Qed.

Lemma cd_applyT {Y} P v vs (k : tvalue -> tree (option Y)) :
  Dom (Capply P v vs) -> (forall w, G (Capply P v vs) (Some w) -> CD (k w)) -> CD (applyT P v vs k).
Proof. intros h1 h2. split; [exact h1|]. intros [w|] hw; [exact (h2 w hw)|exact I]. Qed.

Lemma cd_plugT {Y} P K h (k : tvalue -> tree (option Y)) :
  Dom (Cplug P K h) -> (forall w, G (Cplug P K h) (Some w) -> CD (k w)) -> CD (plugT P K h k).
Proof. intros h1 h2. split; [exact h1|]. intros [w|] hw; [exact (h2 w hw)|exact I]. Qed.

End Rules.

(** ** 2b. A witness reads back to a held reduct *)

Section Held.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect}
  {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).
Hypothesis hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ.

(** A witness [r] of [v] at a type [B] gives a held term [u] convertible to
    [r] at [B]: [rwit_retype] gives a typed witness [r'] of [v] convertible
    to [r], and [holds_of_vty] its readback, held and convertible to [r']
    (W3-HOLDS-PLAN R-H4: the decoupled [rwit] carries no chain to the
    readback, only the conversion). *)
Theorem holds_of_rwit {Q Γ v r B} : rwit (Σ := Σ) (declarations := declarations) Q Γ v r -> typing Σ Γ r B ->
  exists u, vholds Σ declarations Q Γ v u /\ ∥ cumulSpec0 typing Σ Γ Conv r u B ∥.
Proof.
  intros Hr hB. pose proof Hr as (Hc & Hw & _). pose proof HS as (wfΣ & _).
  destruct (VGReduct.rwit_retype HS hNorm Hr hB) as [(r' & h & cr)].
  destruct (VGInstance.holds_of_vty HS Q Γ v r' B Hc (typing_wf_local hB) Hw h) as [(u & hu & c2)].
  exists u. split; [exact hu|]. constructor.
  exact (cumul_Trans typing Σ Γ Conv _ _ _ B (wf_local_closed_context (typing_wf_local hB)) (cr B hB) c2).
Qed.

End Held.

(** ** 3. The induction: section hypotheses = the interface above *)

Section Domain.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect}
  {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).
Hypothesis sn : Red1aK.SN_k Σ.
Hypothesis hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ.
Hypothesis hComparison : PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ.
(** The neutral injectivity [red1a_k]'s subject reduction reads (the
    quotient reducts' retyping), a component of [hComparison]. *)
#[local] Instance domain_heads : LazyHeads Σ :=
  Build_LazyHeads _ _ _ (PCUICNormalComparisonInduction.comparison_neutral_injectivity hComparison).
Context (Q : vprog).
(** The witness relation (LAZY_URP_NOFUEL §2.9 (3)): an [rwit] whose extra
    content depends on the value and the context's LENGTH only (the lazy root
    instantiates it at [ValueTreeGood.gwit Q] = [rwit Q] plus [good Q] at
    [lp_ng + #|Γ|]; [rwit Q] itself also qualifies). *)
Context (wit : context -> tvalue -> term -> Prop).
Hypothesis wit_rwit : forall Γ v r, wit Γ v r -> rwit (Σ := Σ) (declarations := declarations) Q Γ v r.
Hypothesis wit_retype : forall Γ Γ' v r r', #|Γ'| = #|Γ| -> wit Γ v r ->
  rwit (Σ := Σ) (declarations := declarations) Q Γ' v r' -> wit Γ' v r'.
Hypotheses (H_whnf : H_whnf_spec (Σ := Σ) Q wit)
  (H_view : H_view_spec (Σ := Σ) (declarations := declarations) Q wit)
  (H_wit_lift : H_wit_lift_spec (Σ := Σ) wit)
  (H_fresh : H_fresh_spec (Σ := Σ) (declarations := declarations) Q wit)
  (H_unfold1 : H_unfold1_spec (Σ := Σ) Q wit)
  (H_bare : H_bare_spec Q wit)
  (H_apply : H_apply_spec (Σ := Σ) Q wit)
  (H_plug : H_plug_spec (Σ := Σ) (declarations := declarations) Q wit)
  (H_inject : H_inject_spec (Σ := Σ) (declarations := declarations) Q wit)
  (H_dinject : H_dinject_spec (Σ := Σ) (declarations := declarations) Q wit).


Lemma wfΣ : wf Σ.
Proof. destruct HS as (h & _ & _). exact h. Qed.
Lemma hInj : Property1 Σ.
Proof. destruct HS as (_ & h & _). exact h. Qed.

Local Abbreviation P := (strip_lazy Q).
Local Abbreviation rred := (rred (Σ := Σ)).
Local Abbreviation rred1 := (rred1 (Σ := Σ)).
Local Abbreviation rredc := (ValueTypedChain.rredc (Σ := Σ)).
Local Abbreviation celt := (ValueTreeMeasure.cel Σ).
Local Abbreviation oele := (ValueTreeMeasure.oele (Σ := Σ)).
Local Abbreviation oelt := (ValueTreeMeasure.oelt (Σ := Σ)).

Definition wit_rtyped {Γ v r} (h : wit Γ v r) := rwit_typed (wit_rwit Γ v r h).
Definition wit_rctx {Γ v r} (h : wit Γ v r) := rwit_ctx (wit_rwit Γ v r h).
Definition holds_of_wit {Γ v r B} (h : wit Γ v r) := holds_of_rwit HS hNorm (B := B) (wit_rwit Γ v r h).

Lemma wit_typed Γ v r : wit Γ v r -> Red1aOrdK.ctyped (Σ := Σ) (Γ, r).
Proof. intros h. destruct (wit_rtyped h) as [[B hB]]. constructor. exists B. exact hB. Qed.

(** The η-set of a subterm under [n] binders: above the shifted [E]
    ([ValueTreeMeasure.sub_oelt]'s premise). *)
Definition Esub (n : nat) (E E' : nat -> bool) : Prop := forall i, Red1aOrdK.Eshift n E i = true -> E' i = true.

Lemma Esub_same (Γ : context) E : Esub (#|Γ| - #|Γ|) E E.
Proof. rewrite Nat.sub_diag. intros i. unfold Red1aOrdK.Eshift. cbn. now rewrite Nat.sub_0_r. Qed.

Lemma Esub_app (Γ Δ : context) E : Esub (#|Γ ,,, Δ| - #|Γ|) E (Red1aOrdK.Eshift #|Δ| E).
Proof. rewrite app_context_length, Nat.add_sub. intros i h; exact h. Qed.

Lemma Esub_eta (Γ : context) d E : Esub (#|Γ ,, d| - #|Γ|) E (ValueTreeCore.Eη E).
Proof. cbn. replace (S #|Γ| - #|Γ|) with 1 by lia. exact (Red1aOrdK.Eshift1_eta E). Qed.

Lemma Esub_fix (Γ : context) (m : mfixpoint) E : Esub (#|Γ ,,, fix_context m| - #|Γ|) E (Red1aOrdK.Eshift #|m| E).
Proof. rewrite app_context_length, fix_context_length, Nat.add_sub. intros i h; exact h. Qed.

Lemma Esub_snoc (Γ : context) d E : Esub (#|Γ ,, d| - #|Γ|) E (Red1aOrdK.Eshift 1 E).
Proof. cbn. replace (S #|Γ| - #|Γ|) with 1 by lia. intros i h; exact h. Qed.

(** The closure instance of [ValueTreeTotal.clos_below]: the closure is
    over a body whose every reduct has an element strictly below [c]. *)
Definition clos_below (Γ : context) (E : nat -> bool) (c : option Red1aOrdK.ecterm) (cl : tvalue) : Prop :=
  exists Δ b, clos_wit (Σ := Σ) Q wit Γ Δ cl b /\ assumptions Δ /\
    ∥ wf_local Σ (Γ ,,, Δ) ∥ /\ (exists B, ∥ typing Σ (Γ ,,, Δ) b B ∥) /\
    forall r', ∥ Red1aNb.reds_a Σ (Γ ,,, Δ) b r' ∥ -> oelt (celt (Γ ,,, Δ) (Red1aOrdK.Eshift #|Δ| E) r') c.

(** The block instance of [ValueTreeTotal.blk_below] (WP-U7f3c finding 1,
    coordinator's decision): [m] is the block of a typed PCUIC block
    [mfix'] ([rblock_of], the hypotheses of [type_Fix]/[type_CoFix] on
    types and bodies) and every reduct of a body has an element strictly
    below [c] in [Γ ,,, fix_context mfix'] (the block's own context). *)
Definition blk_below (Γ : context) (E : nat -> bool) (c : option Red1aOrdK.ecterm)
  (m : list (aname * tvalue * nat * tvalue)) : Prop :=
  exists mfix', rblock_of (Σ := Σ) Q wit Γ m mfix' /\
    ∥ wf_local Σ (Γ ,,, fix_context mfix') ∥ /\
    ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix' ∥ /\
    ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix') Γ) mfix' ∥ /\
    forall i d, nth_error mfix' i = Some d -> forall r', ∥ Red1aNb.reds_a Σ (Γ ,,, fix_context mfix') d.(dbody) r' ∥ ->
      oelt (celt (Γ ,,, fix_context mfix') (Red1aOrdK.Eshift #|mfix'| E) r') c.

(** The let-freeness test of [ValueTreeTotal.case_lets] (WP-U7f3c finding 2). *)
Definition case_lets (F : vframe tvalue) : bool := vframe_lets_ok (vinductive_g (ot_lookup otree P)) F.

(** The case-frame instance of [ValueTreeTotal.case_below] (urp-u7f3q FINDING 2, coordinator's decision):
    [F] is the frame of a typed PCUIC case node [tCase ci p y brs] ([rcase_of], as [xfr_case]) whose
    immediate subterms all have elements strictly below [c] (in their own contexts: the predicate's at
    [Γ ,,, case_predicate_context …], what the frame's [Dtypes]/[Dcompare] children run at), and its
    predicate and branch closures are [clos_below] (the let-free frame's). *)
Definition case_below (Γ : context) (E : nat -> bool) (c : option Red1aOrdK.ecterm) (F : vframe tvalue) : Prop :=
  exists ci p brs mdecl idecl pars pinvs pred brs' y T,
    F = FCase ci p.(puinst) pars (Some pinvs) (map decl_name p.(pcontext)) pred brs' /\
    declared_inductive Σ ci.(ci_ind) mdecl idecl /\
    rcase_of (Σ := Σ) (declarations := declarations) Q wit Γ ci p brs mdecl idecl pars pinvs pred brs' /\
    ∥ typing Σ Γ (tCase ci p y brs) T ∥ /\
    (forall Γ' E' a, Red1aOrd.isub Σ (Γ', a) (Γ, tCase ci p y brs) -> Esub (#|Γ'| - #|Γ|) E E' -> oelt (celt Γ' E' a) c) /\
    clos_below Γ E c pred /\ Forall (fun br => clos_below Γ E c (snd br)) brs'.

Local Abbreviation InvT := (ValueTreeTotal.InvT wfΣ hNorm hInj hComparison sn wit case_below blk_below case_lets).
Local Abbreviation mu_lt := (ValueTreeMeasure.mu_lt wfΣ hNorm hInj hComparison sn).

Local Abbreviation crel := (ctx_rel (Σ := Σ) (declarations := declarations) Q wit).

Definition cctx (c : drcall) : list tvalue :=
  match c with
  | Dreduce Γv _ _ | Dquot Γv _ _ | Dsingleton Γv _ _ _ | Dqnode Γv _ | Dcompare Γv _ _ _ _ | Dtypes Γv _ _ | Dtelescope Γv _ _ _ _ _ _
  | Deqappr _ Γv _ _ | Deqwhnf _ Γv _ _ _ _ | Drigid _ Γv _ _ _ _ | Dneutral Γv _ _ _ _ | Dblock Γv _ _
  | Dframes Γv _ _ _ _ _ _ _ _ | Dargs Γv _ _ _ _ => Γv
  end.

(** [w] is an answer of [whnf]. *)
Definition wo (w : tvalue) : Prop := exists v, G (Cwhnf P v) (Some w) /\ exists Γ r, wit Γ v r.

(** The precondition of a [Dtelescope] walk, step by step (a SEMANTIC
    invariant, established by the callers [Dneutral] ([HInd]/[HConstruct])
    and [veta_t] from the PCUIC telescope): each injection has a domain;
    at an assumption, the injected type and the two positions are what the
    [Dcompare] child needs, and once the positions are convertible (the
    child's verdict, [H_vcompare_spec]) the rest of the walk is again
    [tele_ok] (the right arguments are typed at the LEFT instantiation only
    after the earlier positions were accepted). *)
Fixpoint tele_ok (Γ : context) (Γv values : list tvalue) (tel : Ast.Env.context) (inj : injector) (j : nat)
  (xs ys : list tvalue) {struct tel} : Prop :=
  match tel with
  | [] => True
  | d :: tel' =>
    match d.(TemplateBasicAst.decl_body) with
    | Some _ => CD (injT otree P inj j #|Γv| values) /\
        forall bv, tres (injT otree P inj j #|Γv| values) (Some bv) -> tele_ok Γ Γv (bv :: values) tel' inj (S j) xs ys
    | None =>
      match xs, ys with
      | x :: xs', y :: ys' => CD (injT otree P inj j #|Γv| values) /\
        forall ty, tres (injT otree P inj j #|Γv| values) (Some ty) ->
        exists rA s', wit Γ ty rA /\ ∥ typing Σ Γ rA (tSort s') ∥ /\
          Sort.is_sprop (TemplateConversion.template_relevance_sort
            d.(TemplateBasicAst.decl_name).(binder_relevance)) = Sort.is_sprop s' /\
          (forall r, wit Γ x r -> ∥ typing Σ Γ r rA ∥) /\ (forall r, wit Γ y r -> ∥ typing Σ Γ r rA ∥) /\
          ((forall rx ry, wit Γ x rx -> wit Γ y ry -> ∥ cumulSpec0 typing Σ Γ Conv rx ry rA ∥) ->
             tele_ok Γ Γv (x :: values) tel' inj (S j) xs' ys')
      | _, _ => True
      end
    end
  end.

(** The precondition of a [Dargs] walk ([ValueDriverSound.lv_args]'s
    premises, on witnesses): [f] (typed at [F], a witness of [ty]) and [g]
    are convertible heads of two typed application spines whose arguments
    the values [xs]/[ys] witness, and [cur] witnesses a term convertible to
    [f]. *)
Definition args_pre (Γ : context) (ty cur : tvalue) (xs ys : list tvalue) (f g F : term)
  (zs1 zs2 : list app_annot) : Prop :=
  wit Γ ty F /\ ∥ typing Σ Γ f F ∥ /\ ∥ cumulSpec0 typing Σ Γ Conv f g F ∥ /\
  (exists T, ∥ typing Σ Γ (mkApps f zs1) T ∥) /\ (exists T, ∥ typing Σ Γ (mkApps g zs2) T ∥) /\
  Forall2 (fun v a => wit Γ v a) xs (map aa_arg zs1) /\ Forall2 (fun v a => wit Γ v a) ys (map aa_arg zs2) /\
  exists c, wit Γ cur c /\ ∥ cumulSpec0 typing Σ Γ Conv f c F ∥.

(** The precondition of a [Dframes] walk ([ValueDriverSound.lv_frames]'s
    premises, on witnesses): [x1]/[x2] are the convertible partial spines
    so far ([x1] typed at [F], a witness of [ty]; [cur] witnesses a term
    convertible to [x1]); the frames are the terms' own ([xframes_of]),
    inside the typed whole terms [t]/[u]. *)
Definition frames_pre (Γ : context) (ty cur : tvalue) (K1 K2 : list (vframe tvalue)) (x1 x2 F c t u : term) : Prop :=
  wit Γ ty F /\ ∥ typing Σ Γ x1 F ∥ /\ ∥ cumulSpec0 typing Σ Γ Conv x1 x2 F ∥ /\
  wit Γ cur c /\ ∥ cumulSpec0 typing Σ Γ Conv x1 c F ∥ /\
  xframes_of (Σ := Σ) (declarations := declarations) Q wit Γ x1 K1 t /\
  xframes_of (Σ := Σ) (declarations := declarations) Q wit Γ x2 K2 u /\
  (exists T, ∥ typing Σ Γ t T ∥) /\ (exists T, ∥ typing Σ Γ u T ∥).

(** The left value's walk ([ValueDriverSound.vwalk]): [w] is a weak head
    witnessing the whole left term [t], its view's raw frames are the
    walked [Kw] (let-free case frames) and the rest [Kr] (normalising to
    the frames still to compare), [pl] the deferred plugs of its prefixes
    ([plugsT]).  Read by the projection and case frames only. *)
Definition walk_ok (Γ : context) (w : tvalue) (Kw Kr K1 : list (vframe tvalue))
  (pl : list (Thunk.Thunk.thunk (option tvalue))) (t : term) : Prop :=
  wo w /\ (exists r, wit Γ w r /\ rredc Γ r t) /\ vnorm Kr = K1 /\
  (exists h, tres (pview_t P w) (h, Kw ++ Kr) /\ match h with HInd _ _ | HConstruct _ _ _ => False | _ => True end) /\
  Forall (fun F => vframe_lets_ok (vinductive_g (ot_lookup otree P)) F = true) Kw /\
  tres (mkplugs P (ot_head otree P w) (Kw ++ Kr) 0 (S #|Kw ++ Kr|)) pl.

(** The walked prefix's plug is the current left spine (urp-u7f3t; [ValueDriverSoundF.walk_split] without
    [frames_unique]): every typed endpoint of the walked frames [Kw] around any witness of the head value
    is convertible to [x1] at [F].  It is what makes the forced plug thunk of a case frame ([H_plug] on the
    view's walked prefix) a witness of a term convertible to the next spine. *)
Definition walk_link (Γ : context) (w : tvalue) (Kw : list (vframe tvalue)) (x1 F : term) : Prop :=
  forall x0 y, wit Γ (phead_val P w) x0 -> xframes_of (Σ := Σ) (declarations := declarations) Q wit Γ x0 Kw y ->
    (exists B, ∥ typing Σ Γ y B ∥) -> ∥ cumulSpec0 typing Σ Γ Conv x1 y F ∥.

(** A common type of the two sides (urp-u7f3t, the [rec = true] chain [Dcompare → Deqappr true → Deqwhnf true →
    Drigid true → veta]: the record-η step injects the other side's projections at the constructor's type). *)
Definition common_type (Γ : context) (v1 v2 : tvalue) : Prop :=
  exists T, (forall r, wit Γ v1 r -> ∥ typing Σ Γ r T ∥) /\ (forall r, wit Γ v2 r -> ∥ typing Σ Γ r T ∥).

(** The non-measure part of a call's precondition.  [Dcompare]: both sides
    are typed at (a witness of) the type, a type of the given sort class
    (the Π-η child applies the sides to the fresh level, [H_apply]). *)
Definition ext_body (Γ : context) (c : drcall) : Prop :=
  match c with
  | Dcompare _ A s v1 v2 =>
      exists rA s', wit Γ A rA /\ ∥ typing Σ Γ rA (tSort s') ∥ /\ Sort.is_sprop s = Sort.is_sprop s' /\
        (forall r, wit Γ v1 r -> ∥ typing Σ Γ r rA ∥) /\ (forall r, wit Γ v2 r -> ∥ typing Σ Γ r rA ∥)
  | Deqappr rec _ v1 v2 => rec = true -> common_type Γ v1 v2
  | Deqwhnf rec _ w1 w2 hK1 hK2 =>
      wo w1 /\ wo w2 /\ tres (pview_t P w1) hK1 /\ tres (pview_t P w2) hK2 /\ (rec = true -> common_type Γ w1 w2)
  | Dquot _ w hK | Dsingleton _ _ w hK => wo w /\ tres (pview_t P w) hK
  | Dtelescope Γv values tel inj j xs ys => tele_ok Γ Γv values tel inj j xs ys
  | Dargs _ ty cur xs ys => exists f g F zs1 zs2, args_pre Γ ty cur xs ys f g F zs1 zs2
  | Dframes _ w Kw Kr ty cur K1 K2 pl => exists x1 x2 F c t u,
      frames_pre Γ ty cur K1 K2 x1 x2 F c t u /\ walk_ok Γ w Kw Kr K1 pl t /\ walk_link Γ w Kw x1 F
  | Drigid rec _ w1 w2 hK1 hK2 =>
      wo w1 /\ wo w2 /\ tres (pview_t P w1) hK1 /\ tres (pview_t P w2) hK2 /\ (rec = true -> common_type Γ w1 w2)
  | Dneutral _ w1 w2 hK1 hK2 =>
      wo w1 /\ wo w2 /\ tres (pview_t P w1) hK1 /\ tres (pview_t P w2) hK2
  | _ => True
  end.

Definition Ext (c : drcall) (Γ : context) : Prop := crel (cctx c) Γ /\ ext_body Γ c.

(** The kernel's reduction, typed: [ValueTreeTotal.rred_kn] ([red1a_kn] and [rredc] steps; the
    quotient and singleton steps are [red1a_kn] steps, not [red1a] ones; WP-Q Q5, §2.14 U7,
    W3a-R3), and its strict version: some [red1a_k] step on the way (review F7), on the
    projection to [red1a_k*] the measure reads. *)
Local Abbreviation rredk := (ValueTreeTotal.rred_kn (Σ := Σ)).
Local Abbreviation rred_k := (ValueTreeTotal.rred_k (Σ := Σ)).
Definition rreds (Γ : context) (r r' : term) : Prop :=
  (exists t u, rred_k Γ r t /\ ∥ Red1aK.red1a_k Σ Γ t u ∥ /\ rred_k Γ u r') /\ rredk Γ r r'.

(** A reduced value: an answer of [whnf]; at δ on a reduct, at δ off a
    value whose element is [⪯] (the singleton step is not a reduction). *)
Definition reduced (delta : bool) (Γ : context) (v w : tvalue) : Prop :=
  wo w /\ forall r, wit Γ v r -> exists r', wit Γ w r' /\
    (if delta then rredk Γ r r' else forall E, ValueTreeCore.eassum E Γ -> oele (celt Γ E r') (celt Γ E r)).

(** The verdict of an accepted [Dtelescope] walk, step by step: at each
    assumption, the two positions are convertible at (a witness of) the
    injected type (the [Dcompare] child's verdict, [H_vcompare_spec]).  The
    case steps read it ([lv_case_frames]: the parameters and indices).
    Every injection on the way answered (urp-u7f3q: [tele_post_conv] extends
    the substitution by the answer). *)
Fixpoint tele_post (Γ : context) (Γv values : list tvalue) (tel : Ast.Env.context) (inj : injector) (j : nat)
  (xs ys : list tvalue) {struct tel} : Prop :=
  match tel with
  | [] => True
  | d :: tel' =>
    match d.(TemplateBasicAst.decl_body) with
    | Some _ => (exists bv, tres (injT otree P inj j #|Γv| values) (Some bv)) /\
        forall bv, tres (injT otree P inj j #|Γv| values) (Some bv) -> tele_post Γ Γv (bv :: values) tel' inj (S j) xs ys
    | None =>
      match xs, ys with
      | x :: xs', y :: ys' => (exists ty, tres (injT otree P inj j #|Γv| values) (Some ty)) /\
        forall ty, tres (injT otree P inj j #|Γv| values) (Some ty) ->
        (forall rA s' rx ry, wit Γ ty rA -> typing Σ Γ rA (tSort s') ->
           Sort.is_sprop (TemplateConversion.template_relevance_sort
             d.(TemplateBasicAst.decl_name).(binder_relevance)) = Sort.is_sprop s' ->
           wit Γ x rx -> wit Γ y ry -> typing Σ Γ rx rA -> typing Σ Γ ry rA -> ∥ cumulSpec0 typing Σ Γ Conv rx ry rA ∥) /\
        tele_post Γ Γv (x :: values) tel' inj (S j) xs' ys'
      | _, _ => True
      end
    end
  end.

(** Type preservation of a reducing step (the [rec = true] chain's common type survives [Dreduce false]). *)
Definition tpres (Γ : context) (v w : tvalue) : Prop :=
  forall r T r', wit Γ v r -> typing Σ Γ r T -> wit Γ w r' -> ∥ typing Σ Γ r' T ∥.

(** The post-condition of a call. *)
Definition PostC (c : drcall) (Γ : context) : drresult c -> Prop :=
  match c return drresult c -> Prop with
  | Dreduce _ delta v => fun o => forall w hK, o = Some (w, hK) ->
      (if delta then reduced true Γ v w else reduced false Γ v w /\ tpres Γ v w) /\ tres (pview_t P w) hK
  | Dsingleton _ delta v _ => fun o => forall w hK, o = Some (w, hK) ->
      (if delta then reduced true Γ v w else reduced false Γ v w /\ tpres Γ v w) /\ tres (pview_t P w) hK
  | Dquot _ w _ => fun o => forall w', o = Some (Some w') ->
      forall r, wit Γ w r -> exists r', wit Γ w' r' /\ rreds Γ r r'
  | Dtelescope Γv values tel inj j xs ys => fun o => o = Some true -> tele_post Γ Γv values tel inj j xs ys
  | Dargs _ ty cur xs ys => fun o => forall ty' cur', o = Some (Some (ty', cur')) -> (exists r, wit Γ ty' r) /\
      forall f g F zs1 zs2, args_pre Γ ty cur xs ys f g F zs1 zs2 ->
        (forall T, typing Σ Γ (mkApps f zs1) T -> ∥ cumulSpec0 typing Σ Γ Conv (mkApps f zs1) (mkApps g zs2) T ∥) /\
        exists T' c', wit Γ ty' T' /\ ∥ typing Σ Γ (mkApps f zs1) T' ∥ /\ wit Γ cur' c' /\
          ∥ cumulSpec0 typing Σ Γ Conv (mkApps f zs1) c' T' ∥
  | Dblock _ m1 m2 => fun o => o = Some true -> forall ds es,
      rblock_of (Σ := Σ) Q wit Γ m1 ds -> rblock_of (Σ := Σ) Q wit Γ m2 es ->
      ∥ wf_local Σ (Γ ,,, fix_context ds) ∥ -> ∥ wf_local Σ (Γ ,,, fix_context es) ∥ ->
      ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ∥ -> ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) es ∥ ->
      ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds ∥ ->
      ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context es) Γ) es ∥ ->
      ∥ cumul_mfixpoint (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A) (compare_sort Σ Conv) Γ ds es ∥
  | _ => fun _ => True
  end.

(** ** (a) Components of views below the side *)

Lemma sub_oelt {Γ' E' a Γ E t} : Red1aOrd.isub Σ (Γ', a) (Γ, t) -> ValueTreeCore.core Σ E t = Some t ->
  Red1aOrdK.ctyped (Σ := Σ) (Γ, t) -> Esub (#|Γ'| - #|Γ|) E E' ->
  oelt (celt Γ' E' a) (celt Γ E t).
Proof.
  intros hs hc ht hE. exact (ValueTreeMeasure.sub_oelt hs hc hE (Red1aOrdK.isub_ctyped wfΣ _ _ ht hs)).
Qed.

(** The same-context case (application, projection, scrutinee positions). *)
Lemma sub_oelt0 {Γ E a t} : Red1aOrd.isub Σ (Γ, a) (Γ, t) -> ValueTreeCore.core Σ E t = Some t ->
  Red1aOrdK.ctyped (Σ := Σ) (Γ, t) -> oelt (celt Γ E a) (celt Γ E t).
Proof. intros hs hc ht. exact (sub_oelt hs hc ht (Esub_same Γ E)). Qed.

(** A component below the viewed reduct [r0] of a side's witness [r] is below the side's ghost [c]. *)
Lemma below_side {Γ E c r r0 e} : ValueTreeCore.eassum E Γ -> Red1aOrdK.ctyped (Σ := Σ) (Γ, r) ->
  ValueTypedChain.rredc (Σ := Σ) Γ r r0 -> oele (celt Γ E r) c -> oelt e (celt Γ E r0) -> oelt e c.
Proof.
  intros hE ht hr hc he. apply (ValueTreeTotal.oelt_le_lt _ _ _ he).
  exact (ValueTreeMeasure.oele_trans _ _ _ (ValueTreeTotal.rred_oele wfΣ hInj hE ht (ValueTypedChain.rredc_reds_a hr)) hc).
Qed.

Lemma rview_prod {Γ r0 na dom cod hv} : rview_of (Σ := Σ) (declarations := declarations) Q wit Γ r0 (HProd na dom cod) [] hv ->
  exists sA sB A B, r0 = tProd na sA sB A B /\ wit Γ dom A /\
    clos_wit (Σ := Σ) Q wit Γ [vass na sA A] cod B.
Proof.
  intros h. inversion h as [x h' K hv' hh hw hx e1 e2 e3| | |]; subst.
  inversion hh; subst. inversion hx; subst. eauto 10.
Qed.

(** One frame up, the core does not go down: a core of the inner term is
    [⊴] the core of the outer one (§2.13: elements are sides, so the frame
    lemmas speak about cores). *)
Lemma core_up {Γ E y c0 u} : ValueTreeCore.core Σ E y = Some c0 -> Red1aOrd.isub Σ (Γ, y) (Γ, u) ->
  ValueTreeCore.core Σ E u = Some u \/ ValueTreeCore.core Σ E u = ValueTreeCore.core Σ E y ->
  exists c, ValueTreeCore.core Σ E u = Some c /\ Red1aK.ole_k Σ (Γ, c0) (Γ, c).
Proof.
  intros ey hs [eu|eu].
  - exists u. split; [exact eu|]. eapply rt_trans; [exact (Red1aK.ole_ole_k Σ _ _ (ValueTreeCore.core_ole E Γ y c0 ey))|].
    apply rt_step. right. exact hs.
  - exists c0. split; [rewrite eu; exact ey|apply rt_refl].
Qed.

Lemma core_mkApp_up Γ E b y c0 : ValueTreeCore.core Σ E y = Some c0 ->
  exists c, ValueTreeCore.core Σ E (mkApp b y) = Some c /\ Red1aK.ole_k Σ (Γ, c0) (Γ, c).
Proof.
  intros ey. apply (core_up ey); [unfold mkApp; apply Red1aOrd.is_app_l|].
  unfold mkApp. cbn. destruct (aa_arg b); try (left; reflexivity). destruct (E n); [right|left]; reflexivity.
Qed.

Lemma core_mkApps_up Γ E : forall args y c0, ValueTreeCore.core Σ E y = Some c0 ->
  exists c, ValueTreeCore.core Σ E (mkApps y args) = Some c /\ Red1aK.ole_k Σ (Γ, c0) (Γ, c).
Proof.
  induction args as [|a args IH]; intros y c0 ey; cbn; [exists c0; split; [exact ey|apply rt_refl]|].
  destruct (core_mkApp_up Γ E a y c0 ey) as (c1 & e1 & l1). destruct (IH _ _ e1) as (c & e & l).
  exists c. split; [exact e|]. eapply rt_trans; eassumption.
Qed.

(** An argument of an application spine: a bare η-variable, or an [olt_k]-descendant of the spine's core. *)
Lemma arg_mkApps_core Γ E : forall args y a, In a args ->
  ValueTreeTotal.bare E (aa_arg a) \/
  exists c, ValueTreeCore.core Σ E (mkApps y args) = Some c /\ Red1aK.olt_k Σ (Γ, aa_arg a) (Γ, c).
Proof.
  induction args as [|b args IH]; intros y a hin; [destruct hin|]. cbn.
  destruct hin as [e|hin]; [subst b|exact (IH _ _ hin)].
  assert (hn : ValueTreeTotal.bare E (aa_arg a) \/ ValueTreeCore.core Σ E (mkApp a y) = Some (mkApp a y)).
  { unfold mkApp. cbn. destruct (aa_arg a) eqn:ea; try (right; reflexivity).
    destruct (E n) eqn:en; [left; exists n; split; [reflexivity|exact en]|right; reflexivity]. }
  destruct hn as [hb|hn]; [left; exact hb|right].
  destruct (core_mkApps_up Γ E args _ _ hn) as (c & e & l). exists c. split; [exact e|].
  eapply Red1aOrdK.olt_k_ole_k; [|exact l]. apply Red1aK.olt_k_sub. unfold mkApp. apply Red1aOrd.is_app_r.
Qed.

Lemma bare_dec (Ev : nat -> bool) (y : term) : ValueTreeTotal.bare Ev y \/ ~ ValueTreeTotal.bare Ev y.
Proof.
  destruct (match y with tRel n => Some n | _ => None end) as [n|] eqn:ey.
  - destruct (Ev n) eqn:en.
    + left. exists n. split; [destruct y; try discriminate; injection ey as ->; reflexivity|exact en].
    + right. intros (i & e & h). subst y. injection ey as ->. congruence.
  - right. intros (i & e & h). subst y. discriminate.
Qed.

Lemma xframes_typed {Γ x K t T} : xframes_of (Σ := Σ) (declarations := declarations) Q wit Γ x K t -> typing Σ Γ t T ->
  exists X, ∥ typing Σ Γ x X ∥.
Proof.
  intros fo. revert T.
  induction fo as [|x vs args K t hvs fo ih|x p u pars s K t fo ih|x fixapp na sA sB A B f K t hf fo ih
    |x ci p brs mdecl idecl pars pinvs pred brs' K t hd hc fo ih]; intros T0 tt.
  - exists T0. exact (sq tt).
  - destruct (ih T0 tt) as [X [tX]].
    destruct (TemplateConversionSimulations.TemplateConversionSpine.template_mkApps_components_typed tX) as [[F tF] _].
    exists F. exact (sq tF).
  - destruct (ih T0 tt) as [X [tX]].
    destruct (PCUICAlphaAdmissible.inversion_tProj (wfΣ := wfΣ) tX) as [md [id [cd [pd [_ [_ [tc _]]]]]]].
    eexists. exact (sq tc).
  - destruct (ih T0 tt) as [X [tX]]. eexists. exact (sq (PCUICAnnotatedSpine.annotated_app_argument tX)).
  - destruct (ih T0 tt) as [X [tX]].
    destruct (PCUICConversionCongruence.case_node_data (sq wfΣ) hd (sq tX)) as [[_ [tc _]]]. eexists. exact (sq tc).
Qed.

(** The frames around [y] only go up: a core of [y] is [⊴] the core of [t]. *)
Lemma xframes_core Γ E : forall y K t, xframes_of (Σ := Σ) (declarations := declarations) Q wit Γ y K t ->
  forall c0, ValueTreeCore.core Σ E y = Some c0 ->
  exists c, ValueTreeCore.core Σ E t = Some c /\ Red1aK.ole_k Σ (Γ, c0) (Γ, c).
Proof.
  intros y K t h. induction h as [|y vs args K t _ _ IH|y p u pars s0 K t _ IH|y fixapp na sA sB A B f K t _ _ IH
    |y ci p brs mdecl idecl pars pinvs pred brs' K t _ _ _ IH]; intros c0 ey.
  - exists c0. split; [exact ey|apply rt_refl].
  - destruct (core_mkApps_up Γ E args y c0 ey) as (c1 & e1 & l1). destruct (IH c1 e1) as (c & e & l).
    exists c. split; [exact e|]. eapply rt_trans; eassumption.
  - destruct (core_up (u := tProj p u pars s0 y) ey (Red1aOrd.is_proj_c Σ Γ p u pars s0 y)) as (c1 & e1 & l1).
    { cbn. destruct (ValueTreeCore.peta Σ p); [right|left]; reflexivity. }
    destruct (IH c1 e1) as (c & e & l). exists c. split; [exact e|]. eapply rt_trans; eassumption.
  - destruct (core_up (u := tApp na sA sB A B f y) ey (Red1aOrd.is_app_r Σ Γ na sA sB A B f y)) as (c1 & e1 & l1).
    { left. cbn. destruct y; try reflexivity. cbn in ey. destruct (E n); [discriminate|reflexivity]. }
    destruct (IH c1 e1) as (c & e & l). exists c. split; [exact e|]. eapply rt_trans; eassumption.
  - destruct (core_up (u := tCase ci p y brs) ey (Red1aOrd.is_case_scr Σ Γ ci p y brs) (or_introl eq_refl)) as (c1 & e1 & l1).
    destruct (IH c1 e1) as (c & e & l). exists c. split; [exact e|]. eapply rt_trans; eassumption.
Qed.

Lemma ctyped_rred {Γ r t} : Red1aOrdK.ctyped (Σ := Σ) (Γ, r) -> rredc Γ r t -> Red1aOrdK.ctyped (Σ := Σ) (Γ, t).
Proof. intros [[T h]] rr. destruct (ValueTypedChain.rredc_conv rr h) as [[h' _]]. sq. exists T. exact h'. Qed.

(** A subterm of a component [x] of [t]'s frames ([x] its own core) is strictly below [t]. *)
Lemma frames_sub_oelt {Γ Γ' E E' a x K t} : Red1aOrd.isub Σ (Γ', a) (Γ, x) -> ValueTreeCore.core Σ E x = Some x ->
  xframes_of (Σ := Σ) (declarations := declarations) Q wit Γ x K t -> Red1aOrdK.ctyped (Σ := Σ) (Γ, t) ->
  Esub (#|Γ'| - #|Γ|) E E' -> oelt (celt Γ' E' a) (celt Γ E t).
Proof.
  intros hs ex hK [[T tt]] hE. destruct (xframes_core Γ E x K t hK x ex) as (c & ec & l).
  destruct (xframes_typed hK tt) as [X [tX]].
  apply (ValueTreeMeasure.core_oelt ec (Red1aOrdK.olt_k_ole_k _ _ _ (Red1aK.olt_k_sub Σ _ _ hs) l) hE).
  exact (Red1aOrdK.isub_ctyped wfΣ (Γ', a) (Γ, x) (sq (X; tX)) hs).
Qed.

Lemma f2_map_in {A B C} (R : A -> B -> Prop) (f : C -> B) : forall vs args, Forall2 R vs (map f args) ->
  forall v, In v vs -> exists b, In b args /\ R v (f b).
Proof.
  induction vs as [|v0 vs IH]; intros args h v hin; [destruct hin|].
  destruct args as [|b0 args]; [inversion h|]. inversion h as [|? ? ? ? h1 h2]; subst.
  destruct hin as [<-|hin]; [exists b0; split; [left; reflexivity|exact h1]|].
  destruct (IH args h2 v hin) as (b & hb & hr). exists b. split; [right; exact hb|exact hr].
Qed.

(** (a) for application frames: every argument of an [FApp] frame of a view is
    a bare η-variable or strictly below the side's ghost. *)
Lemma xframes_args_below Γ E c r y K t : ValueTreeCore.eassum E Γ -> Red1aOrdK.ctyped (Σ := Σ) (Γ, r) ->
  rredc Γ r t -> oele (celt Γ E r) c -> xframes_of (Σ := Σ) (declarations := declarations) Q wit Γ y K t ->
  forall vs, In (FApp vs) K -> Forall (ValueTreeTotal.arg_below (Σ := Σ) wit Γ E c) vs.
Proof.
  intros hE ht hr hc h. induction h as [|y vs args K t hw hK IH|y p u pars s0 K t hK IH|y fixapp na sA sB A B f K t _ hK IH
    |y ci p brs mdecl idecl pars pinvs pred brs' K t _ _ hK IH]; intros vs' hin; cbn in hin.
  - destruct hin.
  - destruct hin as [e|hin]; [|exact (IH hr vs' hin)]. injection e as <-.
    apply Forall_forall. intros v hv. destruct (f2_map_in _ _ _ _ hw v hv) as (b & hb & hvb).
    exists (aa_arg b). split; [exact hvb|].
    destruct (arg_mkApps_core Γ E args y b hb) as [hbare|(c1 & e1 & hlt)]; [left; exact hbare|right].
    destruct (xframes_core Γ E _ K t hK c1 e1) as (c2 & e2 & l2).
    apply (below_side hE ht hr hc).
    exact (ValueTreeMeasure.core_oelt e2 (Red1aOrdK.olt_k_ole_k _ _ _ hlt l2) (Esub_same Γ E) (wit_typed _ _ _ hvb)).
  - destruct hin as [e|hin]; [discriminate|exact (IH hr vs' hin)].
  - destruct hin as [e|hin]; [discriminate|exact (IH hr vs' hin)].
  - destruct hin as [e|hin]; [discriminate|exact (IH hr vs' hin)].
Qed.

(** ** Context helpers: pushing an assumption, moving a witness to a converted context *)

Lemma cumul_push {Γ na s A M N T} : wf_local Σ (Γ ,, vass na s A) -> cumulSpec0 typing Σ Γ Conv M N T ->
  cumulSpec0 typing Σ (Γ ,, vass na s A) Conv (lift0 1 M) (lift0 1 N) (lift0 1 T).
Proof.
  intros wf c. pose proof (cl := typing_closed_context (wfΣ := wfΣ) (cumul_typing wfΣ _ Conv _ _ _ c).1).
  exact (weakening_cumulSpec0 (wfΣ := wfΣ) (Γ := Γ) (Γ' := []) (Γ'' := [vass na s A]) wf cl c).
Qed.

Lemma assumptions_vass na s A : assumptions [vass na s A].
Proof. constructor; [reflexivity|constructor]. Qed.

Lemma crel_push Γv Γ na s A vA : crel Γv Γ -> wit Γ vA A -> wf_local Σ (Γ ,, vass na s A) ->
  crel (vA :: Γv) (Γ ,, vass na s A).
Proof.
  intros (hl & hc & _ & hw) hA wfl.
  assert (Hlift : forall v r, wit Γ v r -> wit (Γ ,, vass na s A) v (lift0 1 r))
    by (intros v r h; exact (H_wit_lift Γ [vass na s A] v r h (assumptions_vass na s A) wfl)).
  split; [cbn; lia|]. split; [exact (ctx_ok_push Q Γ na s A hc)|]. split; [constructor; exact wfl|].
  intros [|i] v decl e1 e2; cbn in e1, e2.
  - injection e1 as <-. injection e2 as <-. cbn [decl_type vass].
    inversion wfl as [|? ? ? ? jA|]; subst. rename X into jA'.
    pose proof (PCUICConversionBoundary.conv_boundary_vass_typ jA') as hAs.
    exists (lift0 1 A), s. split; [exact (Hlift _ _ hA)|]. constructor.
    exact (cumul_push wfl (cumul_Refl typing Σ Γ Conv A (tSort s) hAs)).
  - destruct (hw i v decl e1 e2) as (T & s' & hT & [c]).
    exists (lift0 1 T), s'. split; [exact (Hlift _ _ hT)|]. constructor.
    pose proof (cumul_push wfl c) as c'. rewrite PCUICLiftSubst.simpl_lift in c' by lia. exact c'.
Qed.

(** A witness at [Γ ,, vass na' sA' A'] is one at a converted [Γ ,, vass na sA A]. *)
Lemma wit_conv_push {Γ na sA A na' sA' A' v r} :
  PCUICContextConversionTyp.cumul_ctx_pb Conv Σ (Γ ,, vass na sA A) (Γ ,, vass na' sA' A') ->
  wf_local Σ (Γ ,, vass na sA A) -> vctx_ok declarations Q (Γ ,, vass na sA A) ->
  wit (Γ ,, vass na' sA' A') v r -> wit (Γ ,, vass na sA A) v r.
Proof.
  intros cc wfl hc hw. refine (wit_retype (Γ ,, vass na' sA' A') (Γ ,, vass na sA A) v r r eq_refl hw _).
  destruct (wit_rwit _ _ _ hw) as (_ & h2 & h3 & h4 & [[(B & hB) (r' & B' & hv)]]).
  split; [exact hc|]. split; [exact h2|]. split; [exact h3|]. split; [exact h4|].
  constructor. split; [exists B; exact (PCUICContextConversionTyp.context_conversion_typing (wfΣ := wfΣ) cc wfl hB)|].
  exists r', B'. exact (ValueTypedWeaken.vty_ctx_conv wfΣ (PCUICContextConversionTyp.conv_ctx_cumul_ctx cc) wfl eq_refl hv).
Qed.

(** Elements at two converted contexts with the same bodies ([ValueTreeMeasure.cel_retype_ole]). *)
Lemma cel_retype Γ Δ E r : PCUICContextConversionTyp.cumul_ctx_pb Conv Σ Δ Γ -> wf_local Σ Δ ->
  (forall i d d', nth_error Γ i = Some d -> nth_error Δ i = Some d' -> d.(decl_body) = d'.(decl_body)) ->
  Red1aOrdK.ctyped (Σ := Σ) (Δ, r) -> oele (celt Δ E r) (celt Γ E r).
Proof. intros hc w hb ht. exact (ValueTreeMeasure.cel_retype_ole hc w hb ht). Qed.

Lemma cel_retype_vass Γ na sA A na' sA' A' E r :
  PCUICContextConversionTyp.cumul_ctx_pb Conv Σ (Γ ,, vass na sA A) (Γ ,, vass na' sA' A') ->
  wf_local Σ (Γ ,, vass na sA A) -> Red1aOrdK.ctyped (Σ := Σ) (Γ ,, vass na sA A, r) ->
  oele (celt (Γ ,, vass na sA A) E r) (celt (Γ ,, vass na' sA' A') E r).
Proof.
  intros hc w ht. apply cel_retype; [exact hc|exact w| |exact ht]. intros [|i] d d' e e'; cbn in e, e'.
  - injection e as <-. injection e' as <-. reflexivity.
  - congruence.
Qed.

Section Rows.
Context (U : TemplateConversion.template_universe_comparison) (oracle : kername + nat -> kername + nat -> bool).

(** The induction hypothesis at the ghost [g]. *)
Definition IHat (g : ValueTreeMeasure.ghost) : Prop :=
  forall m' c' g' Γ' E', InvT m' c' g' Γ' E' -> mu_lt g' g -> Ext c' Γ' ->
    Dom (Cdr U oracle m' P c') /\ forall v, G (Cdr U oracle m' P c') v -> PostC c' Γ' v.

(** A row: the body's domain and post-condition. *)
Definition row_ok (m : bool) (c : drcall) (Γ : context) : Prop :=
  CD (drbody otree U oracle m P c) /\ forall v, tres (drbody otree U oracle m P c) v -> PostC c Γ v.

Lemma child {g m' c' Γ' E'} : IHat g ->
  (exists g', InvT m' c' g' Γ' E' /\ mu_lt g' g) -> Ext c' Γ' ->
  Dom (Cdr U oracle m' P c') /\ forall v, G (Cdr U oracle m' P c') v -> PostC c' Γ' v.
Proof. intros IH (g' & h1 & h2) he. exact (IH _ _ _ _ _ h1 h2 he). Qed.

(** The typed [red1a_k*] and its strict version (WP-Q Q5). *)
Lemma rredk_k {Γ r r'} : rredk Γ r r' -> rred_k Γ r r'.
Proof. exact (ValueTreeTotal.rred_kn_rred_k (Σ := Σ)). Qed.

Lemma rredk_trans {Γ r1 r2 r3} : rredk Γ r1 r2 -> rredk Γ r2 r3 -> rredk Γ r1 r3.
Proof. intros h1 h2. exact (rt_trans _ _ _ _ _ h1 h2). Qed.

Lemma rred1_rreds {Γ r r'} : VGReduct.rred1a (Σ := Σ) Γ r r' -> rredc Γ r r' -> rreds Γ r r'.
Proof.
  intros [[r1 [s h]]] rr. split; [|exact (ValueTreeTotal.rredc_rred_kn rr)].
  exists r, r1. split; [apply rt_refl|]. split; [constructor; apply Red1aK.rk_red1a; exact s|].
  exact (ValueTreeTotal.reds_crt h).
Qed.

Lemma rreds_rredk {Γ r r'} : rreds Γ r r' -> rredk Γ r r'.
Proof. exact proj2. Qed.

Lemma rredk_rreds {Γ r1 r2 r3} : rredk Γ r1 r2 -> rreds Γ r2 r3 -> rreds Γ r1 r3.
Proof.
  intros h [(t & u & h1 & s & h2) H]. split; [|exact (rredk_trans h H)].
  exists t, u. split; [exact (rt_trans _ _ _ _ _ (rredk_k h) h1)|]. split; [exact s|exact h2].
Qed.

Lemma rreds_rredk_r {Γ r1 r2 r3} : rreds Γ r1 r2 -> rredk Γ r2 r3 -> rreds Γ r1 r3.
Proof.
  intros [(t & u & h1 & s & h2) H] h. split; [|exact (rredk_trans H h)].
  exists t, u. split; [exact h1|]. split; [exact s|exact (rt_trans _ _ _ _ _ h2 (rredk_k h))].
Qed.

Lemma rreds_elt {Γ E r r'} : Red1aOrdK.ctyped (Σ := Σ) (Γ, r) -> rreds Γ r r' -> Red1aOrdK.elt (Σ := Σ) (Γ, E, r') (Γ, E, r).
Proof.
  intros ht [(t & u & h1 & [s] & h2) _].
  pose proof (ht1 := ValueTreeMeasure.typed_reds wfΣ hInj (E := E) h1 ht).
  pose proof (ht2 := ValueTreeMeasure.typed_red wfΣ hInj ht1 s).
  eapply Red1aOrdK.ele_elt_elt; [exact (ValueTreeTotal.rred_k_ele wfΣ hInj ht2 h2)|].
  eapply Red1aOrdK.elt_ele_elt; [|exact (ValueTreeTotal.rred_k_ele wfΣ hInj ht h1)].
  exact (Red1aOrdK.elt_red Γ E t u ht2 (sq s)).
Qed.

Lemma rreds_oelt {Γ E r r'} : ValueTreeCore.eassum E Γ -> Red1aOrdK.ctyped (Σ := Σ) (Γ, r) -> rreds Γ r r' ->
  oelt (celt Γ E r') (celt Γ E r).
Proof.
  intros hE ht [(t & u & h1 & [s] & h2) _].
  pose proof (ht1 := ValueTreeMeasure.typed_reds wfΣ hInj (E := E) h1 ht).
  pose proof (ht2 := ValueTreeMeasure.typed_red wfΣ hInj ht1 s).
  eapply ValueTreeTotal.oele_lt_lt; [exact (ValueTreeMeasure.cel_reds_oele wfΣ hInj hE ht2 h2)|].
  eapply ValueTreeTotal.oelt_le_lt; [|exact (ValueTreeMeasure.cel_reds_oele wfΣ hInj hE ht h1)].
  exact (ValueTreeMeasure.cel_red_oelt wfΣ hInj hE ht1 s).
Qed.

Lemma rreds_not_bare {Γ E r r'} : ValueTreeCore.eassum E Γ -> rreds Γ r r' -> ~ ValueTreeTotal.bare E r.
Proof.
  intros hE [(t & u & h1 & s & _) _] hb. rewrite (ValueTreeTotal.rred_k_bare hE hb h1) in s.
  apply (ValueTreeTotal.rred_k1_bare (Σ := Σ) (r' := u) hE hb). exists u. split; [exact s|apply rt_refl].
Qed.

Lemma typed_rredk {Γ r r' T} : typing Σ Γ r T -> rredk Γ r r' -> ∥ typing Σ Γ r' T ∥.
Proof. intros h H. exact (ValueTreeTotal.rred_kn_typing wfΣ hInj h H). Qed.

Lemma cd_callR m c : Dom (Cdr U oracle m P c) -> CD (callR U oracle m P c).
Proof. intros h. split; [exact h|]. intros; exact I. Qed.

Lemma tres_callR m c v : tres (callR U oracle m P c) v -> G (Cdr U oracle m P c) v.
Proof. intros h. destruct (tres_tail_inv _ _ _ h) as (v' & h1 & <-). exact h1. Qed.

(** WP-Q Q7: the node check's children.  [qwit_spec]: the matched node of a viewed weak head's
    eliminator spine has a witness (discharged by [qwit_ok] below, after the frame lemmas). *)
Definition qwit_spec : Prop := forall Γ v w r hK a, (exists Γ' r', wit Γ' v r') -> G (Cwhnf P v) (Some w) ->
  wit Γ w r -> tres (pview_t P w) hK -> vquot_node (vconstant_g (ot_lookup otree P)) hK = Some a ->
  exists ra, wit Γ a ra.

Lemma vqok_cd m Γv hK Γ v w r : qwit_spec -> (exists Γ' r', wit Γ' v r') -> G (Cwhnf P v) (Some w) ->
  wit Γ w r -> tres (pview_t P w) hK ->
  (forall a ra, wit Γ a ra -> Dom (Cdr U oracle m P (Dqnode Γv a))) ->
  CD (vqok_t otree U oracle m P Γv hK).
Proof.
  intros QW xv hv hw th D. unfold vqok_t.
  destruct (vquot_node _ hK) as [a|] eqn:e; [|exact I].
  destruct (QW _ _ _ _ _ _ xv hv hw th e) as [ra wa]. apply cd_callR. exact (D a ra wa).
Qed.

Lemma vreject_cd m Γv hK1 hK2 res :
  CD (vqok_t otree U oracle m P Γv hK1) -> CD (vqok_t otree U oracle m P Γv hK2) ->
  CD (vreject_t otree U oracle m P Γv hK1 hK2 res).
Proof.
  intros Q1 Q2. unfold vreject_t. destruct res as [[]|]; try exact I. destruct (_ && _); [|exact I].
  apply cd_bind; [exact Q1|]. intros q1 _. apply cd_bind; [exact Q2|]. intros; exact I.
Qed.

(** The measure reads an [rredc] through its chain half ([ValueTreeTotal.rred_oele], unchanged). *)
Lemma rred_oele_c {Γ E r r'} : ValueTreeCore.eassum E Γ -> Red1aOrdK.ctyped (Σ := Σ) (Γ, r) -> rredc Γ r r' ->
  oele (celt Γ E r') (celt Γ E r).
Proof. intros hE ht rr. exact (ValueTreeTotal.rred_oele wfΣ hInj hE ht (ValueTypedChain.rredc_reds_a rr)). Qed.

Lemma rredc_rredk {Γ r r'} : rredc Γ r r' -> rredk Γ r r'.
Proof. exact (ValueTreeTotal.rredc_rred_kn (Σ := Σ)). Qed.

Lemma rredc_trans {Γ r1 r2 r3} : rredc Γ r1 r2 -> rredc Γ r2 r3 -> rredc Γ r1 r3.
Proof. exact (ValueTypedChain.rredc_trans wfΣ). Qed.

Lemma whnf_rred Γ v w : G (Cwhnf P v) (Some w) -> forall r, wit Γ v r -> exists r', wit Γ w r' /\ rredc Γ r r'.
Proof. intros hw r hr. exact (proj2 (H_whnf Γ v r hr) w hw). Qed.

Lemma reduced_whnf delta Γ v w r0 : wit Γ v r0 -> G (Cwhnf P v) (Some w) -> reduced delta Γ v w.
Proof.
  intros h0 hw. split; [exists v; split; [exact hw|exists Γ, r0; exact h0]|]. intros r hr. destruct (whnf_rred Γ v w hw r hr) as (r' & h1 & h2).
  exists r'. split; [exact h1|]. destruct delta; [exact (rredc_rredk h2)|].
  intros E hE. exact (rred_oele_c hE (wit_typed _ _ _ hr) h2).
Qed.

(** The conversion half of an [rredc] (W3d-3: no [ValueRep.reds_cumul] in the body). *)
Lemma typed_rred {Γ r r' T} : typing Σ Γ r T -> rredc Γ r r' -> ∥ typing Σ Γ r' T ∥.
Proof. intros h rr. destruct (ValueTypedChain.rredc_conv rr h) as [[h' _]]. constructor. exact h'. Qed.

Lemma conv_rred {Γ r r' T} : typing Σ Γ r T -> rredc Γ r r' -> ∥ cumulSpec0 typing Σ Γ Conv r r' T ∥.
Proof. intros h rr. destruct (ValueTypedChain.rredc_conv rr h) as [[_ c]]. constructor. exact c. Qed.

(** Both halves, in [ValueRep.reds_cumul]'s order (conversion, then the reduct's typing). *)
Lemma rred_cumul {Γ r r' T} : typing Σ Γ r T -> rredc Γ r r' ->
  ∥ cumulSpec0 typing Σ Γ Conv r r' T × typing Σ Γ r' T ∥.
Proof. intros h rr. destruct (ValueTypedChain.rredc_conv rr h) as [[h' c]]. constructor. exact (c, h'). Qed.

(** An exact witness is a witness of a (trivial) reduct: the reduct-form consumers of the exact
    injection specs ([H_inject_spec], [env_wit]; W3d-1) read them through this. *)
Lemma wit_self {Γ v t} : wit Γ v t -> exists r, wit Γ v r /\ rredc Γ t r.
Proof. intros h. exists t. split; [exact h|apply ValueTypedChain.rredc_refl]. Qed.


(** ** Witnesses of one value are convertible ([holds_of_rwit] twice: the
    two held reducts have the same translation, the readback of the value;
    [template_erasure_reducts_coherent]) *)

Lemma wit_conv {Γ v r1 r2 T} : wit Γ v r1 -> wit Γ v r2 -> typing Σ Γ r1 T -> ∥ cumulSpec0 typing Σ Γ Conv r1 r2 T ∥.
Proof.
  intros h1 h2 ht.
  destruct (wit_rtyped h2) as [(T2 & ht2)].
  destruct (holds_of_wit h1 ht) as (u1 & H1 & [c1]).
  destruct (holds_of_wit h2 ht2) as (u2 & H2 & [c2]).
  apply (TemplateConversionSplitNeutrals.TemplateConversionShortcutSoundness.template_erasure_reducts_coherent
    wfΣ hInj hNorm Γ r1 r2 u1 u2 T T2 c1 c2).
  destruct H1 as (_ & _ & _ & e1), H2 as (_ & _ & _ & e2). rewrite e1 in e2. congruence.
Qed.

Lemma wit_typing {Γ v r r' T} : wit Γ v r -> typing Σ Γ r T -> wit Γ v r' -> ∥ typing Σ Γ r' T ∥.
Proof. intros h ht h'. destruct (wit_conv h h' ht) as [c]. constructor. exact (cumul_typing wfΣ _ Conv _ _ _ c).2. Qed.

Lemma typing_rred_ty {Γ t A B s} : typing Σ Γ t A -> typing Σ Γ A (tSort s) -> rredc Γ A B -> ∥ typing Σ Γ t B ∥.
Proof.
  intros ht hA rr. destruct (ValueTypedChain.rredc_conv rr hA) as [[hB c]]. constructor.
  exact (type_Cumul _ _ _ _ _ _ ht hB c).
Qed.

Lemma typing_rredk_ty {Γ t A B s} : typing Σ Γ t A -> typing Σ Γ A (tSort s) -> rredk Γ A B -> ∥ typing Σ Γ t B ∥.
Proof.
  intros ht hA rr. destruct (ValueTreeTotal.rred_kn_cumul wfΣ hInj hA rr) as [[c] [hB]]. constructor.
  exact (type_Cumul _ _ _ _ _ _ ht hB c).
Qed.

Lemma whnf_tpres {Γ v w} : G (Cwhnf P v) (Some w) -> tpres Γ v w.
Proof.
  intros hw r T r' hr tr hr'. destruct (whnf_rred Γ v w hw r hr) as (r1 & h1 & e1).
  destruct (typed_rred tr e1) as [t1]. exact (wit_typing h1 t1 hr').
Qed.

Lemma tpres_refl {Γ v} : tpres Γ v v.
Proof. intros r T r' hr tr hr'. exact (wit_typing hr tr hr'). Qed.

Lemma red_tpres {Γ v w} : (forall r, wit Γ v r -> exists r', wit Γ w r' /\ rredc Γ r r') -> tpres Γ v w.
Proof.
  intros h r T r' hr tr hr'. destruct (h r hr) as (r1 & h1 & e1).
  destruct (typed_rred tr e1) as [t1]. exact (wit_typing h1 t1 hr').
Qed.

Lemma tpres_trans {Γ u v w} : (forall r, wit Γ u r -> exists r', wit Γ v r') -> tpres Γ u v -> tpres Γ v w -> tpres Γ u w.
Proof.
  intros ex h1 h2 r T r' hr tr hr'. destruct (ex r hr) as (r1 & h1v).
  destruct (h1 r T r1 hr tr h1v) as [t1]. exact (h2 r1 T r' h1v t1 hr').
Qed.

Lemma redk_tpres {Γ v w} : (forall r, wit Γ v r -> exists r', wit Γ w r' /\ rredk Γ r r') -> tpres Γ v w.
Proof.
  intros h r T r' hr tr hr'. destruct (h r hr) as (r1 & h1 & e1).
  destruct (typed_rredk tr e1) as [t1]. exact (wit_typing h1 t1 hr').
Qed.

(** A reduce call's post-condition, transported back along [red1a_k*] (WP-Q Q5: the δ step, the
    quotient step and the singleton step, at either [delta]). *)
Lemma post_chain {delta : bool} {Γ v x w'} :
  (forall r, wit Γ v r -> exists rr, wit Γ x rr /\ rredk Γ r rr) ->
  (if delta then reduced true Γ x w' else reduced false Γ x w' /\ tpres Γ x w') ->
  (if delta then reduced true Γ v w' else reduced false Γ v w' /\ tpres Γ v w').
Proof.
  intros h. destruct delta.
  - intros [hw h2]. split; [exact hw|]. intros r hr. destruct (h r hr) as (r1 & h1 & e1).
    destruct (h2 r1 h1) as (r2 & h3 & e2). exists r2. split; [exact h3|exact (rredk_trans e1 e2)].
  - intros [[hw h2] tp]. split.
    + split; [exact hw|]. intros r hr. destruct (h r hr) as (r1 & h1 & e1).
      destruct (h2 r1 h1) as (r2 & h3 & e2). exists r2. split; [exact h3|]. intros E hE.
      exact (ValueTreeMeasure.oele_trans _ _ _ (e2 E hE) (ValueTreeMeasure.cel_reds_oele wfΣ hInj hE (wit_typed _ _ _ hr) (rredk_k e1))).
    + exact (tpres_trans (fun r hr => match h r hr with ex_intro r1 (conj h1 _) => ex_intro _ r1 h1 end) (redk_tpres h) tp).
Qed.

(** ** Row [Dtypes] *)
Lemma false_true {A : Prop} : false = true -> A.
Proof. discriminate. Qed.

Lemma row_types m Γv A B g Γ E : IHat g -> InvT m (Dtypes Γv A B) g Γ E -> Ext (Dtypes Γv A B) Γ ->
  row_ok m (Dtypes Γv A B) Γ.
Proof.
  intros IH hI [hc _]. split; [|intros; exact I].
  cbn [drbody otree ot_fast pfast]. apply cd_callR.
  apply (proj1 (child (E' := E) IH (ValueTreeTotal.edge_types_eqappr wfΣ hNorm hInj hComparison sn wit case_below blk_below case_lets m Γv A B g Γ E hI)
    (conj hc false_true))).
Qed.

(** ** Row [Deqappr] *)

Lemma common_type_step {Γ v1 v2 w1 w2} : common_type Γ v1 v2 -> (exists r1, wit Γ v1 r1) -> (exists r2, wit Γ v2 r2) ->
  tpres Γ v1 w1 -> tpres Γ v2 w2 -> common_type Γ w1 w2.
Proof.
  intros (T & t1 & t2) (r1 & h1) (r2 & h2) p1 p2. destruct (t1 r1 h1) as [ty1]. destruct (t2 r2 h2) as [ty2].
  exists T. split; intros r hr; [exact (p1 r1 T r h1 ty1 hr)|exact (p2 r2 T r h2 ty2 hr)].
Qed.

Lemma row_eqappr m rec Γv v1 v2 g Γ E : IHat g -> InvT m (Deqappr rec Γv v1 v2) g Γ E -> Ext (Deqappr rec Γv v1 v2) Γ ->
  row_ok m (Deqappr rec Γv v1 v2) Γ.
Proof.
  intros IH hI [hc CT]. split; [|intros; exact I].
  pose proof (ValueTreeTotal.it_E _ _ _ _ _ _ _ _ _ _ _ _ _ _ hI) as hE.
  destruct (ValueTreeTotal.inv_side wfΣ hNorm hInj hComparison sn wit case_below blk_below case_lets hI eq_refl) as (_ & _ & _ & (r1 & h1 & _) & (r2 & h2 & _)).
  assert (C : forall v, v = v1 \/ v = v2 ->
            Dom (Cdr U oracle m P (Dreduce Γv false v)) /\
            forall o, G (Cdr U oracle m P (Dreduce Γv false v)) o -> PostC (Dreduce Γv false v) Γ o).
  { intros v hv. apply (child (E' := E) IH); [|exact (conj hc I)].
    exact (ValueTreeTotal.edge_eqappr_reduce wfΣ hNorm hInj hComparison sn wit wit_typed case_below blk_below case_lets m rec Γv v1 v2 v g Γ E hI hv). }
  cbn [drbody]. apply cd_bindO; [apply cd_callR; exact (proj1 (C v1 (or_introl eq_refl)))|].
  intros [w1 hK1] h1'. cbv beta iota. apply cd_bindO; [apply cd_callR; exact (proj1 (C v2 (or_intror eq_refl)))|].
  intros [w2 hK2] h2'. cbv beta iota. apply cd_callR.
  pose proof (proj2 (C v1 (or_introl eq_refl)) _ (tres_callR m (Dreduce Γv false v1) _ h1') w1 hK1 eq_refl) as [[[o1 R1] P1] T1].
  pose proof (proj2 (C v2 (or_intror eq_refl)) _ (tres_callR m (Dreduce Γv false v2) _ h2') w2 hK2 eq_refl) as [[[o2 R2] P2] T2].
  apply (proj1 (child (E' := E) IH
    (ValueTreeTotal.edge_eqappr_eqwhnf wfΣ hNorm hInj hComparison sn wit case_below blk_below case_lets m rec Γv v1 v2 w1 w2 hK1 hK2 g Γ E hI
      (fun r hr => match R1 r hr with ex_intro r' (conj a b) => ex_intro _ r' (conj a (b E hE)) end)
      (fun r hr => match R2 r hr with ex_intro r' (conj a b) => ex_intro _ r' (conj a (b E hE)) end))
    (conj hc (conj o1 (conj o2 (conj T1 (conj T2 (fun e => common_type_step (CT e) (ex_intro _ r1 h1) (ex_intro _ r2 h2) P1 P2)))))))).
Qed.

(** ** Row [Deqwhnf] *)

(** [drbody]'s local [left] ([b = true]) and [right] ([b = false]). *)
Definition lr_tree m rec Γv w1 w2 hK1 hK2 (b : bool) : tree (option (option (option bool))) :=
  o_rec (Cunfold1 P (if b then w1 else w2)) (fun o : option (option tvalue) =>
    match o with
    | Some (Some w') =>
        orec_bind (bindO (callR U oracle m P (Dreduce Γv false w')) (fun '(w'', hK'') =>
          callR U oracle m P (Deqwhnf rec Γv (if b then w'' else w1) (if b then w2 else w'')
            (if b then hK'' else hK1) (if b then hK2 else hK''))))
          (fun res => o_ret (Some (Some res)))
    | Some None => o_ret (Some None)
    | None => o_ret None
    end).

Lemma lr_cd m rec Γv w1 w2 hK1 hK2 g Γ E hK (b : bool) : IHat g -> InvT m (Deqwhnf rec Γv w1 w2 hK1 hK2) g Γ E ->
  Ext (Deqwhnf rec Γv w1 w2 hK1 hK2) Γ -> tres (pview_t P (if b then w1 else w2)) hK -> vflex (fst hK) <> None ->
  CD (lr_tree m rec Γv w1 w2 hK1 hK2 b).
Proof.
  intros IH hI [hc [o1 [o2 [t1 [t2 CT]]]]] hv hf.
  pose proof (ValueTreeTotal.it_E _ _ _ _ _ _ _ _ _ _ _ _ _ _ hI) as hE.
  destruct (ValueTreeTotal.inv_side wfΣ hNorm hInj hComparison sn wit case_below blk_below case_lets hI eq_refl) as (_ & _ & _ & (r1 & h1 & _) & (r2 & h2 & _)).
  assert (hb : exists rb, wit Γ (if b then w1 else w2) rb) by (destruct b; eauto).
  destruct hb as (rb & hrb).
  apply cd_rec; [exact (proj1 (H_unfold1 Γ _ rb hrb))|]. intros [[w'|]|] hu; try exact I.
  assert (F1 : forall r, wit Γ (if b then w1 else w2) r -> exists r', wit Γ w' r' /\ oelt (celt Γ E r') (celt Γ E r)).
  { intros r hr. destruct (proj2 (H_unfold1 Γ _ r hr) w' hu) as (r' & h' & _ & e).
    exists r'. split; [exact h'|]. exact (ValueTreeTotal.rred1_oelt wfΣ hInj hE (wit_typed _ _ _ hr) (e hK hv hf)). }
  pose proof (child (E' := E) IH (ValueTreeTotal.edge_eqwhnf_reduce wfΣ hNorm hInj hComparison sn wit wit_typed case_below blk_below case_lets m rec Γv w1 w2 hK1 hK2 w' b g Γ E hI F1)
    (conj hc I)) as [D1 P1].
  apply cd_bind; [|intros; exact I].
  apply cd_bindO; [apply cd_callR; exact D1|]. intros [w'' hK''] h''. cbv beta iota.
  destruct (P1 _ (tres_callR m (Dreduce Γv false w') _ h'') w'' hK'' eq_refl) as [[[o'' R''] T''] th''].
  assert (TB : tpres Γ (if b then w1 else w2) w'').
  { refine (tpres_trans _ (red_tpres _) T'').
    - intros r hr. destruct (proj2 (H_unfold1 Γ _ r hr) w' hu) as (r' & h' & _). exists r'. exact h'.
    - intros r hr. destruct (proj2 (H_unfold1 Γ _ r hr) w' hu) as (r' & h' & e & _).
      exists r'. split; [exact h'|exact e]. }
  apply cd_callR.
  refine (proj1 (child (E' := E) IH (ValueTreeTotal.edge_eqwhnf_eqwhnf wfΣ hNorm hInj hComparison sn wit wit_typed case_below blk_below case_lets m rec Γv w1 w2 hK1 hK2
    (if b then w'' else w1) (if b then w2 else w'') (if b then hK'' else hK1) (if b then hK2 else hK'') b g Γ E hI ltac:(destruct b; reflexivity) _) _)).
  - intros r hr. destruct (F1 r hr) as (r' & h' & e'). destruct (R'' r' h') as (r'' & h3 & e3).
    exists r''. split; [destruct b; exact h3|].
    exact (ValueTreeTotal.oele_lt_lt _ _ _ (e3 E hE) e').
  - split; [exact hc|]. destruct b; cbn; (split; [assumption|split; [assumption|split; [assumption|split; [assumption|]]]]); intros e.
    + exact (common_type_step (CT e) (ex_intro _ r1 h1) (ex_intro _ r2 h2) TB tpres_refl).
    + exact (common_type_step (CT e) (ex_intro _ r1 h1) (ex_intro _ r2 h2) tpres_refl TB).
Qed.

(** The record-η step ([veta_t]) under a side call, as an obligation (D1); discharged by [veta_ok] (urp-u7f3u).
    Premises: the side call's context relation, both sides answers of [whnf], a common type of the sides
    (the [rec = true] chain's [common_type]: the other side's projections are injected at the constructor's
    type), and the call's kind above the [Dtelescope] child's. *)
Definition veta_hyp (g : ValueTreeMeasure.ghost) (m : bool) : Prop :=
  forall c Γ E w1 w2 (left : bool) wc wn hKc, InvT m c g Γ E -> ValueTreeTotal.side_call c = Some (w1, w2) ->
    3 < ValueTreeMeasure.kind_of false c -> crel (cctx c) Γ -> wo w1 -> wo w2 -> common_type Γ w1 w2 ->
    (if left then wc = w1 /\ wn = w2 else wc = w2 /\ wn = w1) ->
    tres (pview_t P wc) hKc -> vctor hKc = true ->
    CD (veta_t otree U oracle m P (cctx c) left wc wn hKc).

Lemma row_eqwhnf m rec Γv w1 w2 hK1 hK2 g Γ E : IHat g -> veta_hyp g m -> qwit_spec -> InvT m (Deqwhnf rec Γv w1 w2 hK1 hK2) g Γ E ->
  Ext (Deqwhnf rec Γv w1 w2 hK1 hK2) Γ -> row_ok m (Deqwhnf rec Γv w1 w2 hK1 hK2) Γ.
Proof.
  intros IH VH QW hI hX. split; [|intros; exact I].
  pose proof hX as [hc [[v1 [o1 x1]] [[v2 [o2 x2]] [t1 [t2 CT]]]]].
  destruct (ValueTreeTotal.inv_side wfΣ hNorm hInj hComparison sn wit case_below blk_below case_lets hI eq_refl) as (_ & _ & _ & (r1 & h1 & _) & (r2 & h2 & _)).
  (* ARCH-S: the views come with the call *)
  cbn [drbody otree ot_view].
  assert (QN : forall a ra, wit Γ a ra -> Dom (Cdr U oracle m P (Dqnode Γv a))).
  { intros a ra wa. exact (proj1 (child (E' := E) IH (ValueTreeTotal.edge_side_qnode wfΣ hNorm hInj hComparison sn wit wit_typed
      case_below blk_below case_lets Γv a ra hI eq_refl wa) (conj hc I))). }
  assert (REJ : forall res, CD (vreject_t otree U oracle m P Γv hK1 hK2 res)).
  { intros res. apply vreject_cd; [exact (vqok_cd m Γv hK1 Γ v1 w1 r1 QW x1 o1 h1 t1 QN)|exact (vqok_cd m Γv hK2 Γ v2 w2 r2 QW x2 o2 h2 t2 QN)]. }
  assert (Dn : CD (callR U oracle m P (Dneutral Γv w1 w2 hK1 hK2))).
  { apply cd_callR. refine (proj1 (child (E' := E) IH (ValueTreeTotal.edge_eqwhnf_neutral wfΣ hNorm hInj hComparison sn wit case_below blk_below case_lets m rec Γv w1 w2 hK1 hK2 g Γ E hI) _)).
    split; [exact hc|]. cbn. split; [eexists; split; [exact o1|exact x1]|]. split; [eexists; split; [exact o2|exact x2]|]. split; assumption. }
  assert (L : forall b : bool, vflex (fst (if b then hK1 else hK2)) <> None -> CD (lr_tree m rec Γv w1 w2 hK1 hK2 b)).
  { intros b hf. apply (lr_cd m rec Γv w1 w2 hK1 hK2 g Γ E (if b then hK1 else hK2) b IH hI hX); [destruct b; assumption|exact hf]. }
  destruct (vflex (fst hK1)) as [k1|] eqn:F1; destruct (vflex (fst hK2)) as [k2|] eqn:F2.
  - assert (L1 : CD (lr_tree m rec Γv w1 w2 hK1 hK2 true)) by (apply L; cbn; rewrite F1; discriminate).
    assert (L2 : CD (lr_tree m rec Γv w1 w2 hK1 hK2 false)) by (apply L; cbn; rewrite F2; discriminate).
    assert (UO : CD (orec_bind (if oracle k1 k2 then lr_tree m rec Γv w1 w2 hK1 hK2 true else lr_tree m rec Γv w1 w2 hK1 hK2 false) (fun o =>
        match o with
        | Some (Some r) => o_ret r
        | Some None =>
          orec_bind (if oracle k1 k2 then lr_tree m rec Γv w1 w2 hK1 hK2 false else lr_tree m rec Γv w1 w2 hK1 hK2 true) (fun o' =>
          match o' with
          | Some (Some r) => o_ret r
          | Some None => callR U oracle m P (Dneutral Γv w1 w2 hK1 hK2)
          | None => o_ret None
          end)
        | None => o_ret None
        end))).
    { apply cd_bind; [destruct (oracle k1 k2); assumption|]. intros [[r|]|] _; try exact I.
      apply cd_bind; [destruct (oracle k1 k2); assumption|]. intros [[r'|]|] _; [exact I|exact Dn|exact I]. }
    destruct (vkey_same_g _ _ _ _ _); [|exact UO].
    apply cd_bind; [exact Dn|]. intros [[|]|] _; [exact I|exact UO|exact UO].
  - apply cd_bind; [apply (L true); cbn; rewrite F1; discriminate|]. intros [[r|]|] _; [exact I| |exact I].
    destruct (rec && vctor hK2) eqn:Ev; [|exact (REJ _)].
    apply andb_true_iff in Ev as [Er Ev].
    exact (VH (Deqwhnf rec Γv w1 w2 hK1 hK2) Γ E w1 w2 false w2 w1 hK2 hI eq_refl ltac:(cbn; lia) hc
      (ex_intro _ v1 (conj o1 x1)) (ex_intro _ v2 (conj o2 x2)) (CT Er) (conj eq_refl eq_refl) t2 Ev).
  - apply cd_bind; [apply (L false); cbn; rewrite F2; discriminate|]. intros [[r|]|] _; [exact I| |exact I].
    destruct (rec && vctor hK1) eqn:Ev; [|exact (REJ _)].
    apply andb_true_iff in Ev as [Er Ev].
    exact (VH (Deqwhnf rec Γv w1 w2 hK1 hK2) Γ E w1 w2 true w1 w2 hK1 hI eq_refl ltac:(cbn; lia) hc
      (ex_intro _ v1 (conj o1 x1)) (ex_intro _ v2 (conj o2 x2)) (CT Er) (conj eq_refl eq_refl) t1 Ev).
  - apply cd_callR. refine (proj1 (child (E' := E) IH (ValueTreeTotal.edge_eqwhnf_rigid wfΣ hNorm hInj hComparison sn wit case_below blk_below case_lets m rec Γv w1 w2 hK1 hK2 g Γ E hI) _)).
    split; [exact hc|]. cbn. split; [eexists; split; [exact o1|exact x1]|]. split; [eexists; split; [exact o2|exact x2]|]. split; [assumption|split; assumption].
Qed.

(** ** Row [Drigid] *)

Hypothesis H_vt : H_vtypes_spec (Σ := Σ) (declarations := declarations) Q wit U oracle.

(** Π/Π: the domains, then the codomains under the LEFT domain (the right
    codomain's witness moved there by the domains' verdict, [H_vt]). *)
Lemma rigid_prod m rec Γv w1 w2 na dom cod na' dom' cod' g Γ E :
  IHat g -> InvT m (Drigid rec Γv w1 w2 (HProd na dom cod, []) (HProd na' dom' cod', [])) g Γ E ->
  Ext (Drigid rec Γv w1 w2 (HProd na dom cod, []) (HProd na' dom' cod', [])) Γ ->
  eqb na.(binder_relevance) na'.(binder_relevance) = true ->
  CD (andT (callR U oracle m P (Dtypes Γv dom dom')) (fun _ =>
        applyT P cod [pfresh P #|Γv|] (fun c1 => applyT P cod' [pfresh P #|Γv|] (fun c2 =>
        callR U oracle m P (Dtypes (dom :: Γv) c1 c2))))).
Proof.
  intros IH hI hX hn. pose proof hX as [hc [[v1 [o1 x1]] [[v2 [o2 x2]] [t1 [t2 _]]]]]. change (crel Γv Γ) in hc.
  pose proof (ValueTreeTotal.it_E _ _ _ _ _ _ _ _ _ _ _ _ _ _ hI) as hE.
  destruct (ValueTreeTotal.inv_side wfΣ hNorm hInj hComparison sn wit case_below blk_below case_lets hI eq_refl) as (_ & _ & _ & (r1 & h1 & le1) & (r2 & h2 & le2)).
  destruct (proj2 (H_view Γ v1 w1 r1 x1 o1 h1) _ t1) as (p1 & rp1 & vw1 & _).
  destruct (proj2 (H_view Γ v2 w2 r2 x2 o2 h2) _ t2) as (p2 & rp2 & vw2 & _).
  destruct (rview_prod vw1) as (sA & sB & A & B & -> & hA & cB).
  destruct (rview_prod vw2) as (sA' & sB' & A' & B' & -> & hA' & cB').
  destruct (wit_rtyped h1) as [(T1 & hT1)]. destruct (wit_rtyped h2) as [(T2 & hT2)].
  destruct (typed_rred hT1 rp1) as [hP1]. destruct (typed_rred hT2 rp2) as [hP2].
  pose proof (PCUICAlphaAdmissible.inversion_tProd (wfΣ := wfΣ) hP1) as [jA hB].
  pose proof (PCUICAlphaAdmissible.inversion_tProd (wfΣ := wfΣ) hP2) as [jA' hB'].
  pose proof (PCUICConversionBoundary.conv_boundary_vass_typ jA) as hAs.
  pose proof (PCUICConversionBoundary.conv_boundary_vass_typ jA') as hAs'.
  assert (lt1 : forall e, oelt e (celt Γ E (tProd na sA sB A B)) -> oelt e g.(ValueTreeMeasure.g_c1))
    by (intros e he; exact (below_side hE (wit_typed _ _ _ h1) rp1 le1 he)).
  assert (lt2 : forall e, oelt e (celt Γ E (tProd na' sA' sB' A' B')) -> oelt e g.(ValueTreeMeasure.g_c2))
    by (intros e he; exact (below_side hE (wit_typed _ _ _ h2) rp2 le2 he)).
  apply cd_andT.
  { apply cd_callR.
    pose proof (lt1 _ (sub_oelt0 (Red1aOrd.is_prod_l Σ Γ na sA sB A B) eq_refl (sq (_; hP1)))) as s1.
    pose proof (lt2 _ (sub_oelt0 (Red1aOrd.is_prod_l Σ Γ na' sA' sB' A' B') eq_refl (sq (_; hP2)))) as s2.
    refine (proj1 (child (E' := E) IH (ValueTreeTotal.edge_strict_types wfΣ hNorm hInj hComparison sn wit wit_typed case_below blk_below case_lets Γv dom dom' Γ E A A'
      hI hE hA hA' _) (conj hc I))).
    split; [exact (ValueTreeMeasure.oelt_oele _ _ s1)|]. split; [exact (ValueTreeMeasure.oelt_oele _ _ s2)|left; exact s1]. }
  intros hT. pose proof (tres_callR m (Dtypes Γv dom dom') _ hT) as hG.
  destruct (H_vt m Γv Γ dom dom' A A' (tSort sA) hc hA hA' hAs hG) as [cAA].
  pose proof (PCUICNormalComplete.sort_of_type_unique wfΣ hNorm hInj
    (cumul_typing wfΣ _ Conv _ _ _ cAA).2 hAs') as hsorts.
  apply ReflectEq.eqb_eq in hn.
  pose proof (TemplateElaborationCompleteness.reconstruction_context_assumption wfΣ
    (PCUICContextConversionTyp.cumul_ctx_pb_refl (typing_wf_local hAs)) hn hsorts cAA) as cc.
  pose proof (typing_wf_local hB) as wfl. pose proof (typing_wf_local hB') as wfr.
  pose proof (crel_push Γv Γ na sA A dom hc hA wfl) as hc'.
  assert (hE1 : ValueTreeCore.eassum (Red1aOrdK.Eshift 1 E) (Γ ,, vass na sA A)) by exact (ValueTreeTotal.eassum_shift E Γ [vass na sA A] hE).
  assert (Ex : [pfresh P #|Γv|] = vfresh_args Q #|Γ| [vass na sA A]) by (cbn; rewrite (proj1 hc), Nat.add_0_r; reflexivity).
  assert (Ex' : [pfresh P #|Γv|] = vfresh_args Q #|Γ| [vass na' sA' A']) by (cbn; rewrite (proj1 hc), Nat.add_0_r; reflexivity).
  destruct (proj2 cB (assumptions_vass _ _ _) wfl (ex_intro _ _ (sq hB))) as [D1 R1].
  destruct (proj2 cB' (assumptions_vass _ _ _) wfr (ex_intro _ _ (sq hB'))) as [D2 R2].
  rewrite Ex. apply cd_applyT; [exact D1|]. intros c1 hc1. destruct (R1 c1 hc1) as (rc1 & wc1 & rr1).
  rewrite <- Ex, Ex'. apply cd_applyT; [exact D2|]. intros c2 hc2. destruct (R2 c2 hc2) as (rc2 & wc2 & rr2).
  pose proof (wit_conv_push cc wfl (proj1 (proj2 hc')) wc2) as wc2'.
  apply cd_callR.
  refine (proj1 (child (E' := Red1aOrdK.Eshift 1 E) IH (ValueTreeTotal.edge_strict_types wfΣ hNorm hInj hComparison sn wit wit_typed case_below blk_below case_lets
    (dom :: Γv) c1 c2 (Γ ,, vass na sA A) (Red1aOrdK.Eshift 1 E) rc1 rc2 hI hE1 wc1 wc2' _) (conj hc' I))).
  pose proof (ValueTreeTotal.oele_lt_lt _ _ _ (rred_oele_c hE1 ltac:(constructor; eexists; exact hB) rr1)
    (sub_oelt (E' := Red1aOrdK.Eshift 1 E) (E := E) (Red1aOrd.is_prod_r Σ Γ na sA sB A B) eq_refl (sq (_; hP1)) (Esub_snoc Γ _ E))) as s1.
  assert (hE1' : ValueTreeCore.eassum (Red1aOrdK.Eshift 1 E) (Γ ,, vass na' sA' A'))
    by exact (ValueTreeTotal.eassum_shift E Γ [vass na' sA' A'] hE).
  pose proof (ValueTreeTotal.oele_lt_lt _ _ _
    (ValueTreeMeasure.oele_trans _ _ _ (cel_retype_vass Γ na sA A na' sA' A' _ rc2 cc wfl (wit_typed _ _ _ wc2'))
      (rred_oele_c hE1' ltac:(constructor; eexists; exact hB') rr2))
    (sub_oelt (E' := Red1aOrdK.Eshift 1 E) (E := E) (Red1aOrd.is_prod_r Σ Γ na' sA' sB' A' B') eq_refl (sq (_; hP2)) (Esub_snoc Γ _ E))) as s2.
  split; [exact (ValueTreeMeasure.oelt_oele _ _ (lt1 _ s1))|].
  split; [exact (ValueTreeMeasure.oelt_oele _ _ (lt2 _ s2))|left; exact (lt1 _ s1)].
Qed.


Lemma rigid_default m rec Γv w1 w2 hK1 hK2 g Γ E : IHat g -> veta_hyp g m ->
  InvT m (Drigid rec Γv w1 w2 hK1 hK2) g Γ E -> Ext (Drigid rec Γv w1 w2 hK1 hK2) Γ ->
  CD (if rec && xorb (vctor hK1) (vctor hK2) then
        (if vctor hK1 then veta_t otree U oracle m P Γv true w1 w2 hK1 else veta_t otree U oracle m P Γv false w2 w1 hK2)
      else callR U oracle m P (Dneutral Γv w1 w2 hK1 hK2)).
Proof.
  intros IH VH hI hX. pose proof hX as [hc [o1 [o2 [t1 [t2 CT]]]]].
  destruct (rec && xorb (vctor hK1) (vctor hK2)) eqn:Ev.
  - apply andb_true_iff in Ev as [Er Ev]. destruct (vctor hK1) eqn:E1.
    + exact (VH (Drigid rec Γv w1 w2 hK1 hK2) Γ E w1 w2 true w1 w2 hK1 hI eq_refl ltac:(cbn; lia) hc o1 o2 (CT Er)
        (conj eq_refl eq_refl) t1 E1).
    + destruct (vctor hK2) eqn:E2; [|discriminate].
      exact (VH (Drigid rec Γv w1 w2 hK1 hK2) Γ E w1 w2 false w2 w1 hK2 hI eq_refl ltac:(cbn; lia) hc o1 o2 (CT Er)
        (conj eq_refl eq_refl) t2 E2).
  - apply cd_callR. refine (proj1 (child (E' := E) IH
      (ValueTreeTotal.edge_rigid_neutral wfΣ hNorm hInj hComparison sn wit case_below blk_below case_lets m rec Γv w1 w2 hK1 hK2 g Γ E hI) _)).
    split; [exact hc|]. exact (conj o1 (conj o2 (conj t1 t2))).
Qed.

Lemma row_rigid m rec Γv w1 w2 hK1 hK2 g Γ E : IHat g -> veta_hyp g m -> InvT m (Drigid rec Γv w1 w2 hK1 hK2) g Γ E ->
  Ext (Drigid rec Γv w1 w2 hK1 hK2) Γ -> row_ok m (Drigid rec Γv w1 w2 hK1 hK2) Γ.
Proof.
  intros IH VH hI hX. split; [|intros; exact I].
  pose proof (rigid_default m rec Γv w1 w2 hK1 hK2 g Γ E IH VH hI hX) as D.
  destruct hK1 as [h1 K1], hK2 as [h2 K2]. cbn [drbody].
  destruct h1; try exact D; destruct K1; try exact D; destruct h2; try exact D; destruct K2; try exact D.
  - exact I.
  - destruct (eqb (binder_relevance na) (binder_relevance na0)) eqn:hn; [|exact I].
    exact (rigid_prod m rec Γv w1 w2 na dom cod na0 dom0 cod0 g Γ E IH hI hX hn).
Qed.


Lemma sprop_of_product sA sB : Sort.is_sprop (Sort.sort_of_product sA sB) = Sort.is_sprop sB.
Proof. destruct sA, sB; reflexivity. Qed.

Lemma compare_sort_sprop {s s'} : compare_sort Σ Conv s s' -> Sort.is_sprop s = Sort.is_sprop s'.
Proof.
  intros c. pose proof (PCUICConversionBoundary.compare_sort_relevance c) as e.
  destruct s, s'; try reflexivity; cbn in e; discriminate.
Qed.

(** ** Row [Dcompare] *)

(** The D6 leaf's [vbare_t]: domain on a witness; on a bare η-variable it answers [Some]. *)
Lemma vbare_cd Γ v r : wit Γ v r -> CD (vbare_t otree P v).
Proof.
  intros hr. unfold vbare_t. apply cd_whnfT; [exact (proj1 (H_whnf Γ v r hr))|]. intros w hw.
  destruct (whnf_rred Γ v w hw r hr) as (rw & hrw & _).
  apply cd_bind; [exact (proj1 (H_view Γ v w rw (ex_intro _ Γ (ex_intro _ r hr)) hw hrw))|]. intros [h K] _.
  destruct h; try (cbn; exact I); destruct K; try (cbn; exact I).
  apply cd_rec; [exact (proj1 (H_unfold1 Γ w rw hrw))|]. intros [[?|]|] _; cbn; exact I.
Qed.

Lemma vbare_some Γ E v r : ValueTreeCore.eassum E Γ -> wit Γ v r -> ValueTreeTotal.bare E r ->
  forall o, tres (vbare_t otree P v) o -> exists l, o = Some l.
Proof.
  intros hE hr (i & -> & ei) o ho. destruct (hE i ei) as (d & hd & hb).
  destruct (H_bare Γ v i d hr hd hb) as [_ HB].
  unfold vbare_t, whnfT in ho. destruct (tres_rec_inv _ _ _ ho) as (ow & hw & hk).
  destruct (HB ow hw) as (w & -> & _ & _ & HV & _ & HU). cbn beta iota in hk.
  destruct (tres_bind _ _ _ hk) as (hK & thK & hk2). rewrite (HV hK thK) in hk2.
  destruct (tres_rec_inv _ _ _ hk2) as (o' & hu & hk3). rewrite (HU o' hu) in hk3.
  apply tres_ret_inv in hk3. eauto.
Qed.

Lemma vleaf_cd Γ A' hA v1 v2 r1 r2 : wit Γ v1 r1 -> wit Γ v2 r2 -> CD (vleaf_t otree P A' hA v1 v2).
Proof.
  intros h1 h2. unfold vleaf_t. apply cd_bind; [exact (vbare_cd _ _ _ h1)|]. intros o1 _.
  apply cd_bind; [exact (vbare_cd _ _ _ h2)|]. intros o2 _. destruct o1, o2; exact I.
Qed.

Lemma vleaf_bare Γ E A' hA v1 v2 r1 r2 : ValueTreeCore.eassum E Γ -> wit Γ v1 r1 -> wit Γ v2 r2 ->
  ValueTreeTotal.bare E r1 -> ValueTreeTotal.bare E r2 -> tres (vleaf_t otree P A' hA v1 v2) None -> False.
Proof.
  intros hE h1 h2 b1 b2 h. unfold vleaf_t in h.
  destruct (tres_bind _ _ _ h) as (o1 & t1 & h'). destruct (tres_bind _ _ _ h') as (o2 & t2 & h'').
  destruct (vbare_some _ _ _ _ hE h1 b1 _ t1) as (l1 & ->). destruct (vbare_some _ _ _ _ hE h2 b2 _ t2) as (l2 & ->).
  apply tres_ret_inv in h''. discriminate.
Qed.

(** The Π-η child's type: from ANY witness of [A] (reduced to [A'], viewed
    as a product), the codomain applied to the fresh level has a witness at
    the chosen context [Γ ,, vass na sA A0], strictly below. *)
Lemma prod_cod_any {Γ E A A' vA na dom cod c sA A0} :
  (exists Γ' r', wit Γ' vA r') -> G (Cwhnf P vA) (Some A') -> tres (pview_t P A') (HProd na dom cod, []) ->
  (forall r, wit Γ A r -> exists r', wit Γ A' r' /\ rredk Γ r r') ->
  G (Capply P cod (vfresh_args Q #|Γ| [vass na sA A0])) (Some c) ->
  wit Γ dom A0 -> typing Σ Γ A0 (tSort sA) -> wf_local Σ (Γ ,, vass na sA A0) ->
  vctx_ok declarations Q (Γ ,, vass na sA A0) ->
  forall rA, wit Γ A rA -> exists rc, wit (Γ ,, vass na sA A0) c rc /\
    Red1aOrdK.elt (Σ := Σ) (Γ ,, vass na sA A0, ValueTreeCore.Eη E, rc) (Γ, E, rA).
Proof.
  intros xA oA thK RA hc wA0 tA0 wfl okl rA wA.
  destruct (RA rA wA) as (rA' & wA' & rr).
  destruct (proj2 (H_view Γ vA A' rA' xA oA wA') _ thK) as (p & rp & vw & _).
  destruct (rview_prod vw) as (sA' & sB' & A1 & B1 & -> & wA1 & cB1).
  destruct (wit_rtyped wA) as [(T & hT)].
  pose proof (rredk_trans rr (rredc_rredk rp)) as rrP.
  destruct (typed_rredk hT rrP) as [hP].
  pose proof (PCUICAlphaAdmissible.inversion_tProd (wfΣ := wfΣ) hP) as [jA1 hB1].
  pose proof (PCUICConversionBoundary.conv_boundary_vass_typ jA1) as tA1.
  destruct (wit_conv wA0 wA1 tA0) as [cAA].
  pose proof (PCUICNormalComplete.sort_of_type_unique wfΣ hNorm hInj (cumul_typing wfΣ _ Conv _ _ _ cAA).2 tA1) as hsorts.
  pose proof (TemplateElaborationCompleteness.reconstruction_context_assumption wfΣ
    (PCUICContextConversionTyp.cumul_ctx_pb_refl (typing_wf_local tA0)) (na := na) (na' := na) eq_refl hsorts cAA) as cc.
  pose proof (typing_wf_local hB1) as wfr.
  destruct (proj2 cB1 (assumptions_vass _ _ _) wfr (ex_intro _ _ (sq hB1))) as [_ R1].
  destruct (R1 c hc) as (rc & wc & [rrc _]).
  pose proof (wc' := wit_conv_push cc wfl okl wc).
  exists rc. split; [exact wc'|].
  apply (Red1aOrdK.ele_elt_elt _ (Γ ,, vass na sA' A1, ValueTreeCore.Eη E, rc)).
  { apply Red1aOrdK.ele_image; [|exact (wit_typed _ _ _ wc')].
    apply Red1aOrdK.img_retype; [exact cc|exact wfl|].
    intros [|i] d d' e e'; cbn in e, e'; [injection e as <-; injection e' as <-; reflexivity|congruence]. }
  eapply Red1aOrdK.ele_elt_elt; [exact (ValueTreeTotal.rred_ele wfΣ hInj (sq (_; hB1)) rrc)|].
  eapply Red1aOrdK.elt_ele_elt; [|exact (ValueTreeTotal.rred_k_ele wfΣ hInj (wit_typed _ _ _ wA) (rredk_k rrP))].
  apply (ValueTreeMeasure.sub_elt (Red1aOrd.is_prod_r Σ Γ na sA' sB' A1 B1) eq_refl (Esub_eta Γ _ E)).
  exact (sq (_; hB1)).
Qed.

(** The Π-η branch: [v1], [v2] and the codomain applied to the fresh level,
    then the [Dcompare] child under the left domain, its η-variable the new level. *)
Lemma compare_eta m Γv A s v1 v2 g Γ E A' vA na dom cod rA s' r1 r2 :
  IHat g -> InvT m (Dcompare Γv A s v1 v2) g Γ E -> g.(ValueTreeMeasure.g_kind) = 10 -> crel Γv Γ ->
  wit Γ A rA -> typing Σ Γ rA (tSort s') -> Sort.is_sprop s = Sort.is_sprop s' ->
  (forall r, wit Γ v1 r -> ∥ typing Σ Γ r rA ∥) -> (forall r, wit Γ v2 r -> ∥ typing Σ Γ r rA ∥) ->
  wit Γ v1 r1 -> wit Γ v2 r2 ->
  (exists Γ' r', wit Γ' vA r') -> G (Cwhnf P vA) (Some A') -> (forall r, wit Γ A r -> exists r', wit Γ A' r' /\ rredk Γ r r') ->
  tres (pview_t P A') (HProd na dom cod, []) ->
  CD (applyT P v1 [pfresh P #|Γv|] (fun w1 => applyT P v2 [pfresh P #|Γv|] (fun w2 =>
      applyT P cod [pfresh P #|Γv|] (fun c => callR U oracle m P (Dcompare (dom :: Γv) c s w1 w2))))).
Proof.
  intros IH hI k10 hc wA tA hsp ty1 ty2 h1 h2 xA oA RA thK.
  pose proof (ValueTreeTotal.it_E _ _ _ _ _ _ _ _ _ _ _ _ _ _ hI) as hE.
  destruct (RA rA wA) as (rA' & wA' & rrA).
  destruct (proj2 (H_view Γ vA A' rA' xA oA wA') _ thK) as (p & rp & vw & _).
  destruct (rview_prod vw) as (sA & sB & A0 & B & -> & wA0 & cB).
  pose proof (rredk_trans rrA (rredc_rredk rp)) as rrP.
  destruct (typed_rredk tA rrP) as [tP].
  pose proof (PCUICAlphaAdmissible.inversion_tProd (wfΣ := wfΣ) tP) as [jA hB].
  pose proof (PCUICConversionBoundary.conv_boundary_vass_typ jA) as tA0.
  pose proof (typing_wf_local hB) as wfl.
  pose proof (crel_push Γv Γ na sA A0 dom hc wA0 wfl) as hc'.
  assert (Ex : [pfresh P #|Γv|] = vfresh_args Q #|Γ| [vass na sA A0]) by (cbn; rewrite (proj1 hc), Nat.add_0_r; reflexivity).
  assert (hx : wit (Γ ,, vass na sA A0) (pfresh P #|Γv|) (tRel 0)).
  { pose proof (H_fresh Γ [vass na sA A0] 0 (proj1 (proj2 hc)) (assumptions_vass _ _ _) wfl ltac:(cbn; lia)) as hf.
    rewrite (proj1 hc). rewrite Nat.add_0_r in hf. exact hf. }
  assert (ETA : forall v r, (forall r, wit Γ v r -> ∥ typing Σ Γ r rA ∥) -> wit Γ v r ->
     ∥ typing Σ (Γ ,, vass na sA A0) (tApp na sA sB (lift0 1 A0) (lift 1 1 B) (lift0 1 r) (tRel 0)) B ∥).
  { intros v r ty hr. destruct (ty r hr) as [tr]. destruct (typing_rredk_ty tr tA rrP) as [tr'].
    exact (PCUICConversionCongruence.eta_expansion_typing (sq wfΣ) (sq tP) (sq tr')). }
  assert (AP : forall v r, (forall r, wit Γ v r -> ∥ typing Σ Γ r rA ∥) -> wit Γ v r ->
     Dom (Capply P v [pfresh P #|Γv|]) /\ forall w, G (Capply P v [pfresh P #|Γv|]) (Some w) ->
       exists r', wit (Γ ,, vass na sA A0) w r' /\
         rredc (Γ ,, vass na sA A0) (tApp na sA sB (lift0 1 A0) (lift 1 1 B) (lift0 1 r) (tRel 0)) r').
  { intros v r ty hr. destruct (ETA v r ty hr) as [te].
    exact ((H_apply (Γ ,, vass na sA A0) (lift0 1 r) [mk_app_annot na sA sB (lift0 1 A0) (lift 1 1 B) (tRel 0)] B v
      [pfresh P #|Γv|] te (H_wit_lift Γ [vass na sA A0] v r hr (assumptions_vass _ _ _) wfl)
      (Forall2_cons _ _ hx (Forall2_nil _)))). }
  assert (SIDE : forall v w, (forall r, wit Γ v r -> ∥ typing Σ Γ r rA ∥) -> G (Capply P v [pfresh P #|Γv|]) (Some w) ->
    forall r, wit Γ v r -> exists r', wit (Γ ,, vass na sA A0) w r' /\
      oele (celt (Γ ,, vass na sA A0) (ValueTreeCore.Eη E) r') (celt Γ E r)).
  { intros v w ty hw r hr. destruct (proj2 (AP v r ty hr) w hw) as (r' & wr' & rr').
    exists r'. split; [exact wr'|]. destruct (ETA v r ty hr) as [te].
    exact (ValueTreeTotal.eta_side_oele wfΣ hInj hE wfl te (ValueTypedChain.rredc_reds_a rr')). }
  destruct (AP v1 r1 ty1 h1) as [D1 _].
  apply cd_applyT; [exact D1|]. intros w1 hw1.
  destruct (AP v2 r2 ty2 h2) as [D2 _].
  apply cd_applyT; [exact D2|]. intros w2 hw2.
  destruct (proj2 cB (assumptions_vass _ _ _) wfl (ex_intro _ _ (sq hB))) as [D3 R3].
  rewrite <- Ex in D3, R3.
  apply cd_applyT; [exact D3|]. intros c hc3.
  destruct (R3 c hc3) as (rc & wc & rrc).
  destruct (typed_rred hB rrc) as [tc].
  rewrite Ex in hc3.
  apply cd_callR.
  refine (proj1 (child (E' := ValueTreeCore.Eη E) IH
    (ValueTreeTotal.edge_compare_eta wfΣ hNorm hInj hComparison sn wit wit_typed case_below blk_below case_lets m Γv A s v1 v2 g Γ E (dom :: Γv) c s w1 w2
       (Γ ,, vass na sA A0) (ValueTreeCore.Eη E) hI k10
       (ValueTreeTotal.eassum_eta E Γ (vass na sA A0) eq_refl hE)
       (SIDE v1 w1 ty1 hw1) (SIDE v2 w2 ty2 hw2)
       (prod_cod_any xA oA thK RA hc3 wA0 tA0 wfl (proj1 (proj2 hc')))) _)).
  split; [exact hc'|].
  exists rc, sB. split; [exact wc|]. split; [constructor; exact tc|]. split.
  { rewrite hsp, <- (sprop_of_product sA sB).
    exact (compare_sort_sprop (PCUICNormalComplete.sort_of_type_unique wfΣ hNorm hInj tP (type_Prod _ _ _ _ _ _ _ jA hB))). }
  assert (TW : forall v w r, (forall r, wit Γ v r -> ∥ typing Σ Γ r rA ∥) -> wit Γ v r ->
       G (Capply P v [pfresh P #|Γv|]) (Some w) ->
       forall r', wit (Γ ,, vass na sA A0) w r' -> ∥ typing Σ (Γ ,, vass na sA A0) r' rc ∥).
  { intros v w r ty hr hw r' hr'. destruct (proj2 (AP v r ty hr) w hw) as (r0 & w0 & rr0).
    destruct (ETA v r ty hr) as [te]. destruct (typed_rred te rr0) as [t0].
    destruct (wit_typing w0 t0 hr') as [t'].
    exact (typing_rred_ty t' hB rrc). }
  split; [exact (TW v1 w1 r1 ty1 h1 hw1)|exact (TW v2 w2 r2 ty2 h2 hw2)].
Qed.

Lemma row_compare m Γv A s v1 v2 g Γ E : qwit_spec -> IHat g -> InvT m (Dcompare Γv A s v1 v2) g Γ E ->
  Ext (Dcompare Γv A s v1 v2) Γ -> row_ok m (Dcompare Γv A s v1 v2) Γ.
Proof.
  intros QW IH hI hX. split; [|intros; exact I].
  pose proof hX as [hc (rA & s' & wA & [tA] & hsp & ty1 & ty2)]. change (crel Γv Γ) in hc.
  pose proof (ValueTreeTotal.it_E _ _ _ _ _ _ _ _ _ _ _ _ _ _ hI) as hE.
  pose proof (ValueTreeTotal.it_body _ _ _ _ _ _ _ _ _ _ _ _ _ _ hI) as (rA0 & wA0 & hb).
  assert (W1 : exists r1, wit Γ v1 r1) by (destruct hb as [(_ & _ & (r1 & h1 & _) & _)|(_ & _ & r1 & _ & h1 & _)]; eauto).
  assert (W2 : exists r2, wit Γ v2 r2) by (destruct hb as [(_ & _ & _ & (r2 & h2 & _))|(_ & _ & _ & r2 & _ & h2 & _)]; eauto).
  destruct W1 as (r1 & h1), W2 as (r2 & h2).
  cbn [drbody otree ot_fast pfast].
  destruct (Sort.is_sprop s) eqn:es; [exact I|].
  pose proof (child (E' := E) IH (ValueTreeTotal.edge_compare_reduce wfΣ hNorm hInj hComparison sn wit wit_typed case_below blk_below case_lets m Γv A s v1 v2 g Γ E hI)
    (conj hc I)) as [D0 P0].
  apply cd_bindO; [apply cd_callR; exact D0|]. intros [A' hK] hA'. cbv beta iota.
  pose proof (P0 _ (tres_callR m (Dreduce Γv true A) _ hA') A' hK eq_refl) as [[[vA [oA xA]] RA] thK].
  destruct (RA rA wA) as (rA' & wA' & rrA).
  destruct (negb _); [exact I|].
  apply cd_bindO.
  { apply (vqok_cd m Γv hK Γ vA A' rA' QW xA oA wA' thK). intros a ra wa.
    exact (proj1 (child (E' := E) IH (ValueTreeTotal.edge_compare_qnode wfΣ hNorm hInj hComparison sn wit wit_typed
      case_below blk_below case_lets m Γv A s v1 v2 g Γ E Γv a ra hI wa) (conj hc I))). }
  intros qA _. destruct (negb qA); [exact I|].
  apply cd_bind; [exact (vleaf_cd Γ A' hK v1 v2 r1 r2 h1 h2)|]. intros [lf|] hlf; [exact I|].
  assert (k10 : g.(ValueTreeMeasure.g_kind) = 10).
  { destruct hb as [(k & _)|(_ & _ & b1 & b2 & x1 & x2 & bb1 & bb2)]; [exact k|].
    exfalso. exact (vleaf_bare Γ E A' hK v1 v2 b1 b2 hE x1 x2 bb1 bb2 hlf). }
  assert (EQ : forall rec, CD (callR U oracle m P (Deqappr rec Γv v1 v2))).
  { intros rec. apply cd_callR.
    exact (proj1 (child (E' := E) IH (ValueTreeTotal.edge_compare_eqappr wfΣ hNorm hInj hComparison sn wit case_below blk_below case_lets m Γv A s v1 v2 g Γ E rec hI k10)
      (conj hc (fun _ => ex_intro _ rA (conj ty1 ty2))))). }
  destruct hK as [h K]. destruct h; try exact (EQ false).
  - destruct K; [|exact (EQ false)].
    exact (compare_eta m Γv A s v1 v2 g Γ E A' vA na dom cod rA s' r1 r2 IH hI k10 hc wA tA (eq_trans es hsp) ty1 ty2 h1 h2 xA oA RA thK).
  - destruct (vdecl_ind_g _ _ _) as [[md id]|]; [|exact I].
    destruct (_ id); [|exact (EQ false)].
    apply cd_bind; [exact (EQ true)|]. intros; exact I.
Qed.

(** ** Row [Dtelescope] *)

Hypothesis H_vc : H_vcompare_spec (Σ := Σ) (declarations := declarations) Q wit U oracle.

Lemma row_telescope m Γv values tel inj j xs ys g Γ E : IHat g ->
  InvT m (Dtelescope Γv values tel inj j xs ys) g Γ E -> Ext (Dtelescope Γv values tel inj j xs ys) Γ ->
  row_ok m (Dtelescope Γv values tel inj j xs ys) Γ.
Proof.
  intros IH hI [hc hT]. change (crel Γv Γ) in hc.
  pose proof (ValueTreeTotal.it_body _ _ _ _ _ _ _ _ _ _ _ _ _ _ hI) as (_ & _ & hpos).
  split; cycle 1.
  { (* the verdict *)
    intros v hv ev. subst v. destruct tel as [|d tel']; [exact I|].
    cbn [ext_body tele_ok] in hT. cbn [drbody] in hv. cbn [tele_post].
    destruct (TemplateBasicAst.decl_body d) eqn:eb.
    - destruct hT as [Dj K].
      destruct (tres_bindO _ _ _ hv) as (bv' & hbv' & hk).
      split; [exists bv'; exact hbv'|]. intros bv hbv.
      pose proof (tres_det _ _ _ hbv hbv') as e. injection e as <-.
      exact (proj2 (child (E' := E) IH (ValueTreeTotal.edge_telescope_telescope wfΣ hNorm hInj hComparison sn wit case_below blk_below case_lets
        m Γv values (d :: tel') inj j xs ys (bv :: values) tel' inj (S j) xs ys g Γ E hI ltac:(cbn; lia) hpos)
        (conj hc (K bv hbv))) _ (tres_callR m (Dtelescope Γv (bv :: values) tel' inj (S j) xs ys) _ hk) eq_refl).
    - destruct xs as [|x xs'], ys as [|y ys']; try exact I.
      destruct hT as [Dj K].
      destruct (tres_bindO _ _ _ hv) as (ty' & hty' & hk).
      split; [exists ty'; exact hty'|]. intros ty hty.
      pose proof (tres_det _ _ _ hty hty') as e. injection e as <-.
      destruct (tres_andT_true _ _ hk) as [hc1 hc2].
      pose proof (hG := tres_callR m (Dcompare Γv ty (TemplateConversion.template_relevance_sort
        d.(TemplateBasicAst.decl_name).(binder_relevance)) x y) _ hc1).
      destruct (K ty hty) as (rA & s' & wA & [tA] & hs & t1 & t2 & cont).
      inversion hpos as [|? ? ? ? hp hrest]; subst.
      split.
      + intros rA0 s0 rx ry wA0 tA0 hs0 wx wy tx ty0.
        exact (H_vc m Γv Γ ty _ x y rA0 s0 rx ry hc wA0 tA0 hs0 wx wy tx ty0 hG).
      + assert (V : forall rx ry, wit Γ x rx -> wit Γ y ry -> ∥ cumulSpec0 typing Σ Γ Conv rx ry rA ∥).
        { intros rx ry wx wy. destruct (t1 rx wx) as [tx]. destruct (t2 ry wy) as [ty'].
          exact (H_vc m Γv Γ ty _ x y rA s' rx ry hc wA tA hs wx wy tx ty' hG). }
        exact (proj2 (child (E' := E) IH (ValueTreeTotal.edge_telescope_telescope wfΣ hNorm hInj hComparison sn wit case_below blk_below case_lets
          m Γv values (d :: tel') inj j (x :: xs') (y :: ys') (x :: values) tel' inj (S j) xs' ys' g Γ E hI ltac:(cbn; lia) hrest)
          (conj hc (cont V))) _ (tres_callR m (Dtelescope Γv (x :: values) tel' inj (S j) xs' ys') _ hc2) eq_refl). }
  destruct tel as [|d tel']; cbn [drbody].
  { destruct xs, ys; exact I. }
  cbn [ext_body tele_ok] in hT.
  destruct (TemplateBasicAst.decl_body d) eqn:eb.
  - destruct hT as [Dj K]. apply cd_bindO; [exact Dj|]. intros bv hbv. apply cd_callR.
    exact (proj1 (child (E' := E) IH (ValueTreeTotal.edge_telescope_telescope wfΣ hNorm hInj hComparison sn wit case_below blk_below case_lets
      m Γv values (d :: tel') inj j xs ys (bv :: values) tel' inj (S j) xs ys g Γ E hI ltac:(cbn; lia) hpos)
      (conj hc (K bv hbv)))).
  - destruct xs as [|x xs'], ys as [|y ys']; try exact I.
    destruct hT as [Dj K]. apply cd_bindO; [exact Dj|]. intros ty hty.
    destruct (K ty hty) as (rA & s' & wA & [tA] & hs & t1 & t2 & cont).
    inversion hpos as [|? ? ? ? hp hrest]; subst.
    apply cd_andT.
    + apply cd_callR.
      exact (proj1 (child (E' := E) IH (ValueTreeTotal.edge_pos_compare wfΣ hNorm hInj hComparison sn wit wit_typed case_below blk_below case_lets
        Γv ty _ x y rA hI eq_refl hp wA) (conj hc (ex_intro _ rA (ex_intro _ s' (conj wA (conj (sq tA) (conj hs (conj t1 t2))))))))).
    + intros hT'. pose proof (tres_callR m (Dcompare Γv ty (TemplateConversion.template_relevance_sort
        d.(TemplateBasicAst.decl_name).(binder_relevance)) x y) _ hT') as hG. apply cd_callR.
      assert (V : forall rx ry, wit Γ x rx -> wit Γ y ry -> ∥ cumulSpec0 typing Σ Γ Conv rx ry rA ∥).
      { intros rx ry wx wy. destruct (t1 rx wx) as [tx]. destruct (t2 ry wy) as [ty'].
        exact (H_vc m Γv Γ ty _ x y rA s' rx ry hc wA tA hs wx wy tx ty' hG). }
      exact (proj1 (child (E' := E) IH (ValueTreeTotal.edge_telescope_telescope wfΣ hNorm hInj hComparison sn wit case_below blk_below case_lets
        m Γv values (d :: tel') inj j (x :: xs') (y :: ys') (x :: values) tel' inj (S j) xs' ys' g Γ E hI ltac:(cbn; lia) hrest)
        (conj hc (cont V)))).
Qed.

(** ** Row [Dargs] ([ValueDriverSoundC.lv_args_step] on witnesses) *)

Local Abbreviation conv_retarget := (PCUICAlphaAdmissible.conv_retarget (wfΣ := wfΣ)).

(** Applying a closure ([clos_wit]'s first component) to a typed argument. *)
Lemma conv_trans {Γ t u v A} : cumulSpec0 typing Σ Γ Conv t u A -> cumulSpec0 typing Σ Γ Conv u v A ->
  cumulSpec0 typing Σ Γ Conv t v A.
Proof.
  intros c1 c2. eapply cumul_Trans; [|exact c1|exact c2].
  pose proof wfΣ as hw. exact (wf_local_closed_context (typing_wf_local (cumul_typing wfΣ _ Conv _ _ _ c1).1)).
Qed.

Lemma clos_apply {Γ na sA A1 cod B1 sB x a} :
  clos_wit (Σ := Σ) Q wit Γ [vass na sA A1] cod B1 ->
  lift_typing0 (typing Σ Γ) (j_vass_s na A1 sA) -> typing Σ (Γ ,, vass na sA A1) B1 (tSort sB) ->
  wit Γ x a -> typing Σ Γ a A1 ->
  Dom (Capply P cod [x]) /\ forall ty2, G (Capply P cod [x]) (Some ty2) ->
    exists r2 T0 s0, wit Γ ty2 r2 /\ ∥ typing Σ (Γ ,, vass na sA A1) B1 T0 ∥ /\
      ∥ cumulSpec0 typing Σ Γ Conv (B1 {0 := a}) r2 (T0 {0 := a}) ∥ /\ ∥ typing Σ (Γ ,, vass na sA A1) T0 (tSort s0) ∥.
Proof.
  intros hcl binder tB1 wx ta. pose proof (CA := clos_wit_app (Σ := Σ) Q wit hcl).
  destruct (PCUICAnnotatedTypingBoundary.annotated_typing_boundary (wfΣ := wfΣ) tB1) as [s0 tT0].
  pose proof (tlam := type_Lambda _ _ _ _ _ _ _ _ binder tT0 tB1).
  pose proof (tR := type_App _ _ _ _ _ _ _ _ _ binder tT0 tlam ta).
  (* the β step is non-block: [rredc_of_nb] (W3d-3; no [ValueRep.reds_cumul]) *)
  pose proof (rb := ValueTypedChain.rredc_of_nb wfΣ hInj (Red1aNb.reds_nb_one Σ (Red1aNb.rn_beta Σ Γ na sA s0 A1 (tSort sB) na sA s0 A1 (tSort sB) B1 a))).
  destruct (typed_rred tR rb) as [tsub].
  destruct (CA [x] [a] (Forall2_cons _ _ wx (Forall2_nil _)) (subslet_ass_tip ta) (ex_intro _ _ (sq tsub))) as [D R].
  split; [exact D|]. intros ty2 h2.
  destruct (R ty2 h2) as (r2 & w2 & rr2). exists r2, (tSort sB), s0. split; [exact w2|]. split; [constructor; exact tB1|].
  split; [|constructor; exact tT0].
  exact (conv_rred tsub rr2).
Qed.

Lemma args_step {Γ ty cur x xs y ys f g F zs1 zs2 ty' na dom cod} :
  args_pre Γ ty cur (x :: xs) (y :: ys) f g F zs1 zs2 ->
  reduced true Γ ty ty' -> tres (pview_t P ty') (HProd na dom cod, []) ->
  exists a zs1' b zs2' sA A1, zs1 = a :: zs1' /\ zs2 = b :: zs2' /\
    wit Γ dom A1 /\ ∥ typing Σ Γ A1 (tSort sA) ∥ /\
    Sort.is_sprop (TemplateConversion.template_relevance_sort na.(binder_relevance)) = Sort.is_sprop sA /\
    wit Γ x a.(aa_arg) /\ wit Γ y b.(aa_arg) /\ ∥ typing Σ Γ a.(aa_arg) A1 ∥ /\ ∥ typing Σ Γ b.(aa_arg) A1 ∥ /\
    (∥ cumulSpec0 typing Σ Γ Conv a.(aa_arg) b.(aa_arg) A1 ∥ ->
       Dom (Capply P cod [x]) /\ Dom (Capply P cur [x]) /\
       forall ty2 cur2, G (Capply P cod [x]) (Some ty2) -> G (Capply P cur [x]) (Some cur2) ->
         exists F', args_pre Γ ty2 cur2 xs ys (mkApp a f) (mkApp b g) F' zs1' zs2').
Proof.
  intros (hF & [fF] & [agreed] & (T & [left]) & (U' & [right]) & m1 & m2 & c & hc & [fc]) [[vty [oty xty]] RD] thK.
  destruct zs1 as [|a zs1']; [inversion m1|]. destruct zs2 as [|b zs2']; [inversion m2|].
  cbn [map] in m1, m2. inversion m1 as [|? ? ? ? mx m1']; subst. inversion m2 as [|? ? ? ? my m2']; subst.
  destruct (RD F hF) as (r' & wr' & rrF).
  destruct (proj2 (H_view Γ vty ty' r' xty oty wr') _ thK) as (p & rp & vw & _).
  destruct (rview_prod vw) as (sA & sB & A1 & B1 & -> & wA1 & cB1).
  pose proof (rrP := rredk_trans rrF (rredc_rredk rp)).
  destruct (PCUICAnnotatedTypingBoundary.annotated_typing_boundary (wfΣ := wfΣ) fF) as [s sortedF].
  destruct (ValueTreeTotal.rred_kn_cumul wfΣ hInj sortedF rrP) as [[converted] [sortedH]].
  assert (new_left : typing Σ Γ f (tProd na sA sB A1 B1)) by (eapply type_Cumul; [exact fF|exact sortedH|exact converted]).
  pose proof (new_right := (cumul_typing wfΣ _ Conv _ _ _ (conv_retarget agreed new_left)).2).
  change (typing Σ Γ (mkApps (mkApp a f) zs1') T) in left.
  change (typing Σ Γ (mkApps (mkApp b g) zs2') U') in right.
  destruct (TemplateConversionSimulations.TemplateConversionSpine.template_mkApps_components_typed left) as [[F0 prefix_left] _].
  destruct (TemplateConversionSimulations.TemplateConversionSpine.template_mkApps_components_typed right) as [[G0 prefix_right] _].
  pose proof (a_left := PCUICAnnotatedSpine.annotated_app_argument prefix_left).
  pose proof (b_right := PCUICAnnotatedSpine.annotated_app_argument prefix_right).
  pose proof (a_new := TemplateConversionAgreementsFuel.TemplateConversionPositive.template_argument_retyping wfΣ hInj
    (PCUICAnnotatedSpine.annotated_app_head prefix_left) a_left new_left).
  pose proof (b_new := TemplateConversionAgreementsFuel.TemplateConversionPositive.template_argument_retyping wfΣ hInj
    (PCUICAnnotatedSpine.annotated_app_head prefix_right) b_right new_right).
  pose proof (binder := (PCUICAlphaAdmissible.inversion_tProd (wfΣ := wfΣ) sortedH).1).
  pose proof (domain := PCUICConversionBoundary.conv_boundary_vass_typ binder).
  exists a, zs1', b, zs2', sA, A1. split; [reflexivity|]. split; [reflexivity|].
  split; [exact wA1|]. split; [exact (sq domain)|].
  split; [exact (TemplateConversionAgreements.TemplateConversionPositive.template_binder_relevance_sort binder)|].
  split; [exact mx|]. split; [exact my|]. split; [exact (sq a_new)|]. split; [exact (sq b_new)|].
  intros [arguments].
  destruct (TemplateConversionSimulations.TemplateConversionSpine.template_application_heterogeneous_conversion
      wfΣ hInj (a := a) (b := b)
      (fun X Y atX atY => sq (conv_retarget agreed atX))
      (fun X Y atX atY => sq (conv_retarget arguments atX))
      _ _ prefix_left prefix_right) as [prefix_agreement].
  pose proof (prefix_type := TemplateConversionFoundations.TemplateConversionInferenceSoundness.template_application_retyping
    wfΣ hInj (PCUICAnnotatedSpine.annotated_app_head prefix_left) a_left new_left).
  destruct (PCUICAnnotatedTypingBoundary.annotated_typing_boundary (wfΣ := wfΣ) prefix_type) as [sB' sortedB].
  (* the current value at the argument *)
  pose proof (cF := (cumul_typing wfΣ _ Conv _ _ _ fc).2).
  assert (cH : typing Σ Γ c (tProd na sA sB A1 B1)) by (eapply type_Cumul; [exact cF|exact sortedH|exact converted]).
  pose proof (fhead := PCUICAnnotatedSpine.annotated_app_head prefix_left).
  destruct (PCUICAnnotatedTypingBoundary.annotated_typing_boundary (wfΣ := wfΣ) fhead) as [sP sortedP].
  pose proof (prods := cumul_Sym _ _ _ Conv _ _ _ (PCUICComputationalNormalSound.ComputationalSoundness.chain_comparison_at_sort wfΣ
      (PCUICAnnotatedTypingUnique.typing_unique wfΣ Γ f _ _ fhead new_left) sortedP)).
  assert (cA : typing Σ Γ c (tProd (aa_name a) (aa_sdom a) (aa_scod a) (aa_dom a) (aa_cod a))).
  { eapply type_Cumul; [exact cH|exact sortedP|exact prods]. }
  pose proof (capp := TemplateConversionFoundations.TemplateConversionInferenceSoundness.template_application_retyping
    wfΣ hInj cA a_left cA).
  destruct (clos_apply cB1 binder (PCUICAlphaAdmissible.inversion_tProd (wfΣ := wfΣ) sortedH).2 mx a_new) as [Dcod Rcod].
  destruct (H_apply Γ c [a] _ cur [x] capp hc (Forall2_cons _ _ mx (Forall2_nil _))) as [Dcur Rcur].
  split; [exact Dcod|]. split; [exact Dcur|].
  intros ty2 cur2 h2 hc2.
  destruct (Rcod ty2 h2) as (r2 & T0 & s0 & w2 & _ & [convB] & _).
  pose proof (convB' := conv_retarget convB sortedB).
  pose proof (sortedB2 := (cumul_typing wfΣ _ Conv _ _ _ convB').2).
  assert (prefix_B' : typing Σ Γ (mkApp a f) r2) by (eapply type_Cumul; [exact prefix_type|exact sortedB2|exact convB']).
  destruct (Rcur cur2 hc2) as (c2 & wc2 & rrc2).
  destruct (conv_rred capp rrc2) as [convc2].
  destruct (TemplateConversionSimulations.TemplateConversionSpine.template_application_heterogeneous_conversion
      wfΣ hInj (a := a) (b := a)
      (fun X Y atX atY => sq (conv_retarget fc atX))
      (fun X Y atX atY => sq (cumul_Refl typing Σ Γ Conv _ _ atX))
      _ _ prefix_left capp) as [fc_app].
  pose proof (fc1 := conv_retarget fc_app prefix_B').
  pose proof (cB' := (cumul_typing wfΣ _ Conv _ _ _ fc1).2).
  pose proof (fc2 := conv_trans fc1 (conv_retarget convc2 cB')).
  exists r2. split; [exact w2|]. split; [constructor; exact prefix_B'|].
  split; [constructor; exact (conv_retarget prefix_agreement prefix_B')|].
  split; [exists T; constructor; exact left|]. split; [exists U'; constructor; exact right|].
  split; [exact m1'|]. split; [exact m2'|].
  exists c2. split; [exact wc2|]. constructor; exact fc2.
Qed.

Lemma row_args m Γv ty cur xs ys g Γ E : IHat g -> InvT m (Dargs Γv ty cur xs ys) g Γ E ->
  Ext (Dargs Γv ty cur xs ys) Γ -> row_ok m (Dargs Γv ty cur xs ys) Γ.
Proof.
  intros IH hI [hc (f0 & g0 & F0 & zs10 & zs20 & AP0)]. change (crel Γv Γ) in hc.
  pose proof (ValueTreeTotal.it_body _ _ _ _ _ _ _ _ _ _ _ _ _ _ hI) as (_ & _ & hpos & rty & wty).
  destruct xs as [|x xs], ys as [|y ys]; cbn [drbody].
  (* the end of the spines *)
  { split; [exact I|]. intros res hres ty0 cur0 ->. apply tres_ret_inv in hres. injection hres as <- <-.
    split; [exists rty; exact wty|].
    intros f1 g1 F zs1 zs2 (hF & [fF] & [agreed] & _ & _ & m1 & m2 & c & hc' & [fc]).
    destruct zs1; [|inversion m1]. destruct zs2; [|inversion m2]. cbn [mkApps].
    split; [intros T hT; constructor; exact (conv_retarget agreed hT)|].
    exists F, c. split; [exact hF|]. split; [constructor; exact fF|]. split; [exact hc'|]. constructor; exact fc. }
  1-2: split; [exact I|]; intros res hres ty0 cur0 ->; apply tres_ret_inv in hres; discriminate.
  inversion hpos as [|? ? ? ? hp hrest]; subst.
  (* the children *)
  pose proof (child (E' := E) IH (ValueTreeTotal.edge_wrapper_reduce wfΣ hNorm hInj hComparison sn wit wit_typed case_below blk_below case_lets Γv ty rty hI eq_refl wty)
    (conj hc I)) as [D0 P0].
  assert (CMP : forall ty' na dom cod, reduced true Γ ty ty' -> tres (pview_t P ty') (HProd na dom cod, []) ->
      forall rA sA, wit Γ dom rA -> typing Σ Γ rA (tSort sA) ->
        Sort.is_sprop (TemplateConversion.template_relevance_sort na.(binder_relevance)) = Sort.is_sprop sA ->
        (forall r, wit Γ x r -> ∥ typing Σ Γ r rA ∥) -> (forall r, wit Γ y r -> ∥ typing Σ Γ r rA ∥) ->
        Dom (Cdr U oracle m P (Dcompare Γv dom (TemplateConversion.template_relevance_sort na.(binder_relevance)) x y))).
  { intros ty' na dom cod _ _ rA sA wA tA hsp t1 t2.
    exact (proj1 (child (E' := E) IH (ValueTreeTotal.edge_pos_compare wfΣ hNorm hInj hComparison sn wit wit_typed case_below blk_below case_lets
        Γv dom _ x y rA hI eq_refl hp wA) (conj hc (ex_intro _ rA (ex_intro _ sA (conj wA (conj (sq tA) (conj hsp (conj t1 t2))))))))). }
  assert (NEXT : forall ty2 cur2 F' f' g' zs1' zs2', args_pre Γ ty2 cur2 xs ys f' g' F' zs1' zs2' ->
      Dom (Cdr U oracle m P (Dargs Γv ty2 cur2 xs ys)) /\
      forall o, G (Cdr U oracle m P (Dargs Γv ty2 cur2 xs ys)) o -> PostC (Dargs Γv ty2 cur2 xs ys) Γ o).
  { intros ty2 cur2 F' f' g' zs1' zs2' AP'.
    exact (child (E' := E) IH (ValueTreeTotal.edge_args_args wfΣ hNorm hInj hComparison sn wit case_below blk_below case_lets m Γv ty cur x xs y ys ty2 cur2 F' g Γ E hI
      (proj1 AP')) (conj hc (ex_intro _ f' (ex_intro _ g' (ex_intro _ F' (ex_intro _ zs1' (ex_intro _ zs2' AP'))))))). }
  (* one position, from any precondition *)
  assert (STEP : forall ty' na dom cod f1 g1 F zs1 zs2, args_pre Γ ty cur (x :: xs) (y :: ys) f1 g1 F zs1 zs2 ->
      reduced true Γ ty ty' -> tres (pview_t P ty') (HProd na dom cod, []) ->
      G (Cdr U oracle m P (Dcompare Γv dom (TemplateConversion.template_relevance_sort na.(binder_relevance)) x y)) (Some true) ->
      exists a zs1' b zs2', zs1 = a :: zs1' /\ zs2 = b :: zs2' /\
       Dom (Capply P cod [x]) /\ Dom (Capply P cur [x]) /\
       forall ty2 cur2, G (Capply P cod [x]) (Some ty2) -> G (Capply P cur [x]) (Some cur2) ->
         exists F', args_pre Γ ty2 cur2 xs ys (mkApp a f1) (mkApp b g1) F' zs1' zs2').
  { intros ty' na dom cod f1 g1 F zs1 zs2 AP RD thv hG.
    destruct (args_step AP RD thv) as (a & zs1' & b & zs2' & sA & A1 & -> & -> & wA & [tA] & hsp & mx & my & [ta] & [tb] & K).
    exists a, zs1', b, zs2'. split; [reflexivity|]. split; [reflexivity|].
    exact (K (H_vc m Γv Γ dom _ x y A1 sA _ _ hc wA tA hsp mx my ta tb hG)). }
  split.
  - apply cd_bindO; [apply cd_callR; exact D0|]. intros [ty' [h K]] hty'. cbv beta iota.
    pose proof (P0 _ (tres_callR m (Dreduce Γv true ty) _ hty') ty' (h, K) eq_refl) as [RD thv].
    destruct h; try exact I. destruct K; try exact I.
    destruct (args_step AP0 RD thv) as (a & zs1' & b & zs2' & sA & A1 & -> & -> & wA & [tA] & hsp & mx & my & [ta] & [tb] & _).
    apply cd_bind.
    { apply cd_callR. apply (CMP _ _ _ _ RD thv A1 sA wA tA hsp).
      - intros r wr. exact (wit_typing mx ta wr).
      - intros r wr. exact (wit_typing my tb wr). }
    intros [[|]|] ho; try exact I.
    destruct (STEP _ _ _ _ _ _ _ _ _ AP0 RD thv (tres_callR m (Dcompare _ _ _ _ _) _ ho)) as (a' & zs1'' & b' & zs2'' & e1 & e2 & Dcod & Dcur & R).
    apply cd_applyT; [exact Dcod|]. intros ty2 h2. apply cd_applyT; [exact Dcur|]. intros cur2 hc2. apply cd_callR.
    destruct (R ty2 cur2 h2 hc2) as (F' & AP'). exact (proj1 (NEXT _ _ _ _ _ _ _ AP')).
  - intros res hres ty0 cur0 ->.
    destruct (tres_bindO _ _ _ hres) as ([ty' [h K]] & hty' & hk2). cbv beta iota in hk2.
    pose proof (P0 _ (tres_callR m (Dreduce Γv true ty) _ hty') ty' (h, K) eq_refl) as [RD thv].
    destruct h; try (apply tres_ret_inv in hk2; discriminate). destruct K; [|apply tres_ret_inv in hk2; discriminate].
    destruct (tres_bind _ _ _ hk2) as ([[|]|] & ho & hk3); try (apply tres_ret_inv in hk3; discriminate).
    pose proof (tres_callR m (Dcompare _ _ _ _ _) _ ho) as hG.
    destruct (tres_rec_inv _ _ _ hk3) as ([ty2|] & h2 & hk4); [|apply tres_ret_inv in hk4; discriminate].
    destruct (tres_rec_inv _ _ _ hk4) as ([cur2|] & hc2 & hk5); [|apply tres_ret_inv in hk5; discriminate].
    pose proof (tres_callR m (Dargs Γv ty2 cur2 xs ys) _ hk5) as hG2.
    destruct (STEP _ _ _ _ _ _ _ _ _ AP0 RD thv hG) as (a & zs1' & b & zs2' & _ & _ & _ & _ & R0).
    destruct (R0 ty2 cur2 h2 hc2) as (F0' & AP0').
    destruct (proj2 (NEXT _ _ _ _ _ _ _ AP0') _ hG2 ty0 cur0 eq_refl) as [W _].
    split; [exact W|].
    intros f1 g1 F zs1 zs2 AP.
    destruct (STEP _ _ _ _ _ _ _ _ _ AP RD thv hG) as (a2 & zs1b & b2 & zs2b & -> & -> & _ & _ & R2).
    destruct (R2 ty2 cur2 h2 hc2) as (F2 & AP2).
    exact (proj2 (proj2 (NEXT _ _ _ _ _ _ _ AP2) _ hG2 ty0 cur0 eq_refl) _ _ _ _ _ AP2).
Qed.

(** ** Row [Dframes] ([ValueDriverSoundC.lv_frames_step] on witnesses) *)

Lemma xframes_app_inv {Γ x xs K t} : xframes_of (Σ := Σ) (declarations := declarations) Q wit Γ x (FApp xs :: K) t ->
  exists zs, Forall2 (fun v a => wit Γ v a) xs (map aa_arg zs) /\ xframes_of (Σ := Σ) (declarations := declarations) Q wit Γ (mkApps x zs) K t.
Proof. intros h. inversion h; subst. eauto. Qed.

Definition fapp_headed (K : list (vframe tvalue)) : Prop := match K with FApp _ :: _ => True | _ => False end.

Lemma vnorm_fapp_headed (K : list (vframe tvalue)) : fapp_headed K -> fapp_headed (vnorm K).
Proof.
  destruct K as [|[xs| | |] K]; cbn; try contradiction. intros _.
  destruct (vnorm K) as [|[ys| | |] K']; exact I.
Qed.

Lemma vapp_run_not_headed (K : list (vframe tvalue)) : ~ fapp_headed K -> vapp_run K = ([], K).
Proof. destruct K as [|[xs| | |] K]; cbn; try reflexivity. intro n. exfalso. exact (n I). Qed.

Lemma vnorm_app_inv (K : list (vframe tvalue)) xs K1 : vnorm K = FApp xs :: K1 ->
  fst (vapp_run K) ++ snd (vapp_run K) = K /\ vnorm (snd (vapp_run K)) = K1.
Proof.
  induction K as [|G K ih] in xs, K1 |- *; [discriminate|].
  destruct G as [ys| | |]; cbn [vnorm vapp_run]; try discriminate.
  destruct (vapp_run K) as [a b] eqn:run. cbn [fst snd].
  destruct (vnorm K) as [|[zs| | |] K'] eqn:nk; intros [= _ <-].
  all: try solve [rewrite (vapp_run_not_headed K) in run;
    [injection run as <- <-; split; [reflexivity|exact nk]
    |intro h; pose proof (h' := vnorm_fapp_headed K h); rewrite nk in h'; exact h']].
  destruct (ih zs K' eq_refl) as [e1 e2]. cbn [fst snd] in e1, e2.
  split; [cbn [app]; f_equal; exact e1|exact e2].
Qed.

Lemma vapp_run_lets ind (K : list (vframe tvalue)) : Forall (fun F => vframe_lets_ok ind F = true) (fst (vapp_run K)).
Proof.
  induction K as [|[xs| | |] K ih]; cbn; try constructor.
  destruct (vapp_run K) as [a b]. cbn in ih |- *. constructor; [reflexivity|exact ih].
Qed.

(** ** The deferred plugs of a view's frames ([plugsT], for [Dneutral] and the case steps) *)

Lemma rframes_split {Γ x K1 K2 t} : rframes_of (Σ := Σ) (declarations := declarations) Q Γ x (K1 ++ K2) t ->
  ∑ y, rframes_of (Σ := Σ) (declarations := declarations) Q Γ x K1 y × rframes_of (Σ := Σ) (declarations := declarations) Q Γ y K2 t.
Proof.
  induction K1 as [|F K1 ih] in x |- *; intros D.
  - exists x. split; [constructor|exact D].
  - cbn in D. destruct F; inversion D; subst;
      match goal with h : rframes_of _ _ _ (K1 ++ K2) _ |- _ => destruct (ih _ h) as (y & d1 & d2) end;
      exists y; (split; [econstructor; eassumption|exact d2]).
Qed.

Lemma xframes_frames_wit {Γ x K t} : xframes_of (Σ := Σ) (declarations := declarations) Q wit Γ x K t ->
  frames_wit wit Γ K.
Proof.
  induction 1 as [|x vs args K t hvs fo ih|x p u pars s K t fo ih|x fixapp na sA sB A B f K t hf fo ih
    |x ci p brs mdecl idecl pars pinvs pred brs' K t hd hc fo ih]; constructor; try exact ih; try exact I.
  - apply Forall_forall. intros v hv. destruct (f2_map_in _ _ _ _ hvs v hv) as (b & _ & hb). eexists; exact hb.
  - eexists; exact hf.
Qed.

Lemma xframes_split {Γ x K1 K2 t} : xframes_of (Σ := Σ) (declarations := declarations) Q wit Γ x (K1 ++ K2) t ->
  exists y, xframes_of (Σ := Σ) (declarations := declarations) Q wit Γ x K1 y /\
    xframes_of (Σ := Σ) (declarations := declarations) Q wit Γ y K2 t.
Proof.
  induction K1 as [|F K1 ih] in x |- *; intros D.
  - exists x. split; [constructor|exact D].
  - cbn in D. inversion D; subst;
      match goal with h : xframes_of _ _ _ _ (K1 ++ K2) _ |- _ => destruct (ih _ h) as (y & d1 & d2) end;
      exists y; (split; [econstructor; eassumption|exact d2]).
Qed.

(** Leaves of a frame stack's endpoint are loaded at every node on the way (LAZY_URP_NOFUEL §2.10.4). *)
Lemma xframes_leaves {Γ x K t} : xframes_of (Σ := Σ) (declarations := declarations) Q wit Γ x K t ->
  Forall (vL Q #|Γ|) (LazyFront.leaves_at (LazyFront.front_level declarations) declarations 0 (trans t)) ->
  Forall (vL Q #|Γ|) (LazyFront.leaves_at (LazyFront.front_level declarations) declarations 0 (trans x)).
Proof.
  induction 1 as [|x vs args K t hvs fo ih|x p u pars s K t fo ih|x fixapp na sA sB A B f K t hf fo ih
    |x ci p brs mdecl idecl pars pinvs pred brs' K t hd hc fo ih]; intros HL; [exact HL| | | |];
    specialize (ih HL); apply Forall_forall; intros l Hl; apply (proj1 (Forall_forall _ _) ih).
  - rewrite trans_mkApps, LazyReflect.lv_mkApps. apply in_app_iff. left. exact Hl.
  - cbn [trans]. rewrite LazyReflect.lv_proj. right; right. exact Hl.
  - cbn [trans]. rewrite LazyReflect.lv_mkApps. apply in_app_iff. right. cbn. rewrite app_nil_r. exact Hl.
  - cbn [trans]. rewrite LazyReflect.lv_case. right; right. rewrite !in_app_iff. auto 6.
Qed.

Lemma reds_cong {Γ} (C : term -> term) : (forall a b, Red1aNb.red1a_nb Σ Γ a b -> Red1aNb.red1a_nb Σ Γ (C a) (C b)) ->
  forall a b, rred Γ a b -> rred Γ (C a) (C b).
Proof.
  intros hC a b [r]. constructor. induction r as [t|t u w r _ IH]; [apply Red1aNb.rnb_refl|].
  exact (Red1aNb.rnb_step _ _ _ _ _ (hC _ _ r) IH).
Qed.

Lemma red1a_mkApps_l {Γ} args : forall a b, Red1aNb.red1a_nb Σ Γ a b -> Red1aNb.red1a_nb Σ Γ (mkApps a args) (mkApps b args).
Proof.
  induction args as [|[na sA sB A B y] args ih]; intros a b r; [exact r|].
  cbn [mkApps mkApp]. apply ih. cbn. exact (Red1aNb.rn_app_l _ _ _ _ _ _ _ _ _ _ r).
Qed.

(** The frames around a reduct of the head ([head_wit]'s [x0 →* x]): the same frame witnesses around
    [x], towards a reduct of the endpoint (LAZY_URP_NOFUEL §2.10.3). *)
Lemma xframes_rred {Γ x0 K t0 y} : xframes_of (Σ := Σ) (declarations := declarations) Q wit Γ x0 K t0 -> rred Γ x0 y ->
  exists t, xframes_of (Σ := Σ) (declarations := declarations) Q wit Γ y K t /\ rred Γ t0 t.
Proof.
  intros fo. revert y.
  induction fo as [|x0 vs args K t hvs fo ih|x0 p u pars s K t fo ih|x0 fixapp na sA sB A B f K t hf fo ih
    |x0 ci p brs mdecl idecl pars pinvs pred brs' K t hd hc fo ih]; intros z rr.
  - exists z. split; [constructor|exact rr].
  - destruct (ih (mkApps z args) (reds_cong (fun y => mkApps y args) (red1a_mkApps_l args) _ _ rr)) as (t' & fo' & rt).
    exists t'. split; [econstructor; eassumption|exact rt].
  - destruct (ih (tProj p u pars s z) (reds_cong (fun y => tProj p u pars s y) (fun a b r => Red1aNb.rn_proj_c _ _ _ _ _ _ _ _ r) _ _ rr))
      as (t' & fo' & rt).
    exists t'. split; [econstructor; eassumption|exact rt].
  - destruct (ih (tApp na sA sB A B f z) (reds_cong (fun y => tApp na sA sB A B f y) (fun a b r => Red1aNb.rn_app_r _ _ _ _ _ _ _ _ _ _ r) _ _ rr))
      as (t' & fo' & rt).
    exists t'. split; [econstructor; eassumption|exact rt].
  - destruct (ih (tCase ci p z brs) (reds_cong (fun y => tCase ci p y brs) (fun a b r => Red1aNb.rn_case_scr _ _ _ _ _ _ _ r) _ _ rr))
      as (t' & fo' & rt).
    exists t'. split; [econstructor; eassumption|exact rt].
Qed.

(** The deferred plugs of a view's frames ([H_plug] on the prefixes; LAZY_URP_NOFUEL §2.10.4). *)
Lemma plugs_cd {Γ x K t h} : xframes_of (Σ := Σ) (declarations := declarations) Q wit Γ x K t ->
  endpoint_ok (Σ := Σ) (declarations := declarations) Q Γ t -> wit Γ h x ->
  forall k j, CD (mkplugs P h K j k).
Proof.
  intros D [(A & [tA]) HL] wh k. induction k as [|k IH]; intros j; [exact I|]. cbn [mkplugs comp_domain]. split.
  - rewrite <- (firstn_skipn j K) in D. destruct (xframes_split D) as (y & D1 & D2).
    destruct (xframes_typed D2 tA) as (B & hB).
    exact (proj1 (H_plug Γ x (firstn j K) y h D1 (conj (ex_intro _ B hB) (xframes_leaves D2 HL)) wh)).
  - intros v _. apply cd_bind; [exact (IH (S j))|]. intros; exact I.
Qed.

(** The frames a neutral passes to [Dframes] are [vnorm] of its view's: still the term's own. *)
Lemma xframes_vnorm {Γ x K t} : xframes_of (Σ := Σ) (declarations := declarations) Q wit Γ x K t ->
  xframes_of (Σ := Σ) (declarations := declarations) Q wit Γ x (vnorm K) t.
Proof.
  induction 1 as [|x vs args K t hvs fo ih|x p u pars s K t fo ih|x fixapp na sA sB A B f K t hf fo ih
    |x ci p brs mdecl idecl pars pinvs pred brs' K t hd hc fo ih]; cbn [vnorm].
  - constructor.
  - destruct (vnorm K) as [|[ys| | |] K'] eqn:e; try (econstructor; eassumption).
    inversion ih as [|ys' args' K'' t' hys fo'| | |]; subst.
    apply (xfr_app _ _ _ _ _ (args ++ args')); [rewrite map_app; apply Forall2_app; assumption|].
    rewrite mkApps_app. exact fo'.
  - econstructor; eassumption.
  - econstructor; eassumption.
  - econstructor; eassumption.
Qed.

(** ** Row [Dblock] *)

Lemma assumptions_fix_context' (ds : mfixpoint) : assumptions (fix_context ds).
Proof.
  unfold assumptions, fix_context. apply Forall_rev. apply Forall_forall. intros x hx.
  apply In_nth_error in hx as [n hn]. rewrite nth_error_mapi in hn.
  destruct (nth_error ds n); cbn in hn; [injection hn as <-; reflexivity|discriminate].
Qed.

Lemma vctx_ok_assum Γ Δ : vctx_ok declarations Q Γ -> assumptions Δ -> vctx_ok declarations Q (Γ ,,, Δ).
Proof.
  induction Δ as [|d Δ ih]; intros c a; [exact c|].
  inversion a as [|? ? hd a']; subst.
  destruct d as [na bd A s]. cbn in hd. subst bd.
  exact (ctx_ok_push Q (Γ ,,, Δ) na s A (ih c a')).
Qed.

(** A witness at [Γ2] is one at a converted [Γ1] of the same length. *)
Lemma wit_conv_ctx {Γ1 Γ2 v r} : PCUICContextConversionTyp.cumul_ctx_pb Conv Σ Γ1 Γ2 ->
  wf_local Σ Γ1 -> vctx_ok declarations Q Γ1 -> #|Γ1| = #|Γ2| -> wit Γ2 v r -> wit Γ1 v r.
Proof.
  intros cc wfl hc hl hw. refine (wit_retype Γ2 Γ1 v r r hl hw _).
  destruct (wit_rwit _ _ _ hw) as (_ & h2 & h3 & h4 & [[(B & hB) (r' & B' & hv)]]).
  split; [exact hc|]. split; [exact h2|]. rewrite hl. split; [exact h3|]. split; [exact h4|].
  constructor. split; [exists B; exact (PCUICContextConversionTyp.context_conversion_typing (wfΣ := wfΣ) cc wfl hB)|].
  exists r', B'. exact (ValueTypedWeaken.vty_ctx_conv wfΣ (PCUICContextConversionTyp.conv_ctx_cumul_ctx cc) wfl hl hv).
Qed.

(** The driver's block context [rev tys ++ Γv] describes [Γ ,,, fix_context mfix]. *)
Lemma crel_block Γv Γ (m1 : list (aname * tvalue * nat * tvalue)) mfix :
  crel Γv Γ -> rblock_of (Σ := Σ) Q wit Γ m1 mfix ->
  wf_local Σ (Γ ,,, fix_context mfix) ->
  crel (List.rev (map (fun '(_, ty, _, _) => ty) m1) ++ Γv) (Γ ,,, fix_context mfix).
Proof.
  intros (hl & hc & _ & hw) [len nth] wf.
  pose proof (assum := assumptions_fix_context' mfix).
  split.
  { rewrite length_app, List.length_rev, length_map. unfold app_context. rewrite length_app, fix_context_length. lia. }
  split; [exact (vctx_ok_assum Γ _ hc assum)|]. split; [constructor; exact wf|].
  intros i v decl iv idecl.
  pose proof (hT := unlift_TypUniv (All_local_env_nth_error_weaken wfΣ wf idecl)).
  change (typing Σ (Γ ,,, fix_context mfix) (lift0 (S i) (decl_type decl)) (tSort (decl_sort decl))) in hT.
  unfold app_context in idecl.
  destruct (Nat.ltb i #|m1|) eqn:lt.
  - apply Nat.ltb_lt in lt.
    exists (lift0 (S i) (decl_type decl)), (decl_sort decl).
    split; [|constructor; exact (cumul_Refl typing Σ _ Conv _ _ hT)].
    rewrite nth_error_app1 in iv by (rewrite List.length_rev, length_map; lia).
    rewrite nth_error_app1 in idecl by (rewrite fix_context_length; lia).
    rewrite (nth_error_rev (List.rev _)) in iv by (rewrite List.length_rev, length_map; lia).
    rewrite List.rev_involutive, List.length_rev, length_map, nth_error_map in iv.
    unfold fix_context in idecl.
    rewrite (nth_error_rev (List.rev _)) in idecl by (rewrite List.length_rev, mapi_length; lia).
    rewrite List.rev_involutive, List.length_rev, mapi_length, nth_error_mapi in idecl.
    destruct (nth_error m1 (#|m1| - S i)) as [[[[na ty] r] b]|] eqn:mc; [|discriminate].
    destruct (nth_error mfix (#|mfix| - S i)) as [d|] eqn:dc; [|discriminate].
    cbn in iv, idecl. injection iv as <-. injection idecl as <-.
    rewrite <- len in dc.
    destruct (nth _ _ _ _ _ _ mc dc) as (_ & _ & hty & _).
    cbn [decl_type vass].
    rewrite (PCUICLiftSubst.simpl_lift _ _ 0 _ 0) by lia.
    pose proof (lifted := H_wit_lift Γ (fix_context mfix) ty _ hty assum wf).
    rewrite fix_context_length in lifted.
    replace (S i + (#|mfix| - S i))%nat with #|mfix| by lia. exact lifted.
  - apply Nat.ltb_ge in lt.
    rewrite nth_error_app2 in iv by (rewrite List.length_rev, length_map; lia).
    rewrite nth_error_app2 in idecl by (rewrite fix_context_length; lia).
    rewrite List.length_rev, length_map in iv. rewrite fix_context_length, <- len in idecl.
    destruct (hw _ _ _ iv idecl) as (U0 & s0 & h & [c]).
    pose proof (lifted := H_wit_lift Γ (fix_context mfix) v _ h assum wf).
    pose proof (cl := typing_closed_context (wfΣ := wfΣ) (cumul_typing wfΣ _ Conv _ _ _ c).1).
    pose proof (c1 := weakening_cumulSpec0 (wfΣ := wfΣ) (Γ := Γ) (Γ' := []) (Γ'' := fix_context mfix) wf cl c).
    cbn [lift length lift_context fold_context_k List.rev mapi mapi_rec app_context app] in c1.
    rewrite fix_context_length in lifted, c1.
    rewrite (PCUICLiftSubst.simpl_lift _ _ 0 _ 0) in c1 by lia.
    replace (#|mfix| + S (i - #|m1|))%nat with (S i) in c1 by lia.
    exists (lift0 #|mfix| U0), s0. split; [exact lifted|constructor; exact c1].
Qed.



Lemma Forall2_nth_at {A B} {R : A -> B -> Prop} {l l'} k a b :
  Forall2 R l l' -> nth_error l k = Some a -> nth_error l' k = Some b -> R a b.
Proof.
  intro h. induction h as [|x y l l' r h ih] in k |- *; destruct k; cbn; try discriminate.
  - now intros [= <-] [= <-].
  - apply ih.
Qed.

Lemma Forall2_of_nth' {A B} (R : A -> B -> Prop) (l : list A) (l' : list B) :
  #|l| = #|l'| -> (forall k a b, nth_error l k = Some a -> nth_error l' k = Some b -> R a b) -> Forall2 R l l'.
Proof.
  induction l as [|a l ih] in l' |- *; destruct l' as [|b l']; cbn; try discriminate; intros len h.
  - constructor.
  - constructor; [exact (h 0 a b eq_refl eq_refl)|]. apply ih; [lia|]. intros k a' b'. exact (h (S k) a' b').
Qed.

Lemma All2_of_nth' {A B} (R : A -> B -> Type) (l : list A) (l' : list B) :
  #|l| = #|l'| -> (forall k a b, nth_error l k = Some a -> nth_error l' k = Some b -> ∥ R a b ∥) ->
  ∥ All2 R l l' ∥.
Proof.
  induction l as [|a l ih] in l' |- *; destruct l' as [|b l']; cbn; try discriminate; intros len h.
  - exact (sq All2_nil).
  - destruct (h 0 a b eq_refl eq_refl) as [x].
    destruct (ih l' ltac:(lia) (fun k a' b' => h (S k) a' b')) as [rest].
    exact (sq (All2_cons x rest)).
Qed.

Lemma block_types_cd m c g Γ E Γv : IHat g -> InvT m c g Γ E -> crel Γv Γ ->
  forall m1 m2, (forall k d1 d2, nth_error m1 k = Some d1 -> nth_error m2 k = Some d2 ->
    let '(_, ty1, _, _) := d1 in let '(_, ty2, _, _) := d2 in
    exists r1 r2, wit Γ ty1 r1 /\ wit Γ ty2 r2 /\
      ValueTreeTotal.plt (Σ := Σ) (celt Γ E r1) (celt Γ E r2) g.(ValueTreeMeasure.g_c1) g.(ValueTreeMeasure.g_c2)) ->
  CD (vblock_types_t U oracle m P Γv m1 m2).
Proof.
  intros IH hI hc m1. pose proof (ValueTreeTotal.it_E _ _ _ _ _ _ _ _ _ _ _ _ _ _ hI) as hE.
  induction m1 as [|[[[na ty] ra] b] m1 ih]; intros [|[[[na' ty'] ra'] b'] m2] htys; cbn [vblock_types_t]; try exact I.
  destruct (Nat.eqb ra ra' && _); [|exact I].
  destruct (htys 0 _ _ eq_refl eq_refl) as (r1 & r2 & w1 & w2 & p).
  apply cd_andT; [|intros _; apply ih; intros k d1 d2 e1 e2; exact (htys (S k) d1 d2 e1 e2)].
  apply cd_callR. exact (proj1 (child (E' := E) IH (ValueTreeTotal.edge_strict_types wfΣ hNorm hInj hComparison sn wit wit_typed
    case_below blk_below case_lets Γv ty ty' Γ E r1 r2 hI hE w1 w2 p) (conj hc I))).
Qed.

Lemma block_types_true m Γv : forall m1 m2, tres (vblock_types_t U oracle m P Γv m1 m2) (Some true) ->
  Forall2 (fun d1 d2 => let '(na, ty1, r1, _) := d1 in let '(na', ty2, r2, _) := d2 in
    r1 = r2 /\ na.(binder_relevance) = na'.(binder_relevance) /\
    G (Cdr U oracle m P (Dtypes Γv ty1 ty2)) (Some true)) m1 m2.
Proof.
  induction m1 as [|[[[na ty] r] b] m1 ih]; intros [|[[[na' ty'] r'] b'] m2] h; cbn [vblock_types_t] in h;
    try (apply tres_ret_inv in h; discriminate); [constructor|].
  destruct (Nat.eqb r r' && eqb (binder_relevance na) (binder_relevance na')) eqn:e;
    [|apply tres_ret_inv in h; discriminate].
  apply andb_true_iff in e as [e1 e2]. apply Nat.eqb_eq in e1. apply ReflectEq.eqb_eq in e2.
  destruct (tres_andT_true _ _ h) as [h1 h2].
  constructor; [split; [exact e1|split; [exact e2|exact (tres_callR m (Dtypes Γv ty ty') _ h1)]]|exact (ih _ h2)].
Qed.

Lemma block_bodies_cd m Γv' xs : forall ds es,
  Forall2 (fun d1 d2 => let '(na, ty, _, b) := d1 in let '(_, _, _, b') := d2 in
     Dom (Capply P b xs) /\ Dom (Capply P b' xs) /\
     forall v1 v2, G (Capply P b xs) (Some v1) -> G (Capply P b' xs) (Some v2) ->
       CD (callR U oracle m P (Dcompare Γv' ty (TemplateConversion.template_relevance_sort na.(binder_relevance)) v1 v2)))
    ds es ->
  CD (vblock_bodies_t U oracle m P Γv' xs ds es).
Proof.
  intros ds es h. induction h as [|[[[na ty] r] b] [[[na' ty'] r'] b'] ds es hd _ ih]; cbn [vblock_bodies_t]; [exact I|].
  destruct hd as (D1 & D2 & K).
  apply cd_applyT; [exact D1|]. intros v1 h1. apply cd_applyT; [exact D2|]. intros v2 h2.
  apply cd_andT; [exact (K v1 v2 h1 h2)|intros _; exact ih].
Qed.

Lemma fix_bodies_same Γ (ds es : mfixpoint) : #|ds| = #|es| ->
  forall i d d', nth_error (Γ ,,, fix_context es) i = Some d -> nth_error (Γ ,,, fix_context ds) i = Some d' ->
  d.(decl_body) = d'.(decl_body).
Proof.
  intros len i d d' e e'. unfold app_context in e, e'.
  destruct (Nat.ltb i #|es|) eqn:lt.
  - apply Nat.ltb_lt in lt.
    rewrite nth_error_app1 in e by (rewrite fix_context_length; lia).
    rewrite nth_error_app1 in e' by (rewrite fix_context_length; lia).
    pose proof (proj1 (Forall_forall _ _) (assumptions_fix_context' es) d (nth_error_In _ _ e)) as h.
    pose proof (proj1 (Forall_forall _ _) (assumptions_fix_context' ds) d' (nth_error_In _ _ e')) as h'.
    cbn in h, h'. congruence.
  - apply Nat.ltb_ge in lt.
    rewrite nth_error_app2 in e by (rewrite fix_context_length; lia).
    rewrite nth_error_app2 in e' by (rewrite fix_context_length; lia).
    rewrite !fix_context_length in e, e'. rewrite len in e'. congruence.
Qed.

Lemma block_bodies_true m Γv' xs : forall ds es, tres (vblock_bodies_t U oracle m P Γv' xs ds es) (Some true) ->
  Forall2 (fun d1 d2 => let '(na, ty, _, b) := d1 in let '(_, _, _, b') := d2 in
    exists v1 v2, G (Capply P b xs) (Some v1) /\ G (Capply P b' xs) (Some v2) /\
      G (Cdr U oracle m P (Dcompare Γv' ty (TemplateConversion.template_relevance_sort na.(binder_relevance)) v1 v2))
        (Some true)) ds es.
Proof.
  induction ds as [|[[[na ty] r] b] ds ih]; intros [|[[[na' ty'] r'] b'] es] h; cbn [vblock_bodies_t] in h;
    try (apply tres_ret_inv in h; discriminate); [constructor|].
  destruct (tres_rec_inv _ _ _ h) as ([v1|] & h1 & h'); [|apply tres_ret_inv in h'; discriminate].
  destruct (tres_rec_inv _ _ _ h') as ([v2|] & h2 & h''); [|apply tres_ret_inv in h''; discriminate].
  destruct (tres_andT_true _ _ h'') as [h3 h4].
  constructor; [|exact (ih _ h4)].
  exists v1, v2. split; [exact h1|]. split; [exact h2|].
  exact (tres_callR m (Dcompare Γv' ty (TemplateConversion.template_relevance_sort na.(binder_relevance)) v1 v2) _ h3).
Qed.

(** [Dblock]'s verdict: an accepted pair of blocks are convertible PCUIC blocks ([ValueDriverSoundB.lv_block]'s
    conclusion, for [Dneutral]'s [HFix]/[HCoFix] continuation), from [H_vt] on the types and [H_vc] on the bodies. *)
Lemma row_block_post m Γv m1 m2 Γ : crel Γv Γ ->
  forall v, tres (drbody otree U oracle m P (Dblock Γv m1 m2)) v -> PostC (Dblock Γv m1 m2) Γ v.
Proof.
  intros hc v hv ev ds es bo1 bo2 [wf1] [wf2] [lt1] [lt2] [lb1] [lb2]. subst v.
  cbn [drbody] in hv. destruct (tres_andT_true _ _ hv) as [htrue hb].
  pose proof (block_types_true m Γv m1 m2 htrue) as hacc.
  pose proof (Forall2_length hacc) as lm.
  pose proof bo1 as [len1 nth1]. pose proof bo2 as [len2 nth2].
  assert (lds : #|ds| = #|es|) by (rewrite <- len1, <- len2; exact lm).
  assert (typesok : ∥ All2 (TemplateConversionFoundationsFuel.TemplateConversionComparison.template_recursive_types
                       (Σ := Σ) Γ) ds es ∥).
  { apply All2_of_nth'; [exact lds|]. intros k d e dk ek.
    destruct (nth_error m1 k) as [[[[na ty] ra] b]|] eqn:mk1;
      [|apply nth_error_None in mk1; apply nth_error_Some_length in dk; lia].
    destruct (nth_error m2 k) as [[[[na' ty'] ra'] b']|] eqn:mk2;
      [|apply nth_error_None in mk2; apply nth_error_Some_length in ek; lia].
    pose proof (Forall2_nth_at k _ _ hacc mk1 mk2) as (er & erel & hG). cbn in er, erel, hG.
    destruct (nth1 _ _ _ _ _ _ mk1 dk) as (-> & -> & wd & _).
    destruct (nth2 _ _ _ _ _ _ mk2 ek) as (-> & -> & we & _).
    destruct (PCUICConversionCongruence.def_type_typing (sq (All_nth_error _ _ _ _ _ lt1 dk))) as [td].
    destruct (PCUICConversionCongruence.def_type_typing (sq (All_nth_error _ _ _ _ _ lt2 ek))) as [te].
    destruct (H_vt m Γv Γ ty ty' _ _ _ hc wd we td hG) as [conv].
    pose proof (sorts := PCUICNormalComplete.sort_of_type_unique wfΣ hNorm hInj (cumul_typing wfΣ _ Conv _ _ _ conv).2 te).
    exact (sq (conv, (er, (erel, sorts)))). }
  destruct (PCUICConversionCongruence.recursive_contexts_conv (sq wfΣ) (sq wf1) (let '(sq t) := typesok in sq (All2_impl t
    (fun d e '(converted, (_, (annots, sorts))) =>
      (converted, ((cumul_typing wfΣ _ Conv _ _ _ converted).2, (annots, sorts))))))) as [cc].
  assert (ex1 : map (fun i => pfresh P (#|Γv| + i)) (seq 0 #|m1|) = vfresh_args Q #|Γ| (fix_context ds))
    by (unfold vfresh_args; rewrite fix_context_length, <- len1, (proj1 hc); reflexivity).
  assert (ex2 : vfresh_args Q #|Γ| (fix_context ds) = vfresh_args Q #|Γ| (fix_context es))
    by (unfold vfresh_args; rewrite !fix_context_length, lds; reflexivity).
  pose proof (assum1 := assumptions_fix_context' ds). pose proof (assum2 := assumptions_fix_context' es).
  pose proof (crel_block Γv Γ m1 ds hc bo1 wf1) as hc'.
  pose proof (okc := vctx_ok_assum Γ _ (proj1 (proj2 hc)) assum1).
  assert (hl12 : #|Γ ,,, fix_context ds| = #|Γ ,,, fix_context es|)
    by (unfold app_context; rewrite !length_app, !fix_context_length; lia).
  cbn in hb. rewrite ex1 in hb. pose proof (block_bodies_true m _ _ m1 m2 hb) as hbod.
  assert (bodies : ∥ All2 (fun d e => cumulSpec0 typing Σ (Γ ,,, fix_context ds) Conv d.(dbody) e.(dbody)
                       (lift0 #|fix_context ds| d.(dtype))) ds es ∥).
  { apply All2_of_nth'; [exact lds|]. intros k d e dk ek.
    destruct (nth_error m1 k) as [[[[na ty] ra] b]|] eqn:mk1;
      [|apply nth_error_None in mk1; apply nth_error_Some_length in dk; lia].
    destruct (nth_error m2 k) as [[[[na' ty'] ra'] b']|] eqn:mk2;
      [|apply nth_error_None in mk2; apply nth_error_Some_length in ek; lia].
    pose proof (Forall2_nth_at k _ _ hbod mk1 mk2) as (v1 & v2 & h1 & h2 & hG). cbn in h1, h2, hG.
    destruct (nth1 _ _ _ _ _ _ mk1 dk) as (-> & -> & wty & cl1).
    destruct (nth2 _ _ _ _ _ _ mk2 ek) as (-> & -> & wty' & cl2).
    destruct (PCUICConversionCongruence.def_body_typing (sq (All_nth_error _ _ _ _ _ lb1 dk))) as [tb1].
    destruct (PCUICConversionCongruence.def_body_typing (sq (All_nth_error _ _ _ _ _ lb2 ek))) as [tb2].
    destruct (proj2 cl1 assum1 wf1 (ex_intro _ _ (sq tb1))) as [_ R1].
    destruct (proj2 cl2 assum2 wf2 (ex_intro _ _ (sq tb2))) as [_ R2].
    rewrite <- ex2 in R2.
    destruct (R1 v1 h1) as (r1 & wr1 & rr1). destruct (R2 v2 h2) as (r2 & wr2 & rr2).
    pose proof (wr2' := wit_conv_ctx cc wf1 okc hl12 wr2).
    destruct (PCUICConversionCongruence.def_type_typing (sq (All_nth_error _ _ _ _ _ lt1 dk))) as [tA].
    destruct (PCUICConversionCongruence.def_lifted_sorting (sq wfΣ) (sq tb1) (sq tA)) as [lifted].
    pose proof (wA := H_wit_lift Γ (fix_context ds) ty _ wty assum1 wf1).
    destruct (rred_cumul tb1 rr1) as [cu1].
    destruct (TemplateConversionFoundationsFuel.TemplateConversionComparison.template_recursive_body_retyping wfΣ
      (sq wf1) typesok (sq lt1) (sq lb1) (sq lb2) dk ek) as [ted].
    destruct (conv_rred tb2 rr2) as [cu2].
    pose proof (cu2' := conv_retarget (PCUICContextConversionTyp.context_conversion_cumulSpec0 (wfΣ := wfΣ) cc wf1 cu2) ted).
    pose proof (tr2 := (cumul_typing wfΣ _ Conv _ _ _ cu2').2).
    destruct (H_vc m _ _ ty _ v1 v2 _ _ r1 r2 hc' wA lifted
      (TemplateConversionAgreements.TemplateConversionPositive.template_binder_relevance_sort (All_nth_error _ _ _ _ _ lt1 dk))
      wr1 wr2' (snd cu1) tr2 hG) as [c12].
    exact (sq (conv_trans (fst cu1) (conv_trans c12 (cumul_Sym _ _ _ Conv _ _ _ cu2')))). }
  destruct typesok as [typesok']. destruct bodies as [bodies].
  apply sq. unfold cumul_mfixpoint. eapply All2_impl; [exact (All2_prod _ _ _ _ typesok' bodies)|].
  intros d e [[converted [rarg [annots sorts]]] body]. exact (converted, (body, (rarg, (annots, sorts)))).
Qed.

(** [Dblock]: the types pairwise ([Dtypes], strict [C]), then — all accepted, so the two PCUIC blocks
    have convertible contexts ([recursive_contexts_conv]) — the bodies at the left block's context
    [Γ ,,, fix_context ds] ([Dcompare], strict [C] by [blk_below]; the right body's witness moved
    there by context conversion, its type retargeted by [template_recursive_body_retyping]). *)
Lemma row_block m Γv m1 m2 g Γ E : IHat g ->
  InvT m (Dblock Γv m1 m2) g Γ E -> Ext (Dblock Γv m1 m2) Γ -> row_ok m (Dblock Γv m1 m2) Γ.
Proof.
  intros IH hI [hc _]. change (crel Γv Γ) in hc. split; [|exact (row_block_post m Γv m1 m2 Γ hc)].
  pose proof (ValueTreeTotal.it_E _ _ _ _ _ _ _ _ _ _ _ _ _ _ hI) as hE.
  pose proof (ValueTreeTotal.it_body _ _ _ _ _ _ _ _ _ _ _ _ _ _ hI) as (_ & _ & htys & bb1 & bb2).
  destruct bb1 as (ds & bo1 & [wf1] & [lt1] & [lb1] & below1).
  destruct bb2 as (es & bo2 & [wf2] & [lt2] & [lb2] & below2).
  cbn [drbody]. apply cd_andT; [exact (block_types_cd m _ g Γ E Γv IH hI hc m1 m2 htys)|].
  intros htrue. pose proof (block_types_true m Γv m1 m2 htrue) as hacc.
  pose proof (Forall2_length hacc) as lm.
  pose proof bo1 as [len1 nth1]. pose proof bo2 as [len2 nth2].
  assert (typesok : ∥ All2 (TemplateConversionFoundationsFuel.TemplateConversionComparison.template_recursive_types
                       (Σ := Σ) Γ) ds es ∥).
  { apply All2_of_nth'; [rewrite <- len1, <- len2; exact lm|]. intros k d e dk ek.
    destruct (nth_error m1 k) as [[[[na ty] ra] b]|] eqn:mk1;
      [|apply nth_error_None in mk1; apply nth_error_Some_length in dk; lia].
    destruct (nth_error m2 k) as [[[[na' ty'] ra'] b']|] eqn:mk2;
      [|apply nth_error_None in mk2; apply nth_error_Some_length in ek; lia].
    pose proof (Forall2_nth_at k _ _ hacc mk1 mk2) as (er & erel & hG). cbn in er, erel, hG.
    destruct (nth1 _ _ _ _ _ _ mk1 dk) as (-> & -> & wd & _).
    destruct (nth2 _ _ _ _ _ _ mk2 ek) as (-> & -> & we & _).
    destruct (PCUICConversionCongruence.def_type_typing (sq (All_nth_error _ _ _ _ _ lt1 dk))) as [td].
    destruct (PCUICConversionCongruence.def_type_typing (sq (All_nth_error _ _ _ _ _ lt2 ek))) as [te].
    destruct (H_vt m Γv Γ ty ty' _ _ _ hc wd we td hG) as [conv].
    pose proof (sorts := PCUICNormalComplete.sort_of_type_unique wfΣ hNorm hInj (cumul_typing wfΣ _ Conv _ _ _ conv).2 te).
    exact (sq (conv, (er, (erel, sorts)))). }
  destruct (PCUICConversionCongruence.recursive_contexts_conv (sq wfΣ) (sq wf1) (let '(sq t) := typesok in sq (All2_impl t
    (fun d e '(converted, (_, (annots, sorts))) =>
      (converted, ((cumul_typing wfΣ _ Conv _ _ _ converted).2, (annots, sorts))))))) as [cc].
  assert (lds : #|ds| = #|es|) by (rewrite <- len1, <- len2; exact lm).
  assert (ex1 : map (fun i => pfresh P (#|Γv| + i)) (seq 0 #|m1|) = vfresh_args Q #|Γ| (fix_context ds))
    by (unfold vfresh_args; rewrite fix_context_length, <- len1, (proj1 hc); reflexivity).
  assert (ex2 : vfresh_args Q #|Γ| (fix_context ds) = vfresh_args Q #|Γ| (fix_context es))
    by (unfold vfresh_args; rewrite !fix_context_length, lds; reflexivity).
  pose proof (assum1 := assumptions_fix_context' ds). pose proof (assum2 := assumptions_fix_context' es).
  pose proof (hE' := ValueTreeTotal.eassum_shift E Γ (fix_context ds) hE). rewrite fix_context_length in hE'.
  pose proof (crel_block Γv Γ m1 ds hc bo1 wf1) as hc'.
  pose proof (okc := vctx_ok_assum Γ _ (proj1 (proj2 hc)) assum1).
  assert (hl12 : #|Γ ,,, fix_context ds| = #|Γ ,,, fix_context es|)
    by (unfold app_context; rewrite !length_app, !fix_context_length; lia).
  cbn. rewrite ex1. apply block_bodies_cd.
  apply Forall2_of_nth'; [exact lm|]. intros k [[[na ty] ra] b] [[[na' ty'] ra'] b'] mk1 mk2.
  destruct (nth_error ds k) as [d|] eqn:dk; [|exfalso; apply nth_error_None in dk; apply nth_error_Some_length in mk1; assert (h : #|m1| <= k) by (rewrite len1; exact dk); exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ mk1 h))].
  destruct (nth_error es k) as [e|] eqn:ek; [|exfalso; apply nth_error_None in ek; apply nth_error_Some_length in mk2; assert (h : #|m2| <= k) by (rewrite len2; exact ek); exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ mk2 h))].
  destruct (nth1 _ _ _ _ _ _ mk1 dk) as (-> & -> & wty & cl1).
  destruct (nth2 _ _ _ _ _ _ mk2 ek) as (-> & -> & wty' & cl2).
  destruct (PCUICConversionCongruence.def_body_typing (sq (All_nth_error _ _ _ _ _ lb1 dk))) as [tb1].
  destruct (PCUICConversionCongruence.def_body_typing (sq (All_nth_error _ _ _ _ _ lb2 ek))) as [tb2].
  destruct (proj2 cl1 assum1 wf1 (ex_intro _ _ (sq tb1))) as [D1 R1].
  destruct (proj2 cl2 assum2 wf2 (ex_intro _ _ (sq tb2))) as [D2 R2].
  rewrite <- ex2 in D2, R2.
  split; [exact D1|]. split; [exact D2|]. intros v1 v2 h1 h2.
  destruct (R1 v1 h1) as (r1 & wr1 & rr1). destruct (R2 v2 h2) as (r2 & wr2 & rr2).
  pose proof (wr2' := wit_conv_ctx cc wf1 okc hl12 wr2).
  destruct (PCUICConversionCongruence.def_type_typing (sq (All_nth_error _ _ _ _ _ lt1 dk))) as [tA].
  destruct (PCUICConversionCongruence.def_lifted_sorting (sq wfΣ) (sq tb1) (sq tA)) as [lifted].
  pose proof (wA := H_wit_lift Γ (fix_context ds) ty _ wty assum1 wf1).
  destruct (typed_rred tb1 rr1) as [tr1].
  destruct (TemplateConversionFoundationsFuel.TemplateConversionComparison.template_recursive_body_retyping wfΣ
    (sq wf1) typesok (sq lt1) (sq lb1) (sq lb2) dk ek) as [ted].
  destruct (conv_rred tb2 rr2) as [cu2].
  pose proof (cu2' := conv_retarget (PCUICContextConversionTyp.context_conversion_cumulSpec0 (wfΣ := wfΣ) cc wf1 cu2) ted).
  pose proof (tr2 := (cumul_typing wfΣ _ Conv _ _ _ cu2').2).
  pose proof (lt1k := below1 k d dk r1 (proj1 rr1)).
  pose proof (lt2k := below2 k e ek r2 (proj1 rr2)). rewrite <- lds in lt2k.
  pose proof (re := cel_retype (Γ ,,, fix_context es) (Γ ,,, fix_context ds) (Red1aOrdK.Eshift #|ds| E) r2
    cc wf1 (fix_bodies_same Γ ds es lds) (wit_typed _ _ _ wr2')).
  assert (pl : ValueTreeTotal.plt (Σ := Σ) (celt (Γ ,,, fix_context ds) (Red1aOrdK.Eshift #|ds| E) r1)
                 (celt (Γ ,,, fix_context ds) (Red1aOrdK.Eshift #|ds| E) r2)
                 g.(ValueTreeMeasure.g_c1) g.(ValueTreeMeasure.g_c2)).
  { split; [exact (ValueTreeMeasure.oelt_oele _ _ lt1k)|]. split; [|left; exact lt1k].
    exact (ValueTreeMeasure.oelt_oele _ _ (ValueTreeTotal.oele_lt_lt _ _ _ re lt2k)). }
  apply cd_callR.
  refine (proj1 (child (E' := Red1aOrdK.Eshift #|ds| E) IH (ValueTreeTotal.edge_strict_compare wfΣ hNorm hInj hComparison sn wit wit_typed
    case_below blk_below case_lets _ ty _ v1 v2 (Γ ,,, fix_context ds) _ _ r1 r2 hI hE' wA wr1 wr2' pl) _)).
  split; [exact hc'|].
  exists (lift0 #|fix_context ds| (dtype d)), (dsort d).
  split; [exact wA|]. split; [constructor; exact lifted|].
  split; [exact (TemplateConversionAgreements.TemplateConversionPositive.template_binder_relevance_sort (All_nth_error _ _ _ _ _ lt1 dk))|].
  split; [intros r w; exact (wit_typing wr1 tr1 w)|intros r w; exact (wit_typing wr2' tr2 w)].
Qed.

(** ** (a) for case frames *)

Lemma case_lets_template Γ F : vctx_ok declarations Q Γ ->
  case_lets F = vframe_lets_ok (TemplateConversion.template_inductive declarations) F.
Proof.
  intros hc. unfold case_lets, vframe_lets_ok. destruct F; try reflexivity.
  change (ot_lookup otree P) with (VGDecl.vlookup Q).
  unfold vinductive_g, TemplateConversion.template_inductive.
  rewrite (VGDecl.vlookup_eq (declarations := declarations) Q Γ _ hc).
  destruct (TemplateConversion.template_lookup declarations _) as [[]|]; reflexivity.
Qed.

(** A case frame of a view's frames, read in [t]: its parameters and indices are below the side,
    its predicate and branches [clos_below] when the frame is let-free ([case_lets]). *)
Lemma xframes_case_ok Γ E c r y K t : vctx_ok declarations Q Γ -> ValueTreeCore.eassum E Γ ->
  Red1aOrdK.ctyped (Σ := Σ) (Γ, r) -> rredc Γ r t -> oele (celt Γ E r) c -> (exists T, ∥ typing Σ Γ t T ∥) ->
  xframes_of (Σ := Σ) (declarations := declarations) Q wit Γ y K t ->
  forall F, In F K -> vframe_kind F = 1 -> ValueTreeTotal.frame_ok (Σ := Σ) wit case_below case_lets Γ E c F.
Proof.
  intros hcw hE ht hr hc [T [tT]] h.
  induction h as [|y vs args K t hw hK IH|y p u pars s0 K t hK IH|y fixapp na sA sB A B f K t _ hK IH
    |y ci p brs mdecl idecl pars pinvs pred brs' K t hd hcase hK IH]; intros F hin hk; cbn in hin.
  - destruct hin.
  - destruct hin as [<-|hin]; [discriminate|exact (IH hr tT F hin hk)].
  - destruct hin as [<-|hin]; [discriminate|exact (IH hr tT F hin hk)].
  - destruct hin as [<-|hin]; [discriminate|exact (IH hr tT F hin hk)].
  - destruct hin as [<-|hin]; [|exact (IH hr tT F hin hk)].
    assert (Bsub : forall Γ' E' a, Red1aOrd.isub Σ (Γ', a) (Γ, tCase ci p y brs) -> Esub (#|Γ'| - #|Γ|) E E' ->
              oelt (celt Γ' E' a) c).
    { intros Γ' E' a hs hE'. apply (below_side hE ht hr hc).
      exact (frames_sub_oelt hs eq_refl hK (ctyped_rred ht hr) hE'). }
    destruct hcase as (hpars & hinv & cpred & hlen & hbrs & hcode).
    destruct (xframes_typed hK tT) as [X [tX]].
    destruct (PCUICConversionCongruence.case_node_data (sq wfΣ) hd (sq tX)) as [[tret [_ [_ cbt]]]].
    cbn [ValueTreeTotal.frame_ok option_default].
    split; [|split].
    + apply Forall_forall. intros v hv.
      destruct (f2_map_in _ (fun a => a) pars p.(pparams) ltac:(rewrite map_id; exact hpars) v hv) as (a & ha & hva).
      exists a. split; [exact hva|right].
      destruct (In_nth_error _ _ ha) as [i hi]. exact (Bsub Γ E a (Red1aOrd.is_case_par Σ Γ ci p y brs i a hi) (Esub_same Γ E)).
    + apply Forall_forall. intros v hv.
      destruct (f2_map_in _ (fun a => a) pinvs p.(pindices) ltac:(rewrite map_id; exact hinv) v hv) as (a & ha & hva).
      exists a. split; [exact hva|right].
      destruct (In_nth_error _ _ ha) as [i hi]. exact (Bsub Γ E a (Red1aOrd.is_case_ind Σ Γ ci p y brs i a hi) (Esub_same Γ E)).
    + intros hl. rewrite (case_lets_template Γ _ hcw) in hl.
      destruct (ValueTreeLazy.NL.V.SD.case_letfree_of wfΣ ltac:(destruct HS as (_ & _ & htr); exact htr) (p := p) (brs := brs) hd (puinst p) pars (Some pinvs) (map decl_name (pcontext p)) pred brs' hl)
        as [apred abrs].
      exists ci, p, brs, mdecl, idecl, pars, pinvs, pred, brs', y, X.
      split; [reflexivity|]. split; [exact hd|]. split; [exact (conj hpars (conj hinv (conj cpred (conj hlen (conj hbrs hcode)))))|].
      split; [exact (sq tX)|]. split; [exact Bsub|].
      split.
      * exists (case_predicate_context ci.(ci_ind) mdecl idecl p), p.(preturn).
        split; [exact cpred|]. split; [exact apred|]. split; [constructor; exact (typing_wf_local tret)|].
        split; [exists (tSort p.(psort)); constructor; exact tret|].
        intros r' rr'.
        pose proof (hE' := ValueTreeTotal.eassum_shift E Γ (case_predicate_context ci.(ci_ind) mdecl idecl p) hE).
        assert (tp : Red1aOrdK.ctyped (Σ := Σ) (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p, p.(preturn)))
          by (constructor; eexists; exact tret).
        apply (ValueTreeTotal.oele_lt_lt _ _ _ (ValueTreeTotal.rred_oele wfΣ hInj hE' tp rr')).
        exact (Bsub _ _ _ (Red1aOrd.is_case_ret Σ Γ ci mdecl idecl p y brs hd) (Esub_app _ _ E)).
      * destruct (PCUICConversionCongruence.case_branches_judgements (sq cbt)) as [J].
        pose proof (All2i_length _ _ _ _ J) as lJ.
        apply Forall_forall. intros [names b] hin'. destruct (In_nth_error _ _ hin') as [i hi].
        destruct (nth_error brs i) as [br|] eqn:hbr;
          [|exfalso; apply nth_error_None in hbr; apply nth_error_Some_length in hi; lia].
        destruct (nth_error idecl.(ind_ctors) i) as [cdecl|] eqn:hcd;
          [|exfalso; apply nth_error_None in hcd; apply nth_error_Some_length in hbr; lia].
        pose proof (All2i_nth_error J hcd hbr) as Ji.
        destruct (hbrs i names b br cdecl hi hbr hcd) as [_ cw].
        destruct (PCUICConversionCongruence.branch_context_wf (sq Ji)) as [wfb].
        destruct (PCUICConversionCongruence.branch_body_typing (sq Ji)) as [[tb] _].
        exists (case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl), br.(bbody).
        split; [exact cw|]. split; [exact (abrs i br cdecl hbr hcd)|]. split; [constructor; exact wfb|].
        split; [eexists; constructor; exact tb|].
        intros r' rr'.
        pose proof (hE' := ValueTreeTotal.eassum_shift E Γ
          (case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl) hE).
        assert (tp : Red1aOrdK.ctyped (Σ := Σ)
          (Γ ,,, case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl, br.(bbody)))
          by (constructor; eexists; exact tb).
        apply (ValueTreeTotal.oele_lt_lt _ _ _ (ValueTreeTotal.rred_oele wfΣ hInj hE' tp rr')).
        exact (Bsub _ _ _ (Red1aOrd.is_case_br Σ Γ ci mdecl idecl p y brs i br cdecl hd hbr hcd) (Esub_app _ _ E)).
Qed.

(** The frames of [vnorm K]: merged application frames of [K]'s arguments, or [K]'s own other frames. *)
Lemma vnorm_in : forall (K : list (vframe tvalue)) F, In F (vnorm K) ->
  (exists xs, F = FApp xs /\ forall x, In x xs -> exists vs, In (FApp vs) K /\ In x vs) \/
  (In F K /\ vframe_kind F <> 0).
Proof.
  induction K as [|F0 K IH]; intros F hin; [destruct hin|].
  destruct F0 as [xs|ci u pars inv pn pred brs|p|fa]; cbn [vnorm] in hin.
  1: { destruct (vnorm K) as [|G K'] eqn:eK.
    + destruct hin as [<-|[]]. left. exists xs. split; [reflexivity|]. intros x hx. exists xs. split; [left; reflexivity|exact hx].
    + destruct G as [ys|ci u pars inv pn pred brs|p|fa].
      1: { destruct hin as [<-|hin].
        -- left. exists (xs ++ ys). split; [reflexivity|]. intros x hx. apply in_app_or in hx as [hx|hx].
           ++ exists xs. split; [left; reflexivity|exact hx].
           ++ destruct (IH (FApp ys) (or_introl eq_refl)) as [(zs & ez & hz)|[_ hk]]; [|cbn in hk; congruence].
              injection ez as <-. destruct (hz x hx) as (vs & hv & hxv). exists vs. split; [right; exact hv|exact hxv].
        -- destruct (IH F (or_intror hin)) as [(zs & -> & hz)|[hF hk]].
           ++ left. exists zs. split; [reflexivity|]. intros x hx. destruct (hz x hx) as (vs & hv & hxv).
              exists vs. split; [right; exact hv|exact hxv].
           ++ right. split; [right; exact hF|exact hk].
      }
      all: destruct hin as [<-|hin];
          [left; exists xs; split; [reflexivity|]; intros x hx; exists xs; split; [left; reflexivity|exact hx]|];
          (destruct (IH F hin) as [(zs & -> & hz)|[hF hk]];
           [left; exists zs; split; [reflexivity|]; intros x hx; destruct (hz x hx) as (vs & hv & hxv);
            exists vs; split; [right; exact hv|exact hxv]
           |right; split; [right; exact hF|exact hk]]).
  }
  all: destruct hin as [<-|hin]; [right; split; [left; reflexivity|discriminate]|];
      (destruct (IH F hin) as [(zs & -> & hz)|[hF hk]];
       [left; exists zs; split; [reflexivity|]; intros x hx; destruct (hz x hx) as (vs & hv & hxv);
        exists vs; split; [right; exact hv|exact hxv]
       |right; split; [right; exact hF|exact hk]]).
Qed.

(** (a): the normalised frames of a view, read in [t] (a reduct of the side's witness [r]), are [frame_ok]. *)
Lemma xframes_frame_ok Γ E c r y K t : vctx_ok declarations Q Γ -> ValueTreeCore.eassum E Γ ->
  Red1aOrdK.ctyped (Σ := Σ) (Γ, r) -> rredc Γ r t -> oele (celt Γ E r) c -> (exists T, ∥ typing Σ Γ t T ∥) ->
  xframes_of (Σ := Σ) (declarations := declarations) Q wit Γ y K t ->
  Forall (ValueTreeTotal.frame_ok (Σ := Σ) wit case_below case_lets Γ E c) (vnorm K).
Proof.
  intros hcw hE ht hr hc hT h. apply Forall_forall. intros F hin.
  destruct (vnorm_in K F hin) as [(xs & -> & hx)|[hF hk]].
  - cbn [ValueTreeTotal.frame_ok]. apply Forall_forall. intros x hxin. destruct (hx x hxin) as (vs & hv & hxv).
    exact (proj1 (Forall_forall _ _) (xframes_args_below Γ E c r y K t hE ht hr hc h vs hv) x hxv).
  - destruct F as [xs|ci u pars inv pn pred brs|p|fa]; cbn [ValueTreeTotal.frame_ok]; try exact I.
    + exfalso. apply hk. reflexivity.
    + exact (xframes_case_ok Γ E c r y K t hcw hE ht hr hc hT h _ hF eq_refl).
Qed.

(** ** [Dneutral]'s [HFix]/[HCoFix] heads: the block pair is [block_ok] *)

(** One side: the PCUIC block of a view's recursive head [x] (a [tFix]/[tCoFix] node inside [t], a reduct
    of the side's witness [r]) has its bodies below the side ([is_fix_body]/[is_cofix_body]). *)
Lemma blk_below_of Γ E c r x K t m mfix' :
  ValueTreeCore.eassum E Γ -> Red1aOrdK.ctyped (Σ := Σ) (Γ, r) -> rredc Γ r t -> oele (celt Γ E r) c ->
  xframes_of (Σ := Σ) (declarations := declarations) Q wit Γ x K t -> ValueTreeCore.core Σ E x = Some x ->
  (forall i d, nth_error mfix' i = Some d -> Red1aOrd.isub Σ (Γ ,,, fix_context mfix', d.(dbody)) (Γ, x)) ->
  rblock_of (Σ := Σ) Q wit Γ m mfix' -> ∥ wf_local Σ (Γ ,,, fix_context mfix') ∥ ->
  ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix' ∥ ->
  ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix') Γ) mfix' ∥ ->
  blk_below Γ E c m.
Proof.
  intros hE ht hr hc hK hcore hsub bo wf lt [lb].
  exists mfix'. split; [exact bo|]. split; [exact wf|]. split; [exact lt|]. split; [constructor; exact lb|].
  intros i d hd r' rr'.
  destruct (PCUICConversionCongruence.def_body_typing (sq (All_nth_error _ _ _ _ _ lb hd))) as [tb].
  pose proof (hE' := ValueTreeTotal.eassum_shift E Γ (fix_context mfix') hE). rewrite fix_context_length in hE'.
  assert (tp : Red1aOrdK.ctyped (Σ := Σ) (Γ ,,, fix_context mfix', dbody d)) by (constructor; eexists; exact tb).
  apply (ValueTreeTotal.oele_lt_lt _ _ _ (ValueTreeTotal.rred_oele wfΣ hInj hE' tp rr')).
  apply (below_side hE ht hr hc).
  exact (frames_sub_oelt (hsub i d hd) hcore hK (ctyped_rred ht hr) (Esub_fix Γ mfix' E)).
Qed.

(** One side's entry types: strictly below the side ([is_fix_ty]/[is_cofix_ty]). *)
Lemma blk_types_of Γ E c r x K t m mfix' :
  ValueTreeCore.eassum E Γ -> Red1aOrdK.ctyped (Σ := Σ) (Γ, r) -> rredc Γ r t -> oele (celt Γ E r) c ->
  xframes_of (Σ := Σ) (declarations := declarations) Q wit Γ x K t -> ValueTreeCore.core Σ E x = Some x ->
  (forall i d, nth_error mfix' i = Some d -> Red1aOrd.isub Σ (Γ, d.(dtype)) (Γ, x)) ->
  rblock_of (Σ := Σ) Q wit Γ m mfix' ->
  forall k na ty ra b, nth_error m k = Some (na, ty, ra, b) ->
    exists rt, wit Γ ty rt /\ oelt (celt Γ E rt) c.
Proof.
  intros hE ht hr hc hK hcore hsub [len nth] k na ty ra b hk.
  destruct (nth_error mfix' k) as [d|] eqn:dk;
    [|exfalso; apply nth_error_None in dk; apply nth_error_Some_length in hk;
      assert (h : #|m| <= k) by (rewrite len; exact dk); exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ hk h))].
  destruct (nth _ _ _ _ _ _ hk dk) as (_ & _ & wt & _).
  exists (dtype d). split; [exact wt|].
  apply (below_side hE ht hr hc).
  exact (frames_sub_oelt (hsub k d dk) hcore hK (ctyped_rred ht hr) (Esub_same Γ E)).
Qed.

Lemma block_ok_of Γ E c1 c2 (m1 m2 : list (aname * tvalue * nat * tvalue)) :
  (forall k na ty ra b, nth_error m1 k = Some (na, ty, ra, b) -> exists rt, wit Γ ty rt /\ oelt (celt Γ E rt) c1) ->
  (forall k na ty ra b, nth_error m2 k = Some (na, ty, ra, b) -> exists rt, wit Γ ty rt /\ oelt (celt Γ E rt) c2) ->
  blk_below Γ E c1 m1 -> blk_below Γ E c2 m2 ->
  ValueTreeTotal.block_ok (Σ := Σ) wit blk_below Γ E c1 c2 m1 m2.
Proof.
  intros h1 h2 b1 b2. split; [|split; [exact b1|exact b2]].
  intros k [[[na ty] ra] b] [[[na' ty'] ra'] b'] e1 e2.
  destruct (h1 k na ty ra b e1) as (r1 & w1 & l1). destruct (h2 k na' ty' ra' b' e2) as (r2 & w2 & l2).
  exists r1, r2. split; [exact w1|]. split; [exact w2|].
  split; [exact (ValueTreeMeasure.oelt_oele _ _ l1)|]. split; [exact (ValueTreeMeasure.oelt_oele _ _ l2)|left; exact l1].
Qed.

(** ** Row [Dneutral] *)

(** The [Dframes] child of a neutral pair: the heads [x1]/[x2] (read in the viewed reducts [t]/[u]
    of the sides' witnesses) convertible at [F], [ty] a witness of [F]; the walk starts empty. *)
Lemma neutral_frames_pl m Γv w1 w2 hK1 hK2 g Γ E h1 K1 K2 x1 x2 t u r1 r2 ty F pl :
  IHat g -> InvT m (Dneutral Γv w1 w2 hK1 hK2) g Γ E -> crel Γv Γ -> wo w1 ->
  wit Γ w1 r1 -> oele (celt Γ E r1) g.(ValueTreeMeasure.g_c1) ->
  wit Γ w2 r2 -> oele (celt Γ E r2) g.(ValueTreeMeasure.g_c2) ->
  rredc Γ r1 t -> rredc Γ r2 u ->
  tres (pview_t P w1) (h1, K1) -> match h1 with HInd _ _ | HConstruct _ _ _ => False | _ => True end ->
  forall x0 t0, wit Γ (phead_val P w1) x0 -> rredc Γ x0 x1 ->
  xframes_of (Σ := Σ) (declarations := declarations) Q wit Γ x0 K1 t0 -> endpoint_ok (Σ := Σ) (declarations := declarations) Q Γ t0 ->
  xframes_of (Σ := Σ) (declarations := declarations) Q wit Γ x1 K1 t ->
  xframes_of (Σ := Σ) (declarations := declarations) Q wit Γ x2 K2 u ->
  wit Γ ty F -> typing Σ Γ x1 F -> cumulSpec0 typing Σ Γ Conv x1 x2 F ->
  tres (plugsT otree P w1 K1) pl ->
  CD (callR U oracle m P (Dframes Γv w1 [] K1 ty (ot_head otree P w1) (vnorm K1) (vnorm K2) pl)).
Proof.
  intros IH hI hc wo1 hw1 hc1 hw2 hc2 rt ru th1 hh1 x0 t0 hx0 rx0 fo0 E0 fo1 fo2 hF tx1 cv hpl.
  destruct (wit_rtyped hw1) as [(T1 & tr1)]. destruct (wit_rtyped hw2) as [(T2 & tr2)].
  destruct (typed_rred tr1 rt) as [tt]. destruct (typed_rred tr2 ru) as [tu].
  pose proof (ValueTreeTotal.it_E _ _ _ _ _ _ _ _ _ _ _ _ _ _ hI) as hE.
  pose proof (wit_rctx hw1) as hcw.
  destruct (wit_rtyped hx0) as [(B0 & tx0)].
  destruct (conv_rred tx0 rx0) as [cx0].
  pose proof (cx := conv_retarget (cumul_Sym _ _ _ Conv _ _ _ cx0) tx1).
  apply cd_callR.
  refine (proj1 (child (E' := E) IH (ValueTreeTotal.edge_side_frames wfΣ hNorm hInj hComparison sn wit case_below blk_below case_lets
    Γv w1 [] K1 ty _ (vnorm K1) (vnorm K2) pl F hI eq_refl ltac:(cbn; lia)
    (xframes_frame_ok Γ E _ r1 x1 K1 t hcw hE (wit_typed _ _ _ hw1) rt hc1 (ex_intro _ T1 (sq tt)) fo1)
    (xframes_frame_ok Γ E _ r2 x2 K2 u hcw hE (wit_typed _ _ _ hw2) ru hc2 (ex_intro _ T2 (sq tu)) fo2) hF) _)).
  split; [exact hc|]. exists x1, x2, F, x0, t, u. split; [|split].
  - split; [exact hF|]. split; [exact (sq tx1)|]. split; [exact (sq cv)|]. split; [exact hx0|].
    split; [exact (sq cx)|].
    split; [exact (xframes_vnorm fo1)|]. split; [exact (xframes_vnorm fo2)|].
    split; [exists T1; exact (sq tt)|exists T2; exact (sq tu)].
  - split; [exact wo1|]. split; [exists r1; split; [exact hw1|exact rt]|]. split; [reflexivity|].
    split; [exists h1; split; [exact th1|exact hh1]|]. split; [constructor|exact hpl].
  - intros x0' y hx0' fy _. inversion fy; subst.
    destruct (wit_conv hx0 hx0' (cumul_typing wfΣ _ Conv _ _ _ cx).2) as [c0].
    exact (sq (conv_trans cx c0)).
Qed.

Lemma neutral_frames_cd m Γv w1 w2 hK1 hK2 g Γ E h1 K1 K2 x1 x2 t u r1 r2 ty F :
  IHat g -> InvT m (Dneutral Γv w1 w2 hK1 hK2) g Γ E -> crel Γv Γ -> wo w1 ->
  wit Γ w1 r1 -> oele (celt Γ E r1) g.(ValueTreeMeasure.g_c1) ->
  wit Γ w2 r2 -> oele (celt Γ E r2) g.(ValueTreeMeasure.g_c2) ->
  rredc Γ r1 t -> rredc Γ r2 u ->
  tres (pview_t P w1) (h1, K1) -> match h1 with HInd _ _ | HConstruct _ _ _ => False | _ => True end ->
  forall x0 t0, wit Γ (phead_val P w1) x0 -> rredc Γ x0 x1 ->
  xframes_of (Σ := Σ) (declarations := declarations) Q wit Γ x0 K1 t0 -> endpoint_ok (Σ := Σ) (declarations := declarations) Q Γ t0 ->
  xframes_of (Σ := Σ) (declarations := declarations) Q wit Γ x1 K1 t ->
  xframes_of (Σ := Σ) (declarations := declarations) Q wit Γ x2 K2 u ->
  wit Γ ty F -> typing Σ Γ x1 F -> cumulSpec0 typing Σ Γ Conv x1 x2 F ->
  CD (orec_bind (plugsT otree P w1 K1) (fun pl =>
        callR U oracle m P (Dframes Γv w1 [] K1 ty (ot_head otree P w1) (vnorm K1) (vnorm K2) pl))).
Proof.
  intros IH hI hc wo1 hw1 hc1 hw2 hc2 rt ru th1 hh1 x0 t0 hx0 rx0 fo0 E0 fo1 fo2 hF tx1 cv.
  apply cd_bind; [exact (plugs_cd fo0 E0 hx0 _ 0)|]. intros pl hpl.
  exact (neutral_frames_pl m Γv w1 w2 hK1 hK2 g Γ E h1 K1 K2 x1 x2 t u r1 r2 ty F pl IH hI hc wo1 hw1 hc1 hw2 hc2
    rt ru th1 hh1 x0 t0 hx0 rx0 fo0 E0 fo1 fo2 hF tx1 cv hpl).
Qed.

Lemma rview_head_inv {Γ t h K hv} : rview_of (Σ := Σ) (declarations := declarations) Q wit Γ t h K hv ->
  match h with HInd _ _ | HConstruct _ _ _ | HFix _ _ => True | _ =>
    exists x, rhead_of (Σ := Σ) (declarations := declarations) Q wit Γ x h /\
      head_wit (Σ := Σ) (declarations := declarations) Q wit Γ hv x K /\
      xframes_of (Σ := Σ) (declarations := declarations) Q wit Γ x K t end.
Proof. intros [x h0 K0 hv0 ho hx fo| | |]; [destruct h0; try exact I; exists x; auto|exact I|exact I|exact I]. Qed.

Lemma rview_fix_inv {Γ t mfix idx K hv} : rview_of (Σ := Σ) (declarations := declarations) Q wit Γ t (HFix mfix idx) K hv ->
  exists mfix', rblock_of (Σ := Σ) Q wit Γ mfix mfix' /\ wit Γ hv (tFix mfix' idx) /\
    xframes_of (Σ := Σ) (declarations := declarations) Q wit Γ (tFix mfix' idx) K t /\
    endpoint_ok (Σ := Σ) (declarations := declarations) Q Γ t.
Proof. intros h. inversion h as [x h0 K0 hv0 ho| | |]; subst; [inversion ho|eauto 6]. Qed.

Hypotheses (H_dc : H_dconst_spec Q wit)
  (H_tl : H_tele_spec Q wit)
  (H_hd : H_handle_spec Q wit)
  (H_dp : H_dproj_spec Q wit)
  (H_dcons : H_dcons_spec Q wit)
  (hU : forall u u', U.(TemplateConversion.template_instance_compare) u u' = Some true ->
          PCUICEquality.cmp_universe_instance (compare_universe Σ Conv) u u').

(** ** The telescope precondition ([tele_ok]) from the PCUIC telescope ([ValueDriverSoundB.lv_telescope_step]'s
    invariant, forwards: the [Dcompare] child's verdict is the continuation's premise) *)

(** The injector reads the telescope's entries: on a witnessed environment, the injection of entry
    [k] is defined and its answers witness the substituted entry. *)
Definition inj_good (inj : injector) (tel : Ast.Env.context) (j : nat) : Prop :=
  forall k decl, nth_error tel k = Some decl ->
  forall Γ env ts Ξ t T, decl_term decl = trans t -> vctx_ok declarations Q Γ -> env_wit wit Γ env ts ->
    subslet Σ Γ ts Ξ -> typing Σ (Γ ,,, Ξ) t T ->
    CD (injT otree P inj (k + j) #|Γ| env) /\
    forall v, tres (injT otree P inj (k + j) #|Γ| env) (Some v) -> wit Γ v (subst0 ts t).

Lemma inj_good_tail inj d tel j : inj_good inj (d :: tel) j -> inj_good inj tel (S j).
Proof.
  intros h k decl e Γ0 env ts Ξ t T et hcw ew sl ty. rewrite Nat.add_succ_r.
  exact (h (S k) decl e Γ0 env ts Ξ t T et hcw ew sl ty).
Qed.

Lemma tele_ok_of Γv Γ : crel Γv Γ -> forall tel Δ s s' args args' ws ws' values xs ys inj j,
  ∥ PCUICSubstCongr.conv_subslet2 (Σ := Σ) Γ s s' Δ Δ ∥ ->
  ∥ wf_local Σ (Γ ,,, Δ ,,, List.rev tel) ∥ ->
  ∥ cumul_ctx_inst (PCUICCtxInst.typed_cumul (Σ := Σ)) Γ args ws (subst_telescope s 0 tel) ∥ ->
  ∥ cumul_ctx_inst (PCUICCtxInst.typed_cumul (Σ := Σ)) Γ args' ws' (subst_telescope s' 0 tel) ∥ ->
  env_wit wit Γ values s ->
  Forall2 (fun v t => wit Γ v t) xs ws -> Forall2 (fun v t => wit Γ v t) ys ws' ->
  inj_good inj (trans_local tel) j ->
  tele_ok Γ Γv values (trans_local tel) inj j xs ys.
Proof.
  intros hc. pose proof hc as (len & hcw & [wfΓ] & _).
  induction tel as [|decl tel ih];
    intros Δ s s' args args' ws ws' values xs ys inj j hsub hwf [hl] [hr] hvals hxs hys hinj; [exact I|].
  destruct decl as [na [body|] T sd].
  - cbn [trans_local map trans_decl tele_ok option_map TemplateBasicAst.decl_body].
    pose proof (hb := PCUICConversionCongruence.prefix_head_let hwf). destruct hb as [hb]. pose proof hsub as [hs].
    destruct (hinj 0 _ eq_refl Γ values s Δ body T eq_refl hcw hvals
      (PCUICSubstCongr.conv_subslet2_left hs) hb) as [Dj Rj].
    rewrite len. split; [exact Dj|]. intros bv hbv.
    pose proof (Rj bv hbv) as wb.
    apply (ih (Δ ,, vdef na sd body T) (subst0 s body :: s) (subst0 s' body :: s') args args' ws ws').
    + exact (PCUICConversionCongruence.prefix_extend_def (sq wfΣ) hsub (sq hb)).
    + exact (PCUICConversionCongruence.prefix_tail_wf hwf).
    + exact (sq (SB.cumul_ctx_inst_def_step hl)).
    + exact (sq (SB.cumul_ctx_inst_def_step hr)).
    + constructor; [exact wb|exact hvals].
    + exact hxs.
    + exact hys.
    + exact (inj_good_tail _ _ _ _ hinj).
  - cbn [trans_local map trans_decl tele_ok option_map TemplateBasicAst.decl_body].
    destruct xs as [|x xs], ys as [|y ys]; try exact I.
    destruct (SB.cumul_ctx_inst_ass_step hl) as [a [args0 [wa [ws0 [-> [-> [[c [ha0 hwa]] tl]]]]]]].
    destruct (SB.cumul_ctx_inst_ass_step hr) as [a' [args0' [wa' [ws0' [-> [-> [[c' [ha'1 hwa']] tr]]]]]]].
    inversion hxs as [|? ? ? ? hx hxs']; subst.
    inversion hys as [|? ? ? ? hy hys']; subst.
    pose proof (hT := PCUICConversionCongruence.prefix_head_sorted hwf). pose proof hT as [hT0].
    pose proof hsub as [hs]. pose proof hwf as [hw].
    pose proof (sl := PCUICSubstCongr.conv_subslet2_left hs).
    destruct (hinj 0 _ eq_refl Γ values s Δ T (tSort sd) eq_refl hcw hvals sl hT0) as [Dj Rj].
    rewrite len. split; [exact Dj|]. intros ty hty.
    destruct (wit_self (Rj ty hty)) as (rA & wA & rrA).
    assert (tsT : typing Σ Γ (subst0 s T) (tSort sd)) by exact (PCUICSubstitution.substitution (wfΣ := wfΣ) (Δ := []) sl hT0).
    destruct (typed_rred tsT rrA) as [tA].
    destruct (PCUICConversionCongruence.prefix_right_head (sq wfΣ) hsub hT (sq hwa')) as [hwa'L].
    destruct (PCUICConversionCongruence.prefix_right_head (sq wfΣ) hsub hT (sq ha'1)) as [ha'0].
    exists rA, sd. split; [exact wA|]. split; [exact (sq tA)|].
    split; [exact (TemplateConversionAgreements.TemplateConversionCaseTelescope.prefix_head_relevance hw)|].
    split; [intros r hrr; destruct (wit_typing hx hwa hrr) as [t1]; exact (typing_rred_ty t1 tsT rrA)|].
    split; [intros r hrr; destruct (wit_typing hy hwa'L hrr) as [t2]; exact (typing_rred_ty t2 tsT rrA)|].
    intros V. destruct (V wa wa' hx hy) as [conv0].
    pose proof (mid := conv_retarget conv0 hwa).
    pose proof (wa_a' := ValueTreeLazy.NL.V.D.value_trans_chain wfΣ mid
      (conv_retarget (cumul_Sym _ _ _ Conv _ _ _ c') hwa'L)).
    pose proof (refl := SB.conv_subslet2_refl sl).
    pose proof (hwf' := PCUICConversionCongruence.prefix_tail_wf (sq hw)).
    apply (ih (Δ ,, vass na sd T) (wa :: s) (a' :: s') args0 args0' ws0 ws0').
    + exact (PCUICConversionCongruence.prefix_extend hsub (sq hwa) (sq ha'1) (sq wa_a')).
    + exact hwf'.
    + exact (SB.cumul_ctx_inst_resubst wfΣ hwf' (PCUICConversionCongruence.prefix_extend (sq refl) (sq ha0) (sq hwa) (sq c)) (sq tl)).
    + exact (sq tr).
    + constructor; [exact hx|exact hvals].
    + exact hxs'.
    + exact hys'.
    + exact (inj_good_tail _ _ _ _ hinj).
Qed.

(** The verdict of an accepted telescope walk ([tele_post]) on the PCUIC telescope of [tele_ok_of]:
    the two argument lists are related along it ([ValueDriverSoundB.lv_telescope_step], on witnesses). *)
Lemma tele_post_conv Γv Γ : crel Γv Γ -> forall tel Δ s s' args args' ws ws' values xs ys inj j,
  ∥ PCUICSubstCongr.conv_subslet2 (Σ := Σ) Γ s s' Δ Δ ∥ ->
  ∥ wf_local Σ (Γ ,,, Δ ,,, List.rev tel) ∥ ->
  ∥ cumul_ctx_inst (PCUICCtxInst.typed_cumul (Σ := Σ)) Γ args ws (subst_telescope s 0 tel) ∥ ->
  ∥ cumul_ctx_inst (PCUICCtxInst.typed_cumul (Σ := Σ)) Γ args' ws' (subst_telescope s' 0 tel) ∥ ->
  env_wit wit Γ values s ->
  Forall2 (fun v t => wit Γ v t) xs ws -> Forall2 (fun v t => wit Γ v t) ys ws' ->
  inj_good inj (trans_local tel) j ->
  tele_post Γ Γv values (trans_local tel) inj j xs ys ->
  ∥ cumul_ctx_inst (PCUICCtxInst.typed_cumul (Σ := Σ)) Γ args args' (subst_telescope s 0 tel) ∥.
Proof.
  intros hc. pose proof hc as (len & hcw & [wfΓ] & _).
  induction tel as [|decl tel ih];
    intros Δ s s' args args' ws ws' values xs ys inj j hsub hwf [hl] [hr] hvals hxs hys hinj hpost.
  { pose proof (SB.cumul_ctx_inst_nil_inv hl) as [-> _]. pose proof (SB.cumul_ctx_inst_nil_inv hr) as [-> _].
    exact (sq (cumul_ctx_inst_nil _ _)). }
  destruct decl as [na [body|] T sd].
  - cbn [trans_local map trans_decl tele_post option_map TemplateBasicAst.decl_body] in hpost.
    destruct hpost as [[bv hbv] K]. rewrite len in hbv, K.
    pose proof (hb := PCUICConversionCongruence.prefix_head_let hwf). destruct hb as [hb]. pose proof hsub as [hs].
    destruct (hinj 0 _ eq_refl Γ values s Δ body T eq_refl hcw hvals
      (PCUICSubstCongr.conv_subslet2_left hs) hb) as [_ Rj].
    pose proof (Rj bv hbv) as wb.
    destruct (ih (Δ ,, vdef na sd body T) (subst0 s body :: s) (subst0 s' body :: s') args args' ws ws' (bv :: values) xs ys inj (S j)
      (PCUICConversionCongruence.prefix_extend_def (sq wfΣ) hsub (sq hb)) (PCUICConversionCongruence.prefix_tail_wf hwf)
      (sq (SB.cumul_ctx_inst_def_step hl)) (sq (SB.cumul_ctx_inst_def_step hr))
      ltac:(constructor; [exact wb|exact hvals]) hxs hys
      (inj_good_tail _ _ _ _ hinj) (K bv hbv)) as [r].
    exact (sq (SB.cumul_ctx_inst_def_build r)).
  - destruct (SB.cumul_ctx_inst_ass_step hl) as [a [args0 [wa [ws0 [-> [-> [[c [ha0 hwa]] tl]]]]]]].
    destruct (SB.cumul_ctx_inst_ass_step hr) as [a' [args0' [wa' [ws0' [-> [-> [[c' [ha'1 hwa']] tr]]]]]]].
    inversion hxs as [|x ? xs0 ? hx hxs']; subst.
    inversion hys as [|y ? ys0 ? hy hys']; subst.
    cbn [trans_local map trans_decl tele_post option_map TemplateBasicAst.decl_body] in hpost.
    destruct hpost as [[ty hty] K]. rewrite len in hty, K. destruct (K ty hty) as [V hpost'].
    pose proof (hT := PCUICConversionCongruence.prefix_head_sorted hwf). pose proof hT as [hT0].
    pose proof hsub as [hs]. pose proof hwf as [hw].
    pose proof (sl := PCUICSubstCongr.conv_subslet2_left hs).
    destruct (hinj 0 _ eq_refl Γ values s Δ T (tSort sd) eq_refl hcw hvals sl hT0) as [_ Rj].
    destruct (wit_self (Rj ty hty)) as (rA & wA & rrA).
    assert (tsT : typing Σ Γ (subst0 s T) (tSort sd)) by exact (PCUICSubstitution.substitution (wfΣ := wfΣ) (Δ := []) sl hT0).
    destruct (typed_rred tsT rrA) as [tA].
    destruct (PCUICConversionCongruence.prefix_right_head (sq wfΣ) hsub hT (sq hwa')) as [hwa'L].
    destruct (PCUICConversionCongruence.prefix_right_head (sq wfΣ) hsub hT (sq ha'1)) as [ha'0].
    destruct (typing_rred_ty hwa tsT rrA) as [txA]. destruct (typing_rred_ty hwa'L tsT rrA) as [tyA].
    destruct (V rA sd wa wa' wA tA
      (TemplateConversionAgreements.TemplateConversionCaseTelescope.prefix_head_relevance hw) hx hy txA tyA) as [conv0].
    pose proof (mid := conv_retarget conv0 hwa).
    pose proof (wa_a' := ValueTreeLazy.NL.V.D.value_trans_chain wfΣ mid
      (conv_retarget (cumul_Sym _ _ _ Conv _ _ _ c') hwa'L)).
    pose proof (conv := ValueTreeLazy.NL.V.D.value_trans_chain wfΣ c wa_a').
    pose proof (refl := SB.conv_subslet2_refl sl).
    pose proof (hwf' := PCUICConversionCongruence.prefix_tail_wf (sq hw)).
    destruct (ih (Δ ,, vass na sd T) (wa :: s) (a' :: s') args0 args0' ws0 ws0' (x :: values) xs0 ys0 inj (S j)
      (PCUICConversionCongruence.prefix_extend hsub (sq hwa) (sq ha'1) (sq wa_a')) hwf'
      (SB.cumul_ctx_inst_resubst wfΣ hwf' (PCUICConversionCongruence.prefix_extend (sq refl) (sq ha0) (sq hwa) (sq c)) (sq tl))
      (sq tr)
      ltac:(constructor; [exact hx|exact hvals]) hxs' hys'
      (inj_good_tail _ _ _ _ hinj) hpost') as [r0].
    destruct (SB.cumul_ctx_inst_resubst wfΣ hwf'
      (PCUICConversionCongruence.prefix_extend (sq refl) (sq hwa) (sq ha0) (sq (cumul_Sym _ _ _ Conv _ _ _ c))) (sq r0)) as [r].
    exact (sq (SB.cumul_ctx_inst_ass_build (conv, (ha0, ha'0)) r)).
Qed.

(** ** [Dneutral]'s inductive and constructor heads ([ValueDriverSoundB.vneutral_ind_sound] on witnesses) *)

Definition fapp (F : vframe tvalue) : Prop := match F with FApp _ => True | _ => False end.
Definition fargs (F : vframe tvalue) : list tvalue := match F with FApp a => a | _ => [] end.

Lemma vsplit_norm_inv (K : list (vframe tvalue)) a : vsplit_args (vnorm K) = Some a -> Forall fapp K /\ a = concat (map fargs K).
Proof.
  induction K as [|F K ih] in a |- *.
  - cbn. intros [= <-]. split; [constructor|reflexivity].
  - destruct F as [xs| | |].
    2,3,4: change (vnorm (?F :: K)) with (F :: vnorm K); cbn; discriminate.
    change (vnorm (FApp xs :: K)) with
      (match vnorm K with FApp ys :: K' => FApp (xs ++ ys) :: K' | K' => FApp xs :: K' end).
    destruct (vnorm K) as [|[ys| | |] K'] eqn:nk; cbn [vsplit_args]; intro e.
    + injection e as <-. destruct (ih [] eq_refl) as [fa ea].
      split; [constructor; [exact I|exact fa]|]. cbn [map concat fargs]. rewrite <- ea. now rewrite app_nil_r.
    + destruct K'; [|discriminate e]. injection e as <-. destruct (ih ys eq_refl) as [fa ea].
      split; [constructor; [exact I|exact fa]|]. cbn [map concat fargs]. now rewrite <- ea.
    + discriminate e.
    + discriminate e.
    + discriminate e.
Qed.

Lemma xframes_apps {Γ x K t} : Forall fapp K -> xframes_of (Σ := Σ) (declarations := declarations) Q wit Γ x K t ->
  exists zs, t = mkApps x zs /\ Forall2 (fun v a => wit Γ v a) (concat (map fargs K)) (map aa_arg zs).
Proof.
  intros fa fr. induction fr as [x|x vs args K t hvs fr ih|x p u pars s K t fr ih
    |x fixapp na sA sB A B f K t hf fr ih|x ci p brs mdecl idecl pars pinvs pred brs' K t hd hc fr ih].
  - exists []. split; [reflexivity|constructor].
  - inversion fa as [|? ? _ fa']; subst.
    destruct (ih fa') as [zs [-> hz]].
    exists (args ++ zs). split; [now rewrite mkApps_app|].
    cbn [map concat fargs]. rewrite map_app. exact (Forall2_app hvs hz).
  - inversion fa as [|? ? f0 _]; contradiction.
  - inversion fa as [|? ? f0 _]; contradiction.
  - inversion fa as [|? ? f0 _]; contradiction.
Qed.

(** A saturated node takes no further application frames: its argument split is its own arguments. *)
Lemma xsplit_node {Γ x vs K t T a} : xframes_of (Σ := Σ) (declarations := declarations) Q wit Γ x K t ->
  (forall zs T, typing Σ Γ (mkApps x zs) T -> zs = []) -> typing Σ Γ t T ->
  vsplit_args (vnorm (VGViewHolds.vapp_frame vs K)) = Some a -> a = vs /\ t = x.
Proof.
  intros fo spine tt sp. destruct (vsplit_norm_inv _ _ sp) as [fa ea].
  assert (fK : Forall fapp K) by (destruct vs; [exact fa|inversion fa; assumption]).
  assert (ec : concat (map fargs (VGViewHolds.vapp_frame vs K)) = vs ++ concat (map fargs K)) by (destruct vs; reflexivity).
  destruct (xframes_apps fK fo) as (zs & -> & hz).
  pose proof (spine zs T tt) as ->. cbn in hz.
  assert (e0 : concat (map fargs K) = []) by (destruct (concat (map fargs K)); [reflexivity|inversion hz]).
  split; [rewrite ea, ec, e0, app_nil_r; reflexivity|reflexivity].
Qed.

Lemma rview_ind_inv {Γ t i u K hv} : rview_of (Σ := Σ) (declarations := declarations) Q wit Γ t (HInd i u) K hv ->
  exists args vs K0, K = VGViewHolds.vapp_frame vs K0 /\ Forall2 (fun v a => wit Γ v a) vs args /\
    xframes_of (Σ := Σ) (declarations := declarations) Q wit Γ (tInd i u args) K0 t.
Proof. intros h. inversion h as [x h0 K0 hv0 ho| | |]; subst; [inversion ho|eauto 6]. Qed.

Lemma rview_construct_inv {Γ t i k u K hv} : rview_of (Σ := Σ) (declarations := declarations) Q wit Γ t (HConstruct i k u) K hv ->
  exists args vs K0, K = VGViewHolds.vapp_frame vs K0 /\ Forall2 (fun v a => wit Γ v a) vs args /\
    xframes_of (Σ := Σ) (declarations := declarations) Q wit Γ (tConstruct i k u args) K0 t.
Proof. intros h. inversion h as [x h0 K0 hv0 ho| | |]; subst; [inversion ho|eauto 6]. Qed.

(** The arguments of a node [t] (a viewed reduct of a side's witness) are below the side. *)
Lemma node_args_below Γ E c r t vs args : ValueTreeCore.eassum E Γ -> Red1aOrdK.ctyped (Σ := Σ) (Γ, r) ->
  rredc Γ r t -> oele (celt Γ E r) c -> ValueTreeCore.core Σ E t = Some t ->
  (forall a, In a args -> Red1aOrd.isub Σ (Γ, a) (Γ, t)) -> Forall2 (fun v a => wit Γ v a) vs args ->
  Forall (ValueTreeTotal.arg_below (Σ := Σ) wit Γ E c) vs.
Proof.
  intros hE ht hr hc hcore hs f. induction f as [|v a vs args hv f ih]; constructor.
  - exists a. split; [exact hv|right]. apply (below_side hE ht hr hc).
    exact (sub_oelt0 (hs a (or_introl eq_refl)) hcore (ctyped_rred ht hr)).
  - apply ih. intros a' h. exact (hs a' (or_intror h)).
Qed.

(** The declaration injector reads the telescope ([H_tele]'s equations) through [H_dinject]. *)
Lemma inj_good_decl r tel : (forall j decl, nth_error tel j = Some decl -> forall d env,
    VGDecl.vdinject Q r j d env = VGInject.vinject Q d env (decl_term decl)) -> inj_good (IjDecl r) tel 0.
Proof.
  intros h k decl e Γ0 env ts Ξ t T et hcw ew sl ty. rewrite Nat.add_0_r.
  refine (H_dinject Γ0 r k env ts Ξ t T _ hcw ew sl ty).
  intros d env'. rewrite (h k decl e d env'), et. reflexivity.
Qed.

(** The injector of a telescope's own terms ([IjOf]) reads them through [H_inject]. *)
Lemma inj_good_of tel : inj_good (IjOf tel) tel 0.
Proof.
  intros k decl e Γ0 env ts Ξ t T et hcw ew sl ty. rewrite Nat.add_0_r. cbn [injT]. rewrite e, et.
  exact (H_inject Γ0 env ts Ξ t T hcw ew sl ty).
Qed.

(** ** Record η ([veta_t], urp-u7f3u): [ValueDriverSoundB.veta_sound]'s PCUIC side on witnesses (domain only) *)

Lemma inj_good_skipn inj tel n : inj_good inj tel 0 -> inj_good inj (skipn n tel) n.
Proof.
  intros h k decl e Γ0 env ts Ξ t T et hcw ew sl ty.
  rewrite nth_error_skipn in e.
  pose proof (h (n + k) decl e Γ0 env ts Ξ t T et hcw ew sl ty) as r.
  rewrite Nat.add_0_r in r. replace (k + n) with (n + k) by lia. exact r.
Qed.

Lemma inj_good_firstn inj tel n j : inj_good inj tel j -> inj_good inj (firstn n tel) j.
Proof.
  intros h k decl e. apply h. rewrite <- (firstn_skipn n tel).
  rewrite nth_error_app1; [exact e|exact (nth_error_Some_length e)].
Qed.

(** The parameter prefix [vprefill_t] builds ([ValueDriverSoundB.vprefill_sound] on witnesses): the
    parameters' values (the constructor's parameter arguments at the assumptions, the injected bodies at
    the lets) witness the substitution [make_context_subst] makes. *)
Lemma vprefill_ok Γ r : vctx_ok declarations Q Γ -> forall tel Δ s pars xs vals j s',
  ∥ PCUICSubstCongr.conv_subslet2 (Σ := Σ) Γ s s Δ Δ ∥ ->
  ∥ wf_local Σ (Γ ,,, Δ ,,, List.rev tel) ∥ ->
  ∥ cumul_ctx_inst (PCUICCtxInst.typed_cumul (Σ := Σ)) Γ pars pars (subst_telescope s 0 tel) ∥ ->
  env_wit wit Γ vals s ->
  Forall2 (fun v t => wit Γ v t) xs pars ->
  inj_good (IjDecl r) (trans_local tel) j ->
  PCUICContextSubst.make_context_subst tel pars s = Some s' ->
  CD (vprefill_t otree P r #|Γ| j vals (trans_local tel) xs) /\
  forall pv, tres (vprefill_t otree P r #|Γ| j vals (trans_local tel) xs) (Some pv) ->
    env_wit wit Γ pv s'.
Proof.
  intros hcw. induction tel as [|decl tel ih];
    intros Δ s pars xs vals j s' hsub hwf [hl] hvals hxs hinj ms.
  - cbn in ms |- *. destruct pars as [|p pars]; [|discriminate ms]. injection ms as <-.
    split; [exact I|]. intros pv h. apply tres_ret_inv in h. injection h as <-. exact hvals.
  - destruct decl as [na [body|] T sd].
    + cbn [trans_local map trans_decl vprefill_t option_map TemplateBasicAst.decl_body].
      cbn [PCUICContextSubst.make_context_subst decl_body] in ms.
      pose proof (hb := PCUICConversionCongruence.prefix_head_let hwf). destruct hb as [hb]. pose proof hsub as [hs].
      destruct (hinj 0 _ eq_refl Γ vals s Δ body T eq_refl hcw hvals
        (PCUICSubstCongr.conv_subslet2_left hs) hb) as [Dj Rj].
      cbn [injT Nat.add] in Dj, Rj.
      assert (IH : forall bv, tres (ot_dinject otree P r j #|Γ| vals) (Some bv) ->
        CD (vprefill_t otree P r #|Γ| (S j) (bv :: vals) (trans_local tel) xs) /\
        forall pv, tres (vprefill_t otree P r #|Γ| (S j) (bv :: vals) (trans_local tel) xs) (Some pv) ->
          env_wit wit Γ pv s').
      { intros bv hbv. pose proof (Rj bv hbv) as wb.
        apply (ih (Δ ,, vdef na sd body T) (subst0 s body :: s) pars xs (bv :: vals) (S j) s').
        - exact (PCUICConversionCongruence.prefix_extend_def (sq wfΣ) hsub (sq hb)).
        - exact (PCUICConversionCongruence.prefix_tail_wf hwf).
        - exact (sq (SB.cumul_ctx_inst_def_step hl)).
        - constructor; [exact wb|exact hvals].
        - exact hxs.
        - exact (inj_good_tail _ _ _ _ hinj).
        - exact ms. }
      split.
      * apply cd_bindO; [exact Dj|]. intros bv hbv. exact (proj1 (IH bv hbv)).
      * intros pv h. destruct (tres_bindO _ _ _ h) as (bv & hbv & h2). exact (proj2 (IH bv hbv) pv h2).
    + cbn [trans_local map trans_decl vprefill_t option_map TemplateBasicAst.decl_body].
      destruct pars as [|p pars]; [cbn in ms; discriminate ms|].
      cbn [PCUICContextSubst.make_context_subst decl_body] in ms.
      destruct xs as [|x xs]; [inversion hxs|]. inversion hxs as [|? ? ? ? hx hxs']; subst.
      destruct (SB.cumul_ctx_inst_ass_step hl) as [a [args0 [wa [ws0 [ea [ew [[c [ha0 hwa]] tl]]]]]]].
      injection ea as e1 e2. injection ew as e3 e4. subst a args0 wa ws0.
      apply (ih (Δ ,, vass na sd T) (p :: s) pars xs (x :: vals) (S j) s').
      * exact (PCUICConversionCongruence.prefix_extend hsub (sq ha0) (sq ha0) (sq (cumul_Refl typing Σ Γ Conv p _ ha0))).
      * exact (PCUICConversionCongruence.prefix_tail_wf hwf).
      * exact (sq tl).
      * constructor; [exact hx|exact hvals].
      * exact hxs'.
      * exact (inj_good_tail _ _ _ _ hinj).
      * exact ms.
Qed.

(** The other side's projections ([ValueDriverSoundB.vprojs_holds_rec] on witnesses): each answer witnesses a
    reduct of the typed projection of the other side's witness [t]; on a [peta] projection its element is
    [⪯] that of [t]. *)
Lemma vprojs_ok Γ na sA A i npars u0 pars t v (projs : list projection_body) start :
  vctx_ok declarations Q Γ -> wit Γ v t -> subslet Σ Γ [t] [vass na sA A] ->
  (forall j pd, nth_error projs j = Some pd -> ∑ T, typing Σ (Γ ,,, [vass na sA A])
     (tProj (mkProjection i npars (start + j)) u0 (map (lift0 1) pars) (subst_instance u0 pd.(proj_sort)) (tRel 0)) T) ->
  CD (mapT (fun k => pinject_t P #|Γ| [v] (Ast.tProj (mkProjection i npars k) (Ast.tRel 0))) (seq start #|projs|)) /\
  forall ps, tres (mapT (fun k => pinject_t P #|Γ| [v] (Ast.tProj (mkProjection i npars k) (Ast.tRel 0))) (seq start #|projs|)) (Some ps) ->
    exists ws, Forall2 (fun v t => wit Γ v t) ps ws /\
      Forall2 (fun p w => rredc Γ p w /\ exists B, ∥ typing Σ Γ p B ∥)
        (mapi_rec (fun k pd => tProj (mkProjection i npars k) u0 pars (subst_instance u0 pd.(proj_sort)) t) projs start) ws /\
      (forall E, ValueTreeCore.eassum E Γ -> (forall k, ValueTreeCore.peta Σ (mkProjection i npars k) = true) ->
        Forall (fun y => exists r, wit Γ y r /\ oele (celt Γ E r) (celt Γ E t)) ps).
Proof.
  intros hcw held slet. induction projs as [|pd projs ih] in start |- *; cbn [length seq mapT mapi_rec]; intros typed.
  { split; [exact I|]. intros ps h. apply tres_ret_inv in h. injection h as <-.
    exists []. split; [constructor|]. split; [constructor|]. intros; constructor. }
  assert (erased : trans (tProj (mkProjection i npars start) u0 (map (lift0 1) pars)
    (subst_instance u0 pd.(proj_sort)) (tRel 0)) = Ast.tProj (mkProjection i npars start) (Ast.tRel 0)) by reflexivity.
  assert (inst : subst0 [t] (tProj (mkProjection i npars start) u0 (map (lift0 1) pars)
    (subst_instance u0 pd.(proj_sort)) (tRel 0)) =
    tProj (mkProjection i npars start) u0 pars (subst_instance u0 pd.(proj_sort)) t).
  { cbn [subst]. rewrite map_map.
    assert (em : forall x, subst [t] 0 (lift0 1 x) = x) by (intro x; exact (PCUICLiftSubst.simpl_subst_k [t] x 0 1 eq_refl)).
    rewrite (map_ext _ _ _ em), map_id. change (0 - 0)%nat with 0%nat. cbn [nth_error]. now rewrite PCUICLiftSubst.lift0_id. }
  destruct (typed 0 pd eq_refl) as [B hB]. rewrite Nat.add_0_r in hB.
  assert (ew : env_wit wit Γ [v] [t])
    by (constructor; [exact held|constructor]).
  destruct (H_inject Γ [v] [t] [vass na sA A] _ B hcw ew slet hB) as [D1 R1].
  rewrite erased in D1, R1.
  destruct (ih (S start)) as [D2 R2].
  { intros j pd' hj. destruct (typed (S j) pd' hj) as [T hT]. rewrite Nat.add_succ_r in hT. exact (T; hT). }
  pose proof (PCUICSubstitution.substitution (wfΣ := wfΣ) (Δ := []) slet hB) as tB. cbn [subst_context length] in tB.
  rewrite inst in tB.
  split.
  - apply cd_bindO; [exact D1|]. intros y _. apply cd_bindO; [exact D2|]. intros; exact I.
  - intros ps h. destruct (tres_bindO _ _ _ h) as (y & hy & h2). destruct (tres_bindO _ _ _ h2) as (ys & hys & h3).
    apply tres_ret_inv in h3. injection h3 as <-.
    destruct (wit_self (R1 y hy)) as (ry & wy & rry). rewrite inst in rry.
    destruct (R2 ys hys) as (ws & hws & rws & mws).
    exists (ry :: ws). split; [constructor; [exact wy|exact hws]|].
    split; [constructor; [split; [exact rry|exists (subst0 [t] B); exact (sq tB)]|exact rws]|].
    intros E hE hp. constructor; [|exact (mws E hE hp)].
    exists ry. split; [exact wy|].
    refine (ValueTreeMeasure.oele_trans _ _ _ (rred_oele_c hE _ rry) _).
    + constructor. exists (subst0 [t] B). exact tB.
    + exact (ValueTreeMeasure.cel_proj_ele (hp start) tB).
Qed.

(** Reducts of typed terms, pointwise: convertible ([cumul_ctx_inst_of_pointwise]'s premise). *)
Lemma rred_pointwise {Γ l ws} : Forall2 (fun p w => rredc Γ p w /\ exists B, ∥ typing Σ Γ p B ∥) l ws ->
  ∥ All2 (fun p w => ((p = w) + ∑ B, cumulSpec0 typing Σ Γ Conv p w B)%type) l ws ∥.
Proof.
  induction 1 as [|p w l ws [rr [B [tp]]] _ [ih]]; [exact (sq All2_nil)|].
  destruct (conv_rred tp rr) as [c].
  exact (sq (All2_cons (inr (B; c)) ih)).
Qed.

Lemma Forall_skipn' {A} (Pr : A -> Prop) n l : Forall Pr l -> Forall Pr (skipn n l).
Proof. intros h. revert n. induction h as [|x l hx h ih]; intros [|n]; cbn; try constructor; auto. Qed.

(** A component of a node whose element is defined: a bare η-variable's element is [None], so it is strictly
    below the (defined) side too. *)
Lemma below_strict Γ E c vs : Forall (ValueTreeTotal.arg_below (Σ := Σ) wit Γ E c) vs -> (exists x, c = Some x) ->
  Forall (fun v => exists r, wit Γ v r /\ oelt (celt Γ E r) c) vs.
Proof.
  intros h [x ->]. induction h as [|v vs [r [hr hb]] _ ih]; constructor; try exact ih.
  exists r. split; [exact hr|]. destruct hb as [hb|hl]; [|exact hl].
  rewrite (ValueTreeTotal.bare_cel Γ E r hb). exact I.
Qed.

(** The compared positions of record η: the constructor's fields (strictly below their side) against the
    other side's projections ([⪯] theirs), in the problem's orientation. *)
Lemma pos_eta Γ E c1 c2 (left : bool) cc cn : forall xs ys,
  (if left then cc = c1 /\ cn = c2 else cc = c2 /\ cn = c1) -> #|xs| = #|ys| ->
  Forall (fun x => exists r, wit Γ x r /\ oelt (celt Γ E r) cc) xs ->
  Forall (fun y => exists r, wit Γ y r /\ oele (celt Γ E r) cn) ys ->
  Forall2 (ValueTreeTotal.pos_ok (Σ := Σ) wit Γ E c1 c2) (if left then xs else ys) (if left then ys else xs).
Proof.
  intros xs ys es; induction xs as [|x xs ih] in ys |- *; destruct ys as [|y ys]; cbn; intros e h1 h2; try discriminate.
  - destruct left; constructor.
  - inversion h1 as [|? ? hx h1']; subst. inversion h2 as [|? ? hy h2']; subst.
    destruct hx as (r1 & w1 & l1). destruct hy as (r2 & w2 & l2).
    pose proof (ih ys ltac:(lia) h1' h2') as rest.
    destruct left; destruct es as [-> ->]; constructor; try exact rest.
    + exists r1, r2. split; [exact w1|]. split; [exact w2|]. right.
      split; [exact (ValueTreeMeasure.oelt_oele _ _ l1)|]. split; [exact l2|left; exact l1].
    + exists r2, r1. split; [exact w2|]. split; [exact w1|]. right.
      split; [exact l2|]. split; [exact (ValueTreeMeasure.oelt_oele _ _ l1)|right; exact l1].
Qed.

(** [veta_hyp] ([ValueDriverSoundB.veta_sound]'s PCUIC side on witnesses, domain only): on the constructor
    side, the node [tConstruct i 0 u args1] typed at the record [tInd i u pars]; the other side has that type
    too (the common type, [typing_unique_path]); the declaration the driver reads is the environment's
    ([H_dcons]) and so is the telescope ([H_tele]); the other side's projections are injected at
    [Ξ = [vass (tInd i u pars)]] ([vprojs_ok]), the parameters pre-filled ([vprefill_ok]); the fields'
    [Dtelescope] child is below the call ([pos_eta]) and its precondition is [tele_ok_of] at the
    parameters' substitution. *)
Lemma veta_ok g m : IHat g -> veta_hyp g m.
Proof.
  intros IH c Γ E w1 w2 left wc wn hKc hI es kc hc o1 o2 CT ew th vc.
  pose proof (ValueTreeTotal.it_E _ _ _ _ _ _ _ _ _ _ _ _ _ _ hI) as hE.
  destruct (ValueTreeTotal.inv_side wfΣ hNorm hInj hComparison sn wit case_below blk_below case_lets hI es)
    as (_ & _ & _ & (r1 & h1 & le1) & (r2 & h2 & le2)).
  destruct CT as (T & ty1 & ty2).
  assert (SD : exists cc cn rc rn, wit Γ wc rc /\ oele (celt Γ E rc) cc /\ wit Γ wn rn /\ oele (celt Γ E rn) cn /\
      wo wc /\ ∥ typing Σ Γ rc T ∥ /\ ∥ typing Σ Γ rn T ∥ /\
      (if left then cc = g.(ValueTreeMeasure.g_c1) /\ cn = g.(ValueTreeMeasure.g_c2)
       else cc = g.(ValueTreeMeasure.g_c2) /\ cn = g.(ValueTreeMeasure.g_c1))).
  { destruct left; destruct ew as [-> ->].
    - exists g.(ValueTreeMeasure.g_c1), g.(ValueTreeMeasure.g_c2), r1, r2.
      exact (conj h1 (conj le1 (conj h2 (conj le2 (conj o1 (conj (ty1 r1 h1) (conj (ty2 r2 h2) (conj eq_refl eq_refl)))))))).
    - exists g.(ValueTreeMeasure.g_c2), g.(ValueTreeMeasure.g_c1), r2, r1.
      exact (conj h2 (conj le2 (conj h1 (conj le1 (conj o2 (conj (ty2 r2 h2) (conj (ty1 r1 h1) (conj eq_refl eq_refl)))))))). }
  clear ew.
  destruct SD as (cc & cn & rc & rn & hwc & lec & hwn & len & owc & [tyc0] & [tyn0] & ecc).
  destruct hKc as [h K].
  assert (eh : exists ind k0 u1, h = HConstruct ind k0 u1) by (destruct h; try discriminate vc; eauto).
  destruct eh as (ind & k0 & u1 & ->). clear vc.
  cbn [veta_t].
  pose proof (H_dcons Γ wc rc (HConstruct ind k0 u1, K) hwc th ind k0 u1 eq_refl) as HD.
  destruct (vdecl_ind_g (ot_decl_of otree P) wc ind) as [[tmd tid]|] eqn:ed; [|exact I].
  specialize (HD tmd tid eq_refl).
  match goal with |- CD (if ?b then _ else _) => destruct b eqn:guard; [|exact I] end.
  apply andb_true_iff in guard as [record cofin].
  destruct (proj2 (H_tl Γ wc rc _ hwc th) ind k0 u1 eq_refl) as [etel dinj].
  destruct (ot_tele otree P (DCtor wc)) as [tl|] eqn:et; [|exact I].
  assert (dj : forall j decl, nth_error tl j = Some decl -> forall d env,
      VGDecl.vdinject Q (DCtor wc) j d env = VGInject.vinject Q d env (decl_term decl))
    by (intros j decl e; exact (dinj tl j decl eq_refl e)).
  clear dinj.
  destruct (vsplit_args (vnorm K)) as [a|] eqn:sp; [|exact I].
  (* the constructor side: a node *)
  pose proof owc as (v0 & hv0 & xv0).
  destruct (proj2 (H_view Γ v0 wc rc xv0 hv0 hwc) _ th) as (t & rt & vo & _). cbn [fst snd] in vo.
  destruct (rview_construct_inv vo) as (args1 & vs & K0 & -> & hvs & fo).
  destruct (typed_rred tyc0 rt) as [tt].
  destruct (xsplit_node fo (fun zs T h => ltac:(eapply SB.construct_spine_nil; eauto using wfΣ, hInj)) tt sp) as [-> ->].
  destruct (PCUICAlphaAdmissible.inversion_tConstruct (wfΣ := wfΣ) tt) as [md [id [cd [wfΓ [declared [cu walk]]]]]].
  pose proof HS as (_ & _ & translated).
  pose proof (wit_rctx hwc) as hcw.
  destruct (StagedAgree.agree_constructor_inductive wfΣ translated declared)
    as [rawmd [rawid [[block body] lookupi]]]. cbn [fst] in block, body, lookupi.
  rewrite (proj1 hcw), lookupi in HD. injection HD as e1 e2. subst tmd tid.
  pose proof (eta := eq_trans (eq_sym (TemplateConversionAgreements.TemplateConversionRecordTelescope.template_translated_eta_record
    _ _ _ _ _ _ body)) record).
  destruct (PCUICNormalSound.eta_record_inv eta) as [cd0 [ctors [noidx nprojs]]].
  assert (k0 = 0 /\ cd0 = cd) as [-> ->].
  { pose proof (hh := proj2 declared). rewrite ctors in hh.
    destruct k0 as [|[|k0]]; cbn in hh; try discriminate hh. injection hh as e. split; [reflexivity|exact e]. }
  destruct (StagedAgree.agree_declared_constructor wfΣ translated declared)
    as [rawmd' [block' lookupc]].
  rewrite (proj1 hcw), lookupc in etel. cbn [option_map] in etel. injection etel as etl.
  rewrite block in block'. injection block' as e3. subst rawmd'.
  rewrite (TemplateConversionAgreements.TemplateConversionRecordTelescope.template_constructor_telescope_trans
    (Σ := Σ) ind md cd rawmd u1 block cu) in etl.
  subst tl.
  rewrite (TemplateConversionAgreements.TemplateConversionRecordTelescope.template_translated_npars _ _ _ block),
    (TemplateConversionFoundations.TemplateConversionCase.template_translated_parameters _ _ _ block), trans_local_length,
    (TemplateConversionSimulations.TemplateConversionProjection.template_translated_projections _ _ _ _ _ _ body), length_map,
    (proj1 hc).
  rewrite SB.cstr_telescope_split in dj |- *.
  assert (nd : #|md.(ind_params)| = #|List.rev md.(ind_params)@[u1]|) by now rewrite List.length_rev, subst_instance_length.
  rewrite nd.
  destruct (SB.trans_local_firstn_skipn (List.rev md.(ind_params)@[u1]) (List.rev cd.(cstr_args)@[u1])) as [ef es'].
  rewrite ef, es'.
  pose proof (inj_good_firstn _ _ #|List.rev md.(ind_params)@[u1]| 0 (inj_good_decl _ _ dj)) as injp. rewrite ef in injp.
  pose proof (inj_good_skipn _ _ #|List.rev md.(ind_params)@[u1]| (inj_good_decl _ _ dj)) as injf. rewrite es' in injf.
  (* its type: the record at its parameters; the other side's too *)
  set (pars := firstn md.(ind_npars) args1).
  assert (hnode : cstr_node_type ind md cd u1 args1 = tInd ind u1 pars).
  { pose proof (hidx := PCUICIrrelevantIota.declared_constructor_indices_length (wfΣ := wfΣ) declared).
    rewrite noidx in hidx. cbn in hidx. apply length_zero_iff_nil in hidx.
    unfold cstr_node_type, cstr_node_indices. rewrite hidx. cbn. rewrite app_nil_r.
    now rewrite (onNpars (PCUICWeakeningEnvTyp.on_declared_inductive (wfΣ := wfΣ) (proj1 declared)).1). }
  pose proof (tyc := type_Construct Σ Γ ind 0 u1 args1 md id cd wfΓ declared cu walk).
  rewrite hnode in tyc.
  pose proof (path := PCUICAnnotatedTypingUnique.typing_unique_path wfΣ Γ _ T _ tt tyc).
  pose proof (tyu := PCUICConversionChain.typing_along_cumul_path Γ rn T _ path tyn0).
  destruct (PCUICAnnotatedTypingBoundary.annotated_typing_boundary (wfΣ := wfΣ) tyc) as [s sorted].
  (* the other side's projections *)
  assert (slet : subslet Σ Γ [rn] [vass (mkBindAnn nAnon (relevance_of_sort s)) s (tInd ind u1 pars)]).
  { econstructor; [constructor|]. rewrite subst_empty. exact tyu. }
  destruct (vprojs_ok Γ _ s (tInd ind u1 pars) ind md.(ind_npars) u1 pars rn wn id.(ind_projs) 0 hcw hwn slet
    (fun j pd e => SB.proj_open_typing wfΣ declared noidx sorted j pd e)) as [Dp Rp].
  apply cd_bindO; [exact Dp|]. intros p hp.
  destruct (Rp p hp) as (ws2 & hp2 & rp2 & mp2).
  (* the split at the parameters *)
  destruct (PCUICConversionCongruence.record_eta_walk (sq wfΣ) declared eta (sq tyc)) as [walk1].
  destruct (PCUICConversionCongruence.record_eta_walk (sq wfΣ) declared eta (sq tyu)) as [walk2].
  destruct (SB.ctor_fields_projections wfΣ declared eta cu walk tyc hnode) as [fields].
  pose proof (npars := onNpars (PCUICWeakeningEnvTyp.on_declared_inductive (wfΣ := wfΣ) (proj1 declared)).1).
  pose proof (lenw := PCUICTyping.ctx_inst_length walk).
  assert (cnt : context_assumptions (List.rev md.(ind_params)@[u1]) = #|pars|).
  { unfold pars. rewrite context_assumptions_rev, context_assumptions_subst_instance, length_firstn.
    rewrite context_assumptions_rev in lenw. unfold cstr_telescope, app_context in lenw.
    rewrite context_assumptions_app, !context_assumptions_subst_instance in lenw. lia. }
  rewrite SB.cstr_telescope_split in walk1, walk2.
  destruct (SB.ctx_inst_prefix cnt walk1) as [σ [dom [e1 codom1]]].
  destruct (SB.ctx_inst_prefix cnt walk2) as [σ2 [_ [e2 codom2]]].
  rewrite e1 in e2. injection e2 as e2. subst σ2.
  pose proof (F1 := SB.cumul_ctx_inst_of_pointwise wfΣ codom1 (All2_impl fields (fun _ _ x => inr x))).
  destruct (rred_pointwise rp2) as [cp2].
  pose proof (F2 := SB.cumul_ctx_inst_of_pointwise wfΣ codom2 cp2).
  destruct (PCUICConversionCongruence.record_eta_telescope_wf (sq wfΣ) declared (sq tyc)) as [wft].
  rewrite List.rev_involutive in wft. unfold cstr_telescope in wft. rewrite app_context_assoc in wft.
  pose proof (wfp := (All_local_env_app_inv wft).1).
  pose proof (sub := PCUICCtxInst.ctx_inst_subslet (wfΣ := wfΣ) wfp dom).
  pose proof (ess := PCUICCtxInst.ctx_inst_sub_spec dom). rewrite e1 in ess. injection ess as eσ.
  rewrite <- eσ in sub.
  pose proof (hsub := sq (SB.conv_subslet2_refl sub)).
  assert (hwf : ∥ wf_local Σ (Γ ,,, md.(ind_params)@[u1] ,,, List.rev (List.rev cd.(cstr_args)@[u1])) ∥)
    by (rewrite List.rev_involutive; exact (sq wft)).
  (* the parameter prefix *)
  assert (hwf0 : ∥ wf_local Σ (Γ ,,, [] ,,, List.rev (List.rev md.(ind_params)@[u1])) ∥)
    by (rewrite List.rev_involutive; exact (sq wfp)).
  destruct (vprefill_ok Γ (DCtor wc) hcw (List.rev md.(ind_params)@[u1]) [] [] pars (firstn md.(ind_npars) vs) [] 0 σ
    PCUICConversionCongruence.conv_subslet2_empty hwf0
    (SB.cumul_ctx_inst_empty_unmove (sq (PCUICCtxInst.cumul_ctx_inst_refl_typed dom)))
    (Forall2_nil _) (SB.Forall2_firstn' _ md.(ind_npars) _ _ hvs) injp e1) as [Dpre Rpre].
  apply cd_bindO; [exact Dpre|]. intros pv hpv. pose proof (Rpre pv hpv) as hvals.
  apply cd_bind; [|intros; exact I]. apply cd_callR.
  (* the child's measure: fields strictly below, projections [⪯] *)
  assert (ccS : exists x, cc = Some x).
  { destruct cc as [x|]; [eauto|exfalso].
    pose proof (ValueTreeMeasure.oele_trans _ _ _ (rred_oele_c hE (wit_typed _ _ _ hwc) rt) lec) as h0.
    unfold ValueTreeMeasure.cel in h0. cbn in h0. exact h0. }
  pose proof (fb := node_args_below Γ E cc rc _ vs args1 hE (wit_typed _ _ _ hwc) rt lec eq_refl
    (fun a ha => let '(ex_intro kk hk) := In_nth_error _ _ ha in Red1aOrd.is_construct_arg Σ Γ ind 0 u1 args1 kk a hk) hvs).
  assert (efin : Ast.Env.ind_finite rawmd = ind_finite md).
  { unfold trans_minductive_body in block. destruct (map_option_out _); [|discriminate].
    injection block as <-. reflexivity. }
  assert (hpeta : forall kk, ValueTreeCore.peta Σ (mkProjection ind md.(ind_npars) kk) = true).
  { intros kk. unfold ValueTreeCore.peta. cbn [proj_ind].
    rewrite (ValueTreeCore.decl_ind_lookup wfΣ (proj1 declared : declared_inductive Σ ind md id)), eta. cbn.
    rewrite efin in cofin. destruct (ind_finite md); cbn in *; congruence. }
  assert (ps : Forall (fun y => exists r, wit Γ y r /\ oele (celt Γ E r) cn) p).
  { eapply Forall_impl; [exact (mp2 E hE hpeta)|]. intros y (r & hr & hl).
    exists r. split; [exact hr|]. exact (ValueTreeMeasure.oele_trans _ _ _ hl len). }
  assert (hl : #|skipn md.(ind_npars) vs| = #|p|).
  { rewrite (Forall2_length hp2), <- (Forall2_length rp2), mapi_rec_length, length_skipn, (Forall2_length hvs).
    pose proof (All2_length fields) as lf. rewrite length_skipn in lf.
    unfold PCUICCumulativitySpec.record_projections in lf. rewrite mapi_length in lf. lia. }
  destruct (ValueTreeTotal.edge_side_telescope wfΣ hNorm hInj hComparison sn wit case_below blk_below case_lets
    (cctx c) pv (trans_local (List.rev cd.(cstr_args)@[u1])) (IjDecl (DCtor wc)) #|List.rev md.(ind_params)@[u1]|
    (if left then skipn md.(ind_npars) vs else p) (if left then p else skipn md.(ind_npars) vs) hI es kc
    (pos_eta Γ E _ _ left cc cn _ _ ecc hl (below_strict Γ E cc _ (Forall_skipn' _ md.(ind_npars) _ fb) ccS) ps))
    as (g' & hI' & hlt).
  refine (proj1 (IH _ _ _ _ _ hI' hlt (conj hc _))).
  destruct left.
  - exact (tele_ok_of (cctx c) Γ hc (List.rev cd.(cstr_args)@[u1]) md.(ind_params)@[u1] σ σ _ _ _ _ pv _ _ (IjDecl (DCtor wc)) _
      hsub hwf (sq F1) (sq F2) hvals (Forall2_skipn _ _ _ _ _ md.(ind_npars) hvs) hp2 injf).
  - exact (tele_ok_of (cctx c) Γ hc (List.rev cd.(cstr_args)@[u1]) md.(ind_params)@[u1] σ σ _ _ _ _ pv _ _ (IjDecl (DCtor wc)) _
      hsub hwf (sq F2) (sq F1) hvals hp2 (Forall2_skipn _ _ _ _ _ md.(ind_npars) hvs) injf).
Qed.

(** [Deqwhnf] and [Drigid] with their record-η obligation discharged. *)
Lemma row_eqwhnf_ok m rec Γv w1 w2 hK1 hK2 g Γ E : qwit_spec -> IHat g -> InvT m (Deqwhnf rec Γv w1 w2 hK1 hK2) g Γ E ->
  Ext (Deqwhnf rec Γv w1 w2 hK1 hK2) Γ -> row_ok m (Deqwhnf rec Γv w1 w2 hK1 hK2) Γ.
Proof. intros QW IH. exact (row_eqwhnf m rec Γv w1 w2 hK1 hK2 g Γ E IH (veta_ok g m IH) QW). Qed.

Lemma row_rigid_ok m rec Γv w1 w2 hK1 hK2 g Γ E : IHat g -> InvT m (Drigid rec Γv w1 w2 hK1 hK2) g Γ E ->
  Ext (Drigid rec Γv w1 w2 hK1 hK2) Γ -> row_ok m (Drigid rec Γv w1 w2 hK1 hK2) Γ.
Proof. intros IH. exact (row_rigid m rec Γv w1 w2 hK1 hK2 g Γ E IH (veta_ok g m IH)). Qed.

(** ** Injections under fresh fields ([ValueDriverSoundD.inject_inst] / [vfield_types_ok], on witnesses) *)

Lemma vfresh_env_g_nth (f : nat -> tvalue) d o i : i < o -> nth_error (vfresh_env_g f d o) i = Some (f (d + (o - 1 - i))).
Proof.
  intro lt. unfold vfresh_env_g.
  rewrite (nth_error_rev (List.rev _)) by (rewrite List.length_rev, length_map, length_seq; lia).
  rewrite List.rev_involutive, List.length_rev, length_map, length_seq, nth_error_map,
    (ValueTreeLazy.NL.V.SD.nth_error_seq_lt 0 o (o - S i)) by lia.
  cbn. do 2 f_equal. lia.
Qed.

(** An injection of a term over the parameters [Δ0] and fields [R], at witnessed parameters and the fresh
    levels of the instantiated fields. *)
Lemma inject_inst_t {Γ pars pparams Δ0 R t T} :
  vctx_ok declarations Q Γ -> Forall2 (fun v a => wit Γ v a) pars pparams ->
  assumption_context Δ0 -> assumption_context R -> wf_local Σ (Δ0 ,,, R) ->
  ctx_inst (typing Σ) Γ pparams (List.rev Δ0) ->
  wf_local Σ (Γ ,,, subst_context (List.rev pparams) 0 R) ->
  typing Σ (Δ0 ,,, R) t T ->
  CD (pinject_t P (#|Γ| + #|R|) (vfresh_env_g (pfresh P) #|Γ| #|R| ++ List.rev pars) (trans t)) /\
  forall v, tres (pinject_t P (#|Γ| + #|R|) (vfresh_env_g (pfresh P) #|Γ| #|R| ++ List.rev pars) (trans t)) (Some v) ->
    wit (Γ ,,, subst_context (List.rev pparams) 0 R) v (subst (List.rev pparams) #|R| t).
Proof.
  intros cok held a0 aR wΞ inst wΓ' ty.
  set (R' := subst_context (List.rev pparams) 0 R) in *.
  pose proof (wΓ := fst (All_local_env_app_inv wΓ')).
  assert (aR' : assumption_context R') by exact (PCUICCaseInstantiation.assumption_context_subst_ctx (List.rev pparams) 0 R aR).
  assert (lenR : #|R'| = #|R|) by (unfold R'; now rewrite subst_context_length).
  pose proof (lenp := PCUICTyping.ctx_inst_length inst).
  rewrite context_assumptions_rev, (PCUICSigmaCalculus.context_assumptions_context a0) in lenp.
  pose proof (walk := ValueTreeLazy.NL.V.SD.inst_self_walk wfΣ a0 aR wΞ wΓ inst wΓ').
  pose proof (wΓ'Ξ := weaken_wf_local (wfΣ := wfΣ) (Γ ,,, R') wΓ' wΞ).
  pose proof (sl := ValueTreeLazy.NL.V.SD.ctx_inst_subslet_assum wfΣ wΓ'Ξ (ValueTreeLazy.NL.V.SD.assumption_context_app_ctx _ _ a0 aR) walk).
  rewrite rev_app_distr in sl. change (subst_context (List.rev pparams) 0 R) with R' in sl.
  rewrite (ValueTreeLazy.NL.V.SD.rev_to_extended_list_assum _ aR'), lenR in sl.
  pose proof (asR' := ValueTreeLazy.NL.V.SD.assumptions_of_assumption_context _ aR').
  assert (cok' : vctx_ok declarations Q (Γ ,,, R')) by exact (vctx_ok_assum Γ R' cok asR').
  assert (envh : env_wit wit (Γ ,,, R')
    (vfresh_env_g (pfresh P) #|Γ| #|R| ++ List.rev pars) (map tRel (seq 0 #|R|) ++ List.rev (map (lift0 #|R|) pparams))).
  { apply Forall2_app.
    - apply Forall2_of_nth'; [unfold vfresh_env_g; now rewrite List.length_rev, !length_map, !length_seq|].
      intros k x y hx hy.
      assert (lt : k < #|R|) by (apply nth_error_Some_length in hy; now rewrite length_map, length_seq in hy).
      rewrite vfresh_env_g_nth in hx by exact lt. injection hx as <-.
      rewrite nth_error_map, (ValueTreeLazy.NL.V.SD.nth_error_seq_lt 0 #|R| k lt) in hy. injection hy as <-.
      pose proof (h := H_fresh Γ R' (#|R| - 1 - k) cok asR' wΓ' ltac:(lia)).
      rewrite lenR in h. replace (#|R| - 1 - (#|R| - 1 - k))%nat with k in h by lia.
      exact h.
    - rewrite <- map_rev. apply Forall2_map_right. apply Forall2_rev.
      eapply Forall2_impl; [exact held|]. intros x y h.
      rewrite <- lenR. exact (H_wit_lift Γ R' x y h asR' wΓ'). }
  pose proof (ty' := weaken_ctx (wfΣ := wfΣ) (Γ ,,, R') wΓ' ty).
  replace (#|Γ| + #|R|)%nat with #|Γ ,,, R'| by (rewrite app_context_length; lia).
  destruct (H_inject (Γ ,,, R') _ _ (Δ0 ,,, R) t T cok' envh sl ty') as [D Rr].
  rewrite (ValueTreeLazy.NL.V.SD.subst_params_vars pparams #|R| t) in Rr; [split; [exact D|exact Rr]|].
  pose proof (cl := subject_closed (wfΣ := wfΣ) ty). rewrite app_context_length in cl.
  rewrite lenp. exact cl.
Qed.

(** [crel_push] at a witness of a type convertible to the pushed one. *)
Lemma crel_push_conv Γv Γ na s A vA T0 : crel Γv Γ -> wit Γ vA T0 -> cumulSpec0 typing Σ Γ Conv A T0 (tSort s) ->
  wf_local Σ (Γ ,, vass na s A) -> crel (vA :: Γv) (Γ ,, vass na s A).
Proof.
  intros (hl & hc & _ & hw) hA cA wfl.
  assert (Hlift : forall v r, wit Γ v r -> wit (Γ ,, vass na s A) v (lift0 1 r))
    by (intros v r h; exact (H_wit_lift Γ [vass na s A] v r h (assumptions_vass na s A) wfl)).
  split; [cbn; lia|]. split; [exact (ctx_ok_push Q Γ na s A hc)|]. split; [constructor; exact wfl|].
  intros [|i] v decl e1 e2; cbn in e1, e2.
  - injection e1 as <-. injection e2 as <-. cbn [decl_type vass].
    exists (lift0 1 T0), s. split; [exact (Hlift _ _ hA)|]. constructor. exact (cumul_push wfl cA).
  - destruct (hw i v decl e1 e2) as (T & s' & hT & [c]).
    exists (lift0 1 T), s'. split; [exact (Hlift _ _ hT)|]. constructor.
    pose proof (cumul_push wfl c) as c'. rewrite PCUICLiftSubst.simpl_lift in c' by lia. exact c'.
Qed.

(** [vfield_types_t] ([ValueDriverSoundD.vfield_types_ok], on witnesses): defined, and its types
    describe the instantiated fields. *)
Lemma vfield_types_cd {Γ Γv pars pparams Δ0} : crel Γv Γ -> Forall2 (fun v a => wit Γ v a) pars pparams ->
  assumption_context Δ0 -> ctx_inst (typing Σ) Γ pparams (List.rev Δ0) -> forall R,
  assumption_context R -> wf_local Σ (Δ0 ,,, R) ->
  wf_local Σ (Γ ,,, subst_context (List.rev pparams) 0 R) ->
  CD (vfield_types_t otree P #|Γv| pars (trans_local R)) /\
  forall tys, tres (vfield_types_t otree P #|Γv| pars (trans_local R)) (Some tys) ->
    crel (tys ++ Γv) (Γ ,,, subst_context (List.rev pparams) 0 R).
Proof.
  intros hc held a0 inst. pose proof hc as (len & cok & _).
  induction R as [|d R ih]; intros aR wΞ wΓ'.
  { cbn [trans_local map vfield_types_t]. split; [exact I|]. intros tys h. apply tres_ret_inv in h. injection h as <-.
    exact hc. }
  assert (aR' : assumption_context R) by now inversion aR.
  assert (hb : decl_body d = None) by now inversion aR.
  destruct d as [na bd A s0]. cbn in hb. subst bd.
  cbn [trans_local map vfield_types_t]. change (map trans_decl R) with (trans_local R).
  cbn [TemplateBasicAst.decl_type trans_decl BasicAst.decl_type].
  rewrite trans_local_length, len.
  change (subst_context (List.rev pparams) 0 (mkdecl na None A s0 :: R)) with
    (subst_context (List.rev pparams) 0 (R ,, vass na s0 A)) in wΓ' |- *.
  rewrite subst_context_snoc0 in wΓ'.
  pose proof (wΓ0 := fst (All_local_env_tip wΓ')).
  pose proof (hA := unlift_TypUniv (All_local_env_tip wΞ).2). cbn in hA.
  pose proof (hA' := unlift_TypUniv (All_local_env_tip wΓ').2). cbn in hA'.
  destruct (ih aR' (fst (All_local_env_tip wΞ)) wΓ0) as [Drest Rrest]. rewrite len in Drest, Rrest.
  destruct (inject_inst_t cok held a0 aR' (fst (All_local_env_tip wΞ)) inst wΓ0 hA) as [Dj Rj].
  split.
  { apply cd_bindO; [exact Dj|]. intros ty hty. apply cd_bindO; [exact Drest|]. intros rest hrest. exact I. }
  intros tys h. destruct (tres_bindO _ _ _ h) as (ty & hty & h2). destruct (tres_bindO _ _ _ h2) as (rest & hrest & h3).
  apply tres_ret_inv in h3. injection h3 as <-.
  destruct (wit_self (Rj ty hty)) as (rT & wT & rr).
  destruct (conv_rred hA' rr) as [cT].
  rewrite subst_context_snoc0. cbn [subst_decl map_decl vass decl_name decl_body decl_type decl_sort] in wΓ' |- *.
  exact (crel_push_conv _ _ _ _ _ ty rT (Rrest rest hrest) wT cT wΓ').
Qed.

(** [vpred_types_t] of a typed case ([ValueDriverSoundE.vcase_parts_sound]'s predicate types, on
    witnesses): defined, and its types describe the case's predicate context. *)
Lemma vpred_types_cd {Γ Γv ci p c0 brs0 B mdecl idecl rawmd rawid pars} :
  crel Γv Γ -> typing Σ Γ (tCase ci p c0 brs0) B -> declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  TemplateConversion.template_inductive declarations ci.(ci_ind) = Some (rawmd, rawid) ->
  vno_lets rawmd.(Ast.Env.ind_params) = true -> vno_lets rawid.(Ast.Env.ind_indices) = true ->
  Forall2 (fun v a => wit Γ v a) pars p.(pparams) ->
  CD (vpred_types_t otree P #|Γv| ci p.(puinst) rawmd rawid pars (map decl_name p.(pcontext))) /\
  forall ptys, tres (vpred_types_t otree P #|Γv| ci p.(puinst) rawmd rawid pars (map decl_name p.(pcontext))) (Some ptys) ->
    crel (ptys ++ Γv) (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p).
Proof.
  intros hc left declared lookup nlp nli hpars.
  pose proof HS as (_ & _ & translated).
  destruct (StagedAgree.agree_declared_inductive_sum wfΣ translated declared)
    as [[rmd [rid [[block body] lookup']]]|pending]; [|StagedAgree.agree_pending_contra pending].
  rewrite lookup' in lookup. injection lookup as <- <-.
  assert (hpa : assumption_context mdecl.(ind_params)).
  { apply ValueTreeLazy.NL.V.SD.vno_lets_trans.
    rewrite <- (TemplateConversionFoundations.TemplateConversionCase.template_translated_parameters _ _ _ block). exact nlp. }
  assert (hia : assumption_context idecl.(ind_indices)).
  { apply ValueTreeLazy.NL.V.SD.vno_lets_trans.
    rewrite <- (TemplateConversionFoundations.TemplateConversionCase.template_translated_indices _ _ _ _ _ _ body). exact nli. }
  destruct (PCUICConversionCongruence.case_node_data (sq wfΣ) declared (sq left)) as [[hret [hc0 [side hbr]]]].
  pose proof side as side0. destruct side0 as [_ wfpred cu _ cache _ _ ind_inst _ _ _ _].
  pose proof (pinst := TemplateConversionFoundations.TemplateConversionCase.template_case_parameters wfΣ declared side).
  assert (lpars : #|p.(pparams)| = #|mdecl.(ind_params)|).
  { pose proof (l := PCUICTyping.ctx_inst_length pinst).
    rewrite context_assumptions_rev, context_assumptions_subst_instance, (PCUICSigmaCalculus.context_assumptions_context hpa) in l.
    exact l. }
  unfold vpred_types_t. rewrite (Forall2_length hpars), lpars.
  pose proof (e := ValueTreeLazy.NL.V.SE.p_R_trans wfΣ declared cu hpa _ cache block body).
  unfold ValueTreeLazy.NL.V.SE.VD.vrels in e. unfold vrels. rewrite e.
  pose proof (predctx_eq := ValueTreeLazy.NL.V.SE.p_R_inst wfΣ declared hpa _ cache p eq_refl eq_refl lpars).
  rewrite <- predctx_eq.
  refine (vfield_types_cd hc hpars (ValueTreeLazy.NL.V.SE.p_Δ_assum hpa) pinst _
    (ValueTreeLazy.NL.V.SE.p_R_assum hpa hia _) (ValueTreeLazy.NL.V.SE.p_R_wf wfΣ declared cu hpa hia _ cache) _).
  rewrite predctx_eq. exact (typing_wf_local hret).
Qed.

(** The parameters and indices of two typed cases along the inductive's telescope ([vcase_parts_sound]'s
    first part, on witnesses): the [Dtelescope] child's precondition, and its accepted verdict relates the
    two argument lists. *)
Lemma case_tele {Γ Γv ci p p' c0 c0' brs0 brs0' B B' mdecl idecl pars inv pars' inv'} :
  crel Γv Γ -> typing Σ Γ (tCase ci p c0 brs0) B -> typing Σ Γ (tCase ci p' c0' brs0') B' ->
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  PCUICEquality.cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst) ->
  Forall2 (fun v a => wit Γ v a) pars p.(pparams) -> Forall2 (fun v a => wit Γ v a) inv p.(pindices) ->
  Forall2 (fun v a => wit Γ v a) pars' p'.(pparams) -> Forall2 (fun v a => wit Γ v a) inv' p'.(pindices) ->
  tele_ok Γ Γv [] (trans_local (List.rev (ind_telescope mdecl idecl p.(puinst))))
    (IjOf (trans_local (List.rev (ind_telescope mdecl idecl p.(puinst))))) 0 (pars ++ inv) (pars' ++ inv') /\
  (tele_post Γ Γv [] (trans_local (List.rev (ind_telescope mdecl idecl p.(puinst))))
    (IjOf (trans_local (List.rev (ind_telescope mdecl idecl p.(puinst))))) 0 (pars ++ inv) (pars' ++ inv') ->
   ∥ cumul_ctx_inst (PCUICCtxInst.typed_cumul (Σ := Σ)) Γ (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
       (List.rev (ind_telescope mdecl idecl p.(puinst))) ∥).
Proof.
  intros hc left right declared same hp hi hp' hi'.
  destruct (PCUICConversionCongruence.case_node_data (sq wfΣ) declared (sq left)) as [[hret [hc0 [side hbr]]]].
  destruct (PCUICConversionCongruence.case_node_data (sq wfΣ) declared (sq right)) as [[hret' [hc0' [side' hbr']]]].
  pose proof side as side0. destruct side0 as [_ wfpred cu _ cache _ _ ind_inst _ _ _ _].
  pose proof side' as side1. destruct side1 as [_ wfpred' cu' _ cache' _ _ ind_inst' _ _ _ _].
  pose proof (wfΓ := typing_wf_local left).
  assert (node_left : typing Σ Γ (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))
    (tSort (subst_instance p.(puinst) idecl.(ind_sort)))) by (eapply type_Ind; eassumption).
  assert (node_right : typing Σ Γ (tInd ci.(ci_ind) p'.(puinst) (p'.(pparams) ++ p'.(pindices)))
    (tSort (subst_instance p'.(puinst) idecl.(ind_sort)))) by (eapply type_Ind; eassumption).
  destruct (PCUICConversionBoundary.conv_boundary_ind_telescope (wfΣ := wfΣ) wfΓ declared cu) as [telescope_wf _].
  assert (wf_tel : ∥ wf_local Σ (Γ ,,, [] ,,, List.rev (List.rev (ind_telescope mdecl idecl p.(puinst)))) ∥)
    by (rewrite List.rev_involutive; exact (sq telescope_wf)).
  destruct (PCUICConversionCongruence.ind_right_arguments (sq wfΣ) eq_refl declared same (sq node_left) (sq node_right))
    as [right_arguments].
  pose proof (L := SB.cumul_ctx_inst_empty_unmove (sq (PCUICCtxInst.cumul_ctx_inst_refl_typed ind_inst))).
  pose proof (R := SB.cumul_ctx_inst_empty_unmove (sq (PCUICCtxInst.cumul_ctx_inst_refl_typed right_arguments))).
  split.
  - exact (tele_ok_of Γv Γ hc _ [] [] [] _ _ _ _ [] (pars ++ inv) (pars' ++ inv') _ 0
      PCUICConversionCongruence.conv_subslet2_empty wf_tel L R (Forall2_nil _) (Forall2_app hp hi) (Forall2_app hp' hi')
      (inj_good_of _)).
  - intros post.
    destruct (tele_post_conv Γv Γ hc _ [] [] [] _ _ _ _ [] (pars ++ inv) (pars' ++ inv') _ 0
      PCUICConversionCongruence.conv_subslet2_empty wf_tel L R (Forall2_nil _) (Forall2_app hp hi) (Forall2_app hp' hi')
      (inj_good_of _) post) as [r].
    rewrite PCUICCtxInst.subst_telescope_empty in r. exact (sq r).
Qed.

(** The return clauses of two typed cases at the fresh levels of the left predicate context
    ([vcase_parts_sound]'s second part, on witnesses): both applications are defined, their answers
    witness reducts of the two return clauses (the right one read at the left context, its reduct taken
    in its own context, for the measure), and convertible answers give convertible return clauses. *)
Lemma case_returns {Γ Γv ci p p' c0 c0' brs0 brs0' B B' mdecl idecl ptys pred pred'} :
  crel Γv Γ -> typing Σ Γ (tCase ci p c0 brs0) B -> typing Σ Γ (tCase ci p' c0' brs0') B' ->
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  assumption_context mdecl.(ind_params) -> assumption_context idecl.(ind_indices) ->
  PCUICEquality.cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst) ->
  ∥ cumul_ctx_inst (PCUICCtxInst.typed_cumul (Σ := Σ)) Γ (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
       (List.rev (ind_telescope mdecl idecl p.(puinst))) ∥ ->
  clos_wit (Σ := Σ) Q wit Γ (case_predicate_context ci.(ci_ind) mdecl idecl p) pred p.(preturn) ->
  clos_wit (Σ := Σ) Q wit Γ (case_predicate_context ci.(ci_ind) mdecl idecl p') pred' p'.(preturn) ->
  crel (ptys ++ Γv) (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) ->
  Dom (Capply P pred (map (fun j => pfresh P (#|Γv| + j)) (seq 0 #|ptys|))) /\
  Dom (Capply P pred' (map (fun j => pfresh P (#|Γv| + j)) (seq 0 #|ptys|))) /\
  forall r1 r2, G (Capply P pred (map (fun j => pfresh P (#|Γv| + j)) (seq 0 #|ptys|))) (Some r1) ->
    G (Capply P pred' (map (fun j => pfresh P (#|Γv| + j)) (seq 0 #|ptys|))) (Some r2) ->
    exists u1 u2, wit (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) r1 u1 /\
      rredc (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) p.(preturn) u1 /\
      wit (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) r2 u2 /\
      rredc (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p') p'.(preturn) u2 /\
      (exists T, ∥ typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) u1 T ∥) /\
      (forall T, ∥ cumulSpec0 typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) Conv u1 u2 T ∥ ->
        ∥ cumulSpec0 typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) Conv p.(preturn) p'.(preturn)
            (tSort p.(psort)) ∥).
Proof.
  intros hc left right declared hpa hia same args [_ cw1] [_ cw2] hcp.
  destruct (PCUICConversionCongruence.case_node_data (sq wfΣ) declared (sq left)) as [[hret [hc0 [side hbr]]]].
  destruct (PCUICConversionCongruence.case_node_data (sq wfΣ) declared (sq right)) as [[hret' [hc0' [side' hbr']]]].
  pose proof side as side0. destruct side0 as [_ wfpred cu _ cache _ _ ind_inst _ _ _ _].
  pose proof side' as side1. destruct side1 as [_ wfpred' cu' _ cache' _ _ ind_inst' _ _ _ _].
  set (pc := case_predicate_context ci.(ci_ind) mdecl idecl p) in *.
  set (pc' := case_predicate_context ci.(ci_ind) mdecl idecl p') in *.
  pose proof (wfp := typing_wf_local hret). pose proof (wfp' := typing_wf_local hret').
  pose proof (asp := ValueTreeLazy.NL.V.SD.assumptions_of_assumption_context _
    (ValueTreeLazy.NL.V.SD.assumption_predicate_context ci.(ci_ind) mdecl idecl p hpa hia)).
  pose proof (asp' := ValueTreeLazy.NL.V.SD.assumptions_of_assumption_context _
    (ValueTreeLazy.NL.V.SD.assumption_predicate_context ci.(ci_ind) mdecl idecl p' hpa hia)).
  pose proof hc as (len & _).
  pose proof hcp as (lenp & cokp & _).
  assert (lpc : #|pc| = #|pc'|).
  { unfold pc, pc'. rewrite (case_predicate_context_length (ci := ci) wfpred), (case_predicate_context_length (ci := ci) wfpred').
    rewrite (All2_length cache), (All2_length cache'). reflexivity. }
  assert (ex : map (fun j => pfresh P (#|Γv| + j)) (seq 0 #|ptys|) = vfresh_args Q #|Γ| pc).
  { unfold vfresh_args. rewrite len. f_equal. f_equal. rewrite !length_app, app_context_length in lenp. lia. }
  assert (ex' : vfresh_args Q #|Γ| pc = vfresh_args Q #|Γ| pc') by (unfold vfresh_args; rewrite lpc; reflexivity).
  destruct (cw1 asp wfp (ex_intro _ _ (sq hret))) as [D1 R1].
  destruct (cw2 asp' wfp' (ex_intro _ _ (sq hret'))) as [D2 R2].
  rewrite ex. split; [exact D1|]. split; [rewrite ex'; exact D2|].
  intros r1 r2 g1 g2. rewrite ex' in g2.
  destruct (R1 r1 g1) as (u1 & w1 & rr1). destruct (R2 r2 g2) as (u2 & w2 & rr2).
  destruct (PCUICConversionCongruence.case_predicate_ctx_conv (sq wfΣ) same declared (sq left) (sq right) args) as [ccp].
  assert (w2' : wit (Γ ,,, pc) r2 u2).
  { refine (wit_conv_ctx ccp wfp cokp _ w2). rewrite !app_context_length. change (#|pc| + #|Γ| = #|pc'| + #|Γ|). rewrite lpc. reflexivity. }
  exists u1, u2. split; [exact w1|]. split; [exact rr1|]. split; [exact w2'|]. split; [exact rr2|].
  destruct (typed_rred hret rr1) as [tu1].
  split; [exists (tSort p.(psort)); exact (sq tu1)|].
  intros T [c12].
  destruct (conv_rred hret rr1) as [c1].
  destruct (conv_rred hret' rr2) as [c2].
  pose proof (c2' := PCUICContextConversionTyp.context_conversion_cumulSpec0 (wfΣ := wfΣ) ccp wfp c2).
  pose proof (c12' := conv_retarget c12 tu1).
  pose proof (tu2 := (cumul_typing wfΣ _ Conv _ _ _ c12').2).
  pose proof (c1u2 := ValueTreeLazy.NL.V.D.value_trans_chain wfΣ c1 c12').
  pose proof (c2'' := conv_retarget (cumul_Sym _ _ _ Conv _ _ _ c2') tu2).
  exact (sq (ValueTreeLazy.NL.V.D.value_trans_chain wfΣ c1u2 c2'')).
Qed.

(** The [Dtelescope] child of a neutral node pair (at the empty prefix). *)
(** ** The case chain ([vcase_step_t]'s parts on witnesses, urp-u7f3r) *)

Lemma vinductive_template Γ ind : vctx_ok declarations Q Γ ->
  vinductive_g (ot_lookup otree P) ind = TemplateConversion.template_inductive declarations ind.
Proof.
  intros hc. change (ot_lookup otree P) with (VGDecl.vlookup Q).
  unfold vinductive_g, TemplateConversion.template_inductive.
  rewrite (VGDecl.vlookup_eq (declarations := declarations) Q Γ _ hc).
  destruct (TemplateConversion.template_lookup declarations _) as [[]|]; reflexivity.
Qed.

(** A node inside a side's view frames: its immediate subterms are strictly below the side. *)
Lemma node_below Γ E c r x K t : ValueTreeCore.eassum E Γ -> Red1aOrdK.ctyped (Σ := Σ) (Γ, r) ->
  rredc Γ r t -> oele (celt Γ E r) c ->
  xframes_of (Σ := Σ) (declarations := declarations) Q wit Γ x K t -> ValueTreeCore.core Σ E x = Some x ->
  forall Γ' E' a, Red1aOrd.isub Σ (Γ', a) (Γ, x) -> Esub (#|Γ'| - #|Γ|) E E' -> oelt (celt Γ' E' a) c.
Proof.
  intros hE ht hr hc hK hcore Γ' E' a hs hE'. apply (below_side hE ht hr hc).
  exact (frames_sub_oelt hs hcore hK (ctyped_rred ht hr) hE').
Qed.

(** The parameters and indices of a case node below [c]. *)
Lemma case_args_below Γ E c ci p y brs pars inv :
  (forall Γ' E' a, Red1aOrd.isub Σ (Γ', a) (Γ, tCase ci p y brs) -> Esub (#|Γ'| - #|Γ|) E E' -> oelt (celt Γ' E' a) c) ->
  Forall2 (fun v a => wit Γ v a) pars p.(pparams) -> Forall2 (fun v a => wit Γ v a) inv p.(pindices) ->
  Forall (ValueTreeTotal.arg_below (Σ := Σ) wit Γ E c) (pars ++ inv).
Proof.
  intros Bsub hpars hinv. apply (proj2 (List.Forall_app _ _ _)). split.
  - apply Forall_forall. intros v hv.
    destruct (f2_map_in _ (fun a => a) pars p.(pparams) ltac:(rewrite map_id; exact hpars) v hv) as (a & ha & hva).
    exists a. split; [exact hva|right].
    destruct (In_nth_error _ _ ha) as [i hi]. exact (Bsub Γ E a (Red1aOrd.is_case_par Σ Γ ci p y brs i a hi) (Esub_same Γ E)).
  - apply Forall_forall. intros v hv.
    destruct (f2_map_in _ (fun a => a) inv p.(pindices) ltac:(rewrite map_id; exact hinv) v hv) as (a & ha & hva).
    exists a. split; [exact hva|right].
    destruct (In_nth_error _ _ ha) as [i hi]. exact (Bsub Γ E a (Red1aOrd.is_case_ind Σ Γ ci p y brs i a hi) (Esub_same Γ E)).
Qed.

(** The predicate at the indices and the scrutinee ([ValueDriverSoundD.guard_left] on witnesses). *)
Lemma case_guard_cd {Γ ci p c0 brs B mdecl idecl pars inv pred brs' cv} :
  typing Σ Γ (tCase ci p c0 brs) B -> declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  rcase_of (Σ := Σ) (declarations := declarations) Q wit Γ ci p brs mdecl idecl pars inv pred brs' -> wit Γ cv c0 ->
  assumption_context (case_predicate_context ci.(ci_ind) mdecl idecl p) ->
  Dom (Capply P pred (inv ++ [cv])) /\
  forall vl, G (Capply P pred (inv ++ [cv])) (Some vl) -> exists ul, wit Γ vl ul /\
    ∥ cumulSpec0 typing Σ Γ Conv (case_type (case_predicate_context ci.(ci_ind) mdecl idecl p) p p.(pindices) c0)
        ul (tSort p.(psort)) ∥.
Proof.
  intros ht hd (hpars & hinv & hclos & _) hc0 a.
  destruct (ValueTreeLazy.NL.V.SD.case_parts_at wfΣ oracle ht hd) as [hp [hc [hs hb]]].
  destruct (ValueTreeLazy.NL.V.SD.case_pred_subslet wfΣ oracle ht hd a) as [sl cs].
  pose proof (beta := PCUICAnnotatedBeta.case_type_beta (wfΣ := wfΣ) hd hp hs hc cs).
  pose proof (ty := (cumul_typing wfΣ _ Conv _ _ _ beta).2).
  destruct (clos_wit_app (Σ := Σ) Q wit hclos (inv ++ [cv]) (p.(pindices) ++ [c0]) (Forall2_app hinv (Forall2_cons _ _ hc0 (Forall2_nil _)))
    sl (ex_intro _ _ (sq ty))) as [D R].
  split; [exact D|]. intros vl hvl. destruct (R vl hvl) as (ul & hul & rr).
  destruct (conv_rred ty rr) as [cu].
  exists ul. split; [exact hul|]. exact (sq (ValueTreeLazy.NL.V.D.value_trans_chain wfΣ beta cu)).
Qed.

Lemma neutral_tele_cd m Γv w1 w2 hK1 hK2 g Γ E tel args1 args2 vs1 vs2 inj :
  IHat g -> InvT m (Dneutral Γv w1 w2 hK1 hK2) g Γ E -> crel Γv Γ ->
  ∥ wf_local Σ (Γ ,,, [] ,,, List.rev tel) ∥ ->
  PCUICCumulativitySpec.ctx_inst (typing Σ) Γ args1 tel -> PCUICCumulativitySpec.ctx_inst (typing Σ) Γ args2 tel ->
  Forall2 (fun v t => wit Γ v t) vs1 args1 -> Forall2 (fun v t => wit Γ v t) vs2 args2 ->
  Forall (ValueTreeTotal.arg_below (Σ := Σ) wit Γ E g.(ValueTreeMeasure.g_c1)) vs1 ->
  Forall (ValueTreeTotal.arg_below (Σ := Σ) wit Γ E g.(ValueTreeMeasure.g_c2)) vs2 ->
  inj_good inj (trans_local tel) 0 ->
  CD (callR U oracle m P (Dtelescope Γv [] (trans_local tel) inj 0 vs1 vs2)).
Proof.
  intros IH hI hc wf l1 l2 f1 f2 b1 b2 hinj. apply cd_callR.
  assert (len : #|vs1| = #|vs2|).
  { rewrite (Forall2_length f1), (Forall2_length f2), (PCUICTyping.ctx_inst_length l1), (PCUICTyping.ctx_inst_length l2).
    reflexivity. }
  refine (proj1 (child (E' := E) IH (ValueTreeTotal.edge_side_telescope wfΣ hNorm hInj hComparison sn wit case_below blk_below case_lets
    Γv [] (trans_local tel) inj 0 vs1 vs2 hI eq_refl ltac:(cbn; lia)
    (ValueTreeTotal.pos_args_Forall2 wit _ _ _ _ _ _ len b1 b2)) (conj hc _))).
  exact (tele_ok_of Γv Γ hc tel [] [] [] args1 args2 args1 args2 [] vs1 vs2 inj 0
    PCUICConversionCongruence.conv_subslet2_empty wf
    (SB.cumul_ctx_inst_empty_unmove (sq (PCUICCtxInst.cumul_ctx_inst_refl_typed l1)))
    (SB.cumul_ctx_inst_empty_unmove (sq (PCUICCtxInst.cumul_ctx_inst_refl_typed l2)))
    (Forall2_nil _) f1 f2 hinj).
Qed.

(** ** [Dframes]' projection frames ([ValueDriverSoundC.lv_frames_step]'s projection part, on witnesses) *)

Lemma vnorm_proj_inv (K : list (vframe tvalue)) p K1 : vnorm K = FProj p :: K1 ->
  firstn 1 K = [FProj p] /\ vnorm (skipn 1 K) = K1.
Proof.
  destruct K as [|[xs| | |] K]; cbn [vnorm]; try discriminate.
  - destruct (vnorm K) as [|[ys| | |] K']; discriminate.
  - intros [= <- <-]. split; reflexivity.
Qed.

Lemma xframes_proj_inv {Γ x p K t} : xframes_of (Σ := Σ) (declarations := declarations) Q wit Γ x (FProj p :: K) t ->
  exists u pars s, xframes_of (Σ := Σ) (declarations := declarations) Q wit Γ (tProj p u pars s x) K t.
Proof. intros h. inversion h; subst. eauto. Qed.

Lemma vapp_run_fapp (K : list (vframe tvalue)) : Forall fapp (fst (vapp_run K)).
Proof.
  induction K as [|[xs| | |] K ih]; cbn; try constructor.
  destruct (vapp_run K) as [a b]. cbn in ih |- *. constructor; [exact I|exact ih].
Qed.

Lemma vnorm_app_args (K : list (vframe tvalue)) xs K1 : vnorm K = FApp xs :: K1 ->
  xs = concat (map fargs (fst (vapp_run K))).
Proof.
  induction K as [|G K ih] in xs, K1 |- *; [discriminate|].
  destruct G as [ys| | |]; cbn [vnorm vapp_run]; try discriminate.
  destruct (vapp_run K) as [a b] eqn:run. cbn [fst].
  destruct (vnorm K) as [|[zs| | |] K'] eqn:nk; intros [= <- _].
  all: try solve [rewrite (vapp_run_not_headed K) in run;
    [injection run as <- <-; cbn; rewrite app_nil_r; reflexivity
    |intro h; pose proof (h' := vnorm_fapp_headed K h); rewrite nk in h'; exact h']].
  cbn [map concat fargs]. f_equal. specialize (ih zs K' eq_refl). cbn [fst] in ih. exact ih.
Qed.

Local Abbreviation hconv := (TemplateConversionSimulations.TemplateConversionSpine.template_heterogeneous_conversion Σ).

Lemma conv_hetero {Γ x y F} : cumulSpec0 typing Σ Γ Conv x y F -> hconv Γ x y.
Proof. intros c A B tA _. exact (sq (conv_retarget c tA)). Qed.

Lemma wit_hetero {Γ v a b} : wit Γ v a -> wit Γ v b -> hconv Γ a b.
Proof. intros h1 h2 A B tA _. exact (wit_conv h1 h2 tA). Qed.

Lemma wit_hetero_args {Γ} : forall xs zs args, Forall2 (fun v a => wit Γ v a) xs (map aa_arg zs) ->
  Forall2 (fun v a => wit Γ v a) xs (map aa_arg args) ->
  All2 (fun a b => hconv Γ a.(aa_arg) b.(aa_arg)) zs args.
Proof.
  induction xs as [|x xs ih]; intros zs args h1 h2.
  - destruct zs; [|exfalso; inversion h1]. destruct args; [|exfalso; inversion h2]. constructor.
  - destruct zs as [|z zs]; [exfalso; inversion h1|]. destruct args as [|a args]; [exfalso; inversion h2|].
    assert (hz : wit Γ x z.(aa_arg) /\ Forall2 (fun v a => wit Γ v a) xs (map aa_arg zs)) by (inversion h1; auto).
    assert (ha : wit Γ x a.(aa_arg) /\ Forall2 (fun v a => wit Γ v a) xs (map aa_arg args)) by (inversion h2; auto).
    constructor; [exact (wit_hetero (proj1 hz) (proj1 ha))|exact (ih _ _ (proj2 hz) (proj2 ha))].
Qed.

Lemma frames_proj_cd m Γv w Kw Kr ty cur p q K1 K2 pl g Γ E : IHat g ->
  InvT m (Dframes Γv w Kw Kr ty cur (FProj p :: K1) (FProj q :: K2) pl) g Γ E ->
  Ext (Dframes Γv w Kw Kr ty cur (FProj p :: K1) (FProj q :: K2) pl) Γ ->
  CD (drbody otree U oracle m P (Dframes Γv w Kw Kr ty cur (FProj p :: K1) (FProj q :: K2) pl)).
Proof.
  intros IH hI hX.
  pose proof hX as [hc (x1 & x2 & F & c & t & u & FP & WK & WL)]. change (crel Γv Γ) in hc.
  pose proof (ValueTreeTotal.it_body _ _ _ _ _ _ _ _ _ _ _ _ _ _ hI) as (_ & _ & fk1 & fk2 & rty & wty).
  pose proof (wit_rctx wty) as hcw.
  cbn [drbody]. destruct (eqb p q) eqn:pq; [|exact I]. apply ReflectEq.eqb_eq in pq. subst q.
  destruct FP as (hF & [x1F] & [agreed] & hcur & [x1c] & fo1 & fo2 & (T & [tT]) & (U' & [uU])).
  pose proof (child (E' := E) IH (ValueTreeTotal.edge_wrapper_reduce wfΣ hNorm hInj hComparison sn wit wit_typed case_below blk_below case_lets Γv ty rty hI eq_refl wty)
    (conj hc I)) as [D0 P0].
  apply cd_bindO; [apply cd_callR; exact D0|]. intros [ty' [h K]] hty'. cbv beta iota.
  pose proof (P0 _ (tres_callR m (Dreduce Γv true ty) _ hty') ty' (h, K) eq_refl) as [RD thv].
  pose proof RD as [[vty [oty xty]] RD'].
  destruct (RD' F hF) as (F' & wF' & rF').
  destruct h as [| | | i ui | | | | | |]; try exact I.
  destruct (proj2 (H_view Γ vty ty' F' xty oty wF') _ thv) as (F0 & rF0 & vo & _). cbn [fst snd] in vo.
  destruct (rview_ind_inv vo) as (argsH & vs & K0 & -> & hvs & foH).
  destruct (vsplit_args (vnorm (VGViewHolds.vapp_frame vs K0))) as [args0|] eqn:sp; [|exact I].
  destruct (wit_rtyped wF') as [(BF & tF')]. destruct (typed_rred tF' rF0) as [tF0].
  destruct (xsplit_node foH (fun zs T h => ltac:(eapply SB.ind_spine_nil; eauto using wfΣ, hInj)) tF0 sp) as [-> ->].
  destruct (vdecl_ind_g (ot_decl_of otree P) ty' i) as [[md id]|] eqn:ed; [|exact I].
  destruct (H_dp Γ ty' F' (HInd i ui, VGViewHolds.vapp_frame vs K0) wF' thv i ui eq_refl md id ed) as [tind dj].
  destruct (nth_error id.(Ast.Env.ind_projs) p.(proj_arg)) as [pdT|] eqn:tproj; [|exact I].
  pose proof (dj' := dj _ _ tproj).
  (* the type, a saturated inductive *)
  destruct (PCUICAnnotatedTypingBoundary.annotated_typing_boundary (wfΣ := wfΣ) x1F) as [sF sortedF].
  pose proof (rFH := rredk_trans rF' (rredc_rredk rF0)).
  destruct (ValueTreeTotal.rred_kn_cumul wfΣ hInj sortedF rFH) as [[FH] [sortedH]].
  (* the projection on the left *)
  destruct (xframes_proj_inv fo1) as (u1 & pars1 & s1 & fo1').
  destruct (xframes_proj_inv fo2) as (u2 & pars2 & s2 & fo2').
  destruct (xframes_typed fo1' tT) as (X1 & [tt1]). destruct (xframes_typed fo2' uU) as (X2 & [tt2]).
  destruct (PCUICAlphaAdmissible.inversion_tProj (wfΣ := wfΣ) tt1) as [md1 [id1 [cd1 [pd1 [declared [_ [x1I _]]]]]]].
  assert (x1H : typing Σ Γ x1 (tInd i ui argsH)) by (eapply type_Cumul; [exact x1F|exact sortedH|exact FH]).
  destruct (PCUICAnnotatedTypingBoundary.annotated_typing_boundary (wfΣ := wfΣ) x1I) as [sI sortedI].
  pose proof (same_ind := PCUICNormalInjectivity.property1_ind_same hInj Γ _ _ _ _ _ _ _ _ _ sortedI sortedH
    (PCUICComputationalNormalSound.ComputationalSoundness.chain_comparison_at_sort wfΣ
      (PCUICAnnotatedTypingUnique.typing_unique wfΣ Γ x1 _ _ x1I x1H) sortedI)).
  subst i.
  destruct (TemplateConversionSimulations.TemplateConversionProjection.template_projection_retyping wfΣ hInj tt1 declared x1H) as [count _].
  pose proof (walkH := TemplateAnnotationSearch.typed_inductive_arguments wfΣ (proj1 (proj1 declared)) sortedH).
  rewrite (TemplateProjectionCompleteness.projection_parameter_telescope wfΣ declared ui) in walkH.
  (* the projection's type at the current value *)
  pose proof (cF := (cumul_typing wfΣ _ Conv _ _ _ x1c).2).
  assert (cH : typing Σ Γ c (tInd p.(proj_ind) ui argsH)) by (eapply type_Cumul; [exact cF|exact sortedH|exact FH]).
  pose proof (pj := PCUICAnnotatedProjection.declared_projection_typing (wfΣ := wfΣ) declared cH count walkH).
  pose proof HS as (_ & _ & translated).
  destruct (StagedAgree.agree_constructor_inductive wfΣ translated (proj1 declared))
    as [rmd [rid [[block body] lookup]]].
  cbn [fst] in lookup. rewrite (proj1 hcw), lookup in tind. injection tind as <- <-.
  rewrite (TemplateConversionSimulations.TemplateConversionProjection.template_translated_projections _ _ _ _ _ _ body), nth_error_map,
    (proj1 (proj2 declared)) in tproj.
  cbn [option_map] in tproj. injection tproj as <-.
  cbn [trans_projection_body Ast.Env.proj_type] in dj'.
  rewrite <- (proj2 (proj2 declared)), <- count, <- (Forall2_length hvs), firstn_all.
  destruct (ValueTreeLazy.NL.V.C.proj_type_typed_holds wfΣ Γ p md1 id1 cd1 pd1 ui argsH c declared cH count walkH)
    as [Ξ [TΞ [subΞ [tyΞ assΞ]]]].
  assert (ewP : env_wit wit Γ (cur :: List.rev vs) (c :: List.rev argsH)).
  { constructor; [exact hcur|].
    apply Forall2_rev. eapply Forall2_impl; [exact hvs|]. intros v a hv. exact hv. }
  destruct (H_dinject Γ (DProjTy ty' p.(proj_arg)) 0 _ _ Ξ _ TΞ
    (fun d env' => eq_trans (dj' d env') (f_equal (VGInject.vinject Q d env')
       (eq_sym (TemplateConversionFoundations.TemplateConversionTranslation.trans_subst_instance _ _))))
    hcw ewP subΞ tyΞ) as [DP RP].
  rewrite (proj1 hc).
  apply cd_bindO; [exact DP|]. intros pty hpty.
  destruct (wit_self (RP pty hpty)) as (Fp & wFp & rFp).
  (* the current value after the projection: [tProj p (tRel 0)] under the record binder *)
  pose (self := {| binder_name := nAnon; binder_relevance := relevance_of_sort sF |}).
  assert (judge : lift_typing typing Σ Γ (j_vass_s self (tInd p.(proj_ind) ui argsH) sF)).
  { split; [exact tt|]. exists sF. split; [exact sortedH|]. now split. }
  pose proof (wfΓ' := localenv_cons_abs (typing_wf_local sortedH) judge).
  pose proof (lifted := weakening Σ Γ [vass self sF (tInd p.(proj_ind) ui argsH)] _ _ wfΣ wfΓ' pj).
  cbn [lift] in lifted.
  destruct (PCUICAlphaAdmissible.inversion_tProj (wfΣ := wfΣ) lifted) as [md2 [id2 [cd2 [pd2 [declared2 [_ [_ [count2 [walk2 _]]]]]]]]].
  destruct (PCUICAnnotatedProjection.annotated_projection_unique (wfΣ := wfΣ) declared declared2) as [<- [<- [<- <-]]].
  assert (rel0 : typing Σ (Γ ,, vass self sF (tInd p.(proj_ind) ui argsH)) (tRel 0)
    (tInd p.(proj_ind) ui (map (lift 1 0) argsH))) by exact (type_Rel Σ _ 0 _ wfΓ' eq_refl).
  pose proof (pj0 := PCUICAnnotatedProjection.declared_projection_typing (wfΣ := wfΣ) declared rel0 count2 walk2).
  assert (cur_term : subst0 [c] (tProj p ui (map (lift 1 0) argsH) (subst_instance_sort ui (proj_sort pd1)) (tRel 0))
    = tProj p ui argsH (subst_instance_sort ui (proj_sort pd1)) c).
  { cbn. rewrite Nat.sub_0_r. cbn [nth_error]. rewrite lift0_id, map_map. f_equal. rewrite <- (map_id argsH) at 2. apply map_ext. intro a.
    now apply simpl_subst_k. }
  assert (ewC : env_wit wit Γ [cur] [c])
    by (constructor; [exact hcur|constructor]).
  destruct (H_inject Γ [cur] [c] [vass self sF (tInd p.(proj_ind) ui argsH)] _ _ hcw ewC (subslet_ass_tip cH) pj0) as [DC RC].
  change (Ast.tProj p (Ast.tRel 0)) with
    (trans (tProj p ui (map (lift 1 0) argsH) (subst_instance_sort ui (proj_sort pd1)) (tRel 0))).
  apply cd_bindO; [exact DC|]. intros cur' hcur'.
  destruct (wit_self (RC cur' hcur')) as (c' & wc' & rc'). rewrite cur_term in rc'.
  (* the new partial spines: the left and right projections *)
  destruct (TemplateConversionSimulations.TemplateConversionSyntactic.template_projection_heterogeneous_conversion wfΣ hInj
    (fun X Y atX atY => sq (conv_retarget (cumul_Sym _ _ _ Conv _ _ _ x1c) atX)) _ _ pj tt1) as [pjx1].
  pose proof (x1nT := (cumul_typing wfΣ _ Conv _ _ _ pjx1).2).
  destruct (PCUICAnnotatedTypingBoundary.annotated_typing_boundary (wfΣ := wfΣ) pj) as [sP sortedP].
  destruct (typing_rred_ty x1nT sortedP rFp) as [x1Fp].
  destruct (TemplateConversionSimulations.TemplateConversionSyntactic.template_projection_heterogeneous_conversion wfΣ hInj
    (fun X Y atX atY => sq (conv_retarget agreed atX)) _ _ x1Fp tt2) as [x1x2n].
  destruct (conv_rred pj rc') as [pc'].
  pose proof (x1c' := ValueTreeLazy.NL.V.D.value_trans_chain wfΣ (cumul_Sym _ _ _ Conv _ _ _ pjx1) pc').
  destruct (vnorm_proj_inv Kr p K1 (proj1 (proj2 (proj2 WK)))) as [e1 nk'].
  pose proof (Forall_inv_tail fk1) as fk1'. pose proof (Forall_inv_tail fk2) as fk2'.
  apply cd_callR.
  refine (proj1 (child (E' := E) IH (ValueTreeTotal.edge_frames_frames wfΣ hNorm hInj hComparison sn wit case_below blk_below case_lets m Γv w Kw Kr ty cur
    (FProj p :: K1) (FProj p :: K2) pl (Kw ++ firstn 1 Kr) (skipn 1 Kr) pty cur' K1 K2 Fp g Γ E hI ltac:(cbn; lia) fk1' fk2' wFp) (conj hc _))).
  destruct WK as (wow & wt & _ & (h & th & rh) & lf & tp).
  assert (eK : (Kw ++ firstn 1 Kr) ++ skipn 1 Kr = Kw ++ Kr) by (rewrite <- app_assoc, firstn_skipn; reflexivity).
  exists (tProj p u1 pars1 s1 x1), (tProj p u2 pars2 s2 x2), Fp, c', t, u. split; [|split].
  - split; [exact wFp|]. split; [constructor; exact x1Fp|]. split; [constructor; exact x1x2n|].
    split; [exact wc'|]. split; [constructor; exact (conv_retarget x1c' x1Fp)|]. split; [exact fo1'|]. split; [exact fo2'|].
    split; [exists T; constructor; exact tT|exists U'; constructor; exact uU].
  - split; [exact wow|]. split; [exact wt|]. split; [exact nk'|]. rewrite eK.
    split; [exists h; split; [exact th|exact rh]|]. split; [|exact tp].
    rewrite e1. apply Forall_forall. intros F0 hF0. apply in_app_or in hF0 as [i|[<-|[]]]; [exact (proj1 (Forall_forall _ _) lf _ i)|reflexivity].
  - intros x0 y' hx0 fy' (B' & [tB']). rewrite e1 in fy'.
    destruct (xframes_split fy') as (y & fy & fs).
    destruct (xframes_typed fs tB') as (By & [tBy]).
    destruct (WL x0 y hx0 fy (ex_intro _ By (sq tBy))) as [lk].
    destruct (xframes_proj_inv fs) as (u' & pars' & s' & fs'). inversion fs'; subst.
    exact (TemplateConversionSimulations.TemplateConversionSyntactic.template_projection_heterogeneous_conversion wfΣ hInj
      (conv_hetero lk) _ _ x1Fp tB').
Qed.

(** The case frame pairs (open: the case telescopes, [lv_frames_step]'s part F). *)
Definition frames_pc_hyp (g : ValueTreeMeasure.ghost) (m : bool) : Prop :=
  forall Γv w Kw Kr ty cur F1 K1 F2 K2 pl Γ E,
    (match F1, F2 with FCase _ _ _ (Some _) _ _ _, FCase _ _ _ (Some _) _ _ _ => True | _, _ => False end) ->
    InvT m (Dframes Γv w Kw Kr ty cur (F1 :: K1) (F2 :: K2) pl) g Γ E -> Ext (Dframes Γv w Kw Kr ty cur (F1 :: K1) (F2 :: K2) pl) Γ ->
    CD (drbody otree U oracle m P (Dframes Γv w Kw Kr ty cur (F1 :: K1) (F2 :: K2) pl)).

Lemma row_frames m Γv w Kw Kr ty cur K1 K2 pl g Γ E : IHat g -> frames_pc_hyp g m ->
  InvT m (Dframes Γv w Kw Kr ty cur K1 K2 pl) g Γ E -> Ext (Dframes Γv w Kw Kr ty cur K1 K2 pl) Γ ->
  row_ok m (Dframes Γv w Kw Kr ty cur K1 K2 pl) Γ.
Proof.
  intros IH PC hI hX. split; [|intros; exact I].
  pose proof hX as [hc (x1 & x2 & F & c & t & u & FP & WK & WL)]. change (crel Γv Γ) in hc.
  pose proof (ValueTreeTotal.it_body _ _ _ _ _ _ _ _ _ _ _ _ _ _ hI) as (_ & _ & fk1 & fk2 & rty & wty).
  destruct K1 as [|F1 K1], K2 as [|F2 K2]; cbn [drbody];
    [exact I|destruct F2 as [|? ? ? [] ? ? ?| |]; exact I|destruct F1 as [|? ? ? [] ? ? ?| |]; exact I|].
  destruct F1 as [xs|ci1 u1 pars1 [inv1|] pn1 pred1 brs1|p|fx1], F2 as [ys|ci2 u2 pars2 [inv2|] pn2 pred2 brs2|q|fx2];
    try exact I; try exact (frames_proj_cd m Γv w Kw Kr ty cur _ _ K1 K2 pl g Γ E IH hI hX);
    try (refine (PC _ _ _ _ _ _ _ _ _ _ _ _ _ _ hI hX); exact I).
  (* application frames *)
  destruct (Nat.eqb #|xs| #|ys|) eqn:el; [|exact I]. apply Nat.eqb_eq in el.
  destruct FP as (hF & [x1F] & [agreed] & hcur & [x1c] & fo1 & fo2 & (T & [tT]) & (U' & [uU])).
  destruct (xframes_app_inv fo1) as (zs1 & m1 & fo1').
  destruct (xframes_app_inv fo2) as (zs2 & m2 & fo2').
  destruct (xframes_typed fo1' tT) as (T1 & [t1]). destruct (xframes_typed fo2' uU) as (U1 & [t2]).
  assert (AP : args_pre Γ ty cur xs ys x1 x2 F zs1 zs2).
  { split; [exact hF|]. split; [constructor; exact x1F|]. split; [constructor; exact agreed|].
    split; [exists T1; constructor; exact t1|]. split; [exists U1; constructor; exact t2|].
    split; [exact m1|]. split; [exact m2|]. exists c. split; [exact hcur|]. constructor; exact x1c. }
  inversion fk1 as [|? ? fa1 fk1']; subst. inversion fk2 as [|? ? fa2 fk2']; subst.
  pose proof (child (E' := E) IH (ValueTreeTotal.edge_frames_args wfΣ hNorm hInj hComparison sn wit case_below blk_below case_lets m Γv w Kw Kr ty cur
    (FApp xs :: K1) (FApp ys :: K2) pl xs ys rty g Γ E hI
    (ValueTreeTotal.pos_args_Forall2 wit _ _ _ _ _ _ el fa1 fa2) wty)
    (conj hc (ex_intro _ x1 (ex_intro _ x2 (ex_intro _ F (ex_intro _ zs1 (ex_intro _ zs2 AP))))))) as [DA PA].
  apply cd_bind; [apply cd_callR; exact DA|]. intros o ho. destruct o as [[[ty' cur']|]|]; try exact I.
  destruct (PA _ (tres_callR m (Dargs Γv ty cur xs ys) _ ho) ty' cur' eq_refl) as [[rty' wty'] POST].
  destruct (POST _ _ _ _ _ AP) as [SP (T' & c' & wT' & [tT'] & wc' & [x1c'])].
  destruct WK as (wow & wt & nk & (h & th & rh) & lf & tp).
  destruct (vnorm_app_inv Kr xs K1 nk) as [ekr nk'].
  pose proof (vapp_run_lets (vinductive_g (ot_lookup otree P)) Kr) as lfs.
  pose proof (vnorm_app_args Kr xs K1 nk) as exs. pose proof (vapp_run_fapp Kr) as fas.
  destruct (vapp_run Kr) as [Ks Kr'] eqn:run. cbn [fst snd] in ekr, nk', lfs, exs, fas.
  apply cd_callR.
  refine (proj1 (child (E' := E) IH (ValueTreeTotal.edge_frames_frames wfΣ hNorm hInj hComparison sn wit case_below blk_below case_lets m Γv w Kw Kr ty cur
    (FApp xs :: K1) (FApp ys :: K2) pl (Kw ++ Ks) Kr' ty' cur' K1 K2 rty' g Γ E hI ltac:(cbn; lia) fk1' fk2' wty') (conj hc _))).
  assert (eK : (Kw ++ Ks) ++ Kr' = Kw ++ Kr) by (rewrite <- app_assoc, ekr; reflexivity).
  exists (mkApps x1 zs1), (mkApps x2 zs2), T', c', t, u. split; [|split].
  - split; [exact wT'|]. split; [constructor; exact tT'|]. split; [exact (SP T' tT')|].
    split; [exact wc'|]. split; [constructor; exact x1c'|]. split; [exact fo1'|]. split; [exact fo2'|].
    split; [exists T; constructor; exact tT|exists U'; constructor; exact uU].
  - split; [exact wow|]. split; [exact wt|]. split; [exact nk'|]. rewrite eK.
    split; [exists h; split; [exact th|exact rh]|]. split; [|exact tp].
    apply Forall_forall. intros F0 hF0. apply in_app_or in hF0 as [i|i];
      [exact (proj1 (Forall_forall _ _) lf _ i)|exact (proj1 (Forall_forall _ _) lfs _ i)].
  - intros x0 y' hx0 fy' (B' & [tB']).
    destruct (xframes_split fy') as (y & fy & fs).
    destruct (xframes_typed fs tB') as (By & [tBy]).
    destruct (WL x0 y hx0 fy (ex_intro _ By (sq tBy))) as [lk].
    destruct (xframes_apps fas fs) as (args & -> & hargs). rewrite <- exs in hargs.
    exact (TemplateConversionSimulations.TemplateConversionSpine.template_mkApps_heterogeneous_conversion wfΣ hInj
      (conv_hetero lk) (wit_hetero_args _ _ _ m1 hargs) _ _ tT' tB').
Qed.

Lemma rview_case_inv {Γ t ci u pars inv pn pred cv brs K hv} :
  rview_of (Σ := Σ) (declarations := declarations) Q wit Γ t (HCase ci u pars (Some inv) pn pred cv brs) K hv ->
  exists p c0 brs0 mdecl idecl, u = p.(puinst) /\ pn = map decl_name p.(pcontext) /\
    declared_inductive Σ ci.(ci_ind) mdecl idecl /\
    rcase_of (Σ := Σ) (declarations := declarations) Q wit Γ ci p brs0 mdecl idecl pars inv pred brs /\ wit Γ cv c0 /\
    head_wit (Σ := Σ) (declarations := declarations) Q wit Γ hv (tCase ci p c0 brs0) K /\
    xframes_of (Σ := Σ) (declarations := declarations) Q wit Γ (tCase ci p c0 brs0) K t.
Proof.
  intros h. destruct (rview_head_inv h) as (x & ho & hx & fo).
  inversion ho; subst. do 5 eexists. split; [reflexivity|]. split; [reflexivity|]. eauto 6.
Qed.

(** FINDING 3's re-view (the tree [SD.lifted_case_view]): a case head's data at an assumption extension
    [Γ ,,, R], same values ([H_wit_lift] of the whnf witness, [H_view] at [Γ ,,, R]). *)
Lemma case_view_lift {Γ R v w r ci u pars inv pn pred cv brs K} :
  (exists Γ' r', wit Γ' v r') -> G (Cwhnf P v) (Some w) -> wit Γ w r ->
  tres (pview_t P w) (HCase ci u pars (Some inv) pn pred cv brs, K) ->
  assumptions R -> wf_local Σ (Γ ,,, R) ->
  exists p c0 brs0 mdecl idecl, u = p.(puinst) /\ pn = map decl_name p.(pcontext) /\
    declared_inductive Σ ci.(ci_ind) mdecl idecl /\
    rcase_of (Σ := Σ) (declarations := declarations) Q wit (Γ ,,, R) ci p brs0 mdecl idecl pars inv pred brs /\
    wit (Γ ,,, R) cv c0.
Proof.
  intros xv hv hw th aR wR.
  pose proof (H_wit_lift Γ R w r hw aR wR) as hw'.
  destruct (proj2 (H_view (Γ ,,, R) v w (lift0 #|R| r) xv hv hw') _ th) as (r0 & _ & vo & _).
  destruct (rview_case_inv vo) as (p & c0 & brs0 & mdecl & idecl & e1 & e2 & hd & hc & hc0 & _).
  exists p, c0, brs0, mdecl, idecl. auto.
Qed.

(** Two assumption extensions of the same length read the same elements ([cel_retype]). *)
Lemma cel_retype_app Γ Δ Δ' E r : PCUICContextConversionTyp.cumul_ctx_pb Conv Σ (Γ ,,, Δ') (Γ ,,, Δ) ->
  wf_local Σ (Γ ,,, Δ') -> Red1aOrdK.ctyped (Σ := Σ) (Γ ,,, Δ', r) ->
  #|Δ| = #|Δ'| -> assumption_context Δ -> assumption_context Δ' ->
  oele (celt (Γ ,,, Δ') E r) (celt (Γ ,,, Δ) E r).
Proof.
  intros cc w ht l a a'. apply cel_retype; [exact cc|exact w| |exact ht].
  intros i d d' e e'. destruct (Nat.ltb_spec i #|Δ|) as [lt|ge].
  - rewrite nth_error_app_context_lt in e by exact lt. rewrite nth_error_app_context_lt in e' by lia.
    rewrite (PCUICAnnotatedProjection.annotated_assumption_nth a e), (PCUICAnnotatedProjection.annotated_assumption_nth a' e').
    reflexivity.
  - rewrite nth_error_app_context_ge in e by exact ge. rewrite nth_error_app_context_ge in e' by lia.
    rewrite l in e. congruence.
Qed.

(** ** The branches (urp-u7f3s) *)

(** The application conjunct of [clos_wit] up to conversion (answers witness a term CONVERTIBLE to the
    substituted body, not a reduct of it). *)
Definition clos_app_conv (Γ Δ : context) (cl : tvalue) (b : term) : Prop :=
  forall vs ts, Forall2 (fun v t => wit Γ v t) vs ts -> subslet Σ Γ (List.rev ts) Δ ->
    (exists C, ∥ typing Σ Γ (subst0 (List.rev ts) b) C ∥) ->
    Dom (Capply P cl vs) /\
    forall w, G (Capply P cl vs) (Some w) -> exists r T, wit Γ w r /\ ∥ cumulSpec0 typing Σ Γ Conv (subst0 (List.rev ts) b) r T ∥.

(** The Kripke instance at [R], in the shape [clos_app_conv] reads (LAZY_URP_NOFUEL §2.11.2). *)
Lemma clos_app_conv_of_app {Γ' Δ' cl b'} :
  (forall vs ts, Forall2 (fun v t => wit Γ' v t) vs ts -> subslet Σ Γ' (List.rev ts) Δ' ->
   (exists C, ∥ typing Σ Γ' (subst0 (List.rev ts) b') C ∥) ->
   Dom (Capply P cl vs) /\
   forall w, G (Capply P cl vs) (Some w) -> exists r, wit Γ' w r /\ ValueTypedChain.rredc (Σ := Σ) Γ' (subst0 (List.rev ts) b') r) ->
  clos_app_conv Γ' Δ' cl b'.
Proof.
  intros h vs ts hw sl (C & [tC]). destruct (h vs ts hw sl (ex_intro _ C (sq tC))) as [D R]. split; [exact D|].
  intros w hg. destruct (R w hg) as (r & hr & rr). exists r, C. split; [exact hr|].
  exact (conv_rred tC rr).
Qed.

Lemma clos_wit_app_conv {Γ Δ cl b} : clos_wit (Σ := Σ) Q wit Γ Δ cl b -> clos_app_conv Γ Δ cl b.
Proof. intros h. exact (clos_app_conv_of_app (clos_wit_app (Σ := Σ) Q wit h)). Qed.

Lemma clos_wit_lift {Γ R Δ cl b} : clos_wit (Σ := Σ) Q wit Γ Δ cl b ->
  assumptions R -> wf_local Σ (Γ ,,, R) ->
  clos_app_conv (Γ ,,, R) (lift_context #|R| 0 Δ) cl (lift #|R| #|Δ| b).
Proof. intros [h _] aR wR. exact (clos_app_conv_of_app (h R aR wR)). Qed.

(** The two lifted forms of a predicate (PCUIC glue; [wf_predicate] is needed by
    [rename_case_predicate_context]). *)
Lemma pred_lift_forms {ci mdecl idecl p} n :
  declared_inductive Σ ci.(ci_ind) mdecl idecl -> wf_predicate mdecl idecl p ->
  case_predicate_context ci.(ci_ind) mdecl idecl (PCUICSigmaCalculus.rename_predicate (PCUICSigmaCalculus.lift_renaming n 0) p)
    = lift_context n 0 (case_predicate_context ci.(ci_ind) mdecl idecl p) /\
  (PCUICSigmaCalculus.rename_predicate (PCUICSigmaCalculus.lift_renaming n 0) p).(preturn)
    = lift n #|case_predicate_context ci.(ci_ind) mdecl idecl p| p.(preturn).
Proof.
  intros hd wfp. split.
  - rewrite <- (PCUICRenameTyp.rename_case_predicate_context (wfΣ := wfΣ) hd wfp).
    apply PCUICWeakeningConv.rename_context_lift_context.
  - rewrite <- PCUICRenameTyp.rename_predicate_preturn, (case_predicate_context_length (ci := ci) wfp),
      PCUICSigmaCalculus.lift_rename.
    apply PCUICSigmaCalculus.rename_ext. intro i.
    rewrite (PCUICSigmaCalculus.shiftn_lift_renaming n _ 0 i), Nat.add_0_r. reflexivity.
Qed.

(** urp-u7f3s FINDING 5, closed by LAZY_URP_NOFUEL §2.11 (Kripke [clos_wit], [pred_lift] below): the predicate closure of a case node, applied at an assumption
    extension [Γ ,,, R] as the closure of the LIFTED node, up to conversion ([ValueDriverSoundE.case_lifts]'s
    predicate part, the only part [vbranch_type_t] reads).  FINDING 3's re-view ([case_view_lift]) gives the
    same values with a predicate [p''] that nothing relates to the lifted [p] (the witness relation is not
    functional on closures: [clos_wit] witnesses only applications, at the one context [Γ]); so
    [vbranch_type_t]'s [applyT pred (idx ++ [cstr])] (values at [Γ ,,, R]) has a DOMAIN from [p''] but no
    relation of its answer to [p]'s branch type.  Discharge routes: a Kripke [clos_wit] (applications at every
    assumption extension: [clos_wit_app_conv] of it), or [case_code_wit] (same [pred], same [case_code], so
    [canonQ (Γ ,,, R)] of the re-viewed node and of the lifted node agree; then [preturn p''] and the lifted
    [preturn p] are convertible by erasure coherence, which is all this statement asks). *)
Definition pred_lift_hyp : Prop :=
  forall Γ R ci p brs mdecl idecl pars inv pred brs',
    declared_inductive Σ ci.(ci_ind) mdecl idecl -> wf_predicate mdecl idecl p ->
    rcase_of (Σ := Σ) (declarations := declarations) Q wit Γ ci p brs mdecl idecl pars inv pred brs' ->
    assumptions R -> wf_local Σ (Γ ,,, R) ->
    clos_app_conv (Γ ,,, R)
      (case_predicate_context ci.(ci_ind) mdecl idecl (PCUICSigmaCalculus.rename_predicate (PCUICSigmaCalculus.lift_renaming #|R| 0) p)) pred
      (PCUICSigmaCalculus.rename_predicate (PCUICSigmaCalculus.lift_renaming #|R| 0) p).(preturn).

Lemma pred_lift : pred_lift_hyp.
Proof.
  intros Γ R ci p brs mdecl idecl pars inv pred brs' hd wfp hcase aR wR.
  destruct hcase as (_ & _ & hp & _). destruct (pred_lift_forms #|R| hd wfp) as [e1 e2].
  rewrite e1, e2. exact (clos_wit_lift hp aR wR).
Qed.

Lemma squash_All2_conv {Γ s ws} :
  Forall2 (fun a w => ∥ ∑ B, cumulSpec0 typing Σ Γ Conv a w B ∥) s ws ->
  ∥ All2 (fun a w => ∑ B, cumulSpec0 typing Σ Γ Conv a w B) s ws ∥.
Proof.
  induction 1 as [|a w s ws [h] _ [ih]]; [exact (sq All2_nil)|exact (sq (All2_cons h ih))].
Qed.

Lemma wits_of {Γ vs ts} : Forall2 (fun v a => exists r, wit Γ v r /\ rredc Γ a r) vs ts ->
  exists ws, Forall2 (fun v w => wit Γ v w) vs ws /\ Forall2 (fun a w => rredc Γ a w) ts ws.
Proof.
  induction 1 as [|v a vs ts (r & hr & rr) _ (ws & h1 & h2)]; [exists []; split; constructor|].
  exists (r :: ws). split; constructor; assumption.
Qed.

Lemma rred_conv_all {Γ ts ws} : All (fun a => ∑ A, typing Σ Γ a A) ts ->
  Forall2 (fun a w => rredc Γ a w) ts ws -> Forall2 (fun a w => ∥ ∑ B, cumulSpec0 typing Σ Γ Conv a w B ∥) ts ws.
Proof.
  intros ta rws. induction rws as [|a w ts ws rr _ ih]; [constructor|].
  inversion ta as [|? ? [A tA] ta']; subst. constructor; [|exact (ih ta')].
  destruct (conv_rred tA rr) as [c]. exact (sq (A; c)).
Qed.

(** The guard's right side ([ValueDriverSoundD.guard_right] on witnesses): the return clause read at the
    weakened context ([pred_lift_hyp]'s closure), at the constructor's indices and the constructor applied to
    the fields, answers a witness of a term convertible to the branch's declared type. *)
Lemma guard_right_t {Γ ck ci p c0 brs B mdecl idecl cdecl br idx cstr pred} :
  typing Σ Γ (tCase ci p c0 brs) B ->
  declared_constructor Σ (ci.(ci_ind), ck) mdecl idecl cdecl ->
  PCUICEquality.eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) mdecl cdecl) ->
  assumption_context mdecl.(ind_params) -> assumption_context cdecl.(cstr_args) ->
  assumption_context (case_predicate_context ci.(ci_ind) mdecl idecl p) ->
  let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
  let cbty := case_branch_type ci.(ci_ind) mdecl idecl p br (case_motive predctx p) ck cdecl in
  let k := #|cdecl.(cstr_args)| in
  let indices := map (subst (List.rev p.(pparams)) k)
    (map (expand_lets_k (ind_params mdecl)@[p.(puinst)] k) (map (subst_instance p.(puinst)) cdecl.(cstr_indices))) in
  let cstrapp := tConstruct ci.(ci_ind) ck p.(puinst) (map (lift0 k) p.(pparams) ++ to_extended_list cdecl.(cstr_args)) in
  clos_app_conv (Γ ,,, cbty.1)
    (case_predicate_context ci.(ci_ind) mdecl idecl (PCUICSigmaCalculus.rename_predicate (PCUICSigmaCalculus.lift_renaming #|cbty.1| 0) p)) pred
    (PCUICSigmaCalculus.rename_predicate (PCUICSigmaCalculus.lift_renaming #|cbty.1| 0) p).(preturn) ->
  Forall2 (fun v a => exists r, wit (Γ ,,, cbty.1) v r /\ rredc (Γ ,,, cbty.1) a r) idx indices ->
  (exists r, wit (Γ ,,, cbty.1) cstr r /\ rredc (Γ ,,, cbty.1) cstrapp r) ->
  Dom (Capply P pred (idx ++ [cstr])) /\
  forall vr, G (Capply P pred (idx ++ [cstr])) (Some vr) -> exists ur, wit (Γ ,,, cbty.1) vr ur /\
    ∥ cumulSpec0 typing Σ (Γ ,,, cbty.1) Conv cbty.2 ur (tSort p.(psort)) ∥.
Proof.
  intros ht hd hbr hpa haa apred predctx cbty k indices cstrapp hclos hidx hcstr.
  destruct (ValueTreeLazy.NL.V.SD.case_parts_at wfΣ oracle ht (proj1 hd)) as [hp [hc [hs hb]]].
  pose proof hs as hs0. destruct hs0 as [_ wfpred cons _ cache _ _ _ _ _ _ _].
  pose proof (pinst := TemplateConversionFoundations.TemplateConversionCase.template_case_parameters wfΣ (proj1 hd) hs).
  pose proof (wΓ := typing_wf_local hc).
  assert (cbeq : cbty.1 = inst_case_context p.(pparams) p.(puinst) br.(bcontext)).
  { unfold cbty. rewrite case_branch_type_fst, (PCUICRenameTyp.case_branch_context_eq hbr). reflexivity. }
  pose proof (wcb := TemplateCaseTyping.recovered_constructor_context_wf wfΣ (p := p) wΓ hd cons pinst hbr).
  change (wf_local Σ (Γ ,,, cbty.1)) in wcb.
  assert (lencb : #|cbty.1| = k).
  { rewrite cbeq, inst_case_context_length, (All2_length hbr), cstr_branch_context_length. reflexivity. }
  assert (alpha : PCUICEquality.eq_context_upto_names (Γ ,,, ValueTreeLazy.NL.V.SD.icanon (ci := ci) (md := mdecl) (cd := cdecl) (u := p.(puinst)) (pars0 := p.(pparams)))
      (Γ ,,, cbty.1)).
  { rewrite cbeq. apply All2_app; [|reflexivity]. apply PCUICRenameTyp.inst_case_context_alpha. now symmetry. }
  pose proof (concl := PCUICProofSubstitution.typing_alpha_context (wfΣ := wfΣ) alpha wcb
    (ValueTreeLazy.NL.V.SD.i_conclusion wfΣ hd cons wΓ pinst)).
  pose proof (tcstr := PCUICProofSubstitution.typing_alpha_context (wfΣ := wfΣ) alpha wcb
    (ValueTreeLazy.NL.V.SD.i_cstr_typing wfΣ hd cons hpa haa wΓ pinst)).
  replace #|cdecl.(cstr_args)| with #|cbty.1| in concl, tcstr by exact lencb.
  pose proof (walk := TemplateCaseCompleteness.reconstructed_branch_spine wfΣ (Γ := Γ) (p := p) (Δ := cbty.1)
    (proj1 hd) wfpred cons cache (typing_wf_local hp) wcb concl tcstr).
  rewrite lencb in walk.
  match type of walk with PCUICCumulativitySpec.ctx_inst _ _ ?l _ => change l with (indices ++ [cstrapp]) in walk end.
  set (Δ := lift_context k 0 predctx) in *.
  assert (aΔ : assumption_context Δ) by exact (ValueTreeLazy.NL.V.SD.assumption_context_lift_ctx _ _ _ apred).
  pose proof (wΔ := weakening_wf_local (wfΣ := wfΣ) (Γ'' := cbty.1) (typing_wf_local hp) wcb).
  rewrite lencb in wΔ. change (wf_local Σ (Γ ,,, cbty.1 ,,, Δ)) in wΔ.
  pose proof (ht' := weakening_typing (wfΣ := wfΣ) (Γ' := predctx) (Γ'' := cbty.1) wcb hp).
  rewrite lencb in ht'. change (lift k #|predctx| (tSort p.(psort))) with (tSort p.(psort)) in ht'.
  change (typing Σ (Γ ,,, cbty.1 ,,, Δ) (lift k #|predctx| p.(preturn)) (tSort p.(psort))) in ht'.
  assert (hS : typing Σ (Γ ,,, cbty.1 ,,, Δ) (tSort p.(psort)) (tSort (Sort.super p.(psort)))).
  { apply type_Sort; [exact wΔ|exact (PCUICWfUniverses.typing_wf_sort wfΣ hp)]. }
  destruct (PCUICAnnotatedBeta.annotated_beta_telescope (wfΣ := wfΣ) walk ht' hS) as [τ [hτ beta]].
  apply PCUICContextSubst.make_context_subst_spec in hτ. rewrite List.rev_involutive in hτ.
  pose proof (len := PCUICTyping.ctx_inst_length walk).
  rewrite context_assumptions_rev in len.
  change (lift_context k 0 (case_predicate_context ci.(ci_ind) mdecl idecl p)) with Δ in len, walk.
  rewrite (PCUICSigmaCalculus.context_assumptions_context aΔ) in len.
  rewrite (PCUICContextSubst.context_subst_fun hτ (PCUICCaseInstantiation.context_subst_assumption_context _ _ aΔ (eq_sym len))) in beta.
  assert (eright : mkApps (it_mkLambda_or_LetIn Δ (tSort p.(psort)) (Sort.super p.(psort)) (lift k #|predctx| p.(preturn)))
      (app_spine Δ (Sort.super p.(psort)) (tSort p.(psort)) (indices ++ [cstrapp])) = cbty.2).
  { unfold cbty, case_branch_type, case_branch_type_gen, case_motive. cbn -[lift_context app_spine].
    rewrite lift_it_mkLambda_or_LetIn, Nat.add_0_r. reflexivity. }
  assert (beta2 : cumulSpec0 typing Σ (Γ ,,, cbty.1) Conv cbty.2
    (subst0 (List.rev (indices ++ [cstrapp])) (lift k #|predctx| p.(preturn))) (tSort p.(psort)))
    by (rewrite <- eright; exact beta).
  clear beta.
  assert (eΔ : case_predicate_context ci.(ci_ind) mdecl idecl (PCUICSigmaCalculus.rename_predicate (PCUICSigmaCalculus.lift_renaming #|cbty.1| 0) p) = Δ).
  { rewrite <- (PCUICRenameTyp.rename_case_predicate_context (wfΣ := wfΣ) (proj1 hd) wfpred), PCUICWeakeningConv.rename_context_lift_context, lencb.
    reflexivity. }
  assert (eret : (PCUICSigmaCalculus.rename_predicate (PCUICSigmaCalculus.lift_renaming #|cbty.1| 0) p).(preturn) = lift k #|predctx| p.(preturn)).
  { cbn. rewrite PCUICSigmaCalculus.lift_rename, PCUICSigmaCalculus.shiftn_lift_renaming, Nat.add_0_r, lencb.
    unfold predctx. now rewrite (case_predicate_context_length (ci := ci) wfpred). }
  rewrite eΔ, eret in hclos.
  (* the witnesses *)
  pose proof (targs := PCUICAlphaAdmissible.ctx_inst_args_typed walk).
  destruct (wits_of (Forall2_app hidx (Forall2_cons _ _ hcstr (Forall2_nil _)))) as (ws & hws & rws).
  assert (cws : Forall2 (fun a w => ∥ ∑ B, cumulSpec0 typing Σ (Γ ,,, cbty.1) Conv a w B ∥) (indices ++ [cstrapp]) ws).
  { exact (rred_conv_all targs rws). }
  destruct (squash_All2_conv cws) as [rel0]. pose proof (rel := All2_rev _ _ _ _ _ rel0).
  assert (slτ : subslet Σ (Γ ,,, cbty.1) (List.rev (indices ++ [cstrapp])) Δ)
    by exact (ValueTreeLazy.NL.V.SD.ctx_inst_subslet_assum wfΣ wΔ aΔ walk).
  pose proof (csl := ValueTreeLazy.NL.V.SD.conv_subslet_pointwise wfΣ aΔ wΔ slτ rel).
  pose proof (congr := PCUICSubstCongr.typing_subst_congr_list (wfΣ := wfΣ) wcb csl ht'). cbn [subst] in congr.
  pose proof (tyr := (cumul_typing wfΣ _ Conv _ _ _ congr).2).
  destruct (hclos (idx ++ [cstr]) ws hws (PCUICSubstCongr.conv_subslet_right csl) (ex_intro _ _ (sq tyr))) as [D R].
  split; [exact D|]. intros vr hvr. destruct (R vr hvr) as (ur & T & hur & [cu]).
  exists ur. split; [exact hur|].
  exact (sq (ValueTreeLazy.NL.V.D.value_trans_chain wfΣ beta2
    (ValueTreeLazy.NL.V.D.value_trans_chain wfΣ congr (conv_retarget cu tyr)))).
Qed.

Lemma mapT_comp {X Y Z} (h : Y -> tree (option Z)) (g : X -> Y) l :
  mapT (fun t => h (g t)) l = mapT h (map g l).
Proof. induction l as [|x l ih]; cbn [mapT map]; [reflexivity|]. rewrite ih. reflexivity. Qed.

(** [inject_inst_t] along a list ([mapT]; the tree [ValueDriverSoundD.inject_inst_map]). *)
Lemma inject_inst_map_t {Γ pars pparams Δ0 R} :
  vctx_ok declarations Q Γ -> Forall2 (fun v a => wit Γ v a) pars pparams ->
  assumption_context Δ0 -> assumption_context R -> wf_local Σ (Δ0 ,,, R) ->
  ctx_inst (typing Σ) Γ pparams (List.rev Δ0) ->
  wf_local Σ (Γ ,,, subst_context (List.rev pparams) 0 R) -> forall terms,
  Forall (fun t => ∥ ∑ T, typing Σ (Δ0 ,,, R) t T ∥) terms ->
  CD (mapT (pinject_t P (#|Γ| + #|R|) (vfresh_env_g (pfresh P) #|Γ| #|R| ++ List.rev pars)) (map trans terms)) /\
  forall vs, tres (mapT (pinject_t P (#|Γ| + #|R|) (vfresh_env_g (pfresh P) #|Γ| #|R| ++ List.rev pars)) (map trans terms)) (Some vs) ->
    Forall2 (fun v a => exists r, wit (Γ ,,, subst_context (List.rev pparams) 0 R) v r /\
      rredc (Γ ,,, subst_context (List.rev pparams) 0 R) a r) vs (map (subst (List.rev pparams) #|R|) terms).
Proof.
  intros cok held a0 aR wΞ inst wΓ' terms ht. induction ht as [|t terms [(T & tT)] _ ih]; cbn [map mapT].
  { split; [exact I|]. intros vs h. apply tres_ret_inv in h. injection h as <-. constructor. }
  destruct (inject_inst_t cok held a0 aR wΞ inst wΓ' tT) as [D1 R1]. destruct ih as [D2 R2].
  split.
  - apply cd_bindO; [exact D1|]. intros y _. apply cd_bindO; [exact D2|]. intros; exact I.
  - intros vs h. destruct (tres_bindO _ _ _ h) as (y & hy & h2). destruct (tres_bindO _ _ _ h2) as (ys & hys & h3).
    apply tres_ret_inv in h3. injection h3 as <-. constructor; [exact (wit_self (R1 y hy))|exact (R2 ys hys)].
Qed.

Lemma tres_applyT_some {Y} (Pp : pprog) v vs (k : tvalue -> tree (option Y)) y :
  tres (applyT Pp v vs k) (Some y) -> exists w, G (Capply Pp v vs) (Some w) /\ tres (k w) (Some y).
Proof.
  intros h. destruct (tres_rec_inv _ _ _ h) as ([w|] & hg & hk); [eauto|]. apply tres_ret_inv in hk. discriminate.
Qed.

(** The common prefix of [vbranch_type_t] and [Dsingleton]'s body: a constructor's fields, its indices and
    the constructor applied to the fields, injected at the instantiated fields, then [k]. *)
Definition bprefix_t {Y} (Γv : list tvalue) (ci : case_info) (u : Instance.t) (md : Ast.Env.mutual_inductive_body)
  (cd : Ast.Env.constructor_body) (ck : nat) (pars : list tvalue) (names : list aname)
  (k : list tvalue -> list tvalue -> tvalue -> tree (option Y)) : tree (option Y) :=
  match TemplateConversion.template_fields_context ci.(ci_ind) u md cd (vrels #|pars| 0) names with
  | None => o_ret None
  | Some fields =>
  bindO (vfield_types_t otree P #|Γv| pars fields) (fun tys =>
  match TemplateConversion.template_parameter_values md u (vrels #|pars| 0) with
  | None => o_ret None
  | Some values =>
  bindO (mapT (fun t => ot_inject otree P (#|Γv| + #|fields|) (vfresh_env_g (ot_fresh otree P) #|Γv| #|fields| ++ List.rev pars)
    (Ast.subst values #|fields| (Ast.subst (TemplateConversion.template_inductive_subst ci.(ci_ind) u md)
      (#|md.(Ast.Env.ind_params)| + #|fields|) (subst_instance u t)))) cd.(Ast.Env.cstr_indices)) (fun idx =>
  bindO (ot_inject otree P (#|Γv| + #|fields|) (vfresh_env_g (ot_fresh otree P) #|Γv| #|fields| ++ List.rev pars)
    (Ast.mkApps (Ast.tConstruct ci.(ci_ind) ck u)
      (map (Ast.lift #|fields| 0) (vrels #|pars| 0) ++ TemplateConversion.template_context_arguments fields 0))) (fun cstr =>
  k tys idx cstr))
  end)
  end.

Lemma vbranch_type_prefix Γv ci u md cd ck pars pred names :
  vbranch_type_t otree P #|Γv| ci u md cd ck pars pred names =
  bprefix_t Γv ci u md cd ck pars names (fun tys idx cstr => applyT P pred (idx ++ [cstr]) (fun vr => o_ret (Some (tys, vr)))).
Proof. reflexivity. Qed.

Lemma tres_bindO_any {X Y} (t : tree (option X)) (k : X -> tree (option Y)) o :
  tres (bindO t k) o -> o = None \/ exists x, tres t (Some x) /\ tres (k x) o.
Proof.
  intros h. destruct (tres_bind _ _ _ h) as ([x|] & h1 & h2); [right; eauto|left].
  apply tres_ret_inv in h2. congruence.
Qed.

(** [bprefix_t] on a typed case's constructor (the tree [ValueDriverSoundE.vbranch_type_ok]'s first half):
    defined up to [k], whose arguments are the instantiated fields' types, witnesses of the indices and of the
    constructor applied to the fields (at [Γ ,,, cbty.1]). *)
Lemma bprefix_cd {Y} (k : list tvalue -> list tvalue -> tvalue -> tree (option Y)) (Post : option Y -> Prop)
  {Γ Γv ck ci p c0 brs B mdecl idecl cdecl br pars inv pred brs' rawmd} :
  crel Γv Γ -> typing Σ Γ (tCase ci p c0 brs) B ->
  declared_constructor Σ (ci.(ci_ind), ck) mdecl idecl cdecl ->
  trans_minductive_body ci.(ci_ind).(inductive_mind) mdecl = Some rawmd ->
  PCUICEquality.eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) mdecl cdecl) ->
  assumption_context mdecl.(ind_params) -> assumption_context cdecl.(cstr_args) ->
  rcase_of (Σ := Σ) (declarations := declarations) Q wit Γ ci p brs mdecl idecl pars inv pred brs' ->
  let cbty := case_branch_type ci.(ci_ind) mdecl idecl p br
    (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p) p) ck cdecl in
  let rawcd := trans_constructor_body ci.(ci_ind).(inductive_mind) #|mdecl.(ind_bodies)| #|mdecl.(ind_params)|
    (Instance.of_level_instance (abstract_instance mdecl.(ind_universes))) cdecl in
  let kk := #|cdecl.(cstr_args)| in
  let indices := map (subst (List.rev p.(pparams)) kk)
    (map (expand_lets_k (ind_params mdecl)@[p.(puinst)] kk) (map (subst_instance p.(puinst)) cdecl.(cstr_indices))) in
  let cstrapp := tConstruct ci.(ci_ind) ck p.(puinst) (map (lift0 kk) p.(pparams) ++ to_extended_list cdecl.(cstr_args)) in
  Post None ->
  (forall tys idx cstr, crel (tys ++ Γv) (Γ ,,, cbty.1) ->
    Forall2 (fun v a => exists r, wit (Γ ,,, cbty.1) v r /\ rredc (Γ ,,, cbty.1) a r) idx indices ->
    (exists r, wit (Γ ,,, cbty.1) cstr r /\ rredc (Γ ,,, cbty.1) cstrapp r) ->
    CD (k tys idx cstr) /\ forall o, tres (k tys idx cstr) o -> Post o) ->
  CD (bprefix_t Γv ci p.(puinst) rawmd rawcd ck pars (map decl_name br.(bcontext)) k) /\
  forall o, tres (bprefix_t Γv ci p.(puinst) rawmd rawcd ck pars (map decl_name br.(bcontext)) k) o -> Post o.
Proof.
  intros hc tcase hd block hbr hpa haa hcase cbty rawcd kk indices cstrapp PN KK.
  pose proof hcase as (hpars & hinv & hpclos & hlen & hbrs & _).
  destruct (ValueTreeLazy.NL.V.SD.case_parts_at wfΣ oracle tcase (proj1 hd)) as [hp [hc0 [hs hb]]].
  pose proof hs as hs0. destruct hs0 as [_ wfpred cons _ cache _ _ _ _ _ _ _].
  pose proof (pinst := TemplateConversionFoundations.TemplateConversionCase.template_case_parameters wfΣ (proj1 hd) hs).
  assert (lpars : #|p.(pparams)| = #|mdecl.(ind_params)|).
  { pose proof (l := PCUICTyping.ctx_inst_length pinst).
    rewrite context_assumptions_rev, context_assumptions_subst_instance, (PCUICSigmaCalculus.context_assumptions_context hpa) in l.
    exact l. }
  assert (lpars' : #|pars| = #|mdecl.(ind_params)|) by (rewrite (Forall2_length hpars); exact lpars).
  set (R := ValueTreeLazy.NL.V.SD.zR (u := p.(puinst)) br) in *.
  assert (cbeq : cbty.1 = subst_context (List.rev p.(pparams)) 0 R).
  { unfold cbty. rewrite case_branch_type_fst, (PCUICRenameTyp.case_branch_context_eq hbr). reflexivity. }
  pose proof (wcb := TemplateCaseTyping.recovered_constructor_context_wf wfΣ (p := p) (typing_wf_local hc0) hd cons pinst hbr).
  change (wf_local Σ (Γ ,,, cbty.1)) in wcb.
  assert (aR : assumption_context R) by exact (ValueTreeLazy.NL.V.SD.z_R_assum hpa haa br hbr).
  pose proof (wR' := wcb). rewrite cbeq in wR'.
  pose proof (wΞ := ValueTreeLazy.NL.V.SD.z_wfR wfΣ hd cons hpa br hbr).
  pose proof (a0 := ValueTreeLazy.NL.V.SD.z_Δ_assum (md := mdecl) (u := p.(puinst)) hpa).
  pose proof hc as (lenv & cok & _).
  assert (lenR : #|R| = #|cdecl.(cstr_args)|).
  { unfold R, ValueTreeLazy.NL.V.SD.zR. rewrite subst_instance_length, (All2_length hbr). apply cstr_branch_context_length. }
  destruct (vfield_types_cd hc hpars a0 pinst R aR wΞ wR') as [DF RF]. rewrite lenv in DF, RF. rewrite <- cbeq in RF.
  pose proof (zpinst := ValueTreeLazy.NL.V.SD.z_pinst wfΣ hd cons).
  assert (evals : TemplateConversion.template_parameter_values rawmd p.(puinst) (vrels #|mdecl.(ind_params)| 0) =
    Some (map trans (PCUICCtxInst.ctx_inst_sub zpinst))).
  { unfold TemplateConversion.template_parameter_values.
    rewrite (TemplateConversionFoundations.TemplateConversionCase.template_translated_parameters _ _ _ block),
      <- TemplateConversionFoundations.TemplateConversionContexts.trans_local_subst_instance.
    replace (vrels #|mdecl.(ind_params)| 0) with (map trans (ValueTreeLazy.NL.V.SD.zvars (md := mdecl) (u := p.(puinst))));
      [exact (TemplateConversionFoundations.TemplateConversionContexts.template_context_values_typed zpinst)|].
    rewrite <- (ValueTreeLazy.NL.V.SD.z_Δ_length (md := mdecl) (u := p.(puinst))).
    exact (eq_sym (ValueTreeLazy.NL.V.SD.vrels_trans_vars _ a0)). }
  pose proof (ti := TemplateConversionFoundations.TemplateConversionCase.template_constructor_indices_trans (Σ := Σ)
    ci.(ci_ind) p.(puinst) mdecl rawmd cdecl (ValueTreeLazy.NL.V.SD.zvars (md := mdecl) (u := p.(puinst))) block cons zpinst).
  cbn zeta in ti.
  destruct (inject_inst_map_t cok hpars a0 aR wΞ pinst wR' _
    (ValueTreeLazy.NL.V.SD.z_idx_typed wfΣ hd cons hpa br hbr)) as [DI RI].
  destruct (ValueTreeLazy.NL.V.SD.z_cstr_typed wfΣ hd cons hpa haa br hbr) as [[Tc tyc]].
  destruct (inject_inst_t cok hpars a0 aR wΞ pinst wR' tyc) as [DC RC].
  rewrite (ValueTreeLazy.NL.V.SD.z_cstr_trans hpa haa br hbr) in DC, RC.
  rewrite lenR in DI, RI, DC, RC. rewrite <- cbeq in RI, RC.
  rewrite (ValueTreeLazy.NL.V.SD.z_idx_inst wfΣ hd hpa p.(pparams)) in RI.
  rewrite (ValueTreeLazy.NL.V.SD.z_cstr_inst hpa haa _ lpars) in RC.
  pose proof (zf := ValueTreeLazy.NL.V.SD.z_fields wfΣ hd cons hpa br hbr block).
  unfold ValueTreeLazy.NL.V.SD.VD.vrels in zf. unfold vrels in evals.
  unfold bprefix_t, rawcd. unfold vrels.
  rewrite lpars', zf.
  change (ot_inject otree P) with (pinject_t P). change (ot_fresh otree P) with (pfresh P).
  rewrite trans_local_length, lenv, evals.
  fold R. rewrite lenR.
  rewrite (mapT_comp (pinject_t P (#|Γ| + #|cdecl.(cstr_args)|) (vfresh_env_g (pfresh P) #|Γ| #|cdecl.(cstr_args)| ++ List.rev pars))).
  match goal with |- context [mapT _ ?l] => match type of ti with _ = ?r => replace l with r by (symmetry; exact ti) end end.
  split.
  - apply cd_bindO; [exact DF|]. intros tys htys.
    apply cd_bindO; [exact DI|]. intros idx hidx. apply cd_bindO; [exact DC|]. intros cstr hcstr.
    exact (proj1 (KK tys idx cstr (RF tys htys) (RI idx hidx) (wit_self (RC cstr hcstr)))).
  - intros o h. destruct (tres_bindO_any _ _ _ h) as [->|(tys & htys & h2)]; [exact PN|].
    destruct (tres_bindO_any _ _ _ h2) as [->|(idx & hidx & h3)]; [exact PN|].
    destruct (tres_bindO_any _ _ _ h3) as [->|(cstr & hcstr & h4)]; [exact PN|].
    exact (proj2 (KK tys idx cstr (RF tys htys) (RI idx hidx) (wit_self (RC cstr hcstr))) o h4).
Qed.

(** A branch's fields and type ([vbranch_type_t]; the tree [ValueDriverSoundE.vbranch_type_ok]), modulo
    [pred_lift_hyp] for the return clause read at the branch context. *)
Lemma vbranch_type_cd {Γ Γv ck ci p c0 brs B mdecl idecl cdecl br pars inv pred brs' rawmd} :
  pred_lift_hyp -> crel Γv Γ -> typing Σ Γ (tCase ci p c0 brs) B ->
  declared_constructor Σ (ci.(ci_ind), ck) mdecl idecl cdecl ->
  trans_minductive_body ci.(ci_ind).(inductive_mind) mdecl = Some rawmd ->
  PCUICEquality.eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) mdecl cdecl) ->
  assumption_context mdecl.(ind_params) -> assumption_context idecl.(ind_indices) ->
  assumption_context cdecl.(cstr_args) ->
  rcase_of (Σ := Σ) (declarations := declarations) Q wit Γ ci p brs mdecl idecl pars inv pred brs' ->
  let cbty := case_branch_type ci.(ci_ind) mdecl idecl p br
    (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p) p) ck cdecl in
  let rawcd := trans_constructor_body ci.(ci_ind).(inductive_mind) #|mdecl.(ind_bodies)| #|mdecl.(ind_params)|
    (Instance.of_level_instance (abstract_instance mdecl.(ind_universes))) cdecl in
  CD (vbranch_type_t otree P #|Γv| ci p.(puinst) rawmd rawcd ck pars pred (map decl_name br.(bcontext))) /\
  forall tys vty, tres (vbranch_type_t otree P #|Γv| ci p.(puinst) rawmd rawcd ck pars pred (map decl_name br.(bcontext)))
      (Some (tys, vty)) ->
    crel (tys ++ Γv) (Γ ,,, cbty.1) /\ exists ur, wit (Γ ,,, cbty.1) vty ur /\
      ∥ cumulSpec0 typing Σ (Γ ,,, cbty.1) Conv cbty.2 ur (tSort p.(psort)) ∥.
Proof.
  intros PL hc tcase hd block hbr hpa hia haa hcase cbty rawcd.
  pose proof (apred := ValueTreeLazy.NL.V.SD.assumption_predicate_context ci.(ci_ind) mdecl idecl p hpa hia).
  destruct (ValueTreeLazy.NL.V.SD.case_parts_at wfΣ oracle tcase (proj1 hd)) as [_ [hc0 [hs _]]].
  pose proof hs as hs0. destruct hs0 as [_ wfp cons _ _ _ _ _ _ _ _ _].
  pose proof (pinst := TemplateConversionFoundations.TemplateConversionCase.template_case_parameters wfΣ (proj1 hd) hs).
  pose proof (wcb := TemplateCaseTyping.recovered_constructor_context_wf wfΣ (p := p) (typing_wf_local hc0) hd cons pinst hbr).
  change (wf_local Σ (Γ ,,, cbty.1)) in wcb.
  assert (acb : assumption_context cbty.1).
  { unfold cbty. rewrite case_branch_type_fst, (PCUICRenameTyp.case_branch_context_eq hbr).
    exact (PCUICCaseInstantiation.assumption_context_subst_ctx _ _ _ (ValueTreeLazy.NL.V.SD.z_R_assum hpa haa br hbr)). }
  pose proof (hcl := PL Γ cbty.1 ci p brs mdecl idecl pars inv pred brs' (proj1 hd) wfp hcase
    (ValueTreeLazy.NL.V.SD.assumptions_of_assumption_context _ acb) wcb).
  rewrite vbranch_type_prefix.
  set (Post := fun o : option (list tvalue * tvalue) => forall tys vty, o = Some (tys, vty) ->
    crel (tys ++ Γv) (Γ ,,, cbty.1) /\ exists ur, wit (Γ ,,, cbty.1) vty ur /\
      ∥ cumulSpec0 typing Σ (Γ ,,, cbty.1) Conv cbty.2 ur (tSort p.(psort)) ∥).
  destruct (bprefix_cd (fun tys idx cstr => applyT P pred (idx ++ [cstr]) (fun vr => o_ret (Some (tys, vr)))) Post hc tcase hd block hbr hpa haa hcase ltac:(intros ? ? e; discriminate e)) as [D R].
  { intros tys idx cstr hcb hi hcs. destruct (guard_right_t tcase hd hbr hpa haa apred hcl hi hcs) as [DA RA].
    split; [apply cd_applyT; [exact DA|intros; exact I]|].
    intros o h tys' vty e. subst o. destruct (tres_applyT_some _ _ _ _ _ h) as (vr & hvr & h').
    apply tres_ret_inv in h'. injection h' as <- <-. split; [exact hcb|exact (RA vr hvr)]. }
  split; [exact D|]. intros tys vty h. exact (R _ h tys vty eq_refl).
Qed.

(** The branches of two typed case nodes ([vbranches_t]; the tree [ValueDriverSoundE.vbranches_sound]):
    still open (urp-u7f3r FINDING 3: [vbranch_type_t] applies the predicate closure to values at the
    branch context [Γ ,,, R], [clos_wit] applies it only to witnesses at [Γ]). *)
Definition branches_hyp (g : ValueTreeMeasure.ghost) (m : bool) : Prop :=
  forall c Γ E Γv ci p p' y y' brs0 brs0' B B' mdecl idecl rawmd rawid pars inv pred bvs1 pars' inv' pred' bvs2,
    InvT m c g Γ E -> crel Γv Γ ->
    typing Σ Γ (tCase ci p y brs0) B -> typing Σ Γ (tCase ci p' y' brs0') B' ->
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    TemplateConversion.template_inductive declarations ci.(ci_ind) = Some (rawmd, rawid) ->
    vno_lets rawmd.(Ast.Env.ind_params) && vno_lets rawid.(Ast.Env.ind_indices)
      && forallb (fun cd => vno_lets cd.(Ast.Env.cstr_args)) rawid.(Ast.Env.ind_ctors) = true ->
    rcase_of (Σ := Σ) (declarations := declarations) Q wit Γ ci p brs0 mdecl idecl pars inv pred bvs1 ->
    rcase_of (Σ := Σ) (declarations := declarations) Q wit Γ ci p' brs0' mdecl idecl pars' inv' pred' bvs2 ->
    PCUICEquality.cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst) ->
    compare_sort Σ Conv p.(psort) p'.(psort) ->
    cumul_ctx_inst (PCUICCtxInst.typed_cumul (Σ := Σ)) Γ (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
      (List.rev (ind_telescope mdecl idecl p.(puinst))) ->
    cumulSpec0 typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) Conv p.(preturn) p'.(preturn)
      (tSort p.(psort)) ->
    (forall Γ' E' a, Red1aOrd.isub Σ (Γ', a) (Γ, tCase ci p y brs0) -> Esub (#|Γ'| - #|Γ|) E E' -> oelt (celt Γ' E' a) g.(ValueTreeMeasure.g_c1)) ->
    (forall Γ' E' a, Red1aOrd.isub Σ (Γ', a) (Γ, tCase ci p' y' brs0') -> Esub (#|Γ'| - #|Γ|) E E' -> oelt (celt Γ' E' a) g.(ValueTreeMeasure.g_c2)) ->
    CD (vbranches_t otree U oracle m P Γv ci p.(puinst) rawmd rawid.(Ast.Env.ind_ctors) pars pred 0 bvs1 bvs2) /\
    (tres (vbranches_t otree U oracle m P Γv ci p.(puinst) rawmd rawid.(Ast.Env.ind_ctors) pars pred 0 bvs1 bvs2) (Some true) ->
     ∥ ∑ typs, cumul_branches (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A) Γ p brs0 brs0' typs ∥).

(** [branches_hyp] (the tree [ValueDriverSoundE.vbranches_sound] with its domain), from [pred_lift_hyp] ([pred_lift]). *)
Lemma branches_ok g m : IHat g -> pred_lift_hyp -> branches_hyp g m.
Proof.
  intros IH PL c Γ E Γv ci p p' y y' brs0 brs0' B B' mdecl idecl rawmd rawid pars inv pred bvs1 pars' inv' pred' bvs2
    hI hc left right declared lookup nolets hcase1 hcase2 instances sorts arguments returns B1 B2.
  pose proof (ValueTreeTotal.it_E _ _ _ _ _ _ _ _ _ _ _ _ _ _ hI) as hE.
  pose proof hc as (lenv & cok & _).
  pose proof HS as (_ & _ & translated).
  destruct (StagedAgree.agree_declared_inductive_sum wfΣ translated declared)
    as [[rmd [rid [[block body] lookup']]]|pending]; [|StagedAgree.agree_pending_contra pending].
  rewrite lookup' in lookup. injection lookup as -> ->.
  apply andb_true_iff in nolets as [nolets0 haa]. apply andb_true_iff in nolets0 as [nlp nli].
  assert (hpa : assumption_context mdecl.(ind_params)).
  { apply ValueTreeLazy.NL.V.SD.vno_lets_trans.
    rewrite <- (TemplateConversionFoundations.TemplateConversionCase.template_translated_parameters _ _ _ block). exact nlp. }
  assert (hia : assumption_context idecl.(ind_indices)).
  { apply ValueTreeLazy.NL.V.SD.vno_lets_trans.
    rewrite <- (TemplateConversionFoundations.TemplateConversionCase.template_translated_indices _ _ _ _ _ _ body). exact nli. }
  destruct (PCUICConversionCongruence.case_node_data (sq wfΣ) declared (sq left)) as [[hret [hc0 [side branches]]]].
  destruct (PCUICConversionCongruence.case_node_data (sq wfΣ) declared (sq right)) as [[hret' [hc0' [side' branches']]]].
  destruct (PCUICConversionCongruence.case_branches_declared declared
    (PCUICConversionCongruence.case_branches_judgements (sq branches))) as [judges].
  destruct (PCUICConversionCongruence.case_branches_judgements (sq branches')) as [judges'].
  pose proof (relevant := TemplateConversionAgreements.TemplateConversionCasePositive.template_case_branch_relevance side).
  pose proof (ctors := TemplateConversionFoundations.TemplateConversionEnvironment.template_translated_inductive_constructors _ _ _ _ _ _ body).
  rewrite ctors in haa |- *.
  pose proof hcase1 as (_ & _ & _ & len1 & hbrs1 & _).
  pose proof hcase2 as (_ & _ & _ & len2 & hbrs2 & _).
  set (trc := trans_constructor_body ci.(ci_ind).(inductive_mind) #|mdecl.(ind_bodies)| #|mdecl.(ind_params)|
    (Instance.of_level_instance (abstract_instance mdecl.(ind_universes)))) in *.
  set (pc := case_predicate_context ci.(ci_ind) mdecl idecl p) in *.
  set (pc' := case_predicate_context ci.(ci_ind) mdecl idecl p') in *.
  assert (walk : forall k ctors0 bs bs' vs1 vs2,
    All2i (PCUICConversionCongruence.branch_declared (Σ := Σ) Γ ci mdecl idecl p p.(psort) (case_motive pc p)) k ctors0 bs ->
    All2i (PCUICConversionCongruence.branch_judgement (Σ := Σ) Γ ci mdecl idecl p' p'.(psort) (case_motive pc' p')) k ctors0 bs' ->
    #|vs1| = #|bs| -> #|vs2| = #|bs'| ->
    (forall i names b br cdecl, nth_error vs1 i = Some (names, b) -> nth_error bs i = Some br ->
      nth_error ctors0 i = Some cdecl -> names = map decl_name br.(bcontext) /\
      clos_wit (Σ := Σ) Q wit Γ
        (case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl) b br.(bbody)) ->
    (forall i names b br cdecl, nth_error vs2 i = Some (names, b) -> nth_error bs' i = Some br ->
      nth_error ctors0 i = Some cdecl -> names = map decl_name br.(bcontext) /\
      clos_wit (Σ := Σ) Q wit Γ
        (case_branch_context ci.(ci_ind) mdecl p' (forget_types br.(bcontext)) cdecl) b br.(bbody)) ->
    (forall i br cdecl, nth_error bs i = Some br -> nth_error ctors0 i = Some cdecl -> forall E',
      Esub (#|Γ ,,, case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl| - #|Γ|) E E' ->
      oelt (celt (Γ ,,, case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl) E' br.(bbody))
        g.(ValueTreeMeasure.g_c1)) ->
    (forall i br cdecl, nth_error bs' i = Some br -> nth_error ctors0 i = Some cdecl -> forall E',
      Esub (#|Γ ,,, case_branch_context ci.(ci_ind) mdecl p' (forget_types br.(bcontext)) cdecl| - #|Γ|) E E' ->
      oelt (celt (Γ ,,, case_branch_context ci.(ci_ind) mdecl p' (forget_types br.(bcontext)) cdecl) E' br.(bbody))
        g.(ValueTreeMeasure.g_c2)) ->
    CD (vbranches_t otree U oracle m P Γv ci p.(puinst) rawmd (map trc idecl.(ind_ctors)) pars pred k vs1 vs2) /\
    (tres (vbranches_t otree U oracle m P Γv ci p.(puinst) rawmd (map trc idecl.(ind_ctors)) pars pred k vs1 vs2) (Some true) ->
     ∥ ∑ typs, cumul_branches (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A) Γ p bs bs' typs ∥)).
  { intros k ctors0 bs bs' vs1 vs2 jl.
    induction jl as [|k cd br ctors0 bs judge tail ih] in bs', vs1, vs2 |- *; intros jr l1 l2 h1 h2 b1 b2.
    - inversion jr; subst. destruct vs1; [|discriminate l1]. destruct vs2; [|discriminate l2].
      split; [exact I|]. intros _. apply sq. exists []. constructor.
    - inversion jr as [|? br' ? bs'0 jright jr']; subst. destruct judge as [hd jleft].
      destruct vs1 as [|[names b1v] vs1]; [discriminate l1|].
      destruct vs2 as [|[names2 b2v] vs2]; [discriminate l2|].
      cbn [vbranches_t]. rewrite nth_error_map. pose proof (proj2 hd) as hk. cbn [snd] in hk. rewrite hk. cbn [option_map].
      destruct (h1 0 names b1v br cd eq_refl eq_refl eq_refl) as [enames cl1].
      destruct (h2 0 names2 b2v br' cd eq_refl eq_refl eq_refl) as [_ cl2].
      rewrite enames.
      assert (haak : assumption_context cd.(cstr_args)).
      { apply (ValueTreeLazy.NL.V.SE.cstr_args_no_lets ci.(ci_ind).(inductive_mind) #|mdecl.(ind_bodies)| #|mdecl.(ind_params)|
          (Instance.of_level_instance (abstract_instance mdecl.(ind_universes)))).
        apply (proj1 (forallb_forall _ _) haa). apply in_map. exact (nth_error_In _ _ (proj2 hd)). }
      destruct (vbranch_type_cd (ck := k) (br := br) PL hc left hd block jleft.1 hpa hia haak hcase1) as [DT RT].
      cbn zeta in DT, RT.
      set (cbty := case_branch_type ci.(ci_ind) mdecl idecl p br (case_motive pc p) k cd) in *.
      set (cbty' := case_branch_type ci.(ci_ind) mdecl idecl p' br' (case_motive pc' p') k cd) in *.
      destruct jleft as [alphaL [wfL [tyL sortL]]].
      destruct jright as [alphaR [wfR [tyR sortR]]].
      assert (e1 : case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cd = cbty.1)
        by (unfold cbty; rewrite case_branch_type_fst; reflexivity).
      assert (e2 : case_branch_context ci.(ci_ind) mdecl p' (forget_types br'.(bcontext)) cd = cbty'.1)
        by (unfold cbty'; rewrite case_branch_type_fst; reflexivity).
      rewrite e1 in cl1. rewrite e2 in cl2.
      pose proof (b1h := b1 0 br cd eq_refl eq_refl). pose proof (b2h := b2 0 br' cd eq_refl eq_refl).
      rewrite e1 in b1h. rewrite e2 in b2h.
      assert (acb : assumption_context cbty.1).
      { unfold cbty. rewrite case_branch_type_fst, (PCUICRenameTyp.case_branch_context_eq alphaL).
        unfold inst_case_branch_context, inst_case_context.
        apply PCUICCaseInstantiation.assumption_context_subst_ctx. apply PCUICProjectionConversion.projection_assumption_context_instance.
        apply (ValueTreeLazy.NL.V.SD.assumption_context_alpha alphaL). unfold cstr_branch_context.
        rewrite (PCUICSigmaCalculus.expand_lets_ctx_assumption_context _ _ hpa). exact haak. }
      assert (acb' : assumption_context cbty'.1).
      { unfold cbty'. rewrite case_branch_type_fst, (PCUICRenameTyp.case_branch_context_eq alphaR).
        unfold inst_case_branch_context, inst_case_context.
        apply PCUICCaseInstantiation.assumption_context_subst_ctx. apply PCUICProjectionConversion.projection_assumption_context_instance.
        apply (ValueTreeLazy.NL.V.SD.assumption_context_alpha alphaR). unfold cstr_branch_context.
        rewrite (PCUICSigmaCalculus.expand_lets_ctx_assumption_context _ _ hpa). exact haak. }
      pose proof (as1 := ValueTreeLazy.NL.V.SD.assumptions_of_assumption_context _ acb).
      pose proof (as2 := ValueTreeLazy.NL.V.SD.assumptions_of_assumption_context _ acb').
      assert (lcb : #|cbty.1| = #|cbty'.1|).
      { unfold cbty, cbty'. rewrite !case_branch_type_fst, (PCUICRenameTyp.case_branch_context_eq alphaL),
          (PCUICRenameTyp.case_branch_context_eq alphaR), !inst_case_branch_context_length, (All2_length alphaL), (All2_length alphaR).
        reflexivity. }
      destruct (PCUICConversionCongruence.case_branch_ctx_conv (sq wfΣ) instances hd (sq alphaL) (sq alphaR) (sq wfL) (sq wfR)
        (sq left) (sq right) (sq arguments)) as [cc].
      destruct (PCUICConversionCongruence.branch_body_moved_dep (sq wfΣ) (sq hInj) (sq (lazy_heads _)) instances sorts (sq hd) (sq left) (sq right)
        (sq arguments) (sq returns) (sq (alphaL, (wfL, (tyL, sortL)))) (sq (alphaR, (wfR, (tyR, sortR)))) (sq tyR)) as [moved].
      destruct (proj2 cl1 as1 wfL (ex_intro _ _ (sq tyL))) as [D1 R1].
      destruct (proj2 cl2 as2 wfR (ex_intro _ _ (sq tyR))) as [D2 R2].
      assert (ex : forall tys, crel (tys ++ Γv) (Γ ,,, cbty.1) ->
        map (fun j => pfresh P (#|Γv| + j)) (seq 0 #|tys|) = vfresh_args Q #|Γ| cbty.1).
      { intros tys (l' & _). unfold vfresh_args. rewrite lenv. f_equal. f_equal.
        rewrite !length_app, app_context_length in l'. lia. }
      assert (ex' : vfresh_args Q #|Γ| cbty.1 = vfresh_args Q #|Γ| cbty'.1) by (unfold vfresh_args; rewrite lcb; reflexivity).
      pose proof (hE1 := ValueTreeTotal.eassum_shift E Γ cbty.1 hE).
      pose proof (hE2 := ValueTreeTotal.eassum_shift E Γ cbty'.1 hE).
      (* one step: the child's domain and verdict *)
      assert (STEP : forall tys vty, tres (vbranch_type_t otree P #|Γv| ci p.(puinst) rawmd (trc cd) k pars pred
            (map decl_name br.(bcontext))) (Some (tys, vty)) ->
        forall v1 v2, G (Capply P b1v (vfresh_args Q #|Γ| cbty.1)) (Some v1) ->
        G (Capply P b2v (vfresh_args Q #|Γ| cbty.1)) (Some v2) ->
        Dom (Cdr U oracle m P (Dcompare (tys ++ Γv) vty (TemplateConversion.template_relevance_sort ci.(ci_relevance)) v1 v2)) /\
        (G (Cdr U oracle m P (Dcompare (tys ++ Γv) vty (TemplateConversion.template_relevance_sort ci.(ci_relevance)) v1 v2)) (Some true) ->
          ∥ cumul_branch (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A) Γ p br br' cbty.2 ∥)).
      { intros tys vty ht v1 v2 g1 g2.
        destruct (RT tys vty ht) as [hcb (ur & hur & [cur])].
        destruct (R1 v1 g1) as (u1 & hu1 & ru1). rewrite ex' in g2. destruct (R2 v2 g2) as (u2 & hu2 & ru2).
        pose proof hcb as (_ & cokb & _).
        assert (hu2' : wit (Γ ,,, cbty.1) v2 u2).
        { refine (wit_conv_ctx cc wfL cokb _ hu2). rewrite !app_context_length, e1, e2, lcb. reflexivity. }
        destruct (conv_rred tyL ru1) as [cu1].
        destruct (conv_rred tyR ru2) as [cu2].
        pose proof (cu2' := conv_retarget (PCUICContextConversionTyp.context_conversion_cumulSpec0 (wfΣ := wfΣ) cc wfL cu2) moved).
        pose proof (tur := (cumul_typing wfΣ _ Conv _ _ _ cur).2).
        pose proof (tu1 := ValueTreeLazy.NL.V.D.typing_conv_type wfΣ (cumul_typing wfΣ _ Conv _ _ _ cu1).2 cur).
        pose proof (tu2 := ValueTreeLazy.NL.V.D.typing_conv_type wfΣ (cumul_typing wfΣ _ Conv _ _ _ cu2').2 cur).
        pose proof (L1 := ValueTreeTotal.oele_lt_lt _ _ _ (rred_oele_c hE1
          ltac:(constructor; eexists; exact tyL) ru1) (b1h (Red1aOrdK.Eshift #|cbty.1| E) (Esub_app Γ cbty.1 E))).
        pose proof (L2 := ValueTreeTotal.oele_lt_lt _ _ _
          (ValueTreeMeasure.oele_trans _ _ _ (cel_retype_app Γ cbty'.1 cbty.1 _ u2 cc wfL (wit_typed _ _ _ hu2') (eq_sym lcb) acb' acb)
            (rred_oele_c hE2 ltac:(constructor; eexists; exact tyR) ru2))
          (b2h (Red1aOrdK.Eshift #|cbty'.1| E) (Esub_app Γ cbty'.1 E))).
        rewrite <- lcb in L2.
        destruct (child (E' := Red1aOrdK.Eshift #|cbty.1| E) IH (ValueTreeTotal.edge_strict_compare wfΣ hNorm hInj hComparison sn wit wit_typed
          case_below blk_below case_lets (tys ++ Γv) vty (TemplateConversion.template_relevance_sort ci.(ci_relevance)) v1 v2 (Γ ,,, cbty.1)
          (Red1aOrdK.Eshift #|cbty.1| E) ur u1 u2 hI hE1 hur hu1 hu2'
          (conj (ValueTreeMeasure.oelt_oele _ _ L1) (conj (ValueTreeMeasure.oelt_oele _ _ L2) (or_introl L1))))
          (conj hcb (ex_intro _ ur (ex_intro _ p.(psort) (conj hur (conj (sq tur) (conj relevant
            (conj (fun r hr => wit_typing hu1 tu1 hr) (fun r hr => wit_typing hu2' tu2 hr))))))))) as [DC _].
        split; [exact DC|]. intros hv.
        destruct (H_vc m (tys ++ Γv) (Γ ,,, cbty.1) vty _ v1 v2 ur _ u1 u2 hcb hur tur relevant hu1 hu2' tu1 tu2 hv) as [c12].
        pose proof (tu1' := (cumul_typing wfΣ _ Conv _ _ _ cu1).2).
        pose proof (whole := ValueTreeLazy.NL.V.D.value_trans_chain wfΣ cu1 (ValueTreeLazy.NL.V.D.value_trans_chain wfΣ
          (conv_retarget c12 tu1') (cumul_Sym _ _ _ Conv _ _ _ cu2'))).
        exact (PCUICConversionCongruence.branch_comparison_alpha (sq whole) (sq alphaL) (sq alphaR)). }
      assert (TL := ih bs'0 vs1 vs2 jr' ltac:(cbn in l1; lia) ltac:(cbn in l2; lia)
        (fun i => h1 (S i)) (fun i => h2 (S i)) (fun i => b1 (S i)) (fun i => b2 (S i))).
      destruct TL as [DTL RTL].
      split.
      + apply cd_bindO; [exact DT|]. intros [tys vty] ht. pose proof (RT tys vty ht) as [hcb _].
        cbv zeta. change (ot_fresh otree P) with (pfresh P). rewrite (ex tys hcb).
        apply cd_applyT; [exact D1|]. intros v1 g1. apply cd_applyT; [rewrite ex'; exact D2|]. intros v2 g2.
        apply cd_andT; [apply cd_callR; exact (proj1 (STEP tys vty ht v1 v2 g1 g2))|]. intros _. exact DTL.
      + intros h. destruct (tres_bindO _ _ _ h) as ([tys vty] & ht & h').
        pose proof (RT tys vty ht) as [hcb _]. cbv zeta in h'. change (ot_fresh otree P) with (pfresh P) in h'.
        rewrite (ex tys hcb) in h'.
        destruct (tres_applyT_some _ _ _ _ _ h') as (v1 & g1 & h'').
        destruct (tres_applyT_some _ _ _ _ _ h'') as (v2 & g2 & h3).
        destruct (tres_andT_true _ _ h3) as [hc12 hrest].
        destruct (proj2 (STEP tys vty ht v1 v2 g1 g2) (tres_callR m (Dcompare (tys ++ Γv) vty (TemplateConversion.template_relevance_sort ci.(ci_relevance)) v1 v2) _ hc12)) as [entry].
        destruct (RTL hrest) as [[typs rest]].
        apply sq. exists (cbty.2 :: typs). constructor; assumption. }
  assert (BB1 : forall i br cdecl, nth_error brs0 i = Some br -> nth_error idecl.(ind_ctors) i = Some cdecl -> forall E',
      Esub (#|Γ ,,, case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl| - #|Γ|) E E' ->
      oelt (celt (Γ ,,, case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl) E' br.(bbody))
        g.(ValueTreeMeasure.g_c1)).
  { intros i br cdecl e1 e2 E' hE'. exact (B1 _ E' _ (Red1aOrd.is_case_br Σ Γ ci mdecl idecl p y brs0 i br cdecl declared e1 e2) hE'). }
  assert (BB2 : forall i br cdecl, nth_error brs0' i = Some br -> nth_error idecl.(ind_ctors) i = Some cdecl -> forall E',
      Esub (#|Γ ,,, case_branch_context ci.(ci_ind) mdecl p' (forget_types br.(bcontext)) cdecl| - #|Γ|) E E' ->
      oelt (celt (Γ ,,, case_branch_context ci.(ci_ind) mdecl p' (forget_types br.(bcontext)) cdecl) E' br.(bbody))
        g.(ValueTreeMeasure.g_c2)).
  { intros i br cdecl e1 e2 E' hE'. exact (B2 _ E' _ (Red1aOrd.is_case_br Σ Γ ci mdecl idecl p' y' brs0' i br cdecl declared e1 e2) hE'). }
  exact (walk 0 _ _ _ _ _ judges judges' len1 len2 hbrs1 hbrs2 BB1 BB2).
Qed.

(** The verdict half of [branches_ok] (no measure, no induction hypothesis): an accepted [vbranches_t] run
    converts the branches of ANY two typed nodes with the run's values (urp-u7f3t, FINDING 2′: the children run
    on [case_below]'s nodes, the verdict is read on [frames_pre]'s). *)
Lemma branches_post m : pred_lift_hyp ->
  forall Γ Γv ci p p' y y' brs0 brs0' B B' mdecl idecl rawmd rawid pars inv pred bvs1 pars' inv' pred' bvs2,
    crel Γv Γ ->
    typing Σ Γ (tCase ci p y brs0) B -> typing Σ Γ (tCase ci p' y' brs0') B' ->
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    TemplateConversion.template_inductive declarations ci.(ci_ind) = Some (rawmd, rawid) ->
    vno_lets rawmd.(Ast.Env.ind_params) && vno_lets rawid.(Ast.Env.ind_indices)
      && forallb (fun cd => vno_lets cd.(Ast.Env.cstr_args)) rawid.(Ast.Env.ind_ctors) = true ->
    rcase_of (Σ := Σ) (declarations := declarations) Q wit Γ ci p brs0 mdecl idecl pars inv pred bvs1 ->
    rcase_of (Σ := Σ) (declarations := declarations) Q wit Γ ci p' brs0' mdecl idecl pars' inv' pred' bvs2 ->
    PCUICEquality.cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst) ->
    compare_sort Σ Conv p.(psort) p'.(psort) ->
    cumul_ctx_inst (PCUICCtxInst.typed_cumul (Σ := Σ)) Γ (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
      (List.rev (ind_telescope mdecl idecl p.(puinst))) ->
    cumulSpec0 typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) Conv p.(preturn) p'.(preturn)
      (tSort p.(psort)) ->
    tres (vbranches_t otree U oracle m P Γv ci p.(puinst) rawmd rawid.(Ast.Env.ind_ctors) pars pred 0 bvs1 bvs2) (Some true) ->
    ∥ ∑ typs, cumul_branches (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A) Γ p brs0 brs0' typs ∥.
Proof.
  intros PL Γ Γv ci p p' y y' brs0 brs0' B B' mdecl idecl rawmd rawid pars inv pred bvs1 pars' inv' pred' bvs2
    hc left right declared lookup nolets hcase1 hcase2 instances sorts arguments returns.
  pose proof hc as (lenv & cok & _).
  pose proof HS as (_ & _ & translated).
  destruct (StagedAgree.agree_declared_inductive_sum wfΣ translated declared)
    as [[rmd [rid [[block body] lookup']]]|pending]; [|StagedAgree.agree_pending_contra pending].
  rewrite lookup' in lookup. injection lookup as -> ->.
  apply andb_true_iff in nolets as [nolets0 haa]. apply andb_true_iff in nolets0 as [nlp nli].
  assert (hpa : assumption_context mdecl.(ind_params)).
  { apply ValueTreeLazy.NL.V.SD.vno_lets_trans.
    rewrite <- (TemplateConversionFoundations.TemplateConversionCase.template_translated_parameters _ _ _ block). exact nlp. }
  assert (hia : assumption_context idecl.(ind_indices)).
  { apply ValueTreeLazy.NL.V.SD.vno_lets_trans.
    rewrite <- (TemplateConversionFoundations.TemplateConversionCase.template_translated_indices _ _ _ _ _ _ body). exact nli. }
  destruct (PCUICConversionCongruence.case_node_data (sq wfΣ) declared (sq left)) as [[hret [hc0 [side branches]]]].
  destruct (PCUICConversionCongruence.case_node_data (sq wfΣ) declared (sq right)) as [[hret' [hc0' [side' branches']]]].
  destruct (PCUICConversionCongruence.case_branches_declared declared
    (PCUICConversionCongruence.case_branches_judgements (sq branches))) as [judges].
  destruct (PCUICConversionCongruence.case_branches_judgements (sq branches')) as [judges'].
  pose proof (relevant := TemplateConversionAgreements.TemplateConversionCasePositive.template_case_branch_relevance side).
  pose proof (ctors := TemplateConversionFoundations.TemplateConversionEnvironment.template_translated_inductive_constructors _ _ _ _ _ _ body).
  rewrite ctors in haa |- *.
  pose proof hcase1 as (_ & _ & _ & len1 & hbrs1 & _).
  pose proof hcase2 as (_ & _ & _ & len2 & hbrs2 & _).
  set (trc := trans_constructor_body ci.(ci_ind).(inductive_mind) #|mdecl.(ind_bodies)| #|mdecl.(ind_params)|
    (Instance.of_level_instance (abstract_instance mdecl.(ind_universes)))) in *.
  set (pc := case_predicate_context ci.(ci_ind) mdecl idecl p) in *.
  set (pc' := case_predicate_context ci.(ci_ind) mdecl idecl p') in *.
  assert (walk : forall k ctors0 bs bs' vs1 vs2,
    All2i (PCUICConversionCongruence.branch_declared (Σ := Σ) Γ ci mdecl idecl p p.(psort) (case_motive pc p)) k ctors0 bs ->
    All2i (PCUICConversionCongruence.branch_judgement (Σ := Σ) Γ ci mdecl idecl p' p'.(psort) (case_motive pc' p')) k ctors0 bs' ->
    #|vs1| = #|bs| -> #|vs2| = #|bs'| ->
    (forall i names b br cdecl, nth_error vs1 i = Some (names, b) -> nth_error bs i = Some br ->
      nth_error ctors0 i = Some cdecl -> names = map decl_name br.(bcontext) /\
      clos_wit (Σ := Σ) Q wit Γ
        (case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl) b br.(bbody)) ->
    (forall i names b br cdecl, nth_error vs2 i = Some (names, b) -> nth_error bs' i = Some br ->
      nth_error ctors0 i = Some cdecl -> names = map decl_name br.(bcontext) /\
      clos_wit (Σ := Σ) Q wit Γ
        (case_branch_context ci.(ci_ind) mdecl p' (forget_types br.(bcontext)) cdecl) b br.(bbody)) ->
    (tres (vbranches_t otree U oracle m P Γv ci p.(puinst) rawmd (map trc idecl.(ind_ctors)) pars pred k vs1 vs2) (Some true) ->
     ∥ ∑ typs, cumul_branches (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A) Γ p bs bs' typs ∥)).
  { intros k ctors0 bs bs' vs1 vs2 jl.
    induction jl as [|k cd br ctors0 bs judge tail ih] in bs', vs1, vs2 |- *; intros jr l1 l2 h1 h2.
    - inversion jr; subst. destruct vs1; [|discriminate l1]. destruct vs2; [|discriminate l2].
      intros _. apply sq. exists []. constructor.
    - inversion jr as [|? br' ? bs'0 jright jr']; subst. destruct judge as [hd jleft].
      destruct vs1 as [|[names b1v] vs1]; [discriminate l1|].
      destruct vs2 as [|[names2 b2v] vs2]; [discriminate l2|].
      cbn [vbranches_t]. rewrite nth_error_map. pose proof (proj2 hd) as hk. cbn [snd] in hk. rewrite hk. cbn [option_map].
      destruct (h1 0 names b1v br cd eq_refl eq_refl eq_refl) as [enames cl1].
      destruct (h2 0 names2 b2v br' cd eq_refl eq_refl eq_refl) as [_ cl2].
      rewrite enames.
      assert (haak : assumption_context cd.(cstr_args)).
      { apply (ValueTreeLazy.NL.V.SE.cstr_args_no_lets ci.(ci_ind).(inductive_mind) #|mdecl.(ind_bodies)| #|mdecl.(ind_params)|
          (Instance.of_level_instance (abstract_instance mdecl.(ind_universes)))).
        apply (proj1 (forallb_forall _ _) haa). apply in_map. exact (nth_error_In _ _ (proj2 hd)). }
      destruct (vbranch_type_cd (ck := k) (br := br) PL hc left hd block jleft.1 hpa hia haak hcase1) as [DT RT].
      cbn zeta in DT, RT.
      set (cbty := case_branch_type ci.(ci_ind) mdecl idecl p br (case_motive pc p) k cd) in *.
      set (cbty' := case_branch_type ci.(ci_ind) mdecl idecl p' br' (case_motive pc' p') k cd) in *.
      destruct jleft as [alphaL [wfL [tyL sortL]]].
      destruct jright as [alphaR [wfR [tyR sortR]]].
      assert (e1 : case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cd = cbty.1)
        by (unfold cbty; rewrite case_branch_type_fst; reflexivity).
      assert (e2 : case_branch_context ci.(ci_ind) mdecl p' (forget_types br'.(bcontext)) cd = cbty'.1)
        by (unfold cbty'; rewrite case_branch_type_fst; reflexivity).
      rewrite e1 in cl1. rewrite e2 in cl2.
      assert (acb : assumption_context cbty.1).
      { unfold cbty. rewrite case_branch_type_fst, (PCUICRenameTyp.case_branch_context_eq alphaL).
        unfold inst_case_branch_context, inst_case_context.
        apply PCUICCaseInstantiation.assumption_context_subst_ctx. apply PCUICProjectionConversion.projection_assumption_context_instance.
        apply (ValueTreeLazy.NL.V.SD.assumption_context_alpha alphaL). unfold cstr_branch_context.
        rewrite (PCUICSigmaCalculus.expand_lets_ctx_assumption_context _ _ hpa). exact haak. }
      assert (acb' : assumption_context cbty'.1).
      { unfold cbty'. rewrite case_branch_type_fst, (PCUICRenameTyp.case_branch_context_eq alphaR).
        unfold inst_case_branch_context, inst_case_context.
        apply PCUICCaseInstantiation.assumption_context_subst_ctx. apply PCUICProjectionConversion.projection_assumption_context_instance.
        apply (ValueTreeLazy.NL.V.SD.assumption_context_alpha alphaR). unfold cstr_branch_context.
        rewrite (PCUICSigmaCalculus.expand_lets_ctx_assumption_context _ _ hpa). exact haak. }
      pose proof (as1 := ValueTreeLazy.NL.V.SD.assumptions_of_assumption_context _ acb).
      pose proof (as2 := ValueTreeLazy.NL.V.SD.assumptions_of_assumption_context _ acb').
      assert (lcb : #|cbty.1| = #|cbty'.1|).
      { unfold cbty, cbty'. rewrite !case_branch_type_fst, (PCUICRenameTyp.case_branch_context_eq alphaL),
          (PCUICRenameTyp.case_branch_context_eq alphaR), !inst_case_branch_context_length, (All2_length alphaL), (All2_length alphaR).
        reflexivity. }
      destruct (PCUICConversionCongruence.case_branch_ctx_conv (sq wfΣ) instances hd (sq alphaL) (sq alphaR) (sq wfL) (sq wfR)
        (sq left) (sq right) (sq arguments)) as [cc].
      destruct (PCUICConversionCongruence.branch_body_moved_dep (sq wfΣ) (sq hInj) (sq (lazy_heads _)) instances sorts (sq hd) (sq left) (sq right)
        (sq arguments) (sq returns) (sq (alphaL, (wfL, (tyL, sortL)))) (sq (alphaR, (wfR, (tyR, sortR)))) (sq tyR)) as [moved].
      destruct (proj2 cl1 as1 wfL (ex_intro _ _ (sq tyL))) as [D1 R1].
      destruct (proj2 cl2 as2 wfR (ex_intro _ _ (sq tyR))) as [D2 R2].
      assert (ex : forall tys, crel (tys ++ Γv) (Γ ,,, cbty.1) ->
        map (fun j => pfresh P (#|Γv| + j)) (seq 0 #|tys|) = vfresh_args Q #|Γ| cbty.1).
      { intros tys (l' & _). unfold vfresh_args. rewrite lenv. f_equal. f_equal.
        rewrite !length_app, app_context_length in l'. lia. }
      assert (ex' : vfresh_args Q #|Γ| cbty.1 = vfresh_args Q #|Γ| cbty'.1) by (unfold vfresh_args; rewrite lcb; reflexivity).
      (* one step: the child's domain and verdict *)
      assert (STEP : forall tys vty, tres (vbranch_type_t otree P #|Γv| ci p.(puinst) rawmd (trc cd) k pars pred
            (map decl_name br.(bcontext))) (Some (tys, vty)) ->
        forall v1 v2, G (Capply P b1v (vfresh_args Q #|Γ| cbty.1)) (Some v1) ->
        G (Capply P b2v (vfresh_args Q #|Γ| cbty.1)) (Some v2) ->
        (G (Cdr U oracle m P (Dcompare (tys ++ Γv) vty (TemplateConversion.template_relevance_sort ci.(ci_relevance)) v1 v2)) (Some true) ->
          ∥ cumul_branch (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A) Γ p br br' cbty.2 ∥)).
      { intros tys vty ht v1 v2 g1 g2.
        destruct (RT tys vty ht) as [hcb (ur & hur & [cur])].
        destruct (R1 v1 g1) as (u1 & hu1 & ru1). rewrite ex' in g2. destruct (R2 v2 g2) as (u2 & hu2 & ru2).
        pose proof hcb as (_ & cokb & _).
        assert (hu2' : wit (Γ ,,, cbty.1) v2 u2).
        { refine (wit_conv_ctx cc wfL cokb _ hu2). rewrite !app_context_length, e1, e2, lcb. reflexivity. }
        destruct (conv_rred tyL ru1) as [cu1].
        destruct (conv_rred tyR ru2) as [cu2].
        pose proof (cu2' := conv_retarget (PCUICContextConversionTyp.context_conversion_cumulSpec0 (wfΣ := wfΣ) cc wfL cu2) moved).
        pose proof (tur := (cumul_typing wfΣ _ Conv _ _ _ cur).2).
        pose proof (tu1 := ValueTreeLazy.NL.V.D.typing_conv_type wfΣ (cumul_typing wfΣ _ Conv _ _ _ cu1).2 cur).
        pose proof (tu2 := ValueTreeLazy.NL.V.D.typing_conv_type wfΣ (cumul_typing wfΣ _ Conv _ _ _ cu2').2 cur).
        intros hv.
        destruct (H_vc m (tys ++ Γv) (Γ ,,, cbty.1) vty _ v1 v2 ur _ u1 u2 hcb hur tur relevant hu1 hu2' tu1 tu2 hv) as [c12].
        pose proof (tu1' := (cumul_typing wfΣ _ Conv _ _ _ cu1).2).
        pose proof (whole := ValueTreeLazy.NL.V.D.value_trans_chain wfΣ cu1 (ValueTreeLazy.NL.V.D.value_trans_chain wfΣ
          (conv_retarget c12 tu1') (cumul_Sym _ _ _ Conv _ _ _ cu2'))).
        exact (PCUICConversionCongruence.branch_comparison_alpha (sq whole) (sq alphaL) (sq alphaR)). }
      assert (RTL := ih bs'0 vs1 vs2 jr' ltac:(cbn in l1; lia) ltac:(cbn in l2; lia)
        (fun i => h1 (S i)) (fun i => h2 (S i))).
      intros h. destruct (tres_bindO _ _ _ h) as ([tys vty] & ht & h').
        pose proof (RT tys vty ht) as [hcb _]. cbv zeta in h'. change (ot_fresh otree P) with (pfresh P) in h'.
        rewrite (ex tys hcb) in h'.
        destruct (tres_applyT_some _ _ _ _ _ h') as (v1 & g1 & h'').
        destruct (tres_applyT_some _ _ _ _ _ h'') as (v2 & g2 & h3).
        destruct (tres_andT_true _ _ h3) as [hc12 hrest].
        destruct (STEP tys vty ht v1 v2 g1 g2 (tres_callR m (Dcompare (tys ++ Γv) vty (TemplateConversion.template_relevance_sort ci.(ci_relevance)) v1 v2) _ hc12)) as [entry].
        destruct (RTL hrest) as [[typs rest]].
        apply sq. exists (cbty.2 :: typs). constructor; assumption. }
  exact (walk 0 _ _ _ _ _ judges judges' len1 len2 hbrs1 hbrs2).
Qed.

(** ** Case frames ([frames_pc_hyp], urp-u7f3t) *)

Lemma xframes_case_inv {Γ x ci u pars inv pn pred brs K t} :
  xframes_of (Σ := Σ) (declarations := declarations) Q wit Γ x (FCase ci u pars (Some inv) pn pred brs :: K) t ->
  exists p brs0 mdecl idecl, u = p.(puinst) /\ pn = map decl_name p.(pcontext) /\
    declared_inductive Σ ci.(ci_ind) mdecl idecl /\
    rcase_of (Σ := Σ) (declarations := declarations) Q wit Γ ci p brs0 mdecl idecl pars inv pred brs /\
    xframes_of (Σ := Σ) (declarations := declarations) Q wit Γ (tCase ci p x brs0) K t.
Proof. intros h. inversion h; subst. do 4 eexists. eauto 6. Qed.

Lemma vnorm_case_inv (K : list (vframe tvalue)) ci u pars inv pn pred brs K1 :
  vnorm K = FCase ci u pars inv pn pred brs :: K1 ->
  firstn 1 K = [FCase ci u pars inv pn pred brs] /\ vnorm (skipn 1 K) = K1.
Proof.
  destruct K as [|[xs|ci0 u0 pars0 inv0 pn0 pred0 brs0| |] K]; cbn [vnorm]; try discriminate.
  - destruct (vnorm K) as [|[ys| | |] K']; discriminate.
  - intros e. injection e as e1 e2 e3 e4 e5 e6 e7 e8. subst. split; reflexivity.
Qed.

(** The deferred plugs: the [i]-th thunk is the plug of the first [j + i] frames. *)
Lemma mkplugs_nth h K : forall k j pl, tres (mkplugs P h K j k) pl ->
  forall i th, nth_error pl i = Some th -> G (Cplug P (firstn (j + i) K) h) (Thunk.Thunk.force th).
Proof.
  induction k as [|k IH]; intros j pl hp i th e.
  - cbn [mkplugs] in hp. apply tres_ret_inv in hp. subst pl. destruct i; discriminate.
  - cbn [mkplugs] in hp. destruct (tres_lazy_inv _ _ _ _ hp) as (v & hv & hk).
    destruct (tres_bind _ _ _ hk) as (l & hl & hr). apply tres_ret_inv in hr. subst pl.
    destruct i as [|i]; cbn in e.
    + injection e as <-. rewrite Thunk.Thunk.force_pure, Nat.add_0_r. exact hv.
    + rewrite <- Nat.add_succ_comm. exact (IH (S j) l hl i th e).
Qed.

(** A rigid view's head value witnesses the endpoint of the view's frames. *)
Lemma walk_head {Γ r0 h K hv} : rview_of (Σ := Σ) (declarations := declarations) Q wit Γ r0 h K hv ->
  match h with HInd _ _ | HConstruct _ _ _ => False | _ => True end ->
  exists x0 t0, wit Γ hv x0 /\ xframes_of (Σ := Σ) (declarations := declarations) Q wit Γ x0 K t0 /\
    endpoint_ok (Σ := Σ) (declarations := declarations) Q Γ t0.
Proof.
  intros vo hh. destruct h; try contradiction.
  all: first [ destruct (rview_fix_inv vo) as (mfix' & _ & hw & fo & E0); eauto 6
             | destruct (rview_head_inv vo) as (x & _ & (x0 & t0 & hx0 & _ & fo0 & E0) & _); eauto 6 ].
Qed.

(** The verdict of an accepted case-frame pair, read on ANY two typed nodes with the run's values
    ([ValueDriverSoundE.vcase_parts_sound]'s second part, on witnesses): convertible scrutinees give
    convertible cases.  (FINDING 2′: no measure; the run's children ran on other nodes.) *)
Lemma case_pair_verdict m Γv Γ ci p p' a a' brs0 brs0' B B' mdecl idecl rawmd rawid pars inv pred bvs1
  pars' inv' pred' bvs2 ptys q1 q2 :
  pred_lift_hyp -> crel Γv Γ ->
  typing Σ Γ (tCase ci p a brs0) B -> typing Σ Γ (tCase ci p' a' brs0') B' ->
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  TemplateConversion.template_inductive declarations ci.(ci_ind) = Some (rawmd, rawid) ->
  vno_lets rawmd.(Ast.Env.ind_params) && vno_lets rawid.(Ast.Env.ind_indices)
    && forallb (fun cd => vno_lets cd.(Ast.Env.cstr_args)) rawid.(Ast.Env.ind_ctors) = true ->
  rcase_of (Σ := Σ) (declarations := declarations) Q wit Γ ci p brs0 mdecl idecl pars inv pred bvs1 ->
  rcase_of (Σ := Σ) (declarations := declarations) Q wit Γ ci p' brs0' mdecl idecl pars' inv' pred' bvs2 ->
  PCUICEquality.cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst) ->
  tele_post Γ Γv [] (trans_local (List.rev (ind_telescope mdecl idecl p.(puinst))))
    (IjOf (trans_local (List.rev (ind_telescope mdecl idecl p.(puinst))))) 0 (pars ++ inv) (pars' ++ inv') ->
  tres (vpred_types_t otree P #|Γv| ci p.(puinst) rawmd rawid pars (map decl_name p.(pcontext))) (Some ptys) ->
  G (Capply P pred (map (fun j => pfresh P (#|Γv| + j)) (seq 0 #|ptys|))) (Some q1) ->
  G (Capply P pred' (map (fun j => pfresh P (#|Γv| + j)) (seq 0 #|ptys|))) (Some q2) ->
  G (Cdr U oracle m P (Dtypes (ptys ++ Γv) q1 q2)) (Some true) ->
  tres (vbranches_t otree U oracle m P Γv ci p.(puinst) rawmd rawid.(Ast.Env.ind_ctors) pars pred 0 bvs1 bvs2) (Some true) ->
  hconv Γ a a' ->
  ∥ cumulSpec0 typing Σ Γ Conv (tCase ci p a brs0) (tCase ci p' a' brs0') B ∥.
Proof.
  intros PL hc left right hd lookup nolets hcase1 hcase2 same tp hptys hq1 hq2 hret12 hb scr.
  pose proof nolets as nolets0. apply andb_true_iff in nolets0 as [nolets0 _]. apply andb_true_iff in nolets0 as [nlp nli].
  pose proof HS as (_ & _ & translated).
  destruct (StagedAgree.agree_declared_inductive_sum wfΣ translated hd)
    as [[rmd [rid [[block body] lookup']]]|pending]; [|StagedAgree.agree_pending_contra pending].
  assert (hpa : assumption_context mdecl.(ind_params)).
  { apply ValueTreeLazy.NL.V.SD.vno_lets_trans. rewrite lookup' in lookup. injection lookup as -> ->.
    rewrite <- (TemplateConversionFoundations.TemplateConversionCase.template_translated_parameters _ _ _ block). exact nlp. }
  assert (hia : assumption_context idecl.(ind_indices)).
  { apply ValueTreeLazy.NL.V.SD.vno_lets_trans. rewrite lookup' in lookup. injection lookup as -> ->.
    rewrite <- (TemplateConversionFoundations.TemplateConversionCase.template_translated_indices _ _ _ _ _ _ body). exact nli. }
  pose proof hcase1 as (hpars1 & hinv1 & hpc1 & _). pose proof hcase2 as (hpars2 & hinv2 & hpc2 & _).
  destruct (case_tele hc left right hd same hpars1 hinv1 hpars2 hinv2) as [_ tpost]. destruct (tpost tp) as [targs].
  destruct (vpred_types_cd hc left hd lookup nlp nli hpars1) as [_ RP]. pose proof (hcp := RP ptys hptys).
  destruct (case_returns hc left right hd hpa hia same (sq targs) hpc1 hpc2 hcp) as (_ & _ & R12).
  destruct (R12 q1 q2 hq1 hq2) as (z1 & z2 & wz1 & _ & wz2 & _ & (Tz & [tz1]) & conv12).
  destruct (H_vt m (ptys ++ Γv) _ q1 q2 z1 z2 Tz hcp wz1 wz2 tz1 hret12) as [c12].
  destruct (conv12 Tz (sq c12)) as [returns].
  destruct (PCUICConversionCongruence.case_node_data (sq wfΣ) hd (sq left)) as [[hret [hc0 [side hbr]]]].
  destruct (PCUICConversionCongruence.case_node_data (sq wfΣ) hd (sq right)) as [[hret' [hc0' [side' hbr']]]].
  destruct (PCUICConversionCongruence.case_predicate_ctx_conv (sq wfΣ) same hd (sq left) (sq right) (sq targs)) as [ccp].
  pose proof (right_return := PCUICContextConversionTyp.context_conversion_typing (wfΣ := wfΣ) ccp (typing_wf_local hret) hret').
  pose proof (sorts := PCUICNormalComplete.sort_of_type_unique wfΣ hNorm hInj
    (cumul_typing wfΣ _ Conv _ _ _ returns).2 right_return).
  destruct (branches_post m PL Γ Γv ci p p' a a' brs0 brs0' B B' mdecl idecl rawmd rawid pars inv pred bvs1 pars' inv' pred' bvs2
    hc left right hd lookup nolets hcase1 hcase2 same sorts targs returns hb) as [brconv].
  destruct (scr _ _ hc0 hc0') as [scrT].
  destruct (PCUICConversionCongruence.case_frame_conversion (sq wfΣ) same sorts hd (sq left) (sq right) (sq targs)
    (sq scrT) (sq returns) (sq brconv)) as [heads].
  exact (sq (conv_retarget heads left)).
Qed.

(** Two case frames ([vcase_frame_t]; [ValueDriverSoundF.lv_case_frames_step] on witnesses), modulo
    [pred_lift_hyp]: [case_head_cd] without the scrutinee ([cur]/[c] from [frames_pre]); the children run on
    [case_below]'s nodes (the measure), the verdicts are read on [frames_pre]'s ([case_pair_verdict],
    FINDING 2′); the forced plug thunk witnesses a reduct of the view's walked prefix ([H_plug],
    [walk_head]), convertible to the next spine by [walk_link]. *)
Lemma frames_case_cd m Γv w Kw Kr ty cur ci1 u1 pars1 inv1 pn1 pred1 brs1 ci2 u2 pars2 inv2 pn2 pred2 brs2 K1 K2 pl g Γ E :
  IHat g -> pred_lift_hyp ->
  InvT m (Dframes Γv w Kw Kr ty cur (FCase ci1 u1 pars1 (Some inv1) pn1 pred1 brs1 :: K1)
    (FCase ci2 u2 pars2 (Some inv2) pn2 pred2 brs2 :: K2) pl) g Γ E ->
  Ext (Dframes Γv w Kw Kr ty cur (FCase ci1 u1 pars1 (Some inv1) pn1 pred1 brs1 :: K1)
    (FCase ci2 u2 pars2 (Some inv2) pn2 pred2 brs2 :: K2) pl) Γ ->
  CD (drbody otree U oracle m P (Dframes Γv w Kw Kr ty cur (FCase ci1 u1 pars1 (Some inv1) pn1 pred1 brs1 :: K1)
    (FCase ci2 u2 pars2 (Some inv2) pn2 pred2 brs2 :: K2) pl)).
Proof.
  intros IH PL hI hX.
  pose proof hX as [hc (x1 & x2 & F & c & t & u & FP & WK & WL)]. change (crel Γv Γ) in hc.
  pose proof (ValueTreeTotal.it_body _ _ _ _ _ _ _ _ _ _ _ _ _ _ hI) as (_ & _ & fk1 & fk2 & rty & wty).
  pose proof (ValueTreeTotal.it_E _ _ _ _ _ _ _ _ _ _ _ _ _ _ hI) as hE.
  pose proof (wit_rctx wty) as hcw.
  destruct FP as (hF & [x1F] & [agreed] & hcur & [x1c] & fo1 & fo2 & (T & [tT]) & (U' & [uU])).
  destruct (xframes_case_inv fo1) as (p & brs0 & mdecl & idecl & -> & -> & hd & hcase1 & fo1').
  destruct (xframes_case_inv fo2) as (p' & brs0' & mdecl' & idecl' & -> & -> & hd' & hcase2 & fo2').
  cbn [drbody]. unfold vcase_frame_t.
  destruct (eqb ci1 ci2) eqn:eci; [|exact I]. apply ReflectEq.eqb_eq in eci. subst ci2. rename ci1 into ci.
  destruct (PCUICGlobalEnv.declared_inductive_inj
    (PCUICDeclarationTyping.declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (PCUICDeclarationTyping.declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd')) as [e1 e2].
  subst mdecl' idecl'. clear hd'.
  rewrite (vinductive_template Γ _ hcw).
  pose proof HS as (_ & _ & translated).
  destruct (StagedAgree.agree_declared_inductive_sum wfΣ translated hd)
    as [[rawmd [rawid [[block body] lookup']]]|pending];
    [|rewrite (StagedAgree.pending_inductive_none pending); cbv beta iota zeta; exact I].
  rewrite lookup'. cbv beta iota zeta.
  destruct (vno_lets rawmd.(Ast.Env.ind_params) && vno_lets rawid.(Ast.Env.ind_indices)
    && forallb (fun cd => vno_lets cd.(Ast.Env.cstr_args)) rawid.(Ast.Env.ind_ctors)) eqn:nolets; [|exact I].
  pose proof nolets as nolets0. apply andb_true_iff in nolets0 as [nolets0 nla].
  apply andb_true_iff in nolets0 as [nlp nli].
  assert (hpa : assumption_context mdecl.(ind_params)).
  { apply ValueTreeLazy.NL.V.SD.vno_lets_trans.
    rewrite <- (TemplateConversionFoundations.TemplateConversionCase.template_translated_parameters _ _ _ block). exact nlp. }
  assert (hia : assumption_context idecl.(ind_indices)).
  { apply ValueTreeLazy.NL.V.SD.vno_lets_trans.
    rewrite <- (TemplateConversionFoundations.TemplateConversionCase.template_translated_indices _ _ _ _ _ _ body). exact nli. }
  apply cd_andT; [exact I|]. intros hu. apply tres_ret_inv in hu. pose proof (same := hU _ _ hu).
  destruct (xframes_typed fo1' tT) as (X1 & [tx1]). destruct (xframes_typed fo2' uU) as (X2 & [tx2]).
  pose proof hcase1 as (hpars1 & hinv1 & hpc1 & _). pose proof hcase2 as (hpars2 & hinv2 & hpc2 & _).
  destruct (case_tele hc tx1 tx2 hd same hpars1 hinv1 hpars2 hinv2) as [tok tpost].
  destruct (PCUICConversionCongruence.case_node_data (sq wfΣ) hd (sq tx1)) as [[hret [hx1 [side hbr]]]].
  destruct (PCUICConversionCongruence.case_node_data (sq wfΣ) hd (sq tx2)) as [[hret' [hx2 [side' hbr']]]].
  pose proof side as side0. destruct side0 as [_ wfpred cu _ cache _ _ ind_inst _ _ _ _].
  pose proof side' as side1. destruct side1 as [_ wfpred' cu' _ cache' _ _ ind_inst' _ _ _ _].
  (* the [case_below] nodes of the two frames *)
  pose proof (Forall_inv fk1) as fa1. pose proof (Forall_inv_tail fk1) as fk1'.
  pose proof (Forall_inv fk2) as fa2. pose proof (Forall_inv_tail fk2) as fk2'.
  cbn [ValueTreeTotal.frame_ok option_default] in fa1, fa2.
  destruct fa1 as (ap1 & ai1 & cb1). destruct fa2 as (ap2 & ai2 & cb2).
  assert (cl1 : case_lets (FCase ci p.(puinst) pars1 (Some inv1) (map decl_name p.(pcontext)) pred1 brs1) = true).
  { rewrite (case_lets_template Γ _ hcw). cbn [vframe_lets_ok]. rewrite lookup'. exact nolets. }
  assert (cl2 : case_lets (FCase ci p'.(puinst) pars2 (Some inv2) (map decl_name p'.(pcontext)) pred2 brs2) = true).
  { rewrite (case_lets_template Γ _ hcw). cbn [vframe_lets_ok]. rewrite lookup'. exact nolets. }
  destruct (cb1 cl1) as (ci_a & pa & brsa & mda & ida & parsa & inva & preda & brsa' & ya & Ta & eFa & hda & hcasea
    & [tya] & Ba & _).
  injection eFa as ea1 ea2 ea3 ea4 ea5 ea6 ea7. subst ci_a parsa inva preda brsa'.
  destruct (PCUICGlobalEnv.declared_inductive_inj
    (PCUICDeclarationTyping.declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (PCUICDeclarationTyping.declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hda)) as [e1 e2].
  subst mda ida. clear hda.
  destruct (cb2 cl2) as (ci_b & pb & brsb & mdb & idb & parsb & invb & predb & brsb' & yb & Tb & eFb & hdb & hcaseb
    & [tyb] & Bb & _).
  injection eFb as eb1 eb2 eb3 eb4 eb5 eb6 eb7. subst ci_b parsb invb predb brsb'.
  destruct (PCUICGlobalEnv.declared_inductive_inj
    (PCUICDeclarationTyping.declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (PCUICDeclarationTyping.declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hdb)) as [e1 e2].
  subst mdb idb. clear hdb.
  assert (same_ab : PCUICEquality.cmp_universe_instance (compare_universe Σ Conv) pa.(puinst) pb.(puinst))
    by (rewrite <- ea2, <- eb2; exact same).
  pose proof hcasea as (hparsa & hinva & hpca & _). pose proof hcaseb as (hparsb & hinvb & hpcb & _).
  (* the parameters and indices *)
  assert (len : #|pars1 ++ inv1| = #|pars2 ++ inv2|).
  { pose proof (PCUICTyping.ctx_inst_length ind_inst) as l1. pose proof (PCUICTyping.ctx_inst_length ind_inst') as l2.
    unfold ind_telescope in l1, l2. rewrite ?context_assumptions_rev, ?context_assumptions_subst_instance in l1, l2.
    rewrite !length_app, (Forall2_length hpars1), (Forall2_length hinv1), (Forall2_length hpars2), (Forall2_length hinv2).
    rewrite <- !length_app. lia. }
  rewrite (TemplateConversionAgreements.TemplateConversionCaseTelescope.template_inductive_telescope_trans _ _ _ _ _ p.(puinst) block body).
  destruct (child (E' := E) IH (ValueTreeTotal.edge_frames_telescope wfΣ hNorm hInj hComparison sn wit case_below blk_below case_lets
    m Γv w Kw Kr ty cur _ _ pl Γv [] _ _ 0 (pars1 ++ inv1) (pars2 ++ inv2) g Γ E hI
    (ValueTreeTotal.pos_args_Forall2 wit _ _ _ _ _ _ len (proj2 (List.Forall_app _ _ _) (conj ap1 ai1))
      (proj2 (List.Forall_app _ _ _) (conj ap2 ai2)))) (conj hc tok)) as [DT PT].
  apply cd_andT; [apply cd_callR; exact DT|]. intros htel.
  pose proof (tp := PT _ (tres_callR m (Dtelescope Γv [] _ _ 0 (pars1 ++ inv1) (pars2 ++ inv2)) _ htel) eq_refl).
  destruct (tpost tp) as [targs].
  pose proof tp as tpa. rewrite ea2 in tpa.
  destruct (case_tele hc tya tyb hd same_ab hparsa hinva hparsb hinvb) as [_ tposta].
  destruct (tposta tpa) as [targs_ab].
  (* the predicates: domain on the [case_below] nodes *)
  destruct (vpred_types_cd hc tx1 hd lookup' nlp nli hpars1) as [DP RP].
  apply cd_bindO; [exact DP|]. intros ptys hptys. pose proof (hcp := RP ptys hptys).
  destruct (vpred_types_cd hc tya hd lookup' nlp nli hparsa) as [_ RPa].
  assert (hcpa : crel (ptys ++ Γv) (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl pa))
    by (apply RPa; rewrite <- ea2, <- ea5; exact hptys).
  destruct (case_returns hc tx1 tx2 hd hpa hia same (sq targs) hpc1 hpc2 hcp) as (D1 & D2 & _).
  destruct (case_returns hc tya tyb hd hpa hia same_ab (sq targs_ab) hpca hpcb hcpa) as (_ & _ & Ra12).
  apply cd_applyT; [exact D1|]. intros q1 hq1. apply cd_applyT; [exact D2|]. intros q2 hq2.
  destruct (Ra12 q1 q2 hq1 hq2) as (za1 & za2 & wza1 & rza1 & wza2 & rza2 & (Tza & [tza1]) & conva).
  destruct (PCUICConversionCongruence.case_node_data (sq wfΣ) hd (sq tya)) as [[hreta [hcsa [sidea hbra]]]].
  destruct (PCUICConversionCongruence.case_node_data (sq wfΣ) hd (sq tyb)) as [[hretb [hcsb [sideb hbrb]]]].
  pose proof sidea as sa0. destruct sa0 as [_ wfpreda _ _ cachea _ _ _ _ _ _ _].
  pose proof sideb as sb0. destruct sb0 as [_ wfpredb _ _ cacheb _ _ _ _ _ _ _].
  set (pca := case_predicate_context ci.(ci_ind) mdecl idecl pa) in *.
  set (pcb := case_predicate_context ci.(ci_ind) mdecl idecl pb) in *.
  pose proof (apca := ValueTreeLazy.NL.V.SD.assumption_predicate_context ci.(ci_ind) mdecl idecl pa hpa hia).
  pose proof (apcb := ValueTreeLazy.NL.V.SD.assumption_predicate_context ci.(ci_ind) mdecl idecl pb hpa hia).
  assert (lpc : #|pca| = #|pcb|).
  { unfold pca, pcb. rewrite (case_predicate_context_length (ci := ci) wfpreda), (case_predicate_context_length (ci := ci) wfpredb).
    rewrite (All2_length cachea), (All2_length cacheb). reflexivity. }
  pose proof (hE1 := ValueTreeTotal.eassum_shift E Γ pca hE).
  pose proof (hE2 := ValueTreeTotal.eassum_shift E Γ pcb hE).
  pose proof (L1 := ValueTreeTotal.oele_lt_lt _ _ _ (rred_oele_c hE1 ltac:(constructor; eexists; exact hreta) rza1)
    (Ba _ _ _ (Red1aOrd.is_case_ret Σ Γ ci mdecl idecl pa ya brsa hd) (Esub_app Γ pca E))).
  destruct (PCUICConversionCongruence.case_predicate_ctx_conv (sq wfΣ) same_ab hd (sq tya) (sq tyb) (sq targs_ab)) as [ccpa].
  pose proof (L2 := ValueTreeTotal.oele_lt_lt _ _ _
    (ValueTreeMeasure.oele_trans _ _ _ (cel_retype_app Γ pcb pca _ za2 ccpa (typing_wf_local hreta) (wit_typed _ _ _ wza2) (eq_sym lpc) apcb apca)
      (rred_oele_c hE2 ltac:(constructor; eexists; exact hretb) rza2))
    (Bb _ _ _ (Red1aOrd.is_case_ret Σ Γ ci mdecl idecl pb yb brsb hd) (Esub_app Γ pcb E))).
  rewrite <- lpc in L2.
  destruct (child (E' := Red1aOrdK.Eshift #|pca| E) IH (ValueTreeTotal.edge_strict_types wfΣ hNorm hInj hComparison sn wit wit_typed
    case_below blk_below case_lets (ptys ++ Γv) q1 q2 (Γ ,,, pca) (Red1aOrdK.Eshift #|pca| E) za1 za2 hI hE1 wza1 wza2
    (conj (ValueTreeMeasure.oelt_oele _ _ L1) (conj (ValueTreeMeasure.oelt_oele _ _ L2) (or_introl L1))))
    (conj hcpa I)) as [DR _].
  apply cd_andT; [apply cd_callR; exact DR|]. intros hret12.
  pose proof (gret := tres_callR m (Dtypes (ptys ++ Γv) q1 q2) _ hret12).
  (* the branches: domain on the [case_below] nodes *)
  destruct (H_vt m (ptys ++ Γv) _ q1 q2 za1 za2 Tza hcpa wza1 wza2 tza1 gret) as [ca12].
  destruct (conva Tza (sq ca12)) as [returns_ab].
  pose proof (right_return_ab := PCUICContextConversionTyp.context_conversion_typing (wfΣ := wfΣ) ccpa (typing_wf_local hreta) hretb).
  pose proof (sorts_ab := PCUICNormalComplete.sort_of_type_unique wfΣ hNorm hInj
    (cumul_typing wfΣ _ Conv _ _ _ returns_ab).2 right_return_ab).
  destruct (branches_ok g m IH PL _ Γ E Γv ci pa pb ya yb brsa brsb Ta Tb mdecl idecl rawmd rawid pars1 inv1 pred1 brs1
    pars2 inv2 pred2 brs2 hI hc tya tyb hd lookup' nolets hcasea hcaseb same_ab sorts_ab targs_ab returns_ab Ba Bb) as [DB _].
  apply cd_andT; [rewrite ea2; exact DB|]. intros hb.
  (* the verdict on [frames_pre]'s nodes *)
  destruct (case_pair_verdict m Γv Γ ci p p' x1 x2 brs0 brs0' X1 X2 mdecl idecl rawmd rawid pars1 inv1 pred1 brs1
    pars2 inv2 pred2 brs2 ptys q1 q2 PL hc tx1 tx2 hd lookup' nolets hcase1 hcase2 same tp hptys hq1 hq2 gret hb
    (conv_hetero agreed)) as [heads].
  (* the case's type at [cur] *)
  pose proof (x1c' := conv_retarget x1c hx1).
  pose proof (hcc := (cumul_typing wfΣ _ Conv _ _ _ x1c').2).
  pose proof (ctype := PCUICAnnotatedBeta.case_type_scrutinee_conv (wfΣ := wfΣ) hd hret side hx1 hcc x1c').
  pose proof (tcase_c := type_Case Σ Γ ci p c brs0 p.(pindices) p.(psort) mdecl idecl hd hret hcc side hbr
    (cumul_typing wfΣ _ Conv _ _ _ ctype).2).
  pose proof (tyF := type_Case Σ Γ ci p x1 brs0 p.(pindices) p.(psort) mdecl idecl hd hret hx1 side hbr
    (cumul_typing wfΣ _ Conv _ _ _ ctype).1).
  pose proof (apc := ValueTreeLazy.NL.V.SD.assumption_predicate_context ci.(ci_ind) mdecl idecl p hpa hia).
  destruct (case_guard_cd tcase_c hd hcase1 hcur apc) as [DG RG].
  apply cd_applyT; [exact DG|]. intros vl hvl. destruct (RG vl hvl) as (ul & hul & [cul]).
  pose proof (FF' := ValueTreeLazy.NL.V.D.value_trans_chain wfΣ ctype cul).
  pose proof (tyU := type_Cumul _ _ _ _ _ _ tyF (cumul_typing wfΣ _ Conv _ _ _ FF').2 FF').
  pose proof (heads' := conv_retarget heads tyU).
  (* the walk after the frame *)
  pose proof WK as (wow & wt & nk & (h & th & rh) & lf & tpl).
  destruct (vnorm_case_inv Kr _ _ _ _ _ _ _ K1 nk) as [ek1 nk'].
  assert (eK : (Kw ++ firstn 1 Kr) ++ skipn 1 Kr = Kw ++ Kr) by (rewrite <- app_assoc, firstn_skipn; reflexivity).
  assert (NL : walk_link Γ w (Kw ++ firstn 1 Kr) (tCase ci p x1 brs0) ul).
  { intros x0 y' hx0 fy' (B' & [tB']). rewrite ek1 in fy'.
    destruct (xframes_split fy') as (y & fy & fs).
    destruct (xframes_typed fs tB') as (By & [tBy]).
    destruct (WL x0 y hx0 fy (ex_intro _ By (sq tBy))) as [lk].
    destruct (xframes_case_inv fs) as (p'' & brs'' & md'' & id'' & eu & epn & hd'' & hcase'' & fs').
    inversion fs'; subst y'.
    destruct (PCUICGlobalEnv.declared_inductive_inj
      (PCUICDeclarationTyping.declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
      (PCUICDeclarationTyping.declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd'')) as [e1 e2].
    subst md'' id''.
    pose proof tp as tp''. rewrite eu in tp''. pose proof hptys as hptys''. rewrite eu, epn in hptys''.
    pose proof hb as hb''. rewrite eu in hb''.
    assert (same'' : PCUICEquality.cmp_universe_instance (compare_universe Σ Conv) p''.(puinst) p'.(puinst))
      by (rewrite <- eu; exact same).
    pose proof (lk2 := conv_trans (cumul_Sym _ _ _ Conv _ _ _ lk) agreed).
    destruct (case_pair_verdict m Γv Γ ci p'' p' y x2 brs'' brs0' B' X2 mdecl idecl rawmd rawid pars1 inv1 pred1 brs1
      pars2 inv2 pred2 brs2 ptys q1 q2 PL hc tB' tx2 hd lookup' nolets hcase'' hcase2 same'' tp'' hptys'' hq1 hq2 gret hb''
      (conv_hetero lk2)) as [h2].
    exact (sq (conv_trans heads' (conv_retarget (cumul_Sym _ _ _ Conv _ _ _ h2) (cumul_typing wfΣ _ Conv _ _ _ heads').2))). }
  (* the forced plug thunk *)
  cbv zeta.
  destruct (nth_error pl #|Kw ++ firstn 1 Kr|) as [th0|] eqn:eth; [|exact I].
  destruct (Thunk.Thunk.force th0) as [cur'|] eqn:ef; [|exact I].
  pose proof (mkplugs_nth _ _ _ _ _ tpl _ _ eth) as gp. rewrite ef in gp. cbn [Nat.add] in gp.
  assert (ef1 : firstn #|Kw ++ firstn 1 Kr| (Kw ++ Kr) = Kw ++ firstn 1 Kr)
    by (rewrite <- eK, firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all; reflexivity).
  rewrite ef1 in gp.
  pose proof wow as (v & hvw & xv). pose proof wt as (r & hr & _).
  destruct (proj2 (H_view Γ v w r xv hvw hr) _ th) as (r0 & _ & vo & _). cbn [fst snd] in vo.
  destruct (walk_head vo rh) as (x0 & t0 & hx0 & fo0 & [(A0 & [tA0]) HL0]).
  rewrite <- eK in fo0. destruct (xframes_split fo0) as (y' & fy' & fy't).
  destruct (xframes_typed fy't tA0) as (By & [tBy]).
  destruct (H_plug Γ x0 _ y' _ fy' (conj (ex_intro _ By (sq tBy)) (xframes_leaves fy't HL0)) hx0) as [_ RPl].
  destruct (RPl cur' gp) as (c' & wc' & rc').
  destruct (NL x0 y' hx0 fy' (ex_intro _ By (sq tBy))) as [ly].
  destruct (conv_rred tBy rc') as [cyc].
  pose proof (x1c'' := conv_trans ly (conv_retarget cyc (cumul_typing wfΣ _ Conv _ _ _ ly).2)).
  (* the rest of the frames *)
  apply cd_callR.
  refine (proj1 (child (E' := E) IH (ValueTreeTotal.edge_frames_frames wfΣ hNorm hInj hComparison sn wit case_below blk_below case_lets m Γv w Kw Kr ty cur
    _ _ pl (Kw ++ firstn 1 Kr) (skipn 1 Kr) vl cur' K1 K2 ul g Γ E hI ltac:(cbn; lia) fk1' fk2' hul) (conj hc _))).
  exists (tCase ci p x1 brs0), (tCase ci p' x2 brs0'), ul, c', t, u. split; [|split].
  - split; [exact hul|]. split; [exact (sq tyU)|]. split; [exact (sq heads')|].
    split; [exact wc'|]. split; [exact (sq x1c'')|]. split; [exact fo1'|]. split; [exact fo2'|].
    split; [exists T; exact (sq tT)|exists U'; exact (sq uU)].
  - split; [exact wow|]. split; [exact wt|]. split; [exact nk'|]. rewrite eK.
    split; [exists h; split; [exact th|exact rh]|]. split; [|exact tpl].
    rewrite ek1. apply Forall_forall. intros F0 hF0. apply in_app_or in hF0 as [i|[<-|[]]];
      [exact (proj1 (Forall_forall _ _) lf _ i)|].
    cbn [vframe_lets_ok]. rewrite (vinductive_template Γ _ hcw), lookup'. exact nolets.
  - exact NL.
Qed.

Lemma frames_pc_ok g m : IHat g -> frames_pc_hyp g m.
Proof.
  intros IH Γv w Kw Kr ty cur F1 K1 F2 K2 pl Γ E hF hI hX. pose proof pred_lift as PL.
  destruct F1 as [|ci1 u1 pars1 [inv1|] pn1 pred1 brs1| |], F2 as [|ci2 u2 pars2 [inv2|] pn2 pred2 brs2| |];
    try contradiction.
  exact (frames_case_cd m Γv w Kw Kr ty cur ci1 u1 pars1 inv1 pn1 pred1 brs1 ci2 u2 pars2 inv2 pn2 pred2 brs2 K1 K2 pl g Γ E
    IH PL hI hX).
Qed.

(** Row [Dframes] (case frames by [frames_pc_ok]). *)
Lemma row_frames_pl m Γv w Kw Kr ty cur K1 K2 pl g Γ E : IHat g ->
  InvT m (Dframes Γv w Kw Kr ty cur K1 K2 pl) g Γ E -> Ext (Dframes Γv w Kw Kr ty cur K1 K2 pl) Γ ->
  row_ok m (Dframes Γv w Kw Kr ty cur K1 K2 pl) Γ.
Proof. intros IH. exact (row_frames m Γv w Kw Kr ty cur K1 K2 pl g Γ E IH (frames_pc_ok g m IH)). Qed.

(** ** Row [Dsingleton] (urp-u7f3s) *)

(** [bprefix_t] as a prefix: an answer of [bprefix_t … k] is [k] at the answer of [bprefix_t … bret]
    (D5 drop: the singleton reads the prefix's answer again at every witness's node). *)
Lemma tres_bind_i {C D} (t : tree C) (k : C -> tree D) v w : tres t v -> tres (k v) w -> tres (orec_bind t k) w.
Proof.
  intros h. revert w. induction h as [x|x k' v0 w0 hg _ IH|m x k' v0 w0 hg _ IH|x e v0 w0 hg h0]; intros w' hk; cbn;
    [exact hk| | |].
  - econstructor; [exact hg|exact (IH _ hk)].
  - econstructor; [exact hg|exact (IH _ hk)].
  - econstructor; [exact hg|]. rewrite <- (tres_ret_inv _ _ h0) in hk. exact hk.
Qed.

Lemma cd_bind_inv {C D} (t : tree C) (k : C -> tree D) :
  CD (orec_bind t k) -> CD t /\ forall v, tres t v -> CD (k v).
Proof.
  induction t as [x|x k' IH|m x k' IH|x e]; cbn.
  - intros h. split; [exact I|]. intros v hv. apply tres_ret_inv in hv. subst v. exact h.
  - intros [hd hk]. split.
    + split; [exact hd|]. intros v hv. exact (proj1 (IH v (hk v hv))).
    + intros w hw. destruct (tres_rec_inv _ _ _ hw) as (v & hv & h2). exact (proj2 (IH v (hk v hv)) w h2).
  - intros [hd hk]. split.
    + split; [exact hd|]. intros v hv. exact (proj1 (IH _ (hk v hv))).
    + intros w hw. destruct (tres_lazy_inv _ _ _ _ hw) as (v & hv & h2). exact (proj2 (IH _ (hk v hv)) w h2).
  - intros [hd hk]. split.
    + split; [exact hd|]. intros; exact I.
    + intros w hw. destruct (tres_tail_inv _ _ _ hw) as (v & hv & <-). exact (hk v hv).
Qed.

Definition bret (a b : list tvalue) (c : tvalue) : tree (option (list tvalue * list tvalue * tvalue)) := o_ret (Some (a, b, c)).

Lemma bprefix_split {Y} Γv ci u md cd ck pars names (k : list tvalue -> list tvalue -> tvalue -> tree (option Y)) o :
  tres (bprefix_t Γv ci u md cd ck pars names k) o -> o = None \/
  exists tys idx cstr, tres (bprefix_t Γv ci u md cd ck pars names bret) (Some (tys, idx, cstr)) /\ tres (k tys idx cstr) o.
Proof.
  unfold bprefix_t.
  destruct (TemplateConversion.template_fields_context _ _ _ _ _ _) as [fields|]; [|intros h; apply tres_ret_inv in h; left; congruence].
  intros h. destruct (tres_bindO_any _ _ _ h) as [->|(tys & htys & h2)]; [left; reflexivity|].
  destruct (TemplateConversion.template_parameter_values _ _ _) as [values|]; [|apply tres_ret_inv in h2; left; congruence].
  destruct (tres_bindO_any _ _ _ h2) as [->|(idx & hidx & h3)]; [left; reflexivity|].
  destruct (tres_bindO_any _ _ _ h3) as [->|(cstr & hcstr & h4)]; [left; reflexivity|].
  right. exists tys, idx, cstr. split; [|exact h4].
  apply (tres_bind_i _ _ _ _ htys). apply (tres_bind_i _ _ _ _ hidx). apply (tres_bind_i _ _ _ _ hcstr). constructor.
Qed.

Lemma bprefix_cd_split {Y} Γv ci u md cd ck pars names (k : list tvalue -> list tvalue -> tvalue -> tree (option Y)) :
  CD (bprefix_t Γv ci u md cd ck pars names bret) ->
  (forall tys idx cstr, tres (bprefix_t Γv ci u md cd ck pars names bret) (Some (tys, idx, cstr)) -> CD (k tys idx cstr)) ->
  CD (bprefix_t Γv ci u md cd ck pars names k).
Proof.
  unfold bprefix_t.
  destruct (TemplateConversion.template_fields_context _ _ _ _ _ _) as [fields|]; [|intros; exact I].
  intros D K. destruct (cd_bind_inv _ _ D) as [D1 K1]. apply cd_bind; [exact D1|]. intros [tys|] htys; [|exact I].
  specialize (K1 _ htys). cbn beta iota in K1 |- *.
  destruct (TemplateConversion.template_parameter_values _ _ _) as [values|]; [|exact I].
  destruct (cd_bind_inv _ _ K1) as [D2 K2]. apply cd_bind; [exact D2|]. intros [idx|] hidx; [|exact I].
  destruct (cd_bind_inv _ _ (K2 _ hidx)) as [D3 K3]. apply cd_bind; [exact D3|]. intros [cstr|] hcstr; [|exact I].
  apply K. apply (tres_bind_i _ _ _ _ htys). apply (tres_bind_i _ _ _ _ hidx). apply (tres_bind_i _ _ _ _ hcstr). constructor.
Qed.

(** [bprefix_cd] at the continuation [bret]: the answer's facts, read off the answer. *)
Lemma bprefix_facts {Γ Γv ck ci p c0 brs B mdecl idecl cdecl br pars inv pred brs' rawmd} :
  crel Γv Γ -> typing Σ Γ (tCase ci p c0 brs) B ->
  declared_constructor Σ (ci.(ci_ind), ck) mdecl idecl cdecl ->
  trans_minductive_body ci.(ci_ind).(inductive_mind) mdecl = Some rawmd ->
  PCUICEquality.eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) mdecl cdecl) ->
  assumption_context mdecl.(ind_params) -> assumption_context cdecl.(cstr_args) ->
  rcase_of (Σ := Σ) (declarations := declarations) Q wit Γ ci p brs mdecl idecl pars inv pred brs' ->
  let cbty := case_branch_type ci.(ci_ind) mdecl idecl p br
    (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p) p) ck cdecl in
  let rawcd := trans_constructor_body ci.(ci_ind).(inductive_mind) #|mdecl.(ind_bodies)| #|mdecl.(ind_params)|
    (Instance.of_level_instance (abstract_instance mdecl.(ind_universes))) cdecl in
  let kk := #|cdecl.(cstr_args)| in
  let indices := map (subst (List.rev p.(pparams)) kk)
    (map (expand_lets_k (ind_params mdecl)@[p.(puinst)] kk) (map (subst_instance p.(puinst)) cdecl.(cstr_indices))) in
  let cstrapp := tConstruct ci.(ci_ind) ck p.(puinst) (map (lift0 kk) p.(pparams) ++ to_extended_list cdecl.(cstr_args)) in
  CD (bprefix_t Γv ci p.(puinst) rawmd rawcd ck pars (map decl_name br.(bcontext)) bret) /\
  forall tys idx cstr, tres (bprefix_t Γv ci p.(puinst) rawmd rawcd ck pars (map decl_name br.(bcontext)) bret) (Some (tys, idx, cstr)) ->
    crel (tys ++ Γv) (Γ ,,, cbty.1) /\
    Forall2 (fun v a => exists r, wit (Γ ,,, cbty.1) v r /\ rredc (Γ ,,, cbty.1) a r) idx indices /\
    (exists r, wit (Γ ,,, cbty.1) cstr r /\ rredc (Γ ,,, cbty.1) cstrapp r).
Proof.
  intros hc tcase hd block hbr hpa haa hcase cbty rawcd kk indices cstrapp.
  pose proof (bprefix_cd (Y := list tvalue * list tvalue * tvalue) bret
    (fun o => forall a b c, o = Some (a, b, c) ->
       crel (a ++ Γv) (Γ ,,, cbty.1) /\
       Forall2 (fun v t => exists r, wit (Γ ,,, cbty.1) v r /\ rredc (Γ ,,, cbty.1) t r) b indices /\
       (exists r, wit (Γ ,,, cbty.1) c r /\ rredc (Γ ,,, cbty.1) cstrapp r))
    hc tcase hd block hbr hpa haa hcase) as H.
  cbv zeta in H. destruct H as [D R].
  - intros a b c e. discriminate e.
  - intros tys idx cstr h1 h2 h3. split; [exact I|]. intros o ho. unfold bret in ho. apply tres_ret_inv in ho. subst o.
    intros a b c e. injection e as <- <- <-. auto.
  - split; [exact D|]. intros tys idx cstr h. exact (R _ h tys idx cstr eq_refl).
Qed.

(** (b) of the D5 drop: the guard of the singleton step at ANY witness's case node.  The engine's guard
    verdict ([gtrue], at the prefix's answer and the two predicate applications) is about values; read at
    the node of another witness of the same view (same values, other terms) it is that node's
    [rk_guard] ([ValueDriverSoundD.lv_singleton_step]'s [d] and [hguard], on witnesses). *)
Lemma singleton_guard {Γ Γv ci p c0 br T mdecl idecl cdecl pars inv pred cv names b rawmd tys idx cstr vl vr} :
  crel Γv Γ -> typing Σ Γ (tCase ci p c0 [br]) T ->
  declared_constructor Σ (ci.(ci_ind), 0) mdecl idecl cdecl -> idecl.(ind_ctors) = [cdecl] -> cdecl.(cstr_args) = [] ->
  idecl.(ind_relevance) = Irrelevant -> (forall s, is_allowed_ind_elimination idecl.(ind_kelim) s) ->
  trans_minductive_body ci.(ci_ind).(inductive_mind) mdecl = Some rawmd ->
  assumption_context mdecl.(ind_params) -> assumption_context idecl.(ind_indices) ->
  rcase_of (Σ := Σ) (declarations := declarations) Q wit Γ ci p [br] mdecl idecl pars inv pred [(names, b)] -> wit Γ cv c0 ->
  tres (bprefix_t Γv ci p.(puinst) rawmd
    (trans_constructor_body ci.(ci_ind).(inductive_mind) #|mdecl.(ind_bodies)| #|mdecl.(ind_params)|
      (Instance.of_level_instance (abstract_instance mdecl.(ind_universes))) cdecl) 0 pars (map decl_name br.(bcontext)) bret)
    (Some (tys, idx, cstr)) ->
  G (Capply P pred (inv ++ [cv])) (Some vl) -> G (Capply P pred (idx ++ [cstr])) (Some vr) ->
  idecl.(ind_indices) = [] \/ G (Cdr U oracle false P (Dtypes (tys ++ Γv) vl vr)) (Some true) ->
  ∥ ∑ d : PCUICDeepNormal.irrelevant_case_data Σ Γ ci p c0 [br],
      Red1aK.rk_guard Σ d × (PCUICDeepNormal.ic_reduct d = br.(bbody)) ∥.
Proof.
  intros hc tt hdc ec ea hrel helim block hpa hia hcase hc0 hpre gl gr gtrue.
  assert (haa : assumption_context cdecl.(cstr_args)) by (rewrite ea; constructor).
  destruct (PCUICConversionCongruence.case_node_data (sq wfΣ) (proj1 hdc) (sq tt)) as [[_ [_ [_ branches]]]].
  destruct (PCUICConversionCongruence.case_branches_judgements (sq branches)) as [js].
  rewrite ec in js. inversion js as [|? ? ? ? jb _]; subst.
  set (cbty := case_branch_type ci.(ci_ind) mdecl idecl p br
    (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p) p) 0 cdecl) in *.
  destruct jb as [alpha [wfb [tyb _]]].
  (* ARCH-K: an index-free singleton's guard from typing ([Red1aKNoIdx.rk_guard_noidx]) *)
  destruct gtrue as [enil|gtrue].
  { destruct (ValueTreeLazy.NL.V.SD.case_parts_at wfΣ oracle tt (proj1 hdc)) as [_ [_ [hs _]]].
    pose proof hs as hs0. destruct hs0 as [hnpars wfpred cons _ cache helimps hrelps _ hcofin hnoeta _ _].
    pose (ncc := {| PCUICDeepNormal.ncc_npars := hnpars; PCUICDeepNormal.ncc_predicate := wfpred;
      PCUICDeepNormal.ncc_instance := cons; PCUICDeepNormal.ncc_context := cache;
      PCUICDeepNormal.ncc_elimination := helimps; PCUICDeepNormal.ncc_relevance := hrelps;
      PCUICDeepNormal.ncc_not_cofinite := hcofin; PCUICDeepNormal.ncc_no_eta := hnoeta;
      PCUICDeepNormal.ncc_sort := eq_refl |} : PCUICDeepNormal.normal_case_constraints Σ ci p p.(psort) mdecl idecl).
    pose (d := {| PCUICDeepNormal.ic_mdecl := mdecl; PCUICDeepNormal.ic_idecl := idecl; PCUICDeepNormal.ic_cdecl := cdecl;
      PCUICDeepNormal.ic_branch := br; PCUICDeepNormal.ic_declared := proj1 hdc; PCUICDeepNormal.ic_relevance := hrel;
      PCUICDeepNormal.ic_elimination := helim; PCUICDeepNormal.ic_one_constructor := ec;
      PCUICDeepNormal.ic_one_branch := eq_refl; PCUICDeepNormal.ic_constraints := ncc;
      PCUICDeepNormal.ic_branch_context := alpha |} : PCUICDeepNormal.irrelevant_case_data Σ Γ ci p c0 [br]).
    constructor. exists d.
    exact (Red1aKNoIdx.rk_guard_noidx Σ wfΣ Γ ci p c0 [br] d T ea enil tt, Red1aK.ic_reduct_nil Σ d ea). }
  assert (e1 : cbty.1 = []).
  { unfold cbty. rewrite case_branch_type_fst. apply length_zero_iff_nil.
    rewrite (PCUICRenameTyp.case_branch_context_eq alpha), inst_case_branch_context_length,
      (All2_length alpha), cstr_branch_context_length, ea. reflexivity. }
  destruct (bprefix_facts hc tt hdc block alpha hpa haa hcase) as [_ FACTS].
  destruct (FACTS _ _ _ hpre) as (hcb & hi & hcs).
  pose proof (apc := ValueTreeLazy.NL.V.SD.assumption_predicate_context ci.(ci_ind) mdecl idecl p hpa hia).
  destruct (case_guard_cd tt (proj1 hdc) hcase hc0 apc) as [_ RG].
  destruct (RG vl gl) as (ul & hul & [cul]).
  destruct (ValueTreeLazy.NL.V.SD.case_parts_at wfΣ oracle tt (proj1 hdc)) as [_ [_ [hs _]]].
  pose proof hs as hs0. destruct hs0 as [hnpars wfpred cons _ cache helimps hrelps _ hcofin hnoeta _ _].
  pose proof (hcl := pred_lift Γ cbty.1 ci p [br] mdecl idecl pars inv pred [(names, b)] (proj1 hdc) wfpred hcase
    ltac:(rewrite e1; constructor) wfb).
  destruct (guard_right_t tt hdc alpha hpa haa apc hcl hi hcs) as [_ RA].
  destruct (RA vr gr) as (ur & hur & [cur]).
  assert (hul' : wit (Γ ,,, cbty.1) vl ul) by (rewrite e1; exact hul).
  assert (hcb0 : crel (tys ++ Γv) (Γ ,,, [])) by (rewrite <- e1; exact hcb).
  assert (hur0 : wit (Γ ,,, []) vr ur) by (rewrite <- e1; exact hur).
  assert (cur0 : cumulSpec0 typing Σ (Γ ,,, []) Conv cbty.2 ur (tSort p.(psort))) by (rewrite <- e1; exact cur).
  destruct (H_vt false (tys ++ Γv) (Γ ,,, []) vl vr ul ur _ hcb0 hul hur0 (cumul_typing wfΣ _ Conv _ _ _ cul).2 gtrue) as [vt].
  pose proof (hguard := conv_trans (conv_trans cul vt) (cumul_Sym _ _ _ Conv _ _ _ cur0)).
  pose (ncc := {| PCUICDeepNormal.ncc_npars := hnpars; PCUICDeepNormal.ncc_predicate := wfpred;
    PCUICDeepNormal.ncc_instance := cons; PCUICDeepNormal.ncc_context := cache;
    PCUICDeepNormal.ncc_elimination := helimps; PCUICDeepNormal.ncc_relevance := hrelps;
    PCUICDeepNormal.ncc_not_cofinite := hcofin; PCUICDeepNormal.ncc_no_eta := hnoeta;
    PCUICDeepNormal.ncc_sort := eq_refl |} : PCUICDeepNormal.normal_case_constraints Σ ci p p.(psort) mdecl idecl).
  pose (d := {| PCUICDeepNormal.ic_mdecl := mdecl; PCUICDeepNormal.ic_idecl := idecl; PCUICDeepNormal.ic_cdecl := cdecl;
    PCUICDeepNormal.ic_branch := br; PCUICDeepNormal.ic_declared := proj1 hdc; PCUICDeepNormal.ic_relevance := hrel;
    PCUICDeepNormal.ic_elimination := helim; PCUICDeepNormal.ic_one_constructor := ec;
    PCUICDeepNormal.ic_one_branch := eq_refl; PCUICDeepNormal.ic_constraints := ncc;
    PCUICDeepNormal.ic_branch_context := alpha |} : PCUICDeepNormal.irrelevant_case_data Σ Γ ci p c0 [br]).
  constructor. exists d. split; [split; [exact ea|]|exact (Red1aK.ic_reduct_nil Σ d ea)].
  unfold PCUICDeepNormal.ic_context, PCUICDeepNormal.ic_left, PCUICDeepNormal.ic_right,
    PCUICNormalSyntax.case_comparison_left, PCUICNormalSyntax.case_branch_result, PCUICNormalSyntax.case_result_type,
    PCUICNormalSyntax.case_predicate_term. cbn [PCUICDeepNormal.ic_mdecl PCUICDeepNormal.ic_idecl PCUICDeepNormal.ic_cdecl
    PCUICDeepNormal.ic_branch d].
  change (case_branch_type ci.(ci_ind) mdecl idecl p br
    (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p) p) 0 cdecl) with cbty.
  rewrite e1. cbn [length]. rewrite lift0_id. exact hguard.
Qed.


(** A singleton case head on any witness: the case node of the view, its only branch context empty. *)
Lemma singleton_node {Γ v0 w r1 ci u pars inv pn pred cv names b K} :
  (exists Γ' r', wit Γ' v0 r') -> G (Cwhnf P v0) (Some w) -> wit Γ w r1 ->
  tres (pview_t P w) (HCase ci u pars (Some inv) pn pred cv [(names, b)], K) ->
  (forall mdecl idecl, declared_inductive Σ ci.(ci_ind) mdecl idecl ->
     exists cdecl, idecl.(ind_ctors) = [cdecl] /\ cdecl.(cstr_args) = []) ->
  exists t1 p c0 br mdecl idecl cdecl T, rredc Γ r1 t1 /\
    xframes_of (Σ := Σ) (declarations := declarations) Q wit Γ (tCase ci p c0 [br]) K t1 /\
    endpoint_ok (Σ := Σ) (declarations := declarations) Q Γ t1 /\ ∥ typing Σ Γ (tCase ci p c0 [br]) T ∥ /\
    u = p.(puinst) /\ pn = map decl_name p.(pcontext) /\
    declared_constructor Σ (ci.(ci_ind), 0) mdecl idecl cdecl /\ idecl.(ind_ctors) = [cdecl] /\ cdecl.(cstr_args) = [] /\
    rcase_of (Σ := Σ) (declarations := declarations) Q wit Γ ci p [br] mdecl idecl pars inv pred [(names, b)] /\ wit Γ cv c0 /\
    names = map decl_name br.(bcontext) /\
    case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl = [] /\
    clos_wit (Σ := Σ) Q wit Γ [] b br.(bbody) /\
    ∥ PCUICConversionCongruence.branch_judgement (Σ := Σ) Γ ci mdecl idecl p p.(psort)
      (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p) p) 0 cdecl br ∥.
Proof.
  intros xv hv hw th hone.
  destruct (proj2 (H_view Γ v0 w r1 xv hv hw) _ th) as (t1 & rt & vo & eo).
  destruct (rview_case_inv vo) as (p & c0 & brs0 & mdecl & idecl & -> & -> & hd & hcase & hc0 & _ & fo).
  pose proof eo as [(T1 & [tt1]) _].
  destruct (xframes_typed fo tt1) as (T & [tt]).
  destruct (hone _ _ hd) as (cdecl & ec & ea).
  pose proof hcase as (_ & _ & _ & hlen & hbrs & _).
  destruct brs0 as [|br [|? ?]]; try discriminate hlen.
  assert (hdc : declared_constructor Σ (ci.(ci_ind), 0) mdecl idecl cdecl) by (split; [exact hd|rewrite ec; reflexivity]).
  destruct (hbrs 0 names b br cdecl eq_refl eq_refl ltac:(rewrite ec; reflexivity)) as [en cl].
  destruct (PCUICConversionCongruence.case_node_data (sq wfΣ) hd (sq tt)) as [[_ [_ [_ branches]]]].
  destruct (PCUICConversionCongruence.case_branches_judgements (sq branches)) as [js].
  rewrite ec in js. inversion js as [|? ? ? ? jb _]; subst.
  assert (e0 : case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl = []).
  { apply length_zero_iff_nil. rewrite (PCUICRenameTyp.case_branch_context_eq jb.1), inst_case_branch_context_length,
      (All2_length jb.1), cstr_branch_context_length, ea. reflexivity. }
  rewrite e0 in cl.
  exists t1, p, c0, br, mdecl, idecl, cdecl, T.
  split; [exact rt|]. split; [exact fo|]. split; [exact eo|]. split; [exact (sq tt)|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact hdc|]. split; [exact ec|]. split; [exact ea|]. split; [exact hcase|]. split; [exact hc0|].
  split; [first [exact en|reflexivity]|]. split; [exact e0|]. split; [exact cl|exact (sq jb)].
Qed.

Lemma decl_ind_uniq {ind m1 i1 m2 i2} : declared_inductive Σ ind m1 i1 -> declared_inductive Σ ind m2 i2 -> m1 = m2 /\ i1 = i2.
Proof.
  intros h1 h2.
  destruct (PCUICGlobalEnv.declared_inductive_inj
    (PCUICDeclarationTyping.declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) h1)
    (PCUICDeclarationTyping.declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) h2)) as [e1 e2].
  subst; split; reflexivity.
Qed.

(** The singleton step on ANY witness [r1] of the reduced value, up to the plug (D5 dropped,
    LAZY_URP_NOFUEL §2.13): [r1 →* K1[tCase … c0 [br]] →rk_sing K1[bbody] →* K1[x1]] with [x1] a
    witness of the branch's answer and [K1] the frames of [r1]'s view ([xframes_swap2]); the
    guard at [r1]'s own node is [singleton_guard].  [K1[x1]] is a plug endpoint (its frame leaves
    are the viewed reduct's, [view_wit]). *)
Lemma singleton_step {Γ Γv v0 w r1 ci u pars inv pn pred cv names b K mdecl idecl cdecl rawmd tys idx cstr vl vr rv} :
  crel Γv Γ ->
  (exists Γ' r', wit Γ' v0 r') -> G (Cwhnf P v0) (Some w) -> wit Γ w r1 ->
  tres (pview_t P w) (HCase ci u pars (Some inv) pn pred cv [(names, b)], K) ->
  declared_constructor Σ (ci.(ci_ind), 0) mdecl idecl cdecl -> idecl.(ind_ctors) = [cdecl] -> cdecl.(cstr_args) = [] ->
  idecl.(ind_relevance) = Irrelevant -> (forall s, is_allowed_ind_elimination idecl.(ind_kelim) s) ->
  trans_minductive_body ci.(ci_ind).(inductive_mind) mdecl = Some rawmd ->
  assumption_context mdecl.(ind_params) -> assumption_context idecl.(ind_indices) ->
  tres (bprefix_t Γv ci u rawmd
    (trans_constructor_body ci.(ci_ind).(inductive_mind) #|mdecl.(ind_bodies)| #|mdecl.(ind_params)|
      (Instance.of_level_instance (abstract_instance mdecl.(ind_universes))) cdecl) 0 pars names bret)
    (Some (tys, idx, cstr)) ->
  G (Capply P pred (inv ++ [cv])) (Some vl) -> G (Capply P pred (idx ++ [cstr])) (Some vr) ->
  idecl.(ind_indices) = [] \/ G (Cdr U oracle false P (Dtypes (tys ++ Γv) vl vr)) (Some true) ->
  G (Capply P b []) (Some rv) ->
  exists x1 y1, wit Γ rv x1 /\ xframes_of (Σ := Σ) (declarations := declarations) Q wit Γ x1 K y1 /\
    endpoint_ok (Σ := Σ) (declarations := declarations) Q Γ y1 /\
    (forall T, typing Σ Γ r1 T -> ∥ typing Σ Γ y1 T ∥) /\
    (forall E, Red1aOrdK.elt (Σ := Σ) (Γ, E, y1) (Γ, E, r1)) /\
    (forall E, ValueTreeCore.eassum E Γ -> oelt (celt Γ E y1) (celt Γ E r1)) /\
    rreds Γ r1 y1.
Proof.
  intros hc xv hv hw th hdc ec ea hrel helim block hpa hia hpre gl gr gtrue ga.
  assert (HONE : forall mdecl' idecl', declared_inductive Σ ci.(ci_ind) mdecl' idecl' ->
     exists cdecl', idecl'.(ind_ctors) = [cdecl'] /\ cdecl'.(cstr_args) = []).
  { intros m' i' hd'. destruct (decl_ind_uniq (proj1 hdc) hd') as [<- <-]. exists cdecl. split; assumption. }
  destruct (singleton_node xv hv hw th HONE)
    as (t1 & p & c0 & br & mdecl1 & idecl1 & cdecl1 & T & rt & fo & eo & [tt] & -> & _ & hdc1 & ec1 & _ & hcase & hc0
        & en & e0 & cl & jb).
  destruct (decl_ind_uniq (proj1 hdc) (proj1 hdc1)) as [<- <-].
  rewrite ec in ec1. injection ec1 as <-. subst names.
  destruct (singleton_guard hc tt hdc ec ea hrel helim block hpa hia hcase hc0 hpre gl gr gtrue) as [(d & hg & ered)].
  pose proof (step := Red1aNb.rkn_sing Σ Γ ci p c0 [br] d hg). rewrite ered in step.
  destruct jb as [[_ [wfb [tyb _]]]]. rewrite case_branch_type_fst, e0 in wfb, tyb. cbn in wfb, tyb.
  destruct (proj2 cl (Forall_nil _) wfb (ex_intro _ _ (sq tyb))) as [_ R1].
  destruct (R1 rv ga) as (x1 & hx1 & rx1). cbn in hx1, rx1.
  pose proof (wit_rwit _ _ _ hx1) as (_ & _ & _ & HLx & _).
  destruct (xframes_swap2 (Σ := Σ) (declarations := declarations) Q wit fo br.(bbody) x1)
    as (tb & y1 & fob & fo1 & Kb & Rb & Cb & Lb).
  pose proof (Kb (sq step)) as [stepN].
  pose proof (stepK := Red1aNb.red1a_kn_k Σ Γ _ _ stepN).
  pose proof eo as [(T1 & [tt1]) HL1].
  assert (TY : forall T0, typing Σ Γ t1 T0 -> ∥ typing Σ Γ y1 T0 ∥).
  { intros T0 h0. pose proof (Red1aNb.red1a_kn_typing wfΣ hInj _ _ _ _ h0 stepN) as hb.
    exact (typed_rred hb (Cb wfΣ rx1)). }
  pose proof (typb := Red1aNb.red1a_kn_typing wfΣ hInj _ _ _ _ tt1 stepN).
  exists x1, y1. split; [exact hx1|]. split; [exact fo1|]. split.
  { split; [|exact (Lb HL1 HLx)]. exists T1. exact (TY T1 tt1). }
  split; [|split; [|split]].
  - intros T0 h0. destruct (typed_rred h0 rt) as [h0']. exact (TY T0 h0').
  - intros E. eapply Red1aOrdK.ele_elt_elt; [exact (ValueTreeTotal.rred_ele wfΣ hInj (sq (_; typb)) (ValueTypedChain.rredc_reds_a (Cb wfΣ rx1)))|].
    eapply Red1aOrdK.elt_ele_elt; [|exact (ValueTreeTotal.rred_ele wfΣ hInj (wit_typed _ _ _ hw) (ValueTypedChain.rredc_reds_a rt))].
    exact (Red1aOrdK.elt_red Γ E t1 tb (sq (_; typb)) (sq stepK)).
  - intros E hE.
    eapply ValueTreeTotal.oele_lt_lt; [exact (ValueTreeTotal.rred_oele wfΣ hInj hE (sq (_; typb)) (ValueTypedChain.rredc_reds_a (Cb wfΣ rx1)))|].
    eapply ValueTreeTotal.oelt_le_lt; [|exact (rred_oele_c hE (wit_typed _ _ _ hw) rt)].
    exact (ValueTreeMeasure.cel_red_oelt wfΣ hInj hE (sq (_; tt1)) stepK).
  - split; [exists t1, tb; split; [exact (rredk_k (rredc_rredk rt))|]; split; [exact (sq stepK)|exact (ValueTreeTotal.rred_rred_k (ValueTypedChain.rredc_reds_a (Cb wfΣ rx1)))]|].
    exact (rredk_trans (rredc_rredk rt) (rredk_trans (ValueTreeTotal.red1a_kn_rred_kn (sq stepN)) (rredc_rredk (Cb wfΣ rx1)))).
Qed.

(** The chain of the singleton step on any witness [r1] of the reduced value: the answer of the field-less
    branch, plugged into the view's frames, witnesses a term strictly below [r1] ([edge_singleton_reduce]'s
    premise, and the [⪯] of [reduced false]) of [r1]'s types. *)
Lemma singleton_chain {Γ Γv v0 w r1 ci u pars inv pn pred cv names b K mdecl idecl cdecl rawmd tys idx cstr vl vr rv rv'} :
  crel Γv Γ ->
  (exists Γ' r', wit Γ' v0 r') -> G (Cwhnf P v0) (Some w) -> wit Γ w r1 ->
  tres (pview_t P w) (HCase ci u pars (Some inv) pn pred cv [(names, b)], K) ->
  declared_constructor Σ (ci.(ci_ind), 0) mdecl idecl cdecl -> idecl.(ind_ctors) = [cdecl] -> cdecl.(cstr_args) = [] ->
  idecl.(ind_relevance) = Irrelevant -> (forall s, is_allowed_ind_elimination idecl.(ind_kelim) s) ->
  trans_minductive_body ci.(ci_ind).(inductive_mind) mdecl = Some rawmd ->
  assumption_context mdecl.(ind_params) -> assumption_context idecl.(ind_indices) ->
  tres (bprefix_t Γv ci u rawmd
    (trans_constructor_body ci.(ci_ind).(inductive_mind) #|mdecl.(ind_bodies)| #|mdecl.(ind_params)|
      (Instance.of_level_instance (abstract_instance mdecl.(ind_universes))) cdecl) 0 pars names bret)
    (Some (tys, idx, cstr)) ->
  G (Capply P pred (inv ++ [cv])) (Some vl) -> G (Capply P pred (idx ++ [cstr])) (Some vr) ->
  idecl.(ind_indices) = [] \/ G (Cdr U oracle false P (Dtypes (tys ++ Γv) vl vr)) (Some true) ->
  G (Capply P b []) (Some rv) -> G (Cplug P K rv) (Some rv') ->
  exists rr, wit Γ rv' rr /\ (forall T, typing Σ Γ r1 T -> ∥ typing Σ Γ rr T ∥) /\
    (forall E, Red1aOrdK.elt (Σ := Σ) (Γ, E, rr) (Γ, E, r1)) /\
    (forall E, ValueTreeCore.eassum E Γ -> oele (celt Γ E rr) (celt Γ E r1)) /\
    rreds Γ r1 rr.
Proof.
  intros hc xv hv hw th hdc ec ea hrel helim block hpa hia hpre gl gr gtrue ga gp.
  destruct (singleton_step hc xv hv hw th hdc ec ea hrel helim block hpa hia hpre gl gr gtrue ga)
    as (x1 & y1 & hx1 & fo1 & eo1 & TY & LT & OLT & RS).
  destruct (proj2 (H_plug Γ x1 K y1 rv fo1 eo1 hx1) rv' gp) as (rr & hrr & ry).
  pose proof eo1 as [(T1 & [ty1]) _].
  exists rr. split; [exact hrr|]. split; [|split; [|split]].
  - intros T0 h0. destruct (TY T0 h0) as [h1]. exact (typed_rred h1 ry).
  - intros E. eapply Red1aOrdK.ele_elt_elt; [exact (ValueTreeTotal.rred_ele wfΣ hInj (sq (_; ty1)) (ValueTypedChain.rredc_reds_a ry))|exact (LT E)].
  - intros E hE. apply ValueTreeMeasure.oelt_oele.
    exact (ValueTreeTotal.oele_lt_lt _ _ _ (rred_oele_c hE (sq (_; ty1)) ry) (OLT E hE)).
  - exact (rreds_rredk_r RS (rredc_rredk ry)).
Qed.

(** Domain and post-condition of a tree fragment at once. *)
Definition OKt {Y} (Post : option Y -> Prop) (t : tree (option Y)) : Prop := CD t /\ forall o, tres t o -> Post o.

Lemma ok_ret {Y} (Post : option Y -> Prop) x : Post x -> OKt Post (o_ret x).
Proof. intros h. split; [exact I|]. intros o ho. apply tres_ret_inv in ho. subst o. exact h. Qed.

Lemma ok_rec {Y} (Post : option Y -> Prop) c (k : eresult c -> tree (option Y)) :
  Dom c -> (forall o, G c o -> OKt Post (k o)) -> OKt Post (o_rec c k).
Proof.
  intros d h. split; [split; [exact d|intros o g; exact (proj1 (h o g))]|].
  intros o' ho. destruct (tres_rec_inv _ _ _ ho) as (o & g & hk). exact (proj2 (h o g) _ hk).
Qed.

(** WP-U8perf: the same for a tail call ([callR]). *)
Lemma ok_tail {Y} (Post : option Y -> Prop) c (e : eresult c = option Y) :
  Dom c -> (forall o, G c o -> OKt Post (o_ret (tcast e o))) -> OKt Post (o_tail c e).
Proof.
  intros d h. split; [split; [exact d|intros; exact I]|].
  intros o' ho. destruct (tres_tail_inv _ _ _ ho) as (o & g & <-). exact (proj2 (h o g) _ (tres_ret _)).
Qed.

Lemma ok_whnf {Y} (Post : option Y -> Prop) v (k : tvalue -> tree (option Y)) :
  Post None -> Dom (Cwhnf P v) -> (forall w, G (Cwhnf P v) (Some w) -> OKt Post (k w)) -> OKt Post (whnfT P v k).
Proof. intros n d h. apply ok_rec; [exact d|]. intros [w|] g; [exact (h w g)|exact (ok_ret _ _ n)]. Qed.

Lemma ok_apply {Y} (Post : option Y -> Prop) v vs (k : tvalue -> tree (option Y)) :
  Post None -> Dom (Capply P v vs) -> (forall w, G (Capply P v vs) (Some w) -> OKt Post (k w)) -> OKt Post (applyT P v vs k).
Proof. intros n d h. apply ok_rec; [exact d|]. intros [w|] g; [exact (h w g)|exact (ok_ret _ _ n)]. Qed.

Lemma ok_plug {Y} (Post : option Y -> Prop) K h0 (k : tvalue -> tree (option Y)) :
  Post None -> Dom (Cplug P K h0) -> (forall w, G (Cplug P K h0) (Some w) -> OKt Post (k w)) -> OKt Post (plugT P K h0 k).
Proof. intros n d h. apply ok_rec; [exact d|]. intros [w|] g; [exact (h w g)|exact (ok_ret _ _ n)]. Qed.

Lemma ok_bind {X Y} (Post : option Y -> Prop) (t : tree X) (k : X -> tree (option Y)) :
  CD t -> (forall x, tres t x -> OKt Post (k x)) -> OKt Post (orec_bind t k).
Proof.
  intros d h. split; [exact (cd_bind _ _ d (fun x hx => proj1 (h x hx)))|].
  intros o ho. destruct (tres_bind _ _ _ ho) as (x & hx & hk). exact (proj2 (h x hx) _ hk).
Qed.

Lemma ok_bindO {X Y} (Post : option Y -> Prop) (t : tree (option X)) (k : X -> tree (option Y)) :
  Post None -> CD t -> (forall x, tres t (Some x) -> OKt Post (k x)) -> OKt Post (bindO t k).
Proof. intros n d h. apply ok_bind; [exact d|]. intros [x|] hx; [exact (h x hx)|exact (ok_ret _ _ n)]. Qed.

Lemma ok_bprefix {Y} (Post : option Y -> Prop) Γv ci u md cd ck pars names (k : list tvalue -> list tvalue -> tvalue -> tree (option Y)) :
  Post None -> CD (bprefix_t Γv ci u md cd ck pars names bret) ->
  (forall tys idx cstr, tres (bprefix_t Γv ci u md cd ck pars names bret) (Some (tys, idx, cstr)) -> OKt Post (k tys idx cstr)) ->
  OKt Post (bprefix_t Γv ci u md cd ck pars names k).
Proof.
  intros n D K. split; [exact (bprefix_cd_split _ _ _ _ _ _ _ _ k D (fun a b c h => proj1 (K a b c h)))|].
  intros o h. destruct (bprefix_split _ _ _ _ _ _ _ _ k o h) as [->|(tys & idx & cstr & h1 & h2)]; [exact n|].
  exact (proj2 (K _ _ _ h1) o h2).
Qed.

(** Row [Dsingleton] (plan §2.6 D3: the field-less singleton; D5 dropped, LAZY_URP_NOFUEL §2.13: under any
    frames, as the kernel; [pred_lift] read at the empty branch context).  The guard is checked once on
    the values; every witness of the reduced value steps by [rk_sing] at its own node ([singleton_chain]). *)
Lemma row_singleton m Γv delta w hK g Γ E : IHat g ->
  InvT m (Dsingleton Γv delta w hK) g Γ E -> Ext (Dsingleton Γv delta w hK) Γ -> row_ok m (Dsingleton Γv delta w hK) Γ.
Proof.
  intros IH hI [hc [wow th]]. pose proof pred_lift as PL. change (crel Γv Γ) in hc. change (wo w) in wow.
  (* ARCH-S: [w] is a weak head ([wo]), [hK] its view: no weak head re-taken *)
  destruct hK as [h K].
  pose proof wow as (v0 & hv0 & Γ0 & s0 & hs0).
  pose proof (xv := ex_intro _ Γ0 (ex_intro _ s0 hs0) : exists Γ' r', wit Γ' v0 r').
  destruct (ValueTreeTotal.inv_reduce wfΣ hNorm hInj hComparison sn wit case_below blk_below case_lets hI eq_refl) as (_ & _ & r & o0 & _ & hr & _).
  pose proof (ValueTreeTotal.it_E _ _ _ _ _ _ _ _ _ _ _ _ _ _ hI) as hE.
  pose proof hc as (lenv & cok & _).
  pose proof HS as (_ & _ & translated).
  set (Post := fun o : option (tvalue * vview) => forall w' hK', o = Some (w', hK') ->
    (if delta then reduced true Γ w w' else reduced false Γ w w' /\ tpres Γ w w') /\ tres (pview_t P w') hK').
  assert (ID : Post (Some (w, (h, K)))).
  { intros w' hK' e. injection e as <- <-. split; [|exact th]. destruct delta.
    - split; [exact wow|]. intros r1 h1. exists r1. split; [exact h1|apply rt_refl].
    - split; [|exact tpres_refl]. split; [exact wow|]. intros r1 h1. exists r1. split; [exact h1|].
      intros; apply ValueTreeMeasure.oele_refl. }
  assert (NO : Post None) by (intros w' hK' e; discriminate e).
  change (OKt Post (drbody otree U oracle m P (Dsingleton Γv delta w (h, K)))). cbn [drbody].
  destruct h; try (apply ok_ret; exact ID).
  destruct pinv as [inv|]; [|apply ok_ret; exact ID].
  destruct brs as [|[names b] [|? ?]]; try (apply ok_ret; exact ID).
  rewrite (vinductive_template Γ _ cok).
  destruct (TemplateConversion.template_inductive declarations ci.(ci_ind)) as [[md id]|] eqn:look; [|apply ok_ret; exact NO].
  destruct (Ast.Env.ind_relevance id) eqn:erel; try (apply ok_ret; exact ID).
  destruct (Ast.Env.ind_ctors id) as [|cd [|? ?]] eqn:ectors; try (apply ok_ret; exact ID).
  destruct (Ast.Env.ind_kelim id) eqn:ekelim; try (apply ok_ret; exact ID).
  destruct (vno_lets (Ast.Env.ind_params md) && vno_lets (Ast.Env.ind_indices id) && vno_fields (Ast.Env.cstr_args cd))
    eqn:guards; [|apply ok_ret; exact NO].
  apply andb_true_iff in guards as [guards nfl]. apply andb_true_iff in guards as [nlp nli].
  destruct (Ast.Env.cstr_args cd) eqn:eargs; [|discriminate nfl].
  (* the PCUIC side of the inductive *)
  assert (HONE : forall mdecl idecl, declared_inductive Σ ci.(ci_ind) mdecl idecl ->
     exists cdecl, idecl.(ind_ctors) = [cdecl] /\ cdecl.(cstr_args) = []).
  { intros mdecl idecl hd.
    destruct (StagedAgree.agree_declared_inductive_sum wfΣ translated hd)
      as [[rmd [rid [[block body] lk]]]|pending]; [|StagedAgree.agree_pending_contra pending].
    rewrite lk in look. injection look as -> ->.
    pose proof (ctors := TemplateConversionFoundations.TemplateConversionEnvironment.template_translated_inductive_constructors _ _ _ _ _ _ body).
    rewrite ectors in ctors.
    destruct (ind_ctors idecl) as [|cdecl [|? ?]]; cbn in ctors; try discriminate. injection ctors as ecd.
    exists cdecl. split; [reflexivity|]. rewrite ecd in eargs.
    destruct (cstr_args cdecl) eqn:ea'; [reflexivity|].
    cbn [trans_constructor_body Ast.Env.cstr_args] in eargs. rewrite ea' in eargs. cbn in eargs. discriminate. }
  destruct (singleton_node xv hv0 hr th HONE)
    as (t1 & p & c0 & br & mdecl & idecl & cdecl & T & rt & fo & eo & [tt] & -> & -> & hdc & ec & ea & hcase & hc0 & en & e0 & cl & [jb]).
  subst names.
  pose proof (proj1 hdc) as hdi. cbn [fst] in hdi.
  destruct (StagedAgree.agree_declared_inductive_sum wfΣ translated hdi)
    as [[rmd [rid [[block body] lk]]]|pending]; [|StagedAgree.agree_pending_contra pending].
  rewrite lk in look. injection look as -> ->.
  pose proof (ctors := TemplateConversionFoundations.TemplateConversionEnvironment.template_translated_inductive_constructors _ _ _ _ _ _ body).
  rewrite ectors, ec in ctors. cbn in ctors. injection ctors as ->.
  pose proof (hrel := eq_trans (eq_sym (TemplateConversionFoundations.TemplateConversionCase.template_translated_relevance _ _ _ _ _ _ body)) erel).
  pose proof (kel := TemplateConversionFoundations.TemplateConversionCase.template_translated_elimination _ _ _ _ _ _ body).
  rewrite ekelim in kel.
  assert (helim : forall s, is_allowed_ind_elimination idecl.(ind_kelim) s) by (intro s; rewrite kel; destruct s; reflexivity).
  assert (hpa : assumption_context mdecl.(ind_params)).
  { apply ValueTreeLazy.NL.V.SD.vno_lets_trans.
    rewrite <- (TemplateConversionFoundations.TemplateConversionCase.template_translated_parameters _ _ _ block). exact nlp. }
  assert (hia : assumption_context idecl.(ind_indices)).
  { apply ValueTreeLazy.NL.V.SD.vno_lets_trans.
    rewrite <- (TemplateConversionFoundations.TemplateConversionCase.template_translated_indices _ _ _ _ _ _ body). exact nli. }
  assert (haa : assumption_context cdecl.(cstr_args)) by (rewrite ea; constructor).
  set (cbty := case_branch_type ci.(ci_ind) mdecl idecl p br
    (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p) p) 0 cdecl) in *.
  assert (e1 : cbty.1 = []) by (unfold cbty; rewrite case_branch_type_fst; exact e0).
  destruct jb as [alpha [wfb [tyb _]]].
  assert (eb : br.(bcontext) = []).
  { apply length_zero_iff_nil. rewrite (All2_length alpha), cstr_branch_context_length, ea. reflexivity. }
  cbv zeta.
  destruct (bprefix_facts hc tt hdc block alpha hpa haa hcase) as [DB FB].
  refine (ok_bprefix Post Γv ci p.(puinst) md _ 0 pars (map decl_name br.(bcontext)) _ NO DB _).
  intros tys idx cstr hpre. destruct (FB _ _ _ hpre) as (hcb & hi & hcs).
  pose proof (apc := ValueTreeLazy.NL.V.SD.assumption_predicate_context ci.(ci_ind) mdecl idecl p hpa hia).
  destruct (case_guard_cd tt (proj1 hdc) hcase hc0 apc) as [DG RG].
  apply ok_apply; [exact NO|exact DG|]. intros vl gl. destruct (RG vl gl) as (ul & hul & [cul]).
  destruct (ValueTreeLazy.NL.V.SD.case_parts_at wfΣ oracle tt (proj1 hdc)) as [_ [_ [hs_ _]]].
  pose proof hs_ as hsw. destruct hsw as [_ wfp _ _ _ _ _ _ _ _ _ _].
  pose proof (hcl := PL Γ cbty.1 ci p [br] mdecl idecl pars inv pred [(map decl_name br.(bcontext), b)] (proj1 hdc) wfp hcase
    ltac:(rewrite e1; constructor) wfb).
  destruct (guard_right_t tt hdc alpha hpa haa apc hcl hi hcs) as [DA RA].
  apply ok_apply; [exact NO|exact DA|]. intros vr gr. destruct (RA vr gr) as (ur & hur & [cur]).
  assert (hul' : wit (Γ ,,, cbty.1) vl ul) by (rewrite e1; exact hul).
  apply ok_bindO; [exact NO| |].
  { destruct (Ast.Env.ind_indices id); [exact I|].
    unfold guardT. destruct m; [|exact I]. apply cd_rec; [|intros; exact I].
    exact (proj1 (child (E' := Red1aOrdK.Eshift #|cbty.1| E) IH
      (ValueTreeTotal.edge_singleton_guard wfΣ hNorm hInj hComparison sn wit wit_typed case_below blk_below case_lets Γv delta w _ g Γ E
        (tys ++ Γv) vl vr (Γ ,,, cbty.1) _ ul ur hI (ValueTreeTotal.eassum_shift E Γ cbty.1 hE) hul' hur) (conj hcb I))). }
  intros guard hg.
  assert (gtrue0 : guard = true -> idecl.(ind_indices) = [] \/ G (Cdr U oracle false P (Dtypes (tys ++ Γv) vl vr)) (Some true)).
  { intros ->. destruct (Ast.Env.ind_indices id) eqn:eri.
    - left. pose proof (ti0 := TemplateConversionFoundations.TemplateConversionCase.template_translated_indices _ _ _ _ _ _ body).
      rewrite eri in ti0. destruct (ind_indices idecl); [reflexivity|discriminate ti0].
    - right. unfold guardT in hg. destruct m.
      + destruct (tres_rec_inv _ _ _ hg) as (v' & hv' & hk). apply tres_ret_inv in hk. subst v'. exact hv'.
      + apply tres_ret_inv in hg. discriminate hg. }
  destruct (TemplateConversion.template_constructor_fields_are_proofs _ && guard) eqn:eg; [|apply ok_ret; exact ID].
  apply andb_true_iff in eg as [_ eg]. subst guard. pose proof (gtrue := gtrue0 eq_refl).
  match goal with |- OKt _ (match ?X with Some _ => _ | None => _ end) => destruct X as [fieldsP|] eqn:efp end;
    [|apply ok_ret; exact NO].
  assert (efP : fieldsP = []).
  { rewrite eb in efp. unfold TemplateConversion.template_fields_context in efp. rewrite eargs in efp.
    destruct (TemplateConversion.template_parameter_values _ _ _); cbn in efp; [|discriminate]. injection efp as <-. reflexivity. }
  subst fieldsP. cbn [TemplateConversion.template_make_projections mapT List.rev length].
  apply ok_bindO; [exact NO|exact I|]. intros pvs hpvs. apply tres_ret_inv in hpvs. injection hpvs as <-. cbn [List.rev].
  assert (wfb' : wf_local Σ (Γ ,,, [])) by (rewrite <- e1; exact wfb).
  assert (tyb' : typing Σ (Γ ,,, []) br.(bbody) cbty.2) by (rewrite <- e1; exact tyb).
  destruct (proj2 cl (Forall_nil _) wfb' (ex_intro _ _ (sq tyb'))) as [D1 _].
  apply ok_apply; [exact NO|exact D1|]. intros rv grv.
  (* the plug's domain, at the reduced value's own witness [r] *)
  destruct (singleton_step hc xv hv0 hr th hdc ec ea hrel helim block hpa hia hpre gl gr gtrue grv)
    as (x1 & y1 & hx1 & fo1 & eo1 & _).
  apply ok_plug; [exact NO|exact (proj1 (H_plug Γ x1 K y1 rv fo1 eo1 hx1))|].
  intros rv' grv'.
  pose proof (CH := fun r1 (h1 : wit Γ w r1) =>
    singleton_chain hc xv hv0 h1 th hdc ec ea hrel helim block hpa hia hpre gl gr gtrue grv grv').
  assert (SING : forall r1, wit Γ w r1 -> ~ ValueTreeTotal.bare E r1 /\
     exists rr, wit Γ rv' rr /\ Red1aOrdK.elt (Σ := Σ) (Γ, E, rr) (Γ, E, r1)).
  { intros r1 h1. destruct (CH r1 h1) as (rr & h & _ & l & _ & rs). split; [exact (rreds_not_bare hE rs)|].
    exists rr. split; [exact h|exact (l E)]. }
  destruct (child (E' := E) IH (ValueTreeTotal.edge_singleton_reduce wfΣ hNorm hInj hComparison sn wit wit_typed case_below blk_below case_lets
    m Γv delta w _ rv' g Γ E hI SING) (conj hc I)) as [DR PR].
  apply ok_tail; [exact DR|]. intros o go. apply ok_ret. intros w' hK' ->.
  destruct (PR _ go w' hK' eq_refl) as [pc th']. split; [|exact th'].
  refine (post_chain _ pc).
  intros r1 h1. destruct (CH r1 h1) as (rr & hrr & _ & _ & _ & rs). exists rr. split; [exact hrr|exact (rreds_rredk rs)].
Qed.

(** Two case heads ([vcase_step_t]; [ValueDriverSoundE.vcase_step_sound] on witnesses), modulo the
    branches ([branches_hyp]), for a let-free left stack. *)
Lemma case_head_cd m Γv w1 w2 g Γ E ci u pars inv pn pred cv brs ci' u' pars' inv' pn' pred' cv' brs' K1 K2 r1 r2 t t' :
  IHat g -> branches_hyp g m ->
  InvT m (Dneutral Γv w1 w2 (HCase ci u pars (Some inv) pn pred cv brs, K1)
    (HCase ci' u' pars' (Some inv') pn' pred' cv' brs', K2)) g Γ E ->
  crel Γv Γ -> wo w1 ->
  wit Γ w1 r1 -> oele (celt Γ E r1) g.(ValueTreeMeasure.g_c1) ->
  wit Γ w2 r2 -> oele (celt Γ E r2) g.(ValueTreeMeasure.g_c2) ->
  rredc Γ r1 t -> rredc Γ r2 t' ->
  tres (pview_t P w1) (HCase ci u pars (Some inv) pn pred cv brs, K1) ->
  rview_of (Σ := Σ) (declarations := declarations) Q wit Γ t (HCase ci u pars (Some inv) pn pred cv brs) K1 (phead_val P w1) ->
  rview_of (Σ := Σ) (declarations := declarations) Q wit Γ t' (HCase ci' u' pars' (Some inv') pn' pred' cv' brs') K2 (phead_val P w2) ->
  CD (orec_bind (plugsT otree P w1 K1) (fun pl =>
        vcase_step_t otree U oracle m P Γv ci u pars inv pn pred cv brs ci' u' pars' inv' pred' cv' brs' w1 K1 K2 pl)).
Proof.
  intros IH BH hI hc wo1 hw1 hc1 hw2 hc2 rt ru th1 vo1 vo2.
  destruct (wit_rtyped hw1) as [(T1 & tr1)]. destruct (typed_rred tr1 rt) as [tt].
  destruct (wit_rtyped hw2) as [(T2 & tr2)]. destruct (typed_rred tr2 ru) as [tu].
  pose proof (ValueTreeTotal.it_E _ _ _ _ _ _ _ _ _ _ _ _ _ _ hI) as hE.
  pose proof (wit_rctx hw1) as hcw.
  destruct (rview_case_inv vo1) as (p & c0 & brs0 & mdecl & idecl & -> & -> & hd & hcase1 & hc0 & hx1 & fo1).
  destruct (rview_case_inv vo2) as (p' & c0' & brs0' & mdecl' & idecl' & -> & -> & hd' & hcase2 & hc0' & _ & fo2).
  destruct hx1 as (x0 & t0 & hx0 & rx0 & fo0 & E0).
  apply cd_bind; [exact (plugs_cd fo0 E0 hx0 _ 0)|]. intros pl hpl.
  unfold vcase_step_t.
  destruct (eqb ci ci') eqn:eci; [|exact I]. apply ReflectEq.eqb_eq in eci. subst ci'.
  destruct (PCUICGlobalEnv.declared_inductive_inj
    (PCUICDeclarationTyping.declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (PCUICDeclarationTyping.declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd')) as [e1 e2].
  subst mdecl' idecl'. clear hd'.
  rewrite (vinductive_template Γ _ hcw).
  pose proof HS as (_ & _ & translated).
  destruct (StagedAgree.agree_declared_inductive_sum wfΣ translated hd)
    as [[rawmd [rawid [[block body] lookup']]]|pending];
    [|rewrite (StagedAgree.pending_inductive_none pending); cbv beta iota zeta; exact I].
  rewrite lookup'. cbv beta iota zeta.
  destruct (vno_lets rawmd.(Ast.Env.ind_params) && vno_lets rawid.(Ast.Env.ind_indices)
    && forallb (fun cd => vno_lets cd.(Ast.Env.cstr_args)) rawid.(Ast.Env.ind_ctors)) eqn:nolets; [|exact I].
  pose proof nolets as nolets0. apply andb_true_iff in nolets0 as [nolets0 nla].
  apply andb_true_iff in nolets0 as [nlp nli].
  assert (hpa : assumption_context mdecl.(ind_params)).
  { apply ValueTreeLazy.NL.V.SD.vno_lets_trans.
    rewrite <- (TemplateConversionFoundations.TemplateConversionCase.template_translated_parameters _ _ _ block). exact nlp. }
  assert (hia : assumption_context idecl.(ind_indices)).
  { apply ValueTreeLazy.NL.V.SD.vno_lets_trans.
    rewrite <- (TemplateConversionFoundations.TemplateConversionCase.template_translated_indices _ _ _ _ _ _ body). exact nli. }
  apply cd_andT; [exact I|]. intros hu. apply tres_ret_inv in hu. pose proof (same := hU _ _ hu).
  destruct (xframes_typed fo1 tt) as (X1 & [tx1]). destruct (xframes_typed fo2 tu) as (X2 & [tx2]).
  pose proof hcase1 as (hpars1 & hinv1 & hpc1 & _). pose proof hcase2 as (hpars2 & hinv2 & hpc2 & _).
  destruct (case_tele hc tx1 tx2 hd same hpars1 hinv1 hpars2 hinv2) as [tok tpost].
  pose proof (B1 := node_below Γ E _ r1 _ K1 t hE (wit_typed _ _ _ hw1) rt hc1 fo1 eq_refl).
  pose proof (B2 := node_below Γ E _ r2 _ K2 t' hE (wit_typed _ _ _ hw2) ru hc2 fo2 eq_refl).
  pose proof (A1 := case_args_below Γ E _ ci p c0 brs0 pars inv B1 hpars1 hinv1).
  pose proof (A2 := case_args_below Γ E _ ci p' c0' brs0' pars' inv' B2 hpars2 hinv2).
  destruct (PCUICConversionCongruence.case_node_data (sq wfΣ) hd (sq tx1)) as [[hret [hcs [side hbr]]]].
  destruct (PCUICConversionCongruence.case_node_data (sq wfΣ) hd (sq tx2)) as [[hret' [hcs' [side' hbr']]]].
  pose proof side as side0. destruct side0 as [_ wfpred cu _ cache _ _ ind_inst _ _ _ _].
  pose proof side' as side1. destruct side1 as [_ wfpred' cu' _ cache' _ _ ind_inst' _ _ _ _].
  assert (len : #|pars ++ inv| = #|pars' ++ inv'|).
  { pose proof (PCUICTyping.ctx_inst_length ind_inst) as l1. pose proof (PCUICTyping.ctx_inst_length ind_inst') as l2.
    unfold ind_telescope in l1, l2. rewrite ?context_assumptions_rev, ?context_assumptions_subst_instance in l1, l2.
    rewrite !length_app, (Forall2_length hpars1), (Forall2_length hinv1), (Forall2_length hpars2), (Forall2_length hinv2).
    rewrite <- !length_app. lia. }
  rewrite (TemplateConversionAgreements.TemplateConversionCaseTelescope.template_inductive_telescope_trans _ _ _ _ _ p.(puinst) block body).
  destruct (child (E' := E) IH (ValueTreeTotal.edge_side_telescope wfΣ hNorm hInj hComparison sn wit case_below blk_below case_lets
    Γv [] _ _ 0 (pars ++ inv) (pars' ++ inv') hI eq_refl ltac:(cbn; lia)
    (ValueTreeTotal.pos_args_Forall2 wit _ _ _ _ _ _ len A1 A2)) (conj hc tok)) as [DT PT].
  apply cd_andT; [apply cd_callR; exact DT|]. intros htel.
  destruct (tpost (PT _ (tres_callR m (Dtelescope Γv [] _ _ 0 (pars ++ inv) (pars' ++ inv')) _ htel) eq_refl)) as [targs].
  (* the scrutinee's type, injected *)
  pose proof (wfΓ := typing_wf_local tx1).
  destruct (PCUICConversionBoundary.conv_boundary_ind_telescope (wfΣ := wfΣ) wfΓ hd cu) as [telescope_wf _].
  assert (node_left : typing Σ Γ (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))
    (tSort (subst_instance p.(puinst) idecl.(ind_sort)))) by (eapply type_Ind; eassumption).
  assert (nodes : cumulSpec0 typing Σ Γ Conv (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))
    (tInd ci.(ci_ind) p'.(puinst) (p'.(pparams) ++ p'.(pindices))) (tSort (subst_instance p.(puinst) idecl.(ind_sort)))).
  { eapply cumul_Ind; [exact wfΓ|exact hd|exact cu|exact cu'|exact same|].
    exact (PCUICCumulativitySpec.cumul_ctx_inst_impl targs (fun _ _ _ c => c.1)). }
  set (tl := ind_telescope mdecl idecl p.(puinst)) in *.
  assert (atel : assumption_context tl).
  { unfold tl, ind_telescope. apply PCUICProjectionConversion.projection_assumption_context_instance.
    exact (ValueTreeLazy.NL.V.SD.assumption_context_app_ctx _ _ hpa hia). }
  pose proof (ltel := PCUICTyping.ctx_inst_length ind_inst).
  rewrite context_assumptions_rev, (PCUICSigmaCalculus.context_assumptions_context atel) in ltel.
  assert (lvals : (#|pars| + #|inv|)%nat = #|tl|).
  { rewrite (Forall2_length hpars1), (Forall2_length hinv1), <- length_app. exact ltel. }
  assert (ev : vrels (#|pars| + #|inv|) 0 = map trans (to_extended_list tl)).
  { rewrite lvals. exact (ValueTreeLazy.NL.V.SD.vrels_trans_vars _ atel). }
  rewrite ev.
  change (Ast.mkApps (Ast.tInd ci.(ci_ind) p.(puinst)) (map trans (to_extended_list tl)))
    with (trans (tInd ci.(ci_ind) p.(puinst) (to_extended_list tl))).
  pose proof (wtel0 := (PCUICConversionBoundary.conv_boundary_ind_telescope (wfΣ := wfΣ) (Γ := []) localenv_nil hd cu).1).
  rewrite app_context_nil_l in wtel0.
  assert (open_node : typing Σ (Γ ,,, tl) (tInd ci.(ci_ind) p.(puinst) (to_extended_list tl))
    (tSort (subst_instance p.(puinst) idecl.(ind_sort)))).
  { eapply (type_Ind Σ _ _ _ _ mdecl idecl); [exact telescope_wf|exact hd|exact cu|].
    exact (PCUICContextSelfInstantiation.ctx_inst_closed_self (wfΣ := wfΣ) wtel0 wfΓ). }
  pose proof (slargs := ValueTreeLazy.NL.V.SD.ctx_inst_subslet_assum wfΣ telescope_wf atel ind_inst).
  assert (ew : env_wit wit Γ (List.rev (pars ++ inv)) (List.rev (p.(pparams) ++ p.(pindices)))).
  { apply Forall2_rev. eapply Forall2_impl; [exact (Forall2_app hpars1 hinv1)|]. intros v a hv. exact hv. }
  destruct (H_inject Γ _ _ tl _ _ hcw ew slargs open_node) as [Di Ri].
  rewrite <- (proj1 hc) in Di, Ri.
  apply cd_bindO; [exact Di|]. intros ity hity.
  destruct (wit_self (Ri ity hity)) as (A' & hA' & rA').
  cbn [subst] in rA'. change (to_extended_list tl) with (to_extended_list_k tl 0) in rA'.
  rewrite (PCUICCtxInst.context_subst_subst_to_extended_list_k
    (PCUICCaseInstantiation.context_subst_assumption_context tl _ atel (eq_sym ltel))) in rA'.
  destruct (rred_cumul node_left rA') as [[cA' sA']].
  (* the scrutinees *)
  rewrite (TemplateConversionAgreements.TemplateConversionCasePositive.template_translated_sort _ _ _ _ _ _ body).
  assert (right_scrutinee : typing Σ Γ c0' (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))).
  { eapply type_Cumul; [exact hcs'|exact node_left|]. now apply cumul_Sym. }
  pose proof (ts1 := ValueTreeLazy.NL.V.D.typing_conv_type wfΣ hcs cA').
  pose proof (ts2 := ValueTreeLazy.NL.V.D.typing_conv_type wfΣ right_scrutinee cA').
  pose proof (S1 := B1 _ E _ (Red1aOrd.is_case_scr Σ Γ ci p c0 brs0) (Esub_same Γ E)).
  pose proof (S2 := B2 _ E _ (Red1aOrd.is_case_scr Σ Γ ci p' c0' brs0') (Esub_same Γ E)).
  destruct (child (E' := E) IH (ValueTreeTotal.edge_strict_compare wfΣ hNorm hInj hComparison sn wit wit_typed case_below blk_below case_lets
    Γv ity (subst_instance p.(puinst) idecl.(ind_sort)) cv cv' Γ E A' c0 c0' hI hE hA' hc0 hc0'
    (conj (ValueTreeMeasure.oelt_oele _ _ S1) (conj (ValueTreeMeasure.oelt_oele _ _ S2) (or_introl S1))))
    (conj hc (ex_intro _ A' (ex_intro _ _ (conj hA' (conj (sq sA') (conj eq_refl
      (conj (fun r hr => wit_typing hc0 ts1 hr) (fun r hr => wit_typing hc0' ts2 hr))))))))) as [DS _].
  apply cd_andT; [apply cd_callR; exact DS|]. intros hscr.
  destruct (H_vc m Γv Γ ity _ cv cv' A' _ c0 c0' hc hA' sA' eq_refl hc0 hc0' ts1 ts2
    (tres_callR m (Dcompare Γv ity _ cv cv') _ hscr)) as [scr].
  pose proof (scrT := conv_retarget scr hcs).
  (* the predicates *)
  destruct (vpred_types_cd hc tx1 hd lookup' nlp nli hpars1) as [DP RP].
  apply cd_bindO; [exact DP|]. intros ptys hptys. pose proof (hcp := RP ptys hptys).
  destruct (case_returns hc tx1 tx2 hd hpa hia same (sq targs) hpc1 hpc2 hcp) as (D1 & D2 & R12).
  apply cd_applyT; [exact D1|]. intros q1 hq1. apply cd_applyT; [exact D2|]. intros q2 hq2.
  destruct (R12 q1 q2 hq1 hq2) as (z1 & z2 & wz1 & rz1 & wz2 & rz2 & (Tz & [tz1]) & conv12).
  set (pc := case_predicate_context ci.(ci_ind) mdecl idecl p) in *.
  set (pc' := case_predicate_context ci.(ci_ind) mdecl idecl p') in *.
  pose proof (apc := ValueTreeLazy.NL.V.SD.assumption_predicate_context ci.(ci_ind) mdecl idecl p hpa hia).
  pose proof (apc' := ValueTreeLazy.NL.V.SD.assumption_predicate_context ci.(ci_ind) mdecl idecl p' hpa hia).
  assert (lpc : #|pc| = #|pc'|).
  { unfold pc, pc'. rewrite (case_predicate_context_length (ci := ci) wfpred), (case_predicate_context_length (ci := ci) wfpred').
    rewrite (All2_length cache), (All2_length cache'). reflexivity. }
  pose proof (hE1 := ValueTreeTotal.eassum_shift E Γ pc hE).
  pose proof (hE2 := ValueTreeTotal.eassum_shift E Γ pc' hE).
  pose proof (L1 := ValueTreeTotal.oele_lt_lt _ _ _ (rred_oele_c hE1 ltac:(constructor; eexists; exact hret) rz1)
    (B1 _ _ _ (Red1aOrd.is_case_ret Σ Γ ci mdecl idecl p c0 brs0 hd) (Esub_app Γ pc E))).
  destruct (PCUICConversionCongruence.case_predicate_ctx_conv (sq wfΣ) same hd (sq tx1) (sq tx2) (sq targs)) as [ccp].
  pose proof (L2 := ValueTreeTotal.oele_lt_lt _ _ _
    (ValueTreeMeasure.oele_trans _ _ _ (cel_retype_app Γ pc' pc _ z2 ccp (typing_wf_local hret) (wit_typed _ _ _ wz2) (eq_sym lpc) apc' apc)
      (rred_oele_c hE2 ltac:(constructor; eexists; exact hret') rz2))
    (B2 _ _ _ (Red1aOrd.is_case_ret Σ Γ ci mdecl idecl p' c0' brs0' hd) (Esub_app Γ pc' E))).
  rewrite <- lpc in L2.
  destruct (child (E' := Red1aOrdK.Eshift #|pc| E) IH (ValueTreeTotal.edge_strict_types wfΣ hNorm hInj hComparison sn wit wit_typed
    case_below blk_below case_lets (ptys ++ Γv) q1 q2 (Γ ,,, pc) (Red1aOrdK.Eshift #|pc| E) z1 z2 hI hE1 wz1 wz2
    (conj (ValueTreeMeasure.oelt_oele _ _ L1) (conj (ValueTreeMeasure.oelt_oele _ _ L2) (or_introl L1))))
    (conj hcp I)) as [DR _].
  apply cd_andT; [apply cd_callR; exact DR|]. intros hret12.
  destruct (H_vt m (ptys ++ Γv) (Γ ,,, pc) q1 q2 z1 z2 Tz hcp wz1 wz2 tz1
    (tres_callR m (Dtypes (ptys ++ Γv) q1 q2) _ hret12)) as [c12].
  destruct (conv12 Tz (sq c12)) as [returns].
  pose proof (right_return := PCUICContextConversionTyp.context_conversion_typing (wfΣ := wfΣ) ccp (typing_wf_local hret) hret').
  pose proof (sorts := PCUICNormalComplete.sort_of_type_unique wfΣ hNorm hInj
    (cumul_typing wfΣ _ Conv _ _ _ returns).2 right_return).
  (* the branches *)
  destruct (BH _ Γ E Γv ci p p' c0 c0' brs0 brs0' X1 X2 mdecl idecl rawmd rawid pars inv pred brs pars' inv' pred' brs'
    hI hc tx1 tx2 hd lookup' nolets hcase1 hcase2 same sorts targs returns B1 B2) as [DB SB].
  apply cd_andT; [exact DB|]. intros hb. destruct (SB hb) as [brconv].
  (* the case's type, and the frames *)
  destruct (case_guard_cd tx1 hd hcase1 hc0 apc) as [DG RG].
  apply cd_applyT; [exact DG|]. intros vl hvl. destruct (RG vl hvl) as (ul & hul & [cul]).
  pose proof (tyF := type_Case Σ Γ ci p c0 brs0 p.(pindices) p.(psort) mdecl idecl hd hret hcs side hbr
    (cumul_typing wfΣ _ Conv _ _ _ cul).1).
  pose proof (tyU := type_Cumul _ _ _ _ _ _ tyF (cumul_typing wfΣ _ Conv _ _ _ cul).2 cul).
  destruct (PCUICConversionCongruence.case_frame_conversion (sq wfΣ) same sorts hd (sq tx1) (sq tx2) (sq targs)
    (sq scrT) (sq returns) (sq brconv)) as [heads].
  exact (neutral_frames_pl m Γv w1 w2 _ _ g Γ E _ K1 K2 _ _ t t' r1 r2 vl ul pl IH hI hc wo1 hw1 hc1 hw2 hc2
    rt ru th1 I x0 t0 hx0 rx0 fo0 E0 fo1 fo2 hul tyU (conv_retarget heads tyU) hpl).
Qed.

Lemma row_neutral m Γv w1 w2 hK1 hK2 g Γ E : qwit_spec -> IHat g ->
  InvT m (Dneutral Γv w1 w2 hK1 hK2) g Γ E ->
  Ext (Dneutral Γv w1 w2 hK1 hK2) Γ -> row_ok m (Dneutral Γv w1 w2 hK1 hK2) Γ.
Proof.
  intros QW IH hI hX. pose proof (BH := branches_ok g m IH pred_lift). split; [|intros; exact I].
  destruct hK1 as [h1 K1], hK2 as [h2 K2].
  pose proof hX as [hc (wo1 & wo2 & th1 & th2)]. change (crel Γv Γ) in hc.
  destruct (ValueTreeTotal.inv_side wfΣ hNorm hInj hComparison sn wit case_below blk_below case_lets hI eq_refl)
    as (_ & _ & _ & (r1 & hw1 & hc1) & (r2 & hw2 & hc2)).
  pose proof wo1 as (v1 & hv1 & Γ1 & s1 & hs1). pose proof wo2 as (v2 & hv2 & xv2).
  destruct (proj2 (H_view Γ v1 w1 r1 (ex_intro _ Γ1 (ex_intro _ s1 hs1)) hv1 hw1) _ th1) as (t & rt & vo1 & _).
  destruct (proj2 (H_view Γ v2 w2 r2 xv2 hv2 hw2) _ th2) as (u & ru & vo2 & _).
  destruct (wit_rtyped hw1) as [(T1 & tr1)]. destruct (typed_rred tr1 rt) as [tt].
  destruct (wit_rtyped hw2) as [(T2 & tr2)]. destruct (typed_rred tr2 ru) as [tu].
  pose proof (ValueTreeTotal.it_E _ _ _ _ _ _ _ _ _ _ _ _ _ _ hI) as hE.
  pose proof (wit_rctx hw1) as hcw.
  (* ARCH-S: [w1] is a weak head, no weak head re-taken *)
  cbn [drbody].
  assert (QN : forall a ra, wit Γ a ra -> Dom (Cdr U oracle m P (Dqnode Γv a))).
  { intros a ra wa. exact (proj1 (child (E' := E) IH (ValueTreeTotal.edge_side_qnode wfΣ hNorm hInj hComparison sn wit wit_typed
      case_below blk_below case_lets Γv a ra hI eq_refl wa) (conj hc I))). }
  apply cd_bind; [|intros; apply vreject_cd;
    [exact (vqok_cd m Γv _ Γ v1 w1 r1 QW (ex_intro _ Γ1 (ex_intro _ s1 hs1)) hv1 hw1 th1 QN)
    |exact (vqok_cd m Γv _ Γ v2 w2 r2 QW xv2 hv2 hw2 th2 QN)]].
  cbn [fst snd] in vo1, vo2.
  pose proof (FR := fun x1 x2 ty F hh => neutral_frames_cd m Γv w1 w2 (h1, K1) (h2, K2) g Γ E h1 K1 K2 x1 x2 t u r1 r2 ty F
    IH hI hc wo1 hw1 hc1 hw2 hc2 rt ru th1 hh).
  destruct h1, h2; try exact I; try solve [destruct K1; [destruct K2|]; exact I]; try solve [destruct pinv; exact I].
  - (* HInd *)
    destruct (rview_ind_inv vo1) as (args1 & vs1 & K01 & -> & hvs1 & fo1).
    destruct (rview_ind_inv vo2) as (args2 & vs2 & K02 & -> & hvs2 & fo2).
    match goal with |- CD (if ?b then _ else _) => destruct b eqn:eb; [|exact I] end.
    assert (ei : i0 = i).
    { destruct (vsame_g (ot_decl_of otree P) w1 w2) eqn:es.
      - unfold vsame_g in es.
        destruct (ot_decl_of otree P w1) as [[n1 D1]|] eqn:d1; [|discriminate].
        destruct (ot_decl_of otree P w2) as [[n2 D2]|] eqn:d2; [|discriminate].
        apply Pos.eqb_eq in es. subst n2.
        pose proof (H_hd Γ Γ w1 w2 r1 r2 _ _ _ _ n1 D1 D2 (KInd i) (KInd i0) hw1 hw2 th1 th2 d1 d2 eq_refl eq_refl) as e.
        congruence.
      - symmetry. apply ReflectEq.eqb_eq. exact eb. }
    subst i0.
    apply cd_andT; [exact I|]. intros hu. apply tres_ret_inv in hu.
    destruct (proj1 (H_tl Γ w1 r1 _ hw1 th1) i u0 eq_refl) as [etel dinj].
    destruct (ot_tele otree P (DInd w1)) as [tel|] eqn:et; [|exact I].
    destruct (vsplit_args (vnorm (VGViewHolds.vapp_frame vs1 K01))) as [a1|] eqn:sp1; [|exact I].
    destruct (vsplit_args (vnorm (VGViewHolds.vapp_frame vs2 K02))) as [a2|] eqn:sp2; [|exact I].
    destruct (xsplit_node fo1 (fun zs T h => ltac:(eapply SB.ind_spine_nil; eauto using wfΣ, hInj)) tt sp1) as [-> ->].
    destruct (xsplit_node fo2 (fun zs T h => ltac:(eapply SB.ind_spine_nil; eauto using wfΣ, hInj)) tu sp2) as [-> ->].
    destruct (PCUICAlphaAdmissible.inversion_tInd (wfΣ := wfΣ) tt) as [md' [id' [context [declared [cu left_args]]]]].
    destruct (PCUICAlphaAdmissible.inversion_tInd (wfΣ := wfΣ) tu) as [md0 [id0 [_ [declared1 [cv right_args]]]]].
    destruct (PCUICGlobalEnv.declared_inductive_inj
      (PCUICDeclarationTyping.declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
      (PCUICDeclarationTyping.declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared1)) as [-> ->].
    pose proof (instances := hU _ _ hu).
    assert (back : PCUICEquality.cmp_universe_instance (compare_universe Σ Conv) u1 u0) by (now symmetry).
    assert (right_at_left : PCUICCumulativitySpec.ctx_inst (typing Σ) Γ args2 (List.rev (ind_telescope md' id' u0))).
    { unfold ind_telescope in right_args |- *.
      exact (PCUICCtxInst.ctx_inst_instances (wfΣ := wfΣ) (PCUICConversionBoundary.conv_boundary_ind_lookup (wfΣ := wfΣ) declared) cv cu back context
        (PCUICConversionBoundary.conv_boundary_ind_telescope_decl (wfΣ := wfΣ) declared) right_args). }
    destruct (PCUICConversionBoundary.conv_boundary_ind_telescope (wfΣ := wfΣ) context declared cu) as [telescope_wf _].
    assert (wf_tel : ∥ wf_local Σ (Γ ,,, [] ,,, List.rev (List.rev (ind_telescope md' id' u0))) ∥).
    { rewrite List.rev_involutive. exact (sq telescope_wf). }
    pose proof HS as (_ & _ & translated).
    destruct (StagedAgree.agree_declared_inductive_sum wfΣ translated declared)
      as [[rawmd [rawid [[block body] lookup']]]|pending];
      [|rewrite (proj1 hcw), (StagedAgree.pending_inductive_none pending) in etel; discriminate etel].
    rewrite (proj1 hcw), lookup' in etel. cbn [option_map] in etel. injection etel as ->.
    rewrite (TemplateConversionAgreements.TemplateConversionCaseTelescope.template_inductive_telescope_trans _ _ _ _ _ u0 block body) in dinj |- *.
    refine (neutral_tele_cd m Γv w1 w2 _ _ g Γ E _ args1 args2 vs1 vs2 _ IH hI hc wf_tel left_args right_at_left hvs1 hvs2 _ _
      (inj_good_decl _ _ (fun j decl e => dinj _ j decl eq_refl e))).
    + exact (node_args_below Γ E _ r1 _ vs1 args1 hE (wit_typed _ _ _ hw1) rt hc1 eq_refl
        (fun a ha => let '(ex_intro k hk) := In_nth_error _ _ ha in Red1aOrd.is_ind_arg Σ Γ i u0 args1 k a hk) hvs1).
    + exact (node_args_below Γ E _ r2 _ vs2 args2 hE (wit_typed _ _ _ hw2) ru hc2 eq_refl
        (fun a ha => let '(ex_intro k hk) := In_nth_error _ _ ha in Red1aOrd.is_ind_arg Σ Γ i u1 args2 k a hk) hvs2).
  - (* HConstruct *)
    destruct (rview_construct_inv vo1) as (args1 & vs1 & K01 & -> & hvs1 & fo1).
    destruct (rview_construct_inv vo2) as (args2 & vs2 & K02 & -> & hvs2 & fo2).
    match goal with |- CD (if ?b then _ else _) => destruct b eqn:eb; [|exact I] end.
    assert (ei : i0 = i /\ k0 = k).
    { destruct (vsame_g (ot_decl_of otree P) w1 w2) eqn:es.
      - unfold vsame_g in es.
        destruct (ot_decl_of otree P w1) as [[n1 D1]|] eqn:d1; [|discriminate].
        destruct (ot_decl_of otree P w2) as [[n2 D2]|] eqn:d2; [|discriminate].
        apply Pos.eqb_eq in es. subst n2.
        pose proof (H_hd Γ Γ w1 w2 r1 r2 _ _ _ _ n1 D1 D2 (KCtor i k) (KCtor i0 k0) hw1 hw2 th1 th2 d1 d2 eq_refl eq_refl) as e.
        injection e as e1 e2; split; congruence.
      - apply andb_true_iff in eb as [e1 e2]. apply ReflectEq.eqb_eq in e1. apply Nat.eqb_eq in e2. auto. }
    destruct ei as [-> ->].
    apply cd_andT; [exact I|]. intros hu. apply tres_ret_inv in hu.
    destruct (proj2 (H_tl Γ w1 r1 _ hw1 th1) i k u0 eq_refl) as [etel dinj].
    destruct (ot_tele otree P (DCtor w1)) as [tel|] eqn:et; [|exact I].
    destruct (vsplit_args (vnorm (VGViewHolds.vapp_frame vs1 K01))) as [a1|] eqn:sp1; [|exact I].
    destruct (vsplit_args (vnorm (VGViewHolds.vapp_frame vs2 K02))) as [a2|] eqn:sp2; [|exact I].
    destruct (xsplit_node fo1 (fun zs T h => ltac:(eapply SB.construct_spine_nil; eauto using wfΣ, hInj)) tt sp1) as [-> ->].
    destruct (xsplit_node fo2 (fun zs T h => ltac:(eapply SB.construct_spine_nil; eauto using wfΣ, hInj)) tu sp2) as [-> ->].
    destruct (PCUICAlphaAdmissible.inversion_tConstruct (wfΣ := wfΣ) tt) as [md' [id' [cd' [context [declared [cu left_args]]]]]].
    destruct (PCUICAlphaAdmissible.inversion_tConstruct (wfΣ := wfΣ) tu) as [md0 [id0 [cd0 [_ [declared1 [cv right_args]]]]]].
    destruct (PCUICGlobalEnv.declared_constructor_inj
      (PCUICDeclarationTyping.declared_constructor_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
      (PCUICDeclarationTyping.declared_constructor_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared1)) as [-> [-> <-]].
    pose proof (instances := hU _ _ hu).
    assert (back : PCUICEquality.cmp_universe_instance (compare_universe Σ Conv) u1 u0) by (now symmetry).
    pose proof (right_at_left := PCUICComputationalNormalSound.ComputationalSoundness.constructor_telescope_at_compared_instance
      wfΣ declared tu cu back).
    pose proof (telescope_wf := PCUICConversionBoundary.conv_boundary_cstr_telescope (wfΣ := wfΣ) context declared cu).
    assert (wf_tel : ∥ wf_local Σ (Γ ,,, [] ,,, List.rev (List.rev (cstr_telescope i md' cd' u0))) ∥).
    { rewrite List.rev_involutive. exact (sq telescope_wf). }
    pose proof HS as (_ & _ & translated).
    destruct (StagedAgree.agree_declared_constructor wfΣ translated declared)
      as [rawmd [block lookup']].
    rewrite (proj1 hcw), lookup' in etel. cbn [option_map] in etel. injection etel as ->.
    rewrite (TemplateConversionAgreements.TemplateConversionRecordTelescope.template_constructor_telescope_trans (Σ := Σ) i md' cd' rawmd u0 block cu) in dinj |- *.
    refine (neutral_tele_cd m Γv w1 w2 _ _ g Γ E _ args1 args2 vs1 vs2 _ IH hI hc wf_tel left_args right_at_left hvs1 hvs2 _ _
      (inj_good_decl _ _ (fun j decl e => dinj _ j decl eq_refl e))).
    + exact (node_args_below Γ E _ r1 _ vs1 args1 hE (wit_typed _ _ _ hw1) rt hc1 eq_refl
        (fun a ha => let '(ex_intro kk hk) := In_nth_error _ _ ha in Red1aOrd.is_construct_arg Σ Γ i k u0 args1 kk a hk) hvs1).
    + exact (node_args_below Γ E _ r2 _ vs2 args2 hE (wit_typed _ _ _ hw2) ru hc2 eq_refl
        (fun a ha => let '(ex_intro kk hk) := In_nth_error _ _ ha in Red1aOrd.is_construct_arg Σ Γ i k u1 args2 kk a hk) hvs2).
  - (* HLevel *)
    destruct (Nat.eqb_spec l l0) as [<-|]; [|exact I].
    destruct (level_type Γv l) as [ty|] eqn:lt; [|exact I].
    destruct (rview_head_inv vo1) as (x1 & ho1 & hx1 & fo1).
    destruct (rview_head_inv vo2) as (x2 & ho2 & _ & fo2).
    inversion ho1 as [| | |l1 hl1| | |]; subst. inversion ho2; subst.
    pose proof hc as (len & _ & [wfΓ] & cw).
    destruct (nth_error Γ (#|Γ| - 1 - l)) as [d|] eqn:nd; [|apply nth_error_None in nd; lia].
    unfold level_type in lt. rewrite len in lt.
    destruct (cw _ _ _ lt nd) as (T & s & hT & [cT]).
    pose proof (tR := type_Rel Σ Γ _ d wfΓ nd).
    pose proof (tTs := (cumul_typing wfΣ _ Conv _ _ _ cT).2).
    pose proof (tR' := type_Cumul _ _ _ _ _ _ tR tTs cT).
    destruct hx1 as (x0 & t0 & hx0 & rx0 & fo0 & tt0).
    exact (FR _ _ ty T I x0 t0 hx0 rx0 fo0 tt0 fo1 fo2 hT tR' (cumul_Refl typing Σ Γ Conv _ T tR')).
  - (* HConst *)
    destruct (rview_head_inv vo1) as (x1 & ho1 & hx1 & fo1).
    destruct (rview_head_inv vo2) as (x2 & ho2 & _ & fo2).
    inversion ho1; subst. inversion ho2; subst.
    match goal with |- CD (if ?b then _ else _) => destruct b eqn:eb; [|exact I] end.
    assert (ec : c0 = c).
    { destruct (vsame_g (ot_decl_of otree P) w1 w2) eqn:es.
      - unfold vsame_g in es.
        destruct (ot_decl_of otree P w1) as [[n1 D1]|] eqn:d1; [|discriminate].
        destruct (ot_decl_of otree P w2) as [[n2 D2]|] eqn:d2; [|discriminate].
        apply Pos.eqb_eq in es. subst n2.
        pose proof (H_hd Γ Γ w1 w2 r1 r2 _ _ _ _ n1 D1 D2 (KConst c) (KConst c0) hw1 hw2 th1 th2 d1 d2 eq_refl eq_refl) as e.
        congruence.
      - symmetry. apply ReflectEq.eqb_eq. exact eb. }
    subst c0.
    apply cd_andT; [exact I|]. intros hu. apply tres_ret_inv in hu.
    destruct (ot_decl_of otree P w1) as [[k D]|] eqn:ed; [|exact I].
    destruct D as [cb|]; try exact I.
    destruct (H_dc Γ w1 r1 (HConst c u0, K1) hw1 th1 c u0 eq_refl k cb ed) as [lk dj].
    destruct (xframes_typed fo1 tt) as (X1 & [tx1]). destruct (xframes_typed fo2 tu) as (X2 & [tx2]).
    destruct (PCUICAlphaAdmissible.inversion_tConst (wfΣ := wfΣ) tx1) as [decl [wfΓ [declared cu1]]].
    destruct (PCUICConversionCongruence.const_node_data (sq wfΣ) declared (sq tx2)) as [[_ cu2]].
    pose proof HS as (_ & _ & translated).
    rewrite (proj1 hcw) in lk.
    rewrite (StagedAgree.agree_declared_constant wfΣ translated c decl declared) in lk.
    injection lk as <-. cbn [trans_constant_body Ast.Env.cst_type] in dj.
    rewrite <- TemplateConversionFoundations.TemplateConversionTranslation.trans_subst_instance in dj.
    pose proof (fF := type_Const Σ Γ c u0 decl wfΓ declared cu1).
    destruct (PCUICAnnotatedTypingBoundary.annotated_typing_boundary (wfΣ := wfΣ) fF) as [sc sortedc].
    destruct (H_dinject Γ (DConstTy w1) 0 [] [] [] _ _ dj hcw (Forall2_nil _) (emptyslet _ _) sortedc) as [D1 R1].
    rewrite (proj1 hc).
    apply cd_bindO; [exact D1|]. intros ty hty.
    destruct (wit_self (R1 ty hty)) as (F & hF & rF). rewrite subst_empty in rF.
    destruct (typing_rred_ty fF sortedc rF) as [tF].
    pose proof (conv := cumul_Const typing Σ Γ Conv c decl u0 u1 wfΓ declared cu1 cu2 (hU _ _ hu)).
    destruct hx1 as (x0 & t0 & hx0 & rx0 & fo0 & tt0).
    exact (FR _ _ ty F I x0 t0 hx0 rx0 fo0 tt0 fo1 fo2 hF tF (conv_retarget conv tF)).
  - (* HFix *)
    destruct (Nat.eqb_spec idx idx0) as [<-|]; [|exact I].
    destruct (rview_fix_inv vo1) as (ds & bo1 & hx1 & fo1 & E1).
    destruct (rview_fix_inv vo2) as (es & bo2 & _ & fo2 & _).
    destruct (xframes_typed fo1 tt) as (X1 & [tx1]). destruct (xframes_typed fo2 tu) as (X2 & [tx2]).
    destruct (PCUICAlphaAdmissible.inversion_tFix (wfΣ := wfΣ) tx1) as [decl [wfΓ [guard [selected [ltypes [lbodies [wfb hob]]]]]]].
    destruct (PCUICAlphaAdmissible.inversion_tFix (wfΣ := wfΣ) tx2) as [decl' [_ [guard' [selected' [rtypes [rbodies [wfb' hob']]]]]]].
    pose proof (PCUICConversionCongruence.fix_block_context_wf (sq wfΣ) (sq tx1)) as wf1.
    pose proof (PCUICConversionCongruence.fix_block_context_wf (sq wfΣ) (sq tx2)) as wf2.
    assert (BO : ValueTreeTotal.block_ok (Σ := Σ) wit blk_below Γ E g.(ValueTreeMeasure.g_c1) g.(ValueTreeMeasure.g_c2) mfix mfix0).
    { apply block_ok_of.
      - exact (blk_types_of Γ E _ r1 _ K1 t mfix ds hE (wit_typed _ _ _ hw1) rt hc1 fo1 eq_refl
          (fun i d e => Red1aOrd.is_fix_ty Σ Γ ds idx i d e) bo1).
      - exact (blk_types_of Γ E _ r2 _ K2 u mfix0 es hE (wit_typed _ _ _ hw2) ru hc2 fo2 eq_refl
          (fun i d e => Red1aOrd.is_fix_ty Σ Γ es idx i d e) bo2).
      - exact (blk_below_of Γ E _ r1 _ K1 t mfix ds hE (wit_typed _ _ _ hw1) rt hc1 fo1 eq_refl
          (fun i d e => Red1aOrd.is_fix_body Σ Γ ds idx i d e) bo1 wf1 (sq ltypes) (sq lbodies)).
      - exact (blk_below_of Γ E _ r2 _ K2 u mfix0 es hE (wit_typed _ _ _ hw2) ru hc2 fo2 eq_refl
          (fun i d e => Red1aOrd.is_fix_body Σ Γ es idx i d e) bo2 wf2 (sq rtypes) (sq rbodies)). }
    destruct (child (E' := E) IH (ValueTreeTotal.edge_side_block wfΣ hNorm hInj hComparison sn wit case_below blk_below case_lets
      Γv mfix mfix0 hI eq_refl ltac:(cbn; lia) BO) (conj hc I)) as [DB PB].
    apply cd_andT; [apply cd_callR; exact DB|]. intros hB.
    pose proof (PB _ (tres_callR m (Dblock Γv mfix mfix0) _ hB) eq_refl ds es bo1 bo2 wf1 wf2 (sq ltypes) (sq rtypes) (sq lbodies) (sq rbodies)) as [cm].
    destruct (nth_error mfix idx) as [[[[na ty] ra] b]|] eqn:nm; [|exact I].
    pose proof (fF := type_Fix Σ Γ ds idx decl wfΓ guard selected ltypes lbodies wfb hob).
    assert (conv : cumulSpec0 typing Σ Γ Conv (tFix ds idx) (tFix es idx) decl.(dtype)) by (eapply cumul_Fix; eassumption).
    destruct (proj2 bo1 idx na ty ra b decl nm selected) as (_ & _ & mty & _).
    exact (FR _ _ ty _ I _ t hx1 (ValueTypedChain.rredc_refl _ _) fo1 E1 fo1 fo2 mty fF conv).
  - (* HCoFix *)
    destruct (Nat.eqb_spec idx idx0) as [<-|]; [|exact I].
    destruct (rview_head_inv vo1) as (x1 & ho1 & hx1 & fo1).
    destruct (rview_head_inv vo2) as (x2 & ho2 & _ & fo2).
    inversion ho1 as [| | | | |? ds ? bo1| ]; subst. inversion ho2 as [| | | | |? es ? bo2| ]; subst.
    destruct (xframes_typed fo1 tt) as (X1 & [tx1]). destruct (xframes_typed fo2 tu) as (X2 & [tx2]).
    destruct (PCUICAlphaAdmissible.inversion_tCoFix (wfΣ := wfΣ) tx1) as [decl [wfΓ [guard [selected [ltypes [lbodies wfb]]]]]].
    destruct (PCUICAlphaAdmissible.inversion_tCoFix (wfΣ := wfΣ) tx2) as [decl' [_ [guard' [selected' [rtypes [rbodies wfb']]]]]].
    pose proof (PCUICConversionCongruence.cofix_block_context_wf (sq wfΣ) (sq tx1)) as wf1.
    pose proof (PCUICConversionCongruence.cofix_block_context_wf (sq wfΣ) (sq tx2)) as wf2.
    assert (BO : ValueTreeTotal.block_ok (Σ := Σ) wit blk_below Γ E g.(ValueTreeMeasure.g_c1) g.(ValueTreeMeasure.g_c2) mfix mfix0).
    { apply block_ok_of.
      - exact (blk_types_of Γ E _ r1 _ K1 t mfix ds hE (wit_typed _ _ _ hw1) rt hc1 fo1 eq_refl
          (fun i d e => Red1aOrd.is_cofix_ty Σ Γ ds idx i d e) bo1).
      - exact (blk_types_of Γ E _ r2 _ K2 u mfix0 es hE (wit_typed _ _ _ hw2) ru hc2 fo2 eq_refl
          (fun i d e => Red1aOrd.is_cofix_ty Σ Γ es idx i d e) bo2).
      - exact (blk_below_of Γ E _ r1 _ K1 t mfix ds hE (wit_typed _ _ _ hw1) rt hc1 fo1 eq_refl
          (fun i d e => Red1aOrd.is_cofix_body Σ Γ ds idx i d e) bo1 wf1 (sq ltypes) (sq lbodies)).
      - exact (blk_below_of Γ E _ r2 _ K2 u mfix0 es hE (wit_typed _ _ _ hw2) ru hc2 fo2 eq_refl
          (fun i d e => Red1aOrd.is_cofix_body Σ Γ es idx i d e) bo2 wf2 (sq rtypes) (sq rbodies)). }
    destruct (child (E' := E) IH (ValueTreeTotal.edge_side_block wfΣ hNorm hInj hComparison sn wit case_below blk_below case_lets
      Γv mfix mfix0 hI eq_refl ltac:(cbn; lia) BO) (conj hc I)) as [DB PB].
    apply cd_andT; [apply cd_callR; exact DB|]. intros hB.
    pose proof (PB _ (tres_callR m (Dblock Γv mfix mfix0) _ hB) eq_refl ds es bo1 bo2 wf1 wf2 (sq ltypes) (sq rtypes) (sq lbodies) (sq rbodies)) as [cm].
    destruct (nth_error mfix idx) as [[[[na ty] ra] b]|] eqn:nm; [|exact I].
    pose proof (fF := type_CoFix Σ Γ ds idx decl wfΓ guard selected ltypes lbodies wfb).
    assert (conv : cumulSpec0 typing Σ Γ Conv (tCoFix ds idx) (tCoFix es idx) decl.(dtype)) by (eapply cumul_CoFix; eassumption).
    destruct (proj2 bo1 idx na ty ra b decl nm selected) as (_ & _ & mty & _).
    destruct hx1 as (x0 & t0 & hx0 & rx0 & fo0 & tt0).
    exact (FR _ _ ty _ I x0 t0 hx0 rx0 fo0 tt0 fo1 fo2 mty fF conv).
  - (* HCase *) destruct pinv as [inv1|], pinv0 as [inv2|]; try exact I.
    exact (case_head_cd m Γv w1 w2 g Γ E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K1 K2 r1 r2 t u IH BH hI hc wo1 hw1 hc1 hw2 hc2
      rt ru th1 vo1 vo2).
Qed.

(** ** Row [Dreduce] (WP-Q Q5: the dispatcher of §2.14 U4 with D7; the rigid end takes the quotient
    step ([Dquot]), then the singleton step, at either [delta]; every reduct is a [red1a_k*] one) *)

Lemma ok_callR m c (Post : drresult c -> Prop) : Dom (Cdr U oracle m P c) ->
  (forall v, G (Cdr U oracle m P c) v -> Post v) ->
  CD (callR U oracle m P c) /\ forall v, tres (callR U oracle m P c) v -> Post v.
Proof. intros d h. split; [exact (cd_callR m c d)|]. intros v hv. exact (h v (tres_callR m c v hv)). Qed.

Lemma row_reduce m Γv delta v g Γ E : IHat g -> InvT m (Dreduce Γv delta v) g Γ E -> Ext (Dreduce Γv delta v) Γ ->
  row_ok m (Dreduce Γv delta v) Γ.
Proof.
  intros IH hI hX. pose proof (proj1 hX) as hc. change (crel Γv Γ) in hc.
  destruct (ValueTreeTotal.inv_reduce wfΣ hNorm hInj hComparison sn wit case_below blk_below case_lets hI eq_refl) as (_ & _ & r0 & o0 & _ & hr0 & _).
  pose proof (ValueTreeTotal.it_E _ _ _ _ _ _ _ _ _ _ _ _ _ _ hI) as hE.
  set (Post := fun o : option (tvalue * vview) => forall w' hK', o = Some (w', hK') ->
    (if delta then reduced true Γ v w' else reduced false Γ v w' /\ tpres Γ v w') /\ tres (pview_t P w') hK').
  assert (NO : Post None) by (intros w' hK' e; discriminate e).
  change (OKt Post (drbody otree U oracle m P (Dreduce Γv delta v))). cbn [drbody].
  apply ok_whnf; [exact NO|exact (proj1 (H_whnf Γ v r0 hr0))|]. intros w hw.
  assert (WR : forall r, wit Γ v r -> exists r', wit Γ w r' /\ rredk Γ r r').
  { intros r hr. destruct (whnf_rred Γ v w hw r hr) as (r' & h1 & h2). exists r'. split; [exact h1|exact (rredc_rredk h2)]. }
  assert (WO : wo w) by (exists v; split; [exact hw|exists Γ, r0; exact hr0]).
  assert (LE : forall r, wit Γ v r -> exists r', wit Γ w r' /\ Red1aOrdK.ele (Σ := Σ) (Γ, E, r') (Γ, E, r) /\
              (ValueTreeTotal.bare E r -> ValueTreeTotal.bare E r')).
  { intros r hr. destruct (WR r hr) as (r' & h1 & h2). exists r'. split; [exact h1|]. split.
    - exact (ValueTreeTotal.rred_k_ele wfΣ hInj (wit_typed _ _ _ hr) (rredk_k h2)).
    - intros hb. rewrite (ValueTreeTotal.rred_k_bare hE hb (rredk_k h2)). exact hb. }
  (* a strict reduct [x] of [w] (after a δ step or a quotient step): the loop's child *)
  assert (STEP : forall x, (forall r, wit Γ w r -> exists r', wit Γ x r' /\ rreds Γ r r') ->
            OKt Post (callR U oracle m P (Dreduce Γv delta x))).
  { intros x hx.
    assert (VX : forall r, wit Γ v r -> exists r', wit Γ x r' /\ rreds Γ r r').
    { intros r hr. destruct (WR r hr) as (r1 & h1 & e1). destruct (hx r1 h1) as (r2 & h2 & e2).
      exists r2. split; [exact h2|exact (rredk_rreds e1 e2)]. }
    assert (LT : forall r, wit Γ v r -> ~ ValueTreeTotal.bare E r /\
                   exists r', wit Γ x r' /\ Red1aOrdK.elt (Σ := Σ) (Γ, E, r') (Γ, E, r)).
    { intros r hr. destruct (VX r hr) as (r' & h1 & e1). split; [exact (rreds_not_bare hE e1)|].
      exists r'. split; [exact h1|exact (rreds_elt (wit_typed _ _ _ hr) e1)]. }
    destruct (child (E' := E) IH (ValueTreeTotal.edge_reduce_reduce wfΣ hNorm hInj hComparison sn wit wit_typed
      case_below blk_below case_lets m Γv delta v x g Γ E hI LT) (conj hc I)) as [D Po].
    apply (ok_callR m (Dreduce Γv delta x) Post D). intros o go w' hK' ->.
    destruct (Po _ go w' hK' eq_refl) as [pc th]. split; [|exact th].
    refine (post_chain _ pc).
    intros r hr. destruct (VX r hr) as (r' & h1 & e1). exists r'. split; [exact h1|exact (rreds_rredk e1)]. }
  (* ARCH-S: the ONE view of the weak head, taken here and handed down *)
  destruct (whnf_rred Γ v w hw r0 hr0) as (rw & hrw & _).
  apply ok_bind; [exact (proj1 (H_view Γ v w rw (ex_intro _ Γ (ex_intro _ r0 hr0)) hw hrw))|]. intros hK hK'.
  assert (STUCK : OKt Post (orec_bind (callR U oracle m P (Dquot Γv w hK)) (fun o : option (option tvalue) =>
        match o with
        | Some (Some r) => callR U oracle m P (Dreduce Γv delta r)
        | Some None => callR U oracle m P (Dsingleton Γv delta w hK)
        | None => o_ret None
        end))).
  { destruct (child (E' := E) IH (ValueTreeTotal.edge_reduce_quot wfΣ hNorm hInj hComparison sn wit
      case_below blk_below case_lets m Γv delta v w hK g Γ E hI LE) (conj hc (conj WO hK'))) as [DQ PQ].
    apply ok_bind; [apply cd_callR; exact DQ|]. intros o ho. pose proof (tres_callR m (Dquot Γv w hK) o ho) as go.
    destruct o as [[x|]|].
    - apply STEP. exact (PQ _ go x eq_refl).
    - destruct (child (E' := E) IH (ValueTreeTotal.edge_reduce_singleton wfΣ hNorm hInj hComparison sn wit
        case_below blk_below case_lets m Γv delta v w hK g Γ E hI LE) (conj hc (conj WO hK'))) as [DS PS].
      apply (ok_callR m (Dsingleton Γv delta w hK) Post DS). intros o' go' w' hK'' ->.
      destruct (PS _ go' w' hK'' eq_refl) as [pc th]. split; [|exact th].
      exact (post_chain WR pc).
    - apply ok_ret. exact NO. }
  destruct delta; [|exact STUCK].
  destruct (vflex (fst hK)) eqn:Ef; [|exact STUCK].
  apply ok_rec; [exact (proj1 (H_unfold1 Γ w rw hrw))|]. intros [[w'|]|] hu.
  - apply STEP. intros r hr. destruct (proj2 (H_unfold1 Γ w r hr) w' hu) as (r2 & h2 & c2 & e2).
    exists r2. split; [exact h2|]. apply rred1_rreds; [|exact c2]. apply (e2 hK hK'). rewrite Ef. discriminate.
  - exact STUCK.
  - apply ok_ret. exact NO.
Qed.

(** ** Row [Dquot] (WP-Q Q5, LAZY_URP_NOFUEL §2.14 U7) *)

Lemma vapp_run_split (K : list (vframe tvalue)) :
  fst (vapp_run K) ++ snd (vapp_run K) = K /\ Forall fapp (fst (vapp_run K)).
Proof.
  induction K as [|F K ih]; [split; [reflexivity|constructor]|].
  destruct F as [xs|ci u pars inv pn pred brs|p|fa]; cbn [vapp_run]; try (split; [reflexivity|constructor]).
  destruct (vapp_run K) as [a b]. cbn [fst snd app] in ih |- *. destruct ih as [e f].
  split; [rewrite e; reflexivity|constructor; [exact I|exact f]].
Qed.

Lemma f2_nth_map {Γ} vs zs n v : Forall2 (fun v a => wit Γ v a) vs (map aa_arg zs) -> nth_error vs n = Some v ->
  exists z, nth_error zs n = Some z /\ wit Γ v z.(aa_arg).
Proof.
  intros h e. destruct (Forall2_nth_error_Some_l _ _ _ _ _ _ _ e h) as (x & ex & hx).
  rewrite nth_error_map in ex. destruct (nth_error zs n) as [z|]; [|discriminate]. injection ex as <-. eauto.
Qed.

Lemma f2_three {Γ} q1 q2 q3 zs : Forall2 (fun v a => wit Γ v a) [q1; q2; q3] (map aa_arg zs) ->
  exists z1 z2 z3, zs = [z1; z2; z3] /\ wit Γ q3 z3.(aa_arg).
Proof.
  intros h. destruct zs as [|z1 [|z2 [|z3 [|z4 zs]]]]; cbn in h;
    repeat match goal with H : Forall2 _ (_ :: _) _ |- _ => inversion H; subst; clear H
                        | H : Forall2 _ [] (_ :: _) |- _ => inversion H
                        | H : Forall2 _ (_ :: _) [] |- _ => inversion H end.
  exists z1, z2, z3. split; [reflexivity|assumption].
Qed.

Lemma ctx_rredk {Γ} (C : term -> term) :
  (forall a b, ∥ Red1aNb.red1a_kn Σ Γ a b ∥ -> ∥ Red1aNb.red1a_kn Σ Γ (C a) (C b) ∥) ->
  (forall a b, rredc Γ a b -> rredc Γ (C a) (C b)) ->
  forall a b, rredk Γ a b -> rredk Γ (C a) (C b).
Proof. exact (ValueTreeTotal.ctx_rred_kn C). Qed.

Lemma ctx_rred {Γ} (C : term -> term) :
  (forall a b, ∥ Red1aNb.red1a_nb Σ Γ a b ∥ -> ∥ Red1aNb.red1a_nb Σ Γ (C a) (C b) ∥) ->
  forall a b, rred Γ a b -> rred Γ (C a) (C b).
Proof.
  intros hC a b [r]. induction r as [t|t u0 w0 r _ IH]; [constructor; apply Red1aNb.rnb_refl|].
  destruct (hC _ _ (sq r)) as [r']. destruct IH as [IH]. constructor. exact (Red1aNb.rnb_step _ _ _ _ _ r' IH).
Qed.

(** The eliminator spine of a viewed witness: [r1 →* C[mkApps (tConst c u) zs]], the application run's
    arguments witnessed by [zs], the frames beyond it the context [C]. *)
Lemma quot_view {Γ w w0 r1 c u K} :
  (exists Γ' r', wit Γ' w r') -> G (Cwhnf P w) (Some w0) -> wit Γ w0 r1 ->
  tres (pview_t P w0) (HConst c u, K) ->
  exists r0 zs (C : term -> term), wit Γ w0 r0 /\ rredk Γ r1 (C (mkApps (tConst c u) zs)) /\
    Forall2 (fun v a => wit Γ v a) (vapp_args (fst (vapp_run K))) (map aa_arg zs) /\
    (forall y, xframes_of (Σ := Σ) (declarations := declarations) Q wit Γ y (snd (vapp_run K)) (C y)) /\
    (forall a b, ∥ Red1aNb.red1a_kn Σ Γ a b ∥ -> ∥ Red1aNb.red1a_kn Σ Γ (C a) (C b) ∥) /\
    (forall a b, ∥ Red1aNb.red1a_nb Σ Γ a b ∥ -> ∥ Red1aNb.red1a_nb Σ Γ (C a) (C b) ∥) /\
    (forall a b, rredc Γ a b -> rredc Γ (C a) (C b)) /\
    (forall y v, wit Γ v y -> (exists T, ∥ typing Σ Γ (C y) T ∥) -> endpoint_ok (Σ := Σ) (declarations := declarations) Q Γ (C y)) /\
    endpoint_ok (Σ := Σ) (declarations := declarations) Q Γ (C (mkApps (tConst c u) zs)).
Proof.
  intros xv hv hw th.
  destruct (proj2 (H_view Γ w w0 r1 xv hv hw) _ th) as (t1 & rt & vo & eo).
  pose proof (rview_head_inv vo) as HV. cbn in HV. destruct HV as (x & ho & _ & fo).
  inversion ho; subst.
  destruct (vapp_run_split K) as [eK fa].
  rewrite <- eK in fo. destruct (xframes_app_split Q wit _ _ _ _ fo) as (y & fy & fK').
  destruct (xframes_apps fa fy) as (zs & -> & hz).
  destruct (xframes_ctx Q wit fK') as (C & et & fC & kC & rC & cC & lC).
  exists r1, zs, C. rewrite <- et.
  split; [exact hw|]. split; [exact (rredc_rredk rt)|].
  split; [exact hz|]. split; [exact fC|]. split; [exact kC|]. split; [exact rC|]. split; [exact (cC wfΣ)|].
  split; [|exact eo].
  intros y0 v0 hv0 hT. split; [exact hT|]. pose proof (wit_rwit _ _ _ hv0) as (_ & _ & _ & HLy & _).
  exact (lC y0 (proj2 eo) HLy).
Qed.

(** The matched node of any witness's spine is a bare η-variable or strictly below the witness, and the
    witness is not bare (the edge [Dquot → Dreduce true a], §2.14 risk (viii)). *)
Lemma quot_node {Γ E r1 c u zs Kp} {C : term -> term} {n} :
  ValueTreeCore.eassum E Γ -> Red1aOrdK.ctyped (Σ := Σ) (Γ, r1) -> rredk Γ r1 (C (mkApps (tConst c u) zs)) ->
  xframes_of (Σ := Σ) (declarations := declarations) Q wit Γ (mkApps (tConst c u) zs) Kp (C (mkApps (tConst c u) zs)) ->
  In n zs -> Red1aOrdK.ctyped (Σ := Σ) (Γ, n.(aa_arg)) ->
  ~ ValueTreeTotal.bare E r1 /\ (ValueTreeTotal.bare E n.(aa_arg) \/ Red1aOrdK.elt (Σ := Σ) (Γ, E, n.(aa_arg)) (Γ, E, r1)).
Proof.
  intros hE ht rr fo hin hn. split.
  - intros hb. pose proof (ValueTreeTotal.rred_k_bare hE hb (rredk_k rr)) as e. destruct hb as (i & -> & _).
    pose proof (mkApps_rel_inv _ _ _ (xframes_rel_inv Q wit fo i e)) as e'. discriminate e'.
  - destruct (arg_mkApps_core Γ E zs (tConst c u) n hin) as [hb|(c1 & e1 & hlt)]; [left; exact hb|right].
    destruct (xframes_core Γ E _ _ _ fo c1 e1) as (c2 & e2 & l2).
    eapply Red1aOrdK.elt_ele_elt; [|exact (ValueTreeTotal.rred_k_ele wfΣ hInj ht (rredk_k rr))].
    exact (ValueTreeMeasure.core_elt e2 (Red1aOrdK.olt_k_ole_k _ _ _ hlt l2) (Esub_same Γ E) hn).
Qed.

(** The quotient step on any witness [r1] of the reduced value, up to the reduct's application
    ([Dquot]'s chain, review F7): [r1 →* C[lift … n …] →* C[lift … n' …] →rk_quot C[f · m3 · rest]],
    with [n'] the matched node's reduct (a [Quot.mk] spine read off the node's view), the rule's side
    conditions from typing ([Red1aKQuot]). *)
Lemma quot_redex {Γ Γv w w0 r1 c u K k cb matched a a' ha m3 fn} :
  crel Γv Γ -> (exists Γ' r', wit Γ' w r') -> G (Cwhnf P w) (Some w0) -> wit Γ w0 r1 ->
  tres (pview_t P w0) (HConst c u, K) ->
  ot_decl_of otree P w0 = Some (k, Ast.Env.ConstantDecl cb) -> vquot_matched cb = Some matched ->
  nth_error (vapp_args (fst (vapp_run K))) matched = Some a ->
  TemplateConversionPartial.TemplatePartial.template_quot_relevance cb u matched = Some Relevant ->
  reduced true Γ a a' -> tres (pview_t P a') ha -> vquot_mk_g (ot_decl_of otree P) a' ha = Some m3 ->
  nth_error (vapp_args (fst (vapp_run K))) 3 = Some fn ->
  exists f args (C : term -> term) T T', ∥ typing Σ Γ (mkApps f args) T ∥ /\ wit Γ fn f /\
    Forall2 (fun v a => wit Γ v a) (m3 :: skipn (S matched) (vapp_args (fst (vapp_run K)))) (map aa_arg args) /\
    rreds Γ r1 (C (mkApps f args)) /\
    (forall y, xframes_of (Σ := Σ) (declarations := declarations) Q wit Γ y (snd (vapp_run K)) (C y)) /\
    (forall a b, ∥ Red1aNb.red1a_nb Σ Γ a b ∥ -> ∥ Red1aNb.red1a_nb Σ Γ (C a) (C b) ∥) /\
    (forall a b, rredc Γ a b -> rredc Γ (C a) (C b)) /\
    (forall y v, wit Γ v y -> (exists T, ∥ typing Σ Γ (C y) T ∥) -> endpoint_ok (Σ := Σ) (declarations := declarations) Q Γ (C y)) /\
    ∥ typing Σ Γ (C (mkApps f args)) T' ∥.
Proof.
  intros hc xv hv hw th ed em ea hrel [woa RA] tha emk efn.
  destruct (quot_view xv hv hw th) as (r0 & zs & C & h0 & rr & hz & fC & kC & rC & cC & eC & eo).
  destruct eo as [(Tt & [tt]) _].
  destruct (xframes_typed (fC _) tt) as (Ty & [ty]).
  destruct (f2_nth_map _ _ _ _ hz ea) as (n & en & wn).
  destruct (f2_nth_map _ _ _ _ hz efn) as (n4 & en4 & wn4).
  pose proof hc as (_ & hcw & _).
  pose proof HS as (_ & _ & translated).
  destruct (H_dc Γ w0 r0 (HConst c u, K) h0 th c u eq_refl k cb ed) as [lk _].
  rewrite (proj1 hcw) in lk.
  destruct (Red1aKQuot.agree_template_constant wfΣ translated c cb lk) as (decl & dc & ->).
  assert (KIND : (decl.(cst_quot) = Some QuotLift /\ matched = 5) \/ (decl.(cst_quot) = Some QuotInd /\ matched = 4)).
  { unfold vquot_matched in em. rewrite Red1aKQuot.trans_cst_quot in em.
    destruct (cst_quot decl) as [[]|]; try discriminate em; injection em as <-; auto. }
  (* the node's reduct: a [Quot.mk] spine *)
  destruct (RA _ wn) as (ra' & wa' & rra).
  destruct woa as (va & hva & Γa & sa & hsa).
  destruct ha as [ha Ka].
  destruct (proj2 (H_view Γ va a' ra' (ex_intro _ Γa (ex_intro _ sa hsa)) hva wa') _ tha) as (ra'' & rr2 & vo2 & eo2).
  unfold vquot_mk_g in emk. destruct ha as [| | | | | |mk u'| | |]; try discriminate emk.
  destruct (vsplit_args (vnorm Ka)) as [[|q1 [|q2 [|q3 [|? ?]]]]|] eqn:sp; try discriminate emk.
  destruct (ot_decl_of otree P a') as [[k' [cbm|]]|] eqn:ed2; try discriminate emk.
  destruct (Ast.Env.cst_quot cbm) as [[]|] eqn:kq; try discriminate emk. injection emk as ->.
  pose proof (rview_head_inv vo2) as HV2. cbn in HV2. destruct HV2 as (x2 & ho2 & _ & fo2).
  inversion ho2; subst.
  destruct (vsplit_norm_inv _ _ sp) as [fa2 ea2].
  destruct (xframes_apps fa2 fo2) as (zs3 & -> & hz3). rewrite <- ea2 in hz3.
  destruct (f2_three _ _ _ _ hz3) as (z1 & z2 & z3 & -> & wz3).
  destruct (H_dc Γ a' ra' (HConst mk u', Ka) wa' tha mk u' eq_refl k' cbm ed2) as [lk2 _].
  rewrite (proj1 hcw) in lk2.
  destruct (Red1aKQuot.agree_template_constant wfΣ translated mk cbm lk2) as (decl' & dc' & ->).
  rewrite Red1aKQuot.trans_cst_quot in kq.
  pose proof eo2 as [(Tq & [tq]) _].
  (* the spine with the reduced node *)
  destruct (nth_error_split zs matched en) as (pre & rest & ezs & lpre).
  set (n' := mk_app_annot n.(aa_name) n.(aa_sdom) n.(aa_scod) n.(aa_dom) n.(aa_cod) (mkApps (tConst mk u') [z1; z2; z3])).
  set (D := fun z => mkApps (tApp n.(aa_name) n.(aa_sdom) n.(aa_scod) n.(aa_dom) n.(aa_cod) (mkApps (tConst c u) pre) z) rest).
  assert (eD : mkApps (tConst c u) zs = D n.(aa_arg)) by (subst D; rewrite ezs, mkApps_app; reflexivity).
  assert (eD' : mkApps (tConst c u) (pre ++ n' :: rest) = D (mkApps (tConst mk u') [z1; z2; z3]))
    by (subst D n'; rewrite mkApps_app; reflexivity).
  assert (kD : forall a b, ∥ Red1aNb.red1a_kn Σ Γ a b ∥ -> ∥ Red1aNb.red1a_kn Σ Γ (D a) (D b) ∥).
  { intros a0 b0 [s]. constructor. subst D. apply red1a_kn_mkApps_l. apply Red1aNb.rkn_app_r. exact s. }
  assert (cD : forall a b, rredc Γ a b -> rredc Γ (D a) (D b)).
  { intros a0 b0 s. subst D. exact (ValueTypedFrame.rredc_mkApps_l wfΣ rest (ValueTypedFrame.rredc_app_r wfΣ s)). }
  assert (RN : rredk Γ n.(aa_arg) (mkApps (tConst mk u') [z1; z2; z3])) by exact (rredk_trans rra (rredc_rredk rr2)).
  assert (R1 : rredk Γ r1 (C (mkApps (tConst c u) (pre ++ n' :: rest)))).
  { rewrite eD'. rewrite eD in rr. exact (rredk_trans rr (ctx_rredk C kC cC _ _ (ctx_rredk D kD cD _ _ RN))). }
  rewrite eD in tt. destruct (typed_rredk tt (ctx_rredk C kC cC _ _ (ctx_rredk D kD cD _ _ RN))) as [tt'].
  rewrite <- eD in tt. rewrite <- eD' in tt'.
  destruct (xframes_typed (fC _) tt') as (Ty' & [ty']).
  pose proof (Red1aKQuot.quot_mk_node_scod wfΣ hInj dc' kq tq) as scod.
  rewrite ezs in en4, hz.
  (* the step at the matched node, by kind *)
  assert (STEP : exists f args, ∥ Red1aNb.red1a_kn Σ Γ (mkApps (tConst c u) (pre ++ n' :: rest)) (mkApps f args) ∥ /\
     wit Γ fn f /\ Forall2 (fun v a => wit Γ v a) (m3 :: skipn (S matched) (vapp_args (fst (vapp_run K)))) (map aa_arg args)).
  { destruct KIND as [[kl ->]|[ki ->]].
    - destruct pre as [|n1 [|n2 [|n3 [|n4' [|n5 [|? ?]]]]]]; cbn in lpre; try discriminate lpre.
      cbn in en4. injection en4 as <-.
      pose proof (Red1aKQuot.quot_matched_relevant wfΣ hInj QuotLift dc kl eq_refl ty en hrel) as rel.
      destruct (Red1aKQuot.quot_function_domain_declared wfΣ u n1 n2 n3 dc kl (inl eq_refl)) as (na & sA & sB & A & B & qfd).
      exists n4'.(aa_arg), (mk_app_annot na sA sB A B z3.(aa_arg) :: rest). split; [|split; [exact wn4|]].
      + constructor. exact (red1a_kn_mkApps_l rest (mkApps (tConst c u) [n1; n2; n3; n4'; n5; n'])
          (tApp na sA sB A B n4'.(aa_arg) z3.(aa_arg))
          (Red1aNb.rkn_quot_lift Σ Γ c u decl mk u' decl' n1 n2 n3 n4' n5 n' z1 z2 z3 na sA sB A B dc kl dc' kq eq_refl rel scod qfd)).
      + constructor; [exact wz3|]. pose proof (Forall2_skipn _ _ _ _ _ 6 hz) as hs. cbn in hs. exact hs.
    - destruct pre as [|n1 [|n2 [|n3 [|n4' [|? ?]]]]]; cbn in lpre; try discriminate lpre.
      cbn in en4. injection en4 as <-.
      pose proof (Red1aKQuot.quot_matched_relevant wfΣ hInj QuotInd dc ki eq_refl ty en hrel) as rel.
      destruct (Red1aKQuot.quot_function_domain_declared wfΣ u n1 n2 n3 dc ki (inr eq_refl)) as (na & sA & sB & A & B & qfd).
      exists n4'.(aa_arg), (mk_app_annot na sA sB A B z3.(aa_arg) :: rest). split; [|split; [exact wn4|]].
      + constructor. exact (red1a_kn_mkApps_l rest (mkApps (tConst c u) [n1; n2; n3; n4'; n'])
          (tApp na sA sB A B n4'.(aa_arg) z3.(aa_arg))
          (Red1aNb.rkn_quot_ind Σ Γ c u decl mk u' decl' n1 n2 n3 n4' n' z1 z2 z3 na sA sB A B dc ki dc' kq eq_refl rel qfd)).
      + constructor; [exact wz3|]. pose proof (Forall2_skipn _ _ _ _ _ 5 hz) as hs. cbn in hs. exact hs. }
  destruct STEP as (f & args & [step] & wf & hargs).
  pose proof (tf := Red1aNb.red1a_kn_typing wfΣ hInj _ _ _ _ ty' step).
  destruct (kC _ _ (sq step)) as [stepC].
  pose proof (tC := Red1aNb.red1a_kn_typing wfΣ hInj _ _ _ _ tt' stepC).
  exists f, args, C, Ty', Tt. split; [exact (sq tf)|]. split; [exact wf|]. split; [exact hargs|].
  split; [split; [exists (C (mkApps (tConst c u) (pre ++ n' :: rest))), (C (mkApps f args)); split; [exact (rredk_k R1)|];
      split; [exact (sq (Red1aNb.red1a_kn_k Σ Γ _ _ stepC))|apply rt_refl]|exact (rredk_trans R1 (ValueTreeTotal.red1a_kn_rred_kn (sq stepC)))]|].
  split; [exact fC|]. split; [exact rC|]. split; [exact cC|]. split; [exact eC|exact (sq tC)].
Qed.

(** [Dquot]'s post-condition on any witness: the step, the reduct's application ([H_apply]) and its plug
    into the frames beyond the spine ([H_plug]). *)
Lemma quot_chain {Γ Γv w w0 r1 c u K k cb matched a a' ha m3 fn rv rv'} :
  crel Γv Γ -> (exists Γ' r', wit Γ' w r') -> G (Cwhnf P w) (Some w0) -> wit Γ w0 r1 ->
  tres (pview_t P w0) (HConst c u, K) ->
  ot_decl_of otree P w0 = Some (k, Ast.Env.ConstantDecl cb) -> vquot_matched cb = Some matched ->
  nth_error (vapp_args (fst (vapp_run K))) matched = Some a ->
  TemplateConversionPartial.TemplatePartial.template_quot_relevance cb u matched = Some Relevant ->
  reduced true Γ a a' -> tres (pview_t P a') ha -> vquot_mk_g (ot_decl_of otree P) a' ha = Some m3 ->
  nth_error (vapp_args (fst (vapp_run K))) 3 = Some fn ->
  G (Capply P fn (m3 :: skipn (S matched) (vapp_args (fst (vapp_run K))))) (Some rv) ->
  G (Cplug P (snd (vapp_run K)) rv) (Some rv') ->
  exists rr, wit Γ rv' rr /\ rreds Γ r1 rr.
Proof.
  intros hc xv hv hw th ed em ea hrel red tha emk efn ga gp.
  destruct (quot_redex hc xv hv hw th ed em ea hrel red tha emk efn)
    as (f & args & C & T & T' & [tf] & wf & hargs & rs & fC & rC & cC & eC & [tC]).
  destruct (proj2 (H_apply Γ f args T fn _ tf wf hargs) rv ga) as (rr0 & w0' & e0).
  destruct (typed_rred tC (cC _ _ e0)) as [tC0].
  destruct (proj2 (H_plug Γ rr0 _ (C rr0) rv (fC rr0) (eC rr0 rv w0' (ex_intro _ _ (sq tC0))) w0') rv' gp) as (rr & wr & er).
  exists rr. split; [exact wr|]. exact (rreds_rredk_r rs (rredk_trans (rredc_rredk (cC _ _ e0)) (rredc_rredk er))).
Qed.

Lemma row_quot m Γv w hK g Γ E : IHat g -> InvT m (Dquot Γv w hK) g Γ E -> Ext (Dquot Γv w hK) Γ -> row_ok m (Dquot Γv w hK) Γ.
Proof.
  intros IH hI [hc [wow th0]]. change (crel Γv Γ) in hc.
  destruct (ValueTreeTotal.inv_reduce wfΣ hNorm hInj hComparison sn wit case_below blk_below case_lets hI eq_refl) as (_ & _ & r & o0 & _ & hr & _).
  pose proof (ValueTreeTotal.it_E _ _ _ _ _ _ _ _ _ _ _ _ _ _ hI) as hE.
  (* ARCH-S: [w] is a weak head ([wo]), [hK] its view *)
  pose proof wow as (v0 & hv0 & Γ0 & s0 & hs0).
  pose proof (xv := ex_intro _ Γ0 (ex_intro _ s0 hs0) : exists Γ' r', wit Γ' v0 r').
  set (Post := fun o : option (option tvalue) => forall w', o = Some (Some w') ->
    forall r1, wit Γ w r1 -> exists r', wit Γ w' r' /\ rreds Γ r1 r').
  assert (NO : Post None) by (intros w' e; discriminate e).
  assert (NS : Post (Some None)) by (intros w' e; discriminate e).
  change (OKt Post (drbody otree U oracle m P (Dquot Γv w hK))). cbn [drbody].
  destruct hK as [h K]. rename th0 into th.
  destruct h as [| | | | | |c u| | |]; try (apply ok_ret; exact NS).
  destruct (ot_decl_of otree P w) as [[k [cb|]]|] eqn:ed; try (apply ok_ret; exact NS).
  destruct (vquot_matched cb) as [matched|] eqn:em; [|apply ok_ret; exact NS].
  destruct (vapp_run K) as [apps K'] eqn:run. cbv beta iota zeta.
  destruct (nth_error (vapp_args apps) matched) as [a|] eqn:ea; [|apply ok_ret; exact NS].
  destruct (TemplateConversionPartial.TemplatePartial.template_quot_relevance cb u matched) as [[]|] eqn:hrel;
    try (apply ok_ret; exact NS).
  assert (ea' : nth_error (vapp_args (fst (vapp_run K))) matched = Some a) by (rewrite run; exact ea).
  (* the node *)
  assert (NODE : forall r1, wit Γ w r1 -> ~ ValueTreeTotal.bare E r1 /\
     exists ra, wit Γ a ra /\ (ValueTreeTotal.bare E ra \/ Red1aOrdK.elt (Σ := Σ) (Γ, E, ra) (Γ, E, r1))).
  { intros r1 h1. destruct (quot_view xv hv0 h1 th) as (r2 & zs & C & _ & rr & hz & fC & _ & _ & _ & _ & _).
    destruct (f2_nth_map _ _ _ _ hz ea') as (n & en & wn).
    destruct (quot_node hE (wit_typed _ _ _ h1) rr (fC _) (nth_error_In _ _ en) (wit_typed _ _ _ wn)) as [nb hn].
    split; [exact nb|]. exists n.(aa_arg). split; [exact wn|exact hn]. }
  destruct (child (E' := E) IH (ValueTreeTotal.edge_quot_node wfΣ hNorm hInj hComparison sn wit wit_typed
    case_below blk_below case_lets m Γv w (HConst c u, K) a g Γ E hI NODE) (conj hc I)) as [DN PN].
  apply ok_bind; [apply cd_callR; exact DN|]. intros [[a' ha]|] ha'; [|apply ok_ret; exact NO]. cbv beta iota.
  pose proof (PN _ (tres_callR m (Dreduce Γv true a) _ ha') a' ha eq_refl) as [RD tha].
  destruct (vquot_mk_g (ot_decl_of otree P) a' ha) as [m3|] eqn:emk; [|apply ok_ret; exact NS].
  destruct (nth_error (vapp_args apps) 3) as [fn|] eqn:efn; [|apply ok_ret; exact NS].
  assert (efn' : nth_error (vapp_args (fst (vapp_run K))) 3 = Some fn) by (rewrite run; exact efn).
  destruct (quot_redex hc xv hv0 hr th ed em ea' hrel RD tha emk efn')
    as (f & args & C & T & T' & [tf] & wf & hargs & _ & fC & rC & cC & eC & [tC]).
  rewrite run in hargs, fC. cbn [fst snd] in hargs, fC.
  apply ok_apply; [exact NO|exact (proj1 (H_apply Γ f args T fn _ tf wf hargs))|]. intros rv grv.
  destruct (proj2 (H_apply Γ f args T fn _ tf wf hargs) rv grv) as (rr0 & w0' & e0).
  destruct (typed_rred tC (cC _ _ e0)) as [tC0].
  apply ok_plug; [exact NO|exact (proj1 (H_plug Γ rr0 K' (C rr0) rv (fC rr0) (eC rr0 rv w0' (ex_intro _ _ (sq tC0))) w0'))|].
  intros rv' grv'. apply ok_ret. intros w' e r1 h1. injection e as <-.
  refine (quot_chain hc xv hv0 h1 th ed em ea' hrel RD tha emk efn' _ _).
  - rewrite run. exact grv.
  - rewrite run. exact grv'.
Qed.

(** ** Row [Dqnode] (WP-Q Q7) *)

(** The eliminator spine of a viewed weak head's witness ([quot_view] on the weak head's own witness). *)
Lemma qnode_spine {Γ v w r h K b} :
  (exists Γ' r', wit Γ' v r') -> G (Cwhnf P v) (Some w) -> wit Γ w r -> tres (pview_t P w) (h, K) ->
  vquot_node (vconstant_g (ot_lookup otree P)) (h, K) = Some b ->
  exists c u zs (C : term -> term) n, h = HConst c u /\ rredk Γ r (C (mkApps (tConst c u) zs)) /\
    xframes_of (Σ := Σ) (declarations := declarations) Q wit Γ (mkApps (tConst c u) zs) (snd (vapp_run K)) (C (mkApps (tConst c u) zs)) /\
    In n zs /\ wit Γ b n.(aa_arg).
Proof.
  intros xv hv hw th e. unfold vquot_node in e.
  destruct h as [| | | | | |c u| | |]; try discriminate e.
  destruct (vconstant_g _ c) as [cb|]; [|discriminate e]. destruct (vquot_matched cb) as [k|]; [|discriminate e].
  destruct (proj2 (H_view Γ v w r xv hv hw) _ th) as (t1 & rt & vo & eo).
  pose proof (rview_head_inv vo) as HV. cbn in HV. destruct HV as (x & ho & _ & fo).
  inversion ho; subst.
  destruct (vapp_run_split K) as [eK fa].
  rewrite <- eK in fo. destruct (xframes_app_split Q wit _ _ _ _ fo) as (y & fy & fK').
  destruct (xframes_apps fa fy) as (zs & -> & hz).
  destruct (xframes_ctx Q wit fK') as (C & et & fC & kC & rC & _ & lC).
  destruct (f2_nth_map _ _ _ _ hz e) as (n & en & wn).
  assert (rr : rredk Γ r (C (mkApps (tConst c u) zs)))
    by (first [rewrite et; exact (rredc_rredk rt) | rewrite <- et; exact (rredc_rredk rt)]).
  exists c, u, zs, C, n.
  split; [reflexivity|]. split; [exact rr|]. split; [exact (fC _)|]. split; [exact (nth_error_In _ _ en)|exact wn].
Qed.

Lemma qwit_ok : qwit_spec.
Proof.
  intros Γ v w r [h K] a xv hv hw th e.
  destruct (qnode_spine xv hv hw th e) as (c & u & zs & C & n & _ & _ & _ & _ & wn). eauto.
Qed.

Lemma row_qnode m Γv a g Γ E : IHat g -> InvT m (Dqnode Γv a) g Γ E -> Ext (Dqnode Γv a) Γ -> row_ok m (Dqnode Γv a) Γ.
Proof.
  intros IH hI [hc _]. change (crel Γv Γ) in hc. split; [|intros; exact I].
  pose proof (ValueTreeTotal.it_E _ _ _ _ _ _ _ _ _ _ _ _ _ _ hI) as hE.
  destruct (ValueTreeTotal.inv_reduce wfΣ hNorm hInj hComparison sn wit case_below blk_below case_lets hI eq_refl) as (_ & _ & r & o0 & _ & hr & _).
  destruct (child (E' := E) IH (ValueTreeTotal.edge_qnode_reduce wfΣ hNorm hInj hComparison sn wit
    case_below blk_below case_lets m Γv a g Γ E hI) (conj hc I)) as [D0 P0].
  cbn [drbody].
  apply cd_bindO; [apply cd_callR; exact D0|]. intros [a' [h K]] ha'. cbv beta iota.
  pose proof (P0 _ (tres_callR m (Dreduce Γv true a) _ ha') a' (h, K) eq_refl) as [[[va [hva [Γa [sa hsa]]]] RA] tha].
  destruct (RA r hr) as (r' & wr' & _).
  pose proof (xa := ex_intro _ Γa (ex_intro _ sa hsa) : exists Γ' r', wit Γ' va r').
  destruct (_ && _); [|exact I].
  destruct (vquot_node _ (h, K)) as [b|] eqn:eb; [|exact I].
  apply cd_callR.
  refine (proj1 (child (E' := E) IH (ValueTreeTotal.edge_qnode_qnode wfΣ hNorm hInj hComparison sn wit wit_typed
    case_below blk_below case_lets m Γv a b g Γ E hI _) (conj hc I))).
  intros r1 h1. destruct (RA r1 h1) as (r1' & w1' & rr1).
  destruct (qnode_spine xa hva w1' tha eb) as (c & u & zs & C & n & -> & rr & fo & hin & wn).
  destruct (quot_node hE (wit_typed _ _ _ w1') rr fo hin (wit_typed _ _ _ wn)) as [nb hn].
  split.
  - intros hb. apply nb. rewrite (ValueTreeTotal.rred_k_bare hE hb (rredk_k rr1)). exact hb.
  - exists n.(aa_arg). split; [exact wn|]. destruct hn as [hb|hl]; [left; exact hb|right].
    eapply Red1aOrdK.elt_ele_elt; [exact hl|exact (ValueTreeTotal.rred_k_ele wfΣ hInj (wit_typed _ _ _ h1) (rredk_k rr1))].
Qed.

(** ** All rows (urp-u7root): the dispatch on the call *)
Theorem rows_all m c g Γ E : IHat g -> InvT m c g Γ E -> Ext c Γ -> row_ok m c Γ.
Proof.
  intros IH hI hX. destruct c;
    first [ eapply row_reduce | eapply row_quot | eapply row_singleton | eapply row_qnode
          | eapply (row_compare _ _ _ _ _ _ _ _ _ qwit_ok) | eapply row_types
          | eapply row_telescope | eapply row_eqappr | eapply (row_eqwhnf_ok _ _ _ _ _ _ _ _ _ _ qwit_ok) | eapply row_rigid_ok
          | eapply (row_neutral _ _ _ _ _ _ _ _ _ qwit_ok) | eapply row_block | eapply row_frames_pl | eapply row_args ]; eassumption.
Qed.

(** The domain and the post-condition of every invariant call, by well-founded
    induction on [μ] ([ValueTreeTotal.wf_tcalls]); [dr_ok] below with its
    [rows_hyp] discharged by [rows_all]. *)
Theorem dr_total m c g Γ E : InvT m c g Γ E -> Ext c Γ ->
  Dom (Cdr U oracle m P c) /\ forall v, G (Cdr U oracle m P c) v -> PostC c Γ v.
Proof.
  enough (H : forall x : ValueTreeTotal.tcall wfΣ hNorm hInj hComparison sn wit case_below blk_below case_lets,
             Ext (snd (projT1 x)) (fst (snd (proj1_sig (projT2 x)))) ->
             Dom (Cdr U oracle (fst (projT1 x)) P (snd (projT1 x))) /\
             forall v, G (Cdr U oracle (fst (projT1 x)) P (snd (projT1 x))) v ->
               PostC (snd (projT1 x)) (fst (snd (proj1_sig (projT2 x)))) v).
  { intros hI hX. exact (H (existT (m, c) (@exist _ _ (g, (Γ, E)) hI)) hX). }
  intros x. induction x as [x IHx] using (well_founded_induction (ValueTreeTotal.wf_tcalls wfΣ hNorm hInj hComparison sn wit case_below blk_below case_lets)).
  destruct x as [[m0 c0] [[g0 [Γ0 E0]] hI]]; cbn [fst snd projT1 projT2 proj1_sig] in *. intros hX.
  assert (IH : IHat g0).
  { intros m' c' g' Γ' E' hI' hlt hX'. exact (IHx (existT (m', c') (@exist _ _ (g', (Γ', E')) hI')) hlt hX'). }
  destruct (rows_all m0 c0 g0 Γ0 E0 IH hI hX) as [hd hp]. split; [apply dom_dr; exact hd|].
  intros v hv. apply hp. apply tres_dr. exact hv.
Qed.

(** ** The top call (urp-u7root): the root's [Dcompare] at mode [true], no η-variable.  Its
    invariant: the ghost sides are the sides' own elements, [τ] the type's witness; its [Ext]: both
    sides typed at (a witness of) the type, of the problem's sort class.  [wit_typing] moves the
    typing to every witness of a side. *)
Theorem top_compare Γv Γ vA s vt vu rA sA rt ru :
  crel Γv Γ -> wit Γ vA rA -> typing Σ Γ rA (tSort sA) -> Sort.is_sprop s = Sort.is_sprop sA ->
  wit Γ vt rt -> wit Γ vu ru -> typing Σ Γ rt rA -> typing Σ Γ ru rA ->
  Dom (Cdr U oracle true P (Dcompare Γv vA s vt vu)) /\
  forall v, G (Cdr U oracle true P (Dcompare Γv vA s vt vu)) v -> PostC (Dcompare Γv vA s vt vu) Γ v.
Proof.
  intros hc wA tA es wt wu tt tu.
  set (E0 := fun _ : nat => false).
  apply (dr_total true (Dcompare Γv vA s vt vu)
    (ValueTreeMeasure.mkGhost 1 (celt Γ E0 rt) (celt Γ E0 ru) (Some (Γ, E0, rA)) None 10 0) Γ E0).
  - constructor; cbn.
    + apply ValueTreeMeasure.mu_good_iff. cbn.
      split; [exact (ValueTreeTotal.cel_good wfΣ hNorm hInj hComparison sn Γ E0 rt (wit_typed _ _ _ wt))|].
      split; [exact (ValueTreeTotal.cel_good wfΣ hNorm hInj hComparison sn Γ E0 ru (wit_typed _ _ _ wu))|].
      split; [exact (wit_typed _ _ _ wA)|exact I].
    + reflexivity.
    + reflexivity.
    + intros i e. discriminate e.
    + intros _. reflexivity.
    + exists rA. split; [exact wA|]. left. split; [reflexivity|]. split; [reflexivity|].
      split; [exists rt; split; [exact wt|apply ValueTreeMeasure.oele_refl]|].
      exists ru; split; [exact wu|apply ValueTreeMeasure.oele_refl].
  - split; [exact hc|]. exists rA, sA. split; [exact wA|]. split; [constructor; exact tA|]. split; [exact es|].
    split; intros r hr; [exact (wit_typing wt tt hr)|exact (wit_typing wu tu hr)].
Qed.

End Rows.
(** ** Assembly: the rows give the domain and the post-condition of every invariant call *)
Section Assembly.
Context (U : TemplateConversion.template_universe_comparison) (oracle : kername + nat -> kername + nat -> bool).

Definition rows_hyp : Prop :=
  forall m c g Γ E, IHat U oracle g -> InvT m c g Γ E -> Ext c Γ -> row_ok U oracle m c Γ.

Theorem dr_ok : rows_hyp -> forall m c g Γ E, InvT m c g Γ E -> Ext c Γ ->
  Dom (Cdr U oracle m P c) /\ forall v, G (Cdr U oracle m P c) v -> PostC c Γ v.
Proof.
  intros R.
  enough (H : forall x : ValueTreeTotal.tcall wfΣ hNorm hInj hComparison sn wit case_below blk_below case_lets,
             Ext (snd (projT1 x)) (fst (snd (proj1_sig (projT2 x)))) ->
             Dom (Cdr U oracle (fst (projT1 x)) P (snd (projT1 x))) /\
             forall v, G (Cdr U oracle (fst (projT1 x)) P (snd (projT1 x))) v ->
               PostC (snd (projT1 x)) (fst (snd (proj1_sig (projT2 x)))) v).
  { intros m c g Γ E hI hX. exact (H (existT (m, c) (@exist _ _ (g, (Γ, E)) hI)) hX). }
  intros x. induction x as [x IHx] using (well_founded_induction (ValueTreeTotal.wf_tcalls wfΣ hNorm hInj hComparison sn wit case_below blk_below case_lets)).
  destruct x as [[m c] [[g [Γ E]] hI]]; cbn [fst snd projT1 projT2 proj1_sig] in *. intros hX.
  assert (IH : IHat U oracle g).
  { intros m' c' g' Γ' E' hI' hlt hX'. exact (IHx (existT (m', c') (@exist _ _ (g', (Γ', E')) hI')) hlt hX'). }
  destruct (R m c g Γ E IH hI hX) as [hd hp]. split; [apply dom_dr; exact hd|].
  intros v hv. apply hp. apply tres_dr. exact hv.
Qed.

End Assembly.

End Domain.
