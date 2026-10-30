(** * ValueTypedRowsEval — W2 lane 1 (closure typing, PCUIC rows), ahead of W1.

    PCUIC content of the W2 rows on W0's [vty], as standalone lemmas; W1's row hypotheses
    (W-PLAN §3.2) are to be discharged by one application each.  No machine or driver call is
    unfolded here: the lemmas speak of codes ([il]), values ([tvalue]) and terms only.

    Configurations (section [Rows], parameters [wfΣ], [hInj], [decls], [tbd], [Ld]):
    - [ceval Γ c env args T R]: an [eval c env args] call.  [ce_spine]: [vtys Γ env s Δ],
      [code_at Γ #|Δ| c t0], [t0] typed in [Γ,,,Δ], [vspine Γ args spine],
      [T = mkApps (subst0 s t0) spine : R].  [ce_ind]: [c] codes a partial inductive node
      [tInd ind u ts0] (its last arguments are the values [args], [vargs args ts], [ts <> []]),
      [T = tInd ind u (map (subst0 s) ts0 ++ ts) : R].  (PCUIC [tInd] carries its arguments, so
      [Iapp (… Iatom g …) a] codes are not [mkApps]; the second constructor is forced.)
    - [capply Γ v args T R]: an [apply v args] call: [vty v tv Tv], [vspine args spine],
      [T = mkApps tv spine : R].
    - [post Γ T R v]: the result invariant: [v = Tbot] or [vty v t' R] with [conv T t' R].
    - Sub-calls: a row with a strict sub-evaluation returns [∑ T0 R0, ceval … [] T0 R0 × K],
      [K] quantifying over the sub-result ([vty v t' R0], [conv T0 t' R0]) and returning the
      continuation's configuration with [rs Γ T T'] (conversion at every type of [T]) or
      [reds_nb Γ T T'] (structural steps, no in-block step, no guard hypothesis).

    W1 row (machine clause)                          lemma
    - [eval (Irel i)], [inth i env = Some v]          [row_rel]       ceval -> capply
    - [eval (Ilam …)] / closure building              [row_lam]       ceval -> capply (Tclos …)
    - [apply (Tclos c ρ)] -> [grab]                   [row_grab]      capply -> ceval c ρ
    - [H_beta] ([bind_nest], λ with an argument)      [row_beta]      ceval (Ilam) (va::args) ->
                                                      ceval b (va::env) args, reds_nb (one β
                                                      under the spine; [beta_arg_retype] inside)
    - [bind_nest] exhausted (partial application)     [row_pap]       capply -> vty (Tpap …)
    - β off ([TAclos])                                [row_beta_off]  capply -> vty (Taccu (TAclos …))
    - [apply (Tpap f old skip)] restart               [row_pap_restart]
    - [apply (Taccu a old)], [a] not [TActor]         [row_accu]
    - [apply (Tprod …) (x::_)] impossible             [row_prod_applied] (False)
    - [apply (Tthunk k th)] -> [apply (force th)]     [row_thunk_force]
    - [H_app] ([Iapp f a], [ctor_head (strip f) = None])  [row_app] (section hypothesis [hNoBad]:
                                                      a cofixpoint's leaf is [Lbad], W-PLAN §14)
    - [H_prod] / [vty_prod]                           [row_prod]      args = [], sub-call on A
    - [H_let_zeta] (let slot via [vtys_def])          [row_let_zeta]  rs (one ζ, then [csub_conv])
    - [H_let_accu]                                    [row_let_accu]  -> vty (Taccu (TAlet …))
    - [H_atom_free] ([gget] = None, δ off for g)      [row_atom_free]
    - [H_atom_glob] ([gget G g = Some v])             [row_atom_glob] given [slot_ok Γ g v]
    - global thunk ([tlink_slot], δ on)               [row_gslot]     proves [slot_ok]'s first part
                                                      for [Tthunk (Some g,…) th]; the forced
                                                      unfolding is a [ceval_closed] config,
                                                      reached by [delta_reds] / [rel_reds]
    - [Ithunk p] (mkthunk) / [Iforce p]               [row_mkthunk] / [row_force] (a marker never
                                                      codes a partial inductive head: [nmh] in
                                                      [code_at], W2-WIRING-PLAN §2.3)
    - [tf_val] at the end of a call                   [capply_nil], [capply_post], [post_val],
                                                      [post_rs], [vty_retype], [capply_conv]
    Lane 2 (constructors, case, proj, fix) is not covered here. *)

From Stdlib Require Import List Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICLiftSubst
  PCUICAnnotatedSpine PCUICAlphaAdmissible PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICCases
  PCUICConversionChain.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICComputationalNormalSound.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate.
From MetaRocq.PCUIC Require Import PCUICAnnotatedTypingUnique.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require Import GIdx IL ILDecode ILMachine ILLazyMachine ILLazyDecode ILLazyInv Thunk.
From MetaRocq.Lazy Require Import LazyGuard Red1aNb ValueTypedSubst ValueTyped ValueTypedReadback.
From MetaRocq.Lazy Require LazyFront LazyReflect.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
Import ListNotations ComputationalSoundness.

Local Open Scope type_scope.

(** ** Code inversion (front end, no typing) *)

Section Codes.
Context {decls : Ast.Env.global_declarations} {tbd : nat -> LazyFront.tables}.
Local Abbreviation tsd := (tsd decls tbd).

Lemma snoc_cases {X} (l : list X) : (l = []) + ∑ l' x, l = l' ++ [x].
Proof.
  induction l as [|y l IH]; [left; reflexivity|right].
  destruct IH as [->|(l' & x & ->)]; [exists [], y; reflexivity|exists (y :: l'), x; reflexivity].
Qed.

Lemma mkIApps_nonapp f l x : mkIApps f l = x -> (forall g b, x <> Iapp g b) -> (l = []) /\ f = x.
Proof.
  intros e nx. destruct (snoc_cases l) as [->|(l' & y & ->)]; [split; [reflexivity|exact e]|].
  rewrite mkIApps_app in e. cbn in e. exfalso. exact (nx _ _ (eq_sym e)).
Qed.

Lemma tsd_tApp Γ d na sA sB A B f a :
  tsd Γ d (tApp na sA sB A B f a) = Iapp (tsd Γ d f) (tsd Γ d a).
Proof.
  change (tApp na sA sB A B f a) with (mkApps f [mk_app_annot na sA sB A B a]).
  rewrite tsd_mkApps. reflexivity.
Qed.

Lemma tsd_ind0 Γ d ind u : ∑ g, tsd Γ d (tInd ind u []) = Iatom g.
Proof. unfold tsd. cbn [trans map Ast.mkApps]. autorewrite with tr. eexists. reflexivity. Qed.

Lemma tsd_ctor0 Γ d ind k u : ∑ r, tsd Γ d (tConstruct ind k u []) = Ictor r.
Proof. unfold tsd. cbn [trans map Ast.mkApps]. autorewrite with tr. eexists. reflexivity. Qed.

(** The non-[Iapp] codes: one tactic for the irrelevant constructors. *)
Ltac tsd_other e :=
  first
    [ lazymatch type of e with context [tPrim ?p] =>
        let pm := fresh in destruct p as [? pm]; destruct pm; unfold tsd in e; cbn in e; discriminate e end
    | rewrite tsd_tApp in e; discriminate e
    | rewrite tsd_ind in e;
      lazymatch type of e with context [tsd ?G ?D (tInd ?I ?U [])] =>
        let e0 := fresh in destruct (tsd_ind0 G D I U) as [? e0]; rewrite e0 in e end;
      let h := fresh in destruct (mkIApps_nonapp _ _ _ e ltac:(intros ? ? ?; discriminate)) as [? h];
      discriminate h
    | rewrite tsd_construct in e;
      lazymatch type of e with context [tsd ?G ?D (tConstruct ?I ?K ?U [])] =>
        let e0 := fresh in destruct (tsd_ctor0 G D I K U) as [? e0]; rewrite e0 in e end;
      let h := fresh in destruct (mkIApps_nonapp _ _ _ e ltac:(intros ? ? ?; discriminate)) as [? h];
      discriminate h
    | unfold tsd in e; cbn [trans] in e; autorewrite with tr in e;
      first [ discriminate e
            | (destruct (Nat.ltb _ _); discriminate e)
            | (destruct (mkIApps_nonapp _ _ _ e ltac:(intros ? ? ?; discriminate)) as [_ ?]; discriminate)
            | (match type of e with context [tPrim ?p] => destruct p as [? pm]; destruct pm;
                 cbn in e; autorewrite with tr in e; discriminate e end) ] ].

Lemma tsd_rel_inv Γ d t0 i : tsd Γ d t0 = Irel i -> (t0 = tRel i) × (i < d).
Proof.
  intros e. destruct t0; try solve [tsd_other e].
  unfold tsd in e. cbn [trans] in e. autorewrite with tr in e.
  destruct (Nat.ltb_spec n d); [injection e as ->; split; [reflexivity|assumption]|discriminate e].
Qed.

Lemma tsd_prod_inv Γ d t0 na A B : tsd Γ d t0 = Iprod na A B ->
  ∑ sA sB A0 B0, (t0 = tProd na sA sB A0 B0) × (A = tsd Γ d A0) × (B = tsd Γ (S d) B0).
Proof.
  intros e. destruct t0; try solve [tsd_other e].
  unfold tsd in e. cbn [trans] in e. autorewrite with tr in e. injection e as -> <- <-.
  do 4 eexists. split; [reflexivity|split; reflexivity].
Qed.

Lemma tsd_let_inv Γ d t0 na dd A b : tsd Γ d t0 = Ilet na dd A b ->
  ∑ sA d0 A0 b0 B0, (t0 = tLetIn na sA d0 A0 b0 B0) × (dd = tsd Γ d d0) × (A = tsd Γ d A0) × (b = tsd Γ (S d) b0).
Proof.
  intros e. destruct t0; try solve [tsd_other e].
  unfold tsd in e. cbn [trans] in e. autorewrite with tr in e. injection e as -> <- <- <-.
  do 5 eexists. split; [reflexivity|split; [reflexivity|split; reflexivity]].
Qed.

(** An atom code: a free variable of the outer context, a sort, a constant, an inductive with no
    argument — or an untypable form ([tVar], [tEvar]), a primitive literal or a cofixpoint (both
    leaf [Lbad]). *)
Lemma tsd_atom_inv Γ d t0 g : tsd Γ d t0 = Iatom g ->
  ((∑ k, (t0 = tRel k) × (d <= k)) + (∑ s, t0 = tSort s) + (∑ c u, t0 = tConst c u)
   + (∑ ind u, t0 = tInd ind u [])) + (∑ id, t0 = tVar id) + (∑ ev l, t0 = tEvar ev l) + (∑ p, t0 = tPrim p)
   + (∑ mfix i, t0 = tCoFix mfix i).
Proof.
  intros e. destruct t0; try solve [tsd_other e].
  all: lazymatch type of e with
  | tsd _ _ (tRel ?n) = _ =>
    unfold tsd in e; cbn [trans] in e; autorewrite with tr in e;
    destruct (Nat.ltb n d) eqn:E; [discriminate e|]; apply Nat.ltb_ge in E;
    do 4 left; left; left; left; exists n; split; [reflexivity|lia]
  | tsd _ _ (tSort _) = _ => do 4 left; left; left; right; eexists; reflexivity
  | tsd _ _ (tConst _ _) = _ => do 4 left; left; right; do 2 eexists; reflexivity
  | tsd _ _ (tVar _) = _ => do 3 left; right; eexists; reflexivity
  | tsd _ _ (tEvar _ _) = _ => do 2 left; right; do 2 eexists; reflexivity
  | tsd _ _ (tPrim _) = _ => left; right; eexists; reflexivity
  | tsd _ _ (tInd ?I ?U ?args) = _ =>
    do 4 left; right; destruct (snoc_cases args) as [->|(l' & x & ->)]; [do 2 eexists; reflexivity|];
    rewrite tsd_ind, map_app, mkIApps_app in e; cbn [map mkIApps] in e; discriminate e
  | tsd _ _ (tCoFix ?mfix _) = _ =>
    right; do 2 eexists; reflexivity
  end.
Qed.

Lemma tsd_app_inv Γ d t0 f a : tsd Γ d t0 = Iapp f a ->
  (∑ na sA sB A B f0 a0, (t0 = tApp na sA sB A B f0 a0) × (f = tsd Γ d f0) × (a = tsd Γ d a0))
  + (∑ ind u ts a0, (t0 = tInd ind u (ts ++ [a0])) × (f = tsd Γ d (tInd ind u ts)) × (a = tsd Γ d a0))
  + (∑ r l, f = mkIApps (Ictor r) l)
  + (∑ mfix i, t0 = tCoFix mfix i).
Proof.
  intros e. destruct t0; try solve [tsd_other e].
  all: lazymatch type of e with
  | tsd _ _ (tApp _ _ _ _ _ _ _) = _ =>
    rewrite tsd_tApp in e; injection e as <- <-; do 3 left; do 7 eexists; split; [reflexivity|split; reflexivity]
  | tsd ?G ?D (tInd ?I ?U ?args) = _ =>
    destruct (snoc_cases args) as [->|(l' & x & ->)];
    [ destruct (tsd_ind0 G D I U) as [g e0]; rewrite e0 in e; discriminate e
    | rewrite tsd_ind, map_app, mkIApps_app in e; cbn in e; injection e as <- <-;
      do 2 left; right; do 4 eexists; split; [reflexivity|split; [|reflexivity]]; rewrite tsd_ind; reflexivity ]
  | tsd ?G ?D (tConstruct ?I ?K ?U ?args) = _ =>
    rewrite tsd_construct in e; destruct (tsd_ctor0 G D I K U) as [r e0]; rewrite e0 in e;
    destruct (snoc_cases args) as [->|(l' & x & ->)]; [discriminate e|];
    rewrite map_app, mkIApps_app in e; cbn in e; injection e as <- <-; left; right; do 2 eexists; reflexivity
  | tsd _ _ (tCoFix _ _) = _ => right; do 2 eexists; reflexivity
  end.
Qed.

End Codes.

(** ** Configurations and the PCUIC rows *)

Section Rows.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ).
Context (decls : Ast.Env.global_declarations) (tbd : nat -> LazyFront.tables) (Ld : nat -> LazyFront.leaf -> Prop).
(** The leaf predicate excludes [Lbad]: a cofixpoint's leaf (W-PLAN §14: the value engines decline
    cofixpoints, so the tables never hold [Lbad]). *)
Hypothesis hNoBad : forall n, ~ Ld n LazyFront.Lbad.

Local Abbreviation vty := (vty Σ decls tbd Ld).
Local Abbreviation vtys := (vtys Σ decls tbd Ld).
Local Abbreviation vatom := (vatom Σ decls tbd Ld).
Local Abbreviation vspine := (vspine Σ decls tbd Ld).
Local Abbreviation vargs := (vargs Σ decls tbd Ld).
Local Abbreviation tsd := (tsd decls tbd).
Local Abbreviation code_at := (code_at decls tbd Ld).
Local Abbreviation lv := (LazyFront.leaves_at (LazyFront.front_level decls) decls).
Local Notation conv Γ t u A := (cumulSpec0 typing Σ Γ Conv t u A).
Local Abbreviation rs := (rs (Σ := Σ)).

(** An [eval c env args] call, typed: the structural term [T] of the call at the type [R].
    [ce_spine]: the code is the code of [t0] under the environment's binders [Δ], the environment
    instantiates [Δ] by [s] ([vtys]), the arguments are a typed spine.  [ce_ind]: the code is a
    PARTIAL inductive node [tInd ind u ts0] (its code is [mkIApps (Iatom g) ts0], the spine of an
    [Iapp] whose head is an inductive atom); its arguments complete it ([ts], non-empty); the code
    is not a marker (it is the head of an [Iapp], [nmh], W2-WIRING-PLAN §2.3). *)
Inductive ceval (Γ : context) (c : il) (env args : list tvalue) : term -> term -> Type :=
| ce_spine Δ s t0 B spine R :
    vtys Γ env s Δ -> code_at Γ #|Δ| c t0 -> Σ ;;; Γ ,,, Δ |- t0 : B -> vspine Γ args spine ->
    Σ ;;; Γ |- mkApps (subst0 s t0) spine : R ->
    ceval Γ c env args (mkApps (subst0 s t0) spine) R
| ce_ind Δ s ind u ts0 ts R :
    vtys Γ env s Δ -> code_at Γ #|Δ| c (tInd ind u ts0) -> All (fun t => ∑ T, Σ ;;; Γ ,,, Δ |- t : T) ts0 ->
    vargs Γ args ts -> ts <> [] ->
    Σ ;;; Γ |- tInd ind u (map (subst0 s) ts0 ++ ts) : R ->
    is_marker c = false ->
    ceval Γ c env args (tInd ind u (map (subst0 s) ts0 ++ ts)) R.

(** An [apply v args] call, typed. *)
Definition capply (Γ : context) (v : tvalue) (args : list tvalue) (T R : term) : Type :=
  ∑ tv Tv spine, vty Γ v tv Tv × vspine Γ args spine × (T = mkApps tv spine) × (Σ ;;; Γ |- T : R).

(** The postcondition of a typed call: the result is [Tbot] (δ off on a defined atom) or a typed
    value whose term converts with the call's term at the call's type (the thunk clause's shape). *)
Definition post (Γ : context) (T R : term) (v : tvalue) : Type :=
  (v = Tbot) + ∑ t', vty Γ v t' R × conv Γ T t' R.

(** *** Value-level facts *)

Lemma vty_retype {Γ v t A B} : vty Γ v t A -> Σ ;;; Γ |- t : B -> vty Γ v t B.
Proof.
  intros h hB. pose proof (ch := typing_unique wfΣ Γ t A B (vty_typing wfΣ hInj h) hB).
  clear hB. induction ch as [X|X Y Z [s c] ch IH]; [exact h|].
  apply IH. exact (vty_cumul _ _ _ _ _ _ _ _ _ _ h (conv_r wfΣ c) c).
Qed.

Lemma rs_typing {Γ t u A} : rs Γ t u -> Σ ;;; Γ |- t : A -> conv Γ t u A × (Σ ;;; Γ |- u : A).
Proof. intros r h. pose proof (c := r A h). split; [exact c|exact (conv_r wfΣ c)]. Qed.

Lemma post_rs {Γ T T' R v} : rs Γ T T' -> Σ ;;; Γ |- T : R -> post Γ T' R v -> post Γ T R v.
Proof.
  intros r h [e|(t' & hv & c)]; [left; exact e|right].
  exists t'. split; [exact hv|exact (conv_trans wfΣ (r R h) c)].
Qed.

Lemma post_val {Γ v t R} : vty Γ v t R -> post Γ t R v.
Proof. intros h. right. exists t. split; [exact h|exact (conv_refl (vty_typing wfΣ hInj h))]. Qed.

Lemma vspine_app {Γ vs vs' sp sp'} : vspine Γ vs sp -> vspine Γ vs' sp' -> vspine Γ (vs ++ vs') (sp ++ sp').
Proof. induction 1; cbn; [intros h; exact h|intros h; constructor; [assumption|exact (IHX h)]]. Qed.

Lemma spine_rel_refl Γ sp : spine_rel (Σ := Σ) Γ sp sp.
Proof.
  induction sp as [|a sp IH]; constructor; [|exact IH].
  exists a.(aa_arg). split; [destruct a; reflexivity|apply rs_refl].
Qed.

Lemma capply_nil {Γ v T R} : capply Γ v [] T R -> vty Γ v T R.
Proof.
  intros (tv & Tv & sp & hv & hsp & -> & hT). inversion hsp; subst. exact (vty_retype hv hT).
Qed.

Lemma capply_post {Γ v T R} : capply Γ v [] T R -> post Γ T R v.
Proof. intros h. exact (post_val (capply_nil h)). Qed.

(** *** Codes of subterms (code inversion with the leaves) *)

Lemma code_rel_sub {Γ d i t0} : code_at Γ d (Irel i) t0 -> (t0 = tRel i) × (i < d).
Proof. intros [e _]. exact (tsd_rel_inv _ _ _ _ (eq_sym e)). Qed.

Lemma code_lam_sub {Γ d na A b t0} : code_at Γ d (Ilam na A b) t0 ->
  ∑ sA sB A0 B0 b0, (t0 = tLambda na sA sB A0 B0 b0) × code_at Γ (S d) b b0.
Proof.
  intros [e [L N]]. cbn [strip] in e. nmh_inv N.
  destruct (tsd_lam_inv _ _ _ _ _ _ (eq_sym e)) as (sA & sB & A0 & B0 & b0 & -> & eb).
  exists sA, sB, A0, B0, b0. split; [reflexivity|split; [exact eb|split; [|assumption]]].
  cbn [trans] in L. autorewrite with lv in L. apply Forall_app in L. exact (proj2 L).
Qed.

Lemma code_prod_sub {Γ d na A B t0} : code_at Γ d (Iprod na A B) t0 ->
  ∑ sA sB A0 B0, (t0 = tProd na sA sB A0 B0) × code_at Γ d A A0 × code_at Γ (S d) B B0.
Proof.
  intros [e [L N]]. cbn [strip] in e. nmh_inv N.
  destruct (tsd_prod_inv _ _ _ _ _ _ (eq_sym e)) as (sA & sB & A0 & B0 & -> & eA & eB).
  injection e as eA' eB'.
  exists sA, sB, A0, B0. split; [reflexivity|].
  cbn [trans] in L. autorewrite with lv in L. apply Forall_app in L as [L1 L2].
  split; repeat split; assumption.
Qed.

Lemma code_let_sub {Γ d na dd A b t0} : code_at Γ d (Ilet na dd A b) t0 ->
  ∑ sA d0 A0 b0 B0, (t0 = tLetIn na sA d0 A0 b0 B0) × code_at Γ d dd d0 × code_at Γ (S d) b b0.
Proof.
  intros [e [L N]]. cbn [strip] in e. nmh_inv N.
  destruct (tsd_let_inv _ _ _ _ _ _ _ (eq_sym e)) as (sA & d0 & A0 & b0 & B0 & -> & ed & eA & eb).
  injection e as ed' eA' eb'.
  exists sA, d0, A0, b0, B0. split; [reflexivity|].
  cbn [trans] in L. autorewrite with lv in L. apply Forall_app in L as [L1 L2]. apply Forall_app in L2 as [L2 L3].
  split; repeat split; assumption.
Qed.

Lemma app_head_mkIApps f l : app_head (mkIApps f l) = app_head f.
Proof. induction l as [|a l IH] in f |- *; [reflexivity|]. cbn. rewrite IH. reflexivity. Qed.

(** The application code: a PCUIC application, or one more argument of an inductive node.  The
    constructor-headed spine is lane 2; a cofixpoint is excluded by the leaves (W-PLAN §14). *)
Lemma code_app_sub {Γ d f a t0} :
  code_at Γ d (Iapp f a) t0 -> ctor_head (strip f) = None ->
  (∑ na sA sB A B f0 a0, (t0 = tApp na sA sB A B f0 a0) × code_at Γ d f f0 × code_at Γ d a a0)
  + (∑ ind u ts a0, (t0 = tInd ind u (ts ++ [a0])) × code_at Γ d f (tInd ind u ts) × code_at Γ d a a0).
Proof.
  intros [e [L N]] hc. cbn [strip] in e. nmh_inv N.
  destruct (tsd_app_inv _ _ _ _ _ (eq_sym e)) as [[[(na & sA & sB & A & B & f0 & a0 & -> & ef & ea)
     |(ind & u & ts & a0 & -> & ef & ea)]|(r & l & ef)]|(mfix & i & ->)].
  - left. exists na, sA, sB, A, B, f0, a0. split; [reflexivity|].
    cbn [trans] in L. rewrite LazyReflect.lv_mkApps in L. cbn [map concat] in L. rewrite app_nil_r in L.
    apply Forall_app in L as [L1 L2]. split; repeat split; assumption.
  - right. exists ind, u, ts, a0. split; [reflexivity|].
    cbn [trans] in L. rewrite LazyReflect.lv_mkApps, !map_app, concat_app in L. cbn [map concat] in L.
    rewrite app_nil_r, app_assoc in L. apply Forall_app in L as [L1 L2].
    split; repeat split; [exact ef| |assumption|exact ea|exact L2|assumption]. cbn [trans]. rewrite LazyReflect.lv_mkApps. exact L1.
  - exfalso. unfold ctor_head in hc. rewrite ef, app_head_mkIApps in hc. discriminate hc.
  - exfalso. cbn [trans] in L. rewrite LazyReflect.lv_cofix in L. inversion L as [|? ? hl _]. exact (hNoBad _ hl).
Qed.

(** The instance of an atom's code: a closed atom code, either an atom term (a sort, a constant, a
    free variable of [Γ]) or a parameterless inductive. *)
Lemma code_atom_inst {Γ d g t0 s vs Δ B} : vtys Γ vs s Δ -> d = #|Δ| -> code_at Γ d (Iatom g) t0 ->
  Σ ;;; Γ ,,, Δ |- t0 : B ->
  code_at Γ 0 (Iatom g) (subst0 s t0) ×
  ((is_atom_term (subst0 s t0) = true) + ∑ ind u, (t0 = tInd ind u []) × (subst0 s t0 = tInd ind u [])).
Proof.
  intros hs -> hc ht. pose proof (hl := vtys_length hs). split.
  { destruct hc as [e [L N]]. split; [|split; [|reflexivity]].
    - cbn [strip]. rewrite <- (code_inst (c := Iatom g) (conj e (conj L N))); [reflexivity|exact (snd hl)].
    - eapply lv_trans_subst; [eapply vtys_leaves; eassumption|]. rewrite (snd hl). exact L. }
  destruct hc as [e [L _]]. cbn [strip] in e.
  destruct (tsd_atom_inv _ _ _ _ (eq_sym e)) as [[[[[[[(k & -> & hk)|(so & ->)]|(c & u & ->)]|(ind & u & ->)]
      |(id & ->)]|(ev & l & ->)]|(p & ->)]|(mfix & i & ->)].
  - left. destruct hl as [_ hl]. rewrite subst_rel_gt; [reflexivity|lia].
  - left. reflexivity.
  - left. reflexivity.
  - right. exists ind, u. split; reflexivity.
  - destruct (typing_tVar_absurd (wfΣ := wfΣ) ht).
  - destruct (typing_tEvar_absurd (wfΣ := wfΣ) ht).
  - exfalso. cbn [trans] in L. destruct p as [? [?|?|?|?]]; cbn [trans_prim projT2] in L;
      rewrite ?LazyReflect.lv_int, ?LazyReflect.lv_float, ?LazyReflect.lv_string, ?LazyReflect.lv_array in L;
      inversion L as [|? ? hlb _]; exact (hNoBad _ hlb).
  - exfalso. cbn [trans] in L. rewrite LazyReflect.lv_cofix in L. inversion L as [|? ? hlb _]. exact (hNoBad _ hlb).
Qed.

(** *** Typing facts *)

Lemma chain_end_sort Γ X Y : Chain Σ Γ X Y -> (∑ s, Σ ;;; Γ |- Y : tSort s) + (X = Y).
Proof.
  induction 1 as [X|X Y Z [s c] ch IH].
  - right. reflexivity.
  - left. destruct IH as [[s' hZ]|<-]; [exists s'; exact hZ|].
    exists s. exact (cumul_typing wfΣ Γ Conv X Y (tSort s) c).2.
Qed.

(** A term typed at a sort is not typed at a product. *)
Lemma sort_not_prod Γ t X na sA sB A B :
  lift_typing typing Σ Γ (j_vass_s na A sA) -> Σ ;;; Γ ,, vass na sA A |- B : tSort sB ->
  Σ ;;; Γ |- t : tProd na sA sB A B -> Σ ;;; Γ |- t : tSort X -> False.
Proof.
  intros hA hB hf hs.
  pose proof (hprod := type_Prod Σ Γ na A B sA sB hA hB).
  pose proof (ch := typing_unique wfΣ Γ _ _ _ hf hs).
  pose proof (c := ComputationalSoundness.chain_comparison_at_sort wfΣ ch hprod).
  destruct (chain_end_sort _ _ _ ch) as [[r hr]|e]; [|discriminate e].
  destruct (property1_product_left hInj Γ Conv na sA sB A B _ _ _ _ ltac:(apply PCUICNormalCertificate.TypingCertificates.dn_whnf_prod)
              ltac:(apply PCUICNormalCertificate.TypingCertificates.dn_whnf_sort) hprod hr c)
    as (? & ? & ? & ? & ? & e & _). discriminate e.
Qed.

Lemma head_applied {Γ f a sp T} : Σ ;;; Γ |- mkApps f (a :: sp) : T ->
  ∑ sA sB A B, lift_typing typing Σ Γ (j_vass_s (aa_name a) A sA) × (Σ ;;; Γ ,, vass (aa_name a) sA A |- B : tSort sB)
    × (Σ ;;; Γ |- f : tProd (aa_name a) sA sB A B).
Proof.
  intros h. cbn [mkApps] in h. unfold mkApp in h. destruct (annotated_mkApps_head h) as [U hU].
  destruct (inversion_tApp (wfΣ := wfΣ) hU) as (hA & hB & hf & _).
  exists (aa_sdom a), (aa_scod a), (aa_dom a), (aa_cod a). split; [exact hA|split; [exact hB|exact hf]].
Qed.

(** P5: a product is never applied; P6: neither is an inductive node (it is saturated). *)
Lemma prod_not_applied {Γ na sA sB A B a sp T} : Σ ;;; Γ |- mkApps (tProd na sA sB A B) (a :: sp) : T -> False.
Proof.
  intros h. destruct (head_applied h) as (? & ? & ? & ? & hA & hB & hf).
  destruct (inversion_tProd (wfΣ := wfΣ) hf) as [hA' hB'].
  exact (sort_not_prod _ _ _ _ _ _ _ _ hA hB hf (type_Prod Σ Γ na A B sA sB hA' hB')).
Qed.

Lemma ind_not_applied {Γ ind u ts a sp T} : Σ ;;; Γ |- mkApps (tInd ind u ts) (a :: sp) : T -> False.
Proof.
  intros h. destruct (head_applied h) as (? & ? & ? & ? & hA & hB & hf).
  destruct (inversion_tInd (wfΣ := wfΣ) hf) as (mdecl & idecl & wf & hd & hc & hi).
  exact (sort_not_prod _ _ _ _ _ _ _ _ hA hB hf (type_Ind Σ Γ ind u ts mdecl idecl wf hd hc hi)).
Qed.

Lemma ctx_inst_typed {Γ args Δ} : ctx_inst (typing Σ) Γ args Δ -> All (fun t => ∑ T, Σ ;;; Γ |- t : T) args.
Proof. induction 1; [constructor| |assumption]. constructor; [eexists; eassumption|assumption]. Qed.

Lemma ind_args_typed {Γ ind u ts T} : Σ ;;; Γ |- tInd ind u ts : T -> All (fun t => ∑ T, Σ ;;; Γ |- t : T) ts.
Proof. intros h. destruct (inversion_tInd (wfΣ := wfΣ) h) as (? & ? & _ & _ & _ & hi). exact (ctx_inst_typed hi). Qed.

Lemma vtys_nth {Γ vs s Δ} : vtys Γ vs s Δ -> forall i v, inth i vs = Some v ->
  ∑ t T, (nth_error s i = Some t) × vty Γ v t T.
Proof.
  induction 1 as [|v' vs a s Δ na sA A _ IH hv|v' vs a s Δ na sA d A _ IH hv _]; intros i v e;
    [destruct i; discriminate e| |];
    (destruct i as [|i]; cbn in e |- *; [injection e as <-; exists a, (subst0 s A); split; [reflexivity|exact hv]|exact (IH i v e)]).
Qed.

Lemma ind_code_shape {Γ d c ind u ts0} : code_at Γ d c (tInd ind u ts0) ->
  (∑ g, (ts0 = []) × (strip c = Iatom g)) + (∑ f a, strip c = Iapp f a).
Proof.
  intros [e _]. rewrite tsd_ind in e. destruct (tsd_ind0 (decls := decls) (tbd := tbd) Γ d ind u) as [g eg]. rewrite eg in e.
  destruct (snoc_cases ts0) as [->|(l & x & ->)]; [left; exists g; split; [reflexivity|exact e]|right].
  rewrite map_app, mkIApps_app in e. cbn in e. do 2 eexists. exact e.
Qed.

Ltac not_ind hc := let e := fresh "e" in
  destruct (ind_code_shape hc) as [(? & _ & e)|(? & ? & e)]; cbn [strip] in e; discriminate e.

(** *** Rows: variables, λ, β *)

(** [eval (Irel i) env args = apply v args] with [inth i env = Some v]. *)
Lemma row_rel {Γ i env args v T R} : ceval Γ (Irel i) env args T R -> inth i env = Some v -> capply Γ v args T R.
Proof.
  intros h e. destruct h as [Δ s t0 B spine R hs hc ht hsp hT|Δ s ind u ts0 ts R hs hc _ _ _ _ _]; [|not_ind hc].
  destruct (code_rel_sub hc) as [-> hi]. destruct (vtys_nth hs i v e) as (t & Tt & et & hv).
  assert (e0 : subst0 s (tRel i) = t) by (rewrite (subst_rel_eq s 0 i t i et eq_refl), lift0_p; reflexivity).
  rewrite e0 in hT |- *. exists t, Tt, spine. split; [exact hv|split; [exact hsp|split; [reflexivity|exact hT]]].
Qed.

(** [eval (Ilam na A b) env args = apply (Tclos (Ilam na A b) env) args]. *)
Lemma row_lam {Γ na A b env args T R} : ceval Γ (Ilam na A b) env args T R ->
  capply Γ (Tclos (Ilam na A b) env) args T R.
Proof.
  intros h. destruct h as [Δ s t0 B spine R hs hc ht hsp hT|Δ s ind u ts0 ts R hs hc _ _ _ _ _]; [|not_ind hc].
  exists (subst0 s t0), (subst0 s B), spine. split; [|split; [exact hsp|split; [reflexivity|exact hT]]].
  eapply vty_clos; [exact hs|exact hc|reflexivity|exact ht].
Qed.

(** [apply (Tclos c rho) args] enters [grab]: the closure's body under its environment. *)
Lemma row_grab {Γ c rho args T R} : capply Γ (Tclos c rho) args T R -> ceval Γ c rho args T R.
Proof.
  intros (tv & Tv & sp & hv & hsp & -> & hT).
  destruct (vty_clos_view hv) as (Δ & s & t0 & A0 & hs & hc & ht & ->).
  exact (ce_spine _ _ _ _ _ _ _ _ _ _ hs hc ht hsp hT).
Qed.

(** One [bind_nest] step (β on): the λ's body under the extended environment; the structural term
    makes one head β step. *)
Lemma row_beta {Γ na A b env va args T R} : ceval Γ (Ilam na A b) env (va :: args) T R ->
  ∑ T', ceval Γ b (va :: env) args T' R × reds_nb Σ Γ T T'.
Proof.
  intros h. destruct h as [Δ s t0 B spine R hs hc ht hsp hT|Δ s ind u ts0 ts R hs hc _ _ _ _ _]; [|not_ind hc].
  destruct (code_lam_sub hc) as (sA & sB & A0 & B0 & b0 & -> & hcb).
  inversion hsp as [|? ? a1 sp hva hsp' e1 e2]; subst.
  cbn [subst mkApps] in hT |- *. unfold mkApp in hT |- *.
  destruct (annotated_mkApps_head hT) as [Th hh].
  destruct (beta_arg_retype wfΣ hInj _ _ _ _ _ _ _ _ _ _ _ _ _ _ hh) as [_ ha].
  destruct (inversion_tLambda (wfΣ := wfΣ) ht) as (_ & _ & hb).
  assert (r : red1a_nb Σ Γ (mkApps (tApp (aa_name a1) (aa_sdom a1) (aa_scod a1) (aa_dom a1) (aa_cod a1)
                  (tLambda na sA sB (subst s 0 A0) (subst s 1 B0) (subst s 1 b0)) (aa_arg a1)) sp)
                (mkApps (subst0 (aa_arg a1 :: s) b0) sp)).
  { apply red1a_nb_mkApps_head. rewrite (subst_cons0 (aa_arg a1) s 0 b0). apply rn_beta. }
  exists (mkApps (subst0 (aa_arg a1 :: s) b0) sp). split; [|exact (reds_nb_one Σ r)].
  refine (ce_spine _ _ _ _ (Δ ,, vass na sA A0) _ _ _ _ _ _ hcb hb hsp' (red1a_nb_typing wfΣ hInj hT r)).
  eapply vtys_ass; [exact hs|exact (vty_retype hva ha)].
Qed.

(** [bind_nest] runs out of arguments (a partial application): [Tpap fn all skip]. *)
Lemma row_pap {Γ v all skip T R} : capply Γ v all T R -> vty Γ (Tpap v all skip) T R.
Proof. intros (tv & Tv & sp & hv & hsp & -> & hT). eapply vty_pap; eassumption. Qed.

(** [grab] with β off: [Taccu (TAclos fn) all]. *)
Lemma row_beta_off {Γ v all T R} : capply Γ v all T R -> vty Γ (Taccu (TAclos v) all) T R.
Proof.
  intros (tv & Tv & sp & hv & hsp & -> & hT). eapply vty_accu; [eapply va_clos; exact hv|exact hsp|exact hT].
Qed.

(** [apply (Tpap f old skip) args] restarts on [f] with [old ++ args]. *)
Lemma row_pap_restart {Γ f old skip args T R} : capply Γ (Tpap f old skip) args T R -> capply Γ f (old ++ args) T R.
Proof.
  intros (tv & Tv & sp & hv & hsp & -> & hT).
  destruct (vty_pap_view hv) as (tf & Tf & sp0 & hf & hsp0 & ->).
  rewrite <- mkApps_app in hT |- *. exists tf, Tf, (sp0 ++ sp).
  split; [exact hf|split; [exact (vspine_app hsp0 hsp)|split; [reflexivity|exact hT]]].
Qed.

(** *** Views of values *)

Lemma vty_accu_view {Γ a old t A} : vty Γ (Taccu a old) t A ->
  (∑ ta sp, vatom Γ a ta × vspine Γ old sp × (t = mkApps ta sp))
  + (∑ g ind u ts, (a = TAid g) × (t = tInd ind u ts))
  + (∑ r ind k u ts, (a = TActor r) × (t = tConstruct ind k u ts)).
Proof.
  intros h. remember (Taccu a old) as v eqn:ev. induction h; try discriminate ev; try exact (IHh ev).
  - injection ev as -> ->. left; left. do 2 eexists. split; [eassumption|split; [eassumption|reflexivity]].
  - injection ev; intros; subst. left; right. do 4 eexists. split; reflexivity.
  - injection ev; intros; subst. right. do 5 eexists. split; reflexivity.
Qed.

Lemma vty_prod_view {Γ na vA c t A} : vty Γ (Tprod na vA c) t A -> ∑ sA sB X Y, t = tProd na sA sB X Y.
Proof.
  intros h. remember (Tprod na vA c) as v eqn:ev. induction h; try discriminate ev; try exact (IHh ev).
  injection ev; intros; subst. do 4 eexists. reflexivity.
Qed.

Lemma vty_thunk_view {Γ k th t A} : vty Γ (Tthunk k th) t A ->
  (Thunk.force th = Tbot) + ∑ t', vty Γ (Thunk.force th) t' A × conv Γ t t' A.
Proof.
  intros h. remember (Tthunk k th) as v eqn:ev. induction h; try discriminate ev.
  - injection ev; intros; subst. destruct s0 as [eb|(t' & hv & _ & cc)]; [left; exact eb|right; exists t'; split; assumption].
  - injection ev; intros; subst. destruct s as [eb|(t' & hv & _ & cc)]; [left; exact eb|right; exists t'; split; assumption].
  - destruct (IHh ev) as [eb|(t' & hv & cc)]; [left; exact eb|right].
    pose proof (hB := vty_typing wfΣ hInj (vty_cumul _ _ _ _ _ _ _ _ _ _ h t0 c)). pose proof (c' := conv_at wfΣ cc hB). exists t'. split; [exact (vty_retype hv (conv_r wfΣ c'))|exact c'].
Qed.

(** *** Rows: accumulate, products applied, thunks *)

(** [apply (Taccu a old) args = Taccu a (old ++ args)] (constructor heads: lane 2). *)
Lemma row_accu {Γ a old args T R} : (forall r, a <> TActor r) ->
  capply Γ (Taccu a old) args T R -> vty Γ (Taccu a (old ++ args)) T R.
Proof.
  intros nc h. destruct args as [|x args]; [rewrite app_nil_r; exact (capply_nil h)|].
  destruct h as (tv & Tv & sp & hv & hsp & -> & hT).
  destruct (vty_accu_view hv) as [[(ta & sp0 & ha & hsp0 & ->)|(g & ind & u & ts & -> & ->)]|(r & _ & _ & _ & _ & er & _)].
  - rewrite <- mkApps_app in hT |- *. eapply vty_accu; [exact ha|exact (vspine_app hsp0 hsp)|exact hT].
  - inversion hsp; subst. destruct (ind_not_applied hT).
  - destruct (nc r er).
Qed.

(** [apply (Tprod ..) (a :: args)] does not happen on typed configurations (P5). *)
Lemma row_prod_applied {Γ na vA c x args T R} : capply Γ (Tprod na vA c) (x :: args) T R -> False.
Proof.
  intros (tv & Tv & sp & hv & hsp & -> & hT). destruct (vty_prod_view hv) as (? & ? & ? & ? & ->).
  inversion hsp; subst. exact (prod_not_applied hT).
Qed.

(** [apply (Tthunk k th) args = apply (Thunk.force th) args]. *)
Lemma row_thunk_force {Γ k th args T R} : capply Γ (Tthunk k th) args T R ->
  (Thunk.force th = Tbot) + ∑ T', capply Γ (Thunk.force th) args T' R × rs Γ T T'.
Proof.
  intros (tv & Tv & sp & hv & hsp & -> & hT). destruct (vty_thunk_view hv) as [eb|(t' & hf & c)]; [left; exact eb|right].
  pose proof (r := mkApps_rs wfΣ (rs_of_conv wfΣ c) (spine_rel_refl Γ sp)).
  exists (mkApps t' sp). split; [|exact r].
  exists t', Tv, sp. split; [exact hf|split; [exact hsp|split; [reflexivity|exact (snd (rs_typing r hT))]]].
Qed.

(** A sub-result entering an argument-less position, applied to a typed spine. *)
Lemma capply_conv {Γ v t' T0 R0 args sp R} : vty Γ v t' R0 -> conv Γ T0 t' R0 -> vspine Γ args sp ->
  Σ ;;; Γ |- mkApps T0 sp : R -> ∑ T', capply Γ v args T' R × rs Γ (mkApps T0 sp) T'.
Proof.
  intros hv c hsp hT. pose proof (r := mkApps_rs wfΣ (rs_of_conv wfΣ c) (spine_rel_refl Γ sp)).
  exists (mkApps t' sp). split; [|exact r].
  exists t', R0, sp. split; [exact hv|split; [exact hsp|split; [reflexivity|exact (snd (rs_typing r hT))]]].
Qed.

Lemma code_unmark {Γ d p t0} : (code_at Γ d (Ithunk p) t0 -> code_at Γ d p t0) × (code_at Γ d (Iforce p) t0 -> code_at Γ d p t0).
Proof. split; intros [e [L N]]; repeat split; assumption. Qed.

(** The argument-less sub-call of a spine configuration on the same environment. *)
Lemma ceval_sub0 {Γ env s Δ c t0 B} : vtys Γ env s Δ -> code_at Γ #|Δ| c t0 -> Σ ;;; Γ ,,, Δ |- t0 : B ->
  ceval Γ c env [] (subst0 s t0) (subst0 s B).
Proof.
  intros hs hc ht. exact (ce_spine _ _ _ _ _ _ _ _ [] _ hs hc ht (vsp_nil _ _ _ _ _)
    (csub_typing wfΣ hInj (vtys_csub wfΣ hInj hs) ht)).
Qed.

(** [eval (Ithunk p) env args = apply (mkthunk p env) args], [mkthunk p env = Tthunk (None, p, env) th]
    with [th] forcing [eval p env nil]: the sub-call and the thunk clause give the typed [apply].
    A marker never codes a partial inductive node ([ce_ind]'s [is_marker c = false]). *)
Lemma row_mkthunk {Γ p env args T R} : ceval Γ (Ithunk p) env args T R ->
  ∑ T0 R0, ceval Γ p env [] T0 R0 ×
     forall th, ((Thunk.force th = Tbot) + ∑ t', vty Γ (Thunk.force th) t' R0 × (is_thunk (Thunk.force th) = false) × conv Γ T0 t' R0) ->
       capply Γ (Tthunk (None, p, env) th) args T R.
Proof.
  intros h. destruct h as [Δ s t0 B spine R hs hc ht hsp hT|Δ s ind u ts0 ts R hs hc _ _ _ _ hm];
    [|discriminate hm].
  pose proof (hc' := fst code_unmark hc).
  exists (subst0 s t0), (subst0 s B). split; [exact (ceval_sub0 hs hc' ht)|].
  intros th cl. exists (subst0 s t0), (subst0 s B), spine. split; [|split; [exact hsp|split; [reflexivity|exact hT]]].
  eapply vty_thunk; [exact hs|exact hc'|exact ht|exact cl].
Qed.

(** [eval (Iforce p) env args = apply (force_val (eval p env nil)) args]. *)
Lemma row_force {Γ p env args T R} : ceval Γ (Iforce p) env args T R ->
  ∑ T0 R0, ceval Γ p env [] T0 R0 ×
     forall v t', vty Γ v t' R0 -> conv Γ T0 t' R0 ->
       (force_val v = Tbot) + ∑ T', capply Γ (force_val v) args T' R × rs Γ T T'.
Proof.
  intros h. destruct h as [Δ s t0 B spine R hs hc ht hsp hT|Δ s ind u ts0 ts R hs hc _ _ _ _ hm];
    [|discriminate hm].
  pose proof (hc' := snd code_unmark hc).
  exists (subst0 s t0), (subst0 s B). split; [exact (ceval_sub0 hs hc' ht)|].
  intros v t' hv c. destruct v; cbn [force_val]; try (right; exact (capply_conv hv c hsp hT)).
  destruct (vty_thunk_view hv) as [eb|(t'' & hf & c')]; [left; exact eb|right].
  exact (capply_conv hf (conv_trans wfΣ c c') hsp hT).
Qed.

(** *** Rows: atoms *)

Lemma code_ind_level {Γ d c ind u} : code_at Γ d c (tInd ind u []) -> code_at Γ 0 c (tInd ind u []).
Proof.
  intros [e [L N]]. split; [|split; [|exact N]].
  - rewrite e. unfold tsd, ValueTyped.tsd. cbn [trans map Ast.mkApps]. autorewrite with tr. reflexivity.
  - cbn [trans map Ast.mkApps] in L |- *. autorewrite with lv in L |- *. exact L.
Qed.

(** The two shapes of an atom configuration: an atom term applied to a typed spine, or a
    (saturated) inductive node whose head is the atom. *)
Lemma atom_cases {Γ g env args T R} : ceval Γ (Iatom g) env args T R ->
  (∑ t A sp, (is_atom_term t = true) × code_at Γ 0 (Iatom g) t × (Σ ;;; Γ |- t : A) × vspine Γ args sp
     × (T = mkApps t sp) × (Σ ;;; Γ |- T : R))
  + (∑ ind u ts, code_at Γ 0 (Iatom g) (tInd ind u []) × vargs Γ args ts × (T = tInd ind u ts) × (Σ ;;; Γ |- T : R)).
Proof.
  intros h. destruct h as [Δ s t0 B spine R hs hc ht hsp hT|Δ s ind u ts0 ts R hs hc _ hargs _ hT _].
  - destruct (code_atom_inst hs eq_refl hc ht) as [hc0 [isat|(ind & u & -> & es)]].
    + left. exists (subst0 s t0), (subst0 s B), spine.
      split; [exact isat|split; [exact hc0|split; [exact (csub_typing wfΣ hInj (vtys_csub wfΣ hInj hs) ht)|split; [exact hsp|split; [reflexivity|exact hT]]]]].
    + right. rewrite es in hc0, hT |- *. destruct spine as [|a sp]; [|destruct (ind_not_applied hT)].
      inversion hsp; subst. exists ind, u, []. split; [exact hc0|split; [constructor|split; [reflexivity|exact hT]]].
  - destruct (ind_code_shape hc) as [(g' & -> & e)|(? & ? & e)]; [|discriminate e].
    right. exists ind, u, ts. split; [exact (code_ind_level hc)|split; [exact hargs|split; [reflexivity|exact hT]]].
Qed.

(** [eval (Iatom g) env args] with no table slot and δ off: [Taccu (TAid g) args]. *)
Lemma row_atom_free {Γ g env args T R} : ceval Γ (Iatom g) env args T R -> vty Γ (Taccu (TAid g) args) T R.
Proof.
  intros h. destruct (atom_cases h) as [(t & A & sp & isat & hc & ht & hsp & -> & hT)|(ind & u & ts & hc & hargs & -> & hT)].
  - eapply vty_accu; [eapply va_id; [exact isat|exact hc|exact ht]|exact hsp|exact hT].
  - eapply vty_accu_ind; [exact hc|exact hargs|exact hT].
Qed.

(** A table slot for the atom [g] (W1's [gtab] invariant, one slot): the value of every atom term
    coded [g] at each of its types; for an inductive atom, the bare accumulator. *)
Definition slot_ok Γ (g : gidx) (v : tvalue) : Type :=
  (forall t A, is_atom_term t = true -> code_at Γ 0 (Iatom g) t -> Σ ;;; Γ |- t : A -> vty Γ v t A)
  × (forall ind u, code_at Γ 0 (Iatom g) (tInd ind u []) -> v = Taccu (TAid g) []).

(** [eval (Iatom g) env args = apply v args] with [gget G g = Some v]. *)
Lemma row_atom_glob {Γ g env args v T R} : ceval Γ (Iatom g) env args T R -> slot_ok Γ g v ->
  capply Γ v args T R + ((v = Taccu (TAid g) []) × vty Γ (Taccu (TAid g) args) T R).
Proof.
  intros h [hv hi]. pose proof (hfree := row_atom_free h).
  destruct (atom_cases h) as [(t & A & sp & isat & hc & ht & hsp & -> & hT)|(ind & u & ts & hc & _ & _ & _)].
  - left. exists t, A, sp. split; [exact (hv t A isat hc ht)|split; [exact hsp|split; [reflexivity|exact hT]]].
  - right. split; [exact (hi ind u hc)|exact hfree].
Qed.

(** *** Rows: δ (global thunk slots) *)

Lemma ceval_closed {Γ p t1 A} : code_at Γ 0 p t1 -> Σ ;;; Γ |- t1 : A -> ceval Γ p [] [] t1 A.
Proof.
  intros hc ht. pose proof (h := ce_spine Γ p [] [] [] [] t1 A [] A).
  cbn [mkApps] in h. rewrite subst_empty in h. exact (h (vtys_nil _ _ _ _ _) hc ht (vsp_nil _ _ _ _ _) ht).
Qed.

(** The unfolding of a constant (the δ step behind a global thunk slot). *)
Lemma delta_reds {Γ c decl body u} : declared_constant Σ c decl -> decl.(cst_body) = Some body ->
  reds_nb Σ Γ (tConst c u) body@[u].
Proof. intros hd hb. exact (reds_nb_one Σ (rn_delta _ _ _ _ _ _ hd hb)). Qed.

(** The unfolding of a let-bound hypothesis of [Γ]. *)
Lemma rel_reds {Γ i decl body} : nth_error Γ i = Some decl -> decl.(decl_body) = Some body ->
  reds_nb Σ Γ (tRel i) (lift0 (S i) body).
Proof. intros hd hb. exact (reds_nb_one Σ (rn_rel _ _ _ _ _ hd hb)). Qed.

(** [tlink_slot] with δ on: [Tthunk (Some g, gcode g, nil) th], [th] forcing the evaluation of the
    unfolding [t1] of the atom (a [ceval_closed] configuration). *)
Lemma row_gslot {Γ g p e th t A t1} : is_atom_term t = true -> code_at Γ 0 (Iatom g) t -> Σ ;;; Γ |- t : A ->
  reds_nb Σ Γ t t1 ->
  ((Thunk.force th = Tbot) + ∑ t', vty Γ (Thunk.force th) t' A × (is_thunk (Thunk.force th) = false) × conv Γ t1 t' A) ->
  vty Γ (Tthunk (Some g, p, e) th) t A.
Proof.
  intros isat hc ht r cl. eapply vty_gthunk; [exact isat|exact hc|exact ht|].
  destruct cl as [eb|(t' & hv & nt & c)]; [left; exact eb|right].
  exists t'. split; [exact hv|split; [exact nt|exact (conv_trans wfΣ (fst (reds_nb_cumul wfΣ hInj ht r)) c)]].
Qed.

(** *** Rows: products and lets *)

(** [eval (Iprod na A B) env args = apply (Tprod na vA (Tclos (Ilam na A B) env)) args] with
    [vA = eval A env nil]; a product is never applied, so [args = nil]. *)
Lemma row_prod {Γ na A B env args T R} : ceval Γ (Iprod na A B) env args T R ->
  (args = []) × ∑ T0 sA, ceval Γ A env [] T0 (tSort sA) ×
    forall vA cA, vty Γ vA cA (tSort sA) -> conv Γ T0 cA (tSort sA) ->
      ∑ t', vty Γ (Tprod na vA (Tclos (Ilam na A B) env)) t' R × conv Γ T t' R.
Proof.
  intros h. destruct h as [Δ s t0 B' spine R hs hc ht hsp hT|Δ s ind u ts0 ts R hs hc _ _ _ _ _]; [|not_ind hc].
  destruct (code_prod_sub hc) as (sA & sB & A0 & B0 & -> & hcA & _).
  destruct spine as [|x sp]; [|cbn [subst] in hT; destruct (prod_not_applied hT)].
  inversion hsp; subst. split; [reflexivity|].
  destruct (inversion_tProd (wfΣ := wfΣ) ht) as [hA hB]. pose proof (hA0 := unlift_TypUniv hA).
  exists (subst0 s A0), sA. split; [exact (ceval_sub0 hs hcA hA0)|].
  intros vA cA hv c. cbn [mkApps subst] in hT |- *.
  pose proof (cc := prod_dom_conv wfΣ hT c).
  exists (tProd na sA sB cA (subst s 1 B0)). split; [|exact cc].
  refine (vty_retype _ (conv_r wfΣ cc)).
  eapply vty_prod; [exact hv|exact hs|exact hc|exact (type_Prod Σ _ na A0 B0 sA sB hA hB)|exact c].
Qed.

(** [eval (Ilet na d A b) env args] with ζ on: [eval b (vd :: env) args], [vd = eval d env nil];
    the let slot is typed by [vtys_def]. *)
Lemma row_let_zeta {Γ na d A b env args T R} : ceval Γ (Ilet na d A b) env args T R ->
  ∑ T0 R0, ceval Γ d env [] T0 R0 ×
    forall vd td, vty Γ vd td R0 -> conv Γ T0 td R0 -> ∑ T', ceval Γ b (vd :: env) args T' R × rs Γ T T'.
Proof.
  intros h. destruct h as [Δ s t0 B' spine R hs hc ht hsp hT|Δ s ind u ts0 ts R hs hc _ _ _ _ _]; [|not_ind hc].
  destruct (code_let_sub hc) as (sA & d0 & A0 & b0 & B0 & -> & hcd & hcb).
  destruct (inversion_tLetIn (wfΣ := wfΣ) ht) as (sT & hj & _ & hb). pose proof (hd := unlift_TermTyp hj).
  exists (subst0 s d0), (subst0 s A0). split; [exact (ceval_sub0 hs hcd hd)|].
  intros vd td hv c. cbn [subst] in hT |- *.
  assert (r : red1a_nb Σ Γ (mkApps (tLetIn na sA (subst s 0 d0) (subst s 0 A0) (subst s 1 b0) (subst s 1 B0)) spine)
                (mkApps (subst0 (subst0 s d0 :: s) b0) spine)).
  { apply red1a_nb_mkApps_head. rewrite (subst_cons0 (subst0 s d0) s 0 b0). apply rn_zeta. }
  pose proof (hcs := vtys_csub wfΣ hInj hs).
  assert (hcs' : csub (Σ := Σ) Γ (subst0 s d0 :: s) (td :: s) (Δ ,, vdef na sA d0 A0)).
  { eapply csub_def; [exact hcs|exact (conv_refl (csub_typing wfΣ hInj hcs hd))|exact c]. }
  pose proof (r1 := rs_of_conv wfΣ (fst (reds_nb_cumul wfΣ hInj hT (reds_nb_one Σ r)))).
  pose proof (r2 := mkApps_rs wfΣ (rs_of_conv wfΣ (csub_conv wfΣ hInj hcs' _ _ hb)) (spine_rel_refl Γ spine)).
  pose proof (rr := rs_trans wfΣ r1 r2).
  exists (mkApps (subst0 (td :: s) b0) spine). split; [|exact rr].
  refine (ce_spine _ _ _ _ (Δ ,, vdef na sA d0 A0) _ _ _ _ _ _ hcb hb hsp (snd (rs_typing rr hT))).
  eapply vtys_def; [exact hs|exact hv|exact c].
Qed.

(** [eval (Ilet na d A b) env args] with ζ off: [Taccu (TAlet na d A b env) args]. *)
Lemma row_let_accu {Γ na d A b env args T R} : ceval Γ (Ilet na d A b) env args T R ->
  vty Γ (Taccu (TAlet na d A b env) args) T R.
Proof.
  intros h. destruct h as [Δ s t0 B' spine R hs hc ht hsp hT|Δ s ind u ts0 ts R hs hc _ _ _ _ _]; [|not_ind hc].
  eapply vty_accu; [eapply va_let; [exact hs|exact hc|exact ht]|exact hsp|exact hT].
Qed.

(** *** Rows: application *)

Lemma All2_rs_refl Γ l : All2 (rs Γ) l l.
Proof. induction l; constructor; [apply rs_refl|assumption]. Qed.

(** [strip] keeps the constructor head of a code with no marker head (W2-WIRING-PLAN §1: the
    [H_app] row reads [ctor_head (strip f) = None] from the family's [ctor_head f = None]). *)
Lemma ctor_head_strip f : nmh f = true -> is_marker f = false -> ctor_head (strip f) = ctor_head f.
Proof.
  unfold ctor_head. induction f; intros hn hm; try reflexivity; try discriminate hm.
  cbn [strip app_head]. apply nmh_app in hn as (hf & _ & hmf). exact (IHf1 hf hmf).
Qed.

Lemma ctor_head_strip_app f a : nmh (Iapp f a) = true -> ctor_head f = None -> ctor_head (strip f) = None.
Proof. intros hn e. apply nmh_app in hn as (hf & _ & hmf). rewrite ctor_head_strip; assumption. Qed.

(** [eval (Iapp f a) env args] with [ctor_head f = None]: [va = eval a env nil], then
    [eval f env (va :: args)].  Three configurations: a PCUIC application (its argument joins the
    spine), the last argument of an inductive node under a spine configuration, or under an
    inductive configuration (its argument joins the node's arguments). *)
Lemma row_app {Γ f a env args T R} :
  ctor_head (strip f) = None ->
  ceval Γ (Iapp f a) env args T R ->
  ∑ T0 R0, ceval Γ a env [] T0 R0 ×
    forall va ta, vty Γ va ta R0 -> conv Γ T0 ta R0 -> ∑ T', ceval Γ f env (va :: args) T' R × rs Γ T T'.
Proof.
  intros hct h.
  destruct h as [Δ s t0 B' spine R hs hc ht hsp hT|Δ s ind u ts0 tsx R hs hc hts0 hargs _ hT _ _];
    pose proof (hmf := proj2 (proj2 (nmh_app _ _ (proj2 (proj2 hc))))).
  - destruct (code_app_sub hc hct) as [(na & sA & sB & A0 & B0 & f0 & a0 & -> & hcf & hca)
        |(ind & u & ts & a0 & -> & hcf & hca)].
    + destruct (inversion_tApp (wfΣ := wfΣ) ht) as (_ & _ & hf & ha).
      exists (subst0 s a0), (subst0 s A0). split; [exact (ceval_sub0 hs hca ha)|].
      intros va ta hv c.
      pose proof (rr := mkApps_rs wfΣ (rs_refl Γ (subst0 s f0))
        (All2_cons (y := mk_app_annot na sA sB (subst s 0 A0) (subst s 1 B0) ta)
           (x := mk_app_annot na sA sB (subst s 0 A0) (subst s 1 B0) (subst s 0 a0))
           (ta; (eq_refl, rs_of_conv wfΣ c)) (spine_rel_refl Γ spine))).
      exists (mkApps (subst0 s f0) (mk_app_annot na sA sB (subst s 0 A0) (subst s 1 B0) ta :: spine)).
      split; [|exact rr].
      refine (ce_spine _ _ _ _ Δ s f0 _ _ _ hs hcf hf _ (snd (rs_typing rr hT))).
      constructor; [exact hv|exact hsp].
    + destruct spine as [|x sp]; [|cbn [subst] in hT; destruct (ind_not_applied hT)].
      inversion hsp; subst.
      destruct (All_app (ind_args_typed ht)) as [hts ha]. inversion ha as [|? ? (Ta & hTa) _]; subst.
      exists (subst0 s a0), (subst0 s Ta). split; [exact (ceval_sub0 hs hca hTa)|].
      intros va ta hv c. cbn [mkApps subst] in hT |- *. rewrite map_app in hT |- *. cbn [map] in hT |- *.
      pose proof (rr := ind_rs wfΣ (ind := ind) (u := u)
        (All2_app_rs (All2_rs_refl Γ (map (subst s 0) ts)) (All2_cons (rs_of_conv wfΣ c) (All2_nil)))).
      exists (tInd ind u (map (subst0 s) ts ++ [ta])). split; [|exact rr].
      refine (ce_ind _ _ _ _ Δ s ind u ts [ta] R hs hcf hts _ ltac:(discriminate) (snd (rs_typing rr hT)) hmf).
      econstructor; [exact hv|constructor].
  - destruct (code_app_sub hc hct) as [(? & ? & ? & ? & ? & ? & ? & e & _)
        |(ind' & u' & ts & a0 & e & hcf & hca)]; [discriminate e|].
    injection e as -> -> ->.
    destruct (All_app hts0) as [hts ha]. inversion ha as [|? ? (Ta & hTa) _]; subst.
    exists (subst0 s a0), (subst0 s Ta). split; [exact (ceval_sub0 hs hca hTa)|].
    intros va ta hv c. rewrite map_app, <- app_assoc in hT |- *. cbn [map app] in hT |- *.
    pose proof (rr := ind_rs wfΣ (ind := ind') (u := u')
      (All2_app_rs (All2_rs_refl Γ (map (subst s 0) ts)) (All2_cons (rs_of_conv wfΣ c) (All2_rs_refl Γ tsx)))).
    exists (tInd ind' u' (map (subst0 s) ts ++ ta :: tsx)). split; [|exact rr].
    refine (ce_ind _ _ _ _ Δ s ind' u' ts (ta :: tsx) R hs hcf hts _ ltac:(discriminate) (snd (rs_typing rr hT)) hmf).
    econstructor; [exact hv|exact hargs].
Qed.

End Rows.
