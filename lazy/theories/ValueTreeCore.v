(* Distributed under the terms of the MIT license. *)
(** * ValueTreeCore.v — the core of a side (plan §2.6 B1 + addendum 4; moved out of ValueTreeMeasure.v at §2.13 K5')

    [core Σ E s]: a witness with its passive frames removed — trailing
    applications to the run's η-variables [E] and projections of
    non-coinductive η-records ([peta], the typed projection clause); a bare
    η-variable under such frames has no core.  [core_eta]: the η child's
    side [f x] has the lifted core of [f].  [frames_step]: one [red1a] step
    of a typed side under passive frames is a step of the head, the β
    consuming an η-variable, or the ι consuming a [peta] projection; a
    cofixpoint under a [peta] projection is impossible by typing
    ([proj_cofix_absurd]).

    A pure move of [ValueTreeMeasure.v]'s §1 (K5'): [Red1aOrdK.v] (the
    element order) needs it, and [ValueTreeMeasure.v]'s measure part needs
    [Red1aOrdK.v].  [cel], [cel_proj] and the core decrease lemmas stay in
    [ValueTreeMeasure.v] (rewritten on [ecterm]). *)

From Stdlib Require Import List Arith Lia Relations Wellfounded.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCases PCUICLiftSubst PCUICSigmaCalculus PCUICCumulativitySpec PCUICGlobalEnv.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC Require PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
From MetaRocq.Lazy Require EngineSpec.
From MetaRocq.Lazy Require Import Red1aStrengthen Red1aOrd.
From MetaRocq.Lazy Require Normalization LazyEngineTyped.

Set Default Goal Selector "!".

Abbreviation red1a := EngineSpec.red1a.
(** ** 1. The core of a side *)

(** [peta Σ p]: [p] projects an η-record that is not coinductive (plan §2.6,
    addendum 4: the typed projection clause).  A TYPED projection of such a
    record never has a cofixpoint as scrutinee ([proj_cofix_absurd]), so its
    [red1a] steps are steps of the scrutinee or ι. *)
Definition peta (Σ : global_env) (p : projection) : bool :=
  match lookup_inductive Σ p.(proj_ind) with
  | Some (mdecl, idecl) => eta_record idecl && negb (isCoFinite mdecl.(ind_finite))
  | None => false
  end.

(** [E i]: the variable [i] of the call's context is an η-variable of the
    run.  The core strips the trailing applications to η-variables (B1) and
    the projections [peta] accepts (addendum 4). *)
Fixpoint core (Σ : global_env) (E : nat -> bool) (t : term) : option term :=
  match t with
  | tRel i => if E i then None else Some t
  | tApp _ _ _ _ _ f (tRel i) => if E i then core Σ E f else Some t
  | tProj p _ _ _ n => if peta Σ p then core Σ E n else Some t
  | _ => Some t
  end.

(** The argument is an η-variable. *)
Definition evar_arg (E : nat -> bool) (a : app_annot) : bool :=
  match a.(aa_arg) with tRel i => E i | _ => false end.

(** The passive frames around a core: an application to an η-variable, or a
    [peta] projection.  [plug zs h]: [zs] innermost first. *)
Variant pframe : Type :=
| PApp (a : app_annot)
| PProj (p : projection) (u : Instance.t) (pars : list term) (s : sort).

Definition plug1 (f : pframe) (t : term) : term :=
  match f with PApp a => mkApp a t | PProj p u pars s => tProj p u pars s t end.

Fixpoint plug (zs : list pframe) (h : term) : term :=
  match zs with [] => h | f :: zs => plug zs (plug1 f h) end.

Definition pf_ok (Σ : global_env) (E : nat -> bool) (f : pframe) : bool :=
  match f with PApp a => evar_arg E a | PProj p _ _ _ => peta Σ p end.
Definition pfs_ok (Σ : global_env) (E : nat -> bool) (zs : list pframe) : Prop := forallb (pf_ok Σ E) zs = true.

(** The η-variables are assumptions of the context. *)
Definition eassum (E : nat -> bool) (Γ : context) : Prop :=
  forall i, E i = true -> exists d, nth_error Γ i = Some d /\ d.(decl_body) = None.

Section Core.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}.

Lemma plug_app zs : forall f h, plug (zs ++ [f]) h = plug1 f (plug zs h).
Proof. induction zs as [|g zs IH]; intros f h; [reflexivity|]. cbn. apply IH. Qed.

Lemma pfs_ok_app E zs f : pfs_ok Σ E zs -> pf_ok Σ E f = true -> pfs_ok Σ E (zs ++ [f]).
Proof. unfold pfs_ok. intros h1 h2. rewrite forallb_app, h1. cbn. now rewrite h2. Qed.

Lemma pfs_ok_cons E f zs : pfs_ok Σ E (f :: zs) -> pf_ok Σ E f = true /\ pfs_ok Σ E zs.
Proof. unfold pfs_ok. cbn. apply andb_true_iff. Qed.

Lemma core_plug1 E f h : pf_ok Σ E f = true -> core Σ E (plug1 f h) = core Σ E h.
Proof.
  destruct f as [[na sA sB A B arg]|p u pars s]; unfold pf_ok, evar_arg, plug1, mkApp; cbn; intros hf.
  - destruct arg; try discriminate hf. cbn. now rewrite hf.
  - now rewrite hf.
Qed.

Lemma core_plug E : forall zs h, pfs_ok Σ E zs -> core Σ E (plug zs h) = core Σ E h.
Proof.
  induction zs as [|f zs IH]; intros h hz; [reflexivity|]. apply pfs_ok_cons in hz as [h1 h2].
  cbn. rewrite (IH _ h2). exact (core_plug1 E f h h1).
Qed.

(** A core is a head of the side: [t = plug zs c] with [zs] passive frames. *)
Lemma core_decomp E : forall t c, core Σ E t = Some c -> exists zs, t = plug zs c /\ pfs_ok Σ E zs.
Proof.
  induction t; intros c e; cbn in e;
    try (injection e as <-; exists []; split; reflexivity).
  - destruct (E n); [discriminate|]. injection e as <-. exists []. split; reflexivity.
  - destruct t4; try (injection e as <-; exists []; split; reflexivity).
    destruct (E n) eqn:En; [|injection e as <-; exists []; split; reflexivity].
    destruct (IHt3 c e) as [zs [-> hz]].
    exists (zs ++ [PApp (mk_app_annot na sA sB t1 t2 (tRel n))]). split.
    + rewrite plug_app. reflexivity.
    + apply pfs_ok_app; [exact hz|]. cbn. unfold evar_arg. cbn. exact En.
  - destruct (peta Σ p) eqn:ep; [|injection e as <-; exists []; split; reflexivity].
    destruct (IHt c e) as [zs [-> hz]]. exists (zs ++ [PProj p ui params s]). split.
    + rewrite plug_app. reflexivity.
    + apply pfs_ok_app; [exact hz|exact ep].
Qed.

Lemma core_none E : forall t, core Σ E t = None -> exists i zs, t = plug zs (tRel i) /\ E i = true /\ pfs_ok Σ E zs.
Proof.
  induction t; intros e; cbn in e; try discriminate.
  - destruct (E n) eqn:En; [|discriminate]. exists n, []. split; [reflexivity|]. split; [exact En|reflexivity].
  - destruct t4; try discriminate. destruct (E n) eqn:En; [|discriminate].
    destruct (IHt3 e) as (i & zs & -> & Ei & hz). exists i, (zs ++ [PApp (mk_app_annot na sA sB t1 t2 (tRel n))]).
    split; [rewrite plug_app; reflexivity|]. split; [exact Ei|].
    apply pfs_ok_app; [exact hz|]. cbn. unfold evar_arg. cbn. exact En.
  - destruct (peta Σ p) eqn:ep; [|discriminate].
    destruct (IHt e) as (i & zs & -> & Ei & hz). exists i, (zs ++ [PProj p ui params s]).
    split; [rewrite plug_app; reflexivity|]. split; [exact Ei|]. apply pfs_ok_app; [exact hz|exact ep].
Qed.

Lemma core_idem E t c : core Σ E t = Some c -> core Σ E c = Some c.
Proof.
  intros e. destruct (core_decomp E t c e) as [zs [-> hz]]. rewrite <- e. symmetry. exact (core_plug E zs c hz).
Qed.

(** A head under frames is [⊴] the whole, in the same context. *)
Lemma ole_plug Γ : forall zs h, ole Σ (Γ, h) (Γ, plug zs h).
Proof.
  induction zs as [|f zs IH]; intros h; [apply rt_refl|]. cbn. eapply rt_trans; [|exact (IH _)].
  apply rt_step. right. destruct f as [a|p u pars s]; cbn; [unfold mkApp; apply is_app_l|apply is_proj_c].
Qed.

Lemma core_ole E Γ t c : core Σ E t = Some c -> ole Σ (Γ, c) (Γ, t).
Proof. intros e. destruct (core_decomp E t c e) as [zs [-> _]]. apply ole_plug. Qed.

(** (c1): the η child's side.  [Eη E]: the η-variables of the extended context. *)
Definition Eη (E : nat -> bool) : nat -> bool := fun i => match i with 0 => true | S j => E j end.

Lemma core_lift1 E : forall t, core Σ (Eη E) (lift0 1 t) = option_map (lift0 1) (core Σ E t).
Proof.
  induction t; cbn; try reflexivity.
  - destruct (E n); reflexivity.
  - destruct t4; cbn; try reflexivity. destruct (E n); [exact IHt3|reflexivity].
  - destruct (peta Σ p); [exact IHt|reflexivity].
Qed.

Lemma core_eta E na sA sB A B f :
  core Σ (Eη E) (tApp na sA sB A B (lift0 1 f) (tRel 0)) = option_map (lift0 1) (core Σ E f).
Proof. cbn. apply core_lift1. Qed.

Lemma eassum_eta E Γ d : eassum E Γ -> d.(decl_body) = None -> eassum (Eη E) (Γ ,, d).
Proof. intros h hd [|i] Ei; cbn in *; [exists d; split; [reflexivity|exact hd]|exact (h i Ei)]. Qed.

(** *** Typing: the declaration behind [peta], and the cofixpoint inversion *)

Section Typed.
Context (wfΣ : wf Σ) (hInj : Property1 Σ).

Lemma decl_ind_lookup {ind md id} : declared_inductive Σ ind md id -> lookup_inductive Σ ind = Some (md, id).
Proof. intros hd. exact (declared_inductive_lookup_gen (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)). Qed.

Lemma peta_decl {p md id cd pd} : declared_projection Σ p md id cd pd -> peta Σ p = true ->
  eta_record id = true /\ isCoFinite md.(ind_finite) = false.
Proof.
  intros [[hd _] _] hp. cbn in hd. unfold peta in hp. rewrite (decl_ind_lookup hd) in hp.
  apply andb_true_iff in hp as [h1 h2]. split; [exact h1|]. destruct (isCoFinite _); [discriminate|reflexivity].
Qed.

Lemma peta_intro {p md id cd pd} : declared_projection Σ p md id cd pd ->
  eta_record id = true -> isCoFinite md.(ind_finite) = false -> peta Σ p = true.
Proof. intros [[hd _] _] h1 h2. cbn in hd. unfold peta. rewrite (decl_ind_lookup hd), h1, h2. reflexivity. Qed.

(** The inversion lemma (addendum 4): a typed projection of a non-coinductive
    inductive over an applied cofixpoint is contradictory. *)
Lemma proj_cofix_absurd_decl {Γ p u pars s mfix idx args T md id cd pd} :
  declared_projection Σ p md id cd pd -> isCoFinite md.(ind_finite) = false ->
  typing Σ Γ (tProj p u pars s (mkApps (tCoFix mfix idx) args)) T -> False.
Proof.
  intros dp fin ht. destruct (PCUICAlphaAdmissible.inversion_tProj (wfΣ := wfΣ) ht) as [md' [id' [cd' [pd' [dp' [_ [hc _]]]]]]].
  pose proof (decl_ind_lookup (proj1 (proj1 dp))) as e. pose proof (decl_ind_lookup (proj1 (proj1 dp'))) as e'. cbn in e, e'. rewrite e' in e.
  injection e as <- <-.
  exact (LazyEngineTyped.cofix_not_inductive wfΣ hInj hc (proj1 (proj1 dp)) fin).
Qed.

Lemma proj_cofix_absurd {Γ p u pars s mfix idx args T} : peta Σ p = true ->
  typing Σ Γ (tProj p u pars s (mkApps (tCoFix mfix idx) args)) T -> False.
Proof.
  intros hp ht. destruct (PCUICAlphaAdmissible.inversion_tProj (wfΣ := wfΣ) ht) as [md [id [cd [pd [dp _]]]]].
  exact (proj_cofix_absurd_decl dp (proj2 (peta_decl dp hp)) ht).
Qed.

Lemma plug1_typed {Γ f h T} : typing Σ Γ (plug1 f h) T -> ∑ T', typing Σ Γ h T'.
Proof.
  destruct f as [a|p u pars s]; cbn; intros ht.
  - unfold mkApp in ht. destruct (PCUICAlphaAdmissible.inversion_tApp (wfΣ := wfΣ) ht) as (_ & _ & hf & _).
    eexists; exact hf.
  - destruct (PCUICAlphaAdmissible.inversion_tProj (wfΣ := wfΣ) ht) as [md [id [cd [pd [_ [_ [hc _]]]]]]].
    eexists; exact hc.
Qed.

Lemma plug_typed {Γ} : forall zs h T, typing Σ Γ (plug zs h) T -> ∑ T', typing Σ Γ h T'.
Proof.
  induction zs as [|f zs IH]; intros h T ht; [exists T; exact ht|]. cbn in ht.
  destruct (IH _ _ ht) as [T1 h1]. exact (plug1_typed h1).
Qed.

(** *** Steps under passive frames *)

Lemma mkApps_eq_tApp X : forall args na sA sB A B h a, mkApps X args = tApp na sA sB A B h a ->
  ((args = []) * (X = tApp na sA sB A B h a)) +
  (∑ args0, (args = args0 ++ [mk_app_annot na sA sB A B a]) * (h = mkApps X args0)).
Proof.
  intros args na sA sB A B h a e. destruct (List.rev args) as [|z rargs] eqn:er.
  - left. apply (f_equal (@List.rev _)) in er. rewrite rev_involutive in er. cbn in er. subst args.
    split; [reflexivity|exact e].
  - right. assert (args = List.rev rargs ++ [z]) as ->.
    { rewrite <- (rev_involutive args), er. reflexivity. }
    rewrite mkApps_app in e. unfold mkApp in e. cbn in e. injection e as e1 e2 e3 e4 e5 e6 e7.
    exists (List.rev rargs). split; [|symmetry; exact e6]. f_equal. f_equal. destruct z; cbn in *; subst; reflexivity.
Qed.

Lemma red1a_rel_body Γ i u : red1a Σ Γ (tRel i) u -> exists d b, nth_error Γ i = Some d /\ d.(decl_body) = Some b.
Proof.
  intros r. remember (tRel i) as t eqn:Et. destruct r; try discriminate Et.
  - injection Et as ->. eexists _, _. split; eassumption.
  - exfalso. destruct args using rev_ind; cbn in Et; [discriminate|]. rewrite mkApps_app in Et. discriminate.
Qed.

(** One step of a typed [plug zs h], [zs] passive: a step of [h], the β
    consuming the innermost η-variable, or the ι consuming the innermost
    [peta] projection. *)
Lemma frames_step {Γ E} (hE : eassum E Γ) : forall zs h u T, pfs_ok Σ E zs -> typing Σ Γ (plug zs h) T ->
  red1a Σ Γ (plug zs h) u ->
  (∑ h', red1a Σ Γ h h' × (u = plug zs h')) +
  (∑ na sA sB A B e z zs', (h = tLambda na sA sB A B e) × (zs = PApp z :: zs') × (u = plug zs' (e {0 := z.(aa_arg)}))) +
  (∑ p u0 pars s u' args arg zs', (h = tConstruct p.(proj_ind) 0 u' args) × (zs = PProj p u0 pars s :: zs') ×
     (nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg) × (u = plug zs' arg)).
Proof.
  induction zs as [|f zs IH]; intros h u T hz ht r.
  - left. left. exists u. split; [exact r|reflexivity].
  - apply pfs_ok_cons in hz as [hf hz']. cbn in ht, r.
    destruct (IH _ _ _ hz' ht r) as [[[h2 [r2 ->]]|(? & ? & ? & ? & ? & ? & ? & ? & e1 & _)]|(? & ? & ? & ? & ? & ? & ? & ? & e1 & _)];
      [|destruct f; discriminate e1|destruct f; discriminate e1].
    destruct (plug_typed zs _ _ ht) as [T1 ht1].
    destruct f as [z|p u0 pars s].
    + (* an application to an η-variable *)
      unfold pf_ok, evar_arg in hf. destruct (aa_arg z) eqn:ei; try discriminate hf. rename n into i. rename hf into Ei.
      cbn in r2. unfold mkApp in r2. rewrite ei in r2.
      remember (tApp (aa_name z) (aa_sdom z) (aa_scod z) (aa_dom z) (aa_cod z) h (tRel i)) as X eqn:EX.
      destruct r2; try discriminate EX.
      * (* β *) injection EX as -> -> -> -> -> <- ->. left. right.
        exists na', sA', sB', A', B', t, z, zs. split; [reflexivity|]. split; [reflexivity|]. rewrite ei. reflexivity.
      * (* fix *) destruct (mkApps_eq_tApp _ _ _ _ _ _ _ _ _ EX) as [[-> eX]|[args0 [-> eh]]]; [discriminate eX|].
        subst h. match goal with hc : is_constructor _ _ = true |- _ => rename hc into hcon end.
        match goal with hn : nth_error (_ ++ _) narg = Some _ |- _ => rename hn into hnth end.
        destruct (Compare_dec.lt_dec narg #|args0|) as [lt|ge]; [|apply Nat.nlt_ge in ge].
        -- left. left. exists (mkApps fn args0). split.
           ++ eapply EngineSpec.ra_fix; [eassumption| | |eassumption].
              ** unfold is_constructor in *. rewrite map_app, nth_error_app_lt in hcon by (rewrite length_map; exact lt). exact hcon.
              ** rewrite nth_error_app_lt in hnth by exact lt. exact hnth.
           ++ rewrite mkApps_app. cbn. unfold mkApp. f_equal. f_equal. destruct z; cbn in *. f_equal. symmetry. exact ei.
        -- exfalso. unfold is_constructor in hcon. rewrite map_app in hcon.
           rewrite nth_error_app_ge in hcon by (rewrite length_map; exact ge).
           rewrite length_map in hcon. destruct (narg - #|args0|) as [|k]; cbn in hcon; [discriminate|].
           destruct k; discriminate.
      * (* app_l *) injection EX as -> -> -> -> -> -> ->. left. left. exists f'. split; [exact r2|].
        cbn. unfold mkApp. rewrite ei. destruct z; reflexivity.
      * (* app_r: an η-variable does not step *)
        injection EX as -> -> -> -> -> -> ->. exfalso. destruct (red1a_rel_body _ _ _ r2) as (d & b & e & eb).
        destruct (hE _ Ei) as (d' & e' & eb'). rewrite e in e'. injection e' as <-. congruence.
    + (* a [peta] projection *)
      cbn in hf, r2, ht1. remember (tProj p u0 pars s h) as X eqn:EX. destruct r2; try discriminate EX.
      * (* fix: not a projection *) exfalso. destruct args using rev_ind; cbn in EX; [discriminate EX|]. rewrite mkApps_app in EX. discriminate EX.
      * (* cofixpoint under the projection: impossible *)
        injection EX as ? ? ? ? ?; subst. exfalso. exact (proj_cofix_absurd hf ht1).
      * (* ι *) injection EX as ? ? ? ? ?; subst. right.
        do 8 eexists. split; [reflexivity|]. split; [reflexivity|]. split; [eassumption|reflexivity].
      * (* inside *) injection EX as ? ? ? ? ?; subst. left. left. exists c'. split; [exact r2|reflexivity].
Qed.

End Typed.

End Core.
