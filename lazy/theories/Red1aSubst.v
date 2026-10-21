(* Distributed under the terms of the MIT license. *)
(** * Red1aSubst.v — [red1a] under a mixed, reducing substitution (WP-M-b)

    [red1a] ([EngineSpec.v]) reduces the ERASED positions of a term only:
    the annotations ([tLambda]'s codomain, [tApp]'s domain and codomain,
    [tLetIn]'s body type, [tProj]'s parameters) are never reduced.  Hence a
    reduction [s →*a t] of a substituted term does not give
    [subst0 [s] u →*a subst0 [t] u] when the variable occurs in an
    annotation of [u].  The witness of the substituted term is instead the
    MIXED substitution [msubst ss ts k u]: [ss] at the erased occurrences,
    [ts] at the annotation occurrences.

    - [msubst] and its equations: [msubst ss ss = subst ss], and its erasure
      is the erasure of [subst ss] ([trans_msubst]: the annotations are
      exactly what [trans] drops).
    - the congruences of [reds_a] (many [red1a] steps, V3's [ValueRep.v]).
    - [reds_a_msubst_gen]: [msubst ss ts k u →*a subst ts k u], for [u]
      red-ready ([ra_ready]: the case nodes at erased positions are declared
      and well formed, no evar or primitive at an erased position) and
      [ss →*a ts] stable under weakening.
    - [typing_ra_ready]: a typed term is red-ready.

    STATUS (run 3, spec v6.6): §1–4 ([msubst], [reds_a_msubst*]) are OFF
    the current path.  They were the route to a [holds]-witness of
    [subst0 ts u] itself, which also needs the typing of [msubst] (WP-M-b
    (iii)); that typing is blocked by the guard axioms (packet
    [lazy/gates/WP-Mb.md], "Run 2") and is abandoned.  They stay as
    proved, assumption-clean lemmas.  The current path is §6 (V3's "third
    way"): [inject_holds] in origin form, witnessed by the uniform
    [subst0 rs u]; [held_subst_typing] is its metatheory.  WP-M-a is no
    longer a hypothesis here: [red1a_weakening_holds] (V3's
    [Red1aRename.red1a_lift0]). *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICLiftSubst
  PCUICTyping PCUICOnOne PCUICInduction.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Lazy Require EngineSpec OriginSyntactic.
From MetaRocq.Lazy Require Import ValueRep.
From MetaRocq.PCUIC Require Import PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require Import PCUICAlphaCase.
From Equations.Prop Require Import DepElim.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.PCUIC Require PCUICAnnotatedCumulTyping.
From MetaRocq.Lazy Require OriginTyped Red1aRename.
From MetaRocq.PCUIC Require Import PCUICSubslet PCUICSubstitution PCUICConversionChain PCUICAnnotatedTypingUnique.
From MetaRocq.PCUIC.Typing Require Import PCUICSubstCongr.
From MetaRocq.PCUIC.Conversion Require PCUICNormalSound.
From Stdlib Require Import Lia.

Set Default Goal Selector "!".


Abbreviation red1a := EngineSpec.red1a.

(** ** 1. The mixed substitution *)

Section MSubst.
Variables (ss ts : list term).

Fixpoint msubst (k : nat) (u : term) : term :=
  match u with
  | tRel n =>
    if Nat.leb k n then
      match nth_error ss (n - k) with
      | Some b => lift0 k b
      | None => tRel (n - List.length ss)
      end
    else tRel n
  | tEvar ev args => tEvar ev (List.map (msubst k) args)
  | tLambda na sA sB T C M =>
      tLambda na sA sB (msubst k T) (subst ts (S k) C) (msubst (S k) M)
  | tApp na sA sB A B u v =>
      tApp na sA sB (subst ts k A) (subst ts (S k) B) (msubst k u) (msubst k v)
  | tProd na sA sB A B => tProd na sA sB (msubst k A) (msubst (S k) B)
  | tLetIn na sB b ty b' T =>
      tLetIn na sB (msubst k b) (msubst k ty) (msubst (S k) b') (subst ts (S k) T)
  | tCase ind p c brs =>
    let p' := map_predicate_k id msubst k p in
    let brs' := map_branches_k msubst id k brs in
    tCase ind p' (msubst k c) brs'
  | tInd ind ui args => tInd ind ui (List.map (msubst k) args)
  | tConstruct ind c ui args => tConstruct ind c ui (List.map (msubst k) args)
  | tProj p ui pars sp c => tProj p ui (List.map (subst ts k) pars) sp (msubst k c)
  | tFix mfix idx =>
    let k' := List.length mfix + k in
    tFix (List.map (map_def (msubst k) (msubst k')) mfix) idx
  | tCoFix mfix idx =>
    let k' := List.length mfix + k in
    tCoFix (List.map (map_def (msubst k) (msubst k')) mfix) idx
  | tPrim p => tPrim (map_prim (msubst k) p)
  | x => x
  end.

End MSubst.

(** With the same substitution at both kinds of occurrences, [msubst] is
    [subst]. *)
Lemma msubst_same ss k t : msubst ss ss k t = subst ss k t.
Proof.
  induction t in k |- * using term_forall_list_ind; cbn; try reflexivity;
    try solve [f_equal; eauto; solve_all].
Qed.

(** The erasure does not see the annotation occurrences. *)
Lemma trans_msubst_subst ss ts k t : trans (msubst ss ts k t) = trans (subst ss k t).
Proof.
  induction t in k |- * using term_forall_list_ind; cbn [msubst subst trans]; try reflexivity;
    try solve [f_equal; eauto; solve_all].
  all: try solve [repeat (f_equal; eauto)].
  - destruct X as [hpar [hind [_ hret]]]. cbn. f_equal; [f_equal| |].
    all: rewrite ?map_map; try (apply All_map_eq).
    + eapply All_impl; [exact hpar|]. intros; cbn; eauto.
    + eauto.
    + f_equal. apply All_map_eq. eapply All_impl; [exact hind|]. intros; cbn; eauto.
    + eauto.
    + eapply All_impl; [exact X0|]. intros [] [_ h]; cbn in *. f_equal. eauto.
  - destruct p as [tag v]; destruct v; cbn in *; try reflexivity.
    destruct X as [h1 [h2 h3]]. unfold map_array_model; cbn. f_equal; eauto.
    rewrite !map_map. apply All_map_eq. eapply All_impl; [exact h3|]. intros; cbn; eauto.
Qed.

Lemma trans_msubst ss ts k t :
  trans (msubst ss ts k t) = Ast.subst (map trans ss) k (trans t).
Proof. rewrite trans_msubst_subst. apply OriginSyntactic.tred_trans_subst. Qed.

(** ** 2. Many annotated steps, and their congruences *)

Section Reds.
Context {cf : checker_flags} (Σ : global_env_ext).

(** A one-step congruence is a many-step congruence. *)
Lemma reds_map {Γ Γ'} (f : term -> term) :
  (forall x y, red1a Σ Γ' x y -> red1a Σ Γ (f x) (f y)) ->
  forall x y, reds_a Σ Γ' x y -> reds_a Σ Γ (f x) (f y).
Proof.
  intros hf x y r. induction r as [t|t u w r _ IH]; [apply rs_refl|].
  exact (rs_step _ _ _ (hf _ _ r) IH).
Qed.

(** Reducing a list position by position, left to right.  [I] is an
    invariant of the list the positions' contexts may depend on (the types
    of a fixpoint block, for its bodies). *)
Lemma reds_list {B} Γ (F : list B -> term) (Q : nat -> B -> B -> Type) (I : list B -> Prop) :
  (forall pre x y post, I (pre ++ x :: post) -> Q #|pre| x y ->
     reds_a Σ Γ (F (pre ++ x :: post)) (F (pre ++ y :: post)) × I (pre ++ y :: post)) ->
  forall l l' pre, I (pre ++ l) -> All2i Q #|pre| l l' -> reds_a Σ Γ (F (pre ++ l)) (F (pre ++ l')).
Proof.
  intros hstep l l' pre hI a.
  remember #|pre| as n eqn:en. induction a as [n|n x y l l' q a IH] in pre, en, hI |- *.
  - apply rs_refl.
  - subst n. destruct (hstep pre x y l hI q) as [r hI'].
    eapply reds_trans; [exact r|].
    specialize (IH (pre ++ [y])). rewrite <- !app_assoc in IH. cbn in IH.
    apply IH; first [exact hI'|rewrite length_app; cbn; lia].
Qed.

Lemma reds_list0 {B} Γ (F : list B -> term) (Q : nat -> B -> B -> Type) (I : list B -> Prop) :
  (forall pre x y post, I (pre ++ x :: post) -> Q #|pre| x y ->
     reds_a Σ Γ (F (pre ++ x :: post)) (F (pre ++ y :: post)) × I (pre ++ y :: post)) ->
  forall l l', I l -> All2i Q 0 l l' -> reds_a Σ Γ (F l) (F l').
Proof. intros h l l' hI a. exact (reds_list Γ F Q I h l l' [] hI a). Qed.

(** One [OnOne2] position. *)
Lemma reds_onone2 Γ (F : list term -> term) :
  (forall l l', OnOne2 (red1a Σ Γ) l l' -> red1a Σ Γ (F l) (F l')) ->
  forall pre x y post, reds_a Σ Γ x y -> reds_a Σ Γ (F (pre ++ x :: post)) (F (pre ++ y :: post)).
Proof.
  intros hF pre x y post r.
  apply (reds_map (Γ' := Γ) (fun z => F (pre ++ z :: post))); [|exact r].
  intros a b s. apply hF. apply OnOne2_app. constructor. exact s.
Qed.

Lemma reds_onone2_list Γ (F : list term -> term) :
  (forall l l', OnOne2 (red1a Σ Γ) l l' -> red1a Σ Γ (F l) (F l')) ->
  forall l l', All2 (reds_a Σ Γ) l l' -> reds_a Σ Γ (F l) (F l').
Proof.
  intros hF l l' a.
  apply (reds_list0 Γ F (fun _ => reds_a Σ Γ) (fun _ => True)); [|exact I|].
  - intros pre x y post _ r. split; [|exact I]. exact (reds_onone2 Γ F hF pre x y post r).
  - clear -a. generalize 0. induction a; intros n; constructor; auto.
Qed.

End Reds.

(** Building an [All2i] position by position. *)
Lemma All2i_of_nth {A B} (R : nat -> A -> B -> Type) n (l : list A) (l' : list B) :
  #|l| = #|l'| ->
  (forall i x y, nth_error l i = Some x -> nth_error l' i = Some y -> R (n + i) x y) ->
  All2i R n l l'.
Proof.
  induction l as [|x l IH] in n, l' |- *; destruct l' as [|y l']; cbn; intros hl h; try discriminate.
  - constructor.
  - constructor.
    + specialize (h 0 x y eq_refl eq_refl). now rewrite Nat.add_0_r in h.
    + apply IH; [lia|]. intros i a b ha hb. specialize (h (S i) a b ha hb).
      now rewrite Nat.add_succ_r in h.
Qed.

(** ** 3. Red-readiness

    What the reduction of [msubst ss ts k t] to [subst ts k t] needs of
    [t], at its ERASED positions only (the annotations are substituted by
    [ts] on both sides): the binder context of a case predicate and of a
    case branch has the length of the node's own [pcontext]/[bcontext]
    ([red1a]'s congruences reduce under [case_predicate_context]/
    [case_branch_context] of a DECLARED inductive, so the node's inductive
    is declared and the node well formed), and no evar or primitive ([red1a]
    has no congruence for them).  [typing_ra_ready]: typed terms are
    red-ready. *)

Definition allP (l : list Type) : Type := fold_right prod unit l.

Lemma allP_map {A} (P : A -> Type) l : allP (map P l) -> All P l.
Proof. induction l as [|x l IH]; cbn; [constructor|]. intros [h1 h2]. constructor; auto. Qed.

Lemma map_allP {A} (P : A -> Type) l : All P l -> allP (map P l).
Proof. induction 1; cbn; [exact tt|]. split; auto. Qed.

Section Ready.
Context (Σ : global_env_ext).

Fixpoint ra_ready (t : term) : Type :=
  match t with
  | tEvar _ _ | tPrim _ => False
  | tProd _ _ _ A B => ra_ready A × ra_ready B
  | tLambda _ _ _ A _ b => ra_ready A × ra_ready b
  | tLetIn _ _ b B t _ => ra_ready b × ra_ready B × ra_ready t
  | tApp _ _ _ _ _ f a => ra_ready f × ra_ready a
  | tInd _ _ args => allP (map ra_ready args)
  | tConstruct _ _ _ args => allP (map ra_ready args)
  | tCase ci p c brs =>
      (∑ mdecl idecl, declared_inductive Σ ci.(ci_ind) mdecl idecl ×
         wf_predicate mdecl idecl p × wf_branches idecl brs) ×
      allP (map ra_ready p.(pparams)) × allP (map ra_ready p.(pindices)) ×
      ra_ready p.(preturn) × ra_ready c ×
      allP (map (fun br => ra_ready br.(bbody)) brs)
  | tProj _ _ _ _ c => ra_ready c
  | tFix mfix _ | tCoFix mfix _ =>
      allP (map (fun d => ra_ready d.(dtype) × ra_ready d.(dbody)) mfix)
  | _ => unit
  end.

End Ready.

(** Typed terms are red-ready. *)

Lemma All2i_All_r {A B} {R : nat -> A -> B -> Type} {P : B -> Type} {n l l'} :
  All2i R n l l' -> (forall i x y, R i x y -> P y) -> All P l'.
Proof. induction 1; intros h; constructor; eauto. Qed.

Section ReadyTyped.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma typing_not_evar {Γ n l T} : typing Σ Γ (tEvar n l) T -> False.
Proof. intros h. depind h; eauto. Qed.

Lemma typing_not_prim {Γ p T} : typing Σ Γ (tPrim p) T -> False.
Proof. intros h. depind h; eauto. Qed.

Lemma typing_ra_ready Γ t T : typing Σ Γ t T -> ra_ready Σ t.
Proof.
  induction t in Γ, T |- * using term_forall_list_ind; intros h; cbn [ra_ready];
    try exact tt.
  - exact (typing_not_evar h).
  - destruct (inversion_tProd (wfΣ := wfΣ) h) as [hA hB].
    split; [exact (IHt1 _ _ hA.2.π2.1)|exact (IHt2 _ _ hB)].
  - destruct (inversion_tLambda (wfΣ := wfΣ) h) as [hA [_ ht]].
    split; [exact (IHt1 _ _ hA.2.π2.1)|exact (IHt3 _ _ ht)].
  - destruct (inversion_tLetIn (wfΣ := wfΣ) h) as [sT [hb [_ ht]]].
    split; [exact (IHt1 _ _ hb.1)|split; [exact (IHt2 _ _ hb.2.π2.1)|exact (IHt3 _ _ ht)]].
  - destruct (inversion_tApp (wfΣ := wfΣ) h) as [_ [_ [hf ha]]].
    split; [exact (IHt3 _ _ hf)|exact (IHt4 _ _ ha)].
  - destruct (inversion_tInd (wfΣ := wfΣ) h) as [mdecl [idecl [_ [_ [_ hi]]]]].
    apply map_allP. eapply All_impl; [exact (All_mix X (ctx_inst_args_typed (Σ := Σ) hi))|].
    intros x [f [A hA]]. exact (f _ _ hA).
  - destruct (inversion_tConstruct (wfΣ := wfΣ) h) as [mdecl [idecl [cdecl [_ [_ [_ hi]]]]]].
    apply map_allP. eapply All_impl; [exact (All_mix X (ctx_inst_args_typed (Σ := Σ) hi))|].
    intros x [f [A hA]]. exact (f _ _ hA).
  - destruct (inversion_tCase (wfΣ := wfΣ) h) as [md [id [indices [ps [hd [hp [hc [hs [hb _]]]]]]]]].
    destruct hs as [_ wf_pred _ _ _ _ _ ind_inst _ _ indices_eq _].
    destruct hb as [wf_brs brs_ty].
    destruct X as [Xpar [Xind [_ Xret]]].
    pose proof (ctx_inst_args_typed (Σ := Σ) ind_inst) as a. apply All_app in a as [apar aind].
    rewrite <- indices_eq in aind.
    split; [exists md, id; split; [exact hd|split; assumption]|].
    split; [apply map_allP; eapply All_impl; [exact (All_mix Xpar apar)|]; intros x [f [A hA]]; exact (f _ _ hA)|].
    split; [apply map_allP; eapply All_impl; [exact (All_mix Xind aind)|]; intros x [f [A hA]]; exact (f _ _ hA)|].
    split; [exact (Xret _ _ hp)|]. split; [exact (IHt _ _ hc)|].
    apply map_allP.
    assert (ab : All (fun br => ∑ Γ' T', typing Σ Γ' br.(bbody) T') l).
    { apply (All2i_All_r brs_ty). intros i cd br [_ [_ [hbody _]]]. do 2 eexists. exact hbody. }
    eapply All_impl; [exact (All_mix X0 ab)|]. intros br [[_ f] [Γ' [T' hbr]]]. exact (f _ _ hbr).
  - destruct (inversion_tProj (wfΣ := wfΣ) h) as [md [id [cd [pd [_ [_ [hc _]]]]]]].
    exact (IHt _ _ hc).
  - destruct (inversion_tFix (wfΣ := wfΣ) h) as [decl [_ [_ [_ [hty [hbody _]]]]]].
    apply map_allP. eapply All_impl; [exact (All_mix X (All_mix hty hbody))|].
    intros d [[f g] [ht hb]]. split; [exact (f _ _ ht.2.π2.1)|exact (g _ _ hb.1)].
  - destruct (inversion_tCoFix (wfΣ := wfΣ) h) as [decl [_ [_ [_ [hty [hbody _]]]]]].
    apply map_allP. eapply All_impl; [exact (All_mix X (All_mix hty hbody))|].
    intros d [[f g] [ht hb]]. split; [exact (f _ _ ht.2.π2.1)|exact (g _ _ hb.1)].
  - exact (typing_not_prim h).
Qed.

End ReadyTyped.

(** ** 4. The reduction of the mixed substitution *)

Lemma firstn_skipn_mid {A} (pre post : list A) x :
  (firstn #|pre| (pre ++ x :: post) = pre) * (skipn (S #|pre|) (pre ++ x :: post) = post).
Proof. induction pre as [|y pre IH]; cbn; [split; reflexivity|]. destruct IH as [-> ->]. split; reflexivity. Qed.

Lemma nth_error_mid {A} (pre post : list A) x : nth_error (pre ++ x :: post) #|pre| = Some x.
Proof. induction pre; cbn; auto. Qed.

Lemma fix_context_shape (l l' : list (def sort term)) :
  map (fun d => (d.(dname), d.(dsort), d.(dtype))) l = map (fun d => (d.(dname), d.(dsort), d.(dtype))) l' ->
  fix_context l = fix_context l'.
Proof.
  intros h. unfold fix_context, mapi. f_equal.
  set (f := fun i (d : def sort term) => vass d.(dname) d.(dsort) (lift i 0 d.(dtype))).
  enough (H : forall n, mapi_rec f l n = mapi_rec f l' n) by exact (H 0).
  induction l as [|d l IH] in l', h |- *; destruct l' as [|d' l']; cbn in h |- *; try discriminate; intros n;
    [reflexivity|].
  injection h as e1 e2 e3 h. unfold f at 1 3. rewrite e1, e2, e3, (IH l' h). reflexivity.
Qed.

Lemma All_ready {P : term -> Type} {Q : term -> Type} {l} :
  All (fun t => P t -> Q t) l -> allP (map P l) -> All Q l.
Proof. induction 1; cbn; [constructor|]. intros [h1 h2]. constructor; auto. Qed.

Lemma All_ready2 {P : term -> Type} {Q : term -> Type} {l : list (def sort term)} :
  All (fun d => (P d.(dtype) -> Q d.(dtype)) × (P d.(dbody) -> Q d.(dbody))) l ->
  allP (map (fun d => P d.(dtype) × P d.(dbody)) l) -> All (fun d => Q d.(dtype) × Q d.(dbody)) l.
Proof. induction 1 as [|d l [h1 h2] _ IH]; cbn; [constructor|]. intros [[a b] c]. constructor; auto. Qed.

Lemma All2_map_diag {A B} (f g : A -> B) (P : B -> B -> Type) l :
  All (fun x => P (f x) (g x)) l -> All2 P (map f l) (map g l).
Proof. induction 1; cbn; constructor; auto. Qed.

Section Mfix.
Context (Σ : global_env_ext) (Γ0 : context) (C : list (def sort term) -> term).
Hypothesis hty : forall l l',
  OnOne2 (fun d d' => red1a Σ Γ0 d.(dtype) d'.(dtype) ×
    ((d.(dname), d.(dsort), d.(dbody), d.(rarg)) = (d'.(dname), d'.(dsort), d'.(dbody), d'.(rarg)))) l l' ->
  red1a Σ Γ0 (C l) (C l').
Hypothesis hbody : forall l l',
  OnOne2 (fun d d' => red1a Σ (Γ0 ,,, fix_context l) d.(dbody) d'.(dbody) ×
    ((d.(dname), d.(dsort), d.(dtype), d.(rarg)) = (d'.(dname), d'.(dsort), d'.(dtype), d'.(rarg)))) l l' ->
  red1a Σ Γ0 (C l) (C l').

(** A block: the bodies first (under the block's context, which the types
    determine), then the types. *)
Lemma reds_mfix (m : list (def sort term)) (ft ft' fb fb' : term -> term) :
  All (fun d => reds_a Σ Γ0 (ft d.(dtype)) (ft' d.(dtype))) m ->
  All (fun d => reds_a Σ (Γ0 ,,, fix_context (map (map_def ft fb) m)) (fb d.(dbody)) (fb' d.(dbody))) m ->
  reds_a Σ Γ0 (C (map (map_def ft fb) m)) (C (map (map_def ft' fb') m)).
Proof.
  intros aty abody. set (Mm := map (map_def ft fb) m).
  eapply reds_trans.
  - apply (reds_list0 Σ Γ0 C
      (fun _ d d' => ((d.(dname), d.(dsort), d.(dtype), d.(rarg)) = (d'.(dname), d'.(dsort), d'.(dtype), d'.(rarg))) ×
         reds_a Σ (Γ0 ,,, fix_context Mm) d.(dbody) d'.(dbody))
      (fun l => map (fun d => (d.(dname), d.(dsort), d.(dtype))) l = map (fun d => (d.(dname), d.(dsort), d.(dtype))) Mm)
      ) with (l' := map (map_def ft fb') m).
    + intros pre x y post hI [e r].
      destruct x as [xn xt xb xr xs], y as [yn yt yb yr ys]; cbn in e, r |- *.
      injection e as <- <- <- <-.
      split; [|rewrite <- hI, !map_app; reflexivity].
      eapply (reds_map Σ (fun z => C (pre ++ {| dname := xn; dtype := xt; dbody := z; rarg := xr; dsort := xs |} :: post)));
        [|exact r].
      intros a b s. apply hbody. apply OnOne2_app. constructor. cbn. split; [|reflexivity].
      rewrite (fix_context_shape _ Mm); [exact s|].
      rewrite <- hI, !map_app. reflexivity.
    + reflexivity.
    + apply All2i_of_nth; [unfold Mm; now rewrite !length_map|].
      intros i x y hx hy. unfold Mm in hx. rewrite nth_error_map in hx, hy.
      destruct (nth_error m i) as [d|] eqn:hd; cbn in hx, hy; [|discriminate].
      injection hx as <-. injection hy as <-. cbn. split; [reflexivity|].
      exact (All_nth_error _ _ _ _ _ abody hd).
  - apply (reds_list0 Σ Γ0 C
      (fun _ d d' => ((d.(dname), d.(dsort), d.(dbody), d.(rarg)) = (d'.(dname), d'.(dsort), d'.(dbody), d'.(rarg))) ×
         reds_a Σ Γ0 d.(dtype) d'.(dtype)) (fun _ => True)).
    + intros pre x y post _ [e r]. split; [|exact I].
      destruct x as [xn xt xb xr xs], y as [yn yt yb yr ys]; cbn in e, r |- *.
      injection e as <- <- <- <-.
      eapply (reds_map Σ (fun z => C (pre ++ {| dname := xn; dtype := z; dbody := xb; rarg := xr; dsort := xs |} :: post)));
        [|exact r].
      intros a b s. apply hty. apply OnOne2_app. constructor. cbn. split; [exact s|reflexivity].
    + exact I.
    + apply All2i_of_nth; [now rewrite !length_map|].
      intros i x y hx hy. rewrite nth_error_map in hx, hy.
      destruct (nth_error m i) as [d|] eqn:hd; cbn in hx, hy; [|discriminate].
      injection hx as <-. injection hy as <-. cbn. split; [reflexivity|].
      exact (All_nth_error _ _ _ _ _ aty hd).
Qed.
End Mfix.

Section MSubstReds.
Context (Σ : global_env_ext) (Γ : context) (ss ts : list term).

(** [ss →*a ts] pointwise, at every weakening of [Γ] (WP-M-a's
    [red1a_lift] gives it from the plain [All2 (reds_a Σ Γ) ss ts]). *)
Hypothesis hred : forall Δ, All2 (fun s t => reds_a Σ (Γ ,,, Δ) (lift0 #|Δ| s) (lift0 #|Δ| t)) ss ts.

Lemma reds_a_msubst_gen t : ra_ready Σ t -> forall Δ,
  reds_a Σ (Γ ,,, Δ) (msubst ss ts #|Δ| t) (subst ts #|Δ| t).
Proof.
  induction t using term_forall_list_ind; intros hr Δ; cbn [ra_ready] in hr; cbn [msubst subst].
  all: try solve [apply rs_refl|destruct hr].
  - (* tRel *)
    destruct (Nat.leb #|Δ| n); [|apply rs_refl].
    pose proof (hred Δ) as a. destruct (nth_error ss (n - #|Δ|)) as [s|] eqn:e1.
    + destruct (All2_nth_error_Some _ _ a e1) as [t' [-> r]]. exact r.
    + rewrite (All2_nth_error_None _ a e1), (All2_length a). apply rs_refl.
  - (* tProd *)
    destruct hr as [hA hB]. eapply reds_trans.
    + eapply (reds_map Σ (Γ' := Γ ,,, Δ ,, vass n sA (msubst ss ts #|Δ| t1)) (fun z => tProd n sA sB _ z)).
      * intros x y s. now apply EngineSpec.ra_prod_r.
      * exact (IHt2 hB (Δ ,, vass n sA (msubst ss ts #|Δ| t1))).
    + eapply (reds_map Σ (fun z => tProd n sA sB z _)); [|exact (IHt1 hA Δ)].
      intros x y s. now apply EngineSpec.ra_prod_l.
  - (* tLambda *)
    destruct hr as [hA ht]. eapply reds_trans.
    + eapply (reds_map Σ (Γ' := Γ ,,, Δ ,, vass n sA (msubst ss ts #|Δ| t1)) (fun z => tLambda n sA sB _ _ z)).
      * intros x y s. now apply EngineSpec.ra_lam_r.
      * exact (IHt3 ht (Δ ,, vass n sA (msubst ss ts #|Δ| t1))).
    + eapply (reds_map Σ (fun z => tLambda n sA sB z _ _)); [|exact (IHt1 hA Δ)].
      intros x y s. now apply EngineSpec.ra_lam_l.
  - (* tLetIn *)
    destruct hr as [hb [hB ht]]. eapply reds_trans; [|eapply reds_trans].
    + eapply (reds_map Σ (Γ' := Γ ,,, Δ ,, vdef n sB (msubst ss ts #|Δ| t1) (msubst ss ts #|Δ| t2))
        (fun z => tLetIn n sB _ _ z _)).
      * intros x y s. now apply EngineSpec.ra_let_b.
      * exact (IHt3 ht (Δ ,, vdef n sB (msubst ss ts #|Δ| t1) (msubst ss ts #|Δ| t2))).
    + eapply (reds_map Σ (fun z => tLetIn n sB z _ _ _)); [|exact (IHt1 hb Δ)].
      intros x y s. now apply EngineSpec.ra_let_d.
    + eapply (reds_map Σ (fun z => tLetIn n sB _ z _ _)); [|exact (IHt2 hB Δ)].
      intros x y s. now apply EngineSpec.ra_let_ty.
  - (* tApp *)
    destruct hr as [hf ha]. eapply reds_trans.
    + eapply (reds_map Σ (fun z => tApp n sA sB _ _ z _)); [|exact (IHt3 hf Δ)].
      intros x y s. now apply EngineSpec.ra_app_l.
    + eapply (reds_map Σ (fun z => tApp n sA sB _ _ _ z)); [|exact (IHt4 ha Δ)].
      intros x y s. now apply EngineSpec.ra_app_r.
  - (* tInd *)
    apply (reds_onone2_list Σ (Γ ,,, Δ) (tInd i u)); [intros; now apply EngineSpec.ra_ind_arg|].
    apply All2_map_diag. eapply All_impl; [exact (All_ready X hr)|]. intros x h. exact (h Δ).
  - (* tConstruct *)
    apply (reds_onone2_list Σ (Γ ,,, Δ) (tConstruct i n u)); [intros; now apply EngineSpec.ra_construct_arg|].
    apply All2_map_diag. eapply All_impl; [exact (All_ready X hr)|]. intros x h. exact (h Δ).
  - (* tCase *)
    destruct hr as [[mdecl [idecl [hd [hwp hwb]]]] [hpar [hind [hret [hc hbrs]]]]].
    destruct X as [Xpar [Xind [_ Xret]]].
    set (k := #|Δ|).
    set (pm := map_predicate_k id (msubst ss ts) k p).
    set (cm := msubst ss ts k t). set (bm := map_branches_k (msubst ss ts) id k l).
    set (rt := subst ts (#|pcontext p| + k) (preturn p)).
    set (p1 := set_preturn pm rt).
    set (bt := map_branches_k (subst ts) id k l).
    assert (hwp1 : forall q, pparams q = map (msubst ss ts k) (pparams p) -> pcontext q = pcontext p ->
      wf_predicate mdecl idecl q).
    { intros q e1 e2. destruct hwp as [h1 h2]. split; [rewrite e1, length_map; exact h1|rewrite e2; exact h2]. }
    (* 1. the return clause, under the predicate context of the
       substituted parameters *)
    assert (r1 : reds_a Σ (Γ ,,, Δ) (tCase ind pm cm bm) (tCase ind p1 cm bm)).
    { assert (hlen : #|case_predicate_context ind.(ci_ind) mdecl idecl pm| = #|pcontext p|).
      { exact (case_predicate_context_length (ci := ind) (hwp1 pm eq_refl eq_refl)). }
      pose proof (Xret hret (Δ ,,, case_predicate_context ind.(ci_ind) mdecl idecl pm)) as ih.
      rewrite app_context_length, hlen, app_context_assoc in ih.
      eapply (reds_map Σ (Γ' := Γ ,,, Δ ,,, case_predicate_context ind.(ci_ind) mdecl idecl pm)
        (fun z => tCase ind (set_preturn pm z) cm bm)) in ih; [exact ih|].
      intros x y s. exact (EngineSpec.ra_case_ret Σ (Γ ,,, Δ) ind mdecl idecl (set_preturn pm x) y cm bm hd s). }
    (* 2. the branches, under their contexts *)
    assert (r2 : reds_a Σ (Γ ,,, Δ) (tCase ind p1 cm bm) (tCase ind p1 cm bt)).
    { apply (reds_list0 Σ (Γ ,,, Δ) (fun l => tCase ind p1 cm l)
        (fun i br br' => (bcontext br = bcontext br') × ∑ cdecl,
           (nth_error idecl.(ind_ctors) i = Some cdecl) ×
           reds_a Σ (Γ ,,, Δ ,,, case_branch_context ind.(ci_ind) mdecl p1 (forget_types br.(bcontext)) cdecl)
             br.(bbody) br'.(bbody)) (fun _ => True)).
      - intros pre x y post _ [ectx [cdecl [hnth r]]]. split; [|exact I].
        destruct x as [xc xb], y as [yc yb]; cbn in ectx, r |- *; subst yc.
        eapply (reds_map Σ (fun z => tCase ind p1 cm (pre ++ {| bcontext := xc; bbody := z |} :: post))); [|exact r].
        intros a b s.
        pose proof (EngineSpec.ra_case_br Σ (Γ ,,, Δ) ind mdecl idecl p1 cm
          (pre ++ {| bcontext := xc; bbody := a |} :: post) #|pre| {| bcontext := xc; bbody := a |} cdecl b hd
          (nth_error_mid _ _ _) hnth s) as h.
        destruct (firstn_skipn_mid pre post {| bcontext := xc; bbody := a |}) as [e1 e2].
        rewrite e1, e2 in h. exact h.
      - exact I.
      - apply All2i_of_nth; [unfold bm, bt; now rewrite !length_map|].
        intros i x y hx hy. unfold bm, bt in hx, hy. rewrite nth_error_map in hx, hy.
        destruct (nth_error l i) as [br|] eqn:hbr; cbn in hx, hy; [|discriminate].
        injection hx as <-. injection hy as <-. cbn.
        split; [reflexivity|].
        destruct (nth_error (ind_ctors idecl) i) as [cdecl|] eqn:hcd.
        2:{ exfalso. apply nth_error_None in hcd. apply nth_error_Some_length in hbr.
            pose proof (Forall2_length hwb). lia. }
        assert (hwbr : wf_branch cdecl br) by exact (Forall2_nth_error _ _ _ hwb hcd hbr).
        exists cdecl. split; [first [exact hcd|reflexivity]|].
        pose proof (hlen := case_branch_context_length (ind := ind.(ci_ind)) (mdecl := mdecl) (p := p1) hwbr).
        pose proof (All_nth_error _ _ _ _ _ X0 hbr) as [_ ih].
        assert (hb : ra_ready Σ (bbody br)).
        { apply allP_map in hbrs. exact (All_nth_error _ _ _ _ _ hbrs hbr). }
        specialize (ih hb (Δ ,,, case_branch_context ind.(ci_ind) mdecl p1 (forget_types br.(bcontext)) cdecl)).
        rewrite app_context_length, hlen, app_context_assoc in ih. exact ih. }
    (* 3. the parameters, 4. the indices, 5. the scrutinee *)
    eapply reds_trans; [exact r1|]. eapply reds_trans; [exact r2|].
    eapply reds_trans; [|eapply reds_trans].
    + apply (reds_onone2_list Σ (Γ ,,, Δ) (fun l => tCase ind (set_pparams p1 l) cm bt)) with
        (l := pparams p1) (l' := map (subst ts k) (pparams p)).
      * intros l0 l0' o. exact (EngineSpec.ra_case_par Σ (Γ ,,, Δ) ind (set_pparams p1 l0) l0' cm bt o).
      * apply All2_map_diag. eapply All_impl; [exact (All_ready Xpar hpar)|]. intros x h. exact (h Δ).
    + apply (reds_onone2_list Σ (Γ ,,, Δ) (fun l0 => tCase ind
          {| pparams := map (subst ts k) (pparams p); pindices := l0; psort := psort p;
             puinst := puinst p; pcontext := pcontext p; preturn := rt |} cm bt)) with
        (l := map (msubst ss ts k) (pindices p)) (l' := map (subst ts k) (pindices p)).
      * intros l0 l0' o. exact (EngineSpec.ra_case_ind Σ (Γ ,,, Δ) ind
          {| pparams := map (subst ts k) (pparams p); pindices := l0; psort := psort p;
             puinst := puinst p; pcontext := pcontext p; preturn := rt |} l0' cm bt o).
      * apply All2_map_diag. eapply All_impl; [exact (All_ready Xind hind)|]. intros x h. exact (h Δ).
    + eapply (reds_map Σ (fun z => tCase ind _ z bt)); [|exact (IHt hc Δ)].
      intros x y s. now apply EngineSpec.ra_case_scr.
  - (* tProj *)
    eapply (reds_map Σ (fun z => tProj s u _ sp z)); [|exact (IHt hr Δ)].
    intros x y r. now apply EngineSpec.ra_proj_c.
  - (* tFix *)
    pose proof (hm := @All_ready2 (ra_ready Σ)
      (fun t => forall Δ, reds_a Σ (Γ ,,, Δ) (msubst ss ts #|Δ| t) (subst ts #|Δ| t)) m X hr).
    apply (reds_mfix Σ (Γ ,,, Δ) (fun l => tFix l n));
      [intros; now apply EngineSpec.ra_fix_ty|intros; now apply EngineSpec.ra_fix_body| |].
    + eapply All_impl; [exact hm|]. intros d [h1 _]. exact (h1 Δ).
    + eapply All_impl; [exact hm|]. intros d [_ h2].
      specialize (h2 (Δ ,,, fix_context (map (map_def (msubst ss ts #|Δ|) (msubst ss ts (#|m| + #|Δ|))) m))).
      rewrite app_context_length, fix_context_length, length_map, app_context_assoc in h2. exact h2.
  - (* tCoFix *)
    pose proof (hm := @All_ready2 (ra_ready Σ)
      (fun t => forall Δ, reds_a Σ (Γ ,,, Δ) (msubst ss ts #|Δ| t) (subst ts #|Δ| t)) m X hr).
    apply (reds_mfix Σ (Γ ,,, Δ) (fun l => tCoFix l n));
      [intros; now apply EngineSpec.ra_cofix_ty|intros; now apply EngineSpec.ra_cofix_body| |].
    + eapply All_impl; [exact hm|]. intros d [h1 _]. exact (h1 Δ).
    + eapply All_impl; [exact hm|]. intros d [_ h2].
      specialize (h2 (Δ ,,, fix_context (map (map_def (msubst ss ts #|Δ|) (msubst ss ts (#|m| + #|Δ|))) m))).
      rewrite app_context_length, fix_context_length, length_map, app_context_assoc in h2. exact h2.
Qed.
End MSubstReds.

(** The closed statements.  [red1a_weakening] is V3's form of WP-M-a:
    weakening at an ARBITRARY [Δ] (the binder contexts the induction goes
    under contain lets — [tLetIn] bodies, case contexts), for a TYPED source
    (premise-free weakening is false: [lift] does not touch a branch's
    [bcontext], V3's counterexample).  Run 3: it is no longer a hypothesis;
    [red1a_weakening_holds] discharges it by V3's
    [Red1aRename.red1a_lift0] ([red1a_weaken] at [Γ' = []]). *)
Definition red1a_weakening {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ Δ t u T, typing Σ Γ t T -> red1a Σ Γ t u -> red1a Σ (Γ ,,, Δ) (lift0 #|Δ| t) (lift0 #|Δ| u).

Lemma red1a_weakening_holds {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) : red1a_weakening Σ.
Proof. intros Γ Δ t u T ht r. exact (Red1aRename.red1a_lift0 wfΣ ht r). Qed.

Section Closed.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).

Lemma reds_a_weaken Γ Δ t u T :
  typing Σ Γ t T -> reds_a Σ Γ t u -> reds_a Σ (Γ ,,, Δ) (lift0 #|Δ| t) (lift0 #|Δ| u).
Proof.
  intros h r. induction r as [t|t u w r _ IH] in T, h |- *; [exact (rs_refl _)|].
  pose proof (hu := (PCUICAnnotatedCumulTyping.cumul_typing wfΣ _ _ _ _ _
    (OriginTyped.red1a_cumul wfΣ hInj Γ t u T h r)).2).
  exact (rs_step _ _ _ (red1a_weakening_holds wfΣ Γ Δ t u T h r) (IH T hu)).
Qed.

(** The substituted terms are typed (the witnesses of held values are). *)
Theorem reds_a_msubst Γ ss ts t :
  All (fun s => ∑ A, typing Σ Γ s A) ss -> All2 (reds_a Σ Γ) ss ts -> ra_ready Σ t ->
  reds_a Σ Γ (msubst ss ts 0 t) (subst0 ts t).
Proof.
  intros hs a hr. apply (reds_a_msubst_gen Σ Γ ss ts) with (Δ := []); [|exact hr].
  intros Δ. clear hr. induction a as [|x y ss ts r a IH]; [constructor|].
  depelim hs. destruct s as [A hx]. constructor; [exact (reds_a_weaken Γ Δ x y A hx r)|exact (IH hs)].
Qed.

(** The same, for a term typed in any context (the consumer's [t] is typed
    under the environment's telescope, [typing Σ (Γ ,,, Ξ) t T]). *)
Theorem reds_a_msubst_typed Γ Γ' ss ts t T :
  All (fun s => ∑ A, typing Σ Γ s A) ss -> All2 (reds_a Σ Γ) ss ts -> typing Σ Γ' t T ->
  reds_a Σ Γ (msubst ss ts 0 t) (subst0 ts t).
Proof. intros hs a h. exact (reds_a_msubst Γ ss ts t hs a (typing_ra_ready wfΣ _ _ _ h)). Qed.

(** The [k = 1] instance, as V4's codomain case calls [closure_subst_holds]
    ([Δ = [vass na sa A]], [ts = [a]], the codomain [B] at [B {0 := a}]). *)
Corollary reds_a_msubst1 Γ na sa A B sB r R a :
  typing Σ Γ r R -> reds_a Σ Γ r a -> typing Σ (Γ ,, vass na sa A) B (tSort sB) ->
  reds_a Σ Γ (msubst [r] [a] 0 B) (B {0 := a}).
Proof.
  intros hr ra h.
  exact (reds_a_msubst_typed Γ _ [r] [a] B _ (All_cons (R; hr) All_nil) (All2_cons ra All2_nil) h).
Qed.

End Closed.

(** ** 5. Why a uniform substitution does not REDUCE to the held term

    [red1a] never changes the codomain annotation of a λ (the λ is not a
    redex, and no congruence reaches the annotation), so a uniform
    [subst0 ss u] whose λ codomain mentions a substituted variable cannot
    reduce to [subst0 ts u] unless the two codomains coincide.  So a
    [holds]-witness of [subst0 ts u] itself would have to be [msubst]
    (§1–4), whose typing (WP-M-b (iii)) is blocked by the guard axioms.
    Spec v6.6 therefore states [inject_holds] in ORIGIN form: the value
    holds [subst0 rs u] (its own witness, by reflexivity), which is only
    CONVERTIBLE to [subst0 ts u]; §6 proves that conversion. *)

Lemma mkApps_tLambda_inv f args na sA sB A B b :
  mkApps f args = tLambda na sA sB A B b -> args = [] × f = tLambda na sA sB A B b.
Proof.
  induction args as [|a args IH] in f |- *; cbn; [intros ->; split; reflexivity|].
  intros e. destruct (IH _ e) as [_ e2]. unfold mkApp in e2. destruct a; discriminate.
Qed.

Lemma red1a_lambda_codomain {Σ Γ na sA sB A B b u} :
  red1a Σ Γ (tLambda na sA sB A B b) u -> ∑ A' b', u = tLambda na sA sB A' B b'.
Proof.
  intros r. remember (tLambda na sA sB A B b) as x eqn:ex.
  destruct r; try discriminate; try (injection ex; intros; subst; do 2 eexists; reflexivity).
  apply mkApps_tLambda_inv in ex as [-> ex]. discriminate.
Qed.

Lemma reds_a_lambda_codomain {Σ Γ na sA sB A B b u} :
  reds_a Σ Γ (tLambda na sA sB A B b) u -> ∑ A' b', u = tLambda na sA sB A' B b'.
Proof.
  intros r. remember (tLambda na sA sB A B b) as x eqn:ex.
  induction r as [t|t u w r _ IH] in A, b, ex |- *; subst.
  - do 2 eexists; reflexivity.
  - destruct (red1a_lambda_codomain r) as [A' [b' ->]]. exact (IH _ _ eq_refl).
Qed.

(** The concrete failing case: [Ξ = [x : s]], [u = λ (y : x). y] (codomain
    annotation [x], i.e. [tRel 1] under the binder).  Then [subst0 [r] u]
    reduces to [subst0 [t] u] only if [lift0 1 r = lift0 1 t]. *)
Lemma uniform_subst_not_witness Σ Γ na s s' r t :
  reds_a Σ Γ (subst0 [r] (tLambda na s s' (tRel 0) (tRel 1) (tRel 0)))
             (subst0 [t] (tLambda na s s' (tRel 0) (tRel 1) (tRel 0))) ->
  lift0 1 r = lift0 1 t.
Proof.
  cbn. intros h. destruct (reds_a_lambda_codomain h) as [A' [b' e]].
  injection e. intros _ e1 _. first [exact e1|exact (eq_sym e1)].
Qed.

(** ** 6. The third way: the uniform witness [subst0 rs t] (spec v6.6)

    The consumer is the instance of [inject_holds] (and of
    [closure_subst_holds], at [Ξ := Δ], [ts := List.rev ts]).  The
    environment's held values give witnesses [rs]: at an assumption of
    [Ξ] a typed [r] CONVERTIBLE to [t] (V3 run 5: [holds] carries its
    reduction in an existential context [Γr] (M-c), so at [Γ] the
    consumer reads [typing r B × cumulSpec0 r t B], [rep_c_conv]; the
    proofs below only ever used the conversion [reds_cumul] gave); at a let of [Ξ]
    with body [b] the value is [inject]'s thunk of [b] over the values
    below it ([ValueSpec.env_lets]; kernel: `esubst_of_context`), so its
    witness is exactly [subst0 rs' b] with [rs'] the witnesses below.
    [held_subst] is that relation constructor by constructor (mirroring
    [subslet]); [held_at] is the same thing position by position, in the
    [nth_error]/[skipn] form of [env_lets], and [held_subst_of_nth] turns
    one into the other.

    [held_subst_typing]: [subst0 rs t] is typed at [subst0 ts T] and
    convertible to [subst0 ts t] there — [typing_subst_congr_list] on the
    [conv_subslet Γ ts rs Ξ] of [held_conv_subslet].  At an assumption,
    [r]'s own type [B] is moved to [subst0 ts T] along the uniqueness path
    of the reduct [t] ([typing_unique_path]; [reds_cumul] types [t] at
    [B]), then to [subst0 rs T] by [type_Cumul] on the congruence of [T].
    At a let, both entries are substitution instances of [b] and the
    congruence of [b] relates them.  [held_subst_typing_at] is the same at
    any type [C] of [subst0 ts t] ([conversion_retype]), the form
    [closure_subst_holds] asks for.  [held_subslet]: [rs] is a typed
    [subslet] of [Ξ] with [conv_subslet Γ ts rs Ξ].  [held_at_typing]
    packs all of it in [inject_holds]' premise shape (v6.6.1: [env_holds]
    at assumptions, [env_lets] at lets). *)

Section ThirdWay.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).

Inductive held_subst (Γ : context) : list term -> list term -> context -> Type :=
| held_nil : held_subst Γ [] [] []
| held_ass Δ rs ts na s T r t B :
    held_subst Γ rs ts Δ -> typing Σ Γ r B -> cumulSpec0 typing Σ Γ Conv r t B ->
    held_subst Γ (r :: rs) (t :: ts) (Δ ,, vass na s T)
| held_def Δ rs ts na s b T :
    held_subst Γ rs ts Δ ->
    held_subst Γ (subst0 rs b :: rs) (subst0 ts b :: ts) (Δ ,, vdef na s b T).

Definition held_at (Γ : context) (rs ts : list term) (Ξ : context) : Type :=
  forall i r t decl, nth_error rs i = Some r -> nth_error ts i = Some t -> nth_error Ξ i = Some decl ->
    match decl_body decl return Type with
    | None => ∑ B, typing Σ Γ r B × cumulSpec0 typing Σ Γ Conv r t B
    | Some b => (r = subst0 (skipn (S i) rs) b : Type)
    end.

Lemma held_subst_of_nth {Γ rs ts Ξ} :
  #|rs| = #|ts| -> subslet Σ Γ ts Ξ -> held_at Γ rs ts Ξ -> held_subst Γ rs ts Ξ.
Proof.
  intros hl hs. rewrite (subslet_length hs) in hl. induction hs as [|Δ ts na s t T hs IH ht|Δ ts na s b T hs IH hb] in rs, hl |- *; intros hn.
  - destruct rs; [constructor|discriminate].
  - destruct rs as [|r rs]; [discriminate|]. cbn in hl.
    destruct (hn 0 r t (vass na s T) eq_refl eq_refl eq_refl) as [B [hr rt]].
    refine (held_ass Γ Δ rs ts na s T r t B (IH rs (eq_add_S _ _ hl) _) hr rt).
    intros i. exact (hn (S i)).
  - destruct rs as [|r rs]; [discriminate|]. cbn in hl.
    pose proof (e := hn 0 r (subst0 ts b) (vdef na s b T) eq_refl eq_refl eq_refl). cbn in e. subst r.
    refine (held_def Γ Δ rs ts na s b T (IH rs (eq_add_S _ _ hl) _)).
    intros i. exact (hn (S i)).
Qed.

Lemma held_conv_subslet {Γ rs ts Ξ} :
  wf_local Σ (Γ ,,, Ξ) -> held_subst Γ rs ts Ξ -> subslet Σ Γ ts Ξ -> conv_subslet (Σ := Σ) Γ ts rs Ξ.
Proof.
  intros wfx h. induction h as [|Δ rs ts na s T r t B h IH hr rt|Δ rs ts na s b T h IH]; intros hs.
  - constructor.
  - depelim hs. depelim wfx.
    destruct l as [_ [s' [hT [es _]]]]. cbn in hT, es.
    pose proof (cs := IH wfx hs).
    pose proof (wfΓ := wf_local_app_l _ _ _ wfx).
    pose proof (hTrs := substitution (Δ := []) (conv_subslet_right cs) hT). cbn in hTrs.
    pose proof (cT := typing_subst_congr_list (wfΣ := wfΣ) wfΓ cs hT). cbn in cT.
    pose proof (crt := rt). pose proof (ht := (PCUICAnnotatedCumulTyping.cumul_typing wfΣ _ _ _ _ _ crt).2).
    pose proof (path := typing_unique_path wfΣ Γ t B (subst0 ts T) ht t1).
    pose proof (hr' := typing_along_cumul_path Γ r _ _ path hr).
    pose proof (crt' := conversion_along_cumul_path Γ Conv r t _ _ path crt).
    pose proof (hr'' := type_Cumul Σ Γ r (subst0 ts T) (subst0 rs T) s' hr' hTrs cT).
    exact (conv_subslet_ass Γ Δ ts rs na s T t r cs t1 hr''
      (cumul_Sym typing Σ Γ Conv r t _ crt')).
  - depelim hs. depelim wfx.
    pose proof (hb := l.1). cbn in hb.
    pose proof (cs := IH wfx hs).
    pose proof (wfΓ := wf_local_app_l _ _ _ wfx).
    pose proof (hbrs := substitution (Δ := []) (conv_subslet_right cs) hb). cbn in hbrs.
    pose proof (cb := typing_subst_congr_list (wfΣ := wfΣ) wfΓ cs hb).
    exact (conv_subslet_def Γ Δ ts rs na s T b cs t0 hbrs cb).
Qed.

(** [rs] is itself a typed instance of [Ξ], related to [ts]. *)
Corollary held_subslet {Γ rs ts Ξ} :
  wf_local Σ (Γ ,,, Ξ) -> held_subst Γ rs ts Ξ -> subslet Σ Γ ts Ξ ->
  subslet Σ Γ rs Ξ × conv_subslet (Σ := Σ) Γ ts rs Ξ.
Proof.
  intros wfx h hs. pose proof (cs := held_conv_subslet wfx h hs).
  split; [exact (conv_subslet_right cs)|exact cs].
Qed.

(** The consumer lemma, at the telescope's type ([inject_holds]). *)
Theorem held_subst_typing {Γ Ξ rs ts t T} :
  held_subst Γ rs ts Ξ -> subslet Σ Γ ts Ξ -> typing Σ (Γ ,,, Ξ) t T ->
  typing Σ Γ (subst0 rs t) (subst0 ts T) ×
  cumulSpec0 typing Σ Γ Conv (subst0 ts t) (subst0 rs t) (subst0 ts T).
Proof.
  intros h hs ht.
  pose proof (wfx := typing_wf_local ht).
  pose proof (cs := held_conv_subslet wfx h hs).
  pose proof (c := typing_subst_congr_list (wfΣ := wfΣ) (wf_local_app_l _ _ _ wfx) cs ht).
  split; [exact (PCUICAnnotatedCumulTyping.cumul_typing wfΣ _ _ _ _ _ c).2|exact c].
Qed.

(** The same at any type of [subst0 ts t] ([closure_subst_holds]' [C]). *)
Corollary held_subst_typing_at {Γ Ξ rs ts t T C} :
  held_subst Γ rs ts Ξ -> subslet Σ Γ ts Ξ -> typing Σ (Γ ,,, Ξ) t T ->
  typing Σ Γ (subst0 ts t) C ->
  typing Σ Γ (subst0 rs t) C × cumulSpec0 typing Σ Γ Conv (subst0 ts t) (subst0 rs t) C.
Proof.
  intros h hs ht hC.
  destruct (held_subst_typing h hs ht) as [_ c].
  pose proof (c' := PCUICNormalSound.conversion_retype wfΣ c hC).
  split; [exact (PCUICAnnotatedCumulTyping.cumul_typing wfΣ _ _ _ _ _ c').2|exact c'].
Qed.

(** The same in [inject_holds]' premise shape (spec v6.6.1: [env_holds]
    gives [held_at]'s assumption clause through [rep_t], [env_lets] its
    let clause through the decode of [inject]'s thunk; [#|rs| = #|env| =
    #|ts|]). *)
Theorem held_at_typing {Γ Ξ rs ts t T} :
  #|rs| = #|ts| -> held_at Γ rs ts Ξ -> subslet Σ Γ ts Ξ -> typing Σ (Γ ,,, Ξ) t T ->
  subslet Σ Γ rs Ξ × conv_subslet (Σ := Σ) Γ ts rs Ξ ×
  typing Σ Γ (subst0 rs t) (subst0 ts T) ×
  cumulSpec0 typing Σ Γ Conv (subst0 ts t) (subst0 rs t) (subst0 ts T).
Proof.
  intros hl hn hs ht. pose proof (h := held_subst_of_nth hl hs hn).
  destruct (held_subslet (typing_wf_local ht) h hs) as [hrs cs].
  split; [exact hrs|]. split; [exact cs|]. exact (held_subst_typing h hs ht).
Qed.

End ThirdWay.
