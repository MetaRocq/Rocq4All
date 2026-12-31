(* Distributed under the terms of the MIT license. *)
(** Supporting lemmas for PremGuard correctness. *)
From Stdlib Require Import ssreflect ssrbool ssrfun Lia Morphisms.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICOnFreeVars
  PCUICLiftSubst PCUICUnivSubst PCUICAnnotationSkeleton PCUICAnnotationSkeletonLemmas PCUICTactics
  PCUICSigmaCalculus PCUICEquality PCUICWeakeningEnv PCUICNamelessDef PCUICRecursionSyntax.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.PCUIC.PremGuard Require Import PCUICFixPremGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICOnFreeVarsConv PCUICRenameConv.
From Equations.Prop Require Import DepElim.
From MetaRocq.PCUIC Require Import PCUICInstDef PCUICUnivSubstitutionConv PCUICClosed PCUICCases PCUICReflect PCUICUnivSubst.

(** * Preservation of the branch and binder checks *)
Module Descent.
Import PCUICEnvironment.

Lemma forallb_mapi_All2 {A B} (f : nat -> A -> bool) (g : nat -> B -> bool) xs ys :
  All2 (fun x y => forall k, f k x = g k y) xs ys ->
  forallb id (mapi f xs) = forallb id (mapi g ys).
Proof. unfold mapi. generalize 0 as k. intros k h; induction h in k |- *; cbn; now rw ?p ?IHh. Qed.

From MetaRocq.PCUIC Require Import PCUICAnnotatedTerm.
From MetaRocq.PCUIC.SyntacticPositivity Require Import PCUICSyntacticPositivityEliminators.

(** Anonymizing declarations preserves the recursive field selected by the
    generator, including the arguments in its terminal inductive application. *)
Lemma decompose_prod_decls_nl t s :
  decompose_prod_decls (nl t) s =
  let '(locals, head, result_sort) := decompose_prod_decls t s in
  (nlctx locals, nl head, result_sort).
Proof.
  induction t in s |- *; cbn [nl decompose_prod_decls]; try reflexivity; try apply IHt.
  - rw IHt2. destruct (decompose_prod_decls t2 sB) as [[locals head] rs].
    now unfold nlctx; rw map_app.
  - rw IHt3. destruct (decompose_prod_decls t3 s) as [[locals head] rs].
    now unfold nlctx; rw map_app.
Qed.

Lemma recursive_field_view_isSome_nl kn t s :
  isSome (recursive_field_view kn (nl t) s) =
  isSome (recursive_field_view kn t s).
Proof.
  unfold recursive_field_view. rw decompose_prod_decls_nl.
  destruct (decompose_prod_decls t s) as [[locals head] rs].
  destruct head; cbn; try reflexivity.
  now destruct (eqb kn (inductive_mind ind)).
Qed.

Lemma tag_selected_context_length selection spec ctx :
  #|tag_selected_context selection spec ctx| = #|ctx|.
Proof. induction ctx in selection |- *; cbn; [reflexivity|now rw IHctx]. Qed.

Lemma tag_context_length spec ctx : #|tag_context spec ctx| = #|ctx|.
Proof. apply length_map. Qed.

Lemma tag_branch_context_length Σ ci k spec ctx :
  #|tag_branch_context Σ ci k spec ctx| = #|ctx|.
Proof. apply tag_selected_context_length. Qed.

Lemma forallb_mapi_ext {A} (f g : nat -> A -> bool) xs :
  All (fun x => forall k, f k x = g k x) xs ->
  forallb id (mapi f xs) = forallb id (mapi g xs).
Proof.
  intros H. unfold mapi. generalize 0.
  induction H as [|x xs hx hxs IH]; intros k; cbn; [reflexivity|].
  now rw hx IH.
Qed.

Definition spec_leb (s1 s2 : subterm_spec) : bool :=
  match s1, s2 with
  | NotSubterm, _ => true
  | LargeSubterm, LargeSubterm => true
  | LargeSubterm, StrictSubterm => false
  | StrictSubterm, StrictSubterm => true
  | _, _ => false
  end.

Definition context_le (Δ Δ' : subterm_context) :=
  Forall2 (fun x y => is_true (spec_leb x.2 y.2)) Δ Δ'.

Lemma spec_leb_refl s : spec_leb s s.
Proof. destruct s; reflexivity. Qed.

Lemma strictly_smaller_mono s s' :
  spec_leb s s' -> is_spec_strictly_smaller s -> is_spec_strictly_smaller s'.
Proof. unfold spec_leb; destruct s, s'; cbn; auto. Qed.

Lemma context_le_refl Δ : context_le Δ Δ.
Proof. induction Δ as [|[d s] Δ IH]; constructor; [apply spec_leb_refl|exact IH]. Qed.

Lemma context_le_length Δ Δ' : context_le Δ Δ' -> #|Δ| = #|Δ'|.
Proof. induction 1; cbn; [reflexivity|now f_equal]. Qed.

Lemma context_le_app Δ1 Δ2 Γ1 Γ2 :
  context_le Δ1 Δ2 -> context_le Γ1 Γ2 -> context_le (Δ1 ++ Γ1) (Δ2 ++ Γ2).
Proof. apply Forall2_app. Qed.

Lemma tag_selected_context_mono sel s s' ctx :
  spec_leb s s' -> context_le (tag_selected_context sel s ctx) (tag_selected_context sel s' ctx).
Proof.
  intros hs. induction ctx in sel |- *; cbn; constructor.
  - destruct (hd false sel); cbn; auto.
  - apply IHctx.
Qed.

Lemma tag_selected_context_bottom sel s s' ctx :
  context_le (tag_selected_context [] s ctx) (tag_selected_context sel s' ctx).
Proof. induction ctx in sel |- *; cbn; constructor; [reflexivity|apply IHctx]. Qed.

Lemma andb_preserves (a b c d : bool) :
  (a -> c) -> (b -> d) -> a && b -> c && d.
Proof. move=> hc hd /andP [ha hb]. apply/andP; auto. Qed.

Lemma forallb_preserves {A} (P : A -> Type) (f g : A -> bool) xs :
  All P xs -> (forall x, P x -> f x -> g x) -> forallb f xs -> forallb g xs.
Proof.
  intros H hfg. induction H as [|x xs hx hxs IH]; cbn; [auto|].
  apply andb_preserves; auto.
Qed.

Lemma forallb_mapi_preserves {A} (P : A -> Type) (f g : nat -> A -> bool) xs :
  All P xs -> (forall x, P x -> forall k, f k x -> g k x) ->
  forallb id (mapi f xs) -> forallb id (mapi g xs).
Proof.
  intros H hfg. unfold mapi. generalize 0.
  induction H as [|x xs hx hxs IH]; intros k; cbn; [auto|].
  apply andb_preserves; auto.
Qed.

Section BranchEnvironment.
Context (Σ Σ' : global_env)
  (branches : forall ci k, recursive_branch_selection Σ ci k = [] \/
    recursive_branch_selection Σ ci k = recursive_branch_selection Σ' ci k).

Lemma tag_branch_context_mono ci k s s' ctx :
  spec_leb s s' -> context_le (tag_branch_context Σ ci k s ctx)
    (tag_branch_context Σ' ci k s' ctx).
Proof.
  intros hs. unfold tag_branch_context.
  destruct (branches ci k) as [empty|same].
  - rw empty. destruct (#|([] : list bool)| == #|ctx|);
      apply tag_selected_context_bottom.
  - rw same. apply tag_selected_context_mono. exact hs.
Qed.
End BranchEnvironment.

Lemma recursive_branch_selection_extends (Σ Σ' : global_env) :
  (forall kn decl, lookup_env Σ kn = Some decl ->
    lookup_env Σ' kn = Some decl) ->
  forall ci k, recursive_branch_selection Σ ci k = [] \/
    recursive_branch_selection Σ ci k = recursive_branch_selection Σ' ci k.
Proof.
  intros lookup ci k. unfold recursive_branch_selection.
  destruct (lookup_env Σ (inductive_mind (ci_ind ci))) as [[c|m]|] eqn:found;
    try solve [left; reflexivity].
  right. now rw (lookup _ _ found).
Qed.

Lemma recursive_branch_selection_arities m ci k :
  recursive_branch_selection_block (arities_decl m) ci k = [].
Proof.
  unfold recursive_branch_selection_block. cbn.
  destruct (ci_npar ci == ind_npars m); [|reflexivity].
  rw nth_error_map.
  destruct (nth_error (ind_bodies m) (inductive_ind (ci_ind ci))); cbn; [|reflexivity].
  destruct k; reflexivity.
Qed.

Lemma context_tags_length (Δ Δ' : subterm_context) :
  map snd Δ = map snd Δ' -> #|Δ| = #|Δ'|.
Proof. intros H. have h := f_equal (@length subterm_spec) H. now rw !length_map in h. Qed.

Lemma tag_context_tags ctx :
  map snd (tag_context NotSubterm ctx) = repeat NotSubterm #|ctx|.
Proof.
  induction ctx as [|[na [b|] A s] ctx IH]; cbn in *; now rw ?IH.
Qed.

Lemma tag_selected_context_tags sel spec ctx ctx' :
  #|ctx| = #|ctx'| ->
  map snd (tag_selected_context sel spec ctx) = map snd (tag_selected_context sel spec ctx').
Proof.
  induction ctx as [|d ctx IH] in sel, ctx' |- *; destruct ctx'; cbn;
    intros H; try discriminate; [reflexivity|].
  f_equal. apply IH. now injection H.
Qed.

Lemma tag_branch_context_tags Σ ci k spec ctx ctx' :
  #|ctx| = #|ctx'| ->
  map snd (tag_branch_context Σ ci k spec ctx) = map snd (tag_branch_context Σ ci k spec ctx').
Proof. intros H. unfold tag_branch_context. rw H. now apply tag_selected_context_tags. Qed.

Lemma is_fix_struct_context nfix ds (Δ Δ' : subterm_context) i :
  map snd Δ = map snd Δ' -> is_fix_struct nfix ds Δ i = is_fix_struct nfix ds Δ' i.
Proof. intros H. unfold is_fix_struct. now rw (context_tags_length _ _ H). Qed.

Lemma is_fix_struct_signature nfix ds ds' (Δ : subterm_context) i :
  map rarg ds = map rarg ds' -> is_fix_struct nfix ds Δ i = is_fix_struct nfix ds' Δ i.
Proof.
  intros H. unfold is_fix_struct.
  destruct ((#|Δ| <=? i) && (i <? #|Δ| + nfix)); [|reflexivity].
  have h := f_equal (fun xs => nth_error xs (nfix - 1 - (i - #|Δ|))) H.
  rw !nth_error_map in h.
  destruct (nth_error ds _) as [d|], (nth_error ds' _) as [d'|]; cbn in *; congruence.
Qed.

Lemma decompose_fix_body_instance nfix depth k Δ Δ' u t :
  map snd Δ = map snd Δ' ->
  option_map (fun '(ctx, body) => (map snd ctx, subst_instance u body))
    (decompose_fix_body nfix depth k Δ t) =
  option_map (fun '(ctx, body) => (map snd ctx, body))
    (decompose_fix_body nfix depth k Δ' (subst_instance u t)).
Proof.
  induction k in depth, Δ, Δ', t |- *; intros H; destruct t; cbn; try reflexivity;
    rw annotation_skeleton_subst_instance on_free_vars_subst_instance;
    destruct (on_free_vars _ _); cbn; try reflexivity.
  - now rw H.
  - apply IHk. cbn. now rw H.
Qed.

Lemma guard_erased_context_upto Γ Δ :
  eq_context_upto_names Γ Δ -> eq_context_upto_names (erased_context Γ) (erased_context Δ).
Proof.
  intros h. unfold erased_context. apply All2_map. eapply All2_impl; [exact h|].
  intros a b hab. destruct hab; cbn; constructor; assumption.
Qed.

Local Lemma resize_napp Σ cu cs t : forall n m t',
  eq_term_upto_univ_napp Σ cu cs n t t' -> eq_term_upto_univ_napp Σ cu cs m t t'.
Proof. induction t; intros n' m' t' h; inversion h; subst; constructor; eauto. Qed.

Lemma guard_skeleton_upto t :
  forall napp t',
  eq_term_upto_univ_napp empty_global_env eq eq napp t t' ->
  eq_term_upto_univ_napp empty_global_env eq eq napp
    (annotation_skeleton t) (annotation_skeleton t').
Proof.
  induction t using term_forall_list_ind; intros napp t' eqt; inversion eqt; subst; cbn;
    try solve [eauto]; (try constructor); eauto; try reflexivity.
  all: try (solve_all; eauto).
  - destruct X1 as [pars [indices [_ [univs [ctx ret]]]]].
    unfold eq_predicate; cbn. repeat split; eauto; try solve [destruct univs; assumption].
    + apply All2_map. eapply All2_All_mix_left in pars; [|exact a].
      eapply All2_impl; [exact pars|]. intros x y [ih h]. eapply ih; eauto.
    + apply All2_map. eapply All2_All_mix_left in indices; [|exact a0].
      eapply All2_impl; [exact indices|]. intros x y [ih h]. eapply ih; eauto.
    + apply guard_erased_context_upto. exact ctx.
  - unfold eq_branches. apply All2_map.
    eapply All2_All_mix_left in X3; [|exact X0].
    eapply All2_impl; [exact X3|]. intros x y [[_ ih] [ctx body]].
    split; [apply guard_erased_context_upto; exact ctx|eapply ih; eauto].
  - match goal with h : eq_mfixpoint _ _ _ _ |- _ => rename h into hm end.
    unfold eq_mfixpoint. apply All2_map.
    eapply All2_All_mix_left in hm; [|exact X].
    eapply All2_impl; [exact hm|]. intros x y [[ht hb] [et [eb [[arg] [[name] [sort]]]]]].
    cbn. repeat split; eauto.
  - match goal with h : eq_mfixpoint _ _ _ _ |- _ => rename h into hm end.
    unfold eq_mfixpoint. apply All2_map.
    eapply All2_All_mix_left in hm; [|exact X].
    eapply All2_impl; [exact hm|]. intros x y [[ht hb] [et [eb [[arg] [[name] [sort]]]]]].
    cbn. repeat split; eauto.
  - match goal with h : onPrims _ _ _ _ |- _ => inversion h; subst end.
    all: cbn in *; constructor; eauto.
    all: destruct X as [ht [hd hv]]; cbn; eauto.
    apply All2_map. eapply All2_All_mix_left in X3; [|exact hv].
    eapply All2_impl; [exact X3|]. intros x y [ih h]. eapply ih; eauto.
  - eapply resize_napp; eauto.
  - eapply resize_napp; eauto.
Qed.

Lemma guard_context_test_upto f k Γ Δ :
  eq_context_upto_names Γ Δ -> test_context_k f k Γ = test_context_k f k Δ.
Proof.
  intros h. induction h; cbn; [reflexivity|].
  rw IHh (All2_length h). destruct r; reflexivity.
Qed.

Lemma guard_on_free_vars_upto Σ cu cs t :
  forall P napp t', eq_term_upto_univ_napp Σ cu cs napp t t' ->
  on_free_vars P t = on_free_vars P t'.
Proof.
  induction t using term_forall_list_ind; intros P napp t' eqt;
    inversion eqt; subst; cbn; try reflexivity.
  all: try solve [repeat first [solve [eauto] | progress f_equal]].
  all: try solve [apply All2_forallb_eq;
    match goal with ih : All _ ?args, h : All2 _ ?args _ |- _ =>
      eapply All2_All_mix_left in h; [|exact ih]; eapply All2_impl; [exact h|] end;
    intros x y [ih h]; eapply ih; eauto].
  - destruct X as [hpars [hindices [_ hreturn]]].
    destruct X1 as [epars [eindices [_ [_ [ectx ereturn]]]]].
    have lenpars := All2_length epars. have lenctx := All2_length ectx.
    rw (IHt _ _ _ X2) (guard_context_test_upto _ _ _ _ ectx) lenpars lenctx
      (hreturn _ _ _ ereturn).
    have ep : forallb (on_free_vars P) (pparams p) = forallb (on_free_vars P) (pparams p').
    { apply All2_forallb_eq. eapply All2_All_mix_left in epars; [|exact hpars].
      eapply All2_impl; [exact epars|]. intros x y [ih h]. eapply ih; eauto. }
    have ei : forallb (on_free_vars P) (pindices p) = forallb (on_free_vars P) (pindices p').
    { apply All2_forallb_eq. eapply All2_All_mix_left in eindices; [|exact hindices].
      eapply All2_impl; [exact eindices|]. intros x y [ih h]. eapply ih; eauto. }
    rw ep ei. f_equal. f_equal. f_equal. f_equal. apply All2_forallb_eq.
    eapply All2_All_mix_left in X3; [|exact X0].
    eapply All2_impl; [exact X3|]. intros x y [[_ ih] [ctx body]].
    rw (guard_context_test_upto _ _ _ _ ctx) (All2_length ctx). f_equal. eapply ih; eauto.
  - f_equal.
    + apply All2_forallb_eq.
      match goal with h : All2 _ pars _ |- _ =>
        eapply All2_All_mix_left in h; [|exact X]; eapply All2_impl; [exact h|] end.
      intros x y [ih h]. eapply ih; eauto.
    + eapply IHt; eauto.
  - match goal with h : eq_mfixpoint _ _ _ _ |- _ => rename h into hm end.
    have len := All2_length hm. apply All2_forallb_eq.
    eapply All2_All_mix_left in hm; [|exact X].
    eapply All2_impl; [exact hm|]. intros x y [[ht hb] [et [eb _]]].
    unfold test_def. rw len. f_equal; [eapply ht|eapply hb]; eauto.
  - match goal with h : eq_mfixpoint _ _ _ _ |- _ => rename h into hm end.
    have len := All2_length hm. apply All2_forallb_eq.
    eapply All2_All_mix_left in hm; [|exact X].
    eapply All2_impl; [exact hm|]. intros x y [[ht hb] [et [eb _]]].
    unfold test_def. rw len. f_equal; [eapply ht|eapply hb]; eauto.
  - match goal with h : onPrims _ _ _ _ |- _ => inversion h; subst end.
    all: cbn in X |- *; try reflexivity.
    destruct X as [ht [hd hv]]. f_equal; [f_equal|].
    + apply All2_forallb_eq. eapply All2_All_mix_left in X3; [|exact hv].
      eapply All2_impl; [exact X3|]. intros x y [ih h]. eapply ih; eauto.
    + eapply hd; eauto.
    + eapply ht; eauto.
Qed.

Lemma guard_skeleton_free_vars_upto P t t' :
  upto_names t t' -> on_free_vars P (annotation_skeleton t) = on_free_vars P (annotation_skeleton t').
Proof.
  intros h. eapply guard_on_free_vars_upto. eapply guard_skeleton_upto. exact h.
Qed.

Lemma decompose_fix_body_upto nfix depth k Δ Δ' t t' ctx body :
  map snd Δ = map snd Δ' -> upto_names t t' ->
  decompose_fix_body nfix depth k Δ t = Some (ctx, body) ->
  ∑ ctx' body', decompose_fix_body nfix depth k Δ' t' = Some (ctx', body') ×
    (map snd ctx = map snd ctx') × upto_names body body'.
Proof.
  induction k in depth, Δ, Δ', t, t', ctx, body |- *;
    intros tags eqt; destruct t; cbn; try discriminate;
    inversion eqt; subst; cbn.
  all: rw -(guard_skeleton_free_vars_upto _ _ _ X);
    destruct (on_free_vars _ _); try discriminate.
  - intros h. injection h as <- <-.
    exists (Δ' ,, (vass na' sA' ty', LargeSubterm)), t'0.
    repeat split; auto. cbn. now rw tags.
  - intros h. eapply IHk; [|exact X1|exact h]. cbn. now rw tags.
Qed.

Definition guard_window_renaming k (f : nat -> nat) :=
  forall i, (i < k -> f i = i) /\ (k <= i -> k <= f i).

Lemma guard_window_shift k n f :
  guard_window_renaming k f -> guard_window_renaming (n + k) (shiftn n f).
Proof.
  intros H i. unfold shiftn. destruct (Nat.ltb_spec i n); split; intros; try lia.
  - destruct (H (i - n)) as [below above]. rw below; lia.
  - destruct (H (i - n)) as [below above]. specialize (above ltac:(lia)). lia.
Qed.

Lemma guard_window_initial k f : guard_window_renaming k (shiftn k f).
Proof.
  intros i. unfold shiftn. destruct (Nat.ltb_spec i k); split; intros; lia.
Qed.

Lemma is_fix_struct_rename nfix ds (Δ Δ' : subterm_context) f i :
  map snd Δ = map snd Δ' -> guard_window_renaming (#|Δ| + nfix) f ->
  is_fix_struct nfix ds Δ i = is_fix_struct nfix ds Δ' (f i).
Proof.
  intros tags H. have len := context_tags_length _ _ tags.
  destruct (Nat.ltb_spec i (#|Δ| + nfix)).
  - rw (proj1 (H i) ltac:(lia)). apply is_fix_struct_context. exact tags.
  - unfold is_fix_struct. rw -len.
    have hi : (i <? #|Δ| + nfix) = false by (apply Nat.ltb_ge; lia).
    have hfi : (f i <? #|Δ| + nfix) = false.
    { apply Nat.ltb_ge. now apply (proj2 (H i)). }
    now rw hi hfi !andb_false_r.
Qed.

Lemma guard_window_pred depth nfix f :
  guard_window_renaming (depth + nfix) f ->
  forall i, ((i <? depth) || (depth + nfix <=? i)) =
    ((f i <? depth) || (depth + nfix <=? f i)).
Proof.
  intros H i. destruct (Nat.ltb_spec i (depth + nfix)).
  - now rw (proj1 (H i) ltac:(lia)).
  - have hfi := proj2 (H i) ltac:(lia).
    assert (hi : (depth + nfix <=? i) = true) by (apply Nat.leb_le; lia).
    assert (hfi' : (depth + nfix <=? f i) = true) by (apply Nat.leb_le; lia).
    now rw hi hfi' !orb_true_r.
Qed.

Lemma decompose_fix_body_rename nfix depth k Δ Δ' f t :
  map snd Δ = map snd Δ' ->
  guard_window_renaming (depth + nfix) f ->
  option_map (fun '(ctx, body) => (map snd ctx, rename (shiftn (S k) f) body))
    (decompose_fix_body nfix depth k Δ t) =
  option_map (fun '(ctx, body) => (map snd ctx, body))
    (decompose_fix_body nfix depth k Δ' (rename f t)).
Proof.
  induction k in depth, Δ, Δ', f, t |- *; intros tags H; destruct t; cbn; try reflexivity;
    rw annotation_skeleton_rename on_free_vars_rename;
    rw -(on_free_vars_ext (fun i => (i <? depth) || (depth + nfix <=? i))
      ((fun i => (i <? depth) || (depth + nfix <=? i)) ∘ f) _
      (guard_window_pred _ _ _ H));
    destruct (on_free_vars _ _); cbn; try reflexivity.
  - now rw tags.
  - specialize (IHk (S depth) (Δ ,, (vass na sA t1, NotSubterm))
      (Δ' ,, (vass na sA (rename f t1), NotSubterm)) (shiftn 1 f) t3).
    specialize (IHk ltac:(cbn; now rw tags) (guard_window_shift _ 1 _ H)).
    rw -IHk. destruct (decompose_fix_body _ _ _ _ _) as [[ctx body]|]; cbn; [|reflexivity].
    f_equal. f_equal. apply rename_ext. intro i. rw shiftn_add.
    replace (S k + 1) with (S (S k)) by lia. reflexivity.
Qed.

Lemma decompose_fix_body_length nfix depth k Δ t ctx body :
  decompose_fix_body nfix depth k Δ t = Some (ctx, body) -> #|ctx| = S k + #|Δ|.
Proof.
  induction k in depth, Δ, t |- *; destruct t; cbn; try discriminate;
    destruct (on_free_vars _ _); try discriminate.
  - intros h. injection h as <- _. reflexivity.
  - intros h. apply IHk in h. cbn in h. lia.
Qed.

Definition guard_outside_window k nfix (f : nat -> nat) :=
  forall i, f i < k \/ k + nfix <= f i.

Lemma guard_outside_shift k nfix f n :
  guard_outside_window k nfix f -> guard_outside_window (n + k) nfix (shiftn n f).
Proof.
  intros H i. unfold shiftn. destruct (Nat.ltb_spec i n); [left; lia|].
  destruct (H (i - n)); [left|right]; lia.
Qed.

Lemma is_fix_struct_outside nfix ds (Δ : subterm_context) i :
  i < #|Δ| \/ #|Δ| + nfix <= i -> is_fix_struct nfix ds Δ i = None.
Proof.
  intros h. unfold is_fix_struct.
  assert (test : (#|Δ| <=? i) && (i <? #|Δ| + nfix) = false).
  { apply andb_false_iff. destruct h; [left; apply Nat.leb_gt|right; apply Nat.ltb_ge]; lia. }
  now rw test.
Qed.

Lemma guard_inst_up_add k l σ t :
  inst (up k (up l σ)) t = inst (up (k + l) σ) t.
Proof. apply inst_ext. apply up_up. Qed.

Lemma guard_skeleton_up σ k n :
  annotation_skeleton (up k σ n) = up k (fun n => annotation_skeleton (σ n)) n.
Proof. apply annotation_skeleton_up. reflexivity. Qed.

Lemma guard_inst_skeleton_up σ k t :
  inst (fun n => annotation_skeleton (up k σ n)) t =
  inst (up k (fun n => annotation_skeleton (σ n))) t.
Proof. apply inst_ext. intro n. apply guard_skeleton_up. Qed.

Lemma guard_erased_context_free k Γ :
  test_context_k (fun n => on_free_vars (closedP n xpredT)) k (erased_context Γ) = true.
Proof. induction Γ; cbn; [reflexivity|now rw IHΓ andb_true_r]. Qed.

Lemma guard_skeleton_free_all t : on_free_vars xpredT (annotation_skeleton t) = true.
Proof.
  induction t using term_forall_list_ind; cbn; autorewrite with map;
    rw ?shiftnP_xpredT ?guard_erased_context_free;
    try solve [rw ?IHt1 ?IHt2 ?IHt3 ?IHt4 ?IHt; reflexivity].
  all: try solve [eapply All_forallb; eapply All_impl; [eassumption|]; intros x h; exact h].
  - destruct X as [hp [hi [_ hr]]]. rw IHt hr. cbn.
    repeat (apply/andP; split); try reflexivity.
    + apply All_forallb. exact hp.
    + apply All_forallb. exact hi.
    + apply All_forallb. eapply All_impl; [exact X0|]. intros br [_ hb]; cbn.
      rw guard_erased_context_free shiftnP_xpredT hb. reflexivity.
  - apply All_forallb. eapply All_impl; [exact X|]. intros d [ht hb].
    unfold test_def, map_def_su; cbn. rw shiftnP_xpredT ht hb. reflexivity.
  - apply All_forallb. eapply All_impl; [exact X|]. intros d [ht hb].
    unfold test_def, map_def_su; cbn. rw shiftnP_xpredT ht hb. reflexivity.
  - destruct p as [tag []]; cbn in *; try reflexivity.
    destruct X as [ht [hd hv]]. rw ht hd !andb_true_r.
    apply All_forallb. exact hv.
Qed.

Lemma guard_on_free_vars_up (P Q : nat -> bool) n s:
  (forall i, Q i -> on_free_vars P (s i)) ->
  forall i,
  shiftnP n Q i ->
  on_free_vars (shiftnP n P) (up n s i).
Proof.
  intros H i.
  rw /up.
  destruct (Nat.leb_spec0 n i) as [Hi|Hi].
  + rw on_free_vars_rename.
    erewrite on_free_vars_ext.
    2: now eapply addnP_shiftnP.
    rw /shiftnP => /orP [].
    1: move => /Nat.ltb_spec0 ? ; lia.
    intros.
    now eapply H.
  + rw /= /shiftnP.
    now move: Hi => /Nat.nle_gt /Nat.ltb_spec0 ->.
Qed.

Lemma guard_on_free_vars_inst (P Q : nat -> bool) s t :
  (forall i, Q i -> on_free_vars P (s i)) ->
  on_free_vars Q t ->
  on_free_vars P t.[s].
Proof.
  intros Hs Ht.
  induction t in P, Q, s, Hs, Ht |- * using term_forall_list_ind ; cbn in |- *; intros ; try easy.

  10-11: rw /= /test_def in Ht |- *.

  all:
    cbn in Ht ;
    try rw Hs; try rw H0 ; try rw H1 ; try easy ;
    solve [solve_all; eauto using guard_on_free_vars_up].
Qed.

Lemma guard_parameter_inst depth nfix σ A :
  on_free_vars (fun i => (i <? depth) || (depth + nfix <=? i)) (annotation_skeleton A) ->
  on_free_vars (fun i => (i <? depth) || (depth + nfix <=? i))
    (annotation_skeleton (inst (up (depth + nfix) σ) A)).
Proof.
  rw annotation_skeleton_inst guard_inst_skeleton_up.
  apply guard_on_free_vars_inst. intros i hi. unfold up.
  destruct (Nat.leb_spec (depth + nfix) i).
  2: { cbn. apply/orP; left. now move: hi; rw orb_false_r. }
  rw on_free_vars_rename.
  eapply on_free_vars_impl; [|apply guard_skeleton_free_all].
  intros j _. apply/orP; right. apply Nat.leb_le. lia.
Qed.

Lemma decompose_fix_body_inst nfix depth k Δ Δ' σ t ctx body :
  map snd Δ = map snd Δ' ->
  decompose_fix_body nfix depth k Δ t = Some (ctx, body) ->
  ∑ ctx', decompose_fix_body nfix depth k Δ' (inst (up (depth + nfix) σ) t) =
    Some (ctx', inst (up (S k + depth + nfix) σ) body) × (map snd ctx = map snd ctx').
Proof.
  induction k in depth, Δ, Δ', σ, t, ctx, body |- *;
    intros tags; destruct t; cbn; try discriminate;
    destruct (on_free_vars _ (annotation_skeleton t1)) eqn:free; try discriminate.
  - intros h. injection h as <- <-.
    rw (guard_parameter_inst depth nfix σ t1 free) guard_inst_up_add.
    eexists. split; [reflexivity|cbn; now rw tags].
  - intros h. rw (guard_parameter_inst depth nfix σ t1 free) guard_inst_up_add.
    destruct (IHk (S depth) (Δ ,, (vass na sA t1, NotSubterm))
      (Δ' ,, (vass na sA (inst (up (depth + nfix) σ) t1), NotSubterm)) σ t3 ctx body
      ltac:(cbn; now rw tags) h) as [ctx' [found ctxeq]].
    exists ctx'. split; [|exact ctxeq].
    replace (S k + S depth + nfix) with (S (S (k + depth + nfix))) in found by lia. exact found.
Qed.

End Descent.

(** * Recursive calls and branch bodies *)
Module Body.
Module R := PCUICRecursionSyntax.RecursionSyntax.
Module MC := Descent.
Module EG := PCUICFixPremGuard.
Import EG.
Import RecursionSyntax.
Set Default Goal Selector "!".

Lemma direct_subterm_spec_context Δ Δ' t :
  map snd Δ = map snd Δ' ->
  direct_subterm_spec Δ t = direct_subterm_spec Δ' t.
Proof.
  intros tags. induction t; cbn; auto.
  have same := f_equal (fun xs => nth_error xs n) tags.
  rw !nth_error_map in same.
  destruct (nth_error Δ n) as [[d spec]|];
    destruct (nth_error Δ' n) as [[d' spec']|]; cbn in *; congruence.
Qed.

Lemma guard_fix_body_spine_context nfix ds nfixed t :
  forall Δ Δ' spine, map snd Δ = map snd Δ' ->
  guard_fix_body_spine nfix ds nfixed Δ t spine = guard_fix_body_spine nfix ds nfixed Δ' t spine.
Proof.
  induction t using term_forall_list_ind; intros Δ Δ' spine tags; cbn;
    try reflexivity.
  - rw (MC.is_fix_struct_context _ _ _ _ _ tags).
    rw (MC.context_tags_length _ _ tags).
    destruct (is_fix_struct nfix ds Δ' n) as [rarg|]; [|reflexivity].
    destruct (nth_error spine rarg); [|reflexivity].
    now rw (direct_subterm_spec_context _ _ _ tags).
  - f_equal; [apply IHt1|apply IHt2]; cbn; now rw ?tags.
  - f_equal; [apply IHt1|apply IHt3]; cbn; now rw ?tags.
  - f_equal; [f_equal; [apply IHt1|apply IHt2]|apply IHt3]; cbn; now rw ?tags.
  - f_equal; [apply IHt4|apply IHt3]; exact tags.
  - eapply All_forallb_eq_forallb; [exact X|]. intros x ih. apply ih. exact tags.
  - eapply All_forallb_eq_forallb; [exact X|]. intros x ih. apply ih. exact tags.
  - destruct X as [hpars [hindices [_ hreturn]]].
    f_equal.
    + f_equal.
      * f_equal.
        -- f_equal.
           ++ eapply All_forallb_eq_forallb; [exact hpars|]. intros x ih. apply ih. exact tags.
           ++ eapply All_forallb_eq_forallb; [exact hindices|]. intros x ih. apply ih. exact tags.
        -- apply IHt. exact tags.
      * apply hreturn. now rw !map_app tags.
    + eapply All_forallb_eq_forallb.
      * eapply All_impl; [exact X0|]. intros br [_ ih]. exact ih.
      * intros br ih. apply ih. now rw !map_app tags.
  - apply IHt. exact tags.
  - eapply All_forallb_eq_forallb; [exact X|]. intros d [ht hb]. cbn.
    f_equal; [apply ht; exact tags|]. apply hb. now rw !map_app tags.
  - eapply All_forallb_eq_forallb; [exact X|]. intros d [ht hb]. cbn.
    f_equal; [apply ht; exact tags|]. apply hb. now rw !map_app tags.
  - destruct p as [tag []]; cbn in *; try reflexivity.
    destruct X as [ht [hd hv]]. f_equal; [f_equal|].
    + eapply All_forallb_eq_forallb; [exact hv|]. intros x ih. apply ih. exact tags.
    + apply hd. exact tags.
    + apply ht. exact tags.
  - apply IHt. exact tags.
  - apply IHt2. exact tags.
  - apply IHt. exact tags.
Qed.

Lemma guard_fix_body_spine_signature nfix ds ds' nfixed t :
  map rarg ds = map rarg ds' ->
  forall Δ spine, guard_fix_body_spine nfix ds nfixed Δ t spine = guard_fix_body_spine nfix ds' nfixed Δ t spine.
Proof.
  intros sigs. induction t using term_forall_list_ind; intros Δ spine; cbn;
    try solve [reflexivity | now rw IHt | now rw IHt1 IHt2 |
      now rw IHt1 IHt3 | now rw IHt1 IHt2 IHt3 | now rw IHt3 IHt4].
  all: try solve [eapply All_forallb_eq_forallb; [eassumption|]; intros x ih; apply ih].
  - now rw (MC.is_fix_struct_signature _ _ _ _ _ sigs).
  - destruct X as [hpars [hindices [_ hreturn]]].
    assert (pars : forallb (fun t => guard_fix_body_spine nfix ds nfixed Δ t []) (pparams p) =
      forallb (fun t => guard_fix_body_spine nfix ds' nfixed Δ t []) (pparams p)).
    { eapply All_forallb_eq_forallb; [exact hpars|]. intros x ih. apply ih. }
    assert (indices : forallb (fun t => guard_fix_body_spine nfix ds nfixed Δ t []) (pindices p) =
      forallb (fun t => guard_fix_body_spine nfix ds' nfixed Δ t []) (pindices p)).
    { eapply All_forallb_eq_forallb; [exact hindices|]. intros x ih. apply ih. }
    rw pars indices IHt hreturn. f_equal.
    eapply All_forallb_eq_forallb; [exact X0|]. intros br [_ ih]. apply ih.
  - eapply All_forallb_eq_forallb; [exact X|]. intros d [ht hb]. cbn. now rw ht hb.
  - eapply All_forallb_eq_forallb; [exact X|]. intros d [ht hb]. cbn. now rw ht hb.
  - destruct p as [tag []]; cbn in *; try reflexivity.
    destruct X as [ht [hd hv]]. rw hd ht. f_equal. f_equal.
    eapply All_forallb_eq_forallb; [exact hv|]. intros x ih. apply ih.
  - now rw IHt2.
Qed.

Lemma check_annotated_body_signature nfix ds ds' nfixed propositional t :
  map rarg ds = map rarg ds' ->
  forall Δ spine, check_annotated_body nfix ds nfixed propositional Δ t spine = check_annotated_body nfix ds' nfixed propositional Δ t spine.
Proof.
  intros sigs. induction t using term_forall_list_ind; intros Δ spine; cbn;
    try solve [reflexivity | now rw IHt | now rw ?IHt1 ?IHt2 ?IHt3 ?IHt4].
  all: try solve [eapply All_forallb_eq_forallb; [eassumption|]; intros x ih; apply ih].
  - now rw (MC.is_fix_struct_signature _ _ _ _ _ sigs).
  - destruct X as [hpars [hindices [_ hreturn]]].
    assert (pars : forallb (fun t => check_annotated_body nfix ds nfixed propositional Δ t []) (pparams p) =
      forallb (fun t => check_annotated_body nfix ds' nfixed propositional Δ t []) (pparams p)).
    { eapply All_forallb_eq_forallb; [exact hpars|]. intros x ih. apply ih. }
    assert (indices : forallb (fun t => check_annotated_body nfix ds nfixed propositional Δ t []) (pindices p) =
      forallb (fun t => check_annotated_body nfix ds' nfixed propositional Δ t []) (pindices p)).
    { eapply All_forallb_eq_forallb; [exact hindices|]. intros x ih. apply ih. }
    rw pars indices IHt hreturn. f_equal.
    eapply All_forallb_eq_forallb; [exact X0|]. intros br [_ ih]. apply ih.
  - rw IHt. f_equal.
    eapply All_forallb_eq_forallb; [exact X|]. intros x ih. apply ih.
  - eapply All_forallb_eq_forallb; [exact X|]. intros d [ht hb]. cbn. now rw ht hb.
  - eapply All_forallb_eq_forallb; [exact X|]. intros d [ht hb]. cbn. now rw ht hb.
  - destruct p as [tag []]; cbn in *; try reflexivity.
    destruct X as [ht [hd hv]]. rw hd ht. f_equal. f_equal.
    eapply All_forallb_eq_forallb; [exact hv|]. intros x ih. apply ih.
Qed.

Lemma check_one_fix_with_prefix_signature Σ nfix ds ds' nfixed ind rarg body :
  map BasicAst.rarg ds = map BasicAst.rarg ds' ->
  check_one_fix_with_prefix Σ nfix ds nfixed ind rarg body = check_one_fix_with_prefix Σ nfix ds' nfixed ind rarg body.
Proof.
  intros sigs. unfold check_one_fix_with_prefix.
  destruct (decompose_fix_body nfix 0 rarg [] body) as [[Δ t]|]; [|reflexivity].
  unfold check_elim_case. destruct t; try reflexivity. destruct t; try reflexivity.
  f_equal. f_equal.
  - f_equal.
    + f_equal.
      * f_equal. apply forallb_ext. intros x. now apply guard_fix_body_spine_signature.
      * apply forallb_ext. intros x. now apply guard_fix_body_spine_signature.
    + now apply guard_fix_body_spine_signature.
  - apply MC.forallb_mapi_ext. apply In_All. intros br member k.
    unfold check_branch. now apply guard_fix_body_spine_signature.
Qed.

Lemma direct_subterm_spec_instance Δ Δ' u t :
  map snd Δ = map snd Δ' ->
  direct_subterm_spec Δ t = direct_subterm_spec Δ' (subst_instance u t).
Proof.
  intros tags. induction t; cbn; auto.
  exact (direct_subterm_spec_context _ _ (tRel n) tags).
Qed.

Lemma check_fixed_prefix_instance depth rarg spine u :
  check_fixed_prefix depth rarg (map (subst_instance u) spine) =
  check_fixed_prefix depth rarg spine.
Proof.
  unfold check_fixed_prefix. apply forallb_ext. intros j.
  rw nth_error_map. destruct (nth_error spine j) as [t|]; cbn; [destruct t|]; reflexivity.
Qed.

Definition is_local_rel (k : nat) (t : term) : bool :=
  match t with tRel n => Nat.eqb n k | _ => false end.

Lemma is_local_rel_inst nfix depth k σ t :
  k < depth + nfix ->
  is_local_rel k (inst (up (depth + nfix) σ) t) = is_local_rel k t.
Proof.
  intros bound. destruct t; cbn; try reflexivity.
  unfold up. destruct (Nat.leb_spec (depth + nfix) n); [|reflexivity].
  assert (different : Nat.eqb n k = false) by (apply Nat.eqb_neq; lia).
  rw different. destruct (σ (n - (depth + nfix))); cbn; try reflexivity.
  apply Nat.eqb_neq. lia.
Qed.

Lemma check_fixed_prefix_inst nfix depth rarg σ spine :
  0 < nfix ->
  check_fixed_prefix depth rarg (map (inst (up (depth + nfix) σ)) spine) =
  check_fixed_prefix depth rarg spine.
Proof.
  intros positive. unfold check_fixed_prefix. apply forallb_ext. intros j.
  rw nth_error_map. destruct (nth_error spine j) as [t|]; [|reflexivity].
  change (is_local_rel (depth - S j) (inst (up (depth + nfix) σ) t) =
    is_local_rel (depth - S j) t).
  apply is_local_rel_inst. lia.
Qed.

Lemma guard_fix_body_spine_instance nfix ds nfixed u t :
  forall Δ Δ' spine, map snd Δ = map snd Δ' ->
  guard_fix_body_spine nfix ds nfixed Δ t spine =
  guard_fix_body_spine nfix ds nfixed Δ' (subst_instance u t) (map (subst_instance u) spine).
Proof.
  induction t using term_forall_list_ind; intros Δ Δ' spine tags; cbn; try reflexivity.
  - rw (MC.is_fix_struct_context _ _ _ _ _ tags).
    destruct (is_fix_struct nfix ds Δ' n) as [rarg|]; [|reflexivity].
    rw (MC.context_tags_length _ _ tags) check_fixed_prefix_instance nth_error_map.
    destruct (nth_error spine rarg); cbn; [|reflexivity].
    now rw (direct_subterm_spec_instance Δ Δ' u _ tags).
  - f_equal; [apply IHt1|apply IHt2]; cbn; now rw ?tags.
  - f_equal; [apply IHt1|apply IHt3]; cbn; now rw ?tags.
  - f_equal; [f_equal; [apply IHt1|apply IHt2]|apply IHt3]; cbn; now rw ?tags.
  - f_equal; [apply IHt4|apply IHt3]; exact tags.
  - rw forallb_map. eapply All_forallb_eq_forallb; [exact X|]. intros x ih. apply ih. exact tags.
  - rw forallb_map. eapply All_forallb_eq_forallb; [exact X|]. intros x ih. apply ih. exact tags.
  - destruct X as [hpars [hindices [_ hreturn]]].
    f_equal.
    + f_equal.
      * f_equal.
        -- f_equal.
           ++ rw forallb_map. eapply All_forallb_eq_forallb; [exact hpars|]. intros x ih. apply ih. exact tags.
           ++ rw forallb_map. eapply All_forallb_eq_forallb; [exact hindices|]. intros x ih. apply ih. exact tags.
        -- apply IHt. exact tags.
      * apply hreturn. now rw !map_app tags.
    + rw forallb_map. eapply All_forallb_eq_forallb.
      * eapply All_impl; [exact X0|]. intros br [_ ih]. exact ih.
      * intros br ih. apply ih. now rw !map_app tags.
  - apply IHt. exact tags.
  - rw forallb_map. eapply All_forallb_eq_forallb; [exact X|]. intros d [ht hb]. cbn.
    f_equal; [apply ht; exact tags|]. apply hb.
    rw !map_app !MC.tag_context_tags !PCUICCases.fix_context_length !length_map tags. reflexivity.
  - rw forallb_map. eapply All_forallb_eq_forallb; [exact X|]. intros d [ht hb]. cbn.
    f_equal; [apply ht; exact tags|]. apply hb.
    rw !map_app !MC.tag_context_tags !PCUICCases.fix_context_length !length_map tags. reflexivity.
  - destruct p as [tag []]; cbn in *; try reflexivity.
    destruct X as [ht [hd hv]]. f_equal; [f_equal|].
    + rw forallb_map. eapply All_forallb_eq_forallb; [exact hv|]. intros x ih. apply ih. exact tags.
    + apply hd. exact tags.
    + apply ht. exact tags.
  - apply IHt. exact tags.
  - apply IHt2. exact tags.
  - apply IHt. exact tags.
Qed.

Lemma check_elim_case_instance Σ nfix ds nfixed u t Δ Δ' :
  map snd Δ = map snd Δ' ->
  check_elim_case Σ nfix ds nfixed Δ t = check_elim_case Σ nfix ds nfixed Δ' (subst_instance u t).
Proof.
  intros tags. destruct t; try reflexivity. destruct t; try reflexivity.
  cbn. rw (MC.context_tags_length _ _ tags).
  f_equal.
  - f_equal.
    + f_equal.
      * f_equal. rw forallb_map. apply forallb_ext. intros t.
        apply guard_fix_body_spine_instance. exact tags.
      * rw forallb_map. apply forallb_ext. intros t.
        apply guard_fix_body_spine_instance. exact tags.
    + apply guard_fix_body_spine_instance. now rw !map_app tags.
  - rw mapi_map. apply MC.forallb_mapi_ext.
    induction brs as [|br brs IH]; constructor; [|exact IH]. intros k.
    unfold check_branch. cbn. apply guard_fix_body_spine_instance.
    now rw !map_app tags.
Qed.

Lemma check_one_fix_with_prefix_instance Σ nfix ds nfixed ind rarg t u :
  check_one_fix_with_prefix Σ nfix ds nfixed ind rarg t = check_one_fix_with_prefix Σ nfix ds nfixed ind rarg (subst_instance u t).
Proof.
  have h := MC.decompose_fix_body_instance nfix 0 rarg [] [] u t eq_refl.
  unfold check_one_fix_with_prefix.
  destruct (decompose_fix_body nfix 0 rarg [] t) as [[Δ body]|];
    destruct (decompose_fix_body nfix 0 rarg [] (subst_instance u t)) as [[Δ' body']|];
    cbn in h; try discriminate; [|reflexivity].
  injection h as tags <-. destruct body; try reflexivity.
  change ((ci_ind indn == ind) && check_elim_case Σ nfix ds nfixed Δ (tCase indn p body brs) =
    (ci_ind indn == ind) && check_elim_case Σ nfix ds nfixed Δ'
      (subst_instance u (tCase indn p body brs))).
  f_equal. now apply check_elim_case_instance.
Qed.

Lemma direct_subterm_spec_rename nfix Δ Δ' f t :
  map snd Δ = map snd Δ' -> MC.guard_window_renaming (#|Δ| + nfix) f ->
  direct_subterm_spec Δ t = direct_subterm_spec Δ' (rename f t).
Proof.
  intros tags H. induction t; cbn; auto.
  destruct (Nat.ltb_spec n #|Δ|).
  - rw (proj1 (H n) ltac:(lia)). exact (direct_subterm_spec_context _ _ (tRel n) tags).
  - assert (large : #|Δ'| <= f n).
    { have len := MC.context_tags_length _ _ tags.
      destruct (Nat.ltb_spec n (#|Δ| + nfix)).
      - rw (proj1 (H n) ltac:(lia)). lia.
      - have := proj2 (H n) ltac:(lia). lia. }
    assert (none : nth_error Δ n = None) by (apply nth_error_None; lia).
    assert (none' : nth_error Δ' (f n) = None) by (apply nth_error_None; lia).
    now rw none none'.
Qed.

Lemma is_fix_struct_positive nfix ds (Δ : subterm_context) n arg :
  is_fix_struct nfix ds Δ n = Some arg -> 0 < nfix.
Proof.
  unfold is_fix_struct.
  destruct ((#|Δ| <=? n) && (n <? #|Δ| + nfix)) eqn:inside; [|discriminate].
  move/andP: inside => [/Nat.leb_le low /Nat.ltb_lt high]. lia.
Qed.

Lemma is_fix_struct_upper nfix ds (Δ : subterm_context) n arg :
  is_fix_struct nfix ds Δ n = Some arg -> n < #|Δ| + nfix.
Proof.
  unfold is_fix_struct.
  destruct ((#|Δ| <=? n) && (n <? #|Δ| + nfix)) eqn:inside; [|discriminate].
  move/andP: inside => [_ /Nat.ltb_lt upper]. auto.
Qed.

Lemma check_fixed_prefix_rename nfix depth rarg spine f :
  MC.guard_window_renaming (depth + nfix) f -> 0 < nfix ->
  check_fixed_prefix depth rarg (map (rename f) spine) =
  check_fixed_prefix depth rarg spine.
Proof.
  intros H positive. unfold check_fixed_prefix. apply forallb_ext. intros j.
  rw nth_error_map. destruct (nth_error spine j) as [t|]; cbn; [|reflexivity].
  destruct t; cbn; try reflexivity.
  destruct (Nat.ltb_spec n (depth + nfix)).
  - now rw (proj1 (H n) ltac:(lia)).
  - have above := proj2 (H n) ltac:(lia).
    assert (a : (f n == depth - S j) = false) by (apply Nat.eqb_neq; lia).
    assert (b : (n == depth - S j) = false) by (apply Nat.eqb_neq; lia).
    now rw a b.
Qed.

Lemma guard_fix_body_spine_rename nfix ds nfixed t :
  forall f Δ Δ' spine, map snd Δ = map snd Δ' ->
  MC.guard_window_renaming (#|Δ| + nfix) f ->
  guard_fix_body_spine nfix ds nfixed Δ t spine =
  guard_fix_body_spine nfix ds nfixed Δ' (rename f t) (map (rename f) spine).
Proof.
  induction t using term_forall_list_ind; intros f Δ Δ' spine tags H; cbn; try reflexivity.
  - rw (MC.is_fix_struct_rename _ _ _ _ _ _ tags H).
    destruct (is_fix_struct nfix ds Δ' (f n)) as [rarg|] eqn:recursive; [|reflexivity].
    have positive := is_fix_struct_positive _ _ _ _ _ recursive.
    rw -(MC.context_tags_length _ _ tags) (check_fixed_prefix_rename _ _ _ _ _ H positive) nth_error_map. destruct (nth_error spine rarg); cbn; [|reflexivity].
    now rw (direct_subterm_spec_rename _ Δ Δ' f _ tags H).
  - f_equal; [apply IHt1; assumption|]. apply IHt2.
    + cbn. now rw tags.
    + apply (MC.guard_window_shift _ 1 _ H).
  - f_equal; [apply IHt1; assumption|]. apply IHt3.
    + cbn. now rw tags.
    + apply (MC.guard_window_shift _ 1 _ H).
  - f_equal; [f_equal; [apply IHt1|apply IHt2]; assumption|]. apply IHt3.
    + cbn. now rw tags.
    + apply (MC.guard_window_shift _ 1 _ H).
  - f_equal; [apply IHt4; assumption|]. exact (IHt3 _ _ _ (t4 :: spine) tags H).
  - rw forallb_map. eapply All_forallb_eq_forallb; [exact X|]. intros x ih. exact (ih _ _ _ [] tags H).
  - rw forallb_map. eapply All_forallb_eq_forallb; [exact X|]. intros x ih. exact (ih _ _ _ [] tags H).
  - destruct X as [hpars [hindices [_ hreturn]]].
    f_equal.
    + f_equal.
      * f_equal.
        -- f_equal.
           ++ rw forallb_map. eapply All_forallb_eq_forallb; [exact hpars|]. intros x ih. exact (ih _ _ _ [] tags H).
           ++ rw forallb_map. eapply All_forallb_eq_forallb; [exact hindices|]. intros x ih. exact (ih _ _ _ [] tags H).
        -- exact (IHt _ _ _ [] tags H).
      * apply (hreturn _ _ _ []).
        -- now rw !map_app tags.
        -- rw length_app MC.tag_context_length -Nat.add_assoc. apply MC.guard_window_shift. exact H.
    + rw forallb_map. eapply All_forallb_eq_forallb.
      * eapply All_impl; [exact X0|]. intros br [_ ih]. exact ih.
      * intros br ih. cbn. apply (ih _ _ _ []).
        -- now rw !map_app tags.
        -- rw length_app MC.tag_context_length -Nat.add_assoc. apply MC.guard_window_shift. exact H.
  - exact (IHt _ _ _ [] tags H).
  - rw forallb_map. eapply All_forallb_eq_forallb; [exact X|]. intros d [ht hb]. cbn.
    f_equal; [exact (ht _ _ _ [] tags H)|]. apply (hb _ _ _ []).
    + rw !map_app !MC.tag_context_tags. rw !PCUICCases.fix_context_length !length_map tags. reflexivity.
    + rw length_app MC.tag_context_length PCUICCases.fix_context_length -Nat.add_assoc. apply MC.guard_window_shift. exact H.
  - rw forallb_map. eapply All_forallb_eq_forallb; [exact X|]. intros d [ht hb]. cbn.
    f_equal; [exact (ht _ _ _ [] tags H)|]. apply (hb _ _ _ []).
    + rw !map_app !MC.tag_context_tags. rw !PCUICCases.fix_context_length !length_map tags. reflexivity.
    + rw length_app MC.tag_context_length PCUICCases.fix_context_length -Nat.add_assoc. apply MC.guard_window_shift. exact H.
  - destruct p as [tag []]; cbn in *; try reflexivity.
    destruct X as [ht [hd hv]]. f_equal; [f_equal|].
    + rw forallb_map. eapply All_forallb_eq_forallb; [exact hv|]. intros x ih. exact (ih _ _ _ [] tags H).
    + exact (hd _ _ _ [] tags H).
    + exact (ht _ _ _ [] tags H).
  - apply IHt; assumption.
  - apply IHt2; assumption.
  - apply IHt; assumption.
Qed.

Lemma direct_subterm_spec_mono Δ Δ' t : MC.context_le Δ Δ' ->
  MC.spec_leb (EG.direct_subterm_spec Δ t) (EG.direct_subterm_spec Δ' t).
Proof.
  intros hΔ. induction t; cbn; try reflexivity; auto.
  induction hΔ as [|[d s] [d' s'] Δ Δ' hs hΔ IH] in n |- *;
    destruct n; cbn; auto.
Qed.

Lemma guard_fix_body_spine_mono nfix ds nfixed t :
  forall Δ Δ' spine, MC.context_le Δ Δ' ->
  EG.guard_fix_body_spine nfix ds nfixed Δ t spine -> EG.guard_fix_body_spine nfix ds nfixed Δ' t spine.
Proof.
  induction t using term_forall_list_ind; intros Δ Δ' spine hΔ; cbn; try solve [auto].
  - have lookup : is_fix_struct nfix ds Δ n = is_fix_struct nfix ds Δ' n.
    { unfold is_fix_struct. now rw (MC.context_le_length _ _ hΔ). }
    rw lookup (MC.context_le_length _ _ hΔ).
    destruct (is_fix_struct nfix ds Δ' n) as [rarg|]; [|auto].
    destruct (nth_error spine rarg); [|auto].
    apply MC.andb_preserves; [auto|].
    apply (MC.strictly_smaller_mono). now apply direct_subterm_spec_mono.
  - apply MC.andb_preserves; [apply IHt1; exact hΔ|].
    apply IHt2. constructor; [reflexivity|exact hΔ].
  - apply MC.andb_preserves; [apply IHt1; exact hΔ|].
    apply IHt3. constructor; [reflexivity|exact hΔ].
  - repeat apply MC.andb_preserves.
    + apply IHt1. exact hΔ.
    + apply IHt2. exact hΔ.
    + apply IHt3. constructor; [reflexivity|exact hΔ].
  - apply MC.andb_preserves; [apply IHt4|apply IHt3]; exact hΔ.
  - eapply MC.forallb_preserves; [exact X|]. intros x ih. apply ih. exact hΔ.
  - eapply MC.forallb_preserves; [exact X|]. intros x ih. apply ih. exact hΔ.
  - destruct X as [hpars [hindices [_ hreturn]]]. repeat apply MC.andb_preserves.
    + eapply MC.forallb_preserves; [exact hpars|]. intros x ih. apply ih. exact hΔ.
    + eapply MC.forallb_preserves; [exact hindices|]. intros x ih. apply ih. exact hΔ.
    + apply IHt. exact hΔ.
    + apply hreturn. apply MC.context_le_app; [apply MC.context_le_refl|exact hΔ].
    + eapply MC.forallb_preserves; [exact X0|]. intros br [_ ih]. apply ih.
      apply MC.context_le_app; [apply MC.context_le_refl|exact hΔ].
  - apply IHt. exact hΔ.
  - eapply MC.forallb_preserves; [exact X|]. intros d [ht hb]. cbn.
    apply MC.andb_preserves; [apply ht; exact hΔ|].
    apply hb. apply MC.context_le_app; [apply MC.context_le_refl|exact hΔ].
  - eapply MC.forallb_preserves; [exact X|]. intros d [ht hb]. cbn.
    apply MC.andb_preserves; [apply ht; exact hΔ|].
    apply hb. apply MC.context_le_app; [apply MC.context_le_refl|exact hΔ].
  - destruct p as [tag []]; cbn in *; try solve [auto].
    destruct X as [ht [hd hv]]. repeat apply MC.andb_preserves.
    + eapply MC.forallb_preserves; [exact hv|]. intros x ih. apply ih. exact hΔ.
    + apply hd. exact hΔ.
    + apply ht. exact hΔ.
  - apply IHt. exact hΔ.
  - apply IHt2. exact hΔ.
  - apply IHt. exact hΔ.
Qed.

Lemma check_annotated_body_mono nfix ds nfixed propositional t :
  forall Δ Δ' spine, MC.context_le Δ Δ' ->
  EG.check_annotated_body nfix ds nfixed propositional Δ t spine -> EG.check_annotated_body nfix ds nfixed propositional Δ' t spine.
Proof.
  induction t using term_forall_list_ind; intros Δ Δ' spine hΔ; cbn; try solve [auto].
  - have lookup : is_fix_struct nfix ds Δ n = is_fix_struct nfix ds Δ' n.
    { unfold is_fix_struct. now rw (MC.context_le_length _ _ hΔ). }
    rw lookup.
    destruct (is_fix_struct nfix ds Δ' n) as [rarg|]; [|auto].
    unfold check_recursive_call. rw (MC.context_le_length _ _ hΔ). destruct (nth_error spine rarg) as [[a s]|]; [|auto].
    apply MC.andb_preserves; [|auto].
    apply MC.andb_preserves; [auto|].
    apply MC.strictly_smaller_mono. now apply direct_subterm_spec_mono.
  - apply MC.andb_preserves; [apply IHt1; exact hΔ|].
    apply IHt2. constructor; [reflexivity|exact hΔ].
  - repeat apply MC.andb_preserves;
      first [apply IHt1; exact hΔ|apply IHt2; constructor; [reflexivity|exact hΔ]|
        apply IHt3; constructor; [reflexivity|exact hΔ]].
  - repeat apply MC.andb_preserves;
      first [apply IHt1; exact hΔ|apply IHt2; exact hΔ|
        apply IHt3; constructor; [reflexivity|exact hΔ]|
        apply IHt4; constructor; [reflexivity|exact hΔ]].
  - repeat apply MC.andb_preserves;
      first [apply IHt1; exact hΔ|apply IHt2; constructor; [reflexivity|exact hΔ]|
        apply IHt3; exact hΔ|apply IHt4; exact hΔ].
  - eapply MC.forallb_preserves; [exact X|]. intros x ih. apply ih. exact hΔ.
  - eapply MC.forallb_preserves; [exact X|]. intros x ih. apply ih. exact hΔ.
  - destruct X as [hpars [hindices [_ hreturn]]]. repeat apply MC.andb_preserves.
    + eapply MC.forallb_preserves; [exact hpars|]. intros x ih. apply ih. exact hΔ.
    + eapply MC.forallb_preserves; [exact hindices|]. intros x ih. apply ih. exact hΔ.
    + apply IHt. exact hΔ.
    + apply hreturn. apply MC.context_le_app; [apply MC.context_le_refl|exact hΔ].
    + eapply MC.forallb_preserves; [exact X0|]. intros br [_ ih]. apply ih.
      apply MC.context_le_app; [apply MC.context_le_refl|exact hΔ].
  - apply MC.andb_preserves; [|apply IHt; exact hΔ].
    eapply MC.forallb_preserves; [eassumption|]. intros x ih. apply ih. exact hΔ.
  - eapply MC.forallb_preserves; [exact X|]. intros d [ht hb]. cbn.
    apply MC.andb_preserves; [apply ht; exact hΔ|].
    apply hb. apply MC.context_le_app; [apply MC.context_le_refl|exact hΔ].
  - eapply MC.forallb_preserves; [exact X|]. intros d [ht hb]. cbn.
    apply MC.andb_preserves; [apply ht; exact hΔ|].
    apply hb. apply MC.context_le_app; [apply MC.context_le_refl|exact hΔ].
  - destruct p as [tag []]; cbn in *; try solve [auto].
    destruct X as [ht [hd hv]]. repeat apply MC.andb_preserves.
    + eapply MC.forallb_preserves; [exact hv|]. intros x ih. apply ih. exact hΔ.
    + apply hd. exact hΔ.
    + apply ht. exact hΔ.
  - apply IHt. exact hΔ.
  - apply MC.andb_preserves; [apply IHt1|apply IHt2]; exact hΔ.
  - apply IHt. exact hΔ.
Qed.

Lemma rel_index_rename k f n m :
  m < k -> MC.guard_window_renaming k f -> (n == m) = (f n == m).
Proof.
  intros below H. destruct (Nat.ltb_spec n k).
  - now rw (proj1 (H n) ltac:(lia)).
  - have above := proj2 (H n) ltac:(lia).
    assert (a : (f n == m) = false) by (apply Nat.eqb_neq; lia).
    assert (b : (n == m) = false) by (apply Nat.eqb_neq; lia).
    now rw a b.
Qed.

Lemma check_elim_case_rename Σ nfix ds nfixed t f Δ Δ' :
  map snd Δ = map snd Δ' -> MC.guard_window_renaming (#|Δ| + nfix) f ->
  check_elim_case Σ nfix ds nfixed Δ t = check_elim_case Σ nfix ds nfixed Δ' (rename f t).
Proof.
  intros tags H. destruct t; try reflexivity. destruct t; try reflexivity.
  cbn. rw -(MC.context_tags_length _ _ tags).
  destruct (Nat.lt_ge_cases 0 #|Δ|) as [below|above].
  2: { destruct Δ; [|cbn in above; lia].
       destruct Δ'; [reflexivity|discriminate tags]. }
  rw -(rel_index_rename (#|Δ| + nfix) f n 0 ltac:(lia) H).
  f_equal.
  - f_equal.
    + f_equal.
      * f_equal. rw forallb_map. apply forallb_ext. intros t.
        apply guard_fix_body_spine_rename; assumption.
      * rw forallb_map. apply forallb_ext. intros t.
        apply guard_fix_body_spine_rename; assumption.
    + apply guard_fix_body_spine_rename.
      * now rw !map_app tags.
      * rw length_app MC.tag_context_length -Nat.add_assoc. apply MC.guard_window_shift. exact H.
  - unfold rename_branches. rw mapi_map. apply MC.forallb_mapi_ext.
    induction brs as [|br brs IH]; constructor; [|exact IH]. intros k.
    unfold check_branch, rename_branch. cbn. apply guard_fix_body_spine_rename.
    + now rw !map_app tags.
    + rw length_app MC.tag_branch_context_length -Nat.add_assoc. apply MC.guard_window_shift. exact H.
Qed.

Lemma check_one_fix_with_prefix_rename Σ nfix ds nfixed ind rarg t f :
  check_one_fix_with_prefix Σ nfix ds nfixed ind rarg t = check_one_fix_with_prefix Σ nfix ds nfixed ind rarg (rename (shiftn nfix f) t).
Proof.
  have h := MC.decompose_fix_body_rename nfix 0 rarg [] [] (shiftn nfix f) t eq_refl
    (MC.guard_window_initial nfix f).
  unfold check_one_fix_with_prefix.
  destruct (decompose_fix_body nfix 0 rarg [] t) as [[Δ body]|] eqn:found;
    destruct (decompose_fix_body nfix 0 rarg [] (rename (shiftn nfix f) t)) as [[Δ' body']|];
    cbn in h; try discriminate; [|reflexivity].
  injection h as tags <-. destruct body; try reflexivity.
  change ((ci_ind indn == ind) && check_elim_case Σ nfix ds nfixed Δ (tCase indn p body brs) =
    (ci_ind indn == ind) && check_elim_case Σ nfix ds nfixed Δ'
      (rename (shiftn (S rarg) (shiftn nfix f)) (tCase indn p body brs))).
  f_equal. apply check_elim_case_rename; [exact tags|].
  have len := MC.decompose_fix_body_length _ _ _ _ _ _ _ found. cbn in len.
  rw Nat.add_0_r in len. rw len.
  apply MC.guard_window_shift. apply MC.guard_window_initial.
Qed.

Lemma direct_subterm_spec_upto Σe cu cs t :
  forall napp t' Δ Δ', map snd Δ = map snd Δ' ->
  eq_term_upto_univ_napp Σe cu cs napp t t' ->
  direct_subterm_spec Δ t = direct_subterm_spec Δ' t'.
Proof.
  induction t; intros napp t' Δ Δ' tags eqt; inversion eqt; subst; cbn; auto.
  - exact (direct_subterm_spec_context _ _ (tRel n) tags).
  - erewrite IHt3; eauto.
Qed.

Lemma literal_rel_upto Σe cu cs napp t t' n :
  eq_term_upto_univ_napp Σe cu cs napp t t' ->
  (match t with tRel k => k == n | _ => false end) =
  (match t' with tRel k => k == n | _ => false end).
Proof. intros eqt. inversion eqt; reflexivity. Qed.

Definition call_argument_agreement Δ Δ' (a b : term) :=
  direct_subterm_spec Δ a = direct_subterm_spec Δ' b /\
  forall n, (match a with tRel k => k == n | _ => false end) =
    (match b with tRel k => k == n | _ => false end).

Lemma check_fixed_prefix_agreement Δ Δ' rarg spine spine' :
  map snd Δ = map snd Δ' ->
  All2 (call_argument_agreement Δ Δ') spine spine' ->
  check_fixed_prefix #|Δ| rarg spine = check_fixed_prefix #|Δ'| rarg spine'.
Proof.
  intros tags same. rw (MC.context_tags_length _ _ tags).
  unfold check_fixed_prefix. apply forallb_ext. intros j.
  destruct (nth_error spine j) eqn:found.
  - destruct (All2_nth_error_Some _ _ same found) as [b [-> [_ rel]]]. exact (rel _).
  - now rw (All2_nth_error_None _ same found).
Qed.

Lemma call_argument_agreement_upto Σe cu cs napp t t' Δ Δ' :
  map snd Δ = map snd Δ' ->
  eq_term_upto_univ_napp Σe cu cs napp t t' ->
  call_argument_agreement Δ Δ' t t'.
Proof.
  intros tags eqt. split.
  - eapply direct_subterm_spec_upto; eauto.
  - intros n. eapply literal_rel_upto; eauto.
Qed.

Lemma guard_fix_body_spine_upto nfix ds nfixed Σe cu cs t :
  forall napp t' Δ Δ' spine spine', map snd Δ = map snd Δ' ->
  All2 (call_argument_agreement Δ Δ') spine spine' ->
  eq_term_upto_univ_napp Σe cu cs napp t t' ->
  guard_fix_body_spine nfix ds nfixed Δ t spine = guard_fix_body_spine nfix ds nfixed Δ' t' spine'.
Proof.
  induction t using term_forall_list_ind; intros napp t' Δ Δ' spine spine' tags hspine eqt;
    inversion eqt; subst; cbn; try reflexivity.
  - rw (MC.is_fix_struct_context _ _ _ _ _ tags).
    destruct (is_fix_struct nfix ds Δ' n) as [rarg|]; [|reflexivity].
    rw (check_fixed_prefix_agreement _ _ _ _ _ tags hspine).
    destruct (nth_error spine rarg) eqn:found.
    + destruct (All2_nth_error_Some _ _ hspine found) as [a [-> [same _]]]. now rw same.
    + now rw (All2_nth_error_None _ hspine found).
  - f_equal; [eapply IHt1|eapply IHt2]; eauto; cbn; now rw ?tags.
  - f_equal; [eapply IHt1|eapply IHt3]; eauto; cbn; now rw ?tags.
  - f_equal; [f_equal; [eapply IHt1|eapply IHt2]|eapply IHt3]; eauto; cbn; now rw ?tags.
  - f_equal.
    + eapply IHt4; eauto.
    + eapply IHt3; eauto. constructor; [eapply call_argument_agreement_upto; eauto|exact hspine].
  - apply All2_forallb_eq.
    match goal with h : All2 _ args _ |- _ =>
      eapply All2_All_mix_left in h; [|exact X]; eapply All2_impl; [exact h|] end.
    intros a b [ih hab]. eapply ih; eauto.
  - apply All2_forallb_eq.
    match goal with h : All2 _ args _ |- _ =>
      eapply All2_All_mix_left in h; [|exact X]; eapply All2_impl; [exact h|] end.
    intros a b [ih hab]. eapply ih; eauto.
  - destruct X as [hpars [hindices [_ hreturn]]].
    destruct X1 as [epars [eindices [_ [_ [ectx ereturn]]]]].
    f_equal.
    + f_equal.
      * f_equal.
        -- f_equal.
           ++ apply All2_forallb_eq.
              eapply All2_All_mix_left in epars; [|exact hpars].
              eapply All2_impl; [exact epars|]. intros a b [ih hab]. eapply ih; eauto.
           ++ apply All2_forallb_eq.
              eapply All2_All_mix_left in eindices; [|exact hindices].
              eapply All2_impl; [exact eindices|]. intros a b [ih hab]. eapply ih; eauto.
        -- eapply IHt; eauto.
      * eapply hreturn; eauto.
        rw !map_app !MC.tag_context_tags tags (All2_length ectx). reflexivity.
    + apply All2_forallb_eq.
      eapply All2_All_mix_left in X3; [|exact X0].
      eapply All2_impl; [exact X3|]. intros a b [[_ ih] [bctx ebody]].
      eapply ih; eauto.
      rw !map_app !MC.tag_context_tags tags (All2_length bctx). reflexivity.
  - eapply IHt; eauto.
  - match goal with h : eq_mfixpoint _ _ _ _ |- _ => rename h into em end.
    have len := All2_length em. apply All2_forallb_eq.
    eapply All2_All_mix_left in em; [|exact X].
    eapply All2_impl; [exact em|]. intros a b [[ht hb] [et [eb _]]].
    f_equal; [eapply ht; eauto|]. eapply hb; eauto.
    rw !map_app !MC.tag_context_tags !PCUICCases.fix_context_length tags len. reflexivity.
  - match goal with h : eq_mfixpoint _ _ _ _ |- _ => rename h into em end.
    have len := All2_length em. apply All2_forallb_eq.
    eapply All2_All_mix_left in em; [|exact X].
    eapply All2_impl; [exact em|]. intros a b [[ht hb] [et [eb _]]].
    f_equal; [eapply ht; eauto|]. eapply hb; eauto.
    rw !map_app !MC.tag_context_tags !PCUICCases.fix_context_length tags len. reflexivity.
  - match goal with h : onPrims _ _ _ _ |- _ => inversion h; subst end.
    all: cbn in X |- *; try reflexivity.
    destruct X as [ht [hd hv]]. f_equal; [f_equal|].
    + apply All2_forallb_eq. eapply All2_All_mix_left in X3; [|exact hv].
      eapply All2_impl; [exact X3|]. intros x y [ih hxy]. eapply ih; eauto.
    + eapply hd; eauto.
    + eapply ht; eauto.
  - eapply IHt; eauto.
  - eapply IHt2; eauto.
  - eapply IHt; eauto.
Qed.

Lemma check_elim_case_upto Σ nfix ds nfixed t t' Δ Δ' :
  map snd Δ = map snd Δ' -> upto_names t t' ->
  check_elim_case Σ nfix ds nfixed Δ t = check_elim_case Σ nfix ds nfixed Δ' t'.
Proof.
  intros tags eqt. destruct t; inversion eqt; subst; try reflexivity.
  destruct t; inversion X0; subst; try reflexivity.
  cbn. rw (MC.context_tags_length _ _ tags).
  destruct X as [epars [eindices [_ [_ [ectx ereturn]]]]].
  f_equal.
  - f_equal.
    + f_equal.
      * f_equal. apply All2_forallb_eq.
        eapply All2_impl; [exact epars|]. intros a b hab.
        eapply guard_fix_body_spine_upto; eauto.
      * apply All2_forallb_eq.
        eapply All2_impl; [exact eindices|]. intros a b hab.
        eapply guard_fix_body_spine_upto; eauto.
    + eapply guard_fix_body_spine_upto; eauto.
      rw !map_app !MC.tag_context_tags tags (All2_length ectx). reflexivity.
  - apply MC.forallb_mapi_All2. eapply All2_impl; [exact X1|].
    intros a b [bctx ebody] k. unfold check_branch.
    eapply guard_fix_body_spine_upto; eauto.
    rw !map_app tags. f_equal. apply MC.tag_branch_context_tags. exact (All2_length bctx).
Qed.

Lemma check_one_fix_with_prefix_upto Σ nfix ds nfixed ind rarg t t' :
  upto_names t t' ->
  check_one_fix_with_prefix Σ nfix ds nfixed ind rarg t =
  check_one_fix_with_prefix Σ nfix ds nfixed ind rarg t'.
Proof.
  intros eqt. unfold check_one_fix_with_prefix.
  destruct (decompose_fix_body nfix 0 rarg [] t) as [[Δ body]|] eqn:found.
  - destruct (MC.decompose_fix_body_upto _ _ _ _ _ _ _ _ _ eq_refl eqt found)
      as [Δ' [body' [-> [tags eqbody]]]].
    destruct body; inversion eqbody; subst; try reflexivity.
    f_equal. eapply check_elim_case_upto; eauto.
  - destruct (decompose_fix_body nfix 0 rarg [] t') as [[Δ' body']|] eqn:found'; [|reflexivity].
    assert (back : upto_names t' t) by (symmetry; exact eqt).
    destruct (MC.decompose_fix_body_upto _ _ _ _ _ _ _ _ _ eq_refl back found')
      as [Δ [body [contra _]]]. congruence.
Qed.

Lemma guard_fix_body_spine_outside nfix ds nfixed t :
  forall f Δ spine, MC.guard_outside_window #|Δ| nfix f ->
  EG.guard_fix_body_spine nfix ds nfixed Δ (rename f t) spine = true.
Proof.
  induction t using term_forall_list_ind; intros f Δ spine H; cbn; try reflexivity.
  - now rw (MC.is_fix_struct_outside nfix ds Δ (f n) (H n)).
  - rw (IHt1 _ _ [] H). cbn. apply IHt2. apply (MC.guard_outside_shift _ _ _ 1 H).
  - rw (IHt1 _ _ [] H). cbn. apply IHt3. apply (MC.guard_outside_shift _ _ _ 1 H).
  - rw (IHt1 _ _ [] H). rw (IHt2 _ _ [] H). cbn.
    apply IHt3. apply (MC.guard_outside_shift _ _ _ 1 H).
  - rw (IHt4 _ _ [] H). cbn. apply IHt3. exact H.
  - rw forallb_map. apply All_forallb. eapply All_impl; [exact X|]. intros x ih. apply ih. exact H.
  - rw forallb_map. apply All_forallb. eapply All_impl; [exact X|]. intros x ih. apply ih. exact H.
  - destruct X as [hpars [hindices [_ hreturn]]].
    apply/andP; split; [apply/andP; split; [apply/andP; split; [apply/andP; split|]|]|].
    + rw forallb_map. apply All_forallb. eapply All_impl; [exact hpars|]. intros x ih. apply ih. exact H.
    + rw forallb_map. apply All_forallb. eapply All_impl; [exact hindices|]. intros x ih. apply ih. exact H.
    + apply IHt. exact H.
    + apply hreturn. rw length_app MC.tag_context_length. apply MC.guard_outside_shift. exact H.
    + rw forallb_map. apply All_forallb. eapply All_impl; [exact X0|].
      intros br [_ ih]. apply ih. rw length_app MC.tag_context_length.
      apply MC.guard_outside_shift. exact H.
  - apply IHt. exact H.
  - rw forallb_map. apply All_forallb. eapply All_impl; [exact X|]. intros d [ht hb]. cbn.
    apply/andP; split; [apply ht; exact H|]. apply hb.
    rw length_app MC.tag_context_length PCUICCases.fix_context_length length_map.
    apply MC.guard_outside_shift. exact H.
  - rw forallb_map. apply All_forallb. eapply All_impl; [exact X|]. intros d [ht hb]. cbn.
    apply/andP; split; [apply ht; exact H|]. apply hb.
    rw length_app MC.tag_context_length PCUICCases.fix_context_length length_map.
    apply MC.guard_outside_shift. exact H.
  - destruct p as [tag []]; cbn in *; try reflexivity.
    destruct X as [ht [hd hv]]. rw (hd _ _ [] H) (ht _ _ [] H). cbn.
    rw !andb_true_r forallb_map. apply All_forallb.
    eapply All_impl; [exact hv|]. intros x ih. apply ih. exact H.
  - apply IHt. exact H.
  - apply IHt2. exact H.
  - apply IHt. exact H.
Qed.

Lemma check_annotated_body_outside nfix ds nfixed propositional t :
  forall f Δ spine, MC.guard_outside_window #|Δ| nfix f ->
  EG.check_annotated_body nfix ds nfixed propositional Δ (rename f t) spine = true.
Proof.
  induction t using term_forall_list_ind; intros f Δ spine H; cbn; try reflexivity.
  - now rw (MC.is_fix_struct_outside nfix ds Δ (f n) (H n)).
  - rw (IHt1 _ _ [] H). cbn. apply IHt2. apply (MC.guard_outside_shift _ _ _ 1 H).
  - have shifted := MC.guard_outside_shift _ _ _ 1 H.
    rw (IHt1 _ _ [] H). erewrite IHt2 by (cbn; exact shifted). cbn. apply IHt3. exact shifted.
  - have shifted := MC.guard_outside_shift _ _ _ 1 H.
    rw (IHt1 _ _ [] H) (IHt2 _ _ [] H). erewrite IHt4 by (cbn; exact shifted). cbn.
    apply IHt3. exact shifted.
  - have shifted := MC.guard_outside_shift _ _ _ 1 H.
    rw (IHt1 _ _ [] H) (IHt4 _ _ [] H). erewrite IHt2 by (cbn; exact shifted).
    cbn. apply IHt3. exact H.
  - rw forallb_map. apply All_forallb. eapply All_impl; [exact X|]. intros x ih. apply ih. exact H.
  - rw forallb_map. apply All_forallb. eapply All_impl; [exact X|]. intros x ih. apply ih. exact H.
  - destruct X as [hpars [hindices [_ hreturn]]].
    apply/andP; split; [apply/andP; split; [apply/andP; split; [apply/andP; split|]|]|].
    + rw forallb_map. apply All_forallb. eapply All_impl; [exact hpars|]. intros x ih. apply ih. exact H.
    + rw forallb_map. apply All_forallb. eapply All_impl; [exact hindices|]. intros x ih. apply ih. exact H.
    + apply IHt. exact H.
    + apply hreturn. rw length_app MC.tag_context_length. apply MC.guard_outside_shift. exact H.
    + rw forallb_map. apply All_forallb. eapply All_impl; [exact X0|].
      intros br [_ ih]. apply ih. rw length_app MC.tag_context_length.
      apply MC.guard_outside_shift. exact H.
  - rw (IHt _ _ [] H) andb_true_r forallb_map.
    apply All_forallb. eapply All_impl; [eassumption|].
    intros x ih. apply ih. exact H.
  - rw forallb_map. apply All_forallb. eapply All_impl; [exact X|]. intros d [ht hb]. cbn.
    apply/andP; split; [apply ht; exact H|]. apply hb.
    rw length_app MC.tag_context_length PCUICCases.fix_context_length length_map.
    apply MC.guard_outside_shift. exact H.
  - rw forallb_map. apply All_forallb. eapply All_impl; [exact X|]. intros d [ht hb]. cbn.
    apply/andP; split; [apply ht; exact H|]. apply hb.
    rw length_app MC.tag_context_length PCUICCases.fix_context_length length_map.
    apply MC.guard_outside_shift. exact H.
  - destruct p as [tag []]; cbn in *; try reflexivity.
    destruct X as [ht [hd hv]]. rw (hd _ _ [] H) (ht _ _ [] H). cbn.
    rw !andb_true_r forallb_map. apply All_forallb.
    eapply All_impl; [exact hv|]. intros x ih. apply ih. exact H.
  - apply IHt. exact H.
  - now rw (IHt1 _ _ [] H) (IHt2 _ _ [] H).
  - apply IHt. exact H.
Qed.

Lemma direct_subterm_spec_shift Δ k t :
  #|Δ| <= k -> EG.direct_subterm_spec Δ (rename (Nat.add k) t) = NotSubterm.
Proof.
  intros h. induction t; cbn; auto.
  assert (none : nth_error Δ (k + n) = None) by (apply nth_error_None; lia). now rw none.
Qed.

Lemma direct_subterm_spec_inst nfix Δ Δ' σ t :
  map snd Δ = map snd Δ' ->
  EG.direct_subterm_spec Δ t = EG.direct_subterm_spec Δ' (inst (up (#|Δ| + nfix) σ) t).
Proof.
  intros tags. induction t; cbn; auto.
  unfold up. destruct (Nat.leb_spec (#|Δ| + nfix) n).
  - have bound : #|Δ'| <= #|Δ| + nfix by (have := MC.context_tags_length _ _ tags; lia).
    rw (direct_subterm_spec_shift Δ' (#|Δ| + nfix) _ bound).
    assert (none : nth_error Δ n = None) by (apply nth_error_None; lia). now rw none.
  - change (EG.direct_subterm_spec Δ (tRel n) = EG.direct_subterm_spec Δ' (tRel n)).
    apply direct_subterm_spec_context. exact tags.
Qed.

Lemma guard_fix_body_spine_inst nfix ds nfixed t :
  forall σ Δ Δ' spine, map snd Δ = map snd Δ' ->
  EG.guard_fix_body_spine nfix ds nfixed Δ t spine =
  EG.guard_fix_body_spine nfix ds nfixed Δ' (inst (up (#|Δ| + nfix) σ) t)
    (map (inst (up (#|Δ| + nfix) σ)) spine).
Proof.
  induction t using term_forall_list_ind; intros σ Δ Δ' spine tags; cbn; try reflexivity.
  - unfold up. destruct (Nat.leb_spec (#|Δ| + nfix) n).
    + rw (MC.is_fix_struct_outside nfix ds Δ n ltac:(right; lia)).
      symmetry. apply guard_fix_body_spine_outside. intros i. right.
      have := MC.context_tags_length _ _ tags. lia.
    + change (EG.guard_fix_body_spine nfix ds nfixed Δ (tRel n) spine =
        EG.guard_fix_body_spine nfix ds nfixed Δ' (tRel n)
          (map (inst (up (#|Δ| + nfix) σ)) spine)).
      cbn. rw (MC.is_fix_struct_context _ _ _ _ _ tags).
      destruct (is_fix_struct nfix ds Δ' n) as [rarg|] eqn:recursive; [|reflexivity].
      have positive := is_fix_struct_positive _ _ _ _ _ recursive.
      rw -(MC.context_tags_length _ _ tags).
      rw (check_fixed_prefix_inst _ _ _ _ _ positive) nth_error_map. destruct (nth_error spine rarg); cbn; [|reflexivity].
      now rw -(direct_subterm_spec_inst nfix Δ Δ' σ _ tags).
  - f_equal; [apply IHt1; exact tags|]. rw MC.guard_inst_up_add.
    apply IHt2. cbn. now rw tags.
  - f_equal; [apply IHt1; exact tags|]. rw MC.guard_inst_up_add.
    apply IHt3. cbn. now rw tags.
  - f_equal; [f_equal; [apply IHt1|apply IHt2]; exact tags|]. rw MC.guard_inst_up_add.
    apply IHt3. cbn. now rw tags.
  - f_equal; [apply IHt4; exact tags|]. exact (IHt3 _ _ _ (t4 :: spine) tags).
  - rw forallb_map. eapply All_forallb_eq_forallb; [exact X|]. intros x ih. exact (ih _ _ _ [] tags).
  - rw forallb_map. eapply All_forallb_eq_forallb; [exact X|]. intros x ih. exact (ih _ _ _ [] tags).
  - destruct X as [hpars [hindices [_ hreturn]]].
    f_equal.
    + f_equal.
      * f_equal.
        -- f_equal.
           ++ rw forallb_map. eapply All_forallb_eq_forallb; [exact hpars|]. intros x ih. exact (ih _ _ _ [] tags).
           ++ rw forallb_map. eapply All_forallb_eq_forallb; [exact hindices|]. intros x ih. exact (ih _ _ _ [] tags).
        -- exact (IHt _ _ _ [] tags).
      * rw MC.guard_inst_up_add.
        have ih := hreturn σ (tag_context NotSubterm (pcontext p) ++ Δ)
          (tag_context NotSubterm (pcontext p) ++ Δ') [] ltac:(now rw !map_app tags).
        rw length_app MC.tag_context_length -Nat.add_assoc in ih. exact ih.
    + rw forallb_map. eapply All_forallb_eq_forallb; [exact X0|]. intros br [_ ih]. cbn.
      rw MC.guard_inst_up_add.
      specialize (ih σ (tag_context NotSubterm (bcontext br) ++ Δ)
        (tag_context NotSubterm (bcontext br) ++ Δ') []
        ltac:(now rw !map_app tags)).
      rw length_app MC.tag_context_length -Nat.add_assoc in ih. exact ih.
  - exact (IHt _ _ _ [] tags).
  - rw forallb_map. eapply All_forallb_eq_forallb; [exact X|]. intros d [ht hb]. cbn.
    f_equal; [exact (ht _ _ _ [] tags)|]. rw MC.guard_inst_up_add.
    specialize (hb σ (tag_context NotSubterm (fix_context m) ++ Δ)
      (tag_context NotSubterm (fix_context (map (map_def (inst (up (#|Δ| + nfix) σ))
        (inst (up #|m| (up (#|Δ| + nfix) σ)))) m)) ++ Δ') []
      ltac:(rw !map_app !MC.tag_context_tags !PCUICCases.fix_context_length !length_map tags; reflexivity)).
    rw length_app MC.tag_context_length PCUICCases.fix_context_length -Nat.add_assoc in hb. exact hb.
  - rw forallb_map. eapply All_forallb_eq_forallb; [exact X|]. intros d [ht hb]. cbn.
    f_equal; [exact (ht _ _ _ [] tags)|]. rw MC.guard_inst_up_add.
    specialize (hb σ (tag_context NotSubterm (fix_context m) ++ Δ)
      (tag_context NotSubterm (fix_context (map (map_def (inst (up (#|Δ| + nfix) σ))
        (inst (up #|m| (up (#|Δ| + nfix) σ)))) m)) ++ Δ') []
      ltac:(rw !map_app !MC.tag_context_tags !PCUICCases.fix_context_length !length_map tags; reflexivity)).
    rw length_app MC.tag_context_length PCUICCases.fix_context_length -Nat.add_assoc in hb. exact hb.
  - destruct p as [tag []]; cbn in *; try reflexivity.
    destruct X as [ht [hd hv]]. f_equal; [f_equal|].
    + rw forallb_map. eapply All_forallb_eq_forallb; [exact hv|]. intros x ih. exact (ih _ _ _ [] tags).
    + exact (hd _ _ _ [] tags).
    + exact (ht _ _ _ [] tags).
  - apply IHt. exact tags.
  - apply IHt2. exact tags.
  - apply IHt. exact tags.
Qed.

Lemma check_annotated_body_inst nfix ds nfixed propositional t :
  forall σ Δ Δ' spine, map snd Δ = map snd Δ' ->
  EG.check_annotated_body nfix ds nfixed propositional Δ t spine =
  EG.check_annotated_body nfix ds nfixed propositional Δ' (inst (up (#|Δ| + nfix) σ) t)
    (map (fun entry => (inst (up (#|Δ| + nfix) σ) entry.1, entry.2)) spine).
Proof.
  induction t using term_forall_list_ind; intros σ Δ Δ' spine tags; cbn; try reflexivity.
  - unfold up. destruct (Nat.leb_spec (#|Δ| + nfix) n).
    + rw (MC.is_fix_struct_outside nfix ds Δ n ltac:(right; lia)).
      symmetry. apply check_annotated_body_outside. intros i. right.
      have := MC.context_tags_length _ _ tags. lia.
    + change (EG.check_annotated_body nfix ds nfixed propositional Δ (tRel n) spine =
        EG.check_annotated_body nfix ds nfixed propositional Δ' (tRel n)
          (map (fun entry => (inst (up (#|Δ| + nfix) σ) entry.1, entry.2)) spine)).
      cbn. rw (MC.is_fix_struct_context _ _ _ _ _ tags).
      destruct (is_fix_struct nfix ds Δ' n) as [rarg|] eqn:recursive; [|reflexivity].
      have positive := is_fix_struct_positive _ _ _ _ _ recursive.
      unfold check_recursive_call.
      rw nth_error_map. destruct (nth_error spine rarg) as [[argument sort]|]; cbn; [|reflexivity].
      rw -(MC.context_tags_length _ _ tags).
      rw map_map -(map_map fst (inst (up (#|Δ| + nfix) σ)) spine).
      rw (check_fixed_prefix_inst _ _ _ _ _ positive).
      rw -(direct_subterm_spec_inst nfix Δ Δ' σ _ tags).
      f_equal.
      rewrite firstn_map. induction (firstn (S rarg) spine) as [|[a s] rest ih]; cbn;
        now rewrite ?ih.
  - f_equal; [apply IHt1; exact tags|]. rw MC.guard_inst_up_add.
    apply IHt2. cbn. now rw tags.
  - f_equal.
    + f_equal; [apply IHt1; exact tags|]. rw MC.guard_inst_up_add.
      apply IHt2. cbn. now rw tags.
    + rw MC.guard_inst_up_add. apply IHt3. cbn. now rw tags.
  - f_equal.
    + f_equal.
      * f_equal; [apply IHt1|apply IHt2]; exact tags.
      * rw MC.guard_inst_up_add. apply IHt4. cbn. now rw tags.
    + rw MC.guard_inst_up_add. apply IHt3. cbn. now rw tags.
  - f_equal.
    + f_equal.
      * f_equal; [apply IHt1; exact tags|]. rw MC.guard_inst_up_add.
        apply IHt2. cbn. now rw tags.
      * apply IHt4. exact tags.
    + exact (IHt3 _ _ _ ((t4, sB) :: spine) tags).
  - rw forallb_map. eapply All_forallb_eq_forallb; [exact X|]. intros x ih. exact (ih _ _ _ [] tags).
  - rw forallb_map. eapply All_forallb_eq_forallb; [exact X|]. intros x ih. exact (ih _ _ _ [] tags).
  - destruct X as [hpars [hindices [_ hreturn]]].
    f_equal.
    + f_equal.
      * f_equal.
        -- f_equal.
           ++ rw forallb_map. eapply All_forallb_eq_forallb; [exact hpars|]. intros x ih. exact (ih _ _ _ [] tags).
           ++ rw forallb_map. eapply All_forallb_eq_forallb; [exact hindices|]. intros x ih. exact (ih _ _ _ [] tags).
        -- exact (IHt _ _ _ [] tags).
      * rw MC.guard_inst_up_add.
        have ih := hreturn σ (tag_context NotSubterm (pcontext p) ++ Δ)
          (tag_context NotSubterm (pcontext p) ++ Δ') [] ltac:(now rw !map_app tags).
        rw length_app MC.tag_context_length -Nat.add_assoc in ih. exact ih.
    + rw forallb_map. eapply All_forallb_eq_forallb; [exact X0|]. intros br [_ ih]. cbn.
      rw MC.guard_inst_up_add.
      specialize (ih σ (tag_context NotSubterm (bcontext br) ++ Δ)
        (tag_context NotSubterm (bcontext br) ++ Δ') []
        ltac:(now rw !map_app tags)).
      rw length_app MC.tag_context_length -Nat.add_assoc in ih. exact ih.
  - f_equal; [|exact (IHt _ _ _ [] tags)].
    rw forallb_map. eapply All_forallb_eq_forallb; [eassumption|].
    intros x ih. exact (ih _ _ _ [] tags).
  - rw forallb_map. eapply All_forallb_eq_forallb; [exact X|]. intros d [ht hb]. cbn.
    f_equal; [exact (ht _ _ _ [] tags)|]. rw MC.guard_inst_up_add.
    specialize (hb σ (tag_context NotSubterm (fix_context m) ++ Δ)
      (tag_context NotSubterm (fix_context (map (map_def (inst (up (#|Δ| + nfix) σ))
        (inst (up #|m| (up (#|Δ| + nfix) σ)))) m)) ++ Δ') []
      ltac:(rw !map_app !MC.tag_context_tags !PCUICCases.fix_context_length !length_map tags; reflexivity)).
    rw length_app MC.tag_context_length PCUICCases.fix_context_length -Nat.add_assoc in hb. exact hb.
  - rw forallb_map. eapply All_forallb_eq_forallb; [exact X|]. intros d [ht hb]. cbn.
    f_equal; [exact (ht _ _ _ [] tags)|]. rw MC.guard_inst_up_add.
    specialize (hb σ (tag_context NotSubterm (fix_context m) ++ Δ)
      (tag_context NotSubterm (fix_context (map (map_def (inst (up (#|Δ| + nfix) σ))
        (inst (up #|m| (up (#|Δ| + nfix) σ)))) m)) ++ Δ') []
      ltac:(rw !map_app !MC.tag_context_tags !PCUICCases.fix_context_length !length_map tags; reflexivity)).
    rw length_app MC.tag_context_length PCUICCases.fix_context_length -Nat.add_assoc in hb. exact hb.
  - destruct p as [tag []]; cbn in *; try reflexivity.
    destruct X as [ht [hd hv]]. f_equal; [f_equal|].
    + rw forallb_map. eapply All_forallb_eq_forallb; [exact hv|]. intros x ih. exact (ih _ _ _ [] tags).
    + exact (hd _ _ _ [] tags).
    + exact (ht _ _ _ [] tags).
  - apply IHt. exact tags.
  - f_equal; [apply IHt1|apply IHt2]; exact tags.
  - apply IHt. exact tags.
Qed.

Lemma decompose_case_inst nfix rarg t :
  forall depth Δ Δ' σ ctx info pred scrut branches0,
  depth = #|Δ| -> map snd Δ = map snd Δ' ->
  decompose_fix_body nfix depth rarg Δ t = Some (ctx, tCase info pred scrut branches0) ->
  ∑ ctx', decompose_fix_body nfix depth rarg Δ' (inst (up (depth + nfix) σ) t) =
    Some (ctx', inst (up (#|ctx| + nfix) σ) (tCase info pred scrut branches0)) ×
    (map snd ctx = map snd ctx').
Proof.
  intros depth Δ Δ' σ ctx info pred scrut branches0 size tags decomp.
  destruct (MC.decompose_fix_body_inst nfix depth rarg Δ Δ' σ t ctx
    (tCase info pred scrut branches0) tags decomp) as [ctx' [found same]].
  have len := MC.decompose_fix_body_length _ _ _ _ _ _ _ decomp.
  exists ctx'. split; [|exact same].
  now rw size -len in found.
Qed.

Lemma check_elim_case_inst Σ nfix ds nfixed Δ Δ' σ t :
  map snd Δ = map snd Δ' ->
  EG.check_elim_case Σ nfix ds nfixed Δ t ->
  EG.check_elim_case Σ nfix ds nfixed Δ' (inst (up (#|Δ| + nfix) σ) t).
Proof.
  intros tags. destruct t; cbn; try discriminate. destruct t; cbn; try discriminate.
  move/andP=> [/andP [/andP [/andP [/andP [position index] pars] indices] ret] branches].
  have len := MC.context_tags_length _ _ tags.
  change ((0 <? #|Δ|) = true) in position.
  apply Nat.ltb_lt in position. apply eqb_eq in index.
  assert (frozen : up (#|Δ| + nfix) σ n = tRel n).
  { unfold up. destruct (Nat.leb_spec (#|Δ| + nfix) n); [lia|reflexivity]. }
  rw frozen. cbn. rw -len.
  apply/andP; split; [apply/andP; split; [apply/andP; split; [apply/andP; split; [apply/andP; split|]|]|]|].
  - change ((0 <? #|Δ|) = true). now apply Nat.ltb_lt.
  - now subst n; apply eqb_refl.
  - rw forallb_map. apply forallb_forall. intros x member.
    have hx := proj1 (forallb_forall _ _) pars x member.
    rw -(guard_fix_body_spine_inst nfix ds nfixed x σ Δ Δ' [] tags). exact hx.
  - rw forallb_map. apply forallb_forall. intros x member.
    have hx := proj1 (forallb_forall _ _) indices x member.
    rw -(guard_fix_body_spine_inst nfix ds nfixed x σ Δ Δ' [] tags). exact hx.
  - rw MC.guard_inst_up_add.
    have h := guard_fix_body_spine_inst nfix ds nfixed (preturn p) σ
      (tag_context NotSubterm (pcontext p) ++ Δ)
      (tag_context NotSubterm (pcontext p) ++ Δ') [] ltac:(now rw !map_app tags).
    rw length_app MC.tag_context_length -Nat.add_assoc in h. now rw -h.
  - rw mapi_map. revert branches. eapply MC.forallb_mapi_preserves.
    + apply In_All. intros. exact I.
    + intros br _ k. unfold check_branch. cbn. rw MC.guard_inst_up_add.
      have h := guard_fix_body_spine_inst nfix ds nfixed (bbody br) σ
        (tag_branch_context Σ indn k StrictSubterm (bcontext br) ++ Δ)
        (tag_branch_context Σ indn k StrictSubterm (bcontext br) ++ Δ') []
        ltac:(now rw !map_app tags).
      rw length_app MC.tag_branch_context_length -Nat.add_assoc in h. now rw -h.
Qed.

Lemma check_one_fix_with_prefix_inst Σ nfix ds nfixed ind rarg t σ :
  EG.check_one_fix_with_prefix Σ nfix ds nfixed ind rarg t ->
  EG.check_one_fix_with_prefix Σ nfix ds nfixed ind rarg (inst (up nfix σ) t).
Proof.
  unfold EG.check_one_fix_with_prefix.
  destruct (decompose_fix_body nfix 0 rarg [] t) as [[Δ body]|] eqn:found; [|discriminate].
  destruct body; try discriminate.
  destruct (decompose_case_inst nfix rarg t 0 [] [] σ Δ indn p body brs eq_refl eq_refl found)
    as [Δ' [found' tags]].
  rw found'.
  change ((ci_ind indn == ind) && check_elim_case Σ nfix ds nfixed Δ (tCase indn p body brs) ->
    (ci_ind indn == ind) && check_elim_case Σ nfix ds nfixed Δ'
      (inst (up (#|Δ| + nfix) σ) (tCase indn p body brs))).
  apply MC.andb_preserves; [auto|]. apply check_elim_case_inst. exact tags.
Qed.

End Body.

(** * Fixed and varying arguments *)
Module Prefix.
Module EG := PCUICFixPremGuard.
Import EG.
Import RecursionSyntax.
Set Default Goal Selector "!".


Lemma nl_mkApps t l : nl (mkApps t l) = mkApps (nl t) (map (map_annot_anon nl) l).
Proof. induction l in t |- *; cbn; [reflexivity|]. rw IHl //. Qed.

Lemma nl_lift n k t : nl (lift n k t) = lift n k (nl t).
Proof.
  induction t in n, k |- * using term_forall_list_ind; cbn; try congruence.
  all: try solve [f_equal; solve_all].
  - f_equal; auto.
    + destruct X as (Xpar & Xind & Xret).
      rw /nl_predicate /map_predicate_k /=; f_equal; solve_all; try rw length_map; solve_all.
    + rw !map_map. solve_all. rw /nl_branch /map_branch_k /= ?length_map. f_equal. solve_all.
  - f_equal. rw !map_map length_map. solve_all.
    rw /map_def_anon /map_def /=. f_equal; solve_all.
  - f_equal. rw !map_map length_map. solve_all.
    rw /map_def_anon /map_def /=. f_equal; solve_all.
Qed.

Lemma nl_subst s k t : nl (subst s k t) = subst (map nl s) k (nl t).
Proof.
  induction t in s, k |- * using term_forall_list_ind; cbn; try congruence.
  all: try solve [f_equal; solve_all].
  - destruct (_ <=? _); [|reflexivity].
    rw nth_error_map. destruct nth_error; cbn; [apply nl_lift|]. rw length_map //.
  - f_equal; auto.
    + destruct X as (Xpar & Xind & Xret).
      rw /nl_predicate /map_predicate_k /=; f_equal; solve_all; try rw length_map; solve_all.
    + rw !map_map. solve_all. rw /nl_branch /map_branch_k /= ?length_map. f_equal. solve_all.
  - f_equal. rw !map_map length_map. solve_all.
    rw /map_def_anon /map_def /=. f_equal; solve_all.
  - f_equal. rw !map_map length_map. solve_all.
    rw /map_def_anon /map_def /=. f_equal; solve_all.
Qed.

Lemma nl_subst_instance u t : nl (subst_instance u t) = subst_instance u (nl t).
Proof.
  unfold subst_instance; cbn.
  induction t using term_forall_list_ind; cbn; try congruence.
  all: try solve [f_equal; solve_all].
  - f_equal; auto.
    + destruct X as (Xpar & Xind & Xret).
      rw /nl_predicate /map_predicate /=; f_equal; solve_all.
    + rw !map_map. solve_all. rw /nl_branch /map_branch /=. f_equal. solve_all.
  - f_equal. rw !map_map. solve_all.
    rw /map_def_anon /map_def_su /=. f_equal; solve_all.
  - f_equal. rw !map_map. solve_all.
    rw /map_def_anon /map_def_su /=. f_equal; solve_all.
Qed.

Lemma nl_rename f t : nl (rename f t) = rename f (nl t).
Proof.
  induction t in f |- * using term_forall_list_ind; cbn; try congruence.
  all: try solve [f_equal; solve_all].
  - f_equal; auto.
    + destruct X as (Xpar & Xind & Xret).
      rw /nl_predicate /map_predicate_shift /=; f_equal; solve_all; try rw length_map; solve_all.
    + rw !map_map. solve_all. rw /nl_branch /map_branch_shift /= ?length_map. f_equal. solve_all.
  - f_equal. rw !map_map length_map. solve_all.
    rw /map_def_anon /map_def /=. f_equal; solve_all.
  - f_equal. rw !map_map length_map. solve_all.
    rw /map_def_anon /map_def /=. f_equal; solve_all.
Qed.

Lemma nl_up k σ τ : (forall i, nl (σ i) = τ i) -> forall i, nl (up k σ i) = up k τ i.
Proof.
  intros h i. rw /up. destruct (k <=? i); [|reflexivity]. rw nl_rename h //.
Qed.

Lemma nl_inst_gen σ τ t : (forall i, nl (σ i) = τ i) -> nl (inst σ t) = inst τ (nl t).
Proof.
  induction t in σ, τ |- * using term_forall_list_ind; intros h; cbn; try congruence.
  all: try solve [f_equal; solve_all; eauto using nl_up].
  - f_equal; eauto.
    + destruct X as (Xpar & Xind & Xret).
      rw /nl_predicate /map_predicate_shift /=; f_equal; solve_all; try rw length_map;
        solve_all; eauto using nl_up.
    + rw !map_map. solve_all. rw /nl_branch /map_branch_shift /= ?length_map. f_equal.
      solve_all; eauto using nl_up.
  - f_equal. rw !map_map length_map. solve_all.
    rw /map_def_anon /map_def /=. f_equal; solve_all; eauto using nl_up.
  - f_equal. rw !map_map length_map. solve_all.
    rw /map_def_anon /map_def /=. f_equal; solve_all; eauto using nl_up.
Qed.

Lemma nl_inst σ t : nl (inst σ t) = inst (fun i => nl (σ i)) (nl t).
Proof. now apply nl_inst_gen. Qed.


Lemma prefix_term_rename f t :
  prefix_term (rename f t) = rename f (prefix_term t).
Proof. unfold prefix_term. now rw annotation_skeleton_rename nl_rename. Qed.

Lemma prefix_term_instance u t :
  prefix_term (subst_instance u t) = subst_instance u (prefix_term t).
Proof. unfold prefix_term. now rw annotation_skeleton_subst_instance nl_subst_instance. Qed.

Lemma prefix_term_idempotent t :
  prefix_term (prefix_term t) = prefix_term t.
Proof.
  unfold prefix_term.
  induction t using term_forall_list_ind; cbn in *;
    autorewrite with map; unfold map_def, map_def_su, map_def_anon in *; cbn in *;
    autorewrite with map; unfold nl_predicate, nl_branch, erased_context, map_decl_anon;
    autorewrite with map; cbn; solve_all; try easy;
    repeat progress (f_equal; solve_all).
Qed.

Lemma prefix_term_inst σ t :
  prefix_term (inst σ t) = inst (fun i => prefix_term (σ i)) (prefix_term t).
Proof. unfold prefix_term. now rw annotation_skeleton_inst nl_inst. Qed.

Lemma prefix_term_inst_absorb σ t :
  prefix_term (inst σ (prefix_term t)) = prefix_term (inst σ t).
Proof. now rw !prefix_term_inst prefix_term_idempotent. Qed.

Import PCUICInstDef PCUICUnivSubstitutionConv.

Lemma up_inst_lift n σ t :
  inst (up n σ) (lift0 n t) = lift0 n (inst σ t).
Proof.
  rw !lift0_rename !rename_inst !inst_assoc. apply inst_ext. intros j.
  unfold up, rshiftk, ren, subst_compose. cbn.
  rw (proj2 (Nat.leb_le n (n + j)) ltac:(lia)).
  replace (n + j - n) with j by lia. apply rename_inst.
Qed.

Lemma lower_lift n t :
  rename (fun i => i - n) (lift0 n t) = t.
Proof.
  rw lift0_rename rename_compose.
  transitivity (rename Datatypes.id t); [|apply rename_ren_id].
  apply rename_ext. intros i. change (n + i - n = i). lia.
Qed.

Lemma varying_terms_inst n k σ : n <= k ->
  map (inst (up k σ)) (map tRel (List.rev (seq 0 n))) =
  map tRel (List.rev (seq 0 n)).
Proof.
  intros bound. rw map_map. apply map_ext_in. intros j member.
  apply in_rev in member. apply in_seq in member.
  cbn [inst]. unfold up. rw (proj2 (Nat.leb_gt k j) ltac:(lia)). reflexivity.
Qed.

Lemma inst_context_skipn σ n tele :
  skipn n (inst_context σ tele) = inst_context σ (skipn n tele).
Proof.
  induction tele in n |- *; destruct n; try reflexivity.
  rw inst_context_snoc0. cbn [skipn]. apply IHtele.
Qed.

Lemma prefix_term_up n σ i :
  prefix_term (up n σ i) = up n (fun i => prefix_term (σ i)) i.
Proof. unfold up. destruct Nat.leb; [apply prefix_term_rename|reflexivity]. Qed.

Lemma normalize_prefix_context_inst σ tele :
  map (map_decl_anon prefix_term) (inst_context σ tele) =
  inst_context (fun i => prefix_term (σ i)) (map (map_decl_anon prefix_term) tele).
Proof.
  have comm k t :
    prefix_term (inst (up k σ) t) =
    inst (up k (fun i => prefix_term (σ i))) (prefix_term t).
  { rw prefix_term_inst. apply inst_ext; intros i; apply prefix_term_up. }
  have comm' k t : prefix_term (inst (Upn k σ) t) =
    inst (Upn k (fun i => prefix_term (σ i))) (prefix_term t).
  { now rw -!up_Upn. }
  induction tele as [|d tele IH]; cbn [map]; [reflexivity|].
  rw !inst_context_snoc0. unfold snoc. cbn [map]. rw IH length_map.
  f_equal. destruct d as [na [b|] A s]; unfold map_decl, map_decl_anon; cbn.
  all: unfold prefix_term in comm' |- *.
  all: now rw !comm'.
Qed.

Definition inst_prefix σ (prefix : fixpoint_prefix) :=
  {| prefix_nfixed := prefix.(prefix_nfixed);
     prefix_fixed := inst_context (fun i => prefix_term (σ i)) prefix.(prefix_fixed);
     prefix_uniform := map (inst (up prefix.(prefix_nfixed)
       (fun i => prefix_term (σ i)))) prefix.(prefix_uniform) |}.

Lemma read_prefix_data_inst npars nuniform nindices rarg tele args prefix σ :
  read_prefix_data npars nuniform nindices rarg tele args = Some prefix ->
  read_prefix_data npars nuniform nindices rarg
    (inst_context σ tele) (map (inst (up rarg σ)) args) =
  Some (inst_prefix σ prefix).
Proof.
  unfold read_prefix_data, inst_prefix.
  set nv := npars - nuniform + nindices.
  destruct (_ && _ && _ && _) eqn:ok; [|discriminate].
  move/andP: ok => [/andP [/andP [hr hlen] hvary] huniform].
  apply eqb_eq in hvary. apply eqb_eq in huniform. apply Nat.leb_le in hr.
  intros [= <-]. cbn [prefix_nfixed prefix_fixed prefix_uniform].
  rw length_map firstn_map skipn_map.
  have protected : map (inst (up rarg σ)) (map tRel (List.rev (seq 0 nv))) =
    map tRel (List.rev (seq 0 nv)) by now apply varying_terms_inst.
  rw hvary protected eqb_refl hlen (proj2 (Nat.leb_le _ _) hr).
  set low := map _ (firstn nuniform args) in huniform.
  have up_nv : forall i, up rarg σ i = up nv (up (rarg - nv) σ) i.
  { intros i. rw up_up. replace (nv + (rarg - nv)) with rarg by lia. reflexivity. }
  have uniforms : map (inst (up rarg σ)) (firstn nuniform args) =
    map (lift0 nv) (map (inst (up (rarg - nv) σ)) low).
  { rw -huniform !map_map. apply map_ext. intro t.
    rw (inst_ext _ _ up_nv) up_inst_lift. reflexivity. }
  rw uniforms.
  have lowered_again xs :
    map (rename (fun i => i - nv)) (map (lift0 nv) xs) = xs.
  { rw map_map. induction xs as [|x xs IH]; cbn; [reflexivity|].
    now rw lower_lift IH. }
  rw lowered_again eqb_refl inst_context_skipn normalize_prefix_context_inst.
  cbn [andb].
  f_equal. f_equal. rw !map_map. apply map_ext. intro t.
  rw prefix_term_inst. apply inst_ext; intros i; apply prefix_term_up.
Qed.

Lemma prefix_inductive_view_inst domain σ ind u args :
  view_appplied_tInd domain = Some (ind, u, args) ->
  view_appplied_tInd (inst σ domain) = Some (ind, u, map (inst σ) args).
Proof.
  induction domain in args |- *; cbn; try discriminate.
  - destruct (view_appplied_tInd domain3) as [[[j v] head_args]|] eqn:head;
      cbn; [|discriminate].
    intros [= <- <- <-]. rw (IHdomain3 _ eq_refl) map_app. reflexivity.
  - now intros [= <- <- <-].
Qed.

Lemma strip_prods_inst n ty tele tail σ :
  strip_prods n ty = Some (tele, tail) ->
  strip_prods n (inst σ ty) = Some (inst_context σ tele, inst (up n σ) tail) /\
  #|tele| = n.
Proof.
  induction n in ty, tele, tail, σ |- *.
  - cbn [strip_prods]. intros [= <- <-]. split; [|reflexivity].
    cbn [inst_context]. f_equal. f_equal.
    apply inst_ext. unfold up. cbn. intros i. now rw Nat.sub_0_r rename_ren_id.
  - induction ty in tele, tail, σ |- *; cbn [strip_prods strip_up inst obind];
      try discriminate; auto.
    all: try solve [apply IHty].
    destruct (strip_prods n ty2) as [[inner result]|] eqn:found; [|discriminate].
    intros [= <- <-]. destruct (IHn _ _ _ (up 1 σ) found) as [ih len].
    change (match strip_prods n (inst (up 1 σ) ty2) with
      | Some (a, b) => Some (a ++ [vass na sA (inst σ ty1)], b)
      | None => None end =
      Some (inst_context σ (inner ++ [vass na sA ty1]), inst (up (S n) σ) result) /\
      #|inner ++ [vass na sA ty1]| = S n).
    rw ih length_app len. split; [|simpl; lia].
    f_equal. f_equal.
    + (* The outer binder stays at depth zero in the transported context. *)
      unfold inst_context. rw fold_context_k_app. cbn.
      apply (f_equal2 (@app context_decl)).
      * apply fold_context_k_ext. intros i t.
        rw -!up_Upn. apply inst_ext. intros j.
        now rw up_up Nat.add_comm.
      * unfold map_decl. cbn. now rw Upn_0.
    + apply inst_ext. intros j. now rw up_up Nat.add_1_r.
Qed.

Lemma structural_type_view_inst r ty tele ind u args σ :
  structural_type_view r ty = Some (tele, ind, u, args) ->
  structural_type_view r (inst σ ty) =
  Some (inst_context σ tele, ind, u, map (inst (up r σ)) args).
Proof.
  unfold structural_type_view.
  destruct (strip_prods r ty) as [[tele' tail]|] eqn:found; cbn; [|discriminate].
  destruct tail; try discriminate.
  destruct (view_appplied_tInd tail1) as [[[ind' u'] args']|] eqn:view;
    cbn; [|discriminate].
  intros [= <- <- <- <-]. cbn [option_map].
  rw (proj1 (strip_prods_inst _ _ _ _ σ found)).
  cbn. now rw (prefix_inductive_view_inst _ _ _ _ _ view).
Qed.

Lemma structural_view_inst def tele ind u args σ body :
  structural_view def = Some (tele, ind, u, args) ->
  structural_view (map_def (inst σ) body def) =
  Some (inst_context (fun i => nl (σ i)) tele, ind, u,
    map (inst (up def.(rarg) (fun i => nl (σ i)))) args).
Proof.
  unfold structural_view. cbn [map_def map_def_su dtype rarg].
  rw nl_inst. apply structural_type_view_inst.
Qed.

Lemma read_prefix_inst mib component kn def tele ind u args prefix σ body :
  structural_view def = Some (tele, ind, u, args) ->
  read_prefix mib component kn def = Some (ind, u, prefix) ->
  read_prefix mib component kn (map_def (inst σ) body def) =
  Some (ind, u, inst_prefix (fun i => nl (σ i)) prefix).
Proof.
  unfold read_prefix. intros view.
  rw view (structural_view_inst _ _ _ _ _ σ body view).
  cbn [obind Option.bind map_def map_def_su rarg].
  destruct (read_prefix_data _ _ _ _ tele args) eqn:ok; [|discriminate].
  intros [= <-]. now rw (read_prefix_data_inst _ _ _ _ _ _ _ _ ok).
Qed.

Lemma recover_fixpoint_block_inst Σ def defs kn mib u prefix σ body rest :
  recover_fixpoint_block Σ (def :: defs) = Some (kn, mib, u, prefix) ->
  recover_fixpoint_block Σ (map_def (inst σ) body def :: rest) =
  Some (kn, mib, u, inst_prefix (fun i => nl (σ i)) prefix).
Proof.
  unfold recover_fixpoint_block.
  destruct (structural_view def) as [[[[tele ind] ui] args]|] eqn:view; [|discriminate].
  cbn [option_map]. rw (structural_view_inst _ _ _ _ _ σ body view).
  destruct (lookup_env Σ (inductive_mind ind)) as [[constant|found]|]; try discriminate.
  destruct (nth_error found.(ind_bodies) 0) as [component|]; [|discriminate].
  destruct component.(ind_kelim); [|discriminate].
  destruct (read_prefix found component (inductive_mind ind) def)
    as [[[ind' u'] prefix']|] eqn:prefix_at; [|discriminate].
  have same : ind' = ind /\ u' = ui.
  { unfold read_prefix in prefix_at. rw view in prefix_at.
    cbn beta iota zeta in prefix_at.
    destruct (read_prefix_data _ _ _ _ _ _); [now injection prefix_at|discriminate]. }
  destruct same as [-> ->]. intros [= <- <- <- <-]. cbn [option_map].
  now rw (read_prefix_inst _ _ _ _ _ _ _ _ _ σ body view prefix_at).
Qed.

Lemma check_fixpoint_prefix_inst mib component kn u prefix i def σ body :
  check_fixpoint_prefix mib component kn u prefix i def ->
  check_fixpoint_prefix mib component kn u
    (inst_prefix (fun i => nl (σ i)) prefix) i (map_def (inst σ) body def).
Proof.
  unfold check_fixpoint_prefix.
  destruct (read_prefix mib component kn def)
    as [[[ind u'] prefix']|] eqn:prefix_at; [|discriminate].
  move/andP=> [/andP [/andP [/andP [hin hui] hn] hf] hp].
  apply eqb_eq in hin; apply eqb_eq in hui; apply eqb_eq in hn;
    apply eqb_eq in hf; apply eqb_eq in hp.
  have view : exists tele args, structural_view def = Some (tele, ind, u', args).
  { unfold read_prefix in prefix_at.
    destruct (structural_view def) as [[[[tele j] v] args]|] eqn:st; [|discriminate].
    cbn beta iota zeta in prefix_at.
    destruct (read_prefix_data _ _ _ _ _ _); [injection prefix_at as -> -> _|discriminate].
    eauto. }
  destruct view as [tele [args view]].
  rw (read_prefix_inst _ _ _ _ _ _ _ _ _ σ body view prefix_at) hin hui !eqb_refl.
  destruct prefix as [n fixed uniform], prefix' as [n' fixed' uniform']; cbn in *.
  now subst n' fixed' uniform'; rw !eqb_refl.
Qed.

Lemma prefix_inductive_view_instance domain v :
  view_appplied_tInd (subst_instance v domain) =
  option_map (fun '(ind, u, args) =>
    (ind, subst_instance v u, map (subst_instance v) args))
    (view_appplied_tInd domain).
Proof.
  induction domain; cbn; try reflexivity.
  rw IHdomain3. destruct (view_appplied_tInd domain3) as [[[ind u] args]|];
    cbn; [now rw map_app|reflexivity].
Qed.

Lemma strip_prods_instance n ty v :
  strip_prods n (subst_instance v ty) =
  option_map (fun '(tele, tail) => (subst_instance v tele, subst_instance v tail))
    (strip_prods n ty).
Proof.
  induction n in ty |- *; [reflexivity|].
  induction ty; cbn [strip_prods strip_up subst_instance subst_instance_constr obind];
    try reflexivity; auto.
  rw IHn. destruct (strip_prods n ty2) as [[tele tail]|]; [|reflexivity].
  cbn [obind option_map]. now rw subst_instance_app_ctx.
Qed.

Lemma structural_view_instance def v :
  structural_view (map_def_su (subst_instance_sort v) (subst_instance v) (subst_instance v) def) =
  option_map (fun '(tele, ind, u, args) =>
    (subst_instance v tele, ind, subst_instance v u, map (subst_instance v) args))
    (structural_view def).
Proof.
  unfold structural_view, structural_type_view. cbn [map_def_su dtype rarg].
  rw nl_subst_instance strip_prods_instance.
  destruct (strip_prods def.(rarg) (nl def.(dtype))) as [[tele tail]|]; cbn beta iota zeta;
    [|reflexivity].
  destruct tail; try reflexivity.
  cbn [option_map subst_instance subst_instance_constr].
  rw prefix_inductive_view_instance.
  now destruct (view_appplied_tInd tail1) as [[[ind u] args]|].
Qed.

Lemma normalize_prefix_context_instance v tele :
  map (map_decl_anon prefix_term) (subst_instance v (tele : context)) =
  subst_instance v (map (map_decl_anon prefix_term) tele).
Proof.
  change (map (map_decl_anon prefix_term) (map (subst_instance v) tele) =
          map (subst_instance v) (map (map_decl_anon prefix_term) tele)).
  rw !map_map.
  apply map_ext. intros [na [b|] A s].
  - change ({| decl_name := anonymize na;
             decl_body := Some (prefix_term (subst_instance v b));
             decl_type := prefix_term (subst_instance v A);
             decl_sort := subst_instance_sort v s |} =
            {| decl_name := anonymize na;
             decl_body := Some (subst_instance v (prefix_term b));
             decl_type := subst_instance v (prefix_term A);
             decl_sort := subst_instance_sort v s |}).
    now rw !prefix_term_instance.
  - change ({| decl_name := anonymize na; decl_body := None;
             decl_type := prefix_term (subst_instance v A);
             decl_sort := subst_instance_sort v s |} =
            {| decl_name := anonymize na; decl_body := None;
             decl_type := subst_instance v (prefix_term A);
             decl_sort := subst_instance_sort v s |}).
    now rw prefix_term_instance.
Qed.

Definition subst_instance_prefix v (prefix : fixpoint_prefix) :=
  {| prefix_nfixed := prefix.(prefix_nfixed);
     prefix_fixed := subst_instance v prefix.(prefix_fixed);
     prefix_uniform := map (subst_instance v) prefix.(prefix_uniform) |}.

Lemma read_prefix_data_instance npars nuniform nindices rarg tele args prefix v :
  read_prefix_data npars nuniform nindices rarg tele args = Some prefix ->
  read_prefix_data npars nuniform nindices rarg (subst_instance v tele)
    (map (subst_instance v) args) = Some (subst_instance_prefix v prefix).
Proof.
  unfold read_prefix_data, subst_instance_prefix.
  set nv := npars - nuniform + nindices.
  destruct (_ && _ && _ && _) eqn:ok; [|discriminate].
  move/andP: ok => [/andP [/andP [hr hlen] hvary] huniform].
  apply eqb_eq in hvary. apply eqb_eq in huniform.
  intros [= <-]. cbn [prefix_nfixed prefix_fixed prefix_uniform].
  rw length_map hlen hr firstn_map skipn_map hvary.
  have vars : map (subst_instance v) (map tRel (List.rev (seq 0 nv))) =
    map tRel (List.rev (seq 0 nv)).
  { now rw map_map. }
  rw vars eqb_refl. cbn [andb].
  set low := map _ (firstn nuniform args) in huniform.
  have lowered : map (rename (fun i => i - nv))
      (map (subst_instance v) (firstn nuniform args)) = map (subst_instance v) low.
  { unfold low. rw !map_map. apply map_ext. intros t. apply rename_subst_instance. }
  rw lowered. have lifted : map (lift0 nv) (map (subst_instance v) low) =
      map (subst_instance v) (map (lift0 nv) low).
  { rw !map_map. apply map_ext. intros t. symmetry. apply subst_instance_lift. }
  rw lifted huniform eqb_refl. cbn [andb].
  have ctx : skipn nv (subst_instance v (tele : context)) =
    subst_instance v (skipn nv tele).
  { change (skipn nv (map (subst_instance v) tele) = map (subst_instance v) (skipn nv tele)).
    now rw map_skipn. }
  rw ctx normalize_prefix_context_instance. f_equal. f_equal.
  rw !map_map. apply map_ext. intro t. apply prefix_term_instance.
Qed.


Lemma read_prefix_instance mib component kn def ind u prefix v :
  read_prefix mib component kn def = Some (ind, u, prefix) ->
  read_prefix mib component kn
    (map_def_su (subst_instance_sort v) (subst_instance v) (subst_instance v) def) =
  Some (ind, subst_instance v u, subst_instance_prefix v prefix).
Proof.
  unfold read_prefix. rw structural_view_instance.
  destruct (structural_view def) as [[[[tele j] i] args]|]; [|discriminate].
  cbn beta iota zeta.
  destruct (read_prefix_data _ _ _ _ tele args) eqn:ok; [|discriminate].
  intros [= <- <- <-]. cbn [option_map map_def_su rarg].
  now rw (read_prefix_data_instance _ _ _ _ _ _ _ v ok).
Qed.

Lemma recover_fixpoint_block_instance Σ def defs kn mib u prefix v rest :
  recover_fixpoint_block Σ (def :: defs) = Some (kn, mib, u, prefix) ->
  recover_fixpoint_block Σ
    (map_def_su (subst_instance_sort v) (subst_instance v) (subst_instance v) def :: rest) =
  Some (kn, mib, subst_instance v u, subst_instance_prefix v prefix).
Proof.
  unfold recover_fixpoint_block. rw structural_view_instance.
  destruct (structural_view def) as [[[[tele ind] ui] args]|]; [|discriminate].
  cbn [option_map].
  destruct (lookup_env Σ (inductive_mind ind)) as [[constant|found]|]; try discriminate.
  destruct (nth_error found.(ind_bodies) 0) as [component|]; [|discriminate].
  destruct component.(ind_kelim); [|discriminate].
  destruct (read_prefix found component (inductive_mind ind) def)
    as [[[ind' u'] prefix']|] eqn:prefix_at; [|discriminate].
  intros [= <- <- <- <-]. cbn [option_map].
  now rw (read_prefix_instance _ _ _ _ _ _ _ v prefix_at).
Qed.

Lemma check_fixpoint_prefix_instance mib component kn u prefix i def v :
  check_fixpoint_prefix mib component kn u prefix i def ->
  check_fixpoint_prefix mib component kn (subst_instance v u)
    (subst_instance_prefix v prefix) i
    (map_def_su (subst_instance_sort v) (subst_instance v) (subst_instance v) def).
Proof.
  unfold check_fixpoint_prefix.
  destruct (read_prefix mib component kn def)
    as [[[ind u'] prefix']|] eqn:prefix_at; [|discriminate].
  move/andP=> [/andP [/andP [/andP [hin hui] hn] hf] hp].
  apply eqb_eq in hin; apply eqb_eq in hui; apply eqb_eq in hn;
    apply eqb_eq in hf; apply eqb_eq in hp.
  rw (read_prefix_instance _ _ _ _ _ _ _ v prefix_at) hin hui !eqb_refl.
  destruct prefix as [n fixed uniform], prefix' as [n' fixed' uniform']; cbn in *.
  now subst n' fixed' uniform'; rw !eqb_refl.
Qed.
End Prefix.

Module AnnotationScopes.
Lemma annotation_vars_ext mode (p q : nat -> bool) t :
  p ≐1 q ->
  annotation_free_vars mode p t = annotation_free_vars mode q t.
Proof.
  revert mode p q.
  induction t using PCUICInduction.term_forall_list_ind; simpl => //; intros mode ? ? H; try solve [destruct mode; auto];
    unfold test_def;
    rw ?forallb_map; try eapply All_forallb_eq_forallb; tea; eauto 2.
  (* Each binder node has exactly one field under its binder, and the
     predicate there is [shiftnP 1]. *)
  1-4: (repeat (match goal with
        | ih : forall (m : bool) p q, p ≐1 q -> annotation_free_vars m p ?u = annotation_free_vars m q ?u
          |- annotation_free_vars ?m _ ?u = annotation_free_vars ?m _ ?u => apply ih; (assumption || now rw H)
        | |- _ && _ = _ && _ => f_equal
        end)).
  - destruct X as [hpars [hinds [? hret]]]. red in X0.
    f_equal.
    * f_equal; (eapply All_forallb_eq_forallb; tea; intros x hx; now apply hx).
    * f_equal; [eapply hret; rw H //|].
      f_equal; [eapply IHt; rw H //|].
        eapply All_forallb_eq_forallb; tea. intros.
        destruct X.
        eapply e; rw H //.
  - f_equal; [|now apply IHt].
    eapply All_forallb_eq_forallb; tea; intros x hx; now apply hx.
  - simpl; intuition auto. f_equal; eauto 2.
    eapply b; rw H //.
  - simpl; intuition auto. f_equal; eauto 2.
    eapply b; rw H //.
  - solve_all.
  - f_equal; eauto.
Qed.


#[local] Instance annotation_vars_proper mode :
  Proper (`≐1` ==> Logic.eq ==> Logic.eq) (annotation_free_vars mode).
Proof. intros f g Hfg ? ? ->. now apply annotation_vars_ext. Qed.

#[local] Instance annotation_vars_proper_pointwise mode :
  Proper (`≐1` ==> `≐1`) (annotation_free_vars mode).
Proof. intros f g Hfg x. now apply annotation_vars_ext. Qed.

Lemma annotation_vars_rename mode P f t :
  annotation_free_vars mode P (rename f t) = annotation_free_vars mode (P ∘ f) t.
Proof.
  induction t in mode, P, f |- * using term_forall_list_ind.

  all: cbn => //.
  all: try solve [now rw ?IHt ?IHt1 ?IHt2 ?IHt3 ?IHt4 ?shiftnP_shiftn].

  - erewrite forallb_map, All_forallb_eq_forallb ; tea.
    all: eauto.
  (* Each annotated node puts one field under its binder, so one [shiftnP_shiftn]
     serves for all of them; a let and an application carry four terms. *)
  (* The arguments of the two saturated nodes, walked like an evar's. *)
  - erewrite forallb_map, All_forallb_eq_forallb ; tea.
    all: eauto.
  - erewrite forallb_map, All_forallb_eq_forallb ; tea.
    all: eauto.
  - destruct X as (IHpar&IHind&ctx&IHret).
    f_equal.
    1: f_equal; erewrite forallb_map, All_forallb_eq_forallb ; tea ; eauto.
    f_equal.
    1: by rw IHret shiftnP_shiftn.
    f_equal.
    1: auto.
    erewrite forallb_map, All_forallb_eq_forallb ; tea.
    1: reflexivity.
    intros b [].
    by rw /PCUICSigmaCalculus.rename_branch /= e shiftnP_shiftn.
  (* A projection's parameters, then its scrutinee. *)
  - f_equal.
    + erewrite forallb_map, All_forallb_eq_forallb ; tea. all: eauto.
    + auto.
  - erewrite forallb_map, All_forallb_eq_forallb ; tea.
    1: reflexivity.
    intros ? [? ebod].
    rw /test_def /=.
    f_equal.
    1: auto.
    by rw length_map ebod shiftnP_shiftn.
  - erewrite forallb_map, All_forallb_eq_forallb ; tea.
    1: reflexivity.
    intros ? [? ebod].
    rw /test_def /=.
    f_equal.
    1: auto.
    by rw length_map ebod shiftnP_shiftn.
  - solve_all.
Qed.

Lemma annotation_vars_instance mode {p u t} : annotation_free_vars mode p (subst_instance u t) = annotation_free_vars mode p t.
Proof.
  rw /subst_instance /=. revert t mode p.
  apply: term_forall_list_ind; simpl => //; intros.
  all:try (rtoProp; now rw -?IHt1 -?IHt2 -?IHt3).
  - rw forallb_map. eapply All_forallb_eq_forallb; eauto.
  (* The arguments of the two fully applied nodes. *)
  - rw forallb_map. eapply All_forallb_eq_forallb; eauto.
  - rw forallb_map. eapply All_forallb_eq_forallb; eauto.
  - rw !forallb_map /=; len.
    destruct X as (hpar & hind & hctx & hret).
    f_equal; [f_equal|].
    1-2: (eapply All_forallb_eq_forallb; tea; intros x hx; now rw hx).
    rw hret H. len.
    do 2 f_equal. red in X0.
    eapply All_forallb_eq_forallb; tea; intros x [hx hb]. now rw hb.
  - rw forallb_map. f_equal; [|now apply H].
    eapply All_forallb_eq_forallb; tea; intros x hx; now rw hx.
  - unfold test_def. solve_all.
  - unfold test_def; solve_all.
  - solve_all.
Qed.

Lemma annotation_vars_all t : forall mode, annotation_free_vars mode xpredT t = true.
Proof.
  induction t using term_forall_list_ind; intros mode; cbn; try solve [destruct mode; reflexivity];
    rw ?shiftnP_xpredT ?IHt ?IHt1 ?IHt2 ?IHt3 ?IHt4; try reflexivity.
  all: try solve [apply All_forallb; eapply All_impl; [exact X|]; intros x hx; apply hx].
  - destruct X as [hp [hi [_ hr]]]. rw hr.
    repeat (apply/andP; split); try reflexivity.
    + apply All_forallb; eapply All_impl; [eassumption|]; intros x hx; apply hx.
    + apply All_forallb; eapply All_impl; [eassumption|]; intros x hx; apply hx.
    + apply All_forallb. eapply All_impl; [exact X0|].
      intros br [_ hb]. cbn. now rw shiftnP_xpredT hb.
  - rw andb_true_r. apply All_forallb; eapply All_impl; [eassumption|]; intros x hx; apply hx.
  - apply All_forallb; eapply All_impl; [exact X|];
    intros d [ht hb]; unfold test_def; now rw shiftnP_xpredT ht hb.
  - apply All_forallb; eapply All_impl; [exact X|];
    intros d [ht hb]; unfold test_def; now rw shiftnP_xpredT ht hb.
  - destruct p as [tag []]; cbn in *; try reflexivity.
    destruct X as [ht [hd hv]]. rw ht hd !andb_true_r. apply All_forallb; eapply All_impl; [eassumption|]; intros x hx; apply hx.
Qed.

Lemma annotation_vars_names Σ cu cs t :
  forall mode P napp t', eq_term_upto_univ_napp Σ cu cs napp t t' ->
  annotation_free_vars mode P t = annotation_free_vars mode P t'.
Proof.
  induction t using term_forall_list_ind; intros mode P napp t' eqt;
    inversion eqt; subst; cbn; try reflexivity.
  all: try solve [repeat first [solve [eauto] | progress f_equal]].
  all: try solve [apply All2_forallb_eq;
    match goal with ih : All _ ?args, h : All2 _ ?args _ |- _ =>
      eapply All2_All_mix_left in h; [|exact ih]; eapply All2_impl; [exact h|] end;
    intros x y [ih h]; eapply ih; eauto].
  - destruct X as [hpars [hindices [_ hreturn]]].
    destruct X1 as [epars [eindices [_ [_ [ectx ereturn]]]]].
    have lenpars := All2_length epars. have lenctx := All2_length ectx.
    rw (IHt _ _ _ _ X2) lenctx
      (hreturn _ _ _ _ ereturn).
    have ep : forallb (annotation_free_vars mode P) (pparams p) = forallb (annotation_free_vars mode P) (pparams p').
    { apply All2_forallb_eq. eapply All2_All_mix_left in epars; [|exact hpars].
      eapply All2_impl; [exact epars|]. intros x y [ih h]. eapply ih; eauto. }
    have ei : forallb (annotation_free_vars mode P) (pindices p) = forallb (annotation_free_vars mode P) (pindices p').
    { apply All2_forallb_eq. eapply All2_All_mix_left in eindices; [|exact hindices].
      eapply All2_impl; [exact eindices|]. intros x y [ih h]. eapply ih; eauto. }
    rw ep ei. do 3 f_equal. apply All2_forallb_eq.
    eapply All2_All_mix_left in X3; [|exact X0].
    eapply All2_impl; [exact X3|]. intros x y [[_ ih] [ctx body]].
    rw (All2_length ctx). eapply ih; eauto.
  - f_equal.
    + apply All2_forallb_eq.
      match goal with h : All2 _ pars _ |- _ =>
        eapply All2_All_mix_left in h; [|exact X]; eapply All2_impl; [exact h|] end.
      intros x y [ih h]. eapply ih; eauto.
    + eapply IHt; eauto.
  - match goal with h : eq_mfixpoint _ _ _ _ |- _ => rename h into hm end.
    have len := All2_length hm. apply All2_forallb_eq.
    eapply All2_All_mix_left in hm; [|exact X].
    eapply All2_impl; [exact hm|]. intros x y [[ht hb] [et [eb _]]].
    unfold test_def. rw len. f_equal; [eapply ht|eapply hb]; eauto.
  - match goal with h : eq_mfixpoint _ _ _ _ |- _ => rename h into hm end.
    have len := All2_length hm. apply All2_forallb_eq.
    eapply All2_All_mix_left in hm; [|exact X].
    eapply All2_impl; [exact hm|]. intros x y [[ht hb] [et [eb _]]].
    unfold test_def. rw len. f_equal; [eapply ht|eapply hb]; eauto.
  - match goal with h : onPrims _ _ _ _ |- _ => inversion h; subst end.
    all: cbn in X |- *; try reflexivity.
    destruct X as [ht [hd hv]]. f_equal; [f_equal|].
    + apply All2_forallb_eq. eapply All2_All_mix_left in X3; [|exact hv].
      eapply All2_impl; [exact X3|]. intros x y [ih h]. eapply ih; eauto.
    + eapply hd; eauto.
    + eapply ht; eauto.
Qed.

Lemma annotation_vars_up (P Q : nat -> bool) n σ :
  (forall mode i, (if mode then Q i else true) -> annotation_free_vars mode P (σ i)) ->
  forall (mode : bool) i, (if mode then shiftnP n Q i else true) ->
  annotation_free_vars mode (shiftnP n P) (up n σ i).
Proof.
  intros h mode i. unfold up.
  destruct (Nat.leb_spec0 n i) as [above|below].
  - rewrite annotation_vars_rename.
    erewrite annotation_vars_ext; [|now eapply addnP_shiftnP].
    destruct mode; cbn; [|intros _; exact (h false _ eq_refl)].
    unfold shiftnP. move/orP=> [/Nat.ltb_lt ?|ok]; [lia|exact (h true _ ok)].
  - destruct mode; cbn; [|reflexivity].
    unfold shiftnP. have lt : (i <? n) = true by (apply Nat.ltb_lt; lia). now rw lt.
Qed.

Lemma annotation_vars_inst (P Q : nat -> bool) σ t :
  (forall (mode : bool) i, (if mode then Q i else true) ->
    annotation_free_vars mode P (σ i)) ->
  forall mode, annotation_free_vars mode Q t ->
  annotation_free_vars mode P (inst σ t).
Proof.
  intros subst_checks.
  induction t in P, Q, σ, subst_checks |- * using term_forall_list_ind;
    intros mode accepted; cbn in *; try easy.
  10-11: unfold test_def in accepted |- *.
  all: solve [apply subst_checks; assumption |
             solve_all; eauto using annotation_vars_up].
Qed.


End AnnotationScopes.

Lemma fixpoint_annotations_free_raise defs defs' :
  raised_mfix defs defs' ->
  fixpoint_annotations_free defs = fixpoint_annotations_free defs'.
Proof.
  intros h. unfold fixpoint_annotations_free.
  have sizes : #|defs| = #|defs'| by now apply Forall2_length in h.
  rw -sizes. generalize #|defs| as count.
  induction h as [|d d' ds ds' [->|[upper ->]] h ih]; intro count; cbn; now rw ?ih.
Qed.

Lemma fixpoint_annotations_free_instance defs u :
  fixpoint_annotations_free (subst_instance_mfix defs u) = fixpoint_annotations_free defs.
Proof.
  unfold fixpoint_annotations_free, subst_instance_mfix. rw length_map forallb_map.
  apply forallb_ext. intro d. cbn. apply AnnotationScopes.annotation_vars_instance.
Qed.

Lemma fixpoint_annotations_free_inst defs σ :
  fixpoint_annotations_free defs -> fixpoint_annotations_free (inst_mfix defs σ).
Proof.
  unfold fixpoint_annotations_free, inst_mfix.
  rw length_map forallb_map. move/forallb_forall=> checks. apply forallb_forall.
  intros d atd. cbn.
  eapply AnnotationScopes.annotation_vars_inst; [|exact (checks _ atd)].
  intros mode i accepted. unfold up.
  destruct (Nat.leb_spec0 #|defs| i) as [above|below].
  - rw AnnotationScopes.annotation_vars_rename.
    erewrite AnnotationScopes.annotation_vars_ext with (q := xpredT).
    + apply AnnotationScopes.annotation_vars_all.
    + intro j. unfold Basics.compose, ren. cbn.
      apply Nat.leb_le. lia.
  - now destruct mode.
Qed.

Lemma fixpoint_annotations_free_names defs defs' i :
  upto_names (tFix defs i) (tFix defs' i) ->
  fixpoint_annotations_free defs = fixpoint_annotations_free defs'.
Proof.
  intros h. depelim h. unfold fixpoint_annotations_free.
  match goal with H : eq_mfixpoint _ _ _ _ |- _ =>
    unfold eq_mfixpoint in H;
    rw -(All2_length H);
    apply All2_forallb_eq; eapply All2_impl; [exact H|]
  end.
  intros d d' [_ [b _]]. eapply AnnotationScopes.annotation_vars_names; exact b.
Qed.

Lemma fixpoint_annotations_free_rename defs f :
  fixpoint_annotations_free defs -> fixpoint_annotations_free (rename_mfix defs f).
Proof.
  have same : rename_mfix defs f = inst_mfix defs (fun i => tRel (f i)).
  { unfold rename_mfix, inst_mfix. apply map_ext. intro d.
    unfold map_def. f_equal.
    - apply rename_inst.
    - rw rename_inst. apply inst_ext. intros i. symmetry. apply ren_shiftn. }
  rw same. apply fixpoint_annotations_free_inst.
Qed.

Module TelescopeSorts.
Import PCUICEnvironment.

Lemma fix_telescope_propositional_inst n ty σ b :
  fix_telescope_propositional n ty = Some b ->
  fix_telescope_propositional n (inst σ ty) = Some b.
Proof.
  induction ty in n, σ, b |- *; cbn; try discriminate; auto.
  destruct n as [|[|n]]; try easy.
  destruct (fix_telescope_propositional (S n) ty2) as [result|] eqn:result_at;
    [|discriminate].
  rw (IHty2 (S n) _ _ result_at). exact (fun h => h).
Qed.

Lemma fix_telescope_propositional_instance n ty u :
  fix_telescope_propositional n (subst_instance u ty) = fix_telescope_propositional n ty.
Proof.
  induction ty in n |- *; cbn; auto.
  assert (flags : forall s, Sort.is_propositional (subst_instance_sort u s) =
      Sort.is_propositional s) by (destruct s; reflexivity).
  now rw flags; destruct n as [|[|n]]; cbn; try rw IHty2.
Qed.

Lemma fix_telescope_propositional_names n ty ty' napp :
  eq_term_upto_univ_napp empty_global_env eq eq napp ty ty' ->
  fix_telescope_propositional n ty = fix_telescope_propositional n ty'.
Proof.
  induction ty in n, napp, ty' |- *; intros eqty; depelim eqty; cbn in *;
    subst; eauto.
  destruct n as [|[|n]]; try reflexivity.
  match goal with
  | eqcod : eq_term_upto_univ_napp _ _ _ _ _ _ |- _ =>
      erewrite IHty2 by exact eqcod
  end.
  reflexivity.
Qed.

Lemma check_block_sorts_preserved check_body check_body' defs defs' :
  Forall2 (fun (d d' : def sort term) =>
    (forall b, fix_telescope_propositional (S d.(rarg)) d.(dtype) = Some b ->
               fix_telescope_propositional (S d'.(rarg)) d'.(dtype) = Some b) /\
    (forall b, check_body b d = true -> check_body' b d' = true)) defs defs' ->
  check_block_sorts check_body defs = true ->
  check_block_sorts check_body' defs' = true.
Proof.
  intros rel.
  assert (body_checks : forall b, forallb (fun d =>
      match fix_telescope_propositional (S d.(rarg)) d.(dtype) with
      | None => false
      | Some r => Bool.eqb b r && check_body b d
      end) defs = true ->
    forallb (fun d =>
      match fix_telescope_propositional (S d.(rarg)) d.(dtype) with
      | None => false
      | Some r => Bool.eqb b r && check_body' b d
      end) defs' = true).
  { induction rel as [|x x' xs xs' [tys bodies] others ih]; intros b; cbn [forallb];
      [reflexivity|].
    destruct (fix_telescope_propositional (S x.(rarg)) x.(dtype)) as [r|];
      [|discriminate].
    rw (tys _ eq_refl).
    move/andP=> [/andP [sorts body] rest].
    now rw sorts (bodies _ body) (ih _ rest). }
  inversion rel as [|d d' ds ds' head tail]; subst; [discriminate|].
  pose proof (proj1 head) as first. unfold check_block_sorts.
  destruct (fix_telescope_propositional (S d.(rarg)) d.(dtype)) as [b|]; [|discriminate].
  rw (first _ eq_refl). apply body_checks.
Qed.

Lemma check_block_sorts_inst check_body check_body' defs σ :
  (forall d b, In d defs -> check_body b d = true ->
    check_body' b (map_def (inst σ) (inst (up #|defs| σ)) d) = true) ->
  check_block_sorts check_body defs = true ->
  check_block_sorts check_body' (inst_mfix defs σ) = true.
Proof.
  intros bodies. apply check_block_sorts_preserved.
  unfold inst_mfix.
  set transform := map_def _ _.
  assert (pointwise : forall d, In d defs ->
    (forall b, fix_telescope_propositional (S d.(rarg)) d.(dtype) = Some b ->
               fix_telescope_propositional (S (transform d).(rarg)) (transform d).(dtype) = Some b) /\
    (forall b, check_body b d = true -> check_body' b (transform d) = true)).
  { intros d H. split; [intros; now apply fix_telescope_propositional_inst|].
    intros; now apply bodies. }
  clearbody transform. clear bodies.
  induction defs as [|d defs ih]; cbn; constructor.
  - apply pointwise. now left.
  - apply ih. intros x H. apply pointwise. now right.
Qed.

Lemma check_block_sorts_instance check_body check_body' defs u :
  (forall d b, In d defs -> check_body b d = true ->
    check_body' b (map_def_su (subst_instance u) (subst_instance u) (subst_instance u) d) = true) ->
  check_block_sorts check_body defs = true ->
  check_block_sorts check_body' (subst_instance_mfix defs u) = true.
Proof.
  intros bodies. apply check_block_sorts_preserved.
  unfold subst_instance_mfix.
  induction defs as [|d defs ih]; cbn; constructor.
  - split.
    + intros b. cbn. now rw fix_telescope_propositional_instance.
    + intros b H. apply bodies; [now left|exact H].
  - apply ih. intros d' b member H. apply bodies; [now right|exact H].
Qed.

Lemma check_block_sorts_raise check_body check_body' defs defs' :
  (forall d b, check_body b d = true -> check_body' b d = true) ->
  (forall d s b, check_body b d = true -> check_body' b (up_def s d) = true) ->
  raised_mfix defs defs' ->
  check_block_sorts check_body defs = true ->
  check_block_sorts check_body' defs' = true.
Proof.
  intros same raise rel. apply check_block_sorts_preserved.
  induction rel as [|d d' ds ds' head tail ih]; constructor; auto.
  destruct head as [-> | [s ->]]; split; try intros; cbn in *;
    eauto.
Qed.

Lemma check_block_sorts_names check_body check_body' defs defs' focus :
  (forall d d' b, In d defs ->
    eq_term_upto_univ_napp empty_global_env eq eq 0 d.(dtype) d'.(dtype) ->
    eq_term_upto_univ_napp empty_global_env eq eq 0 d.(dbody) d'.(dbody) ->
    rarg d = rarg d' ->
    check_body b d = true -> check_body' b d' = true) ->
  upto_names (tFix defs focus) (tFix defs' focus) ->
  check_block_sorts check_body defs = true ->
  check_block_sorts check_body' defs' = true.
Proof.
  intros bodies named. apply check_block_sorts_preserved.
  depelim named.
  match goal with
  | [ H : eq_mfixpoint _ _ _ _ |- _ ] =>
    unfold eq_mfixpoint in H;
    induction H as [|d d' ds ds' agreement _ ih]
  end; constructor.
  - destruct agreement as [type [body [[rargs] _]]].
    split.
    + intros b sort_check. rw -rargs.
      now rw -(fix_telescope_propositional_names _ _ _ _ type).
    + intros b accepted. eapply bodies; [now left|exact type|exact body|exact rargs|exact accepted].
  - apply ih. intros x x' b member ty bd r h.
    eapply bodies; [now right|exact ty|exact bd|exact r|exact h].
Qed.

End TelescopeSorts.

Local Lemma all_checks_eq {A : Type} (P : A -> Type) (f g : A -> bool) xs :
  All P xs -> (forall x, P x -> f x = g x) -> forallb f xs = forallb g xs.
Proof. intros h a. induction h; cbn; now rw ?IHh ?a. Qed.

Local Definition outside_recursion_window depth nfix (f : nat -> nat) :=
  forall i, f i < depth \/ depth + nfix <= f i.

Local Lemma outside_recursion_window_shift depth nfix f k :
  outside_recursion_window depth nfix f ->
  outside_recursion_window (depth + k) nfix (shiftn k f).
Proof.
  intros outside i. unfold shiftn.
  destruct (Nat.ltb_spec i k); [left; lia|].
  destruct (outside (i - k)); [left|right]; lia.
Qed.

Local Lemma inst_up_recursion_window n depth nfix σ t :
  inst (up n (up (depth + nfix) σ)) t =
  inst (up ((depth + n) + nfix) σ) t.
Proof.
  apply inst_ext. intro i. rw (up_up n (depth + nfix)).
  now replace (n + (depth + nfix)) with (depth + n + nfix) by lia.
Qed.

Module RecursiveApplicationSorts.
Import PCUICEnvironment.

Lemma recursive_app_sorts_instance rargs b t :
  forall depth spine u, check_recursive_app_sorts_spine rargs b depth (subst_instance u t) spine =
  check_recursive_app_sorts_spine rargs b depth t spine.
Proof.
  induction t using term_forall_list_ind; intros depth spine instu; cbn; try reflexivity.
  all: try solve [now rw ?IHt ?IHt1 ?IHt2 ?IHt3 ?IHt4].
  all: try solve [rw forallb_map; eapply all_checks_eq; [eassumption|]; intros x ih; apply ih].
  - rw IHt3 IHt4. now destruct sB.
  - destruct X as [pars [indices [_ ret]]].
    rw IHt !forallb_map.
    have epars : forallb (fun t => check_recursive_app_sorts_spine rargs b depth (subst_instance instu t) []) p.(pparams) =
      forallb (fun t => check_recursive_app_sorts_spine rargs b depth t []) p.(pparams).
    { eapply all_checks_eq; [exact pars|]. intros x ih. apply ih. }
    have eidx : forallb (fun t => check_recursive_app_sorts_spine rargs b depth (subst_instance instu t) []) p.(pindices) =
      forallb (fun t => check_recursive_app_sorts_spine rargs b depth t []) p.(pindices).
    { eapply all_checks_eq; [exact indices|]. intros x ih. apply ih. }
    rw epars eidx ?length_map ?ret. f_equal.
    eapply all_checks_eq; [exact X0|]. intros branch [_ ih].
    cbn. rw ?length_map. apply ih.
  - rw length_map forallb_map. eapply all_checks_eq; [exact X|]. intros d [ht hb]. cbn. now rw ht hb.
  - rw length_map forallb_map. eapply all_checks_eq; [exact X|]. intros d [ht hb]. cbn. now rw ht hb.
  - destruct p as [? []]; cbn in *; try reflexivity.
    destruct X as [ht [hd hv]]. rw !forallb_map ht hd.
    f_equal. f_equal. eapply all_checks_eq; [exact hv|]. intros v ih. apply ih.
Qed.

Lemma recursive_app_sorts_names rargs b t :
  forall napp t' depth spine,
  eq_term_upto_univ_napp empty_global_env eq eq napp t t' ->
  check_recursive_app_sorts_spine rargs b depth t spine =
  check_recursive_app_sorts_spine rargs b depth t' spine.
Proof.
  induction t using term_forall_list_ind; intros napp t' depth spine names;
    inversion names; subst; cbn; try reflexivity.
  all: try solve [eauto | f_equal; eauto | f_equal; [f_equal; eauto|eauto]].
  all: try solve [apply All2_forallb_eq;
    match goal with h : All2 _ ?args _, ih : All _ ?args |- _ =>
      eapply All2_All_mix_left in h; [|exact ih]; eapply All2_impl; [exact h|] end;
    intros x y [ih h]; eapply ih; eauto].
  - destruct X as [pars [indices [_ ret]]].
    destruct X1 as [epars [eindices [_ [_ [ectx ereturn]]]]].
    rw (IHt _ _ depth [] X2) (All2_length ectx) (ret _ _ _ _ ereturn).
    have ep : forallb (fun t => check_recursive_app_sorts_spine rargs b depth t []) (pparams p) =
      forallb (fun t => check_recursive_app_sorts_spine rargs b depth t []) (pparams p').
    { apply All2_forallb_eq. eapply All2_All_mix_left in epars; [|exact pars].
      eapply All2_impl; [exact epars|]. intros x y [ih h]. eapply ih; eauto. }
    have ei : forallb (fun t => check_recursive_app_sorts_spine rargs b depth t []) (pindices p) =
      forallb (fun t => check_recursive_app_sorts_spine rargs b depth t []) (pindices p').
    { apply All2_forallb_eq. eapply All2_All_mix_left in eindices; [|exact indices].
      eapply All2_impl; [exact eindices|]. intros x y [ih h]. eapply ih; eauto. }
    rw ep ei. f_equal. apply All2_forallb_eq.
    eapply All2_All_mix_left in X3; [|exact X0].
    eapply All2_impl; [exact X3|]. intros a c [[_ ih] [ctx body]].
    rw (All2_length ctx). eapply ih; eauto.
  - match goal with h : eq_mfixpoint _ _ _ _ |- _ => rename h into em end.
    rw (All2_length em). apply All2_forallb_eq.
    eapply All2_All_mix_left in em; [|exact X].
    eapply All2_impl; [exact em|]. intros a c [[ht hb] [et [eb _]]].
    f_equal; [eapply ht|eapply hb]; eauto.
  - match goal with h : eq_mfixpoint _ _ _ _ |- _ => rename h into em end.
    rw (All2_length em). apply All2_forallb_eq.
    eapply All2_All_mix_left in em; [|exact X].
    eapply All2_impl; [exact em|]. intros a c [[ht hb] [et [eb _]]].
    f_equal; [eapply ht|eapply hb]; eauto.
  - match goal with h : onPrims _ _ _ _ |- _ => inversion h; subst end.
    all: cbn in X |- *; try reflexivity.
    destruct X as [ht [hd hv]]. f_equal; [f_equal|].
    + apply All2_forallb_eq. eapply All2_All_mix_left in X3; [|exact hv].
      eapply All2_impl; [exact X3|]. intros x y [ih h]. eapply ih; eauto.
    + eapply hd; eauto.
    + eapply ht; eauto.
Qed.

Lemma recursive_app_sorts_outside rargs b t :
  forall depth f spine, outside_recursion_window depth #|rargs| f ->
  check_recursive_app_sorts_spine rargs b depth (rename f t) spine = true.
Proof.
  induction t using term_forall_list_ind; intros depth f spine outside; cbn; try reflexivity.
  - destruct (outside n) as [below|above].
    + rw (proj2 (Nat.leb_gt _ _) below). reflexivity.
    + now rw (proj2 (Nat.ltb_ge _ _) above) andb_false_r.
  - rw (IHt1 _ _ [] outside). apply IHt2.
    replace (S depth) with (depth + 1) by lia. now apply outside_recursion_window_shift.
  - rw (IHt1 _ _ [] outside). apply IHt3.
    replace (S depth) with (depth + 1) by lia. now apply outside_recursion_window_shift.
  - rw (IHt1 _ _ [] outside) (IHt2 _ _ [] outside). apply IHt3.
    replace (S depth) with (depth + 1) by lia. now apply outside_recursion_window_shift.
  - rw (IHt4 _ _ [] outside). exact (IHt3 _ _ _ outside).
  - rw forallb_map. apply All_forallb. eapply All_impl; [exact X|]. intros x ih. apply ih. exact outside.
  - rw forallb_map. apply All_forallb. eapply All_impl; [exact X|]. intros x ih. apply ih. exact outside.
  - destruct X as [pars [indices [_ ret]]].
    apply/andP; split; [apply/andP; split; [apply/andP; split; [apply/andP; split|]|]|].
    + rw forallb_map. apply All_forallb. eapply All_impl; [exact pars|]. intros x ih. apply ih. exact outside.
    + rw forallb_map. apply All_forallb. eapply All_impl; [exact indices|]. intros x ih. apply ih. exact outside.
    + rw ?length_map. apply ret. now apply outside_recursion_window_shift.
    + apply IHt. exact outside.
    + rw forallb_map. apply All_forallb. eapply All_impl; [exact X0|].
      intros branch [_ ih]. cbn. rw ?length_map. apply ih. now apply outside_recursion_window_shift.
  - apply IHt. exact outside.
  - rw length_map forallb_map. apply All_forallb. eapply All_impl; [exact X|].
    intros d [ht hb]. cbn. apply/andP. split; [exact (ht _ _ [] outside)|].
    apply hb. now apply outside_recursion_window_shift.
  - rw length_map forallb_map. apply All_forallb. eapply All_impl; [exact X|].
    intros d [ht hb]. cbn. apply/andP. split; [exact (ht _ _ [] outside)|].
    apply hb. now apply outside_recursion_window_shift.
  - destruct p as [? []]; cbn in *; try reflexivity.
    destruct X as [ht [hd hv]]. rw (hd _ _ [] outside) (ht _ _ [] outside).
    cbn. rw forallb_map !andb_true_r. apply All_forallb.
    eapply All_impl; [exact hv|]. intros v ih. apply ih. exact outside.
  - apply IHt. exact outside.
  - apply IHt2. exact outside.
  - apply IHt. exact outside.
Qed.

Lemma recursive_app_sorts_inst rargs b t :
  forall depth σ spine,
  check_recursive_app_sorts_spine rargs b depth
    (inst (up (depth + #|rargs|) σ) t) spine =
  check_recursive_app_sorts_spine rargs b depth t spine.
Proof.
  induction t using term_forall_list_ind; intros depth σ spine; cbn; try reflexivity.
  - unfold up. destruct (Nat.leb_spec (depth + #|rargs|) n) as [above|below]; [|reflexivity].
    rw (proj2 (Nat.ltb_ge _ _) above) andb_false_r.
    apply recursive_app_sorts_outside. intros i. right. lia.
  - rw IHt1. f_equal.
    replace (S depth) with (depth + 1) by lia.
    rw inst_up_recursion_window. apply IHt2.
  - rw IHt1. f_equal.
    replace (S depth) with (depth + 1) by lia.
    rw inst_up_recursion_window. apply IHt3.
  - rw IHt1 IHt2. f_equal.
    replace (S depth) with (depth + 1) by lia.
    rw inst_up_recursion_window. apply IHt3.
  - now rw IHt4 IHt3.
  - rw forallb_map. eapply all_checks_eq; [exact X|]. intros x ih. apply ih.
  - rw forallb_map. eapply all_checks_eq; [exact X|]. intros x ih. apply ih.
  - destruct X as [pars [indices [_ ret]]].
    rw IHt !forallb_map.
    have epars : forallb (fun t => check_recursive_app_sorts_spine rargs b depth (inst (up (depth + #|rargs|) σ) t) []) p.(pparams) =
      forallb (fun t => check_recursive_app_sorts_spine rargs b depth t []) p.(pparams).
    { eapply all_checks_eq; [exact pars|]. intros x ih. apply ih. }
    have eidx : forallb (fun t => check_recursive_app_sorts_spine rargs b depth (inst (up (depth + #|rargs|) σ) t) []) p.(pindices) =
      forallb (fun t => check_recursive_app_sorts_spine rargs b depth t []) p.(pindices).
    { eapply all_checks_eq; [exact indices|]. intros x ih. apply ih. }
    rw epars eidx ?length_map inst_up_recursion_window ret. f_equal.
    eapply all_checks_eq; [exact X0|]. intros branch [_ ih].
    cbn. rw ?length_map inst_up_recursion_window. apply ih.
  - apply IHt.
  - rw length_map forallb_map. eapply all_checks_eq; [exact X|].
    intros d [ht hb]. cbn. now rw ht inst_up_recursion_window hb.
  - rw length_map forallb_map. eapply all_checks_eq; [exact X|].
    intros d [ht hb]. cbn. now rw ht inst_up_recursion_window hb.
  - destruct p as [? []]; cbn in *; try reflexivity.
    destruct X as [ht [hd hv]]. rw !forallb_map ht hd.
    f_equal. f_equal. eapply all_checks_eq; [exact hv|]. intros v ih. apply ih.
  - apply IHt.
  - apply IHt2.
  - apply IHt.
Qed.

End RecursiveApplicationSorts.

From MetaRocq.PCUIC Require Import PCUICInductiveRenaming.

Module UniformScopes.
Import AnnotationScopes Prefix PCUICEnvironment RecursionSyntax.

Lemma uniform_arguments_inst k n (σ : substitutionT) t :
  n <= k ->
  annotation_free_vars true (fun i => n <=? i) t ->
  annotation_free_vars true (fun i => n <=? i) (inst (up k σ) t).
Proof.
  intros bound. eapply annotation_vars_inst.
  intros mode i free. unfold up. destruct (Nat.leb_spec k i).
  - rw annotation_vars_rename.
    erewrite annotation_vars_ext; [apply annotation_vars_all|].
    intros j. unfold Basics.compose. apply Nat.leb_le. lia.
  - destruct mode; exact free.
Qed.

Lemma uniform_inductive_view_inst t σ ind u args :
  view_appplied_tInd (strip_lifts t) = Some (ind, u, args) ->
  view_appplied_tInd (strip_lifts (inst σ t)) = Some (ind, u, map (inst σ) args).
Proof.
  induction t; cbn [strip_lifts inst]; try solve [apply IHt || apply IHt2].
  all: try solve [discriminate | apply prefix_inductive_view_inst].
  - exact (prefix_inductive_view_inst (tApp na sA sB t1 t2 t3 t4) σ ind u args).
  - exact (prefix_inductive_view_inst (tInd ind0 ui args0) σ ind u args).
Qed.

Lemma structural_arguments_inst n t args σ :
  structural_arguments n t = Some args ->
  structural_arguments n (inst σ t) = Some (map (inst (up n σ)) args).
Proof.
  unfold structural_arguments.
  destruct (strip_prods n t) as [[tele ty]|] eqn:prod; cbn [obind]; [|discriminate].
  rw (proj1 (strip_prods_inst _ _ _ _ σ prod)). cbn [obind].
  generalize (up n σ) as τ. clear prod tele t σ n.
  intros τ.
  induction ty; cbn [strip_up inst]; try discriminate; try solve [apply IHty].
  destruct (view_appplied_tInd _) as [[[ind u] params]|] eqn:view; cbn [obind];
      [|discriminate].
  intros [= <-]. now rw (uniform_inductive_view_inst _ _ _ _ _ view).
Qed.

Lemma check_uniform_arguments_inst nuniform nfixed d σ body :
  check_uniform_arguments nuniform nfixed d ->
  check_uniform_arguments nuniform nfixed (map_def (inst σ) body d).
Proof.
  unfold check_uniform_arguments. cbn [map_def map_def_su dtype rarg].
  destruct (structural_arguments d.(rarg) d.(dtype)) as [args|] eqn:read; [|discriminate].
  rw (structural_arguments_inst _ _ _ σ read) firstn_map.
  intros scoped. apply forallb_Forall in scoped. apply forallb_Forall, Forall_map.
  eapply Forall_impl; [exact scoped|]. intros a ha.
  apply uniform_arguments_inst; [lia|exact ha].
Qed.

Lemma structural_arguments_instance n t v :
  structural_arguments n (subst_instance v t) =
  option_map (map (subst_instance v)) (structural_arguments n t).
Proof.
  unfold structural_arguments. rw strip_prods_instance.
  destruct (strip_prods n t) as [[tele ty]|]; cbn [obind option_map]; [|reflexivity].
  rw strip_up_subst_instance.
  destruct (strip_up ty); cbn [subst_instance subst_instance_constr obind]; try reflexivity.
  have comm : forall t, strip_lifts (subst_instance v t) = subst_instance v (strip_lifts t).
  { intro domain. induction domain; cbn [strip_lifts subst_instance subst_instance_constr]; auto. }
  rw comm prefix_inductive_view_instance.
  now destruct (view_appplied_tInd _) as [[[ind u] args]|].
Qed.

Lemma check_uniform_arguments_instance nuniform nfixed d v :
  check_uniform_arguments nuniform nfixed
    (map_def_su (subst_instance_sort v) (subst_instance v) (subst_instance v) d) =
  check_uniform_arguments nuniform nfixed d.
Proof.
  unfold check_uniform_arguments. cbn [map_def_su dtype rarg].
  rw structural_arguments_instance.
  destruct (structural_arguments d.(rarg) d.(dtype)); [|reflexivity].
  cbn [option_map]. rw firstn_map forallb_map.
  apply forallb_ext. intro a. apply annotation_vars_instance.
Qed.

Lemma check_uniform_arguments_raise nuniform nfixed upper d :
  check_uniform_arguments nuniform nfixed (up_def upper d) =
  check_uniform_arguments nuniform nfixed d.
Proof. destruct d as [na ty body r s]. destruct r; reflexivity. Qed.

(* This transport of the residual type also appears in legacy RPremGuard. *)
Lemma strip_prods_names n t t' tele result :
  upto_names t t' ->
  strip_prods n t = Some (tele, result) ->
  ∑ tele' result', strip_prods n t' = Some (tele', result') ×
    upto_names result result'.
Proof.
  induction n in t, t', tele, result |- *.
  - cbn. intros names [= <- <-]. now exists [], t'.
  - induction t in t', tele, result |- * using term_forall_list_ind;
      intros names; inversion names; subst; cbn [strip_prods strip_up obind];
      try discriminate; try solve [eauto].
    destruct (strip_prods n t2) as [[inner tail]|] eqn:peeled; try discriminate.
    intros [= <- <-]. edestruct IHn as (tele' & result' & -> & same);
      [eassumption|exact peeled|].
    eexists _, _. split; [reflexivity|exact same].
Qed.

Local Lemma strip_up_names t t' :
  upto_names t t' -> upto_names (strip_up t) (strip_up t').
Proof.
  induction t in t' |- *; intros hnames; inversion hnames; subst;
    cbn [strip_up]; try exact hnames; eauto.
Qed.

Local Lemma strip_lifts_names t t' :
  upto_names t t' -> upto_names (strip_lifts t) (strip_lifts t').
Proof.
  induction t in t' |- *; intros hnames; inversion hnames; subst;
    cbn [strip_lifts]; try exact hnames; eauto.
Qed.

Local Lemma view_appplied_tInd_names t t' ind u args napp :
  eq_term_upto_univ_napp empty_global_env eq eq napp t t' -> view_appplied_tInd t = Some (ind, u, args) ->
  ∑ ind' u' args', view_appplied_tInd t' = Some (ind', u', args') ×
    All2 upto_names args args'.
Proof.
  induction t in t', args, napp |- *; intros hnames; inversion hnames; subst;
    cbn [view_appplied_tInd obind]; try discriminate.
  - destruct (view_appplied_tInd t3) as [[[j v] head_args]|] eqn:read;
      cbn [obind]; [|discriminate].
    intros [= <- <- <-]. edestruct IHt3 as (j' & v' & args' & -> & paired);
      [eassumption|reflexivity|].
    do 3 eexists. split; [reflexivity|].
    apply All2_app; [exact paired|]. constructor; [|constructor].
    eassumption.
  - intros [= <- <- <-]. do 3 eexists. split; [reflexivity|eassumption].
Qed.

Lemma check_uniform_arguments_names nuniform nfixed d d' :
  upto_names d.(dtype) d'.(dtype) ->
  d.(rarg) = d'.(rarg) ->
  check_uniform_arguments nuniform nfixed d ->
  check_uniform_arguments nuniform nfixed d'.
Proof.
  intros names r. unfold check_uniform_arguments, structural_arguments. rw -r.
  destruct (strip_prods d.(rarg) d.(dtype)) as [[tele ty]|] eqn:prod; cbn [obind];
    [|discriminate].
  destruct (strip_prods_names _ _ _ _ _ names prod) as (tele' & ty' & -> & ht).
  pose proof (strip_up_names _ _ ht) as same.
  destruct (strip_up ty); inversion same; subst; cbn [obind]; try discriminate.
  destruct (view_appplied_tInd _) as [[[ind u] args]|] eqn:read; cbn [obind]; [|discriminate].
  destruct (view_appplied_tInd_names _ _ _ _ _ 0 (strip_lifts_names _ _ X) read)
    as (j & v & args' & -> & paired).
  (* The argument list inherits the original binder scopes. *)
  cbn [obind].
  have eqtest : forallb (annotation_free_vars true (fun i => d.(rarg) - nfixed <=? i))
    (firstn nuniform args) =
    forallb (annotation_free_vars true (fun i => d.(rarg) - nfixed <=? i))
    (firstn nuniform args').
  { apply All2_forallb_eq. induction paired in nuniform |- *; destruct nuniform; cbn;
      constructor; eauto using annotation_vars_names. }
  now rw -eqtest.
Qed.
End UniformScopes.

(** * Stability of the raw recursive application check *)

Module RecursiveApplicationSyntax.
Import PCUICEnvironment.
Import RecursionSyntax.

Local Lemma recursive_argument_position_outside rargs depth index :
  index < depth \/ depth + #|rargs| <= index ->
  recursive_argument_position rargs depth index = None.
Proof.
  unfold recursive_argument_position. intros [below|above].
  - now rw (proj2 (Nat.leb_gt _ _) below).
  - now rw (proj2 (Nat.ltb_ge _ _) above) andb_false_r.
Qed.

Local Lemma raw_field_head_rename_above depth f t :
  (forall i, depth <= f i) ->
  raw_field_head depth (rename f t) = None.
Proof.
  intros above.
  induction t; cbn [rename raw_field_head]; try reflexivity.
  - now rw (proj2 (Nat.ltb_ge _ _) (above n)).
  - exact IHt3.
Qed.

Local Lemma raw_field_head_inst (rargs : list nat) depth σ t :
  raw_field_head depth (inst (up (depth + #|rargs|) σ) t) = raw_field_head depth t.
Proof.
  induction t; cbn [inst raw_field_head]; try reflexivity.
  - unfold up. destruct (Nat.leb_spec (depth + #|rargs|) n) as [above|below]; [|reflexivity].
    rw (proj2 (Nat.ltb_ge n depth) ltac:(lia)).
    apply raw_field_head_rename_above. intros i. unfold rshiftk. lia.
  - exact IHt3.
Qed.

Lemma recursive_app_syntax_outside rargs nfixed t :
  forall depth f spine, outside_recursion_window depth #|rargs| f ->
  check_recursive_app_syntax_spine_with_fixed rargs nfixed depth (rename f t) spine = true.
Proof.
  induction t using term_forall_list_ind; intros depth f spine outside;
    cbn [rename check_recursive_app_syntax_spine_with_fixed]; try reflexivity.
  - now rw recursive_argument_position_outside.
  - rw (IHt1 _ _ [] outside). apply IHt2.
    replace (S depth) with (depth + 1) by lia. now apply outside_recursion_window_shift.
  - rw (IHt1 _ _ [] outside). apply IHt3.
    replace (S depth) with (depth + 1) by lia. now apply outside_recursion_window_shift.
  - rw (IHt1 _ _ [] outside) (IHt2 _ _ [] outside). apply IHt3.
    replace (S depth) with (depth + 1) by lia. now apply outside_recursion_window_shift.
  - rw (IHt4 _ _ [] outside). exact (IHt3 _ _ _ outside).
  - rw forallb_map. apply All_forallb. eapply All_impl; [exact X|]. intros x ih. apply ih. exact outside.
  - rw forallb_map. apply All_forallb. eapply All_impl; [exact X|]. intros x ih. apply ih. exact outside.
  - destruct X as [pars [indices [_ ret]]].
    cbn [rename_predicate map_predicate_k map_predicate_shift pparams pindices pcontext preturn].
    apply/andP; split; [apply/andP; split; [apply/andP; split; [apply/andP; split|]|]|].
    + rw forallb_map. apply All_forallb. eapply All_impl; [exact pars|]. intros x ih. apply ih. exact outside.
    + rw forallb_map. apply All_forallb. eapply All_impl; [exact indices|]. intros x ih. apply ih. exact outside.
    + apply ret. now apply outside_recursion_window_shift.
    + apply IHt. exact outside.
    + unfold rename_branches. rw forallb_map. apply All_forallb. eapply All_impl; [exact X0|].
      intros branch [_ ih]. cbn [map_branch_k bcontext bbody]. apply ih. now apply outside_recursion_window_shift.
  - apply IHt. exact outside.
  - rw length_map forallb_map. apply All_forallb. eapply All_impl; [exact X|].
    intros d [ht hb]. cbn. apply/andP. split; [exact (ht _ _ [] outside)|].
    apply hb. now apply outside_recursion_window_shift.
  - rw length_map forallb_map. apply All_forallb. eapply All_impl; [exact X|].
    intros d [ht hb]. cbn. apply/andP. split; [exact (ht _ _ [] outside)|].
    apply hb. now apply outside_recursion_window_shift.
  - destruct p as [? []]; cbn in *; try reflexivity.
    destruct X as [ht [hd hv]]. rw (hd _ _ [] outside) (ht _ _ [] outside).
    cbn. rw forallb_map !andb_true_r. apply All_forallb.
    eapply All_impl; [exact hv|]. intros v ih. apply ih. exact outside.
  - apply IHt. exact outside.
  - apply IHt2. exact outside.
  - apply IHt. exact outside.
Qed.

Local Lemma all_checks_imply {A : Type} (P : A -> Type) (f g : A -> bool) xs :
  All P xs -> (forall x, P x -> f x -> g x) -> forallb f xs -> forallb g xs.
Proof.
  intros hall imply. induction hall as [|x xs hx _ ih]; [easy|].
  cbn [forallb]. move/andP=> [head tail]. apply/andP. split.
  - exact (imply x hx head).
  - exact (ih tail).
Qed.

Lemma recursive_app_syntax_inst rargs nfixed t :
  forall depth σ spine, check_recursive_app_syntax_spine_with_fixed rargs nfixed depth t spine ->
  check_recursive_app_syntax_spine_with_fixed rargs nfixed depth (inst (up (depth + #|rargs|) σ) t) spine.
Proof.
  induction t using term_forall_list_ind; intros depth σ spine accepted;
    cbn [inst check_recursive_app_syntax_spine_with_fixed] in *; try exact accepted.
  - unfold up. destruct (Nat.leb_spec (depth + #|rargs|) n) as [above|below]; [|exact accepted].
    apply recursive_app_syntax_outside. intros i. right. unfold rshiftk. lia.
  - move/andP: accepted => [hA hB]. apply/andP. split; [now apply IHt1|].
    replace (S depth) with (depth + 1) in hB |- * by lia. rw inst_up_recursion_window. now apply IHt2.
  - move/andP: accepted => [hA hb]. apply/andP. split; [now apply IHt1|].
    replace (S depth) with (depth + 1) in hb |- * by lia. rw inst_up_recursion_window. now apply IHt3.
  - move/andP: accepted => [/andP [hv hA] hb].
    apply/andP. split; [apply/andP; split; [now apply IHt1|now apply IHt2]|].
    replace (S depth) with (depth + 1) in hb |- * by lia. rw inst_up_recursion_window. now apply IHt3.
  - move/andP: accepted => [ha hf]. apply/andP. split; [now apply IHt4|].
    rw raw_field_head_inst. now apply IHt3.
  - rw forallb_map. eapply all_checks_imply; [exact X| |exact accepted].
    intros x ih. apply ih.
  - rw forallb_map. eapply all_checks_imply; [exact X| |exact accepted].
    intros x ih. apply ih.
  - destruct X as [pars [indices [_ ret]]].
    move/andP: accepted => [/andP [/andP [/andP [hp hi] hr] hc] hb].
    cbn [inst_predicate map_predicate_k map_predicate_shift pparams pindices pcontext preturn].
    apply/andP; split; [apply/andP; split; [apply/andP; split; [apply/andP; split|]|]|].
    + rw forallb_map. eapply all_checks_imply; [exact pars| |exact hp]. intros x ih. apply ih.
    + rw forallb_map. eapply all_checks_imply; [exact indices| |exact hi]. intros x ih. apply ih.
    + rw inst_up_recursion_window. now apply ret.
    + now apply IHt.
    + unfold inst_branches. rw forallb_map.
      eapply all_checks_imply; [exact X0| |exact hb]. intros branch [_ ih] checked.
      cbn [map_branch_shift map_branch_k bcontext bbody]. rw inst_up_recursion_window.
      now apply ih.
  - now apply IHt.
  - rw length_map forallb_map. eapply all_checks_imply; [exact X| |exact accepted].
    intros d [ht hb]. cbn. move/andP=> [hdt hdb]. apply/andP; split; [now apply ht|].
    rw inst_up_recursion_window. now apply hb.
  - rw length_map forallb_map. eapply all_checks_imply; [exact X| |exact accepted].
    intros d [ht hb]. cbn. move/andP=> [hdt hdb]. apply/andP; split; [now apply ht|].
    rw inst_up_recursion_window. now apply hb.
  - destruct p as [? []]; cbn in *; try exact accepted.
    destruct X as [ht [hd hv]].
    move/andP: accepted => [/andP [hvalues hdd] hdt].
    apply/andP; split; [apply/andP; split|now apply ht].
    + rw forallb_map. eapply all_checks_imply; [exact hv| |exact hvalues].
      intros value ih. apply ih.
    + now apply hd.
  - now apply IHt.
  - now apply IHt2.
  - now apply IHt.
Qed.

Local Lemma raw_field_head_instance depth t u :
  raw_field_head depth (subst_instance u t) = raw_field_head depth t.
Proof. induction t; cbn; auto. Qed.

Local Lemma raw_field_head_names depth napp t t' :
  eq_term_upto_univ_napp empty_global_env eq eq napp t t' ->
  raw_field_head depth t = raw_field_head depth t'.
Proof.
  induction t in napp, t' |- *; intro eqnames; inversion eqnames; subst; cbn;
    try reflexivity; eauto.
Qed.

Lemma recursive_app_syntax_instance rargs nfixed t :
  forall depth spine u, check_recursive_app_syntax_spine_with_fixed rargs nfixed depth (subst_instance u t) spine =
  check_recursive_app_syntax_spine_with_fixed rargs nfixed depth t spine.
Proof.
  induction t using term_forall_list_ind; intros depth spine instu; cbn; try reflexivity.
  all: try solve [now rw ?IHt ?IHt1 ?IHt2 ?IHt3 ?IHt4].
  all: try solve [rw forallb_map; eapply all_checks_eq; [eassumption|]; intros x ih; apply ih].
  - now rw IHt3 IHt4 raw_field_head_instance.
  - destruct X as [pars [indices [_ ret]]].
    rw IHt !forallb_map.
    have epars : forallb (fun t => check_recursive_app_syntax_spine_with_fixed rargs nfixed depth (subst_instance instu t) []) p.(pparams) =
      forallb (fun t => check_recursive_app_syntax_spine_with_fixed rargs nfixed depth t []) p.(pparams).
    { eapply all_checks_eq; [exact pars|]. intros x ih. apply ih. }
    have eidx : forallb (fun t => check_recursive_app_syntax_spine_with_fixed rargs nfixed depth (subst_instance instu t) []) p.(pindices) =
      forallb (fun t => check_recursive_app_syntax_spine_with_fixed rargs nfixed depth t []) p.(pindices).
    { eapply all_checks_eq; [exact indices|]. intros x ih. apply ih. }
    rw epars eidx ?length_map ?ret. f_equal.
    eapply all_checks_eq; [exact X0|]. intros branch [_ ih].
    cbn. rw ?length_map. apply ih.
  - rw length_map forallb_map. eapply all_checks_eq; [exact X|]. intros d [ht hb]. cbn. now rw ht hb.
  - rw length_map forallb_map. eapply all_checks_eq; [exact X|]. intros d [ht hb]. cbn. now rw ht hb.
  - destruct p as [? []]; cbn in *; try reflexivity.
    destruct X as [ht [hd hv]]. rw !forallb_map ht hd.
    f_equal. f_equal. eapply all_checks_eq; [exact hv|]. intros v ih. apply ih.
Qed.

Lemma recursive_app_syntax_names rargs nfixed t :
  forall napp t' depth spine,
  eq_term_upto_univ_napp empty_global_env eq eq napp t t' ->
  check_recursive_app_syntax_spine_with_fixed rargs nfixed depth t spine =
  check_recursive_app_syntax_spine_with_fixed rargs nfixed depth t' spine.
Proof.
  induction t using term_forall_list_ind; intros napp t' depth spine eqnames;
    inversion eqnames; subst; cbn; try reflexivity.
  all: try solve [eauto | f_equal; eauto | f_equal; [f_equal; eauto|eauto]].
  all: try solve [apply All2_forallb_eq;
    match goal with h : All2 _ ?args _, ih : All _ ?args |- _ =>
      eapply All2_All_mix_left in h; [|exact ih]; eapply All2_impl; [exact h|] end;
    intros x y [ih h]; eapply ih; eauto].
  - rw (raw_field_head_names _ _ _ _ X2). f_equal; eauto.
  - destruct X as [pars [indices [_ ret]]].
    destruct X1 as [epars [eindices [_ [_ [ectx ereturn]]]]].
    rw (IHt _ _ depth [] X2) (All2_length ectx) (ret _ _ _ _ ereturn).
    have ep : forallb (fun t => check_recursive_app_syntax_spine_with_fixed rargs nfixed depth t []) (pparams p) =
      forallb (fun t => check_recursive_app_syntax_spine_with_fixed rargs nfixed depth t []) (pparams p').
    { apply All2_forallb_eq. eapply All2_All_mix_left in epars; [|exact pars].
      eapply All2_impl; [exact epars|]. intros x y [ih h]. eapply ih; eauto. }
    have ei : forallb (fun t => check_recursive_app_syntax_spine_with_fixed rargs nfixed depth t []) (pindices p) =
      forallb (fun t => check_recursive_app_syntax_spine_with_fixed rargs nfixed depth t []) (pindices p').
    { apply All2_forallb_eq. eapply All2_All_mix_left in eindices; [|exact indices].
      eapply All2_impl; [exact eindices|]. intros x y [ih h]. eapply ih; eauto. }
    rw ep ei. f_equal. apply All2_forallb_eq.
    eapply All2_All_mix_left in X3; [|exact X0].
    eapply All2_impl; [exact X3|]. intros a c [[_ ih] [ctx body]].
    rw (All2_length ctx). eapply ih; eauto.
  - match goal with h : eq_mfixpoint _ _ _ _ |- _ => rename h into em end.
    rw (All2_length em). apply All2_forallb_eq.
    eapply All2_All_mix_left in em; [|exact X].
    eapply All2_impl; [exact em|]. intros a c [[ht hb] [et [eb _]]].
    f_equal; [eapply ht|eapply hb]; eauto.
  - match goal with h : eq_mfixpoint _ _ _ _ |- _ => rename h into em end.
    rw (All2_length em). apply All2_forallb_eq.
    eapply All2_All_mix_left in em; [|exact X].
    eapply All2_impl; [exact em|]. intros a c [[ht hb] [et [eb _]]].
    f_equal; [eapply ht|eapply hb]; eauto.
  - match goal with h : onPrims _ _ _ _ |- _ => inversion h; subst end.
    all: cbn in X |- *; try reflexivity.
    destruct X as [ht [hd hv]]. f_equal; [f_equal|].
    + apply All2_forallb_eq. eapply All2_All_mix_left in X3; [|exact hv].
      eapply All2_impl; [exact X3|]. intros x y [ih h]. eapply ih; eauto.
    + eapply hd; eauto.
    + eapply ht; eauto.
Qed.

(** The encoder proofs only use the structural argument check. *)
Lemma recursive_app_syntax_forget_fixed rargs nfixed t :
  forall depth spine,
    check_recursive_app_syntax_spine_with_fixed rargs nfixed depth t spine ->
    check_recursive_app_syntax_spine rargs depth t spine.
Proof.
  unfold check_recursive_app_syntax_spine.
  induction t using term_forall_list_ind; intros depth spine accepted;
    cbn [check_recursive_app_syntax_spine_with_fixed] in *; try exact accepted.
  - destruct (recursive_argument_position rargs depth n); [|reflexivity].
    now apply andb_true_iff in accepted as [_ structural].
  - move/andP: accepted => [hA hB]. apply/andP. split; [now apply IHt1|now apply IHt2].
  - move/andP: accepted => [hA hb]. apply/andP. split; [now apply IHt1|now apply IHt3].
  - move/andP: accepted => [/andP [hv hA] hb].
    apply/andP. split; [apply/andP; split; [now apply IHt1|now apply IHt2]|now apply IHt3].
  - move/andP: accepted => [ha hf]. apply/andP. split; [now apply IHt4|now apply IHt3].
  - eapply all_checks_imply; [exact X| |exact accepted]. intros x ih. apply ih.
  - eapply all_checks_imply; [exact X| |exact accepted]. intros x ih. apply ih.
  - destruct X as [pars [indices [_ ret]]].
    move/andP: accepted => [/andP [/andP [/andP [hp hi] hr] hc] hb].
    apply/andP; split; [apply/andP; split; [apply/andP; split; [apply/andP; split|]|]|].
    + eapply all_checks_imply; [exact pars| |exact hp]. intros x ih. apply ih.
    + eapply all_checks_imply; [exact indices| |exact hi]. intros x ih. apply ih.
    + now apply ret.
    + now apply IHt.
    + eapply all_checks_imply; [exact X0| |exact hb]. intros branch [_ ih]. apply ih.
  - now apply IHt.
  - eapply all_checks_imply; [exact X| |exact accepted].
    intros d [ht hb]. move/andP=> [hdt hdb]. apply/andP. split; [now apply ht|now apply hb].
  - eapply all_checks_imply; [exact X| |exact accepted].
    intros d [ht hb]. move/andP=> [hdt hdb]. apply/andP. split; [now apply ht|now apply hb].
  - destruct p as [? []]; cbn in *; try exact accepted.
    destruct X as [ht [hd hv]].
    move/andP: accepted => [/andP [hvalues hdd] hdt].
    apply/andP; split; [apply/andP; split|now apply ht].
    + eapply all_checks_imply; [exact hv| |exact hvalues]. intros value ih. apply ih.
    + now apply hd.
  - now apply IHt.
  - now apply IHt2.
  - now apply IHt.
Qed.

Lemma recursive_app_literal_fixed_argument rargs nfixed depth index arguments rarg position :
  recursive_argument_position rargs depth index = Some rarg ->
  check_fixed_prefix depth nfixed (map annotation_skeleton arguments) ->
  check_recursive_app_syntax_spine_with_fixed rargs nfixed depth (tRel index)
    (map (raw_field_head depth) arguments) ->
  position < nfixed ->
  nth_error arguments position = Some (tRel (depth - S position)).
Proof.
  intros found shaped checked fixed.
  assert (member : In position (seq 0 nfixed)) by (apply in_seq; lia).
  unfold check_fixed_prefix in shaped.
  move/forallb_forall: shaped => /(_ position member).
  cbn [check_recursive_app_syntax_spine_with_fixed] in checked.
  rw found in checked. move/andP: checked => [checked _].
  move/forallb_forall: checked => /(_ position member).
  rw !nth_error_map.
  destruct (nth_error arguments position) as [arg|]; [|discriminate].
  destruct arg; cbn [option_map annotation_skeleton raw_field_head];
    try discriminate.
  intros _ same. apply eqb_eq in same. now subst.
Qed.

End RecursiveApplicationSyntax.

Module AnnotatedBody.
Module MC := Descent.
Import Body PCUICEnvironment.

Definition annotated_argument_agreement Δ Δ' (a b : term * sort) :=
  call_argument_agreement Δ Δ' a.1 b.1 /\
  Sort.is_propositional a.2 = Sort.is_propositional b.2.

Lemma recursive_call_agreement Δ Δ' nfixed rarg propositional spine spine' :
  map snd Δ = map snd Δ' ->
  All2 (annotated_argument_agreement Δ Δ') spine spine' ->
  check_recursive_call Δ nfixed rarg propositional spine =
  check_recursive_call Δ' nfixed rarg propositional spine'.
Proof.
  intros tags same. unfold check_recursive_call.
  destruct (nth_error spine rarg) as [[a s]|] eqn:found;
    [|now rw (All2_nth_error_None _ same found)].
  destruct (All2_nth_error_Some _ _ same found) as [[b s'] [-> [[ab _] _]]].
  cbn in ab. rw ab. clear found ab.
  have fixed_eq : All2 (call_argument_agreement Δ Δ') (map fst spine) (map fst spine').
  { induction same as [|x y xs ys [xy _] _ ih]; cbn; [apply All2_nil|now apply All2_cons]. }
  rw (check_fixed_prefix_agreement _ _ _ _ _ tags fixed_eq).
  clear fixed_eq.
  suffices sort_checks : forall count,
      forallb (fun entry => Bool.eqb propositional (Sort.is_propositional entry.2))
        (firstn count spine) =
      forallb (fun entry => Bool.eqb propositional (Sort.is_propositional entry.2))
        (firstn count spine') by rw sort_checks.
  induction same as [|x y xs ys [_ xy] _ ih]; intros [|k]; cbn; try reflexivity. now rw xy ih.
Qed.

Lemma annotated_argument_instance Δ Δ' u (arg : term * sort) :
  map snd Δ = map snd Δ' ->
  annotated_argument_agreement Δ Δ' arg
    (subst_instance u arg.1, subst_instance_sort u arg.2).
Proof.
  intros tags. destruct arg as [arg s]. split; cbn.
  - split.
    + now apply direct_subterm_spec_instance.
    + intros k. destruct arg; reflexivity.
  - destruct s; reflexivity.
Qed.

Lemma annotated_body_instance nfix ds nfixed propositional u t :
  forall Δ Δ' spine, map snd Δ = map snd Δ' ->
  check_annotated_body nfix ds nfixed propositional Δ t spine =
  check_annotated_body nfix ds nfixed propositional Δ' (subst_instance u t)
    (map (fun arg => (subst_instance u arg.1, subst_instance_sort u arg.2)) spine).
Proof.
  induction t using term_forall_list_ind; intros Δ Δ' spine tags; cbn; try reflexivity.
  - rw (MC.is_fix_struct_context _ _ _ _ _ tags).
    destruct (is_fix_struct nfix ds Δ' n) as [rarg|]; [|reflexivity].
    apply recursive_call_agreement; [exact tags|].
    induction spine; cbn; constructor; auto using annotated_argument_instance.
  - f_equal; [apply IHt1|apply IHt2]; cbn; now rw ?tags.
  - f_equal; [f_equal; [apply IHt1|apply IHt2]|apply IHt3]; cbn; now rw ?tags.
  - f_equal; [f_equal; [f_equal; [apply IHt1|apply IHt2]|apply IHt4]|apply IHt3];
      cbn; now rw ?tags.
  - f_equal; [f_equal; [f_equal; [apply IHt1|apply IHt2]|apply IHt4]|apply IHt3];
      cbn; now rw ?tags.
  - rw forallb_map. eapply All_forallb_eq_forallb; [exact X|]. intros x ih. apply ih. exact tags.
  - rw forallb_map. eapply All_forallb_eq_forallb; [exact X|]. intros x ih. apply ih. exact tags.
  - destruct X as [hpars [hindices [_ hreturn]]].
    f_equal.
    + f_equal.
      * f_equal.
        -- f_equal.
           ++ rw forallb_map. eapply All_forallb_eq_forallb; [exact hpars|]. intros x ih. apply ih. exact tags.
           ++ rw forallb_map. eapply All_forallb_eq_forallb; [exact hindices|]. intros x ih. apply ih. exact tags.
        -- apply IHt. exact tags.
      * apply hreturn. now rw !map_app tags.
    + rw forallb_map. eapply All_forallb_eq_forallb.
      * eapply All_impl; [exact X0|]. intros br [_ ih]. exact ih.
      * intros br ih. apply ih. now rw !map_app tags.
  - f_equal; [|exact (IHt _ _ [] tags)].
    rw forallb_map. eapply All_forallb_eq_forallb; [exact X|]. intros x ih. apply ih. exact tags.
  - rw forallb_map. eapply All_forallb_eq_forallb; [exact X|]. intros d [ht hb]. cbn.
    f_equal; [apply ht; exact tags|]. apply hb.
    rw !map_app !MC.tag_context_tags !PCUICCases.fix_context_length !length_map tags. reflexivity.
  - rw forallb_map. eapply All_forallb_eq_forallb; [exact X|]. intros d [ht hb]. cbn.
    f_equal; [apply ht; exact tags|]. apply hb.
    rw !map_app !MC.tag_context_tags !PCUICCases.fix_context_length !length_map tags. reflexivity.
  - destruct p as [tag []]; cbn in *; try reflexivity.
    destruct X as [ht [hd hv]]. f_equal; [f_equal|].
    + rw forallb_map. eapply All_forallb_eq_forallb; [exact hv|]. intros x ih. apply ih. exact tags.
    + apply hd. exact tags.
    + apply ht. exact tags.
  - apply IHt. exact tags.
  - f_equal; [apply IHt1|apply IHt2]; exact tags.
  - apply IHt. exact tags.
Qed.

Lemma annotated_body_upto nfix ds nfixed propositional t :
  forall napp t' Δ Δ' spine spine', map snd Δ = map snd Δ' ->
  All2 (annotated_argument_agreement Δ Δ') spine spine' ->
  eq_term_upto_univ_napp empty_global_env eq eq napp t t' ->
  check_annotated_body nfix ds nfixed propositional Δ t spine = check_annotated_body nfix ds nfixed propositional Δ' t' spine'.
Proof.
  induction t using term_forall_list_ind; intros napp t' Δ Δ' spine spine' tags hspine eqt;
    inversion eqt; subst; cbn; try reflexivity.
  - rw (MC.is_fix_struct_context _ _ _ _ _ tags).
    destruct (is_fix_struct nfix ds Δ' n) as [rarg|]; [|reflexivity].
    now apply recursive_call_agreement.
  - f_equal; [eapply IHt1|eapply IHt2]; eauto; cbn; now rw ?tags.
  - f_equal; [f_equal; [eapply IHt1|eapply IHt2]|eapply IHt3]; eauto; cbn; now rw ?tags.
  - f_equal; [f_equal; [f_equal; [eapply IHt1|eapply IHt2]|eapply IHt4]|eapply IHt3];
      eauto; cbn; now rw ?tags.
  - f_equal.
    + f_equal; [f_equal; [eapply IHt1|eapply IHt2]|eapply IHt4]; eauto; cbn; now rw ?tags.
    + eapply IHt3; eauto. constructor; [|exact hspine].
      split; [eapply call_argument_agreement_upto; eauto|reflexivity].
  - apply All2_forallb_eq.
    match goal with h : All2 _ args _ |- _ =>
      eapply All2_All_mix_left in h; [|exact X]; eapply All2_impl; [exact h|] end.
    intros a b [ih hab]. eapply ih; eauto.
  - apply All2_forallb_eq.
    match goal with h : All2 _ args _ |- _ =>
      eapply All2_All_mix_left in h; [|exact X]; eapply All2_impl; [exact h|] end.
    intros a b [ih hab]. eapply ih; eauto.
  - destruct X as [hpars [hindices [_ hreturn]]].
    destruct X1 as [epars [eindices [_ [_ [ectx ereturn]]]]].
    f_equal.
    + f_equal.
      * f_equal.
        -- f_equal.
           ++ apply All2_forallb_eq.
              eapply All2_All_mix_left in epars; [|exact hpars].
              eapply All2_impl; [exact epars|]. intros a b [ih hab]. eapply ih; eauto.
           ++ apply All2_forallb_eq.
              eapply All2_All_mix_left in eindices; [|exact hindices].
              eapply All2_impl; [exact eindices|]. intros a b [ih hab]. eapply ih; eauto.
        -- eapply IHt; eauto.
      * eapply hreturn; eauto.
        rw !map_app !MC.tag_context_tags tags (All2_length ectx). reflexivity.
    + apply All2_forallb_eq.
      eapply All2_All_mix_left in X3; [|exact X0].
      eapply All2_impl; [exact X3|]. intros a b [[_ ih] [bctx ebody]].
      eapply ih; eauto.
      rw !map_app !MC.tag_context_tags tags (All2_length bctx). reflexivity.
  - f_equal; [|eapply IHt; eauto].
    apply All2_forallb_eq.
    match goal with h : All2 _ ?args _, ih : All _ ?args |- _ =>
      eapply All2_All_mix_left in h; [|exact ih]; eapply All2_impl; [exact h|] end.
    intros a b [ih hab]. eapply ih; eauto.
  - match goal with h : eq_mfixpoint _ _ _ _ |- _ => rename h into em end.
    have len := All2_length em. apply All2_forallb_eq.
    eapply All2_All_mix_left in em; [|exact X].
    eapply All2_impl; [exact em|]. intros a b [[ht hb] [et [eb _]]].
    f_equal; [eapply ht; eauto|]. eapply hb; eauto.
    rw !map_app !MC.tag_context_tags !PCUICCases.fix_context_length tags len. reflexivity.
  - match goal with h : eq_mfixpoint _ _ _ _ |- _ => rename h into em end.
    have len := All2_length em. apply All2_forallb_eq.
    eapply All2_All_mix_left in em; [|exact X].
    eapply All2_impl; [exact em|]. intros a b [[ht hb] [et [eb _]]].
    f_equal; [eapply ht; eauto|]. eapply hb; eauto.
    rw !map_app !MC.tag_context_tags !PCUICCases.fix_context_length tags len. reflexivity.
  - match goal with h : onPrims _ _ _ _ |- _ => inversion h; subst end.
    all: cbn in X |- *; try reflexivity.
    destruct X as [ht [hd hv]]. f_equal; [f_equal|].
    + apply All2_forallb_eq. eapply All2_All_mix_left in X3; [|exact hv].
      eapply All2_impl; [exact X3|]. intros x y [ih hxy]. eapply ih; eauto.
    + eapply hd; eauto.
    + eapply ht; eauto.
  - eapply IHt; eauto.
  - f_equal; [eapply IHt1|eapply IHt2]; eauto.
  - eapply IHt; eauto.
Qed.

Lemma entry_case_instance Σ nfix ds nfixed propositional ind u t Δ Δ' :
  map snd Δ = map snd Δ' ->
  check_entry_case nfix ds nfixed propositional Σ ind Δ t =
  check_entry_case nfix ds nfixed propositional Σ ind Δ' (subst_instance u t).
Proof.
  intros tags. destruct t; try reflexivity. destruct t; try reflexivity.
  destruct n; [|reflexivity]. cbn.
  have prop_eq : Sort.is_propositional (subst_instance_sort u p.(psort)) =
      Sort.is_propositional p.(psort) by destruct p.(psort).
  rw prop_eq.
  f_equal.
  - f_equal.
    + f_equal.
      * f_equal. rw forallb_map. apply forallb_ext. intros param.
        now apply (annotated_body_instance nfix ds nfixed propositional u param Δ Δ' []).
      * rw forallb_map. apply forallb_ext. intros index.
        now apply (annotated_body_instance nfix ds nfixed propositional u index Δ Δ' []).
    + eapply (annotated_body_instance nfix ds nfixed propositional u _ _ _ []).
      now rw !map_app tags.
  - rw mapi_map. apply MC.forallb_mapi_ext.
    induction brs as [|br brs ih]; constructor; [|exact ih]. intros k.
    unfold check_branch. cbn. eapply (annotated_body_instance nfix ds nfixed propositional u _ _ _ []).
    now rw !map_app tags.
Qed.

Lemma annotated_definition_instance Σ nfix ds nfixed propositional ind u rarg t Δ Δ' :
  map snd Δ = map snd Δ' ->
  check_annotated_definition nfix ds nfixed propositional Σ ind Δ rarg t =
  check_annotated_definition nfix ds nfixed propositional Σ ind Δ' rarg (subst_instance u t).
Proof.
  induction t in rarg, Δ, Δ' |- *; intros tags;
    cbn [check_annotated_definition subst_instance subst_instance_constr]; try reflexivity.
  - now apply IHt.
  - destruct rarg; [reflexivity|].
    rw (MC.context_tags_length _ _ tags) AnnotationScopes.annotation_vars_instance.
    f_equal; [f_equal|].
    + eapply (annotated_body_instance _ _ _ _ u _ _ _ []); cbn; now rw tags.
    + apply IHt3. cbn. now rw tags.
  - destruct rarg; [|reflexivity].
    exact (entry_case_instance Σ nfix ds nfixed propositional ind u (tCase indn p t brs) Δ Δ' tags).
  - f_equal.
    + now apply (annotated_body_instance _ _ _ _ u _ _ _ []).
    + now apply IHt2.
Qed.

Lemma entry_case_names Σ nfix ds nfixed propositional ind t t' Δ Δ' :
  map snd Δ = map snd Δ' -> upto_names t t' ->
  check_entry_case nfix ds nfixed propositional Σ ind Δ t =
  check_entry_case nfix ds nfixed propositional Σ ind Δ' t'.
Proof.
  intros tags eqt. destruct t; inversion eqt; subst; try reflexivity.
  destruct t; inversion X0; subst; try reflexivity.
  destruct n; [|reflexivity]. cbn.
  destruct X as [epars [eindices [[sort_eq] [_ [ectx ereturn]]]]]. rw -sort_eq.
  f_equal.
  - f_equal.
    + f_equal.
      * f_equal. apply All2_forallb_eq.
        eapply All2_impl; [exact epars|]. intros a b hab.
        eapply annotated_body_upto; eauto.
      * apply All2_forallb_eq.
        eapply All2_impl; [exact eindices|]. intros a b hab.
        eapply annotated_body_upto; eauto.
    + eapply annotated_body_upto; eauto.
      rw !map_app !MC.tag_context_tags tags (All2_length ectx). reflexivity.
  - apply MC.forallb_mapi_All2. eapply All2_impl; [exact X1|].
    intros a b [bctx ebody] k. unfold check_branch.
    eapply annotated_body_upto; eauto.
    rw !map_app tags. f_equal. apply MC.tag_branch_context_tags. exact (All2_length bctx).
Qed.

Lemma annotated_definition_names Σ nfix ds nfixed propositional ind rarg t t' Δ Δ' :
  map snd Δ = map snd Δ' -> upto_names t t' ->
  check_annotated_definition nfix ds nfixed propositional Σ ind Δ rarg t =
  check_annotated_definition nfix ds nfixed propositional Σ ind Δ' rarg t'.
Proof.
  induction t in rarg, t', Δ, Δ' |- *; intros tags eqt;
    inversion eqt; subst; cbn [check_annotated_definition]; try reflexivity.
  - eapply IHt; eauto.
  - destruct rarg; [reflexivity|].
    rw (MC.context_tags_length _ _ tags).
    f_equal; [f_equal|].
    + eapply AnnotationScopes.annotation_vars_names; eauto.
    + eapply annotated_body_upto; eauto; cbn; now rw tags.
    + eapply IHt3; eauto; cbn; now rw tags.
  - destruct rarg; [now apply entry_case_names|reflexivity].
  - f_equal.
    + eapply annotated_body_upto; eauto.
    + eapply IHt2; eauto.
Qed.
End AnnotatedBody.


(** The entry-lift check depends on the lambda and product prefixes. *)
Import PCUICEnvironment RecursionSyntax PCUICFixPremGuard.

Lemma check_entry_lifts_inst remaining body σ :
  check_entry_lifts remaining body = true ->
  check_entry_lifts remaining (inst σ body) = true.
Proof.
  induction body in remaining, σ |- *; destruct remaining as [|remaining_binders];
    cbn [check_entry_lifts inst]; try discriminate; auto.
  - intros _. destruct (σ n); reflexivity.
  - move/andP => [arity_checked entry_checked].
    destruct (strip_prods (S remaining_binders) body1) as [[tele result]|] eqn:prefix;
      [|discriminate].
    destruct (Prefix.strip_prods_inst _ _ _ _ σ prefix) as [translated _].
    rw translated. cbn. now apply IHbody2.
Qed.

Lemma check_entry_lifts_instance remaining body u :
  check_entry_lifts remaining (subst_instance u body) = check_entry_lifts remaining body.
Proof.
  induction body in remaining |- *; destruct remaining as [|remaining_binders];
    cbn [check_entry_lifts subst_instance subst_instance_constr]; try reflexivity; auto.
  rw Prefix.strip_prods_instance.
  destruct (strip_prods (S remaining_binders) body1) as [[tele result]|]; cbn;
    now rw ?IHbody2.
Qed.

Lemma check_entry_lifts_names remaining t t' :
  upto_names t t' -> check_entry_lifts remaining t -> check_entry_lifts remaining t'.
Proof.
  induction t in remaining, t' |- * using term_forall_list_ind;
    intros names; inversion names; subst; destruct remaining;
    cbn [check_entry_lifts]; try discriminate; try reflexivity; try assumption.
  all: try solve [eauto].
  move/andP=> [arity inner]. apply/andP; split.
  - destruct (strip_prods (S remaining) t1) as [[tele result]|] eqn:found; cbn in arity; [|discriminate].
    edestruct UniformScopes.strip_prods_names as (tele' & result' & -> & same); eassumption.
  - eapply IHt2; eassumption.
Qed.
