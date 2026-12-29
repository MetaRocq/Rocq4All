(* Distributed under the terms of the MIT license. *)
(** Mutual blocks with no calls. Classify them on the common skeleton,
    then check binder removal on the full annotations of every member. *)
From Stdlib Require Import ssreflect ssrbool Bool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICRecursionSyntaxLemmas PCUICGuardSpecification PCUICGuardObligations PCUICInstDef PCUICSigmaCalculus
  PCUICInduction PCUICInstConv PCUICRecursionSyntax PCUICUnivSubst
  PCUICGuardCorrectSpec PCUICFixObligation PCUICContextInsertion PCUICLiftSubst
  PCUICBodyWeakeningEnv PCUICReflect PCUICAnnotationSkeleton PCUICNamelessDef.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape
  PCUICGuardCorrectProofs PCUICFixShapeSkeleton PCUICFixShapeInst PCUICFixShapeAlpha
  PCUICFixShapeUnivSubst PCUICStructuralGuardCorrect PCUICNestedStructural
  PCUICListMethodCorrect TemplateStructuralGuard TemplateStructuralGuardTyping.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification.
Set Default Goal Selector "!".

Module Nonrecursive.
Import FixShape ClosedBlock.
Module Old := MethodStructural.

(** A substitution for the ambient variables cannot create or remove
    references to the intervening mutual binders. *)
Lemma lifted_free t k n h :
  noccur_plain_idx (h + k) n (lift (k + n) h t).
Proof.
  induction t using term_forall_list_ind in h |- *; cbn in *;
    autorewrite with map; try reflexivity.
  1: { destruct (Nat.leb_spec h n0); cbn; apply/orP;
      [right; apply Nat.leb_le|left; apply Nat.ltb_lt]; lia. }
  all: unfold test_def, map_def, map_def_su, map_branch_k in *; cbn in *; autorewrite with map;
    rw ?Nat.add_assoc; solve_all; try easy; eauto.
Qed.

Lemma free_inst t k n σ :
  noccur_plain_idx k n (inst (up (k + n) σ) t) = noccur_plain_idx k n t.
Proof.
  induction t using term_forall_list_ind in k |- *; cbn in *;
    autorewrite with map; try reflexivity.
  1: { unfold up. destruct (Nat.leb_spec (k + n) n0); [|cbn; now rw (proj2 (Nat.leb_gt _ _) H)].
    rw -lift0_rename.
    rw (lifted_free _ k n 0) orb_true_r. reflexivity. }
  all: unfold test_def, map_def, map_def_su in *; cbn in *; autorewrite with map;
    rw ?inst_up_up ?Nat.add_assoc; solve_all; try easy;
    repeat progress (f_equal; solve_all; try solve [rw inst_up_up Nat.add_assoc; auto]).
Qed.

Lemma free_su t k n u :
  noccur_plain_idx k n (subst_instance u t) = noccur_plain_idx k n t.
Proof.
  induction t using term_forall_list_ind in k |- *; cbn in *;
    autorewrite with map; try reflexivity.
  all: unfold test_def, map_def, map_def_su in *; cbn in *; autorewrite with map;
    solve_all; try easy; repeat progress (f_equal; solve_all).
Qed.

Definition free (mf : mfixpoint) :=
  forallb (fun d => noccur_plain_idx 0 #|mf| d.(dbody)) mf.
Definition independent mf := free (map guard_skeleton_def mf).

Lemma independent_inst mf σ :
  independent (inst_mfix mf σ) = independent mf.
Proof.
  unfold independent. rw guard_skeleton_inst_mfix.
  unfold free, inst_mfix. rw forallb_map length_map.
  apply forallb_ext. intro d. apply (free_inst _ 0).
Qed.

Lemma independent_su mf u :
  independent (subst_instance_mfix mf u) = independent mf.
Proof.
  unfold independent. rw guard_skeleton_subst_instance_mfix.
  unfold free, subst_instance_mfix. rw forallb_map length_map.
  apply forallb_ext. intro d. apply free_su.
Qed.

(** The type of a well-formed member has a telescope. A bare variable
    would let substitution introduce a fresh outer lift. Refuse that
    shape and any annotation that still mentions a recursive binder. *)
Definition shape_ok n (d : def sort term) :=
  match (canonical_def d).(dtype) with
  | tRel _ => false
  | _ => avoids_binders n 0 d.(dbody)
  end.

(** The depth of a definition ([PCUICGuardDepth.def_depth]) must not move
    under substitution. Once the abstractions of the body that face a
    product of the type are peeled, the rest of the body is not a variable
    of the context (index at least the number [k] of peeled abstractions),
    and the rest of the type is not a variable under lifts. *)
Fixpoint rel_up (T : term) : bool :=
  match T with
  | tUp _ _ T' => rel_up T'
  | tRel _ => true
  | _ => false
  end.

Fixpoint settled (k : nat) (b T : term) {struct b} : bool :=
  match b with
  | tLambda _ _ _ _ _ b' =>
    match head_prod T with
    | Some B => settled (S k) b' B
    | None => negb (rel_up T)
    end
  | tRel i => Nat.ltb i k && negb (rel_up T)
  | _ => negb (rel_up T)
  end.

Definition valid n (d : def sort term) :=
  shape_ok n d && settled 0 d.(dbody) d.(dtype).

Definition entry0 n (d : def sort term) :=
  if shape_ok n d then
    mk_fix_obligation [] (remove_binders n 0 d.(dbody))
      (canonical_def d).(dtype) (canonical_def d).(dsort)
  else annotation_mismatch.

Definition entry n (d : def sort term) :=
  if valid n d then
    mk_fix_obligation [] (remove_binders n 0 d.(dbody))
      (canonical_def d).(dtype) (canonical_def d).(dsort)
  else annotation_mismatch.

Lemma rel_up_inst T σ : rel_up T = false -> rel_up (inst σ T) = false.
Proof. induction T; cbn; intro h; try reflexivity; try discriminate. now apply IHT. Qed.

Lemma rel_up_su T u : rel_up (subst_instance u T) = rel_up T.
Proof. induction T; cbn; try reflexivity. exact IHT. Qed.

Lemma head_prod_inst_none T σ :
  head_prod T = None -> rel_up T = false -> head_prod (inst σ T) = None.
Proof. induction T; cbn; intros h r; try reflexivity; try discriminate. now apply IHT. Qed.

Lemma up_one_bound k τ :
  (forall i, i < k -> τ i = tRel i) -> forall i, i < S k -> up 1 τ i = tRel i.
Proof.
  intros h [|i] lt; [reflexivity|]. unfold up. cbn [Nat.leb]. replace (S i - 1) with i by lia. rw (h i ltac:(lia)). reflexivity.
Qed.

Lemma settled_inst b : forall k T σ τ,
  (forall i, i < k -> τ i = tRel i) -> settled k b T = true ->
  settled k (inst τ b) (inst σ T) = true.
Proof.
  induction b; intros lvl T σ τ bound ok; cbn in ok |- *;
    try solve [apply negb_true_iff, rel_up_inst; now apply negb_true_iff].
  - apply andb_prop in ok as [lt ok]. apply Nat.ltb_lt in lt. rw (bound _ lt). cbn.
    apply andb_true_intro. split; [now apply Nat.ltb_lt|].
    apply negb_true_iff, rel_up_inst. now apply negb_true_iff.
  - destruct (head_prod T) as [B|] eqn:e.
    + destruct (PCUICGuardDepth.head_prod_inst T σ B e) as [σ' e']. rw e'.
      apply IHb3; [now apply up_one_bound|exact ok].
    + apply negb_true_iff in ok. rw (head_prod_inst_none _ σ e ok).
      apply negb_true_iff, rel_up_inst. exact ok.
Qed.

Lemma settled_su b u : forall k T,
  settled k (subst_instance u b) (subst_instance u T) = settled k b T.
Proof.
  induction b; intros lvl T; cbn; rw ?rel_up_su; try reflexivity.
  rw PCUICGuardDepth.head_prod_si. destruct (head_prod T); cbn; [apply IHb3|reflexivity].
Qed.

Lemma settled_depth b : forall k T σ τ,
  (forall i, i < k -> τ i = tRel i) -> settled k b T = true ->
  PCUICGuardDepth.matched_depth (inst τ b) (inst σ T) = PCUICGuardDepth.matched_depth b T.
Proof.
  induction b; intros lvl T σ τ bound ok; cbn in ok |- *; try reflexivity.
  - apply andb_prop in ok as [lt _]. apply Nat.ltb_lt in lt. now rw (bound _ lt).
  - destruct (head_prod T) as [B|] eqn:e.
    + destruct (PCUICGuardDepth.head_prod_inst T σ B e) as [σ' e']. rw e'. f_equal.
      apply (IHb3 (S lvl)); [now apply up_one_bound|exact ok].
    + apply negb_true_iff in ok. now rw (head_prod_inst_none _ σ e ok).
Qed.

Definition steps (mf : mfixpoint) := map (entry #|mf|) mf.
Definition accepts Σ mf := independent mf || Old.accepts Σ mf.
Definition obligations Σ mf := if independent mf then steps mf else Old.obligations Σ mf.

Lemma entry0_free n d : shape_ok n d = true -> avoids_binders n 0 d.(dbody) = true.
Proof. unfold shape_ok. destruct (dtype (canonical_def d)); auto; discriminate. Qed.

Lemma entry0_inst n d σ : shape_ok n d = true ->
  entry0 n (map_def (inst σ) (inst (up n σ)) d) = inst_ob σ (entry0 n d).
Proof.
  intro ok. have lifted := lift_remove_binders _ _ _ (entry0_free _ _ ok).
  unfold entry0. rw ok. unfold shape_ok, canonical_def in *.
  cbn [map_def map_def_su dbody dtype dsort inst_ob ob_ctx ob_term ob_type ob_sort length] in *.
  have body : inst (up n σ) d.(dbody) = lift0 n (inst σ (remove_binders n 0 d.(dbody))).
  { rw (inst_ext _ _ (@up_Upn n σ) d.(dbody)) -{1}lifted inst_upn_lift. reflexivity. }
  rw body.
  unfold avoids_binders, inst_ob. cbn [ob_ctx ob_term ob_type ob_sort length].
  rw remove_binders_lift eqb_refl (inst_ext _ _ (up_0 σ)).
  rw strip_up_s_inst.
  revert ok. generalize (dtype d) (dsort d).
  intros t. induction t; intros level ok; try discriminate; try reflexivity.
  all: try solve [apply IHt; exact ok].

Qed.

Lemma entry0_su n d u : shape_ok n d = true ->
  entry0 n (map_def_su (subst_instance_sort u) (subst_instance u) (subst_instance u) d) =
  si_ob u (entry0 n d).
Proof.
  intro ok. have lifted := lift_remove_binders _ _ _ (entry0_free _ _ ok).
  unfold entry0. rw ok. unfold shape_ok, canonical_def in *.
  cbn [map_def_su dbody dtype dsort] in *.
  have body : subst_instance u d.(dbody) = lift n 0 (subst_instance u (remove_binders n 0 d.(dbody))).
  { rw -{1}lifted subst_instance_lift. reflexivity. }
  rw body strip_su. unfold avoids_binders. rw remove_binders_lift eqb_refl.
  destruct (RecursionSyntax.strip_up_s (dtype d) (dsort d)) as [t s].
  destruct t; try discriminate; reflexivity.
Qed.

Lemma entry_free n d : valid n d = true -> avoids_binders n 0 d.(dbody) = true.
Proof. intro ok. apply andb_prop in ok as [ok _]. exact (entry0_free _ _ ok). Qed.

Lemma entry_inst n d σ : valid n d = true ->
  entry n (map_def (inst σ) (inst (up n σ)) d) = inst_ob σ (entry n d).
Proof.
  intro ok. unfold entry. rw ok. apply andb_prop in ok as [ok st].
  have h := entry0_inst n d σ ok. unfold entry0 in h. rw ok in h.
  unfold valid. cbn [map_def map_def_su dbody dtype].
  rw (settled_inst _ 0 _ σ (up n σ) ltac:(intros; lia) st) andb_true_r. exact h.
Qed.

Lemma entry_su n d u : valid n d = true ->
  entry n (map_def_su (subst_instance_sort u) (subst_instance u) (subst_instance u) d) =
  si_ob u (entry n d).
Proof.
  intro ok. unfold entry. rw ok. apply andb_prop in ok as [ok st].
  have h := entry0_su n d u ok. unfold entry0 in h. rw ok in h.
  unfold valid. cbn [map_def_su dbody dtype].
  rw settled_su st andb_true_r. exact h.
Qed.

Lemma entry_up n t d : entry n (up_def t d) = entry n d.
Proof.
  unfold entry, valid.
  have -> : settled 0 (dbody (up_def t d)) (dtype (up_def t d)) = settled 0 (dbody d) (dtype d)
    by (unfold up_def; cbn; destruct (dbody d); reflexivity).
  reflexivity.
Qed.

Lemma transfer Σ Σ' mf :
  answers_alike Σ Σ' lookup_ind -> accepts Σ mf = true ->
  accepts Σ' mf = true /\ obligations Σ' mf = obligations Σ mf.
Proof.
  unfold accepts, obligations. destruct (independent mf); [easy|].
  exact (Old.transfer _ _ _).
Qed.

Lemma raised Σ mf mf' (h : raised_mfix mf mf') :
  accepts Σ mf' = accepts Σ mf /\ obligations Σ mf' = obligations Σ mf.
Proof.
  destruct (Old.raised Σ _ _ h) as [test obs].
  have sk : independent mf' = independent mf.
  { unfold independent. now rw !map_guard_skeleton (raised_mfix_skeleton _ _ h). }
  have len : #|mf'| = #|mf| by (symmetry; exact (Forall2_length h)).
  unfold accepts, obligations, steps. rw sk test obs len.
  rw (raised_mfix_map (entry #|mf|) _ _ (entry_up #|mf|) h). now split.
Qed.

Lemma valid_steps {gc : GuardChecker} {cf : checker_flags} (Σ : global_env_ext) Γ mf :
  All (on_obligation (@typing cf gc Σ) Γ) (steps mf) ->
  forall d, In d mf -> valid #|mf| d = true.
Proof.
  unfold steps. generalize #|mf|. intros n ty.
  induction mf as [|a l ih]; [inversion 1|].
  inversion ty as [|? ? [typed _] rest]; subst.
  intros d [<-|inside]; [|exact (ih rest d inside)].
  unfold entry in typed. destruct (valid n a); [reflexivity|].
  exact (False_rect _ (typing_annotation_mismatch typed)).
Qed.

Lemma nested_inst {gc : GuardChecker} {cf : checker_flags} {pc : PositivityCriterion}
    (Σ : global_env_ext) (well : @wf pc cf gc Σ) mf σ :
  accepts Σ.1 mf = true -> accepts Σ.1 (inst_mfix mf σ) = true /\
  forall Γ, All (on_obligation (@typing cf gc Σ) Γ) (obligations Σ.1 mf) ->
    obligations Σ.1 (inst_mfix mf σ) = map (inst_ob σ) (obligations Σ.1 mf).
Proof.
  unfold accepts, obligations. rw independent_inst. destruct (independent mf).
  - intros _. split; [reflexivity|]. intros Γ ty.
    unfold steps, inst_mfix. rw length_map !map_map.
    apply map_ext_in. intros d member. apply entry_inst. exact (valid_steps Σ Γ mf ty d member).
  - exact (Old.nested_inst (gc:=gc) Σ well mf σ).
Qed.

Lemma depth_inst {gc : GuardChecker} {cf : checker_flags} {pc : PositivityCriterion}
    (Σ : global_env_ext) (well : @wf pc cf gc Σ) mf σ :
  accepts Σ.1 mf = true ->
  forall Γ, All (on_obligation (@typing cf gc Σ) Γ) (obligations Σ.1 mf) ->
    map PCUICGuardDepth.def_depth (inst_mfix mf σ) = map PCUICGuardDepth.def_depth mf.
Proof.
  unfold accepts, obligations. destruct (independent mf).
  - intros _ Γ ty. unfold inst_mfix. rw map_map.
    apply map_ext_in. intros d member.
    have ok := valid_steps Σ Γ mf ty d member. apply andb_prop in ok as [_ st].
    unfold PCUICGuardDepth.def_depth. cbn [map_def map_def_su dbody dtype].
    exact (settled_depth _ 0 _ σ (up #|mf| σ) ltac:(intros; lia) st).
  - exact (Old.depth_inst (gc:=gc) Σ well mf σ).
Qed.

Lemma nested_su {gc : GuardChecker} (Σ : global_env_ext) mf u :
  accepts Σ.1 mf = true -> accepts Σ.1 (subst_instance_mfix mf u) = true /\
  forall (cf : checker_flags) Γ, All (on_obligation (@typing cf gc Σ) Γ) (obligations Σ.1 mf) ->
    obligations Σ.1 (subst_instance_mfix mf u) = map (si_ob u) (obligations Σ.1 mf).
Proof.
  unfold accepts, obligations. rw independent_su. destruct (independent mf).
  - intros _. split; [reflexivity|]. intros cf Γ ty.
    unfold steps, subst_instance_mfix. rw length_map !map_map.
    apply map_ext_in. intros d member. apply entry_su. exact (valid_steps Σ Γ mf ty d member).
  - exact (Old.nested_su (gc:=gc) Σ mf u).
Qed.

Definition template : TemplateGuardChecker :=
  {| template_guard := fun u decl retro ds co Γ defs =>
       if co then false else free (map template_guard_definition defs) ||
         @template_guard Old.template u decl retro ds false Γ defs |}.
End Nonrecursive.
