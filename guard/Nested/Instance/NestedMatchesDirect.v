(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool Lia Bool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification PCUICPositivityDefault.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ConsistencySpec.
From MetaRocq.SetModel Require ModelNoInductives.
From MetaRocq.SetModel Require Import GuardShape PositivityShape ModelAxioms ModelNestedShapeC.
From MetaRocq.SetModel Require Import GuardInst PositivityInst NestedDirectConsistency NestedGuardDirect.
From MetaRocq.SetModel Require Import ModelLeanGuard ReplaySelection.

From MetaRocq.PCUIC Require Import PCUICLiftSubst PCUICAstUtils PCUICInduction PCUICRecursionSyntax PCUICFixObligation.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape PCUICGuardCorrectProofs
  PCUICNestedStructural PCUICNestedStructuralCorrect PCUICNestedMatches PCUICNestedMatchesCorrect.
From MetaRocq.SetModel Require Import NestedListGuardDirect Nonrecursive RecursorView.

Module NestedMatchesDirect (Import Z : IZFU) (Import C : ChoiceOp Z).
Module D := NestedListGuardDirectCore Z C.
Module R := ModelLeanGuardF Z C D.
Import D R L NestedMatches ClosedBlock.
Set Default Goal Selector "!".

Lemma free_at t k n i :
    k <= i -> i < k + n -> noccur_plain_idx k n t -> noccur_plain_idx i 1 t.
Proof.
  induction t using term_forall_list_ind in k,i |- *; cbn in *;
    intros lo hi h; try exact h; try easy.
  { move/orP: h => [/Nat.ltb_lt l|/Nat.leb_le r]; apply/orP.
    + left. apply Nat.ltb_lt. lia.
    + right. apply Nat.leb_le. lia. }
  all: unfold test_def in *; cbn in *; solve_all;
    match goal with
    | H : forall _ _, _ -> _ -> _ -> _, h : is_true _ |- _ =>
      eapply H; [idtac|idtac|exact h]; lia
    end.
Qed.

(** Contraction preserves dependence on recursive values. Outside the
    domain of a lambda its graph application is empty. A member of the
    uncontracted application proves that the argument is in the domain.
    Since both the domain and the local argument are independent of
    the block, the same beta step is then valid in both environments. *)
Section Contraction.
Context (g : genv) (v : valuation) (k n : nat).

Definition agree_outside (ρ σ : nat -> ZFSet) :=
  forall j, j < k \/ k+n <= j -> ρ j ≡ σ j.

Lemma independent_eq ρ σ t : agree_outside ρ σ ->
    noccur_plain_idx k n t -> interp g v ρ t ≡ interp g v σ t.
Proof.
  intros same free. apply (interp_noccur_idx g v t (fun j => (k <=? j) && (j <? k+n))).
  - intros j. move/andP => [/Nat.leb_le lo /Nat.ltb_lt hi]. exact (free_at t k n j lo hi free).
  - intros j outside. apply same. move/andb_false_iff: outside => [/Nat.leb_gt lo|/Nat.ltb_ge hi]; auto.
Qed.

Definition both_steps ρ σ t t' : SProp :=
  interp g v ρ t ≡ interp g v ρ t' ∧ interp g v σ t ≡ interp g v σ t'.

Lemma application_steps ρ σ na a b A B f x z :
    agree_outside ρ σ ->
    z ∈ interp g v ρ (tApp na a b A B f x) ->
    both_steps ρ σ (tApp na a b A B f x) (RecursorView.apply_rule k n na a b A B f x).
Proof.
  intros same member. unfold RecursorView.apply_rule.
  destruct (_ && _) eqn:enabled; [|split; reflexivity].
  destruct f; try (split; reflexivity).
  destruct (noccur_plain_idx k n f1) eqn:free; [|split; reflexivity].
  pose proof (proj1 (andb_prop _ _ enabled)) as local. destruct x; try discriminate.
  cbn [RecursorView.local] in local. apply Nat.ltb_lt in local.
  cbn [interp] in member. destruct (Sort.is_propositional b) eqn:bs.
  { destruct (ZFinempty _ member). }
  destruct (Sort.is_propositional sB) eqn:rs.
  { destruct (ZFinempty _ (transpS (fun Y => z ∈ Y) (app_empty _) member)). }
  pose proof (app_lam_dom _ _ _ _ member) as inside.
  split; cbn [interp]; rw bs rs; refine (trans (app_lam _ _ _ _) (sym (interp_subst0 g v (tRel n0) f3 _))).
  - exact inside.
  - refine (transpS (fun Y => _ ∈ Y) (independent_eq _ _ f1 same free) _).
    exact (transpS (fun y => y ∈ _) (same _ (or_introl local)) inside).
Qed.

Lemma rule_steps ρ σ t : agree_outside ρ σ ->
    forall z, z ∈ interp g v ρ t -> both_steps ρ σ t (RecursorView.rule k n t).
Proof.
  intro same. revert t. fix ih 1. intros t z mem. destruct t;
    rw RecursorView.rule_eq; destruct (noccur_plain_idx _ _ _); try (split; reflexivity).
  cbn [interp] in mem. destruct (Sort.is_propositional sB) eqn:info; [destruct (ZFinempty _ mem)|].
  destruct (app_elem _ _ _ mem) as [p hp].
  destruct (ih t3 p hp) as [ef eg].
  pose proof (fequal (fun F => app F (interp g v ρ t4)) ef) as eq1.
  pose proof (fequal (fun F => app F (interp g v σ t4)) eg) as eq2.
  destruct (application_steps ρ σ na sA sB t1 t2 (RecursorView.rule k n t3) t4 z same
    ltac:(cbn [interp]; rw info; exact (transpS (fun Y => z ∈ Y) eq1 mem))) as [e1 e2].
  unfold both_steps. cbn [interp] in e1, e2 |- *. rw info in e1, e2 |- *.
  split; [exact (trans eq1 e1)|exact (trans eq2 e2)].
Qed.

Theorem rule_agreement ρ σ t : agree_outside ρ σ ->
    interp g v ρ (RecursorView.rule k n t) ≡ interp g v σ (RecursorView.rule k n t) ->
    interp g v ρ t ≡ interp g v σ t.
Proof.
  intros same eq. apply ZFext; intros z mem.
  - destruct (rule_steps ρ σ t same z mem) as [e1 e2].
    exact (transpS (fun Y => z ∈ Y) (trans e1 (trans eq (sym e2))) mem).
  - destruct (rule_steps σ ρ t (fun i hi => sym (same i hi)) z mem) as [e1 e2].
    exact (transpS (fun Y => z ∈ Y) (trans e1 (trans (sym eq) (sym e2))) mem).
Qed.
End Contraction.

(** Any computational constructor carries a tag. Its interpretation
    therefore supplies a member to [rule_steps]. One evaluation with
    a typed result suffices to validate the contracted application at
    every assignment of the mutually recursive variables. *)
Lemma constructor_rule {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) g
    (env : guard_environment (cf:=cf) Σ g) v i md id u args k n t ρ :
    declared_inductive Σ i md id -> ind_informative id ->
    Sort.is_propositional id.(ind_sort) = false ->
    satisfies v (global_ext_constraints Σ) ->
    interp g v ρ t ∈ g.(g_ind) i u v args ->
    forall σ, agree_outside k n ρ σ ->
      interp g v σ t ≡ interp g v σ (RecursorView.rule k n t).
Proof.
  intros decl info sort hv mem σ outside.
  destruct (ge_ind_sub Σ g env i md id u v args _ decl info hv mem) as [_ [sem _]].
  unfold ind_sem in sem. apply ZFincomp in sem.
  destruct sem as [_ [c [bs [eq _]]]]. unfold ctor_val in eq. rw sort in eq.
  refine (sndS (rule_steps g v k n ρ σ t outside (setSingl (tag c)) _)).
  refine (transpS (fun X => setSingl (tag c) ∈ X) (sym eq) _).
  apply ZFinpairing. now left.
Qed.

(** The following relations describe annotated bodies in the proof.
    They are independent of the executable policy. At depth [h] the
    predecessor is variable 0 and the recursive function is variable [h].
    Multiple uses of the same result are allowed, including under a
    method applied to the predecessor. *)
Inductive reads (i : inductive) : nat -> term -> Prop :=
| read_free h t : noccur_plain_idx h 1 t -> reads i h t
| read_call_here h na a b A B :
    reads i h (tApp na a b A B (tRel h) (tRel 0))
| read_app h na a b A B f t : reads i h f -> reads i h t ->
    reads i h (tApp na a b A B f t)
| read_method h na a b A B n s r C t : reads i (S h) t ->
    reads i h (tApp na a b A B (tLambda n s r (ty i) C t) (tRel 0))
| read_rule h t : reads i h (RecursorView.rule h 1 t) -> reads i h t.

Inductive descent (i : inductive) : nat -> term -> Prop :=
| at_predecessor h t : 2 <= h -> reads i h t -> descent i h t
| on_case_rule h ci p z s :
    ci.(ci_ind) = i -> p.(puinst) = [] -> p.(pparams) = [] -> p.(pindices) = [] ->
    Sort.is_propositional p.(psort) = false ->
    #|z.(bcontext)| = 0 -> #|s.(bcontext)| = 1 ->
    noccur_plain_idx h 1 (RecursorView.rule h 1 z.(bbody)) -> descent i (S h) s.(bbody) ->
    descent i h (tCase ci p (tRel 0) [z;s])
| on_rule h t : descent i h (RecursorView.rule h 1 t) -> descent i h t.

Lemma on_case i h ci p z s :
    ci.(ci_ind) = i -> p.(puinst) = [] -> p.(pparams) = [] -> p.(pindices) = [] ->
    Sort.is_propositional p.(psort) = false ->
    #|z.(bcontext)| = 0 -> #|s.(bcontext)| = 1 ->
    noccur_plain_idx h 1 z.(bbody) -> descent i (S h) s.(bbody) ->
    descent i h (tCase ci p (tRel 0) [z;s]).
Proof.
  intros ei pu pars idx sort lz ls free next. apply on_case_rule; try assumption.
  now rw RecursorView.rule_eq free.
Qed.

Lemma chain_descent i t : forall h obs, chain i h t = Some obs -> descent i h t.
Proof.
  induction t using term_forall_list_ind; intros h obs ok; try discriminate.
  - cbn [chain] in ok. destruct (_ && _) eqn:enabled; [|discriminate].
    apply andb_prop in enabled as [deep sort]. apply Nat.leb_le in deep.
    apply at_predecessor; [lia|].
    destruct (end_view _ _ _ _ _ ok) as [[-> [-> _]]|(a & b & c & A & B & m & -> & nr & -> & eq)].
    + apply read_call_here.
    + apply read_app; [apply read_free|apply read_call_here].
      replace (S h) with (h + 1) by lia. exact (Nonrecursive.lifted_free m h 1 0).
  - destruct t; try discriminate. destruct n; [|discriminate].
    match goal with l : list (branch term) |- _ => rename l into brs end.
    destruct brs as [|z [|s [|]]]; try discriminate.
    cbn [chain] in ok. destruct (valid_case _ _ _ _ _) eqn:valid; [|discriminate].
    destruct (case_view _ _ _ _ _ valid) as [ei [pu [pars0 [idx [sort [lz [ls zv]]]]]]].
    match goal with H : tCaseBrsProp _ _ |- _ => rename H into arm_ih end.
    inversion arm_ih as [|? ? _ rest]; subst. inversion rest as [|? ? [_ ih] _]; subst.
    apply on_case; try assumption; try reflexivity.
    + rw zv. reflexivity.
    + exact (ih _ _ ok).
Qed.

Section Chain.

Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (g : genv) (env : guard_environment (cf:=cf) Σ g)
  (v : valuation) (γ : nat -> ZFSet) (kn : kername) (j : nat) (md : mutual_inductive_body)
  (decl : declared_minductive Σ.1 kn md) (shape : unary (mkInd kn j) md = true).
Let i := mkInd kn j.
Let U := g.(g_ind) i [] v [].
Let nest := direct_fields g kn md [] v.
Let w := PCUICUnivSubstitutionConv.subst_instance_valuation [] v.

Lemma predecessor (P : AC.fam) id cd pv iv bs x :
  nth_error md.(ind_bodies) j = Some id -> nth_error id.(ind_ctors) 1 = Some cd ->
  #|pv| = md.(ind_npars) -> ctor_fits g w md id pv iv 1 bs -> x ≡ ctor_val id 1 bs ->
  nest_ih nest j 1 P (tenv g w (ctel cd) (penv g w md pv) bs) ->
  let y := nth 0 (g.(g_branch) i 1 [] v [] [] x) ∅ in y ∈ U ∧ P j [] y.
Proof.
  destruct (unary_view _ _ shape) as (np & _ & b & z & s & a & hi & sort & _ & ct & _ & args & hb & ht).
  cbn [inductive_ind] in hi.
  intros h k len fit ex ih y. rw hi in h. injection h as <-.
  rw ct in k. injection k as <-.
  rw np in len. destruct pv as [|p pv]; [|discriminate].
  have br := ge_branch Σ g env i 1 md b [] v [] [] x (conj decl hi) s
    (ltac:(now rw ct)).
  unfold ctor_fits in fit. rw ct in fit. destruct fit as [size [tel _]].
  set (F := tenv g w (ctel s) (penv g w md []) bs).
  have lt : 0 < #|cstr_args s| by now rw args.
  assert (lookup : y ≡ F 0).
  { refine (trans (fequal (fun l => nth 0 l ∅) br) _).
    unfold branch_sem. rw ct. cbn [nth_error].
    rw (branch_fields_rel _ _ _ _ sort) -(eqS_nat _ _ size) (nth_map_seq _ _ _ _ lt).
    exact (fequal (fun l => tenv g w (ctel s) (penv g w md []) l 0)
      (trans (fequal (branch_bs b #|bs|) ex) (dec_ctor_val _ _ _ sort))). }
  split.
  - refine (transpS (fun z => z ∈ U) (sym lookup) _).
    have hr : nth_error (ctel s) 0 = Some a by now unfold ctel; rw args.
    pose proof (tsat_nth _ _ _ _ _ _ _ tel hr hb) as member.
    unfold ctel in member. rw args -interp_strip_up ht in member.
    unfold F, ctel. rw args. refine (transpS (fun X => _ ∈ X) _ member).
    exact (sym (interp_subst_instance g v [] _ _ (ge_ok Σ g env))).
  - refine (transpS (P j []) (sym lookup) _).
    have hole : nest j 1 0 = Some (hole_occ 0 (fun _ => AC.fcode j [])).
    { unfold nest, direct_fields. rw hi ct. cbn [nth_error]. rw args.
      cbn [nth_error]. unfold direct_field. rw hb ht. cbn [ty inductive_mind].
      now rw eqb_refl. }
    exact (hole_ih 0 P _ _ _ j [] (ih 0 _ hole) (eqS_refl _)).
Qed.

Context (d : def sort term) (na : aname) (sa sc : sort)
  (typ : RecursionSyntax.strip_up (dtype d) = tProd na sa sc (ty i) (ty i)) (rel : Sort.is_propositional sc = false).
Let ar := fun _ : nat => 1.
Let fam := fun _ : fnode => j.
Let pars := fun _ : fnode => @nil ZFSet.
Let major := fun t : fnode => pfst t.2.
Let T := fconcl g v γ [d] ar.
Let vals := fvals g v γ [d] ar.
Context (P : AC.fam) (D0 : fnode -> SProp)
  (calls : forall k a y, P k a y -> can_call g v γ [d] ar fam pars major D0 k a y)
  (cases : forall k a y, P k a y -> inspect g kn md [] v 0 nest P k a y).

Definition frame h (ρ : (fnode -> ZFSet) -> nat -> ZFSet) x : SProp :=
  (forall rec, ρ rec 0 ≡ x) ∧ (forall rec, ρ rec h ≡ nth 0 (vals rec) ∅) ∧
  (forall r r' k, k <> h -> ρ r k ≡ ρ r' k).

Lemma chain_set t : dsetn g v 1 t γ = dsetn g v 1 (RecursionSyntax.strip_up t) γ.
Proof. induction t; try reflexivity. exact IHt. Qed.

Lemma chain_concl t : dconcln 1 t = dconcln 1 (RecursionSyntax.strip_up t).
Proof. induction t; try reflexivity. exact IHt. Qed.

Lemma recursive_step h ρ x :
  frame h ρ x -> x ∈ U -> P j [] x ->
  branch_ih D0 T (fun rec => app (ρ rec h) (ρ rec 0)) U.
Proof.
  intros [atx [atf _]] mem small.
  assert (hd : fnodes g v γ [d] ar (0, tup [x])).
  { apply fnodes_intro; [exact (le_n _)|]. cbn [fdty nth_error]. unfold ar. rw chain_set typ.
    exact (pair_in_dsetn g v 0 na sa sc (ty i) (ty i) γ x ∅ rel mem empty_in_oneS). }
  pose proof (call_apps g v γ [d] ar fam pars major D0 j [] x 0 [x]
    [vass na sa (ty i)] (ty i) (calls _ _ _ small)
    (ltac:(cbn [fdty nth_error]; unfold ar; cbn [FixShape.strip_prods]; now rw typ)) eq_refl hd (eqS_refl _) (pfst_pair _ _)) as call.
  unfold fconcl in call. cbn [fst fdty nth_error] in call. unfold ar in call. rw chain_concl typ in call.
  refine (branch_eq _ _ _ _ _ call _).
  intros rec. exact (fequal2 app (sym (atf rec)) (sym (atx rec))).
Qed.

(** Evaluate the same occurrence of the recursive call with a constant
    answer. The frame identifies its argument and recursive binder. *)
Lemma constant_call h ρ x y :
  frame h ρ x -> x ∈ U ->
  app (ρ (fun _ => y) h) (ρ (fun _ => y) 0) ≡ y.
Proof.
  intros [atx [atf _]] mem. refine (trans (fequal2 app (atf _) (atx _)) _).
  unfold vals. rw nth_fvals; [exact (le_n _)|]. cbn [fdty nth_error].
  have strip t : curn g v 1 t γ (fun _ => y) =
                 curn g v 1 (RecursionSyntax.strip_up t) γ (fun _ => y).
  { induction t; try reflexivity. exact IHt. }
  unfold ar. rw strip typ. cbn [curn]. rw rel.
  exact (app_lam U (fun _ => y) x mem).
Qed.

(** A selected branch inherits the membership of the entire case.
    This holds separately for each constant answer used below. *)
Lemma case_result ρ ci (p : predicate term) brs x id k bs br :
    Sort.is_propositional p.(psort) = false ->
    Sort.is_propositional id.(ind_sort) = false ->
    ρ 0 ≡ x -> x ≡ ctor_val id k bs -> nth_error brs k = Some br ->
    interp g v ρ (tCase ci p (tRel 0) brs) ≡
      interp g v (case_scope g v (fun _ => ρ) ci p k br x (fun _ => ∅)) br.(bbody).
Proof.
  intros sort nr major_eq ex hb. cbn [interp]. rw sort.
  set (f := fun k br => interp g v (case_scope g v (fun _ => ρ) ci p k br x (fun _ => ∅)) br.(bbody)).
  refine (trans (fequal (fun z => case_sel z (mapi (fun k br =>
    interp g v (case_scope g v (fun _ => ρ) ci p k br z (fun _ => ∅)) br.(bbody)) brs)) major_eq) _).
  change (case_sel x (mapi f brs) ≡ f k br).
  refine (trans (fequal (fun z => case_sel z (mapi f brs)) ex) _).
  unfold ctor_val. rw nr. refine (trans (case_sel_ctor _ _ _ _) _).
  - rw mapi_length. exact (nth_error_Some_length hb).
  - have h := nth_error_mapi f k brs. rw hb in h.
    rw (nth_error_nth _ _ _ h). reflexivity.
Qed.

(** Only the value of the call at the current predecessor matters.
    The two recursive functions may disagree everywhere else. *)
Lemma reads_eq h t (path : reads i h t) : forall (ρ σ : nat -> ZFSet),
    0 < h -> ρ 0 ∈ U ->
    (forall k, k <> h -> ρ k ≡ σ k) ->
    app (ρ h) (ρ 0) ≡ app (σ h) (σ 0) ->
    interp g v ρ t ≡ interp g v σ t.
Proof.
  induction path; intros ρ σ pos mem same call.
  - apply (interp_noccur_idx g v t (fun k => Nat.eqb k h)).
    + intros k eq. apply Nat.eqb_eq in eq. now subst k.
    + intros k eq. apply same. now apply Nat.eqb_neq.
  - cbn [interp]. destruct (Sort.is_propositional b); [reflexivity|exact call].
  - cbn [interp]. destruct (Sort.is_propositional b); [reflexivity|].
    apply fequal2; [apply IHpath1|apply IHpath2]; assumption.
  - cbn [interp]. destruct (Sort.is_propositional b); [reflexivity|].
    have here := same 0 (ltac:(lia)).
    destruct (Sort.is_propositional r); [exact (fequal (app ∅) here)|].
    refine (trans (app_lam U (fun a => interp g v (scons a ρ) t) _ mem) _).
    refine (trans _ (sym (app_lam U (fun a => interp g v (scons a σ) t) _
      (transpS (fun a => a ∈ U) here mem)))).
    apply IHpath; [lia|exact mem| |exact call].
    intros [|k] neq; [exact here|apply same; lia].
  - apply (rule_agreement g v h 1); [intros q hq; apply same; lia|].
    now apply IHpath.
Qed.

(** Replacing the recursive function by a constant gives a well-typed
    branch result for any answer in [U]. At a leaf obtain this answer
    from one strict recursive call and use [reads_eq] to recover the
    original expression, even if it uses that answer several times. *)
Lemma descent_sound (hv : satisfies v (global_ext_constraints Σ)) h t (path : descent i h t) :
  Box (forall ρ x, frame h ρ x -> x ∈ U -> (2 <= h -> P j [] x) ->
    inspect g kn md [] v 0 nest P j [] x ->
    (forall y, y ∈ U -> interp g v (ρ (fun _ => y)) t ∈ U) ->
    branch_ih D0 T (fun rec => interp g v (ρ rec) t) U).
Proof.
  induction path as [h t deep leaf|h ci p z s ei pu pars0 idx sort lz ls free step [ih]|h t step [ih]];
    constructor; intros ρ x fr mem strict view total.
  - refine (branch_eq _ _ _ _ _ (branch_bind D0 T _ U
      (fun y _ => interp g v (ρ (fun _ => y)) t) U
      (recursive_step h ρ x fr mem (strict deep)) _) _).
    + intros y hy. exact (branch_pure _ _ _ _ (total y hy)).
    + intros rec. apply (reads_eq _ _ leaf); [lia| |exact (sndS (sndS fr) _ rec)|].
      * exact (transpS (fun a => a ∈ U) (sym (fstS fr _)) mem).
      * exact (constant_call _ _ _ _ fr mem).
  - apply (inspect_case g kn md [] v 0 nest γ [d] ar P j [] x D0 ρ ci p (tRel 0)
      [z;s] U view sort (fstS fr)).
    intros id k cd pv iv bs hi hk hp _ fit _ ex hyp Q use.
    destruct (unary_view _ _ shape) as (_ & _ & body & cz & cs & a & hi' & nr & _ & ct & _).
    cbn [inductive_ind] in hi'. rw hi in hi'. injection hi' as <-.
    have choices := hk. rw ct in choices.
    destruct k as [|[|[|k]]]; try discriminate.
    + apply (use z); [reflexivity|reflexivity|].
      pose proof (case_result _ ci p [z;s] x id 0 bs z sort nr (fstS fr (fun _ => x)) ex eq_refl) as result.
      refine (branch_eq _ _ _ _ _ (branch_pure D0 T _ _ (transpS (fun a => a ∈ U) result (total x mem))) _).
      intro rec.
      assert (same : agree_outside h 1 (case_scope g v ρ ci p 0 z x (fun _ => x))
          (case_scope g v ρ ci p 0 z x rec)).
      { intros k outside. unfold case_scope. rw lz. unfold ctx_env. rw Nat.sub_0_r.
        apply (sndS (sndS fr)). lia. }
      exact (rule_agreement g v h 1 _ _ _ same (independent_eq g v h 1 _ _ _ same free)).
    + apply (use s); [intros; congruence|reflexivity|].
      destruct (predecessor P id cd pv iv bs x hi hk hp fit ex (sndS hyp)) as [my sy].
      assert (next : forall y, y ∈ U ->
          interp g v (case_scope g v ρ ci p 1 s x (fun _ => y)) s.(bbody) ∈ U).
      { intros y hy. exact (transpS (fun a => a ∈ U)
          (case_result _ ci p [z;s] x id 1 bs s sort nr (fstS fr (fun _ => y)) ex eq_refl) (total y hy)). }
      unfold case_scope in next |- *. rw ei pu pars0 idx ls in next |- *. cbn [map] in next |- *.
      refine (ih _ (nth 0 (g_branch g i 1 [] v [] [] x) ∅) _ my
        (fun _ => sy) (cases _ _ _ sy) next).
      split; [intros rec; reflexivity|]. split.
      * intros rec. rw ctx_env_after. exact (fstS (sndS fr) rec).
      * intros r r' [|k] neq; [reflexivity|].
        replace (S k) with (1+k) by reflexivity. rw !ctx_env_after.
        apply (sndS (sndS fr)). lia.
  - destruct (unary_view _ _ shape) as (_ & _ & id & cz & cs & a & hi & nr & _ & ct & _).
    have declared : declared_inductive Σ i md id := conj decl hi.
    have info : ind_informative id by left; rw ct; discriminate.
    assert (e : forall r, interp g v (ρ r) t ≡ interp g v (ρ r) (RecursorView.rule h 1 t)).
    { intros r. refine (constructor_rule Σ g env v i md id [] [] h 1 t _
        declared info nr hv (total x mem) _ _).
      intros k outside. apply (sndS (sndS fr)). lia. }
    refine (branch_eq _ _ _ _ _ (ih _ _ fr mem strict view _) (fun r => sym (e r))).
    intros y hy. exact (transpS (fun z => z ∈ U) (e _) (total y hy)).
Qed.
End Chain.


(** A singleton unary block, described on its original annotated syntax. *)
Definition unary_descent (Σ : global_env) mf :=
  exists d na sa sc i n s r A B t md,
    map canonical_def mf = [d] /\ d.(rarg) = 0 /\
    d.(dtype) = tProd na sa sc (ty i) (ty i) /\
    d.(BasicAst.dbody) = tLambda n s r A B t /\
    FixShape.lookup_ind Σ i.(inductive_mind) = Some md /\
    unary i md = true /\ Sort.is_propositional sc = false /\ descent i 1 t.

Lemma checked_descent Σ mf obs :
    check (FixShape.lookup_ind Σ) (map canonical_def mf) = Some obs ->
    unary_descent Σ mf.
Proof.
  intro checked. destruct (check_view _ _ _ checked) as
    (d & na & sa & sc & i & n & s & r & A & B & t & md & l & eq & ar & typ & bod & lk & un & rel & ch & _).
  exists d, na, sa, sc, i, n, s, r, A, B, t, md. repeat split; try assumption.
  exact (chain_descent _ _ _ _ ch).
Qed.

(** The nested-match rule examines exactly one contracted layer of
    branches. The contraction may expose another match. Recover
    descent for the original syntax even in this case. *)
Lemma chain_view i t obs :
    chain i 1 (RecursorView.view 1 1 t) = Some obs -> descent i 1 t.
Proof.
  rw RecursorView.view_eq. destruct (noccur_plain_idx _ _ _).
  - exact (chain_descent i t 1 obs).
  - destruct t; try discriminate; try exact (chain_descent _ _ _ _).
    destruct t; try discriminate. destruct n; [|discriminate].
    match goal with l : list (branch term) |- _ => rename l into brs end.
    destruct brs as [|z [|s [|]]]; try discriminate.
    cbn [map chain]. destruct (valid_case _ _ _ _ _) eqn:valid; [|discriminate].
    destruct (case_view _ _ _ _ _ valid) as [ei [pu [pars [idx [sort [lz [ls zv]]]]]]].
    cbn [bcontext bbody] in lz,ls,zv |- *. intro next.
    apply on_case_rule; try assumption.
    + rw lz in zv. cbn [Nat.add] in zv. now rw zv.
    + cbn [bbody] in next. rw ls in next. apply on_rule.
      exact (chain_descent i _ 2 obs next).
Qed.

Lemma checked_view_descent Σ mf obs :
    check (FixShape.lookup_ind Σ) (map canonical_def (RecursorView.block mf)) = Some obs ->
    unary_descent Σ mf.
Proof.
  intro checked. destruct (check_view _ _ _ checked) as
    (d & na & sa & sc & i & n & s & r & A & B & t & md & l & eq & ar & typ & bod & lk & un & rel & ch & _).
  destruct mf as [|x [|]]; try discriminate. injection eq as <-.
  change (RecursorView.view 0 1 x.(BasicAst.dbody) = tLambda n s r A B t) in bod.
  exists (canonical_def x), na, sa, sc, i, n, s, r, A, B.
  rw RecursorView.view_eq in bod. destruct (noccur_plain_idx _ _ _) eqn:free.
  - exists t, md. repeat split; try assumption. exact (chain_descent _ _ _ _ ch).
  - destruct x as [name ty body arg sort]. cbn [BasicAst.dbody] in bod.
    destruct body; try discriminate. injection bod as <- <- <- <- <- <-.
    exists body3, md. repeat split; try assumption. exact (chain_view _ _ _ ch).
Qed.

Lemma descent_solution {gc0 : GuardChecker} {gc : GuardChecker} {cf : checker_flags} (Σ : global_env_ext) g (env : guard_environment (cf:=cf) (gc:=gc0) Σ g)
    Γ mf (hp : @fix_prems cf gc Σ g Γ mf)
    (hdom0 : forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
      dom_ok g v γ mf)
    (checked : unary_descent Σ.1 mf) :
  Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
    exS (list ZFSet) (uniqueS (fix_sol #|mf| (fix_tys g v γ mf) (fix_bods g v γ mf)))).
Proof.
  destruct checked as
    (d & na & sa & sc & [kn j] & n & s & r & A & B & t & md & eq & ar & typ & bod & lk & un & rel & ch).
  destruct mf as [|x [|]]; try discriminate. injection eq as <-.
  cbn [canonical_def dtype dbody rarg] in typ, bod, ar.
  rw RecursionSyntax.strip_up_s_fst in typ.
  apply lookup_ind_Some in lk. cbn [inductive_mind] in lk.
  have decl : declared_minductive Σ.1 kn md := lookup_global_In' _ _ _ lk.
  destruct hp as (_ & _ & hty & hbod & wf & _).
  have fin : check_recursivity_kind (lookup_env Σ.1) kn Finite.
  { apply (replay_finite Σ [x] kn md [] wf).
    unfold replay_data, major_type, nargs, fdty. cbn [nth_error].
    rw ar. cbn [FixShape.strip_prods]. rw typ. cbn [RecursionSyntax.obind List.app decl_type ty inductive_mind].
    cbn. now rw lk. }
  destruct (unary_view _ _ un) as (_ & len & _).
  unfold abstract_ind_instance, Instance.of_level_instance in len. rw length_map in len.
  constructor. intros v γ hv hγ.
  set (i := mkInd kn j).
  assert (major : forall z, fnodes g v γ [x] (fun _ => 1) z ->
    pfst z.2 ∈ g.(g_ind) i [] v []).
  { intros [k e] node. destruct (fnodes_inv _ _ _ _ _ _ node) as [hk [he]].
    destruct k; [|cbn in hk; lia]. cbn [fdty nth_error fst snd] in he.
    rw chain_set typ in he.
    destruct (fstS (in_dsetn_prod _ _ _ _ _ _ _ _ _ _ rel) he) as [y [hy [e' [_ eq]]]].
    exact (transpS (fun z => z ∈ _) (sym (trans (fequal pfst eq) (pfst_pair _ _))) hy). }
  refine (nested_fix_solution g kn md [] v 0 (direct_fields g kn md [] v) γ [x] (fun _ => 1)
    (fun _ => j) (fun _ => []) (fun z => pfst z.2) (fun _ => t)
    (direct_induction g kn md [] v Σ env decl (eq_sym len) fin hv) major _ _ _ _ _ (hdom0 v γ hv hγ)).
  - intros [|k] hk; [|cbn in hk; lia]. cbn [fdty nth_error FixShape.relprods]. now rw typ rel.
  - intros z hz P D0 calls cases view.
    destruct (descent_sound Σ g env v γ kn j md decl un x na sa sc typ rel P D0 calls cases hv 1 t ch) as [run].
    pose proof (major z hz) as valid.
    unfold fconcl, fstep, finner.
    destruct z as [[|k] e].
    2: { destruct (fnodes_inv _ _ _ _ _ _ hz) as [hk _]. cbn in hk. lia. }
    cbn [fst snd fdty nth_error]. rw chain_concl typ.
    refine (run _ (pfst e) _ valid _ view _).
    + split; [intros rec; reflexivity|]. split; [intros rec; reflexivity|].
      intros r1 r2 [|[|k]] ne; [reflexivity|contradiction|].
      cbn [tenvn scons]. replace (S k) with (1+k) by reflexivity. now rw !ctx_env_after.
    + intros h. lia.
    + intros y hy.
      pose (l' := fvals g v γ [x] (fun _ => 1) (fun _ => y)).
      assert (member : forall k, k < #|[x]| -> nth k l' ∅ ∈ interp g v γ (fdty [x] k)).
      { intros [|k] hk; [|cbn in hk; lia]. unfold l'. rw nth_fvals; [exact hk|].
        apply curn_in.
        - cbn [fdty nth_error FixShape.relprods]. now rw typ rel.
        - exact (ordinary_fix_headok Σ g (fun Δ b U => @typing cf gc Σ Δ b U) Γ [x] hty v γ hv hγ 0 hk).
        - intros a _. cbn [fdty nth_error]. rw chain_concl typ. exact hy. }
      have body := ordinary_fix_bodies Σ g (fun Δ b U => @typing cf gc Σ Δ b U)
        Γ [x] hbod v γ hv hγ l' (length_fvals _ _ _ _ _ _) member 0 (le_n _).
      destruct (fnodes_inv _ _ _ _ _ _ hz) as [_ [he]].
      have relevant : FixShape.relprods 1 (fdty [x] 0).
      { cbn [fdty nth_error FixShape.relprods]. now rw typ rel. }
      have out := uncn_in g v 1 (fdty [x] 0) γ _ e relevant body he.
      cbn [fdty nth_error] in out. rw chain_concl typ in out.
      refine (transpS (fun a => a ∈ _) _ out).
      have strip : FixShape.strip_lambdas 1 (fdbody [x] 0) = Some t.
      { cbn [fdbody nth_error]. now rw bod. }
      exact (uncn_lambdas g v 1 (fdty [x] 0) γ _ _ _ e strip relevant
        (hdom0 v γ hv hγ l' (length_fvals _ _ _ _ _ _) member 0 1 t (le_n _) strip relevant) he).
  - intros [|k] hk; [|cbn in hk; lia]. cbn [fdbody nth_error]. now rw bod.
  - exact (ordinary_fix_headok Σ g (fun Δ b U => @typing cf gc Σ Δ b U) Γ [x] hty v γ hv hγ).
  - exact (ordinary_fix_bodies Σ g (fun Δ b U => @typing cf gc Σ Δ b U) Γ [x] hbod v γ hv hγ).
Qed.

Theorem recursor_matches_solution {gc0 : GuardChecker} {gc : GuardChecker} {cf : checker_flags} (Σ : global_env_ext) g (env : guard_environment (cf:=cf) (gc:=gc0) Σ g)
    Γ mf (hp : @fix_prems cf gc Σ g Γ mf)
    (hdepth : forall d, PCUICGuardDepth.def_depth d <= @guard_depth gc Σ d) obs
    (checked : check (FixShape.lookup_ind Σ.1) (map canonical_def (RecursorView.block mf)) = Some obs) :
  Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
    exS (list ZFSet) (uniqueS (fix_sol #|mf| (fix_tys g v γ mf) (fix_bods g v γ mf)))).
Proof. exact (descent_solution Σ g env Γ mf hp
  (typed_fix_dom_ok Σ g Γ mf hdepth hp.2.2.2.2.2.2) (checked_view_descent _ _ _ checked)). Qed.

Lemma matches_solution_from_body {gc0 : GuardChecker} {gc : GuardChecker} {cf : checker_flags} (Σ : global_env_ext) g (env : guard_environment (cf:=cf) (gc:=gc0) Σ g)
    Γ mf (hp : @fix_prems cf gc Σ g Γ mf)
    (hdepth : forall d, PCUICGuardDepth.def_depth d <= @guard_depth gc Σ d) obs
    (checked : check (FixShape.lookup_ind Σ.1) (map canonical_def mf) = Some obs) :
  Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
    exS (list ZFSet) (uniqueS (fix_sol #|mf| (fix_tys g v γ mf) (fix_bods g v γ mf)))).
Proof. exact (descent_solution Σ g env Γ mf hp
  (typed_fix_dom_ok Σ g Γ mf hdepth hp.2.2.2.2.2.2) (checked_descent _ _ _ checked)). Qed.

Lemma matches_solution {gc0 : GuardChecker} {gc : GuardChecker} {cf : checker_flags} (Σ : global_env_ext) g (env : guard_environment (cf:=cf) (gc:=gc0) Σ g)
    Γ mf (hp : @fix_prems cf gc Σ g Γ mf)
    (hdepth : forall d, PCUICGuardDepth.def_depth d <= @guard_depth gc Σ d) obs
    (checked : check (FixShape.lookup_ind Σ.1) (map canonical_def mf) = Some obs)
    (steps : @guard_obligations gc Σ mf = obs) :
  Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
    exS (list ZFSet) (uniqueS (fix_sol #|mf| (fix_tys g v γ mf) (fix_bods g v γ mf)))).
Proof.
  exact (matches_solution_from_body Σ g env Γ mf hp hdepth obs checked).
Qed.

Lemma open_structural_solution_for {cf : checker_flags} {base : GuardChecker} {gc : GuardChecker}
    (Σ : global_env) φ (hm : env_model (gc:=base) Σ) (hpb : params_below Σ)
    (hbm : nested_blocks_mono Σ) (hu : on_global_univs Σ.(universes))
    (nd : NoDup (map fst Σ.(declarations))) Γ mf
    (hp : @fix_prems cf gc (Σ, φ) (genv_of Σ.(declarations)) Γ mf)
    (hdepth : forall d, PCUICGuardDepth.def_depth d <= @guard_depth gc (Σ, φ) d)
    (agree : @guard_obligations gc (Σ, φ) mf = OpenStructural.obligations Σ mf) :
  Box (forall v γ, satisfies v (global_ext_constraints (Σ, φ)) ->
    sat_ctx (genv_of Σ.(declarations)) v γ Γ ->
    exS (list ZFSet) (uniqueS (fix_sol #|mf| (fix_tys (genv_of Σ.(declarations)) v γ mf)
      (fix_bods (genv_of Σ.(declarations)) v γ mf)))).
Proof.
  destruct (NestedStructural.accepts Σ mf) eqn:route.
  - refine (nested_structural_solution_for Σ φ hm hpb hbm hu nd Γ mf hp hdepth _).
    rw agree. unfold OpenStructural.obligations. now rw route.
  - have steps : @guard_obligations gc (Σ, φ) mf =
        match check (FixShape.lookup_ind Σ) (map canonical_def mf) with
        | Some obs => obs | None => [FixShape.annotation_mismatch] end.
    { rw agree. unfold OpenStructural.obligations.
      now rw route. }
    destruct (check _ _) as [obs|] eqn:a.
    + have wf0 := wf_univs (cf:=cf) (gc:=base)
        (pc:=ModelNoInductives.no_positivity) _ Retroknowledge.empty hu.
      pose proof (@gm_guard_environment cf base ModelNoInductives.no_positivity
        ModelNoInductives.no_positivity_stable (fun _ _ _ => True)
        (fun _ _ _ _ => I) Σ _ φ _ (env_gm _ hm) wf0 eq_refl) as env.
      exact (matches_solution (Σ, φ) _ env Γ mf hp hdepth obs a steps).
    + destruct hp as (_ & _ & _ & _ & _ & bad & _). rw steps in bad.
      inversion bad as [|? ? [[ill _] _]]. exact (False_rect _ (typing_annotation_mismatch ill)).
Qed.

Theorem open_structural_solutions {cf : checker_flags} {gc : GuardChecker} :
  guard_solutions_at OpenStructural.checker.
Proof.
  intros Σ φ hm hpb hbm hu nd Γ mf hp.
  exact (open_structural_solution_for Σ φ hm hpb hbm hu nd Γ mf hp (fun d => le_n _) eq_refl).
Qed.

Definition open_structural_model {cf : checker_flags} :=
  @direct_model_for cf OpenStructural.checker (fun _ _ _ h => h) (fun _ d => le_n _) open_structural_solutions.
Definition open_structural_consistency {cf : checker_flags} :=
  @direct_consistency_for cf OpenStructural.checker (fun _ _ _ h => h) (fun _ d => le_n _) open_structural_solutions.
Definition open_structural_empty {cf : checker_flags} :=
  @direct_empty_for cf OpenStructural.checker (fun _ _ _ h => h) (fun _ d => le_n _) open_structural_solutions.

End NestedMatchesDirect.
