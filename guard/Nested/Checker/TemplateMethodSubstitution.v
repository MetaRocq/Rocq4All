(* Distributed under the terms of the MIT license. *)
(** Preservation of direct descent through method substitution. *)
From Stdlib Require Import List Bool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Import Ast TemplateSyntaxSharing.
From MetaRocq.TemplatePCUIC Require Import TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification
  TemplateRecursiveWellformed TemplateDirectInductive TemplateBetaSpine.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateStructuralGuard
  TemplateDirectListGuard TemplateNestedStructuralGuard TemplateLeanGuard.
From MetaRocq.PCUIC Require PCUICGuardCorrectSpec PCUICSigmaCalculus PCUICLiftSubst.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversionFoundations.
Import ListNotations DirectList.
Set Default Goal Selector "!".

Module MethodSubstitution.

Lemma lifted outer k width t : closedn outer t = true ->
  independent_application outer k width (lift (k + width) 0 t) = true.
Proof.
  assert (aux : forall d, closedn (d + outer) t = true ->
    noccur_between (d + k) width (lift (k + width) d t) = true /\
    closedn (d + (k + width + outer)) (lift (k + width) d t) = true).
  { induction t using term_forall_list_rect; intros d scoped;
      cbn [closedn lift noccur_between] in *; try easy.
    1: { apply Nat.ltb_lt in scoped. destruct (Nat.leb_spec d n);
        cbn [closedn noccur_between]; rewrite ?andb_true_iff, ?orb_true_iff,
          ?Nat.ltb_lt, ?Nat.leb_le; lia. }
    all: unfold test_predicate, map_predicate, map_branch, test_branch,
      TemplateBasicAst.map_def, TemplateBasicAst.test_def in *;
      unfold tCasePredProp, tCaseBrsType, tFixType in *; cbn in *;
      try (match goal with |- context [pinvert ?p] =>
        let o := fresh in set (o := pinvert p) in *; clearbody o; destruct o; cbn in * end);
      autorewrite with map in *;
      repeat match goal with
      | H : (_ * _)%type |- _ => destruct H
      | H : _ && _ = true |- _ => apply andb_true_iff in H as [? ?]
      | |- _ /\ _ => split
      | |- _ && _ = true => apply andb_true_iff; split
      | X : All _ ?xs, cl : forallb _ ?xs = true |- forallb _ ?xs = true =>
          let a := fresh in let h := fresh in
          apply forallb_forall; intros a h;
          destruct (All_In _ _ _ h X) as [?];
          pose proof (proj1 (forallb_forall _ _) cl a h); cbn in *
      end.
    all: try reflexivity.
    all: try solve [match goal with
      | IH : forall d, closedn (d + ?out) ?x = true -> _, H : closedn ?k0 ?x = true
        |- context [lift _ ?j ?x] =>
        replace k0 with (j + out) in H by lia;
        destruct (IH j H) as [absent inside];
        repeat rewrite Nat.add_assoc in *; assumption
      end].
  }
  intro closed. unfold independent_application. apply andb_true_iff. exact (aux 0 closed).
Qed.

(** Substitution preserves absence of recursive references even inside
    dependent argument types. [mkApps] can flatten an application. *)

Lemma independent_apps outer k n f args :
  independent_application outer k n (mkApps f args) =
  (independent_application outer k n f &&
   forallb (noccur_between k n) args && forallb (closedn (k+n+outer)) args).
Proof.
  assert (app : forall p : term -> bool,
    (forall f xs, p (tApp f xs) = (p f && forallb p xs)) ->
    p (mkApps f args) = (p f && forallb p args)).
  { intros p eq. destruct args as [|a args]; [now rewrite andb_true_r|].
    destruct f; cbn [mkApps]; rewrite !eq; try reflexivity.
    now rewrite forallb_app, andb_assoc. }
  unfold independent_application. rewrite (app (noccur_between k n) ltac:(reflexivity)),
    (app (closedn (k+n+outer)) ltac:(reflexivity)).
  apply eq_true_iff_eq. repeat rewrite andb_true_iff. tauto.
Qed.

Lemma independent_subst sigma outer width :
  forallb (closedn outer) sigma = true ->
  forall t k, independent_application #|sigma| k width t = true ->
    independent_application outer k width (subst sigma (k + width) t) = true.
Proof.
  intro scoped. intros t. induction t using term_forall_list_rect; intros k ok.
  1: { cbn [subst]. destruct (Nat.leb_spec (k+width) n).
       - unfold independent_application in ok. apply andb_true_iff in ok as [_ bound].
         cbn [closedn] in bound. apply Nat.ltb_lt in bound.
         destruct (nth_error sigma (n - (k + width))) eqn:idx.
         + apply lifted. exact (proj1 (forallb_forall _ _) scoped _ (nth_error_In _ _ idx)).
         + apply nth_error_None in idx. lia.
       - unfold independent_application in *. cbn [closedn noccur_between] in *.
         apply andb_true_iff in ok as [absent _]. rewrite absent. apply Nat.ltb_lt. lia. }
  all: cbn [subst]; try rewrite independent_apps;
    unfold independent_application in *; cbn [noccur_between closedn] in *; try reflexivity;
    unfold test_predicate, map_predicate, map_branch, test_branch,
      TemplateBasicAst.map_def, TemplateBasicAst.test_def in *;
    unfold tCasePredProp, tCaseBrsType, tFixType in *; cbn in *;
    try (match goal with |- context [pinvert ?p] =>
      let o := fresh in set (o := pinvert p) in *; clearbody o; destruct o; cbn in * end);
    autorewrite with map in *;
    repeat match goal with
    | H : (_ * _)%type |- _ => destruct H
    | H : _ && _ = true |- _ => apply andb_true_iff in H as [? ?]
    | |- _ && _ = true => apply andb_true_iff; split
    | X : All _ ?xs |- forallb _ ?xs = true =>
        let a := fresh in let h := fresh in
        apply forallb_forall; intros a h;
        destruct (All_In _ _ _ h X) as [?];
        repeat match goal with cl : forallb _ xs = true |- _ =>
          apply forallb_forall with (x:=a) in cl; [|exact h] end;
        cbn in *
    end.
  all: try reflexivity.
  all: repeat rewrite Nat.add_assoc in *.
  all: try solve [match goal with
    | IH : forall d, noccur_between d _ ?x && _ = true -> _, H : noccur_between ?j _ ?x = true
      |- _ =>
      specialize (IH j); repeat rewrite Nat.add_assoc in IH;
      let ok := fresh in
      assert (ok : noccur_between j width x && closedn (j+width+#|sigma|) x = true)
        by (apply andb_true_iff; auto);
      apply IH in ok; apply andb_true_iff in ok; tauto
    end].
Qed.

Local Ltac syntax_parts :=
  unfold test_predicate, map_predicate, map_branch, test_branch,
    TemplateBasicAst.map_def, TemplateBasicAst.test_def in *;
  unfold tCasePredProp, tCaseBrsType, tFixType in *; cbn in *;
  try (match goal with |- context [pinvert ?p] =>
    let o := fresh in set (o := pinvert p) in *; clearbody o; destruct o; cbn in * end);
  autorewrite with map in *;
  repeat match goal with
  | H : (_ * _)%type |- _ => destruct H
  | H : _ && _ = true |- _ => apply andb_true_iff in H as [? ?]
  | |- _ && _ = true => apply andb_true_iff; split
  | X : All _ ?xs |- forallb _ ?xs = true =>
      let a := fresh in let h := fresh in
      apply forallb_forall; intros a h;
      destruct (All_In _ _ _ h X) as [?];
      repeat match goal with cl : forallb _ xs = true |- _ =>
        apply forallb_forall with (x:=a) in cl; [|exact h] end;
      cbn in *
  end; try reflexivity.

Lemma supported_scope t : forall k extra, syntax_supported k t = true ->
  closedn (k + extra) t = true.
Proof.
  induction t using term_forall_list_rect; intros k extra ok;
    cbn [syntax_supported closedn] in *; try reflexivity.
  1: { apply Nat.ltb_lt in ok. apply Nat.ltb_lt. lia. }
  all: syntax_parts; rewrite ?Nat.add_assoc; eauto.
  all: replace (S (k + extra)) with (S k + extra) by reflexivity; eauto.
Qed.

Lemma absent_apps k width f args :
  noccur_between k width (mkApps f args) =
  (noccur_between k width f && forallb (noccur_between k width) args).
Proof.
  destruct args as [|a args]; [now rewrite andb_true_r|].
  destruct f; cbn [mkApps noccur_between]; try reflexivity.
  now rewrite forallb_app, andb_assoc.
Qed.

Lemma absent_reflect sigma width t : forall k,
  noccur_between k width (subst sigma (k + width) t) = true ->
  noccur_between k width t = true.
Proof.
  induction t using term_forall_list_rect; intros k ok; cbn [subst] in ok.
  1: { destruct (Nat.leb_spec (k + width) n); [|exact ok].
       cbn [noccur_between]. apply orb_true_iff. right. now apply Nat.leb_le. }
  all: try rewrite absent_apps in ok; cbn [noccur_between] in *; try reflexivity.
  all: syntax_parts; repeat rewrite Nat.add_assoc in *;
    match goal with IH : forall j, _ -> noccur_between j _ ?x = true |- noccur_between ?d _ ?x = true =>
      apply (IH d); rewrite ?Nat.add_assoc; assumption end.
Qed.

Section Scan.
Context (outer : nat) (ds : TemplateStaged.template_staged_declarations)
  (ar : list nat) (heads : bool) (ctx : list TemplateNestedStructuralGuard.guard_slot).
Local Abbreviation k := #|ctx|.
Local Abbreviation n := #|ar|.
Local Abbreviation inputs := (actual outer k n (scan outer ds ar heads ctx [])).

Lemma free_inputs xs :
  forallb (noccur_between k n) xs = true ->
  forallb (closedn (k + n + outer)) xs = true ->
  forallb inputs xs = true.
Proof.
  intros absent scoped. apply forallb_forall. intros x hx.
  unfold actual, independent_application. rewrite (proj1 (forallb_forall _ _) absent x hx),
    (proj1 (forallb_forall _ _) scoped x hx). now rewrite orb_true_r.
Qed.

Lemma scan_application f xs :
  replay_head k n f xs = true ->
  independent_application outer k n f = true ->
  scan outer ds ar heads ctx [] (tApp f xs) = forallb inputs xs.
Proof.
  intros kind free. cbn [scan].
  destruct (independent_application _ _ _ (tApp _ _)) eqn:whole.
  { unfold independent_application in whole. cbn [closedn noccur_between] in whole.
    apply andb_true_iff in whole as [[_ absent]%andb_true_iff [_ scoped]%andb_true_iff].
    symmetry. now apply free_inputs. }
  destruct (ordinary_head k n f xs) eqn:ord; [now rewrite free|].
  destruct f; cbn [replay_head method_head] in kind; try congruence.
  - unfold independent_application in free. cbn [closedn noccur_between] in free.
    apply andb_true_iff in free as [outside bound].
    unfold call_ok. destruct (Nat.ltb _ k) eqn:low; [reflexivity|].
    apply Nat.ltb_ge in low. cbn in outside.
    apply Nat.leb_le in outside. apply Nat.ltb_lt in bound.
    rewrite (proj2 (nth_error_None ar (n - k)) ltac:(lia)).
    now rewrite (proj2 (Nat.ltb_lt (n - k - #|ar|) outer) ltac:(lia)).
  - now rewrite free, orb_true_l, andb_true_r.
  - now rewrite free.
Qed.

(** The supported head is tested after flattening. A constant with a
    recursive fourth argument in a five-argument spine is reserved for
    the dedicated list eliminator check. *)
Definition supports (t : term) xs :=
  match t with
  | tApp f prefix => replay_head k n f (prefix ++ xs)
  | _ => replay_head k n t xs
  end.

Lemma flatten t x xs :
  independent_application outer k n t = true ->
  supports t (x :: xs) = true ->
  scan outer ds ar heads ctx [] (mkApps t (x :: xs)) = forallb inputs (x :: xs).
Proof.
  destruct t; intros free ok; try solve [apply scan_application; assumption].
  cbn [mkApps]. rewrite (scan_application _ _ ok).
  - unfold independent_application in free. cbn [closedn noccur_between] in free.
    apply andb_true_iff in free as [[_ absent]%andb_true_iff [_ scoped]%andb_true_iff].
    now rewrite forallb_app, (free_inputs _ absent scoped).
  - unfold independent_application in *. cbn [closedn noccur_between] in free.
    repeat rewrite andb_true_iff in *. tauto.
Qed.

(** Compute the scan on an actual simultaneous substitution. The
    carried arguments of the lifted method disappear from the check
    and only the substituted source arguments remain. *)
Theorem scan_subst_method sigma j method x xs :
  nth_error sigma j = Some method ->
  closedn outer method = true ->
  supports (lift (k + n) 0 method) (map (subst sigma (k + n)) (x :: xs)) = true ->
  scan outer ds ar heads ctx []
    (subst sigma (k + n) (tApp (tRel (k + n + j)) (x :: xs))) =
  forallb inputs (map (subst sigma (k + n)) (x :: xs)).
Proof.
  intros at_j scope kind. cbn [subst].
  rewrite (proj2 (Nat.leb_le _ _) (Nat.le_add_r _ _)), Nat.add_sub_swap by lia.
  rewrite Nat.sub_diag, Nat.add_0_l, at_j.
  apply flatten; [now apply lifted|exact kind].
Qed.

Corollary scan_lifted_method j method x xs :
  j < outer -> closedn outer method = true ->
  supports (lift (k + n) 0 method) (x :: xs) = true ->
  scan outer ds ar heads ctx [] (mkApps (lift (k + n) 0 method) (x :: xs)) =
  scan outer ds ar heads ctx [] (tApp (tRel (k + n + j)) (x :: xs)).
Proof.
  intros bound scope kind. rewrite (flatten _ _ _ (lifted _ _ _ _ scope) kind).
  symmetry. apply scan_application; [reflexivity|].
  unfold independent_application. cbn [noccur_between closedn].
  rewrite (proj2 (Nat.leb_le (k + n) (k + n + j)) ltac:(lia)), orb_true_r.
  apply Nat.ltb_lt. lia.
Qed.
End Scan.

(** Arbitrarily nested uses of ambient methods around recursive
    calls. The application rule also allows a captured variable as an
    argument. The source and target outer contexts may differ. *)

Section Chains.
Context (ds : TemplateStaged.template_staged_declarations) (ar : list nat)
  (heads : bool) (ctx : list TemplateNestedStructuralGuard.guard_slot)
  (sigma : list term) (outer : nat).
Local Abbreviation k := #|ctx|.
Local Abbreviation width := #|ar|.
Local Abbreviation depth := (k + width).
Local Abbreviation replace := (subst sigma depth).
Local Notation "'test' o" := (actual o k width (scan o ds ar heads ctx [])) (at level 10).

#[warning="-register-all"] Inductive chain : term -> Prop :=
| local i : i < k -> chain (tRel i)
| captured j f : nth_error sigma j = Some f -> closedn outer f = true ->
    chain (tRel (depth + j))
| independent t :
    forallb (closedn outer) sigma = true ->
    independent_application #|sigma| k width t = true -> chain t
| recursive i pos x xs :
    nth_error ar i = Some pos ->
    option_map replace (nth_error (x :: xs) pos) = nth_error (x :: xs) pos ->
    Forall chain (x :: xs) ->
    chain (tApp (tRel (k + i)) (x :: xs))
| method j f x xs :
    nth_error sigma j = Some f -> closedn outer f = true ->
    supports ar ctx (lift depth 0 f) (map replace (x :: xs)) = true ->
    Forall chain (x :: xs) ->
    chain (tApp (tRel (depth + j)) (x :: xs)).

Local Lemma app_test o f args :
  test o (tApp f args) = scan o ds ar heads ctx [] (tApp f args).
Proof.
  unfold actual. cbn [scan].
  destruct (independent_application _ _ _ (tApp _ _)); [reflexivity|apply orb_false_r].
Qed.

(** Only the major is observed for descent. The other arguments
    may change and can contain further method calls or recursive calls. *)
Local Lemma rec_scan o i pos args : nth_error ar i = Some pos ->
  scan o ds ar heads ctx [] (tApp (tRel (k + i)) args) =
  (match nth_error args pos with
   | Some x => accessible ds k x && descends 0 (observe ds ctx x)
   | None => false end && forallb (test o) args).
Proof.
  intro member.
  assert (i < width) by (apply nth_error_Some; congruence).
  assert (lo : Nat.ltb (k + i) k = false) by (apply Nat.ltb_ge; lia).
  assert (hi : Nat.leb depth (k + i) = false) by (apply Nat.leb_gt; lia).
  cbn [scan]. unfold independent_application, call_ok.
  cbn [noccur_between]. rewrite lo, hi, Nat.add_sub_swap by lia.
  now rewrite Nat.sub_diag, Nat.add_0_l, member.
Qed.

Theorem chain_stable t : chain t ->
  test outer (replace t) = test #|sigma| t.
Proof.
  revert t. fix ih 2. intros t deriv. destruct deriv.
  - cbn [subst]. rewrite (proj2 (Nat.leb_gt depth i) ltac:(lia)).
    unfold actual. cbn [scan closedn]. rewrite (proj2 (Nat.ltb_lt _ _) H). reflexivity.
  - cbn [subst]. rewrite (proj2 (Nat.leb_le _ _) (Nat.le_add_r _ _)), Nat.add_sub_swap by lia.
    rewrite Nat.sub_diag, Nat.add_0_l, H. unfold actual.
    rewrite (lifted _ k width _ H0), orb_true_r.
    assert (j < #|sigma|) by (apply nth_error_Some; congruence).
    unfold independent_application. cbn [closedn noccur_between].
    now rewrite (proj2 (Nat.leb_le depth (depth+j)) ltac:(lia)), orb_true_r,
      (proj2 (Nat.ltb_lt (depth+j) (depth+#|sigma|)) ltac:(lia)), orb_true_r.
  - unfold actual. rewrite (independent_subst sigma outer width H t k H0), H0.
    now rewrite !orb_true_r.
  - assert (arg_eq : forallb (test outer) (map replace (x :: xs)) =
          forallb (test #|sigma|) (x :: xs)).
    { clear H0. induction H1 as [|a rest ha tail eq]; [reflexivity|].
      cbn [map forallb]. now rewrite (ih _ ha), eq. }
    assert (i < width) by (apply nth_error_Some; congruence).
    cbn [subst]. rewrite (proj2 (Nat.leb_gt depth (k+i)) ltac:(lia)).
    change (test outer (tApp (tRel (k+i)) (map replace (x::xs))) =
      test #|sigma| (tApp (tRel (k+i)) (x::xs))).
    rewrite !app_test, (rec_scan outer _ _ _ H), (rec_scan #|sigma| _ _ _ H).
    now rewrite arg_eq, nth_error_map, H0.
  - assert (arg_eq : forallb (test outer) (map replace (x :: xs)) =
          forallb (test #|sigma|) (x :: xs)).
    { clear H1. induction H2 as [|a rest ha tail eq]; [reflexivity|].
      cbn [map forallb]. now rewrite (ih _ ha), eq. }
    assert (j < #|sigma|) by (apply nth_error_Some; congruence).
    assert (free : independent_application #|sigma| k width (tRel (depth + j)) = true).
    { unfold independent_application. cbn [noccur_between closedn].
      rewrite (proj2 (Nat.leb_le depth (depth+j)) ltac:(lia)), orb_true_r.
      apply Nat.ltb_lt. lia. }
    rewrite (app_test #|sigma|), (scan_application _ ds ar heads ctx (tRel (depth+j)) (x::xs) eq_refl free).
    rewrite <- arg_eq, <- (scan_subst_method outer ds ar heads ctx sigma j f x xs H H0 H1).
    cbn [subst map]. match goal with |- context [mkApps ?f _] => destruct f end; apply app_test.
Qed.

(** For applications the argument test coincides with the top-level
    scanner. This preserves rejection as well as acceptance. *)
Theorem chain_scan f x xs : chain (tApp f (x :: xs)) ->
  scan outer ds ar heads ctx [] (replace (tApp f (x :: xs))) =
  scan #|sigma| ds ar heads ctx [] (tApp f (x :: xs)).
Proof.
  intro c. pose proof (chain_stable _ c) as same.
  rewrite app_test in same. cbn [subst map] in same |- *.
  destruct (replace f); cbn [mkApps] in same; rewrite app_test in same; exact same.
Qed.

Lemma chain_scope t : chain t -> closedn (depth + #|sigma|) t = true.
Proof.
  revert t. fix ih 2. intros t step. destruct step.
  - apply Nat.ltb_lt. lia.
  - assert (j < #|sigma|) by (apply nth_error_Some; congruence).
    apply Nat.ltb_lt. lia.
  - now apply andb_true_iff in H0 as [_ H0].
  - assert (i < width) by (apply nth_error_Some; congruence).
    apply andb_true_iff. split; [apply Nat.ltb_lt; lia|].
    change (forallb (closedn (depth + #|sigma|)) (x::xs) = true).
    clear H0. induction H1 as [|a rest ha tail eq]; [reflexivity|].
    cbn [forallb]. now rewrite (ih _ ha), eq.
  - assert (j < #|sigma|) by (apply nth_error_Some; congruence).
    apply andb_true_iff. split; [apply Nat.ltb_lt; lia|].
    change (forallb (closedn (depth + #|sigma|)) (x::xs) = true).
    clear H1. induction H2 as [|a rest ha tail eq]; [reflexivity|].
    cbn [forallb]. now rewrite (ih _ ha), eq.
Qed.
End Chains.

Local Lemma slots_length ds ind i b mark :
  #|branch_slots ds ind i b mark| = #|b.(bcontext)|.
Proof.
  unfold branch_slots. destruct (known_inductive ds ind) as [[m d]|]; [|apply repeat_length].
  destruct (nth_error _ _) as [c|]; [|apply repeat_length].
  destruct (Nat.eqb _ _) eqn:len; [rewrite length_map; now apply Nat.eqb_eq|apply repeat_length].
Qed.

Section Bodies.
Context (ds : TemplateStaged.template_staged_declarations)
  (ar : list nat) (sigma : list term) (outer : nat).
Local Abbreviation width := #|ar|.
Local Abbreviation cut ctx := (#|(ctx : list guard_slot)| + width).

Definition enter ctx ci c i b :=
  branch_slots ds ci.(BasicAst.ci_ind) i b (observe ds ctx c) ++ ctx.

(** The predicate and scrutinee are fixed by ambient substitution. Lambda domains
    may also depend on the ambient substitution. The branch depth is
    determined by the actual constructor context. *)
Inductive body : list guard_slot -> list guard_slot -> term -> Prop :=
| leaf ctx t :
    (match t with tLambda _ _ _ | tApp _ _ | tCase _ _ _ _ => false | _ => true end) = true ->
    syntax_supported (cut ctx) t = true ->
    body ctx [] t
| calls ctx f x xs :
    chain ar ctx sigma outer (tApp f (x :: xs)) ->
    body ctx [] (tApp f (x :: xs))
| bind ctx pending na ty b :
    independent_application #|sigma| #|ctx| width ty = true ->
    body (hd Unknown pending :: ctx) (tl pending) b ->
    body ctx pending (tLambda na ty b)
| cases ctx ci p c bs :
    syntax_supported (cut ctx) c = true ->
    test_predicate_k (fun _ => true) syntax_supported (cut ctx) p = true ->
    (forall i b, nth_error bs i = Some b -> body (enter ctx ci c i b) [] b.(bbody)) ->
    body ctx [] (tCase ci p c bs).

Lemma body_scope ctx pending t : body ctx pending t ->
  closedn (cut ctx + #|sigma|) t = true.
Proof.
  induction 1.
  - now apply supported_scope.
  - now apply (chain_scope ar ctx sigma outer).
  - apply andb_true_iff. split; [now apply andb_true_iff in H as [_ H]|exact IHbody].
  - apply andb_true_iff. split.
    + assert (ok : syntax_supported (cut ctx) (tCase ci p c []) = true).
      { apply andb_true_iff. split; [now apply andb_true_iff|reflexivity]. }
      pose proof (supported_scope _ _ #|sigma| ok) as sc. now apply andb_true_iff in sc as [sc _].
    + apply forallb_forall. intros b hb. apply In_nth_error in hb as [i hi].
      specialize (H2 i b hi). unfold enter in H2. rewrite length_app, slots_length in H2.
      repeat rewrite Nat.add_assoc. exact H2.
Qed.

Lemma body_independent (scoped : forallb (closedn outer) sigma = true) ctx pending t :
  body ctx pending t ->
  independent_application outer #|ctx| width (subst sigma (cut ctx) t) =
  independent_application #|sigma| #|ctx| width t.
Proof.
  intro shaped. apply eq_true_iff_eq. split; [|now apply independent_subst].
  intros [absent _]%andb_true_iff. apply andb_true_iff. split.
  - exact (absent_reflect _ _ _ _ absent).
  - exact (body_scope _ _ _ shaped).
Qed.

Local Definition arms o heads ctx ci c :=
  fix visit i (bs : list (branch term)) :=
  match bs with
  | [] => true
  | b :: rest =>
    actual o #|enter ctx ci c i b| width (scan o ds ar heads (enter ctx ci c i b) []) b.(bbody) && visit (S i) rest
  end.

Local Lemma scan_case o heads ctx ci p c bs :
  scan o ds ar heads ctx [] (tCase ci p c bs) =
   (accessible ds #|ctx| c && test_predicate_k (fun _ => true) closedn #|ctx| p &&
    arms o heads ctx ci c 0 bs).
Proof. reflexivity. Qed.

Local Lemma arms_subst heads ctx ci c bs start :
  (forall i b, nth_error bs i = Some b ->
    let fields := enter ctx ci c (start+i) b in
    actual outer #|fields| width (scan outer ds ar heads fields []) (subst sigma (cut fields) b.(bbody)) =
    actual #|sigma| #|fields| width (scan #|sigma| ds ar heads fields []) b.(bbody)) ->
  arms outer heads ctx ci c start (map_branches_k (subst sigma) (cut ctx) bs) =
  arms #|sigma| heads ctx ci c start bs.
Proof.
  induction bs as [|b rest ih] in start |- *; intro steps; [reflexivity|].
  pose proof (steps 0 b eq_refl) as first. rewrite Nat.add_0_r in first.
  cbn [map arms map_branch bbody]. f_equal.
  - unfold enter in *. rewrite length_app, slots_length in first.
    repeat rewrite length_app. repeat rewrite slots_length.
    repeat rewrite Nat.add_assoc. exact first.
  - apply ih. intros i b' idx. specialize (steps (S i) b' idx).
    now rewrite Nat.add_succ_r in steps.
Qed.

Theorem scan_body (scoped : forallb (closedn outer) sigma = true)
    heads ctx pending t : body ctx pending t ->
  scan outer ds ar heads ctx pending (subst sigma (cut ctx) t) =
  scan #|sigma| ds ar heads ctx pending t.
Proof.
  intro shaped. induction shaped.
  - rewrite (syntax_supported_subst _ _ _ H0). destruct t; try discriminate; reflexivity.
  - now apply chain_scan.
  - pose proof (independent_subst sigma outer width scoped ty #|ctx| H) as dom.
    destruct pending; cbn [subst scan]; rewrite dom, H; exact IHshaped.
  - cbn [subst]. rewrite (syntax_supported_subst _ _ _ H).
    rewrite (syntax_test_predicate_identity _ _ _ _ (syntax_supported_subst sigma (cut ctx))
      (syntax_supported_subst sigma (#|p.(pcontext)| + cut ctx)) p H0).
    rewrite !scan_case. f_equal. apply arms_subst. intros i b hi. cbn [Nat.add].
    unfold actual. now rewrite (H2 i b hi), (body_independent scoped _ _ _ (H1 i b hi)).
Qed.
End Bodies.

(** Product signatures may have dependent arguments. Only the head
    of the major's type must be a directly visible inductive. *)
Inductive domain : nat -> term -> Prop :=
| bare na i u b : domain 0 (tProd na (tInd i u) b)
| applied na i u x xs b : domain 0 (tProd na (tApp (tInd i u) (x::xs)) b)
| later na a b j : domain j b -> domain (S j) (tProd na a b).

Lemma domain_subst ds sigma j t :
  domain j t -> forall k,
  recursive_domain ds j (subst sigma k t) = recursive_domain ds j t.
Proof. induction 1; intro k; [reflexivity|reflexivity|apply IHdomain]. Qed.

Inductive case_major : nat -> term -> Prop :=
| here na a ci p bs : case_major 0 (tLambda na a (tCase ci p (tRel 0) bs))
| under na a b j : case_major j b -> case_major (S j) (tLambda na a b).

Lemma major_subst ds sigma j t :
  case_major j t -> forall k,
  consumes_major j (subst sigma k t) = consumes_major j t /\
  on_major ds j (subst sigma k t) = on_major ds j t.
Proof. induction 1; intro k; [split; reflexivity|apply IHcase_major]. Qed.

Section Blocks.
Context (ds : TemplateStaged.template_staged_declarations)
  (sigma : list term) (outer : nat)
  (scoped : forallb (closedn outer) sigma = true).

Definition instantiate width :=
  B.map_def (subst sigma 0) (subst sigma width).

Definition member ar (d : B.def term) :=
  independent_application #|sigma| 0 0 d.(B.dtype) = true /\
  domain d.(B.rarg) d.(B.dtype) /\ case_major d.(B.rarg) d.(B.dbody) /\
  body ds ar sigma outer [] (major_arguments 0 d Unknown) d.(B.dbody).

Local Definition check o ar d :=
  guarded_definition ds d && closedn o d.(B.dtype) &&
  on_major ds d.(B.rarg) d.(B.dbody) && check_body o ds ar true d.

Lemma member_subst ar d : member ar d ->
  check outer ar (instantiate #|ar| d) = check #|sigma| ar d.
Proof.
  intros [ty [dom [major b]]].
  pose proof (independent_subst sigma outer 0 scoped _ _ ty) as target.
  apply andb_true_iff in ty as [_ src]. apply andb_true_iff in target as [_ dst].
  cbn [Nat.add] in src, dst.
  destruct (major_subst ds sigma _ _ major #|ar|) as [eat match_major].
  unfold check, check_body, guarded_definition, major_arguments, instantiate.
  cbn [B.map_def B.dtype B.dbody B.rarg].
  rewrite (domain_subst ds sigma _ _ dom), eat, match_major, src, dst.
  f_equal. exact (scan_body _ _ _ _ scoped true _ _ _ b).
Qed.

Definition positions (defs : B.mfixpoint term) := List.rev (map (fun d => d.(B.rarg)) defs).
Definition block defs := Forall (member (positions defs)) defs.
Definition substitute (defs : B.mfixpoint term) := map (instantiate #|defs|) defs.

Theorem guard_subst defs : block defs ->
  guard outer ds (substitute defs) = guard #|sigma| ds defs.
Proof.
  intro all. unfold guard. cbv zeta. fold (positions defs).
  assert (same : List.rev (map (fun d => d.(B.rarg)) (substitute defs)) = positions defs).
  { unfold substitute. rewrite map_map. reflexivity. }
  rewrite same. unfold substitute. rewrite length_map. f_equal.
  change (forallb (check outer (positions defs)) (map (instantiate #|defs|) defs) =
          forallb (check #|sigma| (positions defs)) defs).
  assert (len : #|defs| = #|positions defs|) by (unfold positions; now rewrite List.length_rev, length_map).
  rewrite len. clear len same. unfold block in all.
  remember (positions defs) as ar in *. clear Heqar. induction all; [reflexivity|].
  cbn [map forallb]. now rewrite member_subst, IHall.
Qed.
End Blocks.

(** The major is in the initial product telescope. Let-bindings
    later in the result cannot change that portion of the smashed
    context, even when substitution changes the result's shape. *)
Local Lemma split_prod t ctx :
  exists prefix, fst (direct_decompose_prod_assum ctx t) = prefix ++ ctx.
Proof.
  induction t in ctx |- *; try (exists []; reflexivity).
  - destruct (IHt2 (Env.vass na t1 :: ctx)) as [p hp].
    exists (p ++ [Env.vass na t1]). rewrite <- app_assoc. exact hp.
  - destruct (IHt3 (Env.vdef na t1 t2 :: ctx)) as [p hp].
    exists (p ++ [Env.vdef na t1 t2]). rewrite <- app_assoc. exact hp.
Qed.

Local Lemma smash_append prefix ctx acc :
  direct_smash_context acc (prefix ++ ctx) =
  direct_smash_context (direct_smash_context acc prefix) ctx.
Proof.
  induction prefix in acc |- *; [reflexivity|].
  cbn [app direct_smash_context]. destruct (B.decl_body a); apply IHprefix.
Qed.

Local Definition slot ctx t j :=
  nth_error (List.rev (direct_smash_context [] (fst (direct_decompose_prod_assum ctx t)))) j.

Local Lemma lookup_major ctx na a b :
  Forall (fun d => B.decl_body d = None) ctx ->
  slot ctx (tProd na a b) #|ctx| = Some (Env.vass na a).
Proof.
  intro plain. unfold slot. cbn [direct_decompose_prod_assum].
  destruct (split_prod b (Env.vass na a :: ctx)) as [p ->].
  rewrite smash_append. cbn [direct_smash_context Env.vass B.decl_body].
  assert (append : forall acc, direct_smash_context acc ctx = acc ++ ctx).
  { induction plain; intro acc; [now rewrite app_nil_r|].
    cbn [direct_smash_context]. rewrite H, IHplain, <- app_assoc. reflexivity. }
  rewrite append, !List.rev_app_distr, nth_error_app2, List.length_rev, Nat.sub_diag;
    [reflexivity|now rewrite List.length_rev].
Qed.

Local Lemma slot_domain ctx j t : domain j t ->
  Forall (fun d => B.decl_body d = None) ctx ->
  forall s k ctx', Forall (fun d => B.decl_body d = None) ctx' ->
    option_map (fun d => direct_destInd d.(B.decl_type))
      (slot ctx t (#|ctx| + j)) =
    option_map (fun d => direct_destInd d.(B.decl_type))
      (slot ctx' (subst s k t) (#|ctx'| + j)).
Proof.
  intro dom. induction dom in ctx |- *; intros plain s k ctx' plain'.
  3: { rewrite !Nat.add_succ_r.
       refine (IHdom (Env.vass na a :: ctx) _ s (S k) (Env.vass na (subst s k a) :: ctx') _);
       constructor; auto. }
  all: rewrite !Nat.add_0_r; cbn [subst]; rewrite !lookup_major by assumption; reflexivity.
Qed.

Local Lemma direct_slot d :
  direct_check_one_fix d =
  match option_map (fun arg => direct_destInd arg.(B.decl_type))
      (slot [] d.(B.dtype) d.(B.rarg)) with
  | Some (Some (i,_)) => Some i.(Kernames.inductive_mind)
  | _ => None end.
Proof.
  unfold slot, direct_check_one_fix.
  destruct (direct_decompose_prod_assum _ _) as [ctx r]. cbn [fst].
  destruct (nth_error _ _) as [a|]; [|reflexivity].
  cbn [option_map]. destruct (direct_destInd _) as [[[mind i] u]|]; reflexivity.
Qed.

Theorem shape_subst ds sigma outer defs :
  block ds sigma outer defs ->
  direct_wf_fixpoint ds (substitute sigma defs) = direct_wf_fixpoint ds defs.
Proof.
  intro all. unfold direct_wf_fixpoint, substitute. rewrite map_map.
  assert (keys : map (fun d => direct_check_one_fix (instantiate sigma #|defs| d)) defs =
                 map direct_check_one_fix defs).
  { apply map_ext_in. intros d hd.
    destruct (proj1 (Forall_forall _ _) all d hd) as [_ [dom _]].
    rewrite direct_slot, (direct_slot d). cbn [instantiate B.map_def B.dtype B.rarg].
    pose proof (slot_domain [] _ _ dom (Forall_nil _) sigma 0 [] (Forall_nil _)) as same.
    cbn [length Nat.add] in same. exact (f_equal (fun opt : option (option (Kernames.inductive * Instance.t)) =>
      match opt with Some (Some (i,_)) => Some i.(Kernames.inductive_mind)
      | _ => None end) (eq_sym same)). }
  rewrite keys. clear keys. f_equal.
  generalize #|defs|. unfold block in all. remember (positions defs) as ar in all. clear Heqar. induction all as [|d rest [ty [dom [major b]]] tail ih]; intro width; [reflexivity|].
  cbn [map forallb]. rewrite ih. f_equal.
  cbn [instantiate B.map_def B.dbody]. destruct major; reflexivity.
Qed.
Lemma uniform_subst sigma defs :
  template_fix_relevance_uniform (substitute sigma defs) = template_fix_relevance_uniform defs.
Proof.
  unfold substitute. generalize #|defs|. intros width.
  destruct defs as [|d rest]; [reflexivity|].
  cbn [map template_fix_relevance_uniform]. induction rest; [reflexivity|].
  cbn [map forallb]. now rewrite IHrest.
Qed.

(** Substituting an in-scope variable at the bottom of a rule commutes
    with substituting the ambient methods above it. Template substitution
    normalizes spines, so the methods must already have normalized spines. *)
Definition normalized sigma := map (subst [] 0) sigma = sigma.

Lemma beta_swap sigma i bound t : normalized sigma -> i < bound ->
  forall d cut, cut = d + bound ->
  subst sigma cut (subst [tRel i] d t) =
  subst [tRel i] d (subst sigma (S cut) t).
Proof.
  intros norm lt.
  induction t using term_forall_list_rect; intros d cut eq;
    cbn [subst]; try rewrite !beta_subst_mkApps.
  all: try reflexivity.
  all: tryif (lazymatch goal with |- subst _ _ (if _ then _ else _) = _ => idtac end) then idtac else (
    unfold map_predicate, map_branch, TemplateBasicAst.map_def;
    cbn; autorewrite with map;
    unfold tCasePredProp, tCaseBrsType, tFixType in *; cbn in *;
    try (match goal with |- context [pinvert ?p] =>
      let o := fresh in set (o := pinvert p) in *; clearbody o; destruct o; cbn in * end);
    repeat (progress (try PCUICAstUtils.solve_all; try rewrite !Nat.add_succ_r;
      try solve [eauto | match goal with IH : forall d cut, _ -> _ |- _ => apply IH; lia end];
      try (lazymatch goal with |- subst _ _ _ = subst _ _ _ => idtac | _ => f_equal end)))).
  destruct (Nat.leb_spec d n) as [le|small].
  - destruct (Nat.leb_spec (S cut) n) as [high|low].
    + replace (n - d) with (S (n - S d)) by lia. cbn [nth_error length subst]. rewrite (proj2 (nth_error_None (@nil term) (n - S d)) ltac:(cbn; lia)). cbn [subst].
      destruct (Nat.leb_spec cut (n - 1)); [|lia].
      replace (n - 1 - cut) with (n - S cut) by lia.
      destruct (nth_error sigma (n - S cut)) as [x|] eqn:idx.
      * pose proof (beta_subst_lift [tRel i] cut 0 d x ltac:(lia) ltac:(lia)) as hsub.
        cbn [length Nat.add] in hsub. rewrite hsub.
        pose proof (f_equal (fun l => nth_error l (n - S cut)) norm) as h.
        cbn in h. rewrite nth_error_map, idx in h. injection h as ->. reflexivity.
      * apply nth_error_None in idx. cbn [subst]. destruct (Nat.leb_spec d (n - #|sigma|)); [|lia].
        replace (n - #|sigma| - d) with (S (n - #|sigma| - S d)) by lia.
        cbn [nth_error length]. rewrite (proj2 (nth_error_None (@nil term) (n - #|sigma| - S d)) ltac:(cbn; lia)). f_equal. lia.
    + destruct (n - d) eqn:nd; cbn [nth_error subst lift length].
      * rewrite (proj2 (Nat.leb_le d n) le), nd. cbn [nth_error lift]. rewrite (proj2 (Nat.leb_le 0 i) ltac:(lia)).
        destruct (Nat.leb_spec cut (d + i)); [lia|reflexivity].
      * rewrite (proj2 (Nat.leb_le d n) le), nd. cbn [nth_error length].
        rewrite (proj2 (nth_error_None (@nil term) n0) ltac:(cbn; lia)). cbn [subst].
        destruct (Nat.leb_spec cut (n - 1)); [lia|reflexivity].
  - destruct (Nat.leb_spec (S cut) n); [lia|]. cbn [subst].
    destruct (Nat.leb_spec cut n); [lia|]. destruct (Nat.leb_spec d n); [lia|reflexivity].
Qed.

Local Lemma closed_apps k f args :
  closedn k (mkApps f args) = (closedn k f && forallb (closedn k) args).
Proof.
  destruct args as [|a args]; [now rewrite andb_true_r|].
  destruct f; cbn [mkApps closedn]; try reflexivity.
  now rewrite forallb_app, andb_assoc.
Qed.

Local Lemma closed_subst sigma t : forall k cut, k <= cut ->
  closedn k t = true -> closedn k (subst sigma cut t) = true.
Proof.
  induction t using term_forall_list_rect; intros k cut le ok; cbn [subst].
  1: { cbn [closedn] in ok. apply Nat.ltb_lt in ok.
       rewrite (proj2 (Nat.leb_gt cut n) ltac:(lia)). now apply Nat.ltb_lt. }
  all: try rewrite closed_apps; cbn [closedn] in *; try reflexivity.
  all: syntax_parts; match goal with
    | IH : forall j c, _ -> closedn j ?x = true -> _ |- closedn ?a (subst _ ?b ?x) = true =>
       apply (IH a b); [lia|assumption] end.
Qed.

Local Lemma independent_beta outer width i t : forall d k, d + i < k ->
  independent_application outer (S k) width t = true ->
  independent_application outer k width (subst [tRel i] d t) = true.
Proof.
  induction t using term_forall_list_rect; intros d k lt ok; cbn [subst].
  1: { unfold independent_application in *. cbn [closedn noccur_between] in ok.
       destruct (Nat.leb_spec d n).
       - destruct (n - d) as [|j] eqn:idx; cbn [nth_error lift length].
         1: rewrite (proj2 (Nat.leb_le 0 i) ltac:(lia)).
         2: rewrite (proj2 (nth_error_None (@nil term) j) ltac:(cbn; lia)).
         all: cbn [closedn noccur_between]; rewrite ?andb_true_iff, ?orb_true_iff,
           ?Nat.ltb_lt, ?Nat.leb_le in *; lia.
       - cbn [closedn noccur_between]. apply andb_true_iff. split;
           [apply orb_true_iff; left|]; apply Nat.ltb_lt; lia. }
  all: unfold independent_application in *; try rewrite absent_apps, closed_apps;
    cbn [noccur_between closedn] in *; try reflexivity.
  all: syntax_parts; repeat rewrite Nat.add_assoc in *.
  all: repeat rewrite Nat.add_succ_r in *; repeat rewrite Nat.add_assoc in *.
  all: match goal with
    | IH : forall d k, _ -> _ -> _ |- noccur_between ?j _ (subst _ ?a _) = true =>
        specialize (IH a j ltac:(lia) ltac:(apply andb_true_iff; split; assumption));
        apply andb_true_iff in IH as [? ?]; assumption
    | IH : forall d k, _ -> _ -> _ |- closedn (?j + _ + _) (subst _ ?a _) = true =>
        specialize (IH a j ltac:(lia) ltac:(apply andb_true_iff; split; assumption));
        apply andb_true_iff in IH as [? ?]; assumption
    | IH : forall d k, _ -> _ -> _ |- closedn (S _) (subst _ ?a _) = true =>
        specialize (IH a (S k) ltac:(lia) ltac:(apply andb_true_iff; split; assumption));
        apply andb_true_iff in IH as [? ?]; assumption
    end.
Qed.

Lemma instantiate_subst sigma k width args f b :
  normalized sigma -> LeanGuard.instantiate k f args = Some b ->
  LeanGuard.instantiate k (subst sigma (k + width) f) (map (subst sigma (k + width)) args)
    = Some (subst sigma (k + width) b).
Proof.
  intro norm. induction args as [|a args ih] in f |- *.
  - cbn. now intros [= ->].
  - destruct a, f; cbn [LeanGuard.instantiate]; try discriminate.
    destruct (_ && _) eqn:ok; [|discriminate].
    apply andb_true_iff in ok as [lo cl].
    cbn [map subst]. rewrite (proj2 (Nat.leb_gt (k+width) n) ltac:(apply Nat.ltb_lt in lo; lia)).
    cbn [LeanGuard.instantiate]. rewrite lo, (closed_subst sigma _ _ _ (Nat.le_add_r _ _) cl).
    intro h. specialize (ih _ h).
    rewrite (shared_subst_exact [tRel n] 0 f2) in ih.
    rewrite (shared_subst_exact [tRel n] 0 (subst sigma (S (k+width)) f2)).
    rewrite (beta_swap sigma n (k+width) _ norm ltac:(apply Nat.ltb_lt in lo; lia)
      0 _ eq_refl) in ih. exact ih.
Qed.

Lemma instantiate_free outer k width args f b :
  LeanGuard.instantiate k f args = Some b ->
  independent_application outer k width f = true ->
  independent_application outer k width b = true.
Proof.
  induction args as [|a args ih] in f |- *.
  - cbn. now intros [= ->].
  - destruct a, f; cbn [LeanGuard.instantiate]; try discriminate.
    destruct (_ && _) eqn:ok; [|discriminate].
    apply andb_true_iff in ok as [lo _]. apply Nat.ltb_lt in lo.
    intros h free. apply (ih _ h). rewrite (shared_subst_exact [tRel n] 0 f2).
    apply independent_beta; [exact lo|].
    unfold independent_application in *. cbn [noccur_between closedn] in free.
    repeat rewrite andb_true_iff in *. tauto.
Qed.

Lemma rule_free outer k width t :
  independent_application outer k width t = true ->
  independent_application outer k width (LeanGuard.rule k t) = true.
Proof.
  destruct t; try easy. destruct t; try easy. cbn [LeanGuard.rule].
  destruct (LeanGuard.instantiate _ _ _) eqn:inst; [|easy].
  intro free. eapply instantiate_free; [exact inst|].
  unfold independent_application in *. apply andb_true_iff in free as [af cf].
  apply andb_true_iff in af as [af _]. apply andb_true_iff in cf as [cf _].
  now apply andb_true_iff.
Qed.

Local Lemma rule_apps outer k width f a args :
  independent_application outer k width f = true ->
  LeanGuard.rule k (mkApps f (a :: args)) = mkApps f (a :: args) \/
  independent_application outer k width (LeanGuard.rule k (mkApps f (a :: args))) = true.
Proof.
  intro free. destruct f; try (left; reflexivity).
  - cbn [mkApps LeanGuard.rule]. destruct (LeanGuard.instantiate _ _ _) eqn:h;
      [right; now apply (instantiate_free _ _ _ _ _ _ h)|now left].
  - destruct f; try (left; reflexivity).
    cbn [mkApps LeanGuard.rule]. destruct (LeanGuard.instantiate _ _ _) eqn:h; [|now left].
    right. apply andb_true_iff in free as [af cf]. apply (instantiate_free _ _ _ _ _ _ h).
    apply andb_true_iff in af as [af _]. apply andb_true_iff in cf as [cf _].
    now apply andb_true_iff.
Qed.

Section Rule.
Context (ds : TemplateStaged.template_staged_declarations) (ar : list nat)
  (sigma : list term) (outer : nat)
  (norm : normalized sigma).
Local Abbreviation width := #|ar|.
Local Abbreviation cut ctx := (#|(ctx : list guard_slot)| + width).

Local Lemma fresh_rule ctx t :
  body ds ar sigma outer ctx [] t ->
  LeanGuard.rule #|ctx| (subst sigma (cut ctx) t) = subst sigma (cut ctx) t \/
  independent_application outer #|ctx| width (LeanGuard.rule #|ctx| (subst sigma (cut ctx) t)) = true.
Proof.
  intro shape. inversion shape; subst.
  - rewrite (syntax_supported_subst _ _ _ H0). destruct t; try discriminate; left; reflexivity.
  - inversion H; subst.
    + right. apply rule_free. now apply independent_subst.
    + assert (i < width) by (apply nth_error_Some; congruence).
      cbn [subst]. rewrite (proj2 (Nat.leb_gt (cut ctx) (#|ctx|+i)) ltac:(lia)).
      left. reflexivity.
    + cbn [subst]. rewrite (proj2 (Nat.leb_le _ _) (Nat.le_add_r _ _)), Nat.add_sub_swap by lia.
      rewrite Nat.sub_diag, Nat.add_0_l.
      match goal with h : nth_error sigma _ = Some _ |- _ => rewrite h end.
      apply rule_apps. now apply lifted.
  - left. reflexivity.
  - left. reflexivity.
Qed.

Lemma old_rule k t :
  LeanGuard.rule k t = t \/
  LeanGuard.rule k (subst sigma (k + width) t) = subst sigma (k + width) (LeanGuard.rule k t).
Proof.
  destruct t; try (left; reflexivity). destruct t; try (left; reflexivity).
  cbn [LeanGuard.rule]. destruct (LeanGuard.instantiate _ _ _) eqn:h; [right|now left].
  match type of h with LeanGuard.instantiate _ _ ?xs = _ => destruct xs as [|a args] end.
  - cbn [LeanGuard.instantiate] in h. now injection h as <-.
  - pose proof (instantiate_subst _ _ width _ _ _ norm h) as ok.
    cbn [subst map] in ok. cbn [subst mkApps map LeanGuard.rule]. now rewrite ok.
Qed.

(** Expansion can become enabled by substitution. Such a fresh result
    is scoped and independent of the recursive block. Previously enabled
    rules are handled by [instantiate_subst]. *)
Lemma branch_rule ctx heads t :
  body ds ar sigma outer ctx [] (LeanGuard.rule #|ctx| t) ->
  actual outer #|ctx| width (scan outer ds ar heads ctx [])
    (subst sigma (cut ctx) (LeanGuard.rule #|ctx| t)) = true ->
  actual outer #|ctx| width (scan outer ds ar heads ctx [])
    (LeanGuard.rule #|ctx| (subst sigma (cut ctx) t)) = true.
Proof.
  destruct (old_rule #|ctx| t) as [same|expanded]; [rewrite same|now rewrite expanded].
  intros shape success. destruct (fresh_rule _ _ shape) as [->|free]; [assumption|].
  now apply orb_true_iff; right.
Qed.

Local Lemma arms_view heads ctx ci c bs start :
  (forall i b, nth_error bs i = Some b ->
    body ds ar sigma outer (enter ds ctx ci c (start+i) b) []
      (LeanGuard.rule (#|b.(bcontext)| + #|ctx|) b.(bbody))) ->
  arms ds ar outer heads ctx ci c start
    (map_branches_k (subst sigma) (cut ctx) (map_branches_k LeanGuard.rule #|ctx| bs)) = true ->
  arms ds ar outer heads ctx ci c start
    (map_branches_k LeanGuard.rule #|ctx| (map_branches_k (subst sigma) (cut ctx) bs)) = true.
Proof.
  induction bs as [|b rest ih] in start |- *; intro steps; [easy|].
  pose proof (steps 0 b eq_refl) as first. rewrite Nat.add_0_r in first.
  cbn [map_branches_k map arms map_branch bbody bcontext].
  intros [ok tail]%andb_true_iff. apply andb_true_iff. split.
  - pose proof (branch_rule (enter ds ctx ci c start b) heads b.(bbody)) as rule.
    unfold enter in *. rewrite !length_app, !slots_length in rule. rewrite !length_app, !slots_length in ok.
    rewrite !length_app, !slots_length.
    rewrite !Nat.add_assoc in ok |- *. exact (rule first ok).
  - apply ih; [|exact tail]. intros i b' idx. specialize (steps (S i) b' idx).
    now rewrite Nat.add_succ_r in steps.
Qed.

Local Lemma scan_view heads ctx pending t :
  body ds ar sigma outer ctx pending (LeanGuard.view #|ctx| t) ->
  scan outer ds ar heads ctx pending (subst sigma (cut ctx) (LeanGuard.view #|ctx| t)) = true ->
  scan outer ds ar heads ctx pending (LeanGuard.view #|ctx| (subst sigma (cut ctx) t)) = true.
Proof.
  induction t in ctx, pending |- *; cbn [LeanGuard.view]; try (intros _ ok; exact ok).
  - intro h. inversion h; subst. now rewrite (syntax_supported_subst _ _ _ H0).
  - intro h. inversion h; subst; try discriminate.
    destruct pending as [|mark rest]; cbn [subst LeanGuard.view scan].
    all: intros [ty b]%andb_true_iff; apply andb_true_iff; split; [exact ty|].
    all: apply IHt2; assumption.
  - intro h. inversion h; subst; try discriminate.
    cbn [subst map]. destruct (subst sigma (cut ctx) t); easy.
  - intro h. inversion h; subst; try discriminate.
    cbn [subst LeanGuard.view]. match goal with a : syntax_supported _ _ = true |- _ => rewrite (syntax_supported_subst _ _ _ a) end.
    rewrite !scan_case. intros [ok arms_ok]%andb_true_iff. apply andb_true_iff.
    split; [exact ok|]. apply arms_view; [|exact arms_ok].
    intros i b idx. specialize (H7 i (map_branch (LeanGuard.rule (#|b.(bcontext)| + #|ctx|)) b)
      ltac:(rewrite nth_error_map, idx; reflexivity)). exact H7.
Qed.
End Rule.

Local Lemma major_view ds sigma j t k depth :
  case_major j (LeanGuard.view k t) ->
  consumes_major j (LeanGuard.view k (subst sigma depth t)) = true /\
  on_major ds j (LeanGuard.view k (subst sigma depth t)) = true.
Proof.
  induction j in t, k, depth |- *; destruct t; cbn [LeanGuard.view]; intro h; inversion h; subst.
  - destruct t2; cbn [LeanGuard.view] in *; try discriminate.
    match goal with eq : tCase _ _ _ _ = tCase _ _ _ _ |- _ => inversion eq; subst end.
    split; reflexivity.
  - apply IHj. assumption.
Qed.

Local Abbreviation viewed := (B.map_def (@id term) (LeanGuard.view 0)).

Lemma check_view ds sigma outer ar d :
  normalized sigma ->
  member ds sigma outer ar (viewed d) ->
  check ds outer ar (instantiate sigma #|ar| (viewed d)) = true ->
  check ds outer ar (viewed (instantiate sigma #|ar| d)) = true.
Proof.
  intros norm [_ [_ [major shape]]].
  cbn [B.map_def B.rarg B.dbody] in major.
  destruct (major_view ds sigma _ _ _ #|ar| major) as [eat hit].
  unfold check, check_body, guarded_definition, major_arguments, instantiate.
  cbn [B.map_def B.dtype B.dbody B.rarg]. rewrite eat, hit.
  repeat rewrite andb_true_iff. intros [[[ [dom _] ty] _] ok].
  repeat split; try assumption.
  exact (scan_view ds ar sigma outer norm true [] _ _ shape ok).
Qed.

Theorem guard_view ds sigma outer defs :
  normalized sigma -> block ds sigma outer (LeanGuard.block defs) ->
  guard outer ds (substitute sigma (LeanGuard.block defs)) = true ->
  guard outer ds (LeanGuard.block (substitute sigma defs)) = true.
Proof.
  intros norm all. unfold guard, substitute, LeanGuard.block. cbv zeta.
  rewrite !length_map, !map_map, !forallb_map.
  change (negb (#|defs| =? 0) &&
    forallb (fun d => check ds outer (positions defs) (instantiate sigma #|defs| (viewed d))) defs = true ->
    negb (#|defs| =? 0) &&
    forallb (fun d => check ds outer (positions defs) (viewed (instantiate sigma #|defs| d))) defs = true).
  assert (len : #|defs| = #|positions defs|) by (unfold positions; now rewrite List.length_rev, length_map).
  rewrite len, !andb_true_iff, !forallb_forall.
  intros [nz ok]. split; [assumption|]. intros d hd.
  apply check_view; [assumption| |now apply ok].
  assert (same : positions (LeanGuard.block defs) = positions defs).
  { unfold positions, LeanGuard.block. now rewrite map_map. }
  unfold block in all. rewrite same in all.
  apply (proj1 (Forall_forall _ _) all). now apply in_map.
Qed.

Local Lemma shape_view ds sigma defs :
  direct_wf_fixpoint ds (LeanGuard.block (substitute sigma defs)) =
  direct_wf_fixpoint ds (substitute sigma (LeanGuard.block defs)).
Proof.
  rewrite lean_view_fixpoint. unfold direct_wf_fixpoint, substitute, LeanGuard.block.
  rewrite length_map, !map_map. f_equal.
  generalize #|defs|. intros depth. induction defs as [|d rest ih]; [reflexivity|].
  cbn [map forallb instantiate B.map_def B.dbody]. rewrite ih.
  destruct d.(B.dbody); reflexivity.
Qed.

Local Lemma uniform_view defs :
  template_fix_relevance_uniform (LeanGuard.block defs) = template_fix_relevance_uniform defs.
Proof.
  destruct defs as [|d rest]; [reflexivity|]. unfold LeanGuard.block.
  cbn [map template_fix_relevance_uniform]. induction rest; [reflexivity|].
  cbn [map forallb]. now rewrite IHrest.
Qed.

(** The direct route suffices even if structural checking changes its
    decision. Only the substituted methods need normalized spines. *)
Theorem executable_subst ds sigma u decl retro gamma defs :
  forallb (closedn #|gamma|) sigma = true ->
  block ds sigma #|gamma| (LeanGuard.block defs) ->
  normalized sigma ->
  template_fix_relevance_uniform (LeanGuard.block defs) = true ->
  guard #|sigma| ds (LeanGuard.block defs) = true ->
  direct_wf_fixpoint ds (LeanGuard.block defs) = true ->
  @template_recursive_guard lean_template_guard u decl retro ds false gamma
    (substitute sigma defs) = true.
Proof.
  intros scope shaped norm uniform accepted valid.
  rewrite lean_recursive_guard_view.
  unfold template_recursive_guard. cbn [list_template_guard template_guard].
  rewrite shape_view, (shape_subst _ _ _ _ shaped), valid, andb_true_r.
  unfold list_guard_route. rewrite uniform_view in uniform. rewrite uniform_view, uniform_subst, uniform.
  cbn [negb andb]. destruct (template_structural_fix_guard _ _); [reflexivity|].
  rewrite <- (guard_subst _ _ _ scope _ shaped) in accepted.
  rewrite (guard_view _ _ _ _ norm shaped accepted). now destruct (cases_only _ _ _).
Qed.

End MethodSubstitution.

Module ErasedMethods.
Import PCUICGuardCorrectSpec PCUICSigmaCalculus PCUICLiftSubst
  PCUICToTemplate TemplateConversionFoundations.
Import TemplateConversionTranslation TemplateConversionContexts MethodSubstitution.

Lemma normalized_erasure sigma : normalized (map trans sigma).
Proof.
  unfold normalized. rewrite map_map. apply map_ext. intro t.
  pose proof (trans_subst t [] 0) as eq. rewrite subst_empty in eq. exact (eq_sym eq).
Qed.

Lemma erased_instance defs sigma :
  map template_erased_definition (inst_mfix defs (subst_fn sigma)) =
  substitute (map trans sigma) (map template_erased_definition defs).
Proof.
  unfold inst_mfix, substitute. rewrite length_map, !map_map.
  apply map_ext. intro d.
  cbv beta iota zeta delta [template_erased_definition instantiate BasicAst.map_def TemplateBasicAst.map_def
    TemplateBasicAst.dtype TemplateBasicAst.dbody TemplateBasicAst.dname TemplateBasicAst.rarg
    BasicAst.dtype BasicAst.dbody BasicAst.dname BasicAst.rarg].
  rewrite <- !trans_subst, subst0_inst, subst_inst_aux.
  f_equal.
Qed.

(** PCUIC erasure produces normalized application spines, including
    for partially applied methods. *)
Theorem executable_inst ds sigma u decl retro gamma defs :
  let raw := LeanGuard.block (map template_erased_definition defs) in
  forallb (Ast.closedn #|gamma|) (map trans sigma) = true ->
  block ds (map trans sigma) #|gamma| raw ->
  template_fix_relevance_uniform raw = true ->
  DirectList.guard #|sigma| ds raw = true ->
  direct_wf_fixpoint ds raw = true ->
  @template_recursive_guard lean_template_guard u decl retro ds false (trans_local gamma)
    (map template_erased_definition (inst_mfix defs (subst_fn sigma))) = true.
Proof.
  intros raw scope shape rel ok wf. rewrite erased_instance.
  apply executable_subst; rewrite ?trans_local_length, ?length_map;
    try assumption; apply normalized_erasure.
Qed.
End ErasedMethods.
