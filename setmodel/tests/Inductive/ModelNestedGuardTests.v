(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import List ssreflect.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SafeChecker Require Import TemplateStaged.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateNestedStructuralGuard TemplateDirectListGuard.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateListGuardSoundness.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedCalls ModelAccessTests.

Module NestedGuardTests (Import Z : IZFU).
Include ModelNestedCalls.ModelNestedCalls Z.
Module R := AccessRoseTests Z.
Import L ListNotations.
Set Default Goal Selector "!".

(** The rose tree list, with its element fibre reindexed at a family code. *)
Section Rose.
Context (n i : nat) (args : list ZFSet).
Let tag := AC.fcode i args.
Definition F (X : ZFSet -> ZFSet) := R.ListF (fun _ => X tag).
Definition head (_ y _ : ZFSet) := ⟨ tag ; AC.pfst y ⟩.

Lemma maps : AC.JMaps n F.
Proof. intros X Y hx. exact (R.ListF_maps n _ Y (fun _ => hx tag)). Qed.

Lemma acc : AC.JAcc n F oneS oneS R.isCons R.isCons head R.Lgy.
Proof.
  intros X Y hx hy j y h.
  destruct (R.ListF_acc n (fun _ => X tag) Y (fun _ => hx tag) hy j y h)
    as [a [b [c [d e]]]].
  split; [exact a|split; [exact b|split; [|split; [exact d|]]]].
  - intros z hz. apply AC.InT_pair. exact (fstS (R.InT_pair _ _ _) (c z hz)).
  - intros X' Y' hx' hy' cc dd.
    refine (e (fun _ => X' tag) Y' (fun _ => hx' tag) hy' _ dd).
    intros z hz. apply R.InT_pair. exact (fstS (AC.InT_pair _ _ _) (cc z hz)).
Qed.

Definition roses := container_occ n F oneS oneS (oneS_in_univ n) (oneS_in_univ n)
  R.isCons R.isCons head R.Lgy maps acc (fun _ => ∅).

Lemma cons_slot x xs : ∅ ∈ R.isCons ∅ ⟨ x ; xs ⟩.
Proof.
  apply ZFincomp. split; [exact empty_in_oneS|].
  exists x, xs. reflexivity.
Qed.

(** The tail is a different kind of edge from the head. Following both
    gives an IH at the second element, with the original family code. *)
Lemma second (P : AC.fam) E X x y xs :
  AC.TSp n X -> ⟨ x ; ⟨ y ; xs ⟩ ⟩ ∈ na_F roses E X ->
  field_ih n P roses E ⟨ x ; ⟨ y ; xs ⟩ ⟩ -> P i args y.
Proof.
  intros hx hy h.
  refine (container_ih n F oneS oneS (oneS_in_univ n) (oneS_in_univ n)
    R.isCons R.isCons head R.Lgy maps acc (fun _ => ∅) E _ X P i args y hx hy _ h).
  refine (AC.visit_deeper _ _ _ _ _ _ ∅ _ (cons_slot _ _) _).
  assert (e : R.Lgy ∅ ⟨ x ; ⟨ y ; xs ⟩ ⟩ ∅ ≡ ⟨ ∅ ; ⟨ y ; xs ⟩ ⟩).
  { exact (fequal (setMkPair ∅) (AC.psnd_pair _ _)). }
  refine (transpS (fun j => AC.nested_visit _ _ _ _ j _ _) (sym (AC.pfst_eq _ _ _ e)) _).
  refine (transpS (fun z => AC.nested_visit _ _ _ _ ∅ z _) (sym (AC.psnd_eq _ _ _ e)) _).
  refine (transpS (AC.nested_visit _ _ _ _ ∅ _) _
    (AC.visit_field _ _ _ _ ∅ _ ∅ (cons_slot y xs))).
  exact (fequal (setMkPair tag) (AC.pfst_pair _ _)).
Qed.

Lemma roses_small : small_field n roses.
Proof.
  intros E X hx. exact (AC.Nest_maps n F oneS oneS (oneS_in_univ n)
    R.isCons R.isCons head R.Lgy maps acc X hx ∅).
Qed.

(** [List (List Rose)]: reach the second rose in the first inner list.
    The outer container sees whole lists as its parameter. *)
Lemma nested_second (P : AC.fam) E X x y xs xss :
  AC.TSp n X ->
  ⟨ ⟨ x ; ⟨ y ; xs ⟩ ⟩ ; xss ⟩ ∈ na_F (compose_occ n roses roses roses_small) E X ->
  field_ih n P (compose_occ n roses roses roses_small) E ⟨ ⟨ x ; ⟨ y ; xs ⟩ ⟩ ; xss ⟩ ->
  P i args y.
Proof.
  intros hx hy h.
  set (ys := ⟨ x ; ⟨ y ; xs ⟩ ⟩).
  set (Y := fun _ : ZFSet => na_F roses E X).
  have hY : AC.TSp n Y := fun _ => roses_small E X hx.
  assert (path : AC.nested_visit R.isCons R.isCons head R.Lgy ∅ ⟨ ys ; xss ⟩ ⟨ tag ; ys ⟩).
  { refine (transpS (AC.nested_visit _ _ _ _ ∅ _) _
      (AC.visit_field _ _ _ _ ∅ _ ∅ (cons_slot ys xss))).
    exact (fequal (setMkPair tag) (AC.pfst_pair _ _)). }
  apply (second P E X x y xs hx).
  - destruct (fstS (AC.visit_support n F oneS oneS (oneS_in_univ n) (oneS_in_univ n)
      R.isCons R.isCons head R.Lgy maps acc Y hY _ _ hy _) path) as [p [hp ep]].
    exact (fstS (AC.InT_pair Y tag ys)
      (transpS (AC.InT Y) ep (fstS (sndS (na_acc roses E Y hY _ hy)) p hp))).
  - exact (transpS (field_ih n P roses E) (AC.psnd_pair _ _)
      (compose_visit n F oneS oneS (oneS_in_univ n) (oneS_in_univ n)
        R.isCons R.isCons head R.Lgy maps acc (fun _ => ∅) roses roses_small E _ Y P _ hY hy path h)).
Qed.

(** Force a unit thunk before visiting the second element. *)
Lemma force_second (P : AC.fam) E X f x y xs :
  AC.TSp n X -> f ∈ InformativeProducts.setPi oneS (fun _ => na_F roses E X) ->
  app f ∅ ≡ ⟨ x ; ⟨ y ; xs ⟩ ⟩ ->
  field_ih n P (arrow_occ n oneS (oneS_in_univ n) roses) E f -> P i args y.
Proof.
  intros hx hf eq h. apply (second P E X x y xs hx).
  - exact (transpS (fun z => z ∈ na_F roses E X) eq (InformativeProducts.app_in_pi _ _ _ _ hf empty_in_oneS)).
  - exact (transpS (field_ih n P roses E) eq
      (force_ih n oneS (oneS_in_univ n) P roses E X f ∅ hf empty_in_oneS h)).
Qed.

(** Follow the leftmost child to a leaf. Depth zero is the empty set and
    successor is singleton. Even the oracle at a leaf is arbitrary. *)
Definition depth_step (t : fnode) (rec : fnode -> ZFSet) :=
  {z ϵ setSingl (rec (0, R.pfst (snd t))) ∣ ∅ ∈ R.isCons ∅ (snd t)}.
Definition depths (_ : fnode) := 𝕍 n.
Definition trees (t : fnode) := snd t ∈ R.Rose n.

Theorem depth_determined x :
  x ∈ R.Rose n -> determined depths depth_step trees (0,x).
Proof.
  intros hx. refine (sndS (R.Rose_ind n (fun y => trees (0,y) ∧ determined depths depth_step trees (0,y))
    _ x hx)).
  intros j y hy ih.
  assert (tree : trees (0,y)).
  { unfold trees. apply (transpS (fun X => y ∈ X) (sym (R.Rose_fix n))).
    apply ZFincomp in hy. apply ZFincomp. split; [exact (fstS hy)|].
    destruct (R.Lp_inv n (R.ListF (R.mu n (R.List n))) j y (sndS hy)) as [Y [hY [le h]]].
    exact (R.Lp_closed n (R.ListF (R.mu n (R.List n))) Y hY le ∅ y h). }
  split; [exact tree|].
  pose (D := fun c => trees c ∧ determined depths depth_step trees c).
  refine (determine depths depth_step trees (0,y) D tree _ (fun c h => h)).
  apply ZFincomp in hy.
  destruct (R.Lp_inv n (R.ListF (R.mu n (R.List n))) j y (sndS hy)) as [Y [hY [le h]]].
  apply inSetUnion in h. destruct h as [nil|cons].
  - apply inSetSingl in nil.
    refine (branch_eq _ _ _ _ _ (branch_pure D depths ∅ _ (empty_in_univ n)) _).
    intro rec. apply ZFext; [apply empty_sub|]. intros z hz.
    apply ZFincomp in hz. destruct hz as [_ slot]. apply ZFincomp in slot.
    destruct slot as [_ [a [b e]]]. destruct (pair_not_empty a b (trans (sym e) nil)).
  - apply R.in_prod in cons. destruct cons as [a [ha [b [hb e]]]].
    pose proof (transpS (fun l => ∅ ∈ R.isCons j l) (sym e) (cons_slot a b)) as slot.
    assert (child : D (0, R.pfst y)).
    { destruct (fstS (R.visit_support n R.ListF oneS oneS (oneS_in_univ n) (oneS_in_univ n)
        R.isCons R.isCons R.Lgx R.Lgy (R.ListF_maps n) (R.ListF_acc n)
        _ (R.Rose_tsmall n) j y (sndS (R.in_mu _ _ j y (R.ListF_mapsX n _ (R.Rose_tsmall n))) (sndS hy))
        _ ) (R.visit_field _ _ _ _ j y ∅ slot)) as [p [hp ep]].
      exact (transpS (fun x => D (0,x)) (R.psnd_eq _ _ _ ep) (ih p hp)). }
    refine (branch_eq _ _ _ _ _ (branch_bind D depths _ _ (fun z _ => setSingl z) _
      (branch_call D depths _ child) (fun z hz => branch_pure _ _ _ _ (setSingl_sorting hz))) _).
    intro rec. apply ZFext.
    + intros z hz. apply ZFincomp. exact (mkAndS hz slot).
    + intros z hz. apply ZFincomp in hz. exact (fstS hz).
Qed.

Corollary depth_solution x :
  x ∈ R.Rose n ->
  let depth := answer depths depth_step in
  depth (0,x) ∈ 𝕍 n ∧ depth (0,x) ≡ depth_step (0,x) depth ∧
  (forall rec, (forall t, trees t -> rec t ≡ depth_step t rec) -> rec (0,x) ≡ depth (0,x)).
Proof.
  intro hx. destruct (depth_determined x hx) as [ev unique].
  exact (mkAndS (eval_typed _ _ _ _ ev) (mkAndS (answer_eq _ _ _ ev) unique)).
Qed.

(** The ordinary pair representation satisfies the two equations used
    in the Template callback proof. *)
Lemma reading ind (value : Ast.term -> ZFSet) :
  (forall u A x xs, value (ListGuard.cell ind u A x xs) ≡ ⟨ value x ; value xs ⟩) ->
  cons_reading R.isCons R.isCons head R.Lgy ind ∅ value (fun x => ⟨ tag ; value x ⟩).
Proof.
  intros cons u A x xs. specialize (cons u A x xs).
  pose proof (transpS (fun l => ∅ ∈ R.isCons ∅ l) (sym cons) (cons_slot _ _)) as slot.
  split; exists ∅; split; try exact slot.
  - exact (fequal (setMkPair tag) (AC.pfst_eq _ _ _ cons)).
  - exact (fequal (setMkPair ∅) (AC.psnd_eq _ _ _ cons)).
Qed.

(** Combine the actual callback trace with a second traversal inside its
    head. The head itself is a list, so no recursive call on it is used. *)
Lemma callback_second ind (value : Ast.term -> ZFSet)
    fn A Q base step v h t (P : AC.fam) E X x y xs :
  (forall u A x xs, value (ListGuard.cell ind u A x xs) ≡ ⟨ value x ; value xs ⟩) ->
  ListGuard.reaches ind fn A Q base step v h t ->
  AC.TSp n X ->
  value v ∈ na_F (compose_occ n roses roses roses_small) E X ->
  field_ih n P (compose_occ n roses roses roses_small) E (value v) ->
  value h ≡ ⟨ x ; ⟨ y ; xs ⟩ ⟩ ->
  P i args y.
Proof.
  intros cons trace hx hy ih cell.
  pose proof (callback_ih n F oneS oneS (oneS_in_univ n) (oneS_in_univ n)
    R.isCons R.isCons head R.Lgy maps acc ind ∅ value (fun z => ⟨ tag ; value z ⟩)
    (reading ind value cons) (fun _ => ∅) roses roses_small E X P fn A Q base step v h t
    hx hy (eqS_refl _) trace ih) as [hh inner].
  exact (second P E X x y xs hx (transpS (fun z => z ∈ na_F roses E X) (trans (AC.psnd_pair _ _) cell) hh)
    (transpS (field_ih n P roses E) (trans (AC.psnd_pair _ _) cell) inner)).
Qed.
End Rose.

(** Inside the callback, the binders in de Bruijn order are the
    accumulator, the tail and the head. Only the head authorizes a read. *)
Section CallbackScan.
Context (ds : template_staged_declarations) (d : B.def Ast.term) (hd : d.(B.rarg) = 0).
Let ctx := [Unknown; Unknown; Subterm [] [0]].
Let src i := Ast.tApp (Ast.tRel (reference ctx [d] 0)) [Ast.tRel i].
Let run i := DirectList.scan 0 ds (arities [d]) true ctx [] (src i).

Example callback_scan : run 2 = true /\ run 1 = false /\ run 0 = false.
Proof.
  unfold run, arities. cbn [map]. rw hd. repeat split; reflexivity.
Qed.

Lemma callback_proof g (kn : Kernames.kername) (md : mutual_inductive_body) (u : Universes.Instance.t) v n (nest : nest_ann n) γ mfix m family params major
    (P : AC.fam) e :
  length mfix = 1 ->
  proof_domain g v γ mfix m 0 e ->
  P (family (0,e)) (params (0,e)) (major (0,e)) ->
  (forall j a x, P j a x -> inhabited g v γ mfix m family params major j a x) ->
  ∅ ∈ fconcl g v γ mfix m (0,e).
Proof.
  intros len domain head calls.
  assert (body : aligned ds [d] g kn md u v n nest γ mfix m family params major
    false P (fun _ => FalseS) ctx [] (src 2) (fun _ => ∅) (fconcl g v γ mfix m (0,e))).
  { refine (al_proof ds [d] g kn md u v n nest γ mfix m family params major false P (fun _ => FalseS) ctx [Ast.tRel 2] 0 d e
      eq_refl eq_refl domain _).
    intros selected arg. exact (track_hole P n _ _ _ _ _ _ (eqS_refl _) (fun _ => head)). }
  pose proof (aligned_sound 0 ds [d] g kn md u v n nest γ mfix m family params major
    false P _ (eq_sym len) calls _ _ _ _ _ body (proj1 callback_scan)) as cert.
  refine (fstS (branch_sound _ _ _ _ cert (fun _ => ∅) _)).
  intros c impossible. destruct impossible.
Qed.
End CallbackScan.
End NestedGuardTests.

From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAstUtils PCUICLiftSubst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification.
From MetaRocq.SafeChecker.GuardChecker Require PCUICStructuralGuardTests.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateStructuralGuard TemplateLeanGuard.
From MetaRocq.SetModel Require Import ModelNestedAlignment ModelDependentAlignment.

(** Two successive matches, with a call on the predecessor of the
    predecessor. Use the same declaration metadata as the guard tests.
    The term returns zero in both base cases. *)
Module AlignmentTest (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedAlignment.ModelNestedAlignment Z C.
Module G := PCUICStructuralGuardTests.
Import L ListNotations.
Set Default Goal Selector "!".

Local Definition ds := stage_completed
  (match trans_global_decls G.g_env.(declarations) with Some l => l | None => [] end).
Local Definition ci := mk_case_info (mkInd G.nat_kn 0) 0 Relevant.
Local Definition tnat := Ast.tInd (mkInd G.nat_kn 0) [].
Local Definition pred0 : Ast.predicate Ast.term :=
  {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [G.g_name];
     Ast.preturn := tnat; Ast.pinvert := None |}.
Local Definition pred1 : predicate term :=
  {| puinst := G.g_inst; pparams := []; pindices := []; psort := G.g_sort;
     pcontext := [vass G.g_name G.g_sort G.natT]; preturn := G.natT |}.
Local Definition leaf0 := Ast.tConstruct (mkInd G.nat_kn 0) 0 [].
Local Definition left (h : nat) t k : Ast.branch Ast.term :=
  match k with
  | 0 => {| Ast.bcontext := []; Ast.bbody := leaf0 |}
  | _ => {| Ast.bcontext := [G.g_name]; Ast.bbody := t |}
  end.
Local Definition right (h : nat) t k : branch term :=
  match k with
  | 0 => mk_branch [] G.zero
  | _ => mk_branch [vass G.g_name G.g_sort G.natT] t
  end.
Local Definition source_case h t := Ast.tCase ci pred0 (Ast.tRel 0) [left h t 0;left h t 1].
Local Definition target_case h t := tCase ci pred1 (tRel 0) [right h t 0;right h t 1].
Local Definition source arg := source_case 1 (source_case 2 (Ast.tApp (Ast.tRel 3) [Ast.tRel arg])).
Local Definition target := target_case 1 (target_case 2
  (tApp G.g_name G.g_sort G.g_sort G.natT G.natT (tRel 3) (tRel 0))).
Local Definition defs arg : B.mfixpoint Ast.term :=
  [{| B.dname := G.g_name; B.dtype := Ast.tProd G.g_name tnat tnat;
      B.rarg := 0; B.dbody := Ast.tLambda G.g_name tnat (source arg) |}].
Local Definition mf := G.fix1 0 (tLambda G.g_name G.g_sort G.g_sort G.natT G.natT target).
Local Definition Γ : context := [].
Local Definition ann : nest_ann 1 := fun _ k _ =>
  match k with 1 => Some (hole_occ 1 (fun _ => AC.fcode 0 [])) | _ => None end.

Example selected_path :
  template_structural_fix_guard ds (LeanGuard.block (defs 0)) = false /\
  DirectList.guard 0 ds (LeanGuard.block (defs 0)) = true /\
  DirectList.guard 0 ds (LeanGuard.block (defs 2)) = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

Local Definition both := path_body G.nat_kn G.nat_block G.g_inst 1 ann ds (LeanGuard.block (defs 0))
  Γ mf (fun _ => 0) G.natT true G.zero leaf0.
Local Definition succ_fields := fields G.nat_kn G.g_inst 1 ann 0 1
  (G.ctor "S" [vass G.g_name G.g_sort G.natT]).

Lemma successor : succ_fields 0 0 true.
Proof.
  split; [reflexivity|]. exists (vass G.g_name G.g_sort G.natT).
  repeat split; reflexivity.
Qed.

Lemma two_arms (l : locals) ctx strict t t' :
  l 0 0 strict ->
  both succ_fields (Subterm [] [0] :: ctx) t t' ->
  branch_slots ds ci.(ci_ind) 1 (left 0 t 1) (observe ds ctx (Ast.tRel 0)) = [Subterm [] [0]] ->
  0 < #|ctx| ->
  both l ctx (source_case 0 t) (target_case 0 t').
Proof.
  intros slot rec mark lt.
  assert (lifted : lift #|mf| #|ctx| (tRel 0) = tRel 0).
  { destruct ctx; [cbn in lt; lia|reflexivity]. }
  unfold both, source_case, target_case. rw -[tRel 0]lifted.
  eapply (path_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 0 0 strict ci pred0 _ ci pred1 _
    (left 0 t) (right 0 t')).
  - exact slot.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - intros id [|[|[|k]]] cd hi hk; injection hi as <-; try discriminate; injection hk as <-;
      repeat split; try reflexivity; now rw mark.
  - intros id [|[|[|k]]] cd hi hk; injection hi as <-; try discriminate; injection hk as <-.
    + change (both (fields G.nat_kn G.g_inst 1 ann 0 0 (G.ctor "O" [])) ctx leaf0 G.zero).
      apply path_leaf.
    + rw mark. exact rec.
Qed.
Example inferred_body :
  path_block G.nat_kn G.nat_block G.g_inst 1 ann ds (LeanGuard.block (defs 0))
    Γ mf (fun _ => 0) G.natT true G.zero leaf0 (fun _ => target).
Proof.
  intros [|[|k]] d src hd hb; try discriminate.
  cbn [LeanGuard.block defs map nth_error] in hd. injection hd as <-.
  change (Some (source 0) = Some src) in hb. injection hb as <-.
  change (both (initial (fun _ => 0) 0) [Subterm [0] []] (source 0) target).
  apply (two_arms _ _ false); [repeat split; reflexivity| |reflexivity|cbn; lia].
  apply (two_arms _ _ true); [exact successor| |reflexivity|cbn; lia].
  unfold both. refine (path_call G.nat_kn G.nat_block G.g_inst 1 ann ds (LeanGuard.block (defs 0)) Γ mf (fun _ => 0) G.natT true G.zero leaf0 succ_fields [Subterm [] [0]; Subterm [] [0]; Subterm [0] []] 0 0 _
    (mk_app_annot G.g_name G.g_sort G.g_sort G.natT G.natT (tRel 0)) _ _ _ _ _).
  - reflexivity.
  - cbn; lia.
  - exact successor.
  - reflexivity.
  - reflexivity.
Qed.

Example inferred_alignment g v γ :
  genv_ok g -> interp g v γ G.zero ∈ interp g v γ G.natT ->
  (forall j id k, nth_error G.nat_block.(ind_bodies) j = Some id ->
    forall idxs x, g.(g_branch) (mkInd G.nat_kn j) k G.g_inst v [] idxs x ≡
      branch_sem g G.nat_block id k G.g_inst v [] idxs x) ->
  block_alignment ds (LeanGuard.block (defs 0)) g G.nat_kn G.nat_block G.g_inst v 1 ann
    γ mf (fun _ => 1) (fun _ => 0) (fun _ => []) (fun t => pfst t.2) (fun _ => target).
Proof.
  intros ok zero branches.
  refine (path_alignment g ok G.nat_kn G.nat_block eq_refl G.g_inst v 1 ann ds
    (LeanGuard.block (defs 0)) Γ γ ttS mf (fun _ => 0) G.natT true _ _ branches
    G.zero leaf0 zero eq_refl _ 0 (proj1 (proj2 selected_path)) (fun _ => target) inferred_body _).
  - discriminate.
  - intros [|k] hk; [exists G.g_name, G.g_sort; reflexivity|cbn in hk; lia].
  - intros [|[|k]] d hd; try discriminate. injection hd as <-. reflexivity.
  - intros [|k] hk; [reflexivity|cbn in hk; lia].
Qed.
End AlignmentTest.

(** In a mutual block the caller has three arguments (n, v : Vec n,
    major) and the callee four (n, v : Vec n, extra, major). In the
    successor arm the new predecessor is local 0, v is local 2 and n
    is local 3. The called function returns Vec n. *)
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICTyping.
Module DependentCallTest (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelDependentAlignment.ModelDependentAlignment Z C.
Module G := PCUICStructuralGuardTests.
Import L ListNotations.
Set Default Goal Selector "!".
Local Definition prodN := tProd G.g_name G.g_sort G.g_sort G.natT.
Local Definition prodV := tProd G.g_name G.g_sort G.g_sort (G.vecT (tRel 0)).
Local Definition component r ty :=
  {| dname := G.g_name; dtype := ty; rarg := r; dbody := G.zero; dsort := G.g_sort |}.
Local Definition block : mfixpoint :=
  [component 2 (prodN (prodV (prodN (G.vecT (tRel 2)))));
   component 3 (prodN (prodV (prodN (prodN (G.vecT (tRel 3))))))].
Local Definition decl r : B.def Ast.term :=
  {| B.dname := G.g_name; B.dtype := Ast.tRel 0; B.rarg := r; B.dbody := Ast.tRel 0 |}.
Local Definition definitions := [decl 2;decl 3].
Local Definition mkA A B i := mk_app_annot G.g_name G.g_sort G.g_sort A B (tRel i).
Local Definition args :=
  [mkA G.natT (prodV (prodN (prodN (G.vecT (tRel 3))))) 3;
   mkA (G.vecT (tRel 3)) (prodN (prodN (G.vecT (tRel 6)))) 2;
   mkA G.natT (prodN (G.vecT (tRel 5))) 3;
   mkA G.natT (G.vecT (tRel 4)) 0].
Local Definition ctx := [Subterm [] [0]; Subterm [0] []; Unknown; Unknown].
Local Definition call_context := [vass G.g_name G.g_sort G.natT; vass G.g_name G.g_sort G.natT;
  vass G.g_name G.g_sort (G.vecT (tRel 0)); vass G.g_name G.g_sort G.natT].
Local Definition call_labels : labels := fun i ts t strict =>
  i = 0 /\ ts = [] /\ t = tRel 0 /\ strict = true.
Local Definition actuals := map Ast.tRel [3;2;3;0].
Local Definition ar k := if Nat.eqb k 0 then 3 else 4.
Example scan_spine ds :
  DirectList.scan 0 ds (arities definitions) true ctx []
    (Ast.tApp (Ast.tRel 4) actuals) = true /\
  DirectList.scan 0 ds (arities definitions) true ctx []
    (Ast.tApp (Ast.tRel 4) (map Ast.tRel [3;2;3;1])) = false.
Proof. split; reflexivity. Qed.

Example inferred_call {cf : checker_flags} {gc : GuardChecker} Σ g v ds (ann : nest_ann 1) :
  checked Σ g block v ds definitions G.nat_kn G.nat_block G.g_inst 1 ann
    (fun _ => true) ar (fun _ => 0) (fun _ => []) true call_labels ctx call_context
      (Ast.tApp (Ast.tRel 4) actuals) (mkApps (tRel 4) (insert_args block 4 args))
      (G.vecT (tRel 3)).
Proof.
  refine (check_call Σ g block v ds definitions G.nat_kn G.nat_block G.g_inst 1 ann
    (fun _ => true) ar (fun _ => 0) (fun _ => []) true call_labels ctx call_context actuals 1
    (decl 3) args call_context (G.vecT (tRel 3)) eq_refl _ eq_refl eq_refl _ _ _).
  - cbn. lia.
  - intros _. repeat constructor.
  - constructor; [exact (arg_var Σ block call_context 3 (vass G.g_name G.g_sort G.natT) eq_refl eq_refl)|].
    constructor; [exact (arg_var Σ block call_context 2 (vass G.g_name G.g_sort (G.vecT (tRel 0))) eq_refl eq_refl)|].
    constructor; [exact (arg_var Σ block call_context 3 (vass G.g_name G.g_sort G.natT) eq_refl eq_refl)|].
    constructor; [exact (arg_var Σ block call_context 0 (vass G.g_name G.g_sort G.natT) eq_refl eq_refl)|constructor].
  - exists []. repeat split.
Qed.
End DependentCallTest.
