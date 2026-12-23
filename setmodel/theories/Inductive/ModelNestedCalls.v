(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import List Bool Arith.PeanoNat Lia.
From MetaRocq.Common Require Import config.
From MetaRocq.Utils Require Import MRList.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateGuardSpecification.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateNestedStructuralGuard
  TemplateDirectListGuard TemplateLeanGuard TemplateStructuralGuard TemplateListGuardSoundness PCUICFixShape.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelFixOk ModelFixNested ModelNestedList.

(** * The recursive argument selected by the executable guard

    An environment justifies marks using the induction hypotheses of
    [nested_branch_obligation]. When the major is a container, the
    hypothesis covers its support, rather than the container itself.
    [tracked] is intentionally vacuous for the unmarked callback arguments.
    The [call_ok] test must pick a marked argument before a read is possible. *)
Module ModelNestedCallsF (Import Z : IZFU) (Import M : FixOkT Z).
Include ModelNestedListF Z M.
Import L ListNotations.
Set Default Goal Selector "!".

Section Marks.
Context (P : AC.fam) (n : nat).

Definition marked (slot : guard_slot) :=
  match slot with
  | FunctionalField _ strict => existsb (Nat.eqb 0) strict
  | _ => descends 0 slot
  end.

Definition tracked slot (no : nest_occ n) E y : SProp :=
  marked slot = true -> field_ih n P no E y.

(** A projection or case binder can introduce a new strict mark from
    the current major, or propagate one from a smaller constructor.
    A field in either case needs the corresponding constructor IH. *)
Lemma constructor_field (nest : nest_ann n) j k q no E src ty :
  nest j k q = Some no ->
  (descends 0 (strict_slot src) = true -> nest_ih nest j k P E) ->
  tracked (field_slot src ty) no E (E q).
Proof.
  intros hn branch h.
  refine (branch _ q no hn).
  destruct src; cbn in h; try discriminate.
  destruct (field_arity ty); exact h.
Qed.

Lemma force_mark D hD no E X f d slot :
  f ∈ na_F (arrow_occ n D hD no) E X -> d ∈ D ->
  tracked slot (arrow_occ n D hD no) E f ->
  tracked (applied_slot slot 1) no E (app f d).
Proof.
  intros hf hd ih hit.
  refine (force_ih n D hD P no E X f d hf hd (ih _)).
  destruct slot as [| |arity strict|]; try discriminate.
  unfold applied_slot in hit. destruct (Nat.eqb 1 arity); [exact hit|discriminate].
Qed.

(** The mark on the head can only come from the observed list. The local
    case split at the root and an inherited strict mark are distinguished
    by [list_fold_head_origin]. *)
Lemma head_mark ds ctx f xs :
  marked (list_fold_head ds ctx f xs) = true ->
  descends 0 (strict_slot (observe ds ctx xs)) = true.
Proof.
  destruct (ListGuard.list_head_cases ds ctx f xs) as [-> | (r & s & eq)].
  - discriminate.
  - rewrite eq. destruct (list_fold_head_origin _ _ _ _ _ _ eq)
      as (parents & children & obs & -> & ->).
    now rewrite obs.
Qed.

Lemma track_hole slot idx E i a x :
  idx E ≡ AC.fcode i a -> (marked slot = true -> P i a x) ->
  tracked slot (hole_occ n idx) E x.
Proof.
  intros ei h mark p _ j b ej.
  destruct (AC.fcode_inj i a j b
    (trans (sym ei) (trans (sym (AC.pfst_pair (idx E) x)) ej))) as [e1 e2].
  refine (transpS (P j b) (sym (AC.psnd_pair _ _)) _).
  exact (transp2S (fun i a => P i a x) e1 e2 (h mark)).
Qed.

Lemma callback_mark ds ctx f xs (Θ : (ZFSet -> ZFSet) -> (ZFSet -> ZFSet) -> ZFSet -> ZFSet)
    AX AY hAX hAY BX BY gX gY hmaps hacc ind idx value code
    (ix : (nat -> ZFSet) -> ZFSet) inner small E X fn A Q base step v h t :
  cons_reading BX BY gX gY ind idx value code ->
  AC.TSp n X -> value v ∈ na_F (compose_occ n
    (container_occ n Θ AX AY hAX hAY BX BY gX gY hmaps hacc ix) inner small) E X ->
  ix E ≡ idx ->
  ListGuard.reaches ind fn A Q base step v h t ->
  (descends 0 (strict_slot (observe ds ctx xs)) = true ->
    field_ih n P (compose_occ n (container_occ n Θ AX AY hAX hAY BX BY gX gY hmaps hacc ix)
      inner small) E (value v)) ->
  tracked (list_fold_head ds ctx f xs) inner E (AC.psnd (code h)).
Proof.
  intros read hx hy ei trace hlist mark.
  exact (sndS (callback_ih n Θ AX AY hAX hAY BX BY gX gY hmaps hacc ind idx value code
    read ix inner small E X P fn A Q base step v h t hx hy ei trace
    (hlist (head_mark ds ctx f xs mark)))).
Qed.

(** Local helper parameters and let-bound values may be forwarded only
    with their existing mark. In particular [Unknown] cannot become
    a strict subterm by forwarding. *)
Lemma forward_mark slot no E y :
  tracked slot no E y -> tracked (value slot) no E y.
Proof. destruct slot; intros h; exact h. Qed.

(** The checker keeps block arities in reverse order. Relate its
    de Bruijn offset to the function number used by [fvals]. *)
Definition arities (defs : B.mfixpoint Ast.term) := List.rev (map B.rarg defs).
Definition reference (ctx : list guard_slot) (defs : B.mfixpoint Ast.term) k :=
  length ctx + (length defs - S k).

Lemma reference_occurs ctx defs k d actuals :
  nth_error defs k = Some d ->
  Ast.noccur_between (length ctx) (length (arities defs))
    (Ast.tApp (Ast.tRel (reference ctx defs k)) actuals) = false.
Proof.
  intros hd. assert (bound : k < length defs) by (apply nth_error_Some; congruence).
  cbn [Ast.noccur_between]. unfold reference, arities. rewrite List.length_rev, length_map.
  apply andb_false_iff. left. apply orb_false_iff.
  split; [apply Nat.ltb_ge|apply Nat.leb_gt]; lia.
Qed.

Lemma selected_mark outer ds defs ctx k d actuals heads :
  nth_error defs k = Some d ->
  DirectList.scan outer ds (arities defs) heads ctx []
    (Ast.tApp (Ast.tRel (reference ctx defs k)) actuals) = true ->
  exists selected, nth_error actuals d.(B.rarg) = Some selected /\
    marked (observe ds ctx selected) = true.
Proof.
  intros hd check.
  assert (bound : k < length defs) by (apply nth_error_Some; congruence).
  cbn [DirectList.scan DirectList.ordinary_head DirectList.computed_method] in check. unfold DirectList.independent_application in check.
  rewrite (reference_occurs ctx defs k d actuals hd) in check. cbn [andb] in check.
  apply andb_true_iff in check as [check _].
  unfold DirectList.call_ok, reference, arities in check.
  assert (skip : (length ctx + (length defs - S k) <? length ctx) = false).
  { apply Nat.ltb_ge. lia. }
  rewrite skip, Nat.add_sub_swap in check by lia.
  rewrite Nat.sub_diag, Nat.add_0_l in check.
  pose proof (nth_error_rev (map B.rarg defs) k ltac:(now rewrite length_map)) as offset.
  rewrite length_map, nth_error_map, hd in offset. rewrite <- offset in check.
  cbn [option_map] in check.
  destruct (nth_error actuals (B.rarg d)) as [x|] eqn:hx; [|discriminate].
  exists x. split; [reflexivity|]. apply andb_true_iff in check as [_ strict].
  destruct (observe ds ctx x); try discriminate; exact strict.
Qed.

(** An actual recursive application. The argument tuple and the result
    type are those of the selected function, not the caller. *)
Theorem checked_call g v γ mfix m family params major D
    outer ds defs ctx heads actuals idx E i a x k d l Δ U :
  nth_error defs k = Some d ->
  DirectList.scan outer ds (arities defs) heads ctx []
    (Ast.tApp (Ast.tRel (reference ctx defs k)) actuals) = true ->
  (forall selected, nth_error actuals d.(B.rarg) = Some selected ->
    tracked (observe ds ctx selected) (hole_occ n idx) E x) ->
  idx E ≡ AC.fcode i a ->
  (forall j b y, P j b y -> can_call g v γ mfix m family params major D j b y) ->
  FixShape.strip_prods (m k) (fdty mfix k) = Some (Δ,U) -> length l = m k ->
  fnodes g v γ mfix m (k, tup l) ->
  AC.fcode (family (k, tup l)) (params (k, tup l)) ≡ AC.fcode i a ->
  major (k, tup l) ≡ x ->
  branch_ih D (fconcl g v γ mfix m)
    (fun rec => apps (nth k (fvals g v γ mfix m rec) ∅) l)
    (fconcl g v γ mfix m (k, tup l)).
Proof.
  intros hd check typed ei read.
  destruct (selected_mark _ _ _ _ _ _ _ _ hd check) as [selected [arg hit]].
  exact (call_apps _ _ _ _ _ _ _ _ D i a x k l Δ U
    (read i a x (hole_ih n P idx E x i a (typed selected arg hit) ei))).
Qed.
(** Combine the Template decision with the PCUIC interpretation under
    the corresponding local binders. [Q] describes the possible argument
    tuples, including arguments computed by other recursive calls. *)
Theorem checked_interp g v γ mfix m family params major D
    outer ds defs ctx heads actuals k d Δ U
    (ρ : (fnode -> ZFSet) -> nat -> ZFSet) args Q C :
  nth_error defs k = Some d -> length defs = length mfix ->
  DirectList.scan outer ds (arities defs) heads ctx []
    (Ast.tApp (Ast.tRel (reference ctx defs k)) actuals) = true ->
  (forall rec j, ρ rec (length ctx + j) ≡
    ctx_env (length mfix) (List.rev (fvals g v γ mfix m rec)) γ j) ->
  Forall (fun a => Sort.is_propositional a.(aa_scod) = false) args ->
  arguments D (fconcl g v γ mfix m)
    (map (fun a rec => interp g v (ρ rec) a.(aa_arg)) args) Q ->
  (forall j b y, P j b y -> can_call g v γ mfix m family params major D j b y) ->
  FixShape.strip_prods (m k) (fdty mfix k) = Some (Δ,U) ->
  (forall l, Q l -> length l = m k) ->
  (forall l, Q l -> fnodes g v γ mfix m (k,tup l)) ->
  (forall l, Q l -> fconcl g v γ mfix m (k,tup l) ≡ C) ->
  (forall l, Q l -> forall selected, nth_error actuals d.(B.rarg) = Some selected ->
    let t := (k,tup l) in tracked (observe ds ctx selected)
      (hole_occ n (fun _ => AC.fcode (family t) (params t))) junk (major t)) ->
  branch_ih D (fconcl g v γ mfix m) (fun rec => interp g v (ρ rec)
    (mkApps (tRel (reference ctx defs k)) args)) C.
Proof.
  intros hd len check env relevant tuples calls shape size typed result marks.
  assert (bound : k < length mfix) by (rewrite <- len; apply nth_error_Some; congruence).
  unfold reference. rewrite len.
  refine (call_interp g v γ mfix m D k (length ctx) ρ args Q C bound env relevant tuples _).
  intros l hl. set (t := (k, tup l)).
  exact (transpS (branch_ih _ _ _) (result l hl)
    (checked_call g v γ mfix m family params major D outer ds defs ctx heads actuals
      (fun _ => AC.fcode (family t) (params t)) junk (family t) (params t) (major t)
      k d l Δ U hd check (marks l hl) (eqS_refl _) calls shape (size l hl)
      (typed l hl) (eqS_refl _) (eqS_refl _))).
Qed.
End Marks.

(** Extract scans of the body and its case arms from the executable
    decision. The first [rarg] binders carry no information. *)
Fixpoint peel (n : nat) (t : Ast.term) : option Ast.term :=
  match n, t with
  | 0, _ => Some t
  | S k, Ast.tLambda _ _ b => peel k b
  | _, _ => None
  end.

Lemma scan_peel outer ds ars ctx marks t body :
  peel (length marks) t = Some body ->
  DirectList.scan outer ds ars true ctx marks t = true ->
  DirectList.scan outer ds ars true (List.rev marks ++ ctx) [] body = true.
Proof.
  revert t ctx. induction marks as [|s marks ih]; intros t ctx hp check.
  - now injection hp as <-.
  - destruct t; try discriminate. apply andb_true_iff in check as [_ check].
    simpl List.rev. rewrite <- app_assoc. exact (ih _ _ hp check).
Qed.

Definition inputs (d : B.def Ast.term) := List.rev (major_arguments 0 d Unknown).

Lemma scan_member outer ds defs k d body :
  DirectList.guard outer ds defs = true -> nth_error defs k = Some d ->
  peel (S d.(B.rarg)) d.(B.dbody) = Some body ->
  DirectList.scan outer ds (arities defs) true (inputs d) [] body = true.
Proof.
  intros check hd hp. unfold DirectList.guard in check.
  apply andb_true_iff in check as [_ all].
  pose proof (proj1 (forallb_forall _ _) all d (nth_error_In _ _ hd)) as h.
  apply andb_true_iff in h as [_ scan]. unfold DirectList.check_body in scan.
  refine (eq_ind _ (fun ctx => DirectList.scan outer ds (arities defs) true ctx [] body = true)
    (scan_peel _ _ _ _ _ _ _ _ scan) _ (app_nil_r _)).
  unfold major_arguments. rewrite length_app, repeat_length. now rewrite Nat.add_1_r.
Qed.

Lemma scan_arm outer ds ars ctx ci p c brs k br :
  DirectList.scan outer ds ars true ctx [] (Ast.tCase ci p c brs) = true ->
  nth_error brs k = Some br ->
  let locals := branch_slots ds ci.(BasicAst.ci_ind) k br (observe ds ctx c) ++ ctx in
  DirectList.actual outer (length locals) (length ars)
    (DirectList.scan outer ds ars true locals []) br.(Ast.bbody) = true.
Proof.
  cbn [DirectList.scan DirectList.ordinary_head DirectList.computed_method]. intros h lookup. apply andb_true_iff in h as [_ h].
  revert h. replace k with (0 + k) by reflexivity. generalize 0 as start.
  induction brs as [|b rest ih] in k, lookup |- *; intros start h; destruct k; try discriminate.
  - injection lookup as ->. rewrite Nat.add_0_r. now apply andb_true_iff in h as [h _].
  - rewrite Nat.add_succ_r. apply (ih k lookup (S start)).
    now apply andb_true_iff in h as [_ h].
Qed.



(** In a typed alignment the Template side carries the source locations
    and the PCUIC side carries the computations at those locations. The
    rules below require no scan successes. In particular the call rule
    only asks for the implication [tracked], which is vacuous for an
    unmarked argument. The scan supplies the missing strictness proof. *)
Section Alignment.
Context (outer : nat) (ds : template_staged_declarations) (defs : B.mfixpoint Ast.term)
  (g : genv) (kn : Kernames.kername) (md : mutual_inductive_body)
  (u : Instance.t) (v : valuation) (n : nat) (nest : nest_ann n)
  (γ : nat -> ZFSet) (mfix : mfixpoint) (m : nat -> nat)
  (family : fnode -> nat) (params : fnode -> list ZFSet) (major : fnode -> ZFSet).
Let w := subst_instance_valuation u v.
Let T := fconcl g v γ mfix m.
Local Abbreviation rhs := ((fnode -> ZFSet) -> ZFSet).

Section Branch.
Context (data : bool) (P : AC.fam) (D : fnode -> SProp).
Let permission := if data then can_call g v γ mfix m family params major D
                  else inhabited g v γ mfix m family params major.

Inductive aligned : list guard_slot -> list guard_slot -> Ast.term -> rhs -> ZFSet -> SProp :=
| al_value ctx pending src z C :
    z ∈ C -> aligned ctx pending src (fun _ => z) C
| al_eq ctx pending src F G C :
    aligned ctx pending src F C -> (forall rec, F rec ≡ G rec) ->
    aligned ctx pending src G C
| al_map ctx src F A (f : ZFSet -> ZFSet) C :
    aligned ctx [] src F A -> (∀ x ∈ A, f x ∈ C) ->
    aligned ctx [] src (fun rec => f (F rec)) C
| al_local ctx j args F C :
    j < length ctx -> branch_ih D T F C ->
    aligned ctx [] (Ast.tApp (Ast.tRel j) args) F C
(** When the semantic equation for a callback is already expressed
    using an uncurried call, the same scan must authorize the read. *)
| al_read ctx actuals k d e :
    data = true -> nth_error defs k = Some d -> fnodes g v γ mfix m (k,e) ->
    (forall selected, nth_error actuals d.(B.rarg) = Some selected ->
      let t := (k,e) in tracked P n (observe ds ctx selected)
        (hole_occ n (fun _ => AC.fcode (family t) (params t))) junk (major t)) ->
    aligned ctx [] (Ast.tApp (Ast.tRel (reference ctx defs k)) actuals)
      (read_call g v γ mfix m k e) (T (k,e))
| al_proof ctx actuals k d e :
    data = false -> nth_error defs k = Some d ->
    proof_domain g v γ mfix m k e ->
    (forall selected, nth_error actuals d.(B.rarg) = Some selected ->
      let t := (k,e) in tracked P n (observe ds ctx selected)
        (hole_occ n (fun _ => AC.fcode (family t) (params t))) junk (major t)) ->
    aligned ctx [] (Ast.tApp (Ast.tRel (reference ctx defs k)) actuals)
      (fun _ => ∅) (T (k,e))
| al_call ctx actuals k d Δ U (ρ : (fnode -> ZFSet) -> nat -> ZFSet) args Q C :
    data = true -> nth_error defs k = Some d ->
    (forall rec j, ρ rec (length ctx + j) ≡
      ctx_env (length mfix) (List.rev (fvals g v γ mfix m rec)) γ j) ->
    Forall (fun a => Sort.is_propositional a.(aa_scod) = false) args ->
    arguments D T (map (fun a rec => interp g v (ρ rec) a.(aa_arg)) args) Q ->
    FixShape.strip_prods (m k) (fdty mfix k) = Some (Δ,U) ->
    (forall l, Q l -> length l = m k) ->
    (forall l, Q l -> fnodes g v γ mfix m (k,tup l)) ->
    (forall l, Q l -> T (k,tup l) ≡ C) ->
    (forall l, Q l -> forall selected, nth_error actuals d.(B.rarg) = Some selected ->
      let t := (k,tup l) in tracked P n (observe ds ctx selected)
        (hole_occ n (fun _ => AC.fcode (family t) (params t))) junk (major t)) ->
    aligned ctx [] (Ast.tApp (Ast.tRel (reference ctx defs k)) actuals)
      (fun rec => interp g v (ρ rec) (mkApps (tRel (reference ctx defs k)) args)) C
(** Proof cases use the branch selected by a fitting constructor.
    They never compare proof objects to recover a constructor tag. *)
| al_proof_case ctx ci0 p0 c0 brs0 j a x (src : nat -> Ast.branch Ast.term) C :
    data = false -> inspect g kn md u v n nest P j a x ->
    (forall id k cd, nth_error md.(ind_bodies) j = Some id ->
      nth_error id.(ind_ctors) k = Some cd -> nth_error brs0 k = Some (src k)) ->
    (forall id k cd pv iv bs, nth_error md.(ind_bodies) j = Some id ->
      nth_error id.(ind_ctors) k = Some cd ->
      length pv = md.(ind_npars) -> tsat g w (ptel md) junk pv ->
      ctor_fits g w md id pv iv k bs ->
      a ≡ pv ++ iv -> x ≡ ctor_val id k bs ->
      rec_ih_nested g kn u v w nest j k P cd (tenv g w (ctel cd) (penv g w md pv) bs) ->
      aligned (branch_slots ds ci0.(BasicAst.ci_ind) k (src k) (observe ds ctx c0) ++ ctx)
        [] (src k).(Ast.bbody) (fun _ => ∅) C) ->
    aligned ctx [] (Ast.tCase ci0 p0 c0 brs0) (fun _ => ∅) C
| al_case ctx ci0 p0 c0 brs0 j a x ρ ci (p : predicate term) c brs
    (src : nat -> Ast.branch Ast.term) (dst : nat -> branch term) C :
    inspect g kn md u v n nest P j a x ->
    Sort.is_propositional p.(psort) = false ->
    (forall rec, interp g v (ρ rec) c ≡ x) ->
    (forall id k cd, nth_error md.(ind_bodies) j = Some id ->
      nth_error id.(ind_ctors) k = Some cd ->
      (Sort.is_propositional id.(ind_sort) = true -> k = 0) /\
      nth_error brs0 k = Some (src k) /\ nth_error brs k = Some (dst k)) ->
    (forall id k cd pv iv bs, nth_error md.(ind_bodies) j = Some id ->
      nth_error id.(ind_ctors) k = Some cd ->
      length pv = md.(ind_npars) -> tsat g w (ptel md) junk pv ->
      ctor_fits g w md id pv iv k bs ->
      a ≡ pv ++ iv -> x ≡ ctor_val id k bs ->
      rec_ih_nested g kn u v w nest j k P cd (tenv g w (ctel cd) (penv g w md pv) bs) ->
      aligned (branch_slots ds ci0.(BasicAst.ci_ind) k (src k) (observe ds ctx c0) ++ ctx)
        [] (src k).(Ast.bbody)
        (fun rec => interp g v (case_scope g v ρ ci p k (dst k) x rec) (dst k).(bbody)) C) ->
    aligned ctx [] (Ast.tCase ci0 p0 c0 brs0)
      (fun rec => interp g v (ρ rec) (tCase ci p c brs)) C
| al_apply ctx f args F C :
    (match f with Ast.tLambda _ _ _ | Ast.tFix _ _ => true | _ => false end) = true ->
    aligned ctx (map (match f with
                      | Ast.tLambda _ _ _ => DirectList.lambda_mark ds ctx
                      | _ => observe ds ctx
                      end) args) f F C ->
    aligned ctx [] (Ast.tApp f args) F C
| al_beta ctx s pending na ty b F C :
    aligned (s :: ctx) pending b F C ->
    aligned ctx (s :: pending) (Ast.tLambda na ty b) F C
| al_lambda ctx na ty b A B (F : ZFSet -> rhs) :
    (∀ x ∈ A, aligned (Unknown :: ctx) [] b (F x) (B x)) ->
    aligned ctx [] (Ast.tLambda na ty b)
      (fun rec => lam A (fun x => F x rec)) (InformativeProducts.setPi A B)
(** A lambda argument may now contribute recursive calls even when the
    binder has no descent mark. Sequence it before checking the body. *)
| al_lambda_arg ctx na ty b args i a F A (K : ZFSet -> rhs) C :
    nth_error args i = Some a -> aligned ctx [] a F A ->
    (∀ x ∈ A, aligned ctx [] (Ast.tApp (Ast.tLambda na ty b) args) (K x) C) ->
    aligned ctx [] (Ast.tApp (Ast.tLambda na ty b) args) (fun rec => K (F rec) rec) C
(** A computed head is independent of the block. The actuals still
    contribute reads of the recursive oracle, as for variable heads. *)
| al_method_arg ctx f args i a F A (K : ZFSet -> rhs) C :
    DirectList.computed_method f = true ->
    nth_error args i = Some a -> aligned ctx [] a F A ->
    (∀ x ∈ A, aligned ctx [] (Ast.tApp f args) (K x) C) ->
    aligned ctx [] (Ast.tApp f args) (fun rec => K (F rec) rec) C
| al_arg ctx j args i a F A (K : ZFSet -> rhs) C :
    DirectList.replay_head #|ctx| #|arities defs| j args = true -> nth_error args i = Some a -> aligned ctx [] a F A ->
    (∀ x ∈ A, aligned ctx [] (Ast.tApp j args) (K x) C) ->
    aligned ctx [] (Ast.tApp j args) (fun rec => K (F rec) rec) C
(** A local singleton fix has its own major. For the inner induction
    one can vary the arguments preceding it, encoded here by [e]. Only
    the inherited scan is used to authorize reads of the outer oracle. *)
| al_helper ctx s pending d key decl ui level (ann : nest_ann level) j a x e
    (valid : nat -> list ZFSet -> ZFSet -> ZFSet -> SProp)
    (F : nat -> list ZFSet -> ZFSet -> ZFSet -> rhs) C :
    (forall R, rec_step_nested g key decl ui v ann R ->
      forall i b y, y ∈ g.(g_ind) {| inductive_mind := key; inductive_ind := i |} ui v b ->
        R i b y) ->
    x ∈ g.(g_ind) {| inductive_mind := key; inductive_ind := j |} ui v a ->
    valid j a x e ->
    (let solved := fun i b y => forall r, valid i b y r -> branch_ih D T (F i b y r) (C i b y r) in
     forall i b y r, valid i b y r ->
       inspect g key decl ui v level ann (available g key decl ui v level ann solved) i b y ->
       aligned (Unknown :: ctx)
         (repeat Unknown d.(B.rarg) ++ [nth d.(B.rarg) (s :: pending) Unknown])
         d.(B.dbody) (F i b y r) (C i b y r)) ->
    aligned ctx (s :: pending) (Ast.tFix [d] 0) (F j a x e) (C j a x e)
| al_fold ctx name inst A Q base cb xs
    (Θ : (ZFSet -> ZFSet) -> (ZFSet -> ZFSet) -> ZFSet -> ZFSet)
    AX AY hAX hAY BX BY gX gY hmaps hacc ix inner small E X y
    (F : ZFSet -> ZFSet -> rhs) C :
    Ast.noccur_between (length ctx) (length (arities defs)) cb = false ->
    Ast.closedn (length ctx) cb = false ->
    AC.TSp n X ->
    y ∈ na_F (compose_occ n (container_occ n Θ AX AY hAX hAY BX BY gX gY hmaps hacc ix)
      inner small) E X ->
    (descends 0 (strict_slot (observe ds ctx xs)) = true ->
      field_ih n P (compose_occ n (container_occ n Θ AX AY hAX hAY BX BY gX gY hmaps hacc ix)
        inner small) E y) ->
    (let Y := fun _ : ZFSet => na_F inner E X in
      forall i z, z ∈ Θ Y (AC.Nest n Θ Y) i ->
      (forall a, a ∈ BX i z -> let h := AC.psnd (gX i z a) in
        h ∈ na_F inner E X ∧ field_ih n P inner E h) ->
      (forall b, b ∈ BY i z ->
        let r := AC.pfst (gY i z b) in let t := AC.psnd (gY i z b) in
        branch_ih D T (F r t) (C r t)) ->
      aligned ctx [list_fold_head ds ctx (Ast.tConst name inst) xs; Unknown; Unknown]
        cb (F i z) (C i z)) ->
    aligned ctx [] (Ast.tApp (Ast.tConst name inst) [A;Q;base;cb;xs]) (F (ix E) y) (C (ix E) y).

(** A whole application may pass without scanning its subterms. In
    that case absence of the enclosing recursive binders propagates to
    each subterm used by the alignment derivation. *)
Local Definition checked_or_free ctx pending t :=
  DirectList.scan outer ds (arities defs) true ctx pending t = true \/
  Ast.noccur_between (length ctx) (length (arities defs)) t = true.

(** Dependent helpers receive only paths rooted in local variables. *)
Local Lemma accessible_free k count t :
  DirectList.accessible ds k t = true -> Ast.noccur_between k count t = true.
Proof.
  unfold DirectList.accessible. induction t; cbn [DirectList.access]; try discriminate;
    intros [cl path]%andb_true_iff; try discriminate.
  - cbn [Ast.noccur_between Ast.closedn] in *. now rewrite cl.
  - destruct t; try discriminate.
    match type of cl with context [Ast.tApp _ ?args] => destruct args as [|x xs] end; try discriminate.
    destruct x; try discriminate. destruct xs; try discriminate.
    cbn [Ast.closedn forallb] in cl. apply andb_true_iff in cl as [hcl hv].
    cbn [Ast.noccur_between forallb]. apply andb_true_iff in hv as [hv _].
    apply andb_true_iff in path as [_ path]. rewrite hv.
    apply andb_true_iff. split; [apply IHt; now apply andb_true_iff|reflexivity].
  - apply IHt. now apply andb_true_iff.
Qed.

(** The three application rules all inspect the actuals unless the
    entire application is independent of the recursive block. *)
Local Lemma checked_actual ctx f args i a :
  DirectList.replay_head #|ctx| #|arities defs| f args = true ->
  nth_error args i = Some a ->
  checked_or_free ctx [] (Ast.tApp f args) -> checked_or_free ctx [] a.
Proof.
  intros kind ha [scan|free].
  - assert (inputs : forallb (DirectList.actual outer #|ctx| #|arities defs|
        (DirectList.scan outer ds (arities defs) true ctx [])) args = true ->
        checked_or_free ctx [] a).
    { intro all. pose proof (proj1 (forallb_forall _ _) all a (nth_error_In _ _ ha)) as h.
      apply orb_true_iff in h as [h|h]; [now left|right].
      now apply andb_true_iff in h as [h _]. }
    cbn [DirectList.scan] in scan.
    destruct (DirectList.independent_application _ _ _ _) eqn:free.
    + right. apply andb_true_iff in free as [free _]. apply andb_true_iff in free as [_ all].
      exact (proj1 (forallb_forall _ _) all a (nth_error_In _ _ ha)).
    + destruct (DirectList.ordinary_head _ _ _ _) eqn:ordinary.
      { apply andb_true_iff in scan as [_ checks]. now apply inputs. }
      destruct f; cbn [DirectList.replay_head DirectList.method_head] in kind;
        try congruence.
      * apply andb_true_iff in scan as [_ checks]. now apply inputs.
      * apply andb_true_iff in scan as [checks _]. now apply inputs.
      * destruct (DirectList.independent_application _ _ _ (Ast.tFix _ _)); [now apply inputs|].
        apply andb_true_iff in scan as [paths _]. right. apply accessible_free.
        exact (proj1 (forallb_forall _ _) paths a (nth_error_In _ _ ha)).
  - right. apply andb_true_iff in free as [_ all].
    exact (proj1 (forallb_forall _ _) all a (nth_error_In _ _ ha)).
Qed.

Local Lemma checked_call_scan ctx actuals k d :
  nth_error defs k = Some d ->
  checked_or_free ctx [] (Ast.tApp (Ast.tRel (reference ctx defs k)) actuals) ->
  DirectList.scan outer ds (arities defs) true ctx []
    (Ast.tApp (Ast.tRel (reference ctx defs k)) actuals) = true.
Proof.
  intros hd [h|h]; [exact h|]. rewrite (reference_occurs ctx _ _ _ _ hd) in h. discriminate.
Qed.

Local Lemma checked_arm ctx ci p c brs k br :
  checked_or_free ctx [] (Ast.tCase ci p c brs) ->
  nth_error brs k = Some br ->
  checked_or_free (branch_slots ds ci.(BasicAst.ci_ind) k br (observe ds ctx c) ++ ctx)
    [] br.(Ast.bbody).
Proof.
  intros [h|h] member.
  { pose proof (scan_arm _ _ _ _ _ _ _ _ _ _ h member) as ok.
    apply orb_true_iff in ok as [ok|ok]; [now left|right].
    now apply andb_true_iff in ok as [ok _]. }
  right.
  apply andb_true_iff in h as [_ arms].
  apply forallb_forall with (x := br) in arms; [|exact (nth_error_In _ _ member)].
  rewrite length_app. unfold branch_slots.
  match goal with |- context [match ?fields with Some _ => _ | None => _ end] =>
    destruct fields as [ctor|] end; [destruct (Nat.eqb _ _) eqn:size|];
    try rewrite repeat_length; try exact arms.
  rewrite List.length_map. apply Nat.eqb_eq in size.
  exact (eq_ind_r (fun n => Ast.noccur_between (n + length ctx) (length (arities defs))
    br.(Ast.bbody) = true) arms size).
Qed.

Local Lemma aligned_checked
    (len : length defs = length mfix)
    (calls : forall j b y, P j b y -> permission j b y)
    ctx pending t F C :
  aligned ctx pending t F C ->
  checked_or_free ctx pending t ->
  branch_ih D T F C.
Proof.
  intro cert. induction cert as
    [ctx pending src z C val
    |ctx pending src F G C _ ih e
    |ctx src F A f C _ ih map_ok
    |ctx j args F C local known
    |ctx actuals k d e relevant hd domain marks
    |ctx actuals k d e proof hd domain marks
    |ctx actuals k d Δ U ρ args Q C data_case hd env rel tuples shape size typed result marks
    |ctx ci0 p0 c0 brs0 j a x src C proof view arms _ ih
    |ctx ci0 p0 c0 brs0 j a x ρ ci p c brs src dst C view rel eq arms _ ih
    |ctx f args F C kind _ ih
    |ctx s pending na ty b F C _ ih
    |ctx na ty b A B F _ ih
    |ctx na ty b args i a F A K C ha _ ih _ cont
    |ctx f args i a F A K C method ha _ ih _ cont
    |ctx j args i a F A K C kind ha _ ih _ cont
    |ctx s pending d key decl ui level ann j a x e valid F C ind mem dom _ ih
    |ctx name inst A Q base cb xs Θ AX AY hAX hAY BX BY gX gY hmaps hacc ix inner
      small E X y F C rec_cb open_cb hX hy hlist _ ih]; intro scan.
  - exact (branch_pure D T _ _ val).
  - exact (branch_eq D T _ _ _ (ih scan) e).
  - exact (branch_bind D T F A (fun x _ => f x) C (ih scan)
      (fun x hx => branch_pure D T _ _ (map_ok x hx))).
  - exact known.
  - apply (checked_call_scan _ _ _ _ hd) in scan. unfold permission in calls. rewrite relevant in calls.
    destruct (selected_mark _ _ _ _ _ _ _ _ hd scan) as [selected [arg hit]].
    pose proof (hole_ih n P _ junk _ (family (k,e)) (params (k,e))
      (marks selected arg hit) (eqS_refl _)) as smaller.
    exact (calls _ _ _ smaller k e domain (eqS_refl _) (eqS_refl _)).
  - apply (checked_call_scan _ _ _ _ hd) in scan. unfold permission in calls. rewrite proof in calls.
    destruct (selected_mark _ _ _ _ _ _ _ _ hd scan) as [selected [arg hit]].
    pose proof (hole_ih n P _ junk _ (family (k,e)) (params (k,e))
      (marks selected arg hit) (eqS_refl _)) as smaller.
    assert (hk : k < length mfix) by (rewrite <- len; apply nth_error_Some; congruence).
    exact (branch_pure D T _ _ (calls _ _ _ smaller k e hk domain (eqS_refl _) (eqS_refl _))).
  - apply (checked_call_scan _ _ _ _ hd) in scan. unfold permission in calls. rewrite data_case in calls.
    exact (checked_interp P n g v γ mfix m family params major D
      outer ds defs ctx true actuals k d Δ U ρ args Q C hd len scan env rel tuples
      calls shape size typed result marks).
  - apply (view _). intros id k cd pv iv bs hi hk hp hv hf ea ex fields.
    exact (ih id k cd pv iv bs hi hk hp hv hf ea ex fields
      (checked_arm _ _ _ _ _ _ _ scan (arms id k cd hi hk))).
  - refine (inspect_case g kn md u v n nest γ mfix m P j a x D ρ ci p c brs C
      view rel eq _).
    intros id k cd pv iv bs hi hk hp hv hf ea ex fields R use.
    destruct (arms id k cd hi hk) as [single [hs ht]].
    exact (use (dst k) single ht (ih id k cd pv iv bs hi hk hp hv hf ea ex fields
      (checked_arm _ _ _ _ _ _ _ scan hs))).
  - apply ih. destruct scan as [scan|free].
    + cbn [DirectList.scan DirectList.ordinary_head DirectList.computed_method] in scan.
      destruct (DirectList.independent_application _ _ _ _) eqn:free.
      * right. apply andb_true_iff in free as [free _]. now apply andb_true_iff in free as [free _].
      * destruct f; try discriminate.
        -- apply andb_true_iff in scan as [_ scan]. apply orb_true_iff in scan as [free_head|checked].
           ++ right. now apply andb_true_iff in free_head as [absent _].
           ++ now left.
        -- cbn [DirectList.ordinary_head DirectList.computed_method] in scan.
      match type of scan with context [if ?test then _ else _] => destruct test eqn:head end.
           ++ right. now apply andb_true_iff in head as [absent _].
           ++ left. now apply andb_true_iff in scan as [_ scan].
    + right. now apply andb_true_iff in free as [free _].
  - apply ih. destruct scan as [scan|free].
    + left. now apply andb_true_iff in scan as [_ scan].
    + right. now apply andb_true_iff in free as [_ free].
  - refine (branch_lambda D T _ _ _ (fun x hx => ih x hx _)).
    destruct scan as [scan|free].
    + left. now apply andb_true_iff in scan as [_ scan].
    + right. now apply andb_true_iff in free as [_ free].
  - refine (branch_bind D T F A K C (ih _) (fun x hx => cont x hx scan)).
    eapply checked_actual; [|exact ha|exact scan]. reflexivity.
  - refine (branch_bind D T F A K C (ih _) (fun x hx => cont x hx scan)).
    eapply checked_actual; [|exact ha|exact scan]. now destruct f; try discriminate.
  - refine (branch_bind D T F A K C (ih _) (fun x hx => cont x hx scan)).
    eapply checked_actual; [|exact ha|exact scan]. assumption.
  - refine (nested_induction g key decl ui v level ann ind
      (fun i b y => forall r, valid i b y r -> branch_ih D T (F i b y r) (C i b y r))
      _ j a x mem e dom).
    intros i b y view r hr. apply (ih i b y r hr view).
    destruct scan as [scan|free].
    + left. now apply andb_true_iff in scan as [_ inherited].
    + right. cbn [Ast.noccur_between forallb B.test_def] in free.
      now apply andb_true_iff in free as [[_ free]%andb_true_iff _].
  - destruct scan as [scan|free].
    2: { cbn [Ast.noccur_between forallb] in free. rewrite rec_cb in free.
         repeat rewrite andb_true_iff in free. intuition discriminate. }
    cbn [DirectList.scan DirectList.ordinary_head DirectList.computed_method] in scan. unfold DirectList.independent_application in scan.
    cbn [Ast.noccur_between forallb] in scan. rewrite rec_cb, open_cb in scan.
    repeat rewrite andb_false_r in scan.
    cbn [andb orb] in scan. apply andb_true_iff in scan as [h body].
    apply andb_true_iff in body as [mark body].
    refine (fold_branch n Θ AX AY hAX hAY BX BY gX gY hmaps hacc ix inner small E X
      P D T y F C hX hy (hlist (head_mark ds ctx (Ast.tConst name inst) xs _)) _).
    + destruct (list_fold_head ds ctx (Ast.tConst name inst) xs); try discriminate; exact mark.
    + intros i z hz hd ht. exact (ih i z hz hd ht (or_introl body)).
Qed.

Lemma aligned_sound
    (len : length defs = length mfix)
    (calls : forall j b y, P j b y -> permission j b y)
    ctx pending t F C :
  aligned ctx pending t F C ->
  DirectList.scan outer ds (arities defs) true ctx pending t = true ->
  branch_ih D T F C.
Proof.
  intros cert scan. exact (aligned_checked len calls _ _ _ _ _ cert (or_introl scan)).
Qed.

End Branch.

(** The remaining typing premise is per source body and independent of
    the guard's decision. [P] is abstract and no oracle values are given. *)
Definition block_alignment (inner : nat -> term) : SProp :=
  forall k e, fnodes g v γ mfix m (k,e) ->
    match nth_error defs k with
    | None => FalseS
    | Some d =>
      match peel (S d.(B.rarg)) d.(B.dbody) with
      | None => FalseS
      | Some src =>
        forall P D, (forall i a x, P i a x -> inspect g kn md u v n nest P i a x) ->
          inspect g kn md u v n nest P (family (k,e)) (params (k,e)) (major (k,e)) ->
          aligned true P D (inputs d) [] src (fstep g v γ mfix m inner (k,e)) (T (k,e))
      end
    end.

Theorem guarded_branches inner :
  length defs = length mfix ->
  DirectList.guard outer ds defs = true ->
  block_alignment inner ->
  nested_branch_obligation g kn md u v n nest γ mfix m family params major inner.
Proof.
  intros len check typing [k e] node P D calls smaller root.
  specialize (typing k e node).
  destruct (nth_error defs k) as [d|] eqn:hd; [|destruct typing].
  destruct (peel (S d.(B.rarg)) d.(B.dbody)) as [t|] eqn:hp; [|destruct typing].
  exact (aligned_sound true P D len calls _ _ _ _ _ (typing P D smaller root)
    (scan_member outer ds defs k d t check hd hp)).
Qed.
(** Proof calls use the marked argument to derive inhabitance at the
    selected tuple. There is no need to evaluate a proof-valued oracle. *)
Definition proof_alignment : SProp :=
  forall k e, k < length mfix -> proof_domain g v γ mfix m k e ->
    match nth_error defs k with
    | None => FalseS
    | Some d =>
      match peel (S d.(B.rarg)) d.(B.dbody) with
      | None => FalseS
      | Some src =>
        forall P, (forall i a x, P i a x -> inspect g kn md u v n nest P i a x) ->
          inspect g kn md u v n nest P (family (k,e)) (params (k,e)) (major (k,e)) ->
          aligned false P (fun _ => FalseS) (inputs d) [] src (fun _ => ∅) (T (k,e))
      end
    end.

Theorem guarded_proofs :
  length defs = length mfix -> DirectList.guard outer ds defs = true ->
  proof_alignment ->
  nested_proof_obligation g kn md u v n nest γ mfix m family params major.
Proof.
  intros len check typing k e hk node P calls smaller root.
  specialize (typing k e hk node).
  destruct (nth_error defs k) as [d|] eqn:hd; [|destruct typing].
  destruct (peel (S d.(B.rarg)) d.(B.dbody)) as [t|] eqn:hp; [|destruct typing].
  pose proof (aligned_sound false P _ len calls _ _ _ _ _ (typing P smaller root)
    (scan_member outer ds defs k d t check hd hp)) as typed.
  refine (fstS (branch_sound _ _ _ _ typed (fun _ => ∅) _)).
  intros c impossible. destruct impossible.
Qed.
End Alignment.

(** Both nonstructural routes of the installed Lean guard use the same
    block decision, on the rule view. The computation on the right is
    still that of the original PCUIC bodies. *)
Lemma lean_nested_scan univs decl retro ds Γ defs :
  @template_recursive_guard lean_template_guard univs decl retro ds false Γ defs = true ->
  template_structural_fix_guard ds (LeanGuard.block defs) = false ->
  DirectList.guard (length Γ) ds (LeanGuard.block defs) = true.
Proof.
  intros ok other. apply andb_true_iff in ok as [ok _].
  cbn [lean_template_guard template_guard list_template_guard] in ok.
  unfold list_guard_route in ok. rewrite other in ok.
  destruct (_ && _) in ok; [|discriminate].
  destruct (DirectList.guard _ _ _) eqn:h in ok; [exact h|discriminate].
Qed.
End ModelNestedCallsF.

Module ModelNestedCalls (Import Z : IZFU).
Include ModelFixOk.ModelFixOk Z.
Include ModelNestedCallsF Z.
End ModelNestedCalls.
