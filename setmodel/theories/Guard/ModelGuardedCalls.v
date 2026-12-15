(* Distributed under the terms of the MIT license. *)
(** From the checked Template call relation to the partial answers of
    [ModelNestedFix]. A semantic node includes all arguments, whereas
    the guard measures only its major. No encoding function on all sets
    or decision procedure for membership in a semantic type is needed. *)
From Stdlib Require Import ssreflect Lia Wellfounded.Inverse_Image.
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICFixObligation PCUICSigmaCalculus.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations TemplateGuardSpecification.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape
  TemplateStructuralGuard TemplateDirectListGuard TemplateDirectListGuardSoundness TemplateThunkSoundness.
From MetaRocq.SetModel Require Import SetLogic SetTheory NestedFixedPoint
  ModelSets ModelInterp ModelFix ModelNestedFix ModelNestedListFix.

Module ModelGuardedCalls (Import Z : IZFU).
Include ModelNestedListFix.ModelNestedListFix Z.
Import L DirectListSoundness.
Set Default Goal Selector "!".

Section Queries.
Context {I J : Set} (render : J -> Ast.term) (D : nested_pred I) (B : I -> ZFSet)
  (rep : I -> J -> SProp)
  (defs : TemplateBasicAst.mfixpoint Ast.term).

Let R (v w : J) := block_call ThunkSoundness.force defs (render v) (render w).
Definition typed_table (r : I -> ZFSet) := forall c, D c -> r c ∈ B c.

(** A computation has two readings. The first executes with partial
    answers. The second may apply interpreted functions (such as a fold)
    that need a total typed callback. Only a query reads an answer. Its
    justification mentions the erased block and an actual path in its
    body, with no hypothesis of semantic decrease. *)
Definition computation := (I -> ZFSet) -> ZFSet.
Section AtMajor.
Context (major : J).

Definition trace (T : ZFSet) (p a : computation) : SProp :=
  forall P : ZFSet -> computation -> computation -> SProp,
  (forall X x, x ∈ X -> P X (fun _ => x) (fun _ => x)) ->
  (forall c v, D c -> rep c v -> R v major ->
     P (B c) (fun r => r c) (fun r => r c)) ->
  (forall X Y f g (k l : ZFSet -> computation), P X f g ->
     (forall x, x ∈ X -> P Y (k x) (l x)) ->
     P Y (fun r => k (f r) r) (fun r => l (g r) r)) ->
  (forall X f g f' g', P X f g ->
     (forall r, f r ≡ f' r) ->
     (forall r, typed_table r -> g r ≡ g' r) -> P X f' g') ->
  P T p a.

Lemma returns T x : x ∈ T -> trace T (fun _ => x) (fun _ => x).
Proof. intros h P ret _ _ _. exact (ret T x h). Qed.

Lemma request c v : D c -> rep c v -> R v major ->
  trace (B c) (fun r => r c) (fun r => r c).
Proof. intros d h call P _ ask _ _. exact (ask c v d h call). Qed.

Lemma sequence X Y f g (k l : ZFSet -> computation) :
  trace X f g ->
  (forall x, x ∈ X -> trace Y (k x) (l x)) ->
  trace Y (fun r => k (f r) r) (fun r => l (g r) r).
Proof.
  intros a b P ret ask bind conv. apply (bind X Y f g k l).
  - exact (a P ret ask bind conv).
  - intros x hx. exact (b x hx P ret ask bind conv).
Qed.

Lemma trace_eq X f g f' g' : trace X f g ->
  (forall r, f r ≡ f' r) -> (forall r, typed_table r -> g r ≡ g' r) ->
  trace X f' g'.
Proof.
  intros a h k P ret ask bind conv.
  exact (conv X f g f' g' (a P ret ask bind conv) h k).
Qed.

Lemma trace_local T p a : trace T p a ->
  forall r s : I -> ZFSet,
    (forall c v, D c -> rep c v -> R v major -> r c ∈ B c ∧ r c ≡ s c) ->
    p r ∈ T ∧ p r ≡ p s.
Proof.
  intros h r s local.
  apply (h (fun X f _ => f r ∈ X ∧ f r ≡ f s)).
  - intros X x hx. now split.
  - intros c v dc hv edge. exact (local c v dc hv edge).
  - intros X Y f g k l [inside eq] ih.
    destruct (ih _ inside) as [mem e]. split; [exact mem|].
    exact (trans e (fequal (fun x => k x s) eq)).
  - intros X f g f' g' [inside eq] e _.
    exact (mkAndS (transpS (fun x => x ∈ X) (e r) inside) (trans (sym (e r)) (trans eq (e s)))).
Qed.

Lemma trace_total T p a : trace T p a ->
  forall r, typed_table r -> p r ∈ T ∧ p r ≡ a r.
Proof.
  intros h r typed. apply (h (fun X f g => f r ∈ X ∧ f r ≡ g r)).
  - intros X x hx. now split.
  - intros c v dc _ _. split; [exact (typed _ dc)|reflexivity].
  - intros X Y f g k l [inside eq] ih.
    destruct (ih _ inside) as [mem e]. split; [exact mem|].
    exact (trans e (fequal (fun x => l x r) eq)).
  - intros X f g f' g' [inside eq] e e'.
    exact (mkAndS (transpS (fun x => x ∈ X) (e r) inside)
      (trans (sym (e r)) (trans eq (e' r typed)))).
Qed.
End AtMajor.

(** Each head can request a different node, including a different
    member of the block. The cons rule uses only the type of the head
    answer and the type of the accumulated answer on the tail. *)
Section ListQueries.
Context (major : J) (decode : J -> ZFSet) (call : ZFSet -> I)
   (base : ZFSet) (step : ZFSet -> ZFSet -> ZFSet -> ZFSet -> ZFSet)
   (Q : ZFSet -> ZFSet)
   (nil_ok : base ∈ Q nil_value)
   (cons_ok : forall j js x y, x ∈ B (call (decode j)) ->
      y ∈ Q (spine (map decode js)) ->
      step (decode j) (spine (map decode js)) x y ∈ Q (spine (map decode (j::js)))).

Lemma trace_run js :
  (forall j, In j js -> D (call (decode j)) ∧ rep (call (decode j)) j) ->
  (forall j, In j js -> R j major) ->
  let p := fun r => run call base step r (map decode js) in
  trace major (Q (spine (map decode js))) p p.
Proof.
  induction js as [|j js ih]; intros valid edges.
  - exact (returns major _ _ nil_ok).
  - destruct (valid j (or_introl eq_refl)) as [d h].
    pose (t := spine (map decode js)).
    pose (rest := fun r => run call base step r (map decode js)).
    pose (combine := fun x => fun r => step (decode j) t x (rest r)).
    refine (sequence major _ _ _ _ combine combine
      (request major _ _ d h (edges _ (or_introl eq_refl))) _).
    intros x hx.
    refine (sequence major (Q t) _ rest rest
      (fun y _ => step (decode j) t x y) (fun y _ => step (decode j) t x y)
      (ih (fun u m => valid u (or_intror m)) (fun u m => edges u (or_intror m))) _).
    intros y hy. exact (returns major _ _ (cons_ok j js x y hx hy)).
Qed.
End ListQueries.

Context (H actual : I -> computation)
  (represented : forall t, D t -> exS J (rep t))
  (simulate : forall t v, D t -> rep t v -> trace v (B t) (H t) (actual t)).

Theorem guarded_cover outer ds :
  DirectList.guard outer ds defs = true ->
  nested_le D (nested_lfp (determined D B H)).
Proof.
  intros checked t dt. destruct (represented t dt) as [major hmajor].
  pose (X := nested_lfp (determined D B H)).
  assert (by_major : forall v, Acc R v -> forall u, D u -> rep u v -> X u).
  { intros v acc. induction acc as [v _ ih]. intros u du hu.
    apply (nested_lfp_closed _ (determined_mono D B H)).
    split; [exact du|]. intros r s local.
    refine (trace_local _ _ _ _ (simulate _ _ du hu) r s _).
    intros c w dc hw edge. exact (local _ (ih w edge c dc hw)). }
  refine (by_major major _ t dt hmajor).
  exact (wf_inverse_image _ _ _ render (ThunkSoundness.guard_force_wf outer ds defs checked) major).
Qed.

Theorem guarded_agreement r : typed_table r ->
  forall t, D t -> H t r ≡ actual t r.
Proof.
  intros typed t dt. destruct (represented t dt) as [v hv].
  exact (sndS (trace_total _ _ _ _ (simulate _ _ dt hv) r typed)).
Qed.
End Queries.

Section Block.
Context {J : Set} (render : J -> Ast.term)
  (g : genv) (v : valuation) (γ : nat -> ZFSet) (defs : mfixpoint)
  (m : nat -> nat) (inner : nat -> term)
  (rep : fnode -> J -> SProp) (H : fnode -> @computation fnode).
Let erased := map template_erased_definition defs.
Let D := fnodes g v γ defs m.
Let B := fconcl g v γ defs m.

(** The partial step and the actual PCUIC interpretation must admit a
    common typed computation. Neither coverage nor a termination order
    on semantic nodes is a premise. *)
Theorem fix_sol_guarded_calls outer ds
    (checked : DirectList.guard outer ds erased = true)
    (rel : forall k, k < #|defs| -> relprods (m k) (fdty defs k))
    (strip : forall k, k < #|defs| ->
       FixShape.strip_lambdas (m k) (fdbody defs k) = Some (inner k))
    (ok : forall k, k < #|defs| -> headok g v γ (fdty defs k))
    (body : forall l, #|l| = #|defs| ->
       (forall k, k < #|defs| -> nth k l ∅ ∈ interp g v γ (fdty defs k)) ->
       forall k, k < #|defs| ->
       interp g v (ctx_env #|defs| (List.rev l) γ) (fdbody defs k) ∈ interp g v γ (fdty defs k))
    (represented : forall t, D t -> exS J (rep t))
    (simulate : forall t w, D t -> rep t w ->
       trace render D B rep erased w (B t) (H t) (fstep g v γ defs m inner t)) :
  exS (list ZFSet) (uniqueS (fix_sol #|defs| (fix_tys g v γ defs) (fix_bods g v γ defs))).
Proof.
  refine (fix_sol_nested g v γ defs m body inner H rel strip ok _ _).
  - exact (guarded_cover render D B rep erased H _ represented simulate outer ds checked).
  - exact (guarded_agreement render D B rep erased H _ represented simulate).
Qed.
(** On erased products the step always returns the empty set. A
    derivation may query earlier proofs to establish membership of
    that set in the conclusion. No total assignments are presumed. *)
Theorem fix_sol_guarded_proofs outer ds
    (checked : DirectList.guard outer ds erased = true)
    (pr : forall k, k < #|defs| ->
       0 < m k /\ proprods (m k) (fdty defs k))
    (body : forall l, #|l| = #|defs| ->
       (forall k, k < #|defs| -> nth k l ∅ ∈ interp g v γ (fdty defs k)) ->
       forall k, k < #|defs| ->
       interp g v (ctx_env #|defs| (List.rev l) γ) (fdbody defs k) ∈ interp g v γ (fdty defs k))
    (represented : forall t, proof_node g v γ defs m t -> exS J (rep t))
    (simulate : forall t w, proof_node g v γ defs m t -> rep t w ->
       trace render (proof_node g v γ defs m) B rep erased w (B t)
         (fun _ => ∅) (fun _ => ∅)) :
  exS (list ZFSet) (uniqueS (fix_sol #|defs| (fix_tys g v γ defs) (fix_bods g v γ defs))).
Proof.
  refine (fix_sol_nested_prop g v γ defs m body pr _).
  exact (guarded_cover render _ B rep erased (fun _ _ => ∅) (fun _ _ => ∅)
    represented simulate outer ds checked).
Qed.
End Block.
(** The semantic induction for [type_Fix] already supplies the two [All]
    premises below. Neither the old structural decision nor its list of
    obligations occurs here. The remaining simulation is local to a
    valuation satisfying the surrounding context. *)
Section FromTyping.
Context (Σ : global_env_ext) (g : genv) (Γ : context) (defs : mfixpoint)
  (T : context -> term -> term -> Type).
Let P := Prop_local_conj T (Pty Σ g).
Context (types : All (on_def_type (lift_typing1 P) Γ) defs)
  (bodies : All (on_def_body (lift_typing1 P) (fix_context defs) Γ) defs)
  {J : Set} (render : J -> Ast.term) (m : nat -> nat)
  (rep : valuation -> (nat -> ZFSet) -> fnode -> J -> SProp).
Let erased := map template_erased_definition defs.

Theorem guarded_calls_of_typing outer ds inner
    (H : valuation -> (nat -> ZFSet) -> fnode -> @computation fnode)
    (checked : DirectList.guard outer ds erased = true)
    (rel : forall k, k < #|defs| -> relprods (m k) (fdty defs k))
    (strip : forall k, k < #|defs| ->
       FixShape.strip_lambdas (m k) (fdbody defs k) = Some (inner k))
    (simulation : forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
       let D := fnodes g v γ defs m in
       let B := fconcl g v γ defs m in
       (forall t, D t -> exS J (rep v γ t)) ∧
       (forall t w, D t -> rep v γ t w ->
         trace render D B (rep v γ) erased w (B t) (H v γ t) (fstep g v γ defs m inner t))) :
  Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
    exS (list ZFSet) (uniqueS (fix_sol #|defs| (fix_tys g v γ defs) (fix_bods g v γ defs)))).
Proof.
  constructor. intros v γ hv hγ. destruct (simulation v γ hv hγ) as [cover sim].
  exact (fix_sol_guarded_calls render g v γ defs m inner (rep v γ) (H v γ) outer ds
    checked rel strip (ordinary_fix_headok Σ g T Γ defs types v γ hv hγ)
    (ordinary_fix_bodies Σ g T Γ defs bodies v γ hv hγ) cover sim).
Qed.

(** Erasure removes the need for the type-head hypothesis. *)
Theorem guarded_proofs_of_typing outer ds
    (checked : DirectList.guard outer ds erased = true)
    (pr : forall k, k < #|defs| -> 0 < m k /\ proprods (m k) (fdty defs k))
    (simulation : forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
       let D := proof_node g v γ defs m in
       let B := fconcl g v γ defs m in
       (forall t, D t -> exS J (rep v γ t)) ∧
       (forall t w, D t -> rep v γ t w ->
         trace render D B (rep v γ) erased w (B t) (fun _ => ∅) (fun _ => ∅))) :
  Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
    exS (list ZFSet) (uniqueS (fix_sol #|defs| (fix_tys g v γ defs) (fix_bods g v γ defs)))).
Proof.
  constructor. intros v γ hv hγ. destruct (simulation v γ hv hγ) as [cover sim].
  exact (fix_sol_guarded_proofs render g v γ defs m (rep v γ) outer ds
    checked pr (ordinary_fix_bodies Σ g T Γ defs bodies v γ hv hγ) cover sim).
Qed.
End FromTyping.
(** Both typing premises are useful even with an empty telescope.
    The second puts a propositional product in the power set of the
    singleton, so any inhabitant supplied by the first is erased. *)
Section Obligations.
Context (Σ : global_env_ext) (g : genv) (Γ : context)
  (T : context -> term -> term -> Type) (ob : fix_obligation).

Lemma obligation_instance :
  on_obligation (Prop_local_conj T (PtyX Σ g)) Γ ob ->
  forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
  forall vals, #|vals| = #|ob.(ob_ctx)| ->
  let E := ctx_env #|ob.(ob_ctx)| vals γ in
  sat_ass g v E ob.(ob_ctx) ->
  (if Sort.is_propositional ob.(ob_sort) then ∅ else interp g v E ob.(ob_term))
    ∈ interp g v E ob.(ob_type).
Proof.
  intros [[_ [[_ hm] _]] [_ [[_ hs] _]]] v γ hv hγ vals len E sat.
  destruct (box2_fst hm) as [member]. have h := member v γ hv hγ.
  assert (hyp : lam_prod_hyp g v ob.(ob_ctx) ob.(ob_term) ob.(ob_type) ob.(ob_sort) γ).
  { unfold lam_prod_hyp. destruct (Sort.is_propositional _) eqn:pr; [|exact h].
    destruct (box2_fst hs) as [sorted]. have hsort := sorted v γ hv hγ.
    have hp : Sort.is_propositional (ob_pi_sort ob) = true.
    { unfold ob_pi_sort. now rw it_sort_of_prod_propositional. }
    rw interp_tSort (interp_sort_prop v _ hp) in hsort.
    exact (transpS (fun x => x ∈ _) (in_prop_empty _ _ hsort h) h). }
  destruct (lam_prod_inst_box g v _ vals len) as [inst].
  have concl := inst _ _ _ _ hyp sat. unfold lam_prod_concl in concl.
  destruct (Sort.is_propositional _); exact concl.
Qed.

Lemma obligation_at :
  on_obligation (Prop_local_conj T (PtyX Σ g)) Γ ob ->
  forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
  forall vals, #|vals| = #|ob.(ob_ctx)| ->
  forall E, (forall i, ctx_env #|ob.(ob_ctx)| vals γ i ≡ E i) ->
  sat_ass g v E ob.(ob_ctx) ->
  (if Sort.is_propositional ob.(ob_sort) then ∅ else interp g v E ob.(ob_term))
    ∈ interp g v E ob.(ob_type).
Proof.
  intros typed v γ hv hγ vals len E eq sat.
  have h := obligation_instance typed v γ hv hγ vals len
    (sat_ass_ext _ _ _ _ _ (fun i => sym (eq i)) sat).
  refine (transp2S _ _ _ h).
  - destruct (Sort.is_propositional _); [reflexivity|exact (interp_ext _ _ _ _ _ eq)].
  - exact (interp_ext _ _ _ _ _ eq).
Qed.
End Obligations.

(** Obligations for dependent list elimination. [A] and [L] are the
    element and list types in the outer context. [X], [Y] and [C] live
    under a head and a tail. They classify the result of the recursive
    call, the induction hypothesis for the tail and the result at cons.
    Only [step] sees the two answers. *)
Section ListMinors.
Context (A L X Y C N base step : term) (sa sl sx sq : sort).
Local Definition bind (s : sort) := vass (mkBindAnn nAnon (relevance_of_sort s)) s.
Definition nil_minor := mk_fix_obligation [] base N sq.
Definition cons_minor :=
  mk_fix_obligation
    [bind sq (lift0 1 Y); bind sx X; bind sl (lift0 1 L); bind sa A]
    step (lift0 2 C) sq.
Definition list_minors := [nil_minor; cons_minor].

Context (Σ : global_env_ext) (g : genv) (Γ : context)
  (T : context -> term -> term -> Type)
  (typed : All (on_obligation (Prop_local_conj T (PtyX Σ g)) Γ) list_minors)
  (v : valuation) (γ : nat -> ZFSet)
  (hv : satisfies v (global_ext_constraints Σ)) (hγ : sat_ctx g v γ Γ).
Let pair a l := scons l (scons a γ).
Definition nil_answer :=
  if Sort.is_propositional sq then ∅ else interp g v γ base.
Definition cons_answer a l x y :=
  if Sort.is_propositional sq then ∅
  else interp g v (scons y (scons x (pair a l))) step.

Lemma nil_answer_typed : nil_answer ∈ interp g v γ N.
Proof.
  have h := All_nth_error _ _ _ 0 nil_minor typed eq_refl.
  exact (obligation_at Σ g Γ T nil_minor h v γ hv hγ [] eq_refl γ
    (fun i => ltac:(unfold ctx_env; cbn; now rw Nat.sub_0_r)) ttS).
Qed.

Lemma cons_answer_typed a l x y :
  a ∈ interp g v γ A -> l ∈ interp g v γ L ->
  x ∈ interp g v (pair a l) X -> y ∈ interp g v (pair a l) Y ->
  cons_answer a l x y ∈ interp g v (pair a l) C.
Proof.
  intros ha hl hx hy.
  have ob := All_nth_error _ _ _ 1 cons_minor typed eq_refl.
  pose (E := scons y (scons x (pair a l))).
  assert (eq : forall i, ctx_env 4 [y;x;l;a] γ i ≡ E i).
  { intros [|[|[|[|i]]]]; try reflexivity. change (γ (i - 0) ≡ γ i). now rw Nat.sub_0_r. }
  have tail : l ∈ interp g v (scons a γ) (lift0 1 L) :=
    transpS (fun U => l ∈ U) (sym (interp_lift0 g v 1 L (scons a γ))) hl.
  have ih : y ∈ interp g v (scons x (pair a l)) (lift0 1 Y) :=
    transpS (fun U => y ∈ U) (sym (interp_lift0 g v 1 Y (scons x (pair a l)))) hy.
  have h := obligation_at Σ g Γ T cons_minor ob v γ hv hγ [y;x;l;a] eq_refl E eq
    (mkAndS (mkAndS (mkAndS (mkAndS ttS ha) tail) hx) ih).
  exact (transpS (fun U => cons_answer a l x y ∈ U) (interp_lift0 g v 2 C E) h).
Qed.

(** These equalities identify the interpreted types of the minors with
    the motive and the recursive conclusions. No equation or membership
    for the answers is assumed. *)
Context {I J : Set} (render : J -> Ast.term) (D : nested_pred I) (B : I -> ZFSet)
  (rep : I -> J -> SProp) (defs : TemplateBasicAst.mfixpoint Ast.term)
  (major : J) (decode : J -> ZFSet) (call : ZFSet -> I) (Q : ZFSet -> ZFSet).
Let tail js := spine (map decode js).
Context (elements : forall j, decode j ∈ interp g v γ A)
  (lists : forall js, tail js ∈ interp g v γ L)
  (nil_type : interp g v γ N ≡ Q nil_value)
  (child_type : forall j js, interp g v (pair (decode j) (tail js)) X ≡ B (call (decode j)))
  (tail_type : forall j js, interp g v (pair (decode j) (tail js)) Y ≡ Q (tail js))
  (cons_type : forall j js, interp g v (pair (decode j) (tail js)) C ≡ Q (tail (j::js))).

Theorem trace_of_list_minors js :
  (forall j, In j js -> D (call (decode j)) ∧ rep (call (decode j)) j) ->
  (forall j, In j js -> block_call ThunkSoundness.force defs (render j) (render major)) ->
  let p := fun r => run call nil_answer cons_answer r (map decode js) in
  trace render D B rep defs major (Q (tail js)) p p.
Proof.
  refine (trace_run render D B rep defs major decode call nil_answer cons_answer Q
    (transpS (fun U => nil_answer ∈ U) nil_type nil_answer_typed) _ js).
  intros j rest x y hx hy.
  exact (transpS (fun U => _ ∈ U) (cons_type j rest)
    (cons_answer_typed _ _ x y (elements j) (lists rest)
       (transpS (fun U => x ∈ U) (sym (child_type j rest)) hx)
       (transpS (fun U => y ∈ U) (sym (tail_type j rest)) hy))).
Qed.

End ListMinors.

(** Instantiate a one-binder family in the extended context
    [tail; head; Γ]. The family may also refer to the ambient context. *)
Definition at_cons (family arg : term) :=
  inst (fun i => match i with 0 => arg | S k => tRel (S (S k)) end) family.

Lemma interp_at_cons g v γ a l family arg :
  let E := scons l (scons a γ) in
  interp g v E (at_cons family arg) ≡ interp g v (scons (interp g v E arg) γ) family.
Proof.
  intro E. unfold at_cons. refine (trans (interp_inst _ _ _ _ _) _).
  apply interp_ext. intros [|k]; reflexivity.
Qed.

(** [R] is the codomain of the unary member called on a child.
    [P] is the fold motive under a list binder. [empty] is in Γ and
    [cell] in [tail; head; Γ]. *)
Definition dependent_minors A L R P empty cell base step sa sl sx sq :=
  list_minors A L (at_cons R (tRel 1)) (at_cons P (tRel 0))
    (at_cons P cell) (P {0 := empty}) base step sa sl sx sq.

Section UnaryList.
Context (A L R P empty cell base step : term) (sa sl sx sq : sort)
  (Σ : global_env_ext) (g : genv) (Γ : context)
  (T : context -> term -> term -> Type)
  (typed : All (on_obligation (Prop_local_conj T (PtyX Σ g)) Γ)
    (dependent_minors A L R P empty cell base step sa sl sx sq))
  (v : valuation) (γ : nat -> ZFSet)
  (hv : satisfies v (global_ext_constraints Σ)) (hγ : sat_ctx g v γ Γ)
  (defs : mfixpoint) (m : nat -> nat) (k : nat) (na : aname)
  (index : k < #|defs|) (arity : m k = 1) (signature : fdty defs k = tProd na sa sx A R).
Let call a : fnode := (k, ⟨a;∅⟩).
Let B := fconcl g v γ defs m.
Let D := if Sort.is_propositional sx then proof_node g v γ defs m else fnodes g v γ defs m.
Let Q l := interp g v (scons l γ) P.

Lemma unary_child a : a ∈ interp g v γ A -> D (call a).
Proof.
  intro ha. unfold D. destruct (Sort.is_propositional sx) eqn:pr.
  - unfold proof_node, call. cbn. rw (proj2 (Nat.ltb_lt _ _) index) arity signature.
    exact (pair_in_dsetp g v 0 na sa sx A R γ a ∅ ha empty_in_oneS).
  - apply fnodes_intro; [exact index|]. rw arity signature.
    exact (pair_in_dsetn g v 0 na sa sx A R γ a ∅ pr ha empty_in_oneS).
Qed.

Lemma unary_child_type a l :
  interp g v (scons l (scons a γ)) (at_cons R (tRel 1)) ≡ B (call a).
Proof.
  refine (trans (interp_at_cons _ _ _ _ _ _ _) _).
  unfold B, fconcl, call. cbn. rw arity signature. cbn [tenvn dconcln].
  apply interp_ext. intros [|i]; [exact (sym (pfst_pair _ _))|reflexivity].
Qed.

Context {J : Set} (render : J -> Ast.term) (rep : fnode -> J -> SProp)
  (major : J) (decode : J -> ZFSet).
Let tail js := spine (map decode js).
Let erased := map template_erased_definition defs.
Context (elements : forall j, decode j ∈ interp g v γ A)
  (lists : forall js, tail js ∈ interp g v γ L)
  (nil_eq : interp g v γ empty ≡ nil_value)
  (cons_eq : forall j js, interp g v (scons (tail js) (scons (decode j) γ)) cell ≡ tail (j::js)).

Theorem dependent_fold_trace js :
  (forall j, In j js -> rep (call (decode j)) j) ->
  (forall j, In j js -> block_call ThunkSoundness.force erased (render j) (render major)) ->
  let p := fun r => run call (nil_answer base sq g v γ) (cons_answer step sq g v γ) r (map decode js) in
  trace render D B rep erased major (Q (tail js)) p p.
Proof.
  intros reps edges.
  refine (trace_of_list_minors A L _ _ _ _ base step sa sl sx sq Σ g Γ T typed
    v γ hv hγ render D B rep erased major decode call Q elements lists _
    (fun j rest => unary_child_type (decode j) (tail rest)) _ _ js
    (fun j hj => mkAndS (unary_child _ (elements j)) (reps j hj)) edges).
  - exact (trans (interp_subst0 g v empty P γ) (fequal Q nil_eq)).
  - intros j rest. exact (interp_at_cons g v γ (decode j) (tail rest) P (tRel 0)).
  - intros j rest. exact (trans (interp_at_cons g v γ (decode j) (tail rest) P cell)
      (fequal Q (cons_eq j rest))).
Qed.
End UnaryList.
(** For a proof-valued traversal the two minors suffice to construct
    proofs at all nodes. No computation equation for the interpreted
    recursor is needed because every proof is erased. [node] lives under
    the list binder and [R] under the tree binder. *)
Definition node_motive R node :=
  inst (fun i => match i with 0 => node | S k => tRel (S k) end) R.

Section ProofTraversal.
Context (A L R node empty cell base step : term) (na : aname) (sa sl sr : sort)
  (erasure : Sort.is_propositional sr = true)
  (Σ : global_env_ext) (g : genv) (Γ : context)
  (T : context -> term -> term -> Type) (d : def sort term)
  (signature : d.(dtype) = tProd na sa sr A R)
  (bodies : All (on_def_body (lift_typing1 (Prop_local_conj T (Pty Σ g)))
    (fix_context [d]) Γ) [d])
  (typed : All (on_obligation (Prop_local_conj T (PtyX Σ g)) Γ)
    (dependent_minors A L R (node_motive R node) empty cell base step sa sl sr sr))
  {J : Set} (render : J -> Ast.term) (children : J -> list J)
  (decode : valuation -> (nat -> ZFSet) -> J -> ZFSet).
Let arity := fun _ : nat => 1.
Let erased := [template_erased_definition d].
Let child a : fnode := (0,⟨a;∅⟩).
Let represents v γ (t : fnode) j := t ≡ child (decode v γ j).
Let forest v γ js := spine (map (decode v γ) js).

Lemma proof_child_cover v γ :
  (forall a, a ∈ interp g v γ A -> exS J (fun j => a ≡ decode v γ j)) ->
  forall t, proof_node g v γ [d] arity t -> exS J (represents v γ t).
Proof.
  intros cover [[|k] e] ht; [|destruct ht].
  change (e ∈ dsetp g v 1 d.(dtype) γ) in ht. rw signature in ht.
  destruct (in_dsetp_prod _ _ 0 na sa sr A R γ e ht) as [a [ha [z [hz he]]]].
  destruct (cover _ ha) as [j eq]. exists j.
  apply in_oneS in hz. destruct (sym hz).
  exact (trans (fequal (fun p => (0,p)) he) (fequal child eq)).
Qed.

Lemma node_result v γ l :
  interp g v (scons l γ) (node_motive R node) ≡
  fconcl g v γ [d] arity (child (interp g v (scons l γ) node)).
Proof.
  unfold node_motive. refine (trans (interp_inst _ _ _ _ _) _).
  unfold fconcl, child, arity. cbn [fdty nth_error fst snd]. rw signature.
  cbn [tenvn dconcln]. apply interp_ext. intros [|i]; [exact (sym (pfst_pair _ _))|reflexivity].
Qed.

(** The representation hypotheses concern the input datatype and
    constructor syntax. The edges are paths in the erased block. *)
Theorem dependent_proof_hfix outer ds
    (checked : DirectList.guard outer ds erased = true)
    (edges : forall j u, In u (children j) ->
      block_call ThunkSoundness.force erased (render u) (render j))
    (data : forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
      (forall a, a ∈ interp g v γ A -> exS J (fun j => a ≡ decode v γ j)) ∧
      (forall j, decode v γ j ∈ interp g v γ A) ∧
      (forall js, forest v γ js ∈ interp g v γ L) ∧
      interp g v γ empty ≡ nil_value ∧
      (forall j js, interp g v (scons (forest v γ js) (scons (decode v γ j) γ)) cell ≡
          forest v γ (j::js)) ∧
      (forall j, interp g v (scons (forest v γ (children j)) γ) node ≡ decode v γ j)) :
  Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
    exS (list ZFSet) (uniqueS (fix_sol 1 (fix_tys g v γ [d]) (fix_bods g v γ [d])))).
Proof.
  refine (guarded_proofs_of_typing Σ g Γ [d] T bodies render arity represents
    outer ds checked _ _).
  - intros [|k] hk; [|inversion hk; lia]. split; [constructor|].
    change (proprods 1 d.(dtype)). rw signature. cbn. now rw erasure.
  - intros v γ hv hγ. destruct (data v γ hv hγ) as [cover [elems [lists [hn [hc hnodel]]]]].
    split; [exact (proof_child_cover v γ cover)|].
    intros t j _ eq. unfold represents in eq. destruct (sym eq).
    have tr := dependent_fold_trace A L R (node_motive R node) empty cell base step sa sl sr sr
      Σ g Γ T typed v γ hv hγ [d] arity 0 na (Nat.lt_0_succ 0) eq_refl signature
      render (represents v γ) j (decode v γ) elems lists hn hc (children j)
      (fun u _ => eqS_refl _) (edges j).
    have res := trans (node_result v γ (forest v γ (children j)))
      (fequal (fun a => fconcl g v γ [d] arity (child a)) (hnodel j)).
    rw erasure in tr.
    refine (transpS (fun X => trace render _ _ _ _ j X _ _) res _).
    refine (trace_eq _ _ _ _ _ _ _ _ _ _ _ tr _ _);
      intros; destruct (children j); cbn [run map]; unfold nil_answer, cons_answer; now rw erasure.
Qed.
End ProofTraversal.


(** Route selection at the actual entry point. The separate structural
    route has its own existing model proof. *)
Lemma extension_checked univs udecl retro ds Γ defs :
  @template_recursive_guard list_template_guard univs udecl retro ds false Γ defs = true ->
  template_structural_fix_guard ds defs = false ->
  DirectList.guard #|Γ| ds defs = true.
Proof.
  unfold template_recursive_guard. intros check fails.
  apply andb_true_iff in check as [decision _].
  change (match list_guard_route #|Γ| ds false defs with
          | Rejected => false | _ => true end = true) in decision.
  unfold list_guard_route in decision. rw fails in decision.
  destruct (template_fix_relevance_uniform defs); [|discriminate].
  destruct (DirectList.guard _ _ _); [reflexivity|discriminate].
Qed.
End ModelGuardedCalls.
