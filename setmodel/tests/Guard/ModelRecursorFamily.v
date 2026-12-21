(* Distributed under the terms of the MIT license. *)
(** Recover the already bound minor premises of an exported recursor.
    The input of [read] is the complete family before closure. [ty] is
    the annotated type of the member whose fixpoint is being checked. *)
From Stdlib Require Import ssreflect Bool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPositivityDefault PCUICGuardSpecification PCUICWeakeningTyp PCUICTelescopeWf PCUICReflect.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateDirectListGuardSoundness TemplateThunkSoundness.
From MetaRocq.SetModel Require Import ModelNestedListFix NestedFixedPoint.
From MetaRocq.SetModel Require Import RecursorFamily RecursorListPlan ModelListCallback.
From MetaRocq.SetModel Require Import SetTheory SetLogic
  ModelSets ModelInterp ModelFix ModelGuardedCalls.

Module BoundMinors.
Import RecFamily.

(** Peel outer products, reversing them into PCUIC context order. *)
Fixpoint peel n (ty : term) (acc : context) : option context :=
  match n with
  | 0 => Some acc
  | S k =>
    match ty with
    | tProd na sa _ A B => peel k B (vass na sa A :: acc)
    | _ => None
    end
  end.

Definition aligned (s : signature) ty :=
  match peel #|prefix s| ty [] with
  | Some Δ =>
    if same_types (prefix s) (PCUICToTemplate.trans_local (List.rev Δ))
    then Some Δ else None
  | _ => None
  end.

Definition project (Δ : context) i (d : context_decl) :=
  mk_fix_obligation Δ (tRel i) (lift0 (S i) d.(decl_type)) d.(decl_sort).

(** Keep minor order identical to the exported telescope. *)
Definition projections s Δ :=
  List.rev (mapi (project Δ) (firstn #|minors s| Δ)).

Definition generate rs tys ty :=
  match read rs tys with
  | Some (s, es) =>
    match aligned s ty with
    | Some Δ =>
      if forallb (fun m => match m with Some _ => true | None => false end) (read_minors s es)
      then Some (projections s Δ) else None
    | _ => None
    end
  | _ => None
  end.

Lemma peel_spec n ty acc Δ :
  peel n ty acc = Some Δ ->
  (#|Δ| = (n + #|acc|)%nat ×
  (All (fun d => d.(decl_body) = None) acc -> All (fun d => d.(decl_body) = None) Δ))%type.
Proof.
  induction n in ty, acc |- *.
  - cbn. now injection 1 as <-.
  - destruct ty; try discriminate. intro e.
    destruct (IHn _ _ e) as [len ass]. split; [cbn in len; lia|].
    intro a. apply ass. constructor; [reflexivity|exact a].
Qed.

Lemma aligned_spec s ty Δ :
  aligned s ty = Some Δ ->
  (#|Δ| = #|prefix s| × All (fun d => d.(decl_body) = None) Δ ×
  map TemplateBasicAst.decl_type (prefix s) =
  map TemplateBasicAst.decl_type (PCUICToTemplate.trans_local (List.rev Δ)))%type.
Proof.
  unfold aligned. destruct (peel _ _ _) as [ctx|] eqn:p; [|discriminate].
  destruct (same_types _ _) eqn:ok; [|discriminate]. injection 1 as <-.
  destruct (peel_spec _ _ _ _ p) as [len ass].
  split; [now rw len Nat.add_0_r|]. split; [apply ass; constructor|now apply same_types_spec].
Qed.


(** In particular the type used by [read_minor] is the erasure of
    the declaration at the corresponding index of the actual context. *)
Lemma minor_erased s ty Δ j d :
  aligned s ty = Some Δ -> j < #|minors s| ->
  nth_error Δ (#|minors s| - S j) = Some d ->
  nth_error (map TemplateBasicAst.decl_type (minors s)) j =
    Some (PCUICToTemplate.trans d.(decl_type)).
Proof.
  intros ok lt atj. destruct (aligned_spec _ _ _ ok) as [len [_ types]].
  unfold prefix in len,types. rw !length_app in len.
  pose (n := #|params s| + #|motives s| + j).
  assert (left : nth_error (map TemplateBasicAst.decl_type
    (params s ++ motives s ++ minors s)) n =
    nth_error (map TemplateBasicAst.decl_type (minors s)) j).
  { rw !map_app List.nth_error_app2.
    { rw length_map. unfold n. eapply Nat.le_trans; apply Nat.le_add_r. }
    rw List.nth_error_app2.
    { rw !length_map. unfold n. rw -Nat.add_assoc Nat.add_comm Nat.add_sub. apply Nat.le_add_r. }
    rw !length_map. unfold n. rw -Nat.add_assoc (Nat.add_comm #|params s|) Nat.add_sub (Nat.add_comm #|motives s|) Nat.add_sub. reflexivity. }
  rw -left types. unfold PCUICToTemplate.trans_local.
  rw !nth_error_map.
  have b : n < #|List.rev Δ| by rw List.length_rev; unfold n; lia.
  rw (MRList.nth_error_rev _ _ b) List.rev_involutive List.length_rev.
  replace (#|Δ| - S n) with (#|minors s| - S j) by (unfold n; lia).
  now rw atj.
Qed.

Definition selected (s : signature) es Δ mask self own ds res bs element lty actuals :=
  match ListPlan.certify s es mask self own ds res bs element lty actuals with
  | Some p =>
    let obs := projections s Δ in
    match nth_error obs (ListPlan.nil_minor p), nth_error obs (ListPlan.cons_minor p) with
    | Some a, Some b => Some [a;b]
    | _,_ => None
    end
  | _ => None
  end.

(** The two obligations are selected from the common signature, not
    reconstructed from an arbitrary callback after substitution. *)
Definition for_plan rs tys ty mask self own ds res bs element lty actuals :=
  match read rs tys with
  | Some (s, es) =>
    match aligned s ty with
    | Some Δ => selected s es Δ mask self own ds res bs element lty actuals
    | _ => None
    end
  | _ => None
  end.
Section Typing.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
  (Σ : global_env_ext) (Γ : context) (wfΣ : wf Σ).

Lemma project_typed Δ i d :
  All (fun d => d.(decl_body) = None) Δ ->
  wf_local Σ (Γ ,,, Δ) ->
  nth_error Δ i = Some d ->
  on_obligation (typing Σ) Γ (project Δ i d).
Proof.
  intros ass hw nth.
  have none := All_nth_error _ _ _ _ _ ass nth.
  assert (idx : nth_error (Γ ,,, Δ) i = Some d).
  { unfold app_context. rw nth_error_app1; [|exact nth].
    apply nth_error_Some. now rw nth. }
  destruct d as [na [b|] A s]; [discriminate|].
  have lifted := All_local_env_nth_error_weaken (gcc:=gcc) wfΣ hw idx.
  destruct lifted as [_ [s' [sort [[same _]]]]]. cbn in same. subst s'.
  exact (ListWalk.close_minor Σ Γ Δ ass hw _ _ _ (type_Rel Σ _ _ _ hw idx) sort).
Qed.

Lemma projections_typed s ty Δ :
  aligned s ty = Some Δ -> wf_local Σ (Γ ,,, Δ) ->
  All (on_obligation (typing Σ) Γ) (projections s Δ).
Proof.
  intros ok hw. destruct (aligned_spec _ _ _ ok) as [_ [ass _]].
  apply All_rev. apply forall_nth_error_All. intros i ob.
  rw nth_error_mapi.
  destruct (nth_error _ i) as [d|] eqn:idx; [|discriminate].
  injection 1 as <-. apply (project_typed _ _ _ ass hw). now apply nth_error_firstn in idx.
Qed.

Theorem generated_typed rs tys ty obs :
  generate rs tys ty = Some obs ->
  (forall n Δ, peel n ty [] = Some Δ -> wf_local Σ (Γ ,,, Δ)) ->
  All (on_obligation (typing Σ) Γ) obs.
Proof.
  unfold generate. destruct (read _ _) as [[s es]|]; [|discriminate].
  destruct (aligned s ty) as [Δ|] eqn:ok; [|discriminate].
  destruct (forallb _ _); [|discriminate].
  injection 1 as <-. intro hw. apply (projections_typed _ _ _ ok).
  unfold aligned in ok. destruct (peel _ _ _) as [ctx|] eqn:p; [|discriminate].
  destruct (same_types _ _); [|discriminate]. injection ok as <-. exact (hw _ _ p).
Qed.
Lemma peeled_wf n ty acc Δ T :
  Σ ⨾ Γ ,,, acc ⊢ ty : T ->
  peel n ty acc = Some Δ -> wf_local Σ (Γ ,,, Δ).
Proof.
  induction n in ty, acc, T |- *; intros ht p.
  - cbn in p. injection p as <-. exact (typing_wf_local ht).
  - destruct ty; try discriminate.
    exact (IHn ty2 (vass na sA ty1 :: acc) (tSort sB) (inversion_Prod_codom ht) p).
Qed.

Theorem from_signature rs tys ty obs T :
  Σ ⨾ Γ ⊢ ty : T ->
  generate rs tys ty = Some obs ->
  All (on_obligation (typing Σ) Γ) obs.
Proof.
  intros ht h. apply (generated_typed _ _ _ _ h).
  intros n Δ ok. exact (peeled_wf n ty [] Δ T ht ok).
Qed.

Theorem plan_typed rs tys ty mask self own ds res bs element lty actuals obs T :
  Σ ⨾ Γ ⊢ ty : T ->
  for_plan rs tys ty mask self own ds res bs element lty actuals = Some obs ->
  All (on_obligation (typing Σ) Γ) obs.
Proof.
  intro ht. unfold for_plan, selected.
  destruct (read _ _) as [[s es]|]; [|discriminate].
  destruct (aligned s ty) as [Δ|] eqn:ok; [|discriminate].
  destruct (ListPlan.certify _ _ _ _ _ _ _ _ _ _ _) as [p|]; [|discriminate].
  have all : All (on_obligation (typing Σ) Γ) (projections s Δ).
  { apply (projections_typed _ _ _ ok). unfold aligned in ok.
    destruct (peel _ _ _) as [ctx|] eqn:pe; [|discriminate].
    destruct (same_types _ _); [|discriminate]. injection ok as <-.
    exact (peeled_wf _ ty [] _ T ht pe). }
  destruct (nth_error _ (ListPlan.nil_minor p)) as [a|] eqn:atnil; [|discriminate].
  destruct (nth_error _ (ListPlan.cons_minor p)) as [b|] eqn:atcons; [|discriminate].
  injection 1 as <-. constructor; [exact (All_nth_error _ _ _ _ _ all atnil)|].
  constructor; [exact (All_nth_error _ _ _ _ _ all atcons)|constructor].
Qed.
End Typing.
End BoundMinors.

(** In the model even the projection obligations can be omitted. The
    argument tuple already contains a typed value at each minor, and
    [uncn_in_p] applies it to its fields and induction hypotheses. *)
Module ModelRecursorFamily (Import Z : IZFU).
Include ModelGuardedCalls.ModelGuardedCalls Z.
Import L RecFamily BoundMinors.

Lemma prefix_value g v E Δ i d :
  nth_error Δ i = Some d -> d.(decl_body) = None ->
  sat_ass g v E Δ ->
  E i ∈ interp g v (fun k => E (S i + k)) d.(decl_type).
Proof.
  induction Δ as [|a Δ ih] in i,E |- *; destruct i; try discriminate.
  - cbn [nth_error]. injection 1 as <-. intros no [_ h]. now rw no in h.
  - intros idx no [tail _]. exact (ih (fun k => E (S k)) i idx no tail).
Qed.

(** The index [j] is in the *export's* order. The PCUIC context stores
    the most recent minor at the head. *)
Definition minor_at s (Δ : context) j := nth_error Δ (#|minors s| - S j).

Lemma minor_present s ty Δ j d :
  aligned s ty = Some Δ -> j < #|minors s| ->
  minor_at s Δ j = Some d ->
  nth_error (projections s Δ) j =
    Some (project Δ (#|minors s| - S j) d).
Proof.
  intros ok lt atj. destruct (aligned_spec _ _ _ ok) as [len _].
  assert (bound : #|minors s| <= #|Δ|).
  { rw len. unfold prefix. rw !length_app. lia. }
  unfold projections. pose (xs := mapi (project Δ) (firstn #|minors s| Δ)).
  assert (size : #|xs| = #|minors s|).
  { unfold xs. rw mapi_length length_firstn (Nat.min_l _ _ bound). reflexivity. }
  fold xs.
  have ltj : j < #|List.rev xs| by now rw List.length_rev size.
  rw (MRList.nth_error_rev (List.rev xs) j ltj) List.rev_involutive List.length_rev size.
  unfold xs. rw nth_error_mapi.
  assert (front : forall (l : context) n i, i < n ->
            nth_error (firstn n l) i = nth_error l i).
  { intros l n. induction n in l |- *; intros i b; [lia|].
    destruct l, i; try reflexivity. apply (IHn l i). lia. }
  unfold minor_at in atj. rw (front Δ #|minors s| (#|minors s| - S j) ltac:(lia)) atj. reflexivity.
Qed.

Definition minor_frame (E : nat -> ZFSet) i := fun k => E (S i + k).

Theorem apply_bound_minor g v s ty Δ E j d arity args :
  aligned s ty = Some Δ ->
  j < #|minors s| -> minor_at s Δ j = Some d ->
  sat_ass g v E Δ ->
  let i := #|minors s| - S j in
  let γ := minor_frame E i in
  args ∈ dsetp g v arity d.(decl_type) γ ->
  uncn arity d.(decl_type) (E i) args ∈
    interp g v (tenvn arity γ args) (dconcln arity d.(decl_type)).
Proof.
  intros ok _ idx sat i γ good.
  destruct (aligned_spec _ _ _ ok) as [_ [ass _]].
  exact (uncn_in_p g v arity _ γ _ args
    (prefix_value g v E Δ i d idx (All_nth_error _ _ _ i d ass idx) sat) good).
Qed.

Lemma apply_product g v γ na sa sb A B f a :
  f ∈ interp g v γ (tProd na sa sb A B) ->
  a ∈ interp g v γ A -> app f a ∈ interp g v (scons a γ) B.
Proof.
  cbn [interp]. intros hf ha. destruct (Sort.is_propositional sb).
  - assert (e0 : f ≡ ∅) by (apply in_oneS; exact (propPi_sub _ _ _ hf)).
    refine (transpS (fun y => y ∈ _) (sym (trans (fequal (fun y => app y a) e0) (app_empty a))) _).
    exact (propPi_app _ _ _ _ hf ha).
  - exact (InformativeProducts.app_in_pi _ _ _ _ hf ha).
Qed.

(** The two independent motives of the exported Rose.rec family.
    The prefix, outermost first, is [P,Q,leaf,node,nil,cons].
    Each type below is read in its original binder scope. *)
Section Rose.
Context (g : genv) (v : valuation) (E : nat -> ZFSet)
  (tree list_ind : inductive) (tu lu : Instance.t)
  (name : aname) (ih : aname) (u : sort).
Let A := tInd tree tu [].
Let Ls := tInd list_ind lu [A].
Let trees := interp g v E A.
Let lists := interp g v E Ls.
Let P a := app (E 5) a.
Let Q l := app (E 4) l.
Let branch l := g.(g_ctor) tree 1 tu v [l].
Let leaf := g.(g_ctor) tree 0 tu v [].
Let at_motive T i a := tApp name Sort.type0 (Sort.super u) T (tSort u) (tRel i) a.
Let arr na s T U := tProd na s u T U.
Definition rose_cons_type :=
  arr name Sort.type0 A
    (arr name Sort.type0 Ls
      (arr ih u (at_motive A 6 (tRel 1))
        (arr ih u (at_motive Ls 6 (tRel 1))
          (at_motive Ls 7 (tConstruct list_ind 1 lu [A;tRel 3;tRel 2]))))).
Definition rose_nil_type := at_motive Ls 2 (tConstruct list_ind 0 lu [A]).
Definition rose_node_type :=
  arr name Sort.type0 Ls
    (arr ih u (at_motive Ls 2 (tRel 0))
      (at_motive A 4 (tConstruct tree 1 tu [tRel 1]))).
Definition rose_leaf_type := at_motive A 1 (tConstruct tree 0 tu []).

(** A syntactic test on the annotated prefix. No semantic premise about
    any minor, including its action on recursive results, is required. *)
Definition has_type_at (Δ : context) i T :=
  match nth_error Δ i with
  | Some d => (d.(decl_type) == T)
  | None => false
  end.
Definition rose_prefix Δ :=
  has_type_at Δ 0 rose_cons_type && has_type_at Δ 1 rose_nil_type &&
  has_type_at Δ 2 rose_node_type && has_type_at Δ 3 rose_leaf_type.

Context (s : signature) (ty : term) (Δ : context) (aligned_ok : aligned s ty = Some Δ)
  (sat : sat_ass g v E Δ) (shape : rose_prefix Δ = true).

Lemma prefix_at i T :
  has_type_at Δ i T = true -> E i ∈ interp g v (minor_frame E i) T.
Proof.
  unfold has_type_at. destruct (nth_error Δ i) as [d|] eqn:idx; [|discriminate].
  intro eq. apply eqb_eq in eq. subst T.
  destruct (aligned_spec _ _ _ aligned_ok) as [_ [ass _]].
  exact (prefix_value g v E Δ i d idx (All_nth_error _ _ _ _ _ ass idx) sat).
Qed.

Lemma interp_motive γ T i a :
  interp g v γ (at_motive T i a) = app (γ i) (interp g v γ a).
Proof.
  unfold at_motive. cbn [interp].
  have sup : forall r, Sort.is_propositional (Sort.super r) = false by intros []; reflexivity.
  now rw sup.
Qed.

Lemma rose_types :
  has_type_at Δ 0 rose_cons_type = true /\ has_type_at Δ 1 rose_nil_type = true /\
  has_type_at Δ 2 rose_node_type = true /\ has_type_at Δ 3 rose_leaf_type = true.
Proof.
  have ok := shape. apply andb_true_iff in ok as [ok z].
  apply andb_true_iff in ok as [ok w]. apply andb_true_iff in ok as [c b]. tauto.
Qed.

Lemma rose_leaf : E 3 ∈ P leaf.
Proof.
  destruct rose_types as [_ [_ [_ h]]]. have val := prefix_at _ _ h.
  unfold rose_leaf_type in val. rw interp_motive in val. exact val.
Qed.

Lemma rose_node l y : l ∈ lists -> y ∈ Q l -> app (app (E 2) l) y ∈ P (branch l).
Proof.
  intros hl hy. destruct rose_types as [_ [_ [h _]]].
  have f := apply_product g v _ _ _ _ _ _ _ _ (prefix_at _ _ h) hl.
  have val := apply_product g v _ _ _ _ _ _ _ y f
    ltac:(rw interp_motive; exact hy).
  rw interp_motive in val. exact val.
Qed.

Context (nil_code : g.(g_ctor) list_ind 0 lu v [trees] ≡ nil_value)
  (cons_code : forall a l, g.(g_ctor) list_ind 1 lu v [trees;a;l] ≡ cons_value a l).

Lemma rose_nil : E 1 ∈ Q nil_value.
Proof.
  destruct rose_types as [_ [h _]]. have val := prefix_at _ _ h.
  unfold rose_nil_type in val. rw interp_motive in val.
  exact (transpS (fun l => E 1 ∈ Q l) nil_code val).
Qed.

Definition rose_step a l x y := app (app (app (app (E 0) a) l) x) y.
Lemma rose_cons a l x y :
  a ∈ trees -> l ∈ lists -> x ∈ P a -> y ∈ Q l -> rose_step a l x y ∈ Q (cons_value a l).
Proof.
  intros ha hl hx hy. destruct rose_types as [h _].
  have f := apply_product g v _ _ _ _ _ _ _ _ (prefix_at _ _ h) ha.
  have f' := apply_product g v _ _ _ _ _ _ _ _ f hl.
  have u1 := apply_product g v _ _ _ _ _ _ _ x f' ltac:(rw interp_motive; exact hx).
  have val := apply_product g v _ _ _ _ _ _ _ y u1 ltac:(rw interp_motive; exact hy).
  rw interp_motive in val.
  exact (transpS (fun t => rose_step a l x y ∈ Q t) (cons_code a l) val).
Qed.

(** Sequence a fold at Q followed by the user-supplied node minor at
    P. The value of the accumulator never needs to inhabit P. *)
Context {J : Set} (render : J -> Ast.term) (decode : J -> ZFSet)
  (D : nested_pred fnode) (B : fnode -> ZFSet) (rep : fnode -> J -> SProp)
  (defs : TemplateBasicAst.mfixpoint Ast.term) (call : ZFSet -> fnode)
  (child_type : forall j, B (call (decode j)) ≡ P (decode j))
  (trees_ok : forall j, decode j ∈ trees)
  (lists_ok : forall js, spine (map decode js) ∈ lists).

Definition rose_run js r := run call (E 1) rose_step r (map decode js).
Definition rose_branch js r :=
  app (app (E 2) (spine (map decode js))) (rose_run js r).

Theorem rose_branch_trace major js :
  (forall j, In j js -> D (call (decode j)) ∧ rep (call (decode j)) j) ->
  (forall j, In j js ->
    DirectListSoundness.block_call ThunkSoundness.force defs (render j) (render major)) ->
  trace render D B rep defs major (P (branch (spine (map decode js))))
    (rose_branch js) (rose_branch js).
Proof.
  intros valid paths.
  pose (l := spine (map decode js)).
  pose (wrap := fun y => fun _ : fnode -> ZFSet => app (app (E 2) l) y).
  refine (sequence render D B rep defs major (Q l) _ (rose_run js) (rose_run js) wrap wrap _ _).
  - refine (trace_run render D B rep defs major decode call (E 1) rose_step Q
      rose_nil _ js valid paths).
    intros j rest x y hx hy.
    exact (rose_cons _ _ _ _ (trees_ok j) (lists_ok rest)
      (transpS (fun U => x ∈ U) (child_type j) hx) hy).
  - intros y hy. exact (returns _ _ _ _ _ _ _ _ (rose_node l y (lists_ok js) hy)).
Qed.

(** The equations of the lowered eliminator only have to hold on
    total typed assignments. The trace itself can run with a partial
    table. The two motives are independent throughout the conversion. *)
Theorem rose_lowered_trace major js
    (elim : (fnode -> ZFSet) -> ZFSet -> ZFSet)
    (nil_eq : forall r, typed_table D B r -> elim r nil_value ≡ E 1)
    (cons_eq : forall r, typed_table D B r -> forall j rest,
      elim r (cons_value (decode j) (spine (map decode rest))) ≡
      rose_step (decode j) (spine (map decode rest)) (r (call (decode j)))
        (elim r (spine (map decode rest)))) :
  (forall j, In j js -> D (call (decode j)) ∧ rep (call (decode j)) j) ->
  (forall j, In j js ->
    DirectListSoundness.block_call ThunkSoundness.force defs (render j) (render major)) ->
  let l := spine (map decode js) in
  trace render D B rep defs major (P (branch l)) (rose_branch js)
    (fun r => app (app (E 2) l) (elim r l)).
Proof.
  intros queries edges l.
  refine (trace_eq _ _ _ _ _ _ _ _ _ _ _ (rose_branch_trace _ _ queries edges)
    (fun _ => eqS_refl _) _).
  intros r total. unfold rose_branch.
  refine (fequal (app (app (E 2) l)) _). unfold l, rose_run.
  clear queries edges l. induction js as [|j rest induct].
  - exact (sym (nil_eq r total)).
  - refine (trans _ (sym (cons_eq r total j rest))).
    exact (fequal (rose_step (decode j) (spine (map decode rest)) (r (call (decode j)))) induct).
Qed.
End Rose.
End ModelRecursorFamily.
