(* Distributed under the terms of the MIT license. *)
(** Equations of closed PCUIC recursors at typed argument tuples. *)
From Stdlib Require Import ssreflect Bool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICReflect PCUICFixObligation PCUICSigmaCalculus.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint ModelSets ModelInterp ModelFix
  ModelNestedFix ModelNestedListFix ModelGuardedCalls RecursorFamily ModelRecursorFamily.

Module ModelClosedRecursor (Import Z : IZFU).
Include ModelRecursorFamily.ModelRecursorFamily Z.
Import L.
Set Default Goal Selector "!".

Fixpoint extend_args (E : nat -> ZFSet) (xs : list ZFSet) :=
  match xs with [] => E | x::rest => extend_args (scons x E) rest end.

Lemma tuple_apps t f xs :
  relprods #|xs| t -> uncn #|xs| t f (enc xs) ≡ apps f xs.
Proof.
  induction xs as [|x xs ih] in t,f |- *; [intros; reflexivity|].
  up_induct t. intro hr.
  destruct (relprods_S _ _ nu hr) as (na & s1 & s2 & A & B & -> & _ & rest).
  refine (trans (fequal2 (fun a z => uncn #|xs| B (app f a) z)
    (pfst_pair x (enc xs)) (psnd_pair x (enc xs))) _).
  exact (ih _ _ rest).
Qed.

Lemma tuple_context E xs : tenvn #|xs| E (enc xs) ≡ extend_args E xs.
Proof.
  induction xs as [|x xs ih] in E |- *; [reflexivity|].
  refine (trans (fequal2 (fun a z => tenvn #|xs| (scons a E) z)
    (pfst_pair x (enc xs)) (psnd_pair x (enc xs))) _).
  exact (ih _).
Qed.

(** A typed use supplies the inhabitant needed to unfold a singleton
    without postulating that its domain is globally inhabited. *)
Lemma unfold_at g v γ d x xs :
  let f := interp g v γ (tFix [d] 0) in
  headok g v γ (tFix [d] 0) ->
  f ∈ interp g v γ d.(dtype) ->
  relprods (S #|xs|) d.(dtype) ->
  enc (x::xs) ∈ dsetn g v (S #|xs|) d.(dtype) γ ->
  f ≡ interp g v (ctx_env 1 [f] γ) d.(dbody).
Proof.
  intros f hok. exact (fun _ _ _ => typed_singleton_unfold g v γ d hok).
Qed.


Lemma closed_apply g v γ d inner x xs :
  let f := interp g v γ (tFix [d] 0) in
  headok g v γ (tFix [d] 0) -> dom_ok g v γ [d] ->
  f ∈ interp g v γ d.(dtype) ->
  relprods (S #|xs|) d.(dtype) ->
  FixShape.strip_lambdas (S #|xs|) d.(dbody) = Some inner ->
  enc (x::xs) ∈ dsetn g v (S #|xs|) d.(dtype) γ ->
  apps f (x::xs) ≡ interp g v (extend_args (ctx_env 1 [f] γ) (x::xs)) inner.
Proof.
  intros f hok hdom hf hr strip args.
  have eq := unfold_at g v γ d x xs hok hf hr args.
  pose (E := ctx_env 1 [f] γ).
  assert (hb : dom_sem g v (S #|xs|) d.(dtype) γ E d.(dbody)).
  { refine (hdom [f] eq_refl _ 0 (S #|xs|) inner (le_n 1) strip hr).
    intros k hk. destruct k; [exact hf|cbn in hk; lia]. }
  refine (trans (sym (tuple_apps _ f (x::xs) hr)) _).
  refine (trans (fequal (fun h => uncn (S #|xs|) d.(dtype) h (enc (x::xs))) eq) _).
  refine (trans (uncn_lambdas g v _ _ _ _ _ E _ strip hr hb args) _).
  exact (fequal (fun e => interp g v e inner) (tuple_context E (x::xs))).
Qed.

(** Only erase annotations with no computational effect in [interp].
    In particular a propositional application cannot match a call. *)
Inductive pattern : Type :=
| Exact (t : term)
| Apply (f x : pattern)
| Bind (A b : pattern).

Definition varp i := Exact (tRel i).
Definition invoke f xs := fold_left Apply xs f.

Fixpoint matches (p : pattern) (t : term) : bool :=
  match p, t with
  | Exact a, _ => a == t
  | Apply f x, tApp _ _ s _ _ u w =>
      negb (Sort.is_propositional s) && matches f u && matches x w
  | Bind A b, tLambda _ _ s T _ u =>
      negb (Sort.is_propositional s) && matches A T && matches b u
  | _, _ => false
  end.

Fixpoint value g v γ p : ZFSet :=
  match p with
  | Exact a => interp g v γ a
  | Apply f x => app (value g v γ f) (value g v γ x)
  | Bind A b => lam (value g v γ A) (fun a => value g v (scons a γ) b)
  end.

Lemma matches_value g v γ p t :
  matches p t = true -> interp g v γ t ≡ value g v γ p.
Proof.
  induction p as [a|f ih x ix|A ia b ib] in γ,t |- *.
  - cbn [matches]. intro h. apply eqb_eq in h. now subst.
  - destruct t; try discriminate. cbn [matches].
    intros [[pr hf]%andb_true_iff hx]%andb_true_iff. apply negb_true_iff in pr.
    cbn [interp value]. rw pr. exact (fequal2 app (ih _ _ hf) (ix _ _ hx)).
  - destruct t; try discriminate. cbn [matches].
    intros [[pr ha]%andb_true_iff hb]%andb_true_iff. apply negb_true_iff in pr.
    cbn [interp value]. rw pr. refine (lam_ext _ _ _ _ (ia _ _ ha) _).
    intros a _. exact (ib _ _ hb).
Qed.

(** The two new fields are tail (#0) and head (#1). #2 is the old
    major. The recursive call passes the four fixed arguments unchanged. *)
Definition list_step_pattern :=
  invoke (varp 3) [varp 1; varp 0; invoke (varp 7) (map varp [6;5;4;3;0])].

Section ListRec.
Context (g : genv) (v : valuation) (γ : nat -> ZFSet)
  (d : def sort term) (ci : case_info) (p : predicate term)
  (z c : branch term).
Let f := interp g v γ (tFix [d] 0).
Let body := tCase ci p (tRel 0) [z;c].
Definition list_shape :=
  negb (Sort.is_propositional p.(psort)) &&
  (p.(pparams) == [tRel 4]) &&
  Nat.eqb #|z.(bcontext)| 0 && matches (varp 2) z.(bbody) &&
  Nat.eqb #|c.(bcontext)| 2 && matches list_step_pattern c.(bbody) &&
  Nat.eqb #|p.(pindices)| 0.

Context (typed : f ∈ interp g v γ d.(dtype))
  (hok : headok g v γ (tFix [d] 0)) (hdom : dom_ok g v γ [d])
  (rel : relprods 5 d.(dtype))
  (strip : FixShape.strip_lambdas 5 d.(dbody) = Some body)
  (shape : list_shape = true).
Definition eliminate A Q base cb l := apps f [A;Q;base;cb;l].
Definition list_args A Q base cb l :=
  enc [A;Q;base;cb;l] ∈ dsetn g v 5 d.(dtype) γ.

Lemma list_select A Q base cb l :
  list_args A Q base cb l ->
  let fs := g.(g_branch) ci.(ci_ind) 1 p.(puinst) v [A] [] l in
  let a := nth 1 fs ∅ in
  let tail := nth 0 fs ∅ in
  eliminate A Q base cb l ≡ case_sel l
    [base; apps cb [a;tail;eliminate A Q base cb tail]].
Proof.
  intros args fs a tail.
  refine (trans (closed_apply g v γ d body A [Q;base;cb;l] hok hdom typed rel strip args) _).
  have ok := shape. unfold list_shape in ok.
  apply andb_true_iff in ok as [ok inds]. apply Nat.eqb_eq, length_zero_iff_nil in inds.
  apply andb_true_iff in ok as [ok hc]. apply andb_true_iff in ok as [ok nc].
  apply andb_true_iff in ok as [ok hz]. apply andb_true_iff in ok as [ok nz].
  apply andb_true_iff in ok as [pr params].
  apply negb_true_iff in pr. apply eqb_eq in params. apply Nat.eqb_eq in nz,nc.
  unfold body. rw interp_tCase pr params inds. unfold case_val.
  cbn [mapi mapi_rec]. rw nz nc.
  refine (fequal (case_sel l) _).
  refine (fequal2 (@cons ZFSet) (matches_value _ _ _ _ _ hz) _).
  exact (fequal (fun y => [y]) (matches_value _ _ _ _ _ hc)).
Qed.

Theorem list_nil A Q base cb :
  list_args A Q base cb nil_value ->
  eliminate A Q base cb nil_value ≡ base.
Proof.
  intro args. refine (trans (list_select _ _ _ _ _ args) _).
  exact (case_sel_ctor 0 _ [_;_] ltac:(repeat constructor)).
Qed.

Theorem list_cons A Q base cb a l :
  list_args A Q base cb (cons_value a l) ->
  g.(g_branch) ci.(ci_ind) 1 p.(puinst) v [A] [] (cons_value a l) ≡ [l;a] ->
  eliminate A Q base cb (cons_value a l) ≡ apps cb [a;l;eliminate A Q base cb l].
Proof.
  intros args fields. refine (trans (list_select _ _ _ _ _ args) _).
  refine (trans (case_sel_ctor 1 _ [_;_] ltac:(constructor)) _).
  exact (fequal (fun fs => apps cb [nth 1 fs ∅; nth 0 fs ∅;
    eliminate A Q base cb (nth 0 fs ∅)]) fields).
Qed.
End ListRec.

(** A Rose argument tuple contains the two motives, four minors and
    the current tree. The lookup below is at the *whole* tuple. *)
Definition fixed (E : nat -> ZFSet) := [E 5; E 4; E 3; E 2; E 1; E 0].
Definition at_rose E a : fnode := (0, enc (fixed E ++ [a])).
Definition table_fun g v γ ty (r : fnode -> ZFSet) :=
  curn g v 7 ty γ (fun e => r (0,e)).

Lemma read_tree g v γ ty E r a :
  relprods 7 ty -> (at_rose E a).2 ∈ dsetn g v 7 ty γ ->
  apps (table_fun g v γ ty r) (fixed E ++ [a]) ≡ r (at_rose E a).
Proof.
  intros hr args.
  refine (trans (sym (tuple_apps ty _ (fixed E ++ [a]) hr)) _).
  exact (uncn_curn g v 7 ty γ (fun e => r (0,e)) _ hr args).
Qed.

Section Rose.
Context (g : genv) (v : valuation) (γ : nat -> ZFSet)
  (tree li : inductive) (tu lu : Instance.t) (E : nat -> ZFSet)
  (ty : term) (rel : relprods 7 ty).
Let A := tInd tree tu [].
Let T := tInd li lu [A].
Let trees := interp g v E A.
Let lists := interp g v E T.
Let Q l := app (E 4) l.
Let P a := app (E 5) a.
Let self r := table_fun g v γ ty r.

Definition callback r :=
  lam trees (fun a => lam lists (fun l => lam (Q l) (fun y =>
    rose_step E a l (apps (self r) (fixed E ++ [a])) y))).

Lemma callback_beta r a l y :
  a ∈ trees -> l ∈ lists -> y ∈ Q l ->
  (at_rose E a).2 ∈ dsetn g v 7 ty γ ->
  apps (callback r) [a;l;y] ≡ rose_step E a l (r (at_rose E a)) y.
Proof.
  intros ha hl hy args. unfold callback.
  refine (trans (fequal (fun h => app (app h l) y) (app_lam _ _ a ha)) _).
  refine (trans (fequal (fun h => app h y) (app_lam _ _ l hl)) _).
  refine (trans (app_lam _ _ y hy) _).
  exact (fequal (fun x => rose_step E a l x y) (read_tree g v γ ty E r a rel args)).
Qed.

Context (d : def sort term) (ci : case_info) (p : predicate term)
  (z c : branch term)
  (typed : interp g v γ (tFix [d] 0) ∈ interp g v γ d.(dtype))
  (hok : headok g v γ (tFix [d] 0)) (hdom : dom_ok g v γ [d])
  (list_rel : relprods 5 d.(dtype))
  (strip : FixShape.strip_lambdas 5 d.(dbody) = Some (tCase ci p (tRel 0) [z;c]))
  (shape : list_shape p z c = true)
  (fields : forall a l, g.(g_branch) ci.(ci_ind) 1 p.(puinst) v [trees] [] (cons_value a l) ≡ [l;a]).
Let eval_list r := eliminate g v γ d trees (E 4) (E 1) (callback r).
Let args r := list_args g v γ d trees (E 4) (E 1) (callback r).

Context (name ih : aname) (u : sort) (s : RecFamily.signature) (Δ : context)
  (aligned : BoundMinors.aligned s ty = Some Δ) (sat : sat_ass g v E Δ)
  (prefix : rose_prefix tree li tu lu name ih u Δ = true)
  (empty : g.(g_ctor) li 0 lu v [trees] ≡ nil_value)
  (cell : forall a l, g.(g_ctor) li 1 lu v [trees;a;l] ≡ cons_value a l)
  (child : forall a, a ∈ trees -> (at_rose E a).2 ∈ dsetn g v 7 ty γ)
  (members : forall l, all_in (fun a => a ∈ trees) l -> spine l ∈ lists).

(** Induction supplies the domain proof for the accumulator at every
    invocation. This argument never asserts that an arbitrary partial
    table can be used to call the list recursor. *)
Theorem callback_run r
    (reads : forall a, a ∈ trees -> r (at_rose E a) ∈ P a)
    (uses : forall l, l ∈ lists -> args r l) l :
  all_in (fun a => a ∈ trees) l ->
  eval_list r (spine l) ∈ Q (spine l) ∧
  eval_list r (spine l) ≡ run (at_rose E) (E 1) (rose_step E) r l.
Proof.
  induction l as [|a l ind]; intro hl.
  - have eq := list_nil g v γ d ci p z c typed hok hdom list_rel strip shape _ _ _ _
      (uses _ (members [] hl)).
    split; [|exact eq].
    exact (transpS (fun x => x ∈ Q nil_value) (sym eq)
      (rose_nil g v E tree li tu lu name ih u s ty Δ aligned sat prefix empty)).
  - destruct hl as [ha tail]. destruct (ind tail) as [hy ey].
    have eq := list_cons g v γ d ci p z c typed hok hdom list_rel strip shape
      trees (E 4) (E 1) (callback r) a (spine l)
      (uses _ (members (a::l) (mkAndS ha tail))) (fields _ _).
    have step := trans eq (callback_beta r a _ _ ha (members _ tail) hy (child a ha)).
    split.
    + refine (transpS (fun x => x ∈ Q (spine (a::l))) (sym step) _).
      exact (rose_cons g v E tree li tu lu name ih u s ty Δ aligned sat prefix cell
        _ _ _ _ ha (members _ tail) (reads _ ha) hy).
    + exact (trans step (fequal (rose_step E a (spine l) (r (at_rose E a))) ey)).
Qed.
End Rose.

(** The same domain list can be checked against a product telescope
    and a lambda telescope. [fits] is in application order. *)
Fixpoint fits g v γ (ts : list term) (xs : list ZFSet) : SProp :=
  match ts, xs with
  | [], [] => TrueS
  | t::ts, x::xs => x ∈ interp g v γ t ∧ fits g v (scons x γ) ts xs
  | _, _ => FalseS
  end.

Fixpoint products_match (ts : list term) (t : term) : bool :=
  match ts, t with
  | [], _ => true
  | A::ts, tProd _ _ s B C =>
      negb (Sort.is_propositional s) && (A == B) && products_match ts C
  | _, _ => false
  end.

Lemma fits_intro g v γ t ts xs :
  products_match ts t = true -> fits g v γ ts xs ->
  enc xs ∈ dsetn g v #|ts| t γ.
Proof.
  induction ts as [|A ts ih] in γ,t,xs |- *; destruct xs as [|x xs].
  - intros. exact empty_in_oneS.
  - intros _ bad. destruct bad.
  - intros _ bad. destruct bad.
  - destruct t; try discriminate. cbn [products_match].
    intros [[pr eq]%andb_true_iff rest]%andb_true_iff [hx tail].
    apply negb_true_iff in pr. apply eqb_eq in eq. subst A.
    exact (pair_in_dsetn g v _ _ _ _ _ _ _ _ _ pr hx (ih _ _ _ rest tail)).
Qed.

Lemma fits_inv g v γ t ts e :
  products_match ts t = true -> e ∈ dsetn g v #|ts| t γ ->
  e ≡ enc (dec #|ts| e) ∧ fits g v γ ts (dec #|ts| e).
Proof.
  induction ts as [|A ts ih] in γ,t,e |- *.
  - intros _ he. split; [now apply in_oneS|exact ttS].
  - destruct t; try discriminate. cbn [products_match].
    intros [[pr eq]%andb_true_iff rest]%andb_true_iff he.
    apply negb_true_iff in pr. apply eqb_eq in eq. subst A.
    apply (in_dsetn_prod _ _ _ _ _ _ _ _ _ _ pr) in he.
    destruct he as [x [hx [r [hr er]]]]. destruct (sym er).
    destruct (ih _ _ _ rest hr) as [eq ok].
    refine (transp2S (fun a z =>
      ⟨x;r⟩ ≡ enc (a::dec #|ts| z) ∧ fits g v γ (t1::ts) (a::dec #|ts| z))
      (sym (pfst_pair x r)) (sym (psnd_pair x r)) _).
    exact (mkAndS (fequal (fun z => ⟨x;z⟩) eq) (mkAndS hx ok)).
Qed.

Fixpoint binders (ts : list term) (b : pattern) : pattern :=
  match ts with [] => b | A::ts => Bind (Exact A) (binders ts b) end.

(** The inlined helper receives the same prefix under extra binders.
    Only the most recent [n] arguments can occur in the next domain. *)
Fixpoint scoped n (ts : list term) : bool :=
  match ts with
  | [] => true
  | A::ts => wfm (fun _ => true) n A && scoped (S n) ts
  end.

Lemma binders_beta g v γ E n ts xs b :
  scoped n ts = true -> (forall i, i < n -> γ i ≡ E i) ->
  fits g v γ ts xs ->
  apps (value g v E (binders ts b)) xs ≡ value g v (extend_args E xs) b.
Proof.
  induction ts as [|A ts ih] in n,γ,E,xs |- *; destruct xs as [|x xs].
  - reflexivity.
  - intros _ _ bad. destruct bad.
  - intros _ _ bad. destruct bad.
  - cbn [scoped]. intros [closed rest]%andb_true_iff e [hx ok].
    have he := transpS (fun X => x ∈ X) (interp_closed g v n A γ E _ closed e) hx.
    refine (trans (fequal (fun f => apps f xs) (app_lam _ _ x he)) _).
    refine (ih (scons x γ) (scons x E) (S n) xs rest _ ok).
    intros [|i] lt; [reflexivity|]. apply e. lia.
Qed.

Lemma fits_sat g v γ (Δ : context) xs :
  fits g v γ (map decl_type (List.rev Δ)) xs ->
  All (fun d => d.(decl_body) = None) Δ ->
  sat_ass g v (extend_args γ xs) Δ.
Proof.
  assert (aux : forall ds γ xs acc, fits g v γ (map decl_type ds) xs ->
    All (fun d => d.(decl_body) = None) ds -> sat_ass g v γ acc ->
    sat_ass g v (extend_args γ xs) (List.rev ds ++ acc)).
  { clear. induction ds as [|d ds ih]; intros γ [|x xs] acc ok ass h.
    - exact h.
    - destruct ok.
    - destruct ok.
    - destruct ok as [hx rest]. inversion ass as [|? ? e restass]; subst.
      cbn [List.rev]. rw -List.app_assoc.
      refine (ih (scons x γ) xs (d::acc) rest restass _).
      cbn [sat_ass]. rw e. now split. }
  intros ok ass. have h := aux _ _ _ [] ok ltac:(now apply All_rev) ttS.
  now rw List.rev_involutive List.app_nil_r in h.
Qed.

(** The auxiliary is inlined under the Rose major and its list field.
    Its seven lambdas are still present after ordered closure. Under
    the three callback binders #18 denotes the enclosing fixpoint:
    7 outer arguments + 1 field + 7 helper arguments + 3 callback arguments. *)
Definition helper_call A T rect :=
  let read := invoke (varp 18) (map varp [9;8;7;6;5;4;2]) in
  let step := invoke (varp 4) [varp 2;varp 1;read;varp 0] in
  let cb := Bind (Exact A) (Bind (Exact T) (Bind (Apply (varp 7) (varp 0)) step)) in
  invoke (Exact rect) [Exact A;varp 5;varp 2;cb;varp 0].

Definition node_pattern domains A T rect :=
  let helper := binders (domains ++ [T]) (helper_call A T rect) in
  invoke (varp 4) [varp 0;invoke helper (map varp [7;6;5;4;3;2;0])].

Definition node_value l := ⟨tag 1; enc [l]⟩.
Section ClosedBranch.
Context (g : genv) (v : valuation) (γ : nat -> ZFSet)
  (tree li : inductive) (tu lu : Instance.t) (ty : term) (rect : term)
  (domains : list term).
Let A := tInd tree tu [].
Let T := tInd li lu [A].
Context (sc : scoped 0 (domains ++ [T]) = true).
Let branch_env E r major l := ctx_env 1 [l] (scons major
  (extend_args (ctx_env 1 [table_fun g v γ ty r] γ) (fixed E))).
Lemma helper_beta E r l :
  fits g v γ (domains ++ [T]) (fixed E ++ [l]) ->
  let env := branch_env E r (node_value l) l in
  value g v env (node_pattern domains A T rect) ≡
    app (app (E 2) l) (apps (interp g v (extend_args env (fixed E ++ [l])) rect)
      [interp g v E A;E 4;E 1;callback g v γ tree li tu lu E ty r;l]).
Proof.
  intros ok env. refine (fequal (app (app (E 2) l)) _).
  exact (binders_beta g v γ env 0 _ _ (helper_call A T rect) sc
    ltac:(intros i lt; lia) ok).
Qed.
End ClosedBranch.

Definition rose_induction (trees : ZFSet) :=
  forall X : ZFSet -> SProp, X nil_value ->
    (forall xs, all_in (fun a => a ∈ trees ∧ X a) xs -> X (node_value (spine xs))) ->
    forall a, a ∈ trees -> X a.

Definition partial_branch E l r :=
  app (app (E 2) l) (fold (at_rose E) (E 1) (rose_step E) r l).
Definition partial_case (E : nat -> ZFSet) a r :=
  case_sel a [E 3;partial_branch E (pfst (psnd a)) r].
Definition partial_step γ (t : fnode) r :=
  let env := tenvn 7 γ t.2 in
  partial_case (fun i => env (S i)) (env 0) r.

Lemma partial_at γ E a r :
  partial_step γ (at_rose E a) r ≡ partial_case E a r.
Proof.
  exact (fequal (fun env : nat -> ZFSet =>
    partial_case (fun i => env (S i)) (env 0) r)
    (tuple_context γ (fixed E ++ [a]))).
Qed.

Lemma partial_node γ E l r :
  partial_step γ (at_rose E (node_value l)) r ≡ partial_branch E l r.
Proof.
  refine (trans (partial_at γ E _ r) _).
  refine (trans (case_sel_ctor 1 _ [_;_] ltac:(constructor)) _).
  exact (fequal (fun x => partial_branch E x r)
    (trans (fequal pfst (psnd_pair _ _)) (pfst_pair l ∅))).
Qed.


Lemma lambda_typed g v γ na sa sb A C f :
  Sort.is_propositional sb = false -> headok g v γ (tProd na sa sb A C) ->
  (∀ x ∈ interp g v γ A, f x ∈ interp g v (scons x γ) C) ->
  lam (interp g v γ A) f ∈ interp g v γ (tProd na sa sb A C).
Proof.
  intros pr _ hf. rw interp_prod_rel; [exact pr|].
  exact (InformativeProducts.lam_in_pi _ _ _ hf).
Qed.

(** Locate the domain of the next parameter after supplying a prefix. *)
Lemma next_domain g v γ t ts xs A rest :
  products_match (ts ++ A::rest) t = true -> headok g v γ t ->
  fits g v γ ts xs -> headok g v (extend_args γ xs) A.
Proof.
  induction ts as [|B ts ih] in γ,t,xs |- *; destruct xs as [|x xs];
    try solve [intros _ _ bad; destruct bad].
  - destruct t; try discriminate. cbn [products_match].
    intros [[_ eq]%andb_true_iff _]%andb_true_iff [ok _] _.
    apply eqb_eq in eq. now subst.
  - destruct t; try discriminate. cbn [products_match].
    intros [[_ eq]%andb_true_iff more]%andb_true_iff [_ ok] [hx tail].
    apply eqb_eq in eq. subst B. exact (ih _ _ _ more (sndS (ok x hx)) tail).
Qed.

Section ListDomains.
Context (li : inductive) (lu : Instance.t) (name ih : aname) (u : sort).
Let ls i := tInd li lu [tRel i].
Let ask i j x := tApp name Sort.type0 (Sort.super u) (ls j) (tSort u) (tRel i) x.
Definition list_motive X := tProd name Sort.type0 (Sort.super u) X (tSort u).
Definition list_base := ask 0 1 (tConstruct li 0 lu [tRel 1]).
Definition list_accumulator :=
  tProd ih u u (ask 3 4 (tRel 0))
    (ask 4 5 (tConstruct li 1 lu [tRel 5;tRel 2;tRel 1])).
Definition list_callback :=
  tProd name Sort.type0 u (tRel 2) (tProd name Sort.type0 u (ls 3) list_accumulator).
Definition list_domains level :=
  [tSort level;list_motive (ls 0);list_base;list_callback;ls 3].
End ListDomains.

Section Outer.
Context (g : genv) (v : valuation) (γ : nat -> ZFSet)
  (tree li : inductive) (tu lu : Instance.t)
  (kn : kername) (ui : Instance.t)
  (domains : list term) (outer : def sort term)
  (ci : case_info) (p : predicate term) (z c : branch term).
Let A := tInd tree tu [].
Let T := tInd li lu [A].
Let rect := tConst kn ui.
Let ty := outer.(dtype).
Let inner := tCase ci p (tRel 0) [z;c].
Let actual := fstep g v γ [outer] (fun _ => 7) (fun _ => inner).
Let D := fnodes g v γ [outer] (fun _ => 7).
Let B := fconcl g v γ [outer] (fun _ => 7).

Definition outer_shape :=
  negb (Sort.is_propositional p.(psort)) &&
  Nat.eqb #|p.(pparams)| 0 &&
  Nat.eqb #|z.(bcontext)| 0 && matches (varp 4) z.(bbody) &&
  Nat.eqb #|c.(bcontext)| 1 &&
  matches (node_pattern domains A T rect) c.(bbody) &&
  Nat.eqb #|p.(pindices)| 0.

Context (shape : outer_shape = true)
  (sc : scoped 0 (domains ++ [T]) = true)
  (fields : forall l, g.(g_branch) ci.(ci_ind) 1 p.(puinst) v [] [] (node_value l) ≡ [l])
  (result : matches (Apply (varp 6) (varp 0)) (dconcln 7 ty) = true).

Lemma result_at E a : B (at_rose E a) ≡ app (E 5) a.
Proof.
  refine (trans (fequal (fun env => interp g v env (dconcln 7 ty))
    (tuple_context γ (fixed E ++ [a]))) _).
  exact (matches_value _ _ _ _ _ result).
Qed.

Let env E a r := extend_args (ctx_env 1 [table_fun g v γ ty r] γ) (fixed E ++ [a]).
Let arm E a r fs := value g v (ctx_env 1 fs (env E a r)) (node_pattern domains A T rect).
Lemma outer_select E a r :
  actual (at_rose E a) r ≡ case_sel a
    [E 3;arm E a r (g.(g_branch) ci.(ci_ind) 1 p.(puinst) v [] [] a)].
Proof.
  refine (trans (fequal (fun e => interp g v e inner)
    (tuple_context (ctx_env 1 [table_fun g v γ ty r] γ) (fixed E ++ [a]))) _).
  have ok := shape. unfold outer_shape in ok.
  apply andb_true_iff in ok as [ok inds]. apply Nat.eqb_eq, length_zero_iff_nil in inds.
  apply andb_true_iff in ok as [ok hc]. apply andb_true_iff in ok as [ok nc].
  apply andb_true_iff in ok as [ok hz]. apply andb_true_iff in ok as [ok nz].
  apply andb_true_iff in ok as [pr params]. apply negb_true_iff in pr.
  apply Nat.eqb_eq in params,nz,nc. apply length_zero_iff_nil in params.
  unfold inner. rw interp_tCase pr params inds. unfold case_val.
  cbn [mapi mapi_rec]. rw nz nc.
  refine (fequal (case_sel a) _).
  refine (fequal2 (@cons ZFSet) (matches_value _ _ _ _ _ hz) _).
  exact (fequal (fun y => [y]) (matches_value _ _ _ _ _ hc)).
Qed.

Lemma outer_leaf E r : actual (at_rose E nil_value) r ≡ E 3.
Proof.
  refine (trans (outer_select _ _ _) _).
  exact (case_sel_ctor 0 _ [_;_] ltac:(repeat constructor)).
Qed.

Lemma outer_node E l r :
  fits g v γ (domains ++ [T]) (fixed E ++ [l]) ->
  actual (at_rose E (node_value l)) r ≡
  app (app (E 2) l) (apps (g.(g_const) kn ui v)
    [interp g v E A;E 4;E 1;callback g v γ tree li tu lu E ty r;l]).
Proof.
  intro ok. refine (trans (outer_select _ _ _) _).
  refine (trans (case_sel_ctor 1 _ [_;_] ltac:(constructor)) _).
  refine (trans (fequal (arm E (node_value l) r) (fields l)) _).
  exact (helper_beta g v γ tree li tu lu ty rect domains sc E r l ok).
Qed.

Let trees := interp g v γ A.
Let lists := interp g v γ T.
Context (len : #|domains| = 6)
  (prod : products_match (domains ++ [A]) ty = true)
  (rel : relprods 7 ty)
  (name ih : aname) (u : sort) (s : RecFamily.signature) (Δ : context)
  (aligned : BoundMinors.aligned s ty = Some Δ)
  (doms : domains = map decl_type (List.rev Δ))
  (prefix : rose_prefix tree li tu lu name ih u Δ = true)
  (empty : g.(g_ctor) li 0 lu v [trees] ≡ nil_value)
  (cell : forall a l, g.(g_ctor) li 1 lu v [trees;a;l] ≡ cons_value a l)
  (leaf : g.(g_ctor) tree 0 tu v [] ≡ nil_value)
  (node : forall l, g.(g_ctor) tree 1 tu v [l] ≡ node_value l)
  (members : forall l, all_in (fun a => a ∈ trees) l -> spine l ∈ lists)
  (ind : rose_induction trees).

Lemma fits_snoc E U a :
  fits g v γ domains (fixed E) -> a ∈ interp g v (extend_args γ (fixed E)) U ->
  fits g v γ (domains ++ [U]) (fixed E ++ [a]).
Proof.
  generalize (fixed E). clear. induction domains as [|t ts ih] in γ |- *;
    intros [|x xs] ok ha; try solve [destruct ok].
  - exact (mkAndS ha ttS).
  - exact (mkAndS (fstS ok) (ih (scons x γ) xs (sndS ok) ha)).
Qed.

Lemma in_domain E a : fits g v γ domains (fixed E) -> a ∈ trees -> D (at_rose E a).
Proof.
  intros ok ha. have h := fits_intro g v γ _ _ _ prod (fits_snoc E A a ok ha).
  rw length_app len in h. exact h.
Qed.

Lemma at_arguments (W : fnode -> SProp)
    (step : forall E, fits g v γ domains (fixed E) -> sat_ass g v E Δ ->
      forall a, a ∈ trees -> W (at_rose E a)) t :
  D t -> W t.
Proof.
  destruct t as [[|k] e]; [|intros bad; destruct bad].
  intro he. change (e ∈ dsetn g v 7 ty γ) in he.
  have n : #|domains ++ [A]| = 7 by now rw length_app len.
  rw -n in he. destruct (fits_inv g v γ _ _ _ prod he) as [eq ok].
  rw n in eq,ok. refine (transpS (fun z => W (0,z)) (sym eq) _).
  destruct (BoundMinors.aligned_spec _ _ _ aligned) as [_ [ass _]].
  pose (xs := firstn 6 (dec 7 e)).
  pose (E := extend_args γ xs).
  assert (split : fits g v γ domains xs ∧ nth 6 (dec 7 e) ∅ ∈ trees).
  { clear -ok len. destruct domains as [|a [|b [|c [|d [|f [|h [|i rest]]]]]]]; try discriminate.
    destruct ok as [p0 [p1 [p2 [p3 [p4 [p5 [ha _]]]]]]].
    repeat split; assumption. }
  destruct split as [hx ha].
  refine (step E hx _ _ ha). refine (fits_sat _ _ _ _ xs _ ass).
  now rw -doms.
Qed.

Let X := nested_lfp (determined D B (partial_step γ)).

Lemma cover t : D t -> X t.
Proof.
  refine (at_arguments X _ t). intros E ok sat a ha.
  pose (P := fun a => app (E 5) a).
  pose (Q := fun l => app (E 4) l).
  have base := rose_nil g v E tree li tu lu name ih u s ty Δ aligned sat prefix empty.
  refine (ind (fun a => a ∈ trees -> X (at_rose E a)) _ _ a ha ha).
  - intro h. apply (nested_lfp_closed _ (determined_mono D B (partial_step γ))).
    split; [exact (in_domain E _ ok h)|]. intros r r' _.
    assert (eq : forall r, partial_step γ (at_rose E nil_value) r ≡ E 3).
    { intro f. refine (trans (partial_at _ _ _ _) _).
      exact (case_sel_ctor 0 _ [_;_] ltac:(repeat constructor)). }
    split; [|exact (trans (eq r) (sym (eq r')))].
    refine (transp2S (fun x Y => x ∈ Y) (sym (eq r)) (sym (result_at _ _)) _).
    exact (transpS (fun x => E 3 ∈ P x) leaf
      (rose_leaf g v E tree li tu lu name ih u s ty Δ aligned sat prefix)).
  - intros xs children hx. apply (nested_lfp_closed _ (determined_mono D B (partial_step γ))).
    split; [exact (in_domain E _ ok hx)|]. intros r r' local.
    assert (payloads : all_in (fun a => a ∈ trees ∧ r (at_rose E a) ∈ B (at_rose E a) ∧
        r (at_rose E a) ≡ r' (at_rose E a)) xs).
    { clear hx. induction xs as [|b xs rec]; [exact ttS|].
      destruct children as [[hb small] rest]. destruct (local _ (small hb)) as [typed eq].
      exact (mkAndS (mkAndS hb (mkAndS typed eq)) (rec rest)). }
    assert (step : forall a xs x y, a ∈ trees -> all_in (fun a => a ∈ trees) xs ->
        x ∈ P a -> y ∈ Q (spine xs) -> rose_step E a (spine xs) x y ∈ Q (cons_value a (spine xs))).
    { intros b l x y hb hl. exact (rose_cons g v E tree li tu lu name ih u s ty Δ aligned sat prefix cell
        _ _ _ _ hb (members _ hl)). }
    destruct (run_local (at_rose E) (E 1) (rose_step E) trees (fun t => B t) Q base
      ltac:(intros b l x y hb hl hx' hy; exact (step _ _ _ _ hb hl
        (transpS (fun Y => x ∈ Y) (result_at E b) hx') hy)) r r' xs payloads)
      as [hl [hy ey]].
    pose (wrap := app (app (E 2) (spine xs))).
    have eq := fun r => trans (partial_node γ E (spine xs) r)
      (fequal wrap (fold_spine _ _ _ r xs)).
    split; [|exact (trans (eq r) (trans (fequal wrap ey) (sym (eq r'))))].
    refine (transp2S (fun x Y => x ∈ Y) (sym (eq r)) (sym (result_at _ _)) _).
    exact (transpS (fun x => wrap (run (at_rose E) (E 1) (rose_step E) r xs) ∈ P x) (node (spine xs))
      (rose_node g v E tree li tu lu name ih u s ty Δ aligned sat prefix _ _ (members _ hl) hy)).
Qed.

Context (d : def sort term) (lc : case_info) (lp : predicate term)
  (lz ls : branch term) (level : sort)
  (relevant : Sort.is_propositional u = false)
  (small : trees ∈ interp_sort v level)
  (motive : has_type_at Δ 4 (list_motive name u T) = true)
  (params : products_match (list_domains li lu name ih u level) d.(dtype) = true)
  (sorts : headok g v γ d.(dtype)).

Let cb E r := callback g v γ tree li tu lu E ty r.
Let three := [tSort level;list_motive name u (tInd li lu [tRel 0]);list_base li lu name u].
Let step_type := list_callback li lu name ih u.

Lemma callback_args E r :
  fits g v γ domains (fixed E) -> sat_ass g v E Δ ->
  (forall a, a ∈ trees -> r (at_rose E a) ∈ app (E 5) a) ->
  forall l, l ∈ lists -> list_args g v γ d trees (E 4) (E 1) (cb E r) l.
Proof.
  intros ok sat reads l hl.
  assert (sup : Sort.is_propositional (Sort.super u) = false) by (destruct u; reflexivity).
  assert (start : fits g v γ three [trees;E 4;E 1]).
  { split; [exact small|]. split; [exact (prefix_at g v E s ty Δ aligned sat _ _ motive)|].
    split; [|exact ttS]. unfold list_base. cbn [interp]. rw sup.
    exact (transpS (fun x => E 1 ∈ app (E 4) x) (sym empty)
      (rose_nil g v E tree li tu lu name ih u s ty Δ aligned sat prefix empty)). }
  have hk := next_domain g v γ _ three _ step_type [tInd li lu [tRel 3]] params sorts start.
  refine (fits_intro g v γ _ _ [trees;E 4;E 1;cb E r;l] params _).
  destruct start as [ta [tq [tz _]]].
  refine (mkAndS ta (mkAndS tq (mkAndS tz (mkAndS _ (mkAndS hl ttS))))).
  refine (lambda_typed _ _ _ _ _ _ _ _ _ relevant hk _). intros a ha.
  pose proof (sndS (sndS hk a ha)) as hk'.
  refine (lambda_typed g v (scons a (extend_args γ [trees;E 4;E 1]))
    name Sort.type0 u (tInd li lu [tRel 3])
    (list_accumulator li lu name ih u) _ relevant hk' _). intros t ht.
  unfold cb, callback, list_accumulator. cbn [interp]. rw relevant sup.
  apply InformativeProducts.lam_in_pi. intros y hy.
  pose (x := apps (table_fun g v γ ty r) (fixed E ++ [a])).
  refine (transpS (fun z => rose_step E a t x y ∈ app (E 4) z) (sym (cell a t)) _).
  refine (rose_cons g v E tree li tu lu name ih u s ty Δ aligned sat prefix
    cell a t x y ha ht _ hy).
  exact (transpS (fun x => x ∈ app (E 5) a)
    (sym (read_tree g v γ ty E r a rel (in_domain E a ok ha))) (reads _ ha)).
Qed.

Context (delta : g.(g_const) kn ui v ≡ interp g v γ (tFix [d] 0))
  (typed : interp g v γ (tFix [d] 0) ∈ interp g v γ d.(dtype))
  (hok : headok g v γ (tFix [d] 0)) (hdom : dom_ok g v γ [d])
  (list_rel : relprods 5 d.(dtype))
  (strip : FixShape.strip_lambdas 5 d.(dbody) = Some (tCase lc lp (tRel 0) [lz;ls]))
  (list_ok : list_shape lp lz ls = true)
  (list_fields : forall a l,
    g.(g_branch) lc.(ci_ind) 1 lp.(puinst) v [trees] [] (cons_value a l) ≡ [l;a]).

Lemma agreement r (total : forall t, D t -> r t ∈ B t) t :
  D t -> partial_step γ t r ≡ actual t r.
Proof.
  refine (at_arguments (fun t => partial_step γ t r ≡ actual t r) _ t).
  intros E ok sat a ha.
  refine (ind (fun a => partial_step γ (at_rose E a) r ≡ actual (at_rose E a) r) _ _ a ha).
  - refine (trans (partial_at _ _ _ _) _).
    exact (trans (case_sel_ctor 0 _ [_;_] ltac:(repeat constructor)) (sym (outer_leaf _ _))).
  - intros xs children.
    assert (inside : all_in (fun a => a ∈ trees) xs).
    { induction xs as [|b xs rec]; [exact ttS|].
      exact (mkAndS (fstS (fstS children)) (rec (sndS children))). }
    assert (reads : forall a, a ∈ trees -> r (at_rose E a) ∈ app (E 5) a).
    { intros b hb. exact (transpS (fun Y => r (at_rose E b) ∈ Y) (result_at E b)
        (total _ (in_domain E b ok hb))). }
    have computes := sndS (callback_run g v γ tree li tu lu E ty rel
      d lc lp lz ls typed hok hdom list_rel strip list_ok list_fields name ih u s Δ
      aligned sat prefix empty cell (fun b hb => in_domain E b ok hb)
      members r reads (callback_args E r ok sat reads) xs inside).
    refine (trans (partial_node γ E (spine xs) r) _).
    refine (trans _ (sym (outer_node E (spine xs) r (fits_snoc E T _ ok (members xs inside))))).
    refine (fequal (app (app (E 2) (spine xs))) _).
    refine (trans (fold_spine _ _ _ _ _) (trans (sym computes) _)).
    exact (fequal (fun f => apps f [trees;E 4;E 1;cb E r;spine xs]) (sym delta)).
Qed.

(** The ordinary typing induction supplies [body] and [ok]. In
    particular no extra typing of an open recursive call on a partial
    table, nor a computation equation for the callback, is assumed. *)
Theorem rose_fix_headok
  (outer_strip : FixShape.strip_lambdas 7 outer.(dbody) = Some inner)
  (ok : headok g v γ ty)
  (dom : dom_ok g v γ [outer])
  (body : forall f, f ∈ interp g v γ ty ->
    interp g v (ctx_env 1 [f] γ) outer.(dbody) ∈ interp g v γ ty) :
  headok g v γ (tFix [outer] 0).
Proof.
  refine (fix_sol_nested g v γ [outer] (fun _ => 7) _ (fun _ => inner)
    (partial_step γ) _ _ _ dom cover agreement).
  - intros [|f [|h rest]] size fs [|k] hk; try discriminate; try solve [cbn in hk; lia].
    exact (body f (fs 0 hk)).
  - intros [|k] hk; [exact rel|cbn in hk; lia].
  - intros [|k] hk; [exact outer_strip|cbn in hk; lia].
  - intros [|k] hk; [exact ok|cbn in hk; lia].
Qed.
End Outer.

Lemma products_rel ts t : products_match ts t = true -> relprods #|ts| t.
Proof.
  induction ts as [|A ts ih] in t |- *; [reflexivity|].
  destruct t; try discriminate. cbn [products_match].
  intros [[pr _]%andb_true_iff ok]%andb_true_iff. apply andb_true_iff. now split; [|apply ih].
Qed.

Definition case_matches n (d : def sort term) (i : inductive) (ui : Instance.t)
  (test : predicate term -> branch term -> branch term -> bool) :=
  match FixShape.strip_lambdas n d.(dbody) with
  | Some (tCase ci p (tRel 0) [z;c]) =>
    (ci.(ci_ind) == i) && (p.(puinst) == ui) && test p z c
  | _ => false
  end.

Lemma case_matches_spec n d i ui test :
  case_matches n d i ui test = true ->
  ∑ ci p z c, (FixShape.strip_lambdas n d.(dbody) = Some (tCase ci p (tRel 0) [z;c]) ×
    ci.(ci_ind) = i × p.(puinst) = ui × test p z c = true)%type.
Proof.
  unfold case_matches. destruct (FixShape.strip_lambdas _ _) as [t|]; [|discriminate].
  destruct t; try discriminate. destruct t; try discriminate.
  destruct n0; try discriminate.
  match goal with bs : list (branch term) |- _ => destruct bs as [|z [|c [|x l]]] end;
    try discriminate.
  intros [[id un]%andb_true_iff ok]%andb_true_iff. apply eqb_eq in id,un.
  do 4 eexists. split; [reflexivity|]. now split; [|split].
Qed.

Section Check.
Context (tree li : inductive) (tu lu : Instance.t) (kn : kername) (ui : Instance.t)
  (name ih : aname) (u level : sort) (s : RecFamily.signature)
  (outer d : def sort term).
Let A := tInd tree tu [].
Let T := tInd li lu [A].

(** The two checks inspect the actual bodies, including the reference to
    the list constant. The signature is used only after alignment. *)
Definition rose_check :=
  match BoundMinors.aligned s outer.(dtype) with
  | None => false
  | Some Δ =>
    let domains := map decl_type (List.rev Δ) in
    Nat.eqb #|domains| 6 &&
    scoped 0 (domains ++ [T]) &&
    negb (Sort.is_propositional u) &&
    rose_prefix tree li tu lu name ih u Δ &&
    has_type_at Δ 4 (list_motive name u T) &&
    products_match (domains ++ [A]) outer.(dtype) &&
    matches (Apply (varp 6) (varp 0)) (dconcln 7 outer.(dtype)) &&
    products_match (list_domains li lu name ih u level) d.(dtype) &&
    case_matches 7 outer tree tu (outer_shape tree li tu lu kn ui domains) &&
    case_matches 5 d li lu list_shape
  end.

(** These are facts about the inductives and the previously checked
    constant. None refers to the outer fixpoint or its recursive calls. *)
Definition rose_environment g v γ :=
  let trees := interp g v γ A in
  trees ∈ interp_sort v level ∧
  g.(g_ctor) li 0 lu v [trees] ≡ nil_value ∧
  (forall a t, g.(g_ctor) li 1 lu v [trees;a;t] ≡ cons_value a t) ∧
  g.(g_ctor) tree 0 tu v [] ≡ nil_value ∧
  (forall t, g.(g_ctor) tree 1 tu v [t] ≡ node_value t) ∧
  (forall t, g.(g_branch) tree 1 tu v [] [] (node_value t) ≡ [t]) ∧
  (forall a t, g.(g_branch) li 1 lu v [trees] [] (cons_value a t) ≡ [t;a]) ∧
  (forall xs, all_in (fun a => a ∈ trees) xs -> spine xs ∈ interp g v γ T) ∧
  rose_induction trees ∧
  headok g v γ d.(dtype) ∧
  g.(g_const) kn ui v ≡ interp g v γ (tFix [d] 0) ∧
  interp g v γ (tFix [d] 0) ∈ interp g v γ d.(dtype) ∧
  headok g v γ (tFix [d] 0) ∧
  dom_ok g v γ [d].

Lemma checked_headok g v γ :
  rose_check = true -> rose_environment g v γ ->
  headok g v γ outer.(dtype) ->
  dom_ok g v γ [outer] ->
  (forall f, f ∈ interp g v γ outer.(dtype) ->
    interp g v (ctx_env 1 [f] γ) outer.(dbody) ∈ interp g v γ outer.(dtype)) ->
  headok g v γ (tFix [outer] 0).
Proof.
  unfold rose_check. destruct (BoundMinors.aligned _ _) as [Δ|] eqn:al; [|discriminate].
  intro ok. apply andb_true_iff in ok as [ok lst]. apply andb_true_iff in ok as [ok out].
  apply andb_true_iff in ok as [ok pars]. apply andb_true_iff in ok as [ok res].
  apply andb_true_iff in ok as [ok prods]. apply andb_true_iff in ok as [ok mot].
  apply andb_true_iff in ok as [ok pref]. apply andb_true_iff in ok as [ok pr].
  apply andb_true_iff in ok as [len sc]. apply negb_true_iff in pr. apply Nat.eqb_eq in len.
  destruct (case_matches_spec _ _ _ _ _ lst) as (lc & lp & lz & ls & strip & lid & lun & lok).
  destruct (case_matches_spec _ _ _ _ _ out) as (ci & p & z & c & body & id & un & shape).
  intros [small [empty [cell [leaf [node [field [fields [members [ind [sorts [delta [typed [hok hdom]]]]]]]]]]]]].
  have rel := products_rel _ _ prods. rw length_app len in rel.
  refine (rose_fix_headok g v γ tree li tu lu kn ui _ outer ci p z c shape sc _
    res len prods rel name ih u s Δ al eq_refl pref empty cell leaf node members ind
    d lc lp lz ls level pr small mot pars sorts delta typed hok hdom (products_rel _ _ pars)
    strip lok _ body).
  - now rw id un.
  - now rw lid lun.
Qed.

Theorem rose_hfix (Σ : global_env_ext) (g : genv) (Γ : context)
    (R : context -> term -> term -> Type) :
  let P := Prop_local_conj R (Pty Σ g) in
  rose_check = true ->
  All (on_def_type (lift_typing1 P) Γ) [outer] ->
  All (on_def_body (lift_typing1 P) (fix_context [outer]) Γ) [outer] ->
  (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
    rose_environment g v γ) ->
  (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
    dom_ok g v γ [outer]) ->
  Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
    exS (list ZFSet) (uniqueS (fix_sol 1 (fix_tys g v γ [outer]) (fix_bods g v γ [outer])))).
Proof.
  intros P checked types bodies env dom. constructor. intros v γ hv hγ.
  refine (checked_headok g v γ checked (env v γ hv hγ)
    (ordinary_fix_headok Σ g R Γ [outer] types v γ hv hγ 0 ltac:(constructor))
    (dom v γ hv hγ) _).
  intros f hf. refine (ordinary_fix_bodies Σ g R Γ [outer] bodies v γ hv hγ
    [f] eq_refl _ 0 ltac:(constructor)).
  intros [|k] hk; [exact hf|cbn in hk; lia].
Qed.
End Check.
End ModelClosedRecursor.
