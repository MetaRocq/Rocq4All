(* Distributed under the terms of the MIT license. *)
(** * PartialLazy.v — rocq-partial's [orec] with deferred calls (WP-U7a, [LAZY_URP_NOFUEL.md] §1.1)

    A copy of [Partial.PFix]'s [Section Fix] (and of the checker's
    [SafeChecker.PartialFixpoint] / [PartialFixpointGraph]) for the call
    trees [lorec A B C], which have one more node than [orec]:

    - [o_lazy m x k]: "call [x] later": the continuation receives a
      suspension [Thunk.thunk (B x)] of the call's result.  Interpreted by
      [orec_inst] as [k (Thunk.delay (fun _ => (r x _ _)∙1))], i.e. once
      extracted [k (lazy (fix_F x))]: il2's [Thunk.delay] as a node of the
      call tree.
    - [o_tail x e] (WP-U8perf): the tail call "call [x]; its value is
      mine" ([e : B x = C], [eq_refl] at every use).  Its graph, call
      order, domain, [funind], [orec_returns] and fuel clauses are those
      of [o_rec x (fun v => o_ret (tcast e v))] (the old [o_rec x o_ret]);
      [orec_inst] interprets it as [tcast e (r x _ _)∙1], once extracted
      [r x] in tail position: a chain of tail calls runs in constant
      OCaml stack and allocates no continuation.  [orec_bind] turns it
      back into an [o_rec] (it is a tail call of the tree only).
    - no [o_grd] (the engines have no guards).

    [lmode] ([LDepth] | [LTop]) is a ghost tag: neither the graph nor the
    interpreter reads it; only the fuel interpretation of
    [PartialLazyFuel] does ([LDepth]: the suspension captures the depth
    fuel of its creation, as [ILLazyMachine.mkthunk]; [LTop]: the load
    fuel, as [tlink]'s slots and [VGInstance.vsusp0]).

    **The domain is strong**: [lazy_graph] requires the deferred call to
    be in the graph whether or not it is ever forced, and feeds the
    continuation [Thunk.pure v].  Since [Thunk.delay (fun _ => v)] and
    [Thunk.pure v] are the same term, the interpreter's obligation is the
    [o_rec] one verbatim; graphs stay functional, and [domain_prop],
    [graph_functional], [wf_partial], [def], [funind], [compute_domain]
    port unchanged.

    Names follow [Partial.PFix] ([orec_graph], [graph], [domain],
    [partial_lt], [def], [funind], ...) and [PartialFixpoint]
    ([computational_pfix], [computational_pfix_graph_iff]); a file that
    needs both libraries must qualify ([PartialLazy.graph]).

    No axiom: [Print Assumptions computational_pfix_graph_iff] is closed
    (gate [lazy/gates/WP-U7a.md]).

    WP-U8perf: the executable fixed point recurses on [{x | domain f x}]
    (Stdlib's [sig], erased by extraction) instead of Equations' [sigma]
    (extracted as a pair [(x, __)] per call), and
    [computational_pfix_fast] lets a direct-style function answer a
    class of calls ([sel]), for the evaluator block (§4). *)
From Stdlib Require Import Utf8 Init.Wf Wellfounded.Inverse_Image.
From Partial Require Import Util Partial.
From Equations Require Import Equations.
From IL2 Require Import Thunk.

Set Default Goal Selector "!".
Set Primitive Projections.
Set Equations Transparent.
Unset Equations With Funext.

(** The ghost tag of a deferred call (read by the fuel interpretation only). *)
Inductive lmode : Set := LDepth | LTop.

(** Call trees with deferred calls. *)
Inductive lorec (A : Type) (B : A → Type) (C : Type) : Type :=
| o_ret (x : C)
| o_rec (x : A) (k : B x → lorec A B C)
| o_lazy (m : lmode) (x : A) (k : Thunk.thunk (B x) → lorec A B C)
| o_tail (x : A) (e : B x = C).

Arguments o_ret {A B C}.
Arguments o_rec {A B C}.
Arguments o_lazy {A B C}.
Arguments o_tail {A B C}.

(** The cast of a tail call's value (a [match] on [e], so that [cbn]
    with a restricted constant list reduces it at [eq_refl]; erased by
    extraction). *)
Abbreviation tcast e v := (match e in _ = C' return C' with eq_refl => v end).

Section Fix.

  Context {A : Type} {B : A → Type} (f : ∀ (x : A), lorec A B (B x)).

  Inductive orec_graph {a} : lorec A B (B a) → B a → Prop :=
  | ret_graph x :
      orec_graph (o_ret x) x

  | rec_graph x k v w :
      orec_graph (f x) v →
      orec_graph (k v) w →
      orec_graph (o_rec x k) w

  | lazy_graph m x k v w :
      orec_graph (f x) v →
      orec_graph (k (Thunk.pure v)) w →
      orec_graph (o_lazy m x k) w

  | tail_graph x (e : B x = B a) v w :
      orec_graph (f x) v →
      orec_graph (o_ret (tcast e v)) w →
      orec_graph (o_tail x e) w.

  Definition graph x v :=
    orec_graph (f x) v.

  Inductive orec_lt {a} : A → lorec A B (B a) → Prop :=
  | top_lt x k :
      orec_lt x (o_rec x k)

  | rec_lt x k v y :
      graph x v →
      orec_lt y (k v) →
      orec_lt y (o_rec x k)

  | lazy_top_lt m x k :
      orec_lt x (o_lazy m x k)

  | lazy_lt m x k v y :
      graph x v →
      orec_lt y (k (Thunk.pure v)) →
      orec_lt y (o_lazy m x k)

  | tail_top_lt x e :
      orec_lt x (o_tail x e).

  Definition partial_lt x y :=
    orec_lt x (f y).

  Definition domain x :=
    ∃ v, graph x v.

  (** Inversions, written as dependent matches (no [depelim], no axiom). *)

  Lemma orec_graph_ret_inv {a} (x w : B a) (e : orec_graph (o_ret x) w) : x = w.
  Proof.
    refine (match e in orec_graph t r return
                  match t with o_ret x => x = r | _ => True end
            with ret_graph _ => eq_refl | _ => I end).
  Qed.

  Lemma orec_graph_rec_inv {a x k} {w : B a} (e : orec_graph (o_rec x k) w) :
    ∃ v, orec_graph (f x) v ∧ orec_graph (k v) w.
  Proof.
    refine (match e in orec_graph t r return
                  match t with
                  | o_rec x k => ∃ v, orec_graph (f x) v ∧ orec_graph (k v) r
                  | _ => True
                  end
            with
            | rec_graph _ _ _ _ h1 h2 => ex_intro _ _ (conj h1 h2)
            | _ => I
            end).
  Qed.

  Lemma orec_graph_lazy_inv {a m x k} {w : B a} (e : orec_graph (o_lazy m x k) w) :
    ∃ v, orec_graph (f x) v ∧ orec_graph (k (Thunk.pure v)) w.
  Proof.
    refine (match e in orec_graph t r return
                  match t with
                  | o_lazy m x k => ∃ v, orec_graph (f x) v ∧ orec_graph (k (Thunk.pure v)) r
                  | _ => True
                  end
            with
            | lazy_graph _ _ _ _ _ h1 h2 => ex_intro _ _ (conj h1 h2)
            | _ => I
            end).
  Qed.

  Lemma orec_graph_tail_inv {a x} {e : B x = B a} {w : B a} (h : orec_graph (o_tail x e) w) :
    ∃ v, orec_graph (f x) v ∧ orec_graph (o_ret (tcast e v)) w.
  Proof.
    refine (match h in orec_graph t r return
                  match t with
                  | o_tail x e => ∃ v, orec_graph (f x) v ∧ orec_graph (o_ret (tcast e v)) r
                  | _ => True
                  end
            with
            | tail_graph _ _ _ _ h1 h2 => ex_intro _ _ (conj h1 h2)
            | _ => I
            end).
  Qed.

  Lemma orec_lt_ret_inv {a} y (x : B a) (h : orec_lt y (o_ret x)) : False.
  Proof.
    refine (match h in orec_lt _ t return
                  match t with o_ret _ => False | _ => True end
            with top_lt _ _ => I | rec_lt _ _ _ _ _ _ => I
            | lazy_top_lt _ _ _ => I | lazy_lt _ _ _ _ _ _ _ => I | tail_top_lt _ _ => I end).
  Qed.

  Lemma orec_lt_rec_inv {a} y x (k : B x → lorec A B (B a)) (h : orec_lt y (o_rec x k)) :
    y = x ∨ ∃ v, graph x v ∧ orec_lt y (k v).
  Proof.
    refine (match h in orec_lt y t return
                  match t with
                  | o_rec x k => y = x ∨ ∃ v, graph x v ∧ orec_lt y (k v)
                  | _ => True
                  end
            with
            | top_lt _ _ => or_introl eq_refl
            | rec_lt _ _ _ _ h1 h2 => or_intror (ex_intro _ _ (conj h1 h2))
            | _ => I
            end).
  Qed.

  Lemma orec_lt_lazy_inv {a} y m x (k : Thunk.thunk (B x) → lorec A B (B a))
      (h : orec_lt y (o_lazy m x k)) :
    y = x ∨ ∃ v, graph x v ∧ orec_lt y (k (Thunk.pure v)).
  Proof.
    refine (match h in orec_lt y t return
                  match t with
                  | o_lazy m x k => y = x ∨ ∃ v, graph x v ∧ orec_lt y (k (Thunk.pure v))
                  | _ => True
                  end
            with
            | lazy_top_lt _ _ _ => or_introl eq_refl
            | lazy_lt _ _ _ _ _ h1 h2 => or_intror (ex_intro _ _ (conj h1 h2))
            | _ => I
            end).
  Qed.

  Lemma orec_lt_tail_inv {a} y x (e : B x = B a) (h : orec_lt y (o_tail x e)) : y = x.
  Proof.
    refine (match h in orec_lt y t return
                  match t with o_tail x _ => y = x | _ => True end
            with
            | tail_top_lt _ _ => eq_refl
            | _ => I
            end).
  Qed.

  Lemma orec_graph_functional :
    ∀ a o v w,
      orec_graph (a := a) o v →
      orec_graph o w →
      v = w.
  Proof.
    intros a o v w hv hw.
    induction hv in w, hw |- *.
    - exact (orec_graph_ret_inv _ _ hw).
    - destruct (orec_graph_rec_inv hw) as (v' & h1 & h2).
      assert (v = v') as <- by (apply IHhv1; exact h1).
      apply IHhv2. exact h2.
    - destruct (orec_graph_lazy_inv hw) as (v' & h1 & h2).
      assert (v = v') as <- by (apply IHhv1; exact h1).
      apply IHhv2. exact h2.
    - destruct (orec_graph_tail_inv hw) as (v' & h1 & h2).
      assert (v = v') as <- by (apply IHhv1; exact h1).
      apply IHhv2. exact h2.
  Qed.

  Lemma graph_functional x v w :
    graph x v →
    graph x w →
    v = w.
  Proof.
    intros hv hw.
    eapply orec_graph_functional. all: eassumption.
  Qed.

  Lemma partial_lt_acc :
    ∀ x,
      domain x →
      Acc partial_lt x.
  Proof.
    intros x h.
    destruct h as [v h].
    constructor. intros x' h'.
    red in h. red in h'.
    set (o := f _) in *. clearbody o.
    induction h in x', h' |- *.
    - destruct (orec_lt_ret_inv _ _ h').
    - destruct (orec_lt_rec_inv _ _ _ h') as [-> | (v' & hv' & hk)].
      + constructor. intros y hy. apply IHh1. exact hy.
      + assert (v = v') as <- by (eapply orec_graph_functional; eassumption).
        apply IHh2. exact hk.
    - destruct (orec_lt_lazy_inv _ _ _ _ h') as [-> | (v' & hv' & hk)].
      + constructor. intros y hy. apply IHh1. exact hy.
      + assert (v = v') as <- by (eapply orec_graph_functional; eassumption).
        apply IHh2. exact hk.
    - rewrite (orec_lt_tail_inv _ _ _ h').
      constructor. intros y hy. apply IHh1. exact hy.
  Qed.

  Lemma lt_preserves_domain :
    ∀ x y,
      domain x →
      partial_lt y x →
      domain y.
  Proof.
    intros x y h hlt.
    destruct h as [v h].
    red in hlt. red in h.
    set (o := f _) in *. clearbody o.
    induction h in y, hlt |- *.
    - destruct (orec_lt_ret_inv _ _ hlt).
    - destruct (orec_lt_rec_inv _ _ _ hlt) as [-> | (v' & hv' & hk)].
      + eexists. eassumption.
      + assert (v = v') as <- by (eapply orec_graph_functional; eassumption).
        apply IHh2. exact hk.
    - destruct (orec_lt_lazy_inv _ _ _ _ hlt) as [-> | (v' & hv' & hk)].
      + eexists. eassumption.
      + assert (v = v') as <- by (eapply orec_graph_functional; eassumption).
        apply IHh2. exact hk.
    - rewrite (orec_lt_tail_inv _ _ _ hlt).
      eexists. eassumption.
  Qed.

  Abbreviation sigmaarg :=
    (sigma (λ x, domain x)).

  #[local] Instance wf_partial :
    WellFounded (λ (x y : sigmaarg), partial_lt (pr1 x) (pr1 y)).
  Proof.
    intros [x h].
    pose proof (partial_lt_acc x h) as hacc.
    induction hacc as [x hacc ih] in h |- *.
    constructor. intros [y h'] hlt.
    apply ih. assumption.
  Defined.

  Opaque wf_partial.

  Definition image x :=
    { v | graph x v }.

  Definition oimage {a} (o : lorec A B (B a)) :=
    { v | orec_graph o v }.

  Definition orec_domain {a} (o : lorec A B (B a)) :=
    ∃ v, orec_graph o v.

  (** The interpreter of one call tree, given the recursive function [r]
      on the calls below [a].  The new clause: a deferred call is passed
      to the continuation as [Thunk.delay] of the recursive call. *)
  Equations? orec_inst@{+} {a} (e : lorec A B (B a)) (de : orec_domain e)
    (da : domain a)
    (ha : ∀ x, orec_lt x e → partial_lt x a)
    (r : ∀ y, domain y → partial_lt y a → oimage (f y)) : oimage e :=
    orec_inst (o_ret v) de da ha r := ⟨ v ⟩ ;
    orec_inst (o_rec x k) de da ha r := ⟨ ((orec_inst (k ((r x _ _) ∙1)) _ _ _ r)) ∙1 ⟩ ;
    orec_inst (o_lazy m x k) de da ha r :=
      ⟨ ((orec_inst (k (Thunk.delay (λ _, (r x _ _) ∙1))) _ _ _ r)) ∙1 ⟩ ;
    orec_inst (o_tail x e) de da ha r := ⟨ tcast e ((r x _ _) ∙1) ⟩.
  Proof.
    - constructor.
    - eapply lt_preserves_domain. 1: eassumption.
      apply ha. constructor.
    - apply ha. constructor.
    - destruct de as [v hg].
      pose proof (orec_graph_rec_inv hg) as (v0&?&?).
      destruct r as [w hw]. simpl.
      assert (w = v0).
      { eapply orec_graph_functional. all: eassumption. }
      subst.
      eexists. eassumption.
    - apply ha. econstructor. 2: eassumption.
      red. destruct r. assumption.
    - simpl. destruct orec_inst. simpl.
      econstructor. 2: eassumption.
      destruct r. assumption.
    - eapply lt_preserves_domain. 1: eassumption.
      apply ha. constructor.
    - apply ha. constructor.
    - destruct de as [v hg].
      pose proof (orec_graph_lazy_inv hg) as (v0&?&?).
      destruct r as [w hw]. simpl.
      assert (w = v0).
      { eapply orec_graph_functional. all: eassumption. }
      subst.
      eexists. eassumption.
    - apply ha. eapply lazy_lt. 2: eassumption.
      red. destruct r. assumption.
    - simpl. destruct orec_inst. simpl.
      eapply lazy_graph. 2: eassumption.
      destruct r. assumption.
    - destruct de as [v hg].
      destruct (orec_graph_tail_inv hg) as (v0 & h0 & _).
      eapply lt_preserves_domain. 1: eassumption.
      apply ha. constructor.
    - apply ha. constructor.
    - destruct r as [w hw]. simpl.
      eapply tail_graph. 1: exact hw. constructor.
  Defined.

  #[derive(equations=no),tactic=idtac]
  Equations? def_p (x : A) (h : domain x) : oimage (f x)
    by wf x partial_lt :=
    def_p x h := orec_inst (a := x) (f x) h h (λ x Hx, Hx) (λ y hy hr, def_p y hy).
  Proof.
    exact hr.
  Defined.

  Definition def x h :=
    (def_p x h) ∙1.

  Lemma def_graph_sound :
    ∀ x h,
      graph x (def x h).
  Proof.
    intros x h.
    unfold def. destruct def_p. assumption.
  Qed.

  Scheme orec_graph_ind_dep := Induction for orec_graph Sort Prop.

  Derive Signature for orec_graph.
  Derive NoConfusion NoConfusionHom for lmode lorec.

  Definition rec_pack {a} x (k : B x → lorec A B (B a)) (s : oimage (f x))
    (t : oimage (k (proj1_sig s))) : oimage (o_rec x k) :=
    exist _ (proj1_sig t)
      (rec_graph x k (proj1_sig s) (proj1_sig t) (proj2_sig s) (proj2_sig t)).

  Lemma rec_pack_eq {a} x (k : B x → lorec A B (B a)) (s s' : oimage (f x)) t t' :
    s = s' →
    (∀ t'' : oimage (k (proj1_sig s)), t = t'') →
    rec_pack x k s t = rec_pack x k s' t'.
  Proof. intros E H. destruct E. f_equal. apply H. Qed.

  Definition lazy_pack {a} m x (k : Thunk.thunk (B x) → lorec A B (B a)) (s : oimage (f x))
    (t : oimage (k (Thunk.pure (proj1_sig s)))) : oimage (o_lazy m x k) :=
    exist _ (proj1_sig t)
      (lazy_graph m x k (proj1_sig s) (proj1_sig t) (proj2_sig s) (proj2_sig t)).

  Lemma lazy_pack_eq {a} m x (k : Thunk.thunk (B x) → lorec A B (B a)) (s s' : oimage (f x)) t t' :
    s = s' →
    (∀ t'' : oimage (k (Thunk.pure (proj1_sig s))), t = t'') →
    lazy_pack m x k s t = lazy_pack m x k s' t'.
  Proof. intros E H. destruct E. f_equal. apply H. Qed.

  Definition tail_pack {a} x (e : B x = B a) (s : oimage (f x))
    (t : oimage (@o_ret A B (B a) (tcast e (proj1_sig s)))) : oimage (o_tail x e) :=
    exist _ (proj1_sig t)
      (tail_graph x e (proj1_sig s) (proj1_sig t) (proj2_sig s) (proj2_sig t)).

  Lemma tail_pack_eq {a} x (e : B x = B a) (s s' : oimage (f x)) t t' :
    s = s' →
    (∀ t'' : oimage (@o_ret A B (B a) (tcast e (proj1_sig s))), t = t'') →
    tail_pack x e s t = tail_pack x e s' t'.
  Proof. intros E H. destruct E. f_equal. apply H. Qed.

  Lemma oimage_prop_aux {a} (o : lorec A B (B a)) v (d : orec_graph o v) :
    ∀ s' : oimage o, ⟨ v | d ⟩ = s'.
  Proof.
    induction d as [a x | a x k v1 w e1 ih1 e2 ih2 | a m x k v1 w e1 ih1 e2 ih2
                   | a x e v1 w e1 ih1 e2 ih2]
    using orec_graph_ind_dep.
    - intros [w d']. depelim d'. reflexivity.
    - intros [w' d']. depelim d'.
      match goal with
      | |- _ = ⟨ ?w' | rec_graph _ _ ?v1' _ ?e1' ?e2' ⟩ =>
          exact (rec_pack_eq x k ⟨ v1 | e1 ⟩ ⟨ v1' | e1' ⟩ ⟨ w | e2 ⟩ ⟨ w' | e2' ⟩
                  (ih1 _) ih2)
      end.
    - intros [w' d']. depelim d'.
      match goal with
      | |- _ = ⟨ ?w' | lazy_graph _ _ _ ?v1' _ ?e1' ?e2' ⟩ =>
          exact (lazy_pack_eq m x k ⟨ v1 | e1 ⟩ ⟨ v1' | e1' ⟩ ⟨ w | e2 ⟩ ⟨ w' | e2' ⟩
                  (ih1 _) ih2)
      end.
    - intros [w' d']. depelim d'.
      match goal with
      | |- _ = ⟨ ?w' | tail_graph _ _ ?v1' _ ?e1' ?e2' ⟩ =>
          exact (tail_pack_eq x e ⟨ v1 | e1 ⟩ ⟨ v1' | e1' ⟩ ⟨ w | e2 ⟩ ⟨ w' | e2' ⟩
                  (ih1 _) ih2)
      end.
  Qed.

  Lemma oimage_prop a (o : lorec A B (B a)) (s s' : oimage o) : s = s'.
  Proof. destruct s as [v d]. apply oimage_prop_aux. Qed.

  Lemma domain_prop x :
    ∀ (h1 h2 : domain x), h1 = h2.
  Proof.
    intros [v hv] [w hw].
    exact (f_equal (λ s : oimage (f x), ex_intro (graph x) (proj1_sig s) (proj2_sig s))
                 (oimage_prop x (f x) (exist _ v hv) (exist _ w hw))).
  Qed.

  (** Functional induction on fixed points *)

  Abbreviation precond := (A → Prop).
  Abbreviation postcond := (∀ x, B x → Prop).

  Fixpoint orec_ind_step a (pre : precond) (post : postcond) (o : lorec A B (B a)) : Prop :=
    match o with
    | o_ret v => post a v
    | o_rec x k => pre x ∧ ∀ v, post x v → orec_ind_step a pre post (k v)
    | o_lazy _ x k => pre x ∧ ∀ v, post x v → orec_ind_step a pre post (k (Thunk.pure v))
    | o_tail x e => pre x ∧ ∀ v, post x v → post a (tcast e v)
    end.

  Definition funind (pre : precond) post :=
    ∀ x, pre x → orec_ind_step x pre post (f x).

  Lemma orec_graph_inst_ind_step pre post x o v :
    funind pre post →
    orec_ind_step x pre post o →
    pre x →
    orec_graph o v →
    post x v.
  Proof.
    intros hind h hpre hgraph.
    induction hgraph as [x v | x y k v w hy ihy hk ihk | x m y k v w hy ihy hk ihk
                        | x y e v w hy ihy hk ihk].
    all: cbn in *.
    - assumption.
    - destruct h as [hpy hv].
      apply ihk. 2: assumption.
      apply hv. apply ihy. 2: assumption.
      apply hind. assumption.
    - destruct h as [hpy hv].
      apply ihk. 2: assumption.
      apply hv. apply ihy. 2: assumption.
      apply hind. assumption.
    - destruct h as [hpy hv].
      apply ihk. 2: assumption.
      apply hv. apply ihy. 2: assumption.
      apply hind. assumption.
  Qed.

  Lemma funind_graph pre post x v :
    funind pre post →
    pre x →
    graph x v →
    post x v.
  Proof.
    intros h hpre hgraph.
    eapply orec_graph_inst_ind_step.
    all: eauto.
  Qed.

  Lemma def_ind pre post x h :
    funind pre post →
    pre x →
    post x (def x h).
  Proof.
    intros ho hpre.
    pose proof def_graph_sound.
    eapply funind_graph. all: eauto.
  Qed.

  (** Computing the domain, easier than using the graph *)

  Fixpoint comp_domain {C} (o : lorec A B C) : Prop :=
    match o with
    | o_ret v => True
    | o_rec x k => domain x ∧ ∀ v, graph x v → comp_domain (k v)
    | o_lazy _ x k => domain x ∧ ∀ v, graph x v → comp_domain (k (Thunk.pure v))
    | o_tail x _ => domain x ∧ ∀ v, graph x v → True
    end.

  Lemma comp_domain_orec_domain a (o : lorec A B (B a)) :
    comp_domain o →
    orec_domain o.
  Proof.
    intros h.
    induction o as [w | x k ih | m x k ih | x e] in h |- *.
    - eexists. constructor.
    - simpl in h. destruct h as [[v hx] hk].
      specialize (hk v hx). apply ih in hk. destruct hk as [w h].
      eexists. econstructor. all: eassumption.
    - simpl in h. destruct h as [[v hx] hk].
      specialize (hk v hx). apply ih in hk. destruct hk as [w h].
      eexists. eapply lazy_graph. all: eassumption.
    - simpl in h. destruct h as [[v hx] _].
      eexists. eapply tail_graph. 1: eassumption. constructor.
  Qed.

  Lemma compute_domain x :
    comp_domain (f x) →
    domain x.
  Proof.
    apply comp_domain_orec_domain.
  Qed.

  (** Compositional call-graph facts for intermediate trees whose result
      type need not be a response type ([PartialFixpointGraph]'s
      [orec_returns]). *)
  Inductive orec_returns {C : Type} : lorec A B C → C → Prop :=
  | returns_ret x : orec_returns (o_ret x) x
  | returns_call (a : A) (k : B a → lorec A B C) (value : B a) (result : C) :
      graph a value → orec_returns (k value) result →
      orec_returns (o_rec a k) result
  | returns_lazy m (a : A) (k : Thunk.thunk (B a) → lorec A B C) (value : B a) (result : C) :
      graph a value → orec_returns (k (Thunk.pure value)) result →
      orec_returns (o_lazy m a k) result
  | returns_tail (a : A) (e : B a = C) (value : B a) (result : C) :
      graph a value → orec_returns (o_ret (tcast e value)) result →
      orec_returns (o_tail a e) result.

  Lemma orec_graph_returns a (tree : lorec A B (B a)) result :
    orec_graph tree result → orec_returns tree result.
  Proof.
    intro execution. induction execution.
    - constructor.
    - econstructor; eassumption.
    - econstructor; eassumption.
    - eapply returns_tail; eassumption.
  Qed.

  Lemma orec_returns_graph a (tree : lorec A B (B a)) result :
    orec_returns tree result → orec_graph tree result.
  Proof.
    intro execution. induction execution.
    - constructor.
    - econstructor; eassumption.
    - eapply lazy_graph; eassumption.
    - eapply tail_graph; eassumption.
  Qed.

  Lemma orec_returns_ret_inv {C} (x y : C) :
    orec_returns (o_ret x) y → x = y.
  Proof.
    intro h.
    refine (match h in orec_returns t r return
                  match t with o_ret x => x = r | _ => True end
            with returns_ret _ => eq_refl | _ => I end).
  Qed.

  Lemma orec_returns_call_inv {C} a (k : B a → lorec A B C) result :
    orec_returns (o_rec a k) result →
    ∃ value, graph a value ∧ orec_returns (k value) result.
  Proof.
    intro h.
    refine (match h in orec_returns t r return
                  match t with
                  | o_rec a k => ∃ value, graph a value ∧ orec_returns (k value) r
                  | _ => True
                  end
            with
            | returns_call _ _ _ _ h1 h2 => ex_intro _ _ (conj h1 h2)
            | _ => I
            end).
  Qed.

  Lemma orec_returns_lazy_inv {C} m a (k : Thunk.thunk (B a) → lorec A B C) result :
    orec_returns (o_lazy m a k) result →
    ∃ value, graph a value ∧ orec_returns (k (Thunk.pure value)) result.
  Proof.
    intro h.
    refine (match h in orec_returns t r return
                  match t with
                  | o_lazy m a k => ∃ value, graph a value ∧ orec_returns (k (Thunk.pure value)) r
                  | _ => True
                  end
            with
            | returns_lazy _ _ _ _ _ h1 h2 => ex_intro _ _ (conj h1 h2)
            | _ => I
            end).
  Qed.

  Lemma orec_returns_tail_inv {C} a (e : B a = C) result :
    orec_returns (o_tail a e) result →
    ∃ value, graph a value ∧ orec_returns (o_ret (tcast e value)) result.
  Proof.
    intro h.
    refine (match h in orec_returns t r return
                  match t with
                  | o_tail a e => ∃ value, graph a value ∧ orec_returns (o_ret (tcast e value)) r
                  | _ => True
                  end
            with
            | returns_tail _ _ _ _ h1 h2 => ex_intro _ _ (conj h1 h2)
            | _ => I
            end).
  Qed.

  (* Now we can let it compute *)
  Transparent wf_partial.

End Fix.

Arguments returns_ret {A B f C} x.
Arguments returns_call {A B f C} a k value result _ _.
Arguments returns_lazy {A B f C} m a k value result _ _.
Arguments returns_tail {A B f C} a e value result _ _.

(** ** The monad structure of [lorec] *)

Fixpoint orec_bind {A B C D} (o : lorec A B C) (d : C → lorec A B D) : lorec A B D :=
  match o with
  | o_ret c => d c
  | o_rec x k => o_rec x (λ v, orec_bind (k v) d)
  | o_lazy m x k => o_lazy m x (λ th, orec_bind (k th) d)
  | o_tail x e => o_rec x (λ v, d (tcast e v))
  end.

Section Bind.
  Context {A : Type} {B : A → Type} (f : ∀ a, lorec A B (B a)).

  Lemma orec_returns_bind {C D} (tree : lorec A B C) (k : C → lorec A B D) x y :
    orec_returns f tree x → orec_returns f (k x) y →
    orec_returns f (orec_bind tree k) y.
  Proof.
    intros first. induction first; cbn; intro rest.
    - exact rest.
    - econstructor; [eassumption|]. apply IHfirst. exact rest.
    - econstructor; [eassumption|]. apply IHfirst. exact rest.
    - econstructor; [eassumption|]. apply IHfirst. exact rest.
  Qed.

  Lemma orec_returns_bind_inv {C D} (tree : lorec A B C) (k : C → lorec A B D) y :
    orec_returns f (orec_bind tree k) y →
    ∃ x, orec_returns f tree x ∧ orec_returns f (k x) y.
  Proof.
    induction tree as [x | a next ih | m a next ih | a e]; cbn; intro execution.
    - exists x. split; [constructor|exact execution].
    - destruct (orec_returns_call_inv f _ _ _ execution) as (v & hv & h).
      destruct (ih v h) as [x [first last]].
      exists x. split; [econstructor; eassumption|exact last].
    - destruct (orec_returns_lazy_inv f _ _ _ _ execution) as (v & hv & h).
      destruct (ih _ h) as [x [first last]].
      exists x. split; [econstructor; eassumption|exact last].
    - destruct (orec_returns_call_inv f _ _ _ execution) as (v & hv & h).
      exists (tcast e v). split; [|exact h].
      eapply returns_tail; [exact hv|constructor].
  Qed.
End Bind.

(** ** The library fixed point and the executable one *)

#[refine]
Definition pfix {A B} (f : ∀ (x : A), lorec A B (B x)) (a : A) : partial (B a) :=
  guarded (mkprop (domain f a) _) (def f a).
Proof.
  apply domain_prop.
Defined.

Lemma pfix_graph A B f a h :
  graph f a (value (@pfix A B f a) h).
Proof.
  cbn in *. apply def_graph_sound.
Qed.

(** [SafeChecker.PartialFixpoint]'s executable accessibility: the same
    well-founded relation behind [Acc_intro_generator 1000], so that
    in-kernel reduction does not get stuck at the opaque [partial_lt_acc];
    extraction erases the wrapper (no bound on the algorithm).
    WP-U8perf: on [{x | domain f x}] (Stdlib's [sig], the inverse image of
    [wf_partial]'s [sigma]), which extraction erases to [x]: no pair per
    call. *)
Definition computational_wf {A B} (f : forall x : A, lorec A B (B x)) :
    well_founded (fun x y : {x : A | domain f x} => partial_lt f (proj1_sig x) (proj1_sig y)) :=
  Acc_intro_generator 1000
    (wf_inverse_image _ _ _ (fun s : {x : A | domain f x} => Init.sigmaI _ (proj1_sig s) (proj2_sig s))
       (wf_partial f)).

Definition computational_image {A B} (f : forall x : A, lorec A B (B x))
    (a : A) (h : domain f a) : oimage f (f a) :=
  @Fix {x : A | domain f x} _ (computational_wf f)
    (fun x => oimage f (f (proj1_sig x)))
    (fun x recurse =>
      orec_inst f (f (proj1_sig x)) (proj2_sig x) (proj2_sig x)
        (fun _ edge => edge)
        (fun y hy edge => recurse (exist _ y hy) edge))
    (exist _ a h).

Definition computational_pfix {A B} (f : forall x : A, lorec A B (B x))
    (a : A) : partial (B a) :=
  guarded (mkprop (domain f a) (domain_prop f a))
    (fun h => proj1_sig (computational_image f a h)).

Lemma computational_pfix_graph {A B} (f : forall x : A, lorec A B (B x)) a
    (h : defined (computational_pfix f a)) :
  graph f a (value (computational_pfix f a) h).
Proof. exact (proj2_sig (computational_image f a h)). Qed.

(** A graph execution and an observed value of the executable adapter
    describe the same computation. *)
Lemma computational_pfix_graph_iff {A B} (f : forall x : A, lorec A B (B x)) a result :
  graph f a result <-> computational_pfix f a ↦ result.
Proof.
  split.
  - intro execution. split; [exists result; exact execution|].
    intro h. eapply graph_functional; [apply computational_pfix_graph|exact execution].
  - intros [h computed]. rewrite <- (computed h). apply computational_pfix_graph.
Qed.

Lemma computational_pfix_equiv {A B} (f : forall x : A, lorec A B (B x)) a :
  computational_pfix f a ≈ pfix f a.
Proof.
  split.
  - reflexivity.
  - intros h h'. apply (graph_functional f a).
    + exact (computational_pfix_graph f a h).
    + exact (pfix_graph _ _ f a h').
Qed.

Lemma computational_pfix_defined {A B} (f : forall x : A, lorec A B (B x)) a :
  defined (computational_pfix f a) <-> domain f a.
Proof. reflexivity. Qed.

(** ** A direct-style answer for a class of calls (WP-U8perf)

    [computational_pfix_fast f sel fast a]: [computational_pfix f a], except
    that a call [x] with [sel x = true] is answered by [fast x _ h] (a
    function that returns the graph's value with its proof, e.g. a
    Bove–Capretta evaluator), not by interpreting [f x].  Same domain,
    same graph: [computational_pfix_fast_graph_iff].  Extracted:
    [if sel x then fast x else orec_inst (f x) …] at each call. *)
Section Fast.
  Context {A : Type} {B : A → Type} (f : ∀ x : A, lorec A B (B x)) (sel : A → bool)
    (fast : ∀ x : A, sel x = true → domain f x → oimage f (f x)).

  Definition fast_image (a : A) (h : domain f a) : oimage f (f a) :=
    @Fix {x : A | domain f x} _ (computational_wf f)
      (fun x => oimage f (f (proj1_sig x)))
      (fun x recurse =>
        (if sel (proj1_sig x) as b return sel (proj1_sig x) = b → oimage f (f (proj1_sig x))
         then fun e => fast (proj1_sig x) e (proj2_sig x)
         else fun _ =>
           orec_inst f (f (proj1_sig x)) (proj2_sig x) (proj2_sig x)
             (fun _ edge => edge)
             (fun y hy edge => recurse (exist _ y hy) edge)) eq_refl)
      (exist _ a h).

  Definition computational_pfix_fast (a : A) : partial (B a) :=
    guarded (mkprop (domain f a) (domain_prop f a))
      (fun h => proj1_sig (fast_image a h)).

  Lemma computational_pfix_fast_graph a (h : defined (computational_pfix_fast a)) :
    graph f a (value (computational_pfix_fast a) h).
  Proof. exact (proj2_sig (fast_image a h)). Qed.

  Lemma computational_pfix_fast_graph_iff a result :
    graph f a result <-> computational_pfix_fast a ↦ result.
  Proof.
    split.
    - intro execution. split; [exists result; exact execution|].
      intro h. eapply graph_functional; [apply computational_pfix_fast_graph|exact execution].
    - intros [h computed]. rewrite <- (computed h). apply computational_pfix_fast_graph.
  Qed.

  Lemma computational_pfix_fast_defined a :
    defined (computational_pfix_fast a) <-> domain f a.
  Proof. reflexivity. Qed.
End Fast.
