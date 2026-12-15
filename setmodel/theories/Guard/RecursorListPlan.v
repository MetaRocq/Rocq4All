(* Distributed under the terms of the MIT license. *)
(** Match the contracted cons equation to the original typed family.
    This checks the direct two-IH list case. Failure carries no evidence. *)
From Stdlib Require Import ssreflect List Bool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.TemplatePCUIC Require Import TemplateSyntaxEquality.
From MetaRocq.Export Require Import LeanQuotient LeanTranslate LeanListElimination.
From MetaRocq.SetModel Require Import RecursorFamily.
Import ListNotations RecFamily.

Module ListPlan.
Record slots := {
  head_motive : nat;
  list_motive : nat;
  nil_minor : nat;
  cons_minor : nat
}.

Definition slot s es j :=
  match nth_error (minors s) j with
  | Some d => read_minor s es j d
  | None => None
  end.

Definition direct_ih (h : hypothesis) (i : nat) :=
  Nat.eqb (destination h) i && Nat.eqb #|domain h| 0 &&
  forallb2 is_rel [1] (actuals h).

(** The first IH is under head and tail. The second is under those
    two fields and the first IH. In both scopes its major is #1. *)
Definition identify s es z c :=
  match slot s es z, slot s es c with
  | Some a, Some b =>
    match hypotheses a, hypotheses b with
    | [], [x;y] =>
      if Nat.eqb (owner a) (owner b) && Nat.eqb (constructor_index a) 0 &&
          Nat.eqb (constructor_index b) 1 && Nat.eqb #|fields a| 0 &&
          Nat.eqb #|fields b| 2 && direct_ih x (destination x) && direct_ih y (owner b)
      then Some {| head_motive := destination x; list_motive := owner b;
                   nil_minor := z; cons_minor := c |}
      else None
    | _,_ => None
    end
  | _,_ => None
  end.

Definition motive s p := rel (#|minors s| + #|motives s| - list_motive p).
Definition base s p := rel (#|minors s| - nil_minor p).
Definition op s p := #|minors s| + 2 - cons_minor p.
Definition call s mask own (r : xrec) j :=
  tApp (tConst (kn_rec (xrec_name r) mask) own)
    (vars #|prefix s| (#|prefix s| + 3) ++ [rel j]).
Definition source_step s p mask own h l :=
  tApp (rel (op s p)) [rel 1; rel 0; call s mask own h 1; call s mask own l 0].

Definition lowered s p mask own h element list_ty :=
  [element; motive s p; base s p;
   tLambda (binder []) element
     (tLambda (binder []) (lift0 1 list_ty)
       (tLambda (binder []) (app (lift0 2 (motive s p)) [rel 0])
         (app (rel (S (op s p))) [rel 2; rel 1; lift0 1 (call s mask own h 1); rel 0])));
   rel 0].

Definition equations s p mask own h l res nilb consb :=
  eqb_template_term res (tApp (motive s p) [rel 0]) &&
  eqb_template_term nilb (base s p) &&
  eqb_template_term consb (source_step s p mask own h l).

(** The optional lowering must agree at the output as well as input.
    Compare to the actual arguments of [list_rec_plan]. *)
Definition certify s es mask self own ds res (bs : list (branch term)) element ty actuals :=
  match bs with
  | [a;b] =>
    match deapp (bbody a), deapp (bbody b) with
    | (tRel n,_), (tRel k,_) =>
      match identify s es (#|minors s| - n) (#|minors s| + 2 - k) with
      | Some p =>
        match nth_error es (head_motive p), nth_error es (list_motive p) with
        | Some (h,_), Some (l,lty) =>
          if Kername.eqb self (kn_rec (xrec_name l) mask) &&
             same_types ds (fst (products lty)) &&
             equations s p mask own h l res (bbody a) (bbody b) &&
             forallb2 eqb_template_term actuals (lowered s p mask own h element ty)
          then Some p else None
        | _,_ => None
        end
      | _ => None
      end
    | _,_ => None
    end
  | _ => None
  end.

Lemma direct_spec h i : direct_ih h i = true ->
  destination h = i /\ domain h = [] /\ actuals h = [rel 1].
Proof.
  unfold direct_ih. intros [[dest n]%andb_true_iff args]%andb_true_iff.
  apply Nat.eqb_eq in dest,n. apply length_zero_iff_nil in n.
  split; [exact dest|]. split; [exact n|].
  destruct (actuals h) as [|a rest]; [discriminate|].
  cbn [forallb2] in args. apply andb_true_iff in args as [eq len]. destruct rest; [|discriminate].
  destruct a; try discriminate. apply Nat.eqb_eq in eq. now subst.
Qed.

Theorem identify_spec s es z c p :
  identify s es z c = Some p ->
  z = nil_minor p /\ c = cons_minor p /\
  exists a b x y,
    slot s es z = Some a /\ slot s es c = Some b /\
    owner a = list_motive p /\ owner b = list_motive p /\
    constructor_index a = 0 /\ constructor_index b = 1 /\
    #|fields a| = 0 /\ #|fields b| = 2 /\
    hypotheses a = [] /\ hypotheses b = [x;y] /\
    destination x = head_motive p /\ destination y = list_motive p /\
    domain x = [] /\ domain y = [] /\ actuals x = [rel 1] /\ actuals y = [rel 1].
Proof.
  unfold identify. destruct (slot s es z) as [a|]; [|discriminate].
  destruct (slot s es c) as [b|]; [|discriminate].
  destruct (hypotheses a) as [|x l] eqn:nil; [|discriminate].
  destruct (hypotheses b) as [|x [|y [|v l]]] eqn:cons; try discriminate.
  destruct (_ && _) eqn:ok; [|discriminate]. injection 1 as <-.
  apply andb_true_iff in ok as [ok hy]. apply andb_true_iff in ok as [ok hx].
  repeat rw andb_true_iff in ok. repeat rw Nat.eqb_eq in ok.
  destruct ok as [[[[own ca] cb] fa] fb].
  apply direct_spec in hx as [_ [dx ax]]. apply direct_spec in hy as [dy [ty ay]].
  split; [reflexivity|]. split; [reflexivity|]. exists a,b,x,y.
  cbn [head_motive list_motive]. repeat split; assumption.
Qed.

Lemma same_term a b : eqb_template_term a b = true -> a = b.
Proof. destruct (eqb_template_term_spec a b); [intros; assumption|discriminate]. Qed.

Lemma same_terms xs ys : forallb2 eqb_template_term xs ys = true -> xs = ys.
Proof.
  induction xs in ys |- *; destruct ys; try discriminate; [reflexivity|].
  cbn [forallb2]. intros [h tail]%andb_true_iff.
  f_equal; [now apply same_term|now apply IHxs].
Qed.

Theorem certify_spec s es mask self own ds res bs element ty actuals p :
  certify s es mask self own ds res bs element ty actuals = Some p ->
  exists h hty l lty a b,
    identify s es (nil_minor p) (cons_minor p) = Some p /\
    nth_error es (head_motive p) = Some (h,hty) /\
    nth_error es (list_motive p) = Some (l,lty) /\
    self = kn_rec (xrec_name l) mask /\
    map decl_type ds = map decl_type (fst (products lty)) /\
    res = tApp (motive s p) [rel 0] /\ bs = [a;b] /\
    bbody a = base s p /\ bbody b = source_step s p mask own h l /\
    actuals = lowered s p mask own h element ty.
Proof.
  unfold certify. destruct bs as [|a [|b [|d rest]]]; try discriminate.
  destruct (deapp (bbody a)) as [u args]. destruct u; try discriminate.
  destruct (deapp (bbody b)) as [v args']. destruct v; try discriminate.
  destruct (identify _ _ _ _) as [q|] eqn:ident; [|discriminate].
  destruct (nth_error es (head_motive q)) as [[h hty]|] eqn:head; [|discriminate].
  destruct (nth_error es (list_motive q)) as [[l lty]|] eqn:tail; [|discriminate].
  destruct (_ && _) eqn:ok; [|discriminate]. injection 1 as <-.
  unfold equations in ok. repeat rw andb_true_iff in ok.
  destruct ok as [[[name tys] [[ret zero] step]] out].
  unfold Kername.eqb in name. destruct Kername.compare eqn:cmp; try discriminate.
  apply Kername.compare_eq in cmp. unfold Kername.eq in cmp.
  destruct (identify_spec _ _ _ _ _ ident) as [z [c _]]. rw z c in ident.
  apply same_types_spec in tys. apply same_term in ret,zero,step. apply same_terms in out.
  exists h,hty,l,lty,a,b. repeat split; assumption.
Qed.

(** Negative regressions quantify over all families and all output
    slots. Reassigning the minor indices cannot rescue a swapped call. *)
Lemma different_major s mask own h l :
  call s mask own h 0 <> call s mask own l 1.
Proof.
  unfold call. intro eq. injection eq as _ args.
  apply List.app_inv_head in args. discriminate.
Qed.

Section Rejection.
Context (s : signature) (es : list entry) (mask : BinNums.N) (self : kername) (own : Instance.t)
  (ds : Env.context) (res : term) (bs : list (branch term)) (element ty : term) (actuals : list term).
Local Abbreviation check := (certify s es mask self own ds).

Lemma reject_swapped a b k h l :
  bbody b = tApp (rel k) [rel 1; rel 0; call s mask own l 0; call s mask own h 1] ->
  check res [a;b] element ty actuals = None.
Proof.
  intro swapped.
  destruct (check _ _ _ _ _) as [p|] eqn:ok; [|reflexivity].
  destruct (certify_spec _ _ _ _ _ _ _ _ _ _ _ _ ok) as
    (r & rt & w & wt & x & y & _ & _ & _ & _ & _ & _ & branches & _ & src & _).
  injection branches as <- <-. rw swapped in src.
  unfold source_step in src.
  assert (eq : call s mask own l 0 = call s mask own r 1) by congruence.
  exact (False_rect _ (different_major _ _ _ _ _ eq)).
Qed.

Lemma reject_result i :
  check (tRel i) bs element ty actuals = None.
Proof.
  destruct (check _ _ _ _ _) as [p|] eqn:ok; [|reflexivity].
  destruct (certify_spec _ _ _ _ _ _ _ _ _ _ _ _ ok) as
    (r & rt & w & wt & x & y & _ & _ & _ & _ & _ & wrong & _).
  discriminate.
Qed.

Lemma reject_callback t q z i xs :
  check res bs element ty [t;q;z;tRel i;xs] = None.
Proof.
  destruct (check _ _ _ _ _) as [p|] eqn:ok; [|reflexivity].
  destruct (certify_spec _ _ _ _ _ _ _ _ _ _ _ _ ok) as
    (r & rt & w & wt & x & y & _ & _ & _ & _ & _ & _ & _ & _ & _ & wrong).
  discriminate.
Qed.
Lemma reject_major_as_motive t z step xs :
  check res bs element ty [t;rel 0;z;step;xs] = None.
Proof.
  destruct (check _ _ _ _ _) as [p|] eqn:ok; [|reflexivity].
  destruct (certify_spec _ _ _ _ _ _ _ _ _ _ _ _ ok) as
    (r & rt & w & wt & x & y & ident & _ & _ & _ & _ & _ & _ & _ & _ & out).
  destruct (identify_spec _ _ _ _ _ ident) as
    [_ [_ [a [b [h [l [_ [atb [_ [ownb _]]]]]]]]]].
  unfold slot in atb. destruct (nth_error _ _) as [d|]; [|discriminate].
  have spec := minor_spec _ _ _ _ _ atb.
  destruct (products _) as [domains result].
  destruct spec as (args & major & rest & ind & u & cargs & rr & rty & rule & _ & tar & _).
  destruct (target_spec _ _ _ _ _ tar) as [bound _]. rw ownb in bound.
  unfold lowered in out.
  assert (eq : rel 0 = motive s p) by congruence.
  unfold motive, rel in eq. injection eq. lia.
Qed.
End Rejection.
End ListPlan.
