(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification
  PCUICGuardObligations PCUICInduction PCUICInstDef PCUICSigmaCalculus PCUICClosed PCUICInstConv
  PCUICRenameConv PCUICRecursionSyntax PCUICUnivSubst PCUICAnnotationSkeleton
  PCUICGuardCorrectSpec PCUICFixObligation PCUICContextSubst PCUICBodyWeakeningEnv.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape PCUICStructuralGuard PCUICNestedListGuard
  PCUICGuardCorrectProofs PCUICFixShapeSkeleton PCUICFixShapeInst PCUICFixShapeAlpha
  PCUICFixShapeUnivSubst PCUICStructuralGuardCorrect TemplateStructuralGuard.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification.
Set Default Goal Selector "!".
From MetaRocq.PCUIC Require Import PCUICLiftSubst PCUICRecursionSyntaxLemmas PCUICCases.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICNestedStructural PCUICNestedStructuralCorrect.

Module NestedMatches.
Import FixShape ClosedBlock.

(** A chain of matches on successive predecessors. The terminal call
    can be passed to any method in the ambient context. Lower it out
    of the local context and verify the round trip, so substitution
    can change its head constructor freely. *)
Definition ty i := tInd i [] [].
Definition step_type i := tProd (mkBindAnn nAnon Relevant) Sort.type0 Sort.type0 (ty i) (ty i).
Definition entry t A := mk_fix_obligation [] t A Sort.type0.
Definition lower n f := subst (repeat (tRel 0) n) 0 f.
Definition ambient n f :=
  let b := lower n f in if lift0 n b == f then Some b else None.

Lemma lifted n t : ambient n (lift0 n t) = Some t.
Proof.
  unfold ambient, lower. have eq := lower_list_lift n [t].
  cbn [lower_list map] in eq. injection eq as eq. now rw eq eqb_refl.
Qed.
Lemma recovered n f t : ambient n f = Some t -> f = lift0 n t.
Proof.
  unfold ambient. destruct (eqb_spec (lift0 n (lower n f)) f); [now intros [= <-]|discriminate].
Qed.

Definition call h (t : term) :=
  match t with
  | tApp _ _ s _ _ (tRel r) (tRel 0) => (r == h) && negb (Sort.is_propositional s)
  | _ => false end.

Definition finish i h (f x : term) :=
  match x with
  | tRel 0 => if f == tRel h then Some [] else None
  | _ => if call h x then
           obind (ambient (S h) f) (fun b => Some [entry b (step_type i)])
         else None
  end.

Definition valid_case i ci (p : predicate term) (z s : branch term) :=
  (ci.(ci_ind) == i) && NestedListGuard.is_nilb p.(puinst) && NestedListGuard.is_nilb p.(pparams) && NestedListGuard.is_nilb p.(pindices) &&
  negb (Sort.is_propositional p.(psort)) &&
  (#|z.(bcontext)| == 0) && (#|s.(bcontext)| == 1) &&
  (z.(bbody) == tConstruct i 0 [] []).

Fixpoint chain i h (t : term) : option (list fix_obligation) :=
  match t with
  | tCase ci p (tRel 0) [z;s] =>
    if valid_case i ci p z s then chain i (S h) s.(bbody) else None
  | tApp _ _ sc _ _ f x =>
    if (3 <=? h) && negb (Sort.is_propositional sc) then finish i h f x else None
  | _ => None
  end.

Definition unary i (m : mutual_inductive_body) :=
  (m.(ind_npars) == 0) && (#|abstract_ind_instance m| == 0) &&
  match nth_error m.(ind_bodies) i.(inductive_ind) with
  | Some b => negb (Sort.is_propositional b.(ind_sort)) &&
    match b.(ind_kelim), b.(ind_ctors) with
    | Some _, [z;s] =>
      (#|z.(cstr_args)| == 0) &&
      match s.(cstr_args) with
      | [a] => (match a.(decl_body) with None => true | Some _ => false end) && (RecursionSyntax.strip_up a.(decl_type) == ty i)
      | _ => false
      end
    | _, _ => false
    end
  | _ => false
  end.

Definition check (lk : kername -> option mutual_inductive_body) (mf : mfixpoint) :=
  match mf with
  | [d] =>
    match d.(rarg), d.(dtype), d.(dbody) with
    | 0, tProd _ _ sc (tInd i [] []) B, tLambda _ _ _ _ _ body =>
      obind (lk i.(inductive_mind)) (fun md =>
      if negb (Sort.is_propositional sc) && (B == ty i) && unary i md
      then obind (chain i 1 body) (fun obs => Some (entry (tConstruct i 0 [] []) (ty i) :: obs))
      else None)
    | _, _, _ => None
    end
  | _ => None
  end.

Lemma end_view i h f x obs : finish i h f x = Some obs ->
  (x = tRel 0 /\ f = tRel h /\ obs = []) \/
  exists na sa sb A B b,
    x = tApp na sa sb A B (tRel h) (tRel 0) /\ Sort.is_propositional sb = false /\
    f = lift0 (S h) b /\ obs = [entry b (step_type i)].
Proof.
  unfold finish. destruct x; try discriminate.
  - destruct n; [|discriminate]. destruct (eqb_spec f (tRel h)); [|discriminate].
    intros [= <-]. now left.
  - destruct (call _ _) eqn:c; [|discriminate].
    destruct (ambient _ _) eqn:a; [|discriminate]. intros [= <-]. right.
    destruct x3; try discriminate. destruct x4; try discriminate. destruct n0; [|discriminate].
    apply andb_prop in c as [e r]. apply eqb_eq in e. subst.
    do 6 eexists. split; [reflexivity|]. split; [now apply negb_true_iff|].
    exact (conj (recovered _ _ _ a) eq_refl).
Qed.

Lemma case_view i ci p z s : valid_case i ci p z s = true ->
  ci.(ci_ind) = i /\ p.(puinst) = [] /\ p.(pparams) = [] /\ p.(pindices) = [] /\
  Sort.is_propositional p.(psort) = false /\ #|z.(bcontext)| = 0 /\
  #|s.(bcontext)| = 1 /\ z.(bbody) = tConstruct i 0 [] [].
Proof.
  unfold valid_case. intros ok. repeat rw andb_true_iff in ok.
  destruct ok as [[[[[[[a b] c] d] e] f] g] h].
  apply eqb_eq in a,f,g,h. apply negb_true_iff in e.
  destruct (puinst p); try discriminate. destruct (pparams p); try discriminate. destruct (pindices p); try discriminate. now repeat split.
Qed.

Lemma chain_inst σ i h t obs : 0 < h -> chain i h t = Some obs ->
  chain i h (inst (up (S h) σ) t) = Some (map (inst_ob σ) obs).
Proof.
  induction t using term_forall_list_ind in h |- *; intros pos ok; try discriminate.
  - cbn [chain] in ok. destruct (_ && _) eqn:r; [|discriminate].
    cbn [inst chain]. rw r.
    destruct (end_view _ _ _ _ _ ok) as [[-> [-> ->]]|(a & b & c & A & B & m & -> & rel & -> & ->)].
    + cbn [inst]. rw !up_lt //; try lia.
    + rw (inst_ext _ _ (@up_Upn (S h) σ) (lift0 (S h) m)) inst_upn_lift. cbn [inst]. rw !up_lt; try lia.
      cbn [finish call]. rw eqb_refl rel lifted. cbn [obind andb negb map]. unfold inst_ob. cbn [entry ob_ctx ob_term ob_type ob_sort length]. rw (inst_ext _ _ (up_0 σ) m). reflexivity.
  - destruct t; try discriminate. destruct n; [|discriminate].
    match goal with l : list (branch term) |- _ => rename l into brs end. destruct brs as [|z [|s [|]]]; try discriminate.
    cbn [chain] in ok. destruct (valid_case _ _ _ _ _) eqn:v; [|discriminate].
    destruct (case_view _ _ _ _ _ v) as [a [b [c [d [e [f [j k]]]]]]].
    cbn [inst]. rw (up_lt (S h) σ 0 (Nat.lt_0_succ h)). cbn [chain].
    cbn [inst_branches inst_branch inst_predicate map valid_case map_branch map_predicate
      bbody bcontext ci_ind pparams pindices puinst psort].
    unfold valid_case. cbn [inst_predicate inst_branch map_branch map_predicate
      bbody bcontext ci_ind pparams pindices puinst psort].
    rw b c d e k j f a !inst_up_up. change (eq_inductive i i) with (i == i). rw eqb_refl. cbn [inst map]. rw !eqb_refl.
    inversion X0 as [|? ? _ rest]; subst. inversion rest as [|? ? [_ ih] _]; subst. exact (ih _ (Nat.lt_0_succ h) ok).
Qed.

Lemma chain_su u i h t obs : chain i h t = Some obs ->
  chain i h (subst_instance u t) = Some (map (si_ob u) obs).
Proof.
  induction t using term_forall_list_ind in h |- *; intros ok; try discriminate.
  - cbn [chain] in ok. destruct (_ && _) eqn:r; [|discriminate].
    cbn. rw is_propositional_subst_instance_univ r.
    destruct (end_view _ _ _ _ _ ok) as [[-> [-> ->]]|(a & b & c & A & B & m & -> & rel & -> & ->)].
    + unfold finish. now rw eqb_refl.
    + cbn. rw eqb_refl is_propositional_subst_instance_univ rel.
      unfold lift0. rw subst_instance_lift lifted. unfold si_ob, entry, step_type, ty. cbn [ob_type ob_term ob_sort subst_instance subst_instance_constr]. rw (closedu_subst_instance_univ u Sort.type0 eq_refl). reflexivity.
  - destruct t; try discriminate. destruct n; [|discriminate].
    match goal with l : list (branch term) |- _ => rename l into brs end.
    destruct brs as [|z [|s [|]]]; try discriminate.
    cbn [chain] in ok. destruct (valid_case _ _ _ _ _) eqn:v; [|discriminate].
    destruct (case_view _ _ _ _ _ v) as [a [b [c [d [e [f [j k]]]]]]].
    cbn. unfold valid_case. cbn [map_predicate map_branch bcontext bbody ci_ind puinst pparams pindices psort].
    rw a b c d is_propositional_subst_instance_univ e k.
    cbn. rw f j. change (eq_inductive i i) with (i == i). rw !eqb_refl.
    inversion X0 as [|? ? _ rest]; subst. inversion rest as [|? ? [_ ih] _]; subst. exact (ih _ ok).
Qed.

Lemma check_view lk mf obs : check lk mf = Some obs ->
  exists d na sa sc i n s r A B t m l,
  mf = [d] /\ d.(rarg) = 0 /\ d.(dtype) = tProd na sa sc (ty i) (ty i) /\
  d.(dbody) = tLambda n s r A B t /\ lk i.(inductive_mind) = Some m /\
  unary i m = true /\ Sort.is_propositional sc = false /\ chain i 1 t = Some l /\
  obs = entry (tConstruct i 0 [] []) (ty i) :: l.
Proof.
  destruct mf as [|d [|]]; try discriminate. unfold check.
  destruct (rarg d) eqn:ar; [|discriminate].
  destruct (dtype d) eqn:tyd; try discriminate.
  destruct t1; try discriminate. destruct ui; try discriminate. destruct args; try discriminate.
  destruct (dbody d) eqn:bod; try discriminate.
  destruct (lk _) as [m|] eqn:lkd; [|discriminate]. cbn [obind].
  destruct (_ && unary _ _) eqn:ok; [|discriminate].
  destruct (chain _ _ _) as [l|] eqn:ch; [|discriminate]. intros [= <-].
  apply andb_prop in ok as [ok u]. apply andb_prop in ok as [srt typ].
  apply negb_true_iff in srt. apply eqb_eq in typ. subst.
  do 13 eexists. split; [reflexivity|]. split; [exact ar|]. split; [exact tyd|].
  split; [exact bod|]. split; [exact lkd|]. split; [exact u|]. split; [exact srt|].
  exact (conj ch eq_refl).
Qed.

Lemma check_inst lk mf obs σ : check lk mf = Some obs ->
  check lk (inst_mfix mf σ) = Some (map (inst_ob σ) obs).
Proof.
  intros ok. destruct (check_view _ _ _ ok) as
    (d & na & sa & sc & i & n & s & r & A & B & t & m & l & -> & ar & typ & bod & lk0 & un & rel & ch & ->).
  cbn [check inst_mfix map map_def rarg dtype dbody length].
  rw ar typ bod. cbn [inst ty]. rw lk0. cbn [obind]. rw rel eqb_refl un.
  rw inst_up_up (chain_inst σ _ _ _ _ (Nat.lt_0_succ _) ch). reflexivity.
Qed.

Lemma check_su lk mf obs u : check lk mf = Some obs ->
  check lk (subst_instance_mfix mf u) = Some (map (si_ob u) obs).
Proof.
  intros ok. destruct (check_view _ _ _ ok) as
    (d & na & sa & sc & i & n & s & r & A & B & t & m & l & -> & ar & typ & bod & lk0 & un & rel & ch & ->).
  cbn [check subst_instance_mfix map map_def_su rarg dtype dbody].
  rw ar typ bod. cbn. rw lk0. cbn [obind]. rw is_propositional_subst_instance_univ rel eqb_refl un.
  rw (chain_su u _ _ _ _ ch). cbn [obind andb negb map]. f_equal. f_equal.
  symmetry. exact (fixed_ob_su u (entry (tConstruct i 0 [] []) (ty i)) eq_refl).
Qed.

Lemma unary_view i m : unary i m = true ->
  m.(ind_npars) = 0 /\ #|abstract_ind_instance m| = 0 /\
  exists id z s a,
    nth_error m.(ind_bodies) i.(inductive_ind) = Some id /\
    Sort.is_propositional id.(ind_sort) = false /\ id.(ind_kelim) <> None /\
    id.(ind_ctors) = [z;s] /\ #|z.(cstr_args)| = 0 /\ s.(cstr_args) = [a] /\
    a.(decl_body) = None /\ RecursionSyntax.strip_up a.(decl_type) = ty i.
Proof.
  unfold unary. intros ok. apply andb_prop in ok as [p ok].
  apply andb_prop in p as [p q]. apply eqb_eq in p,q. split; [assumption|]. split; [assumption|].
  destruct (nth_error _ _) as [b|]; [|discriminate].
  apply andb_prop in ok as [r ok]. apply negb_true_iff in r.
  destruct (ind_kelim b) as [elim|] eqn:e; [|discriminate].
  destruct (ind_ctors b) as [|z [|s [|]]] eqn:c; try discriminate.
  apply andb_prop in ok as [l ok]. apply eqb_eq in l.
  destruct (cstr_args s) as [|a [|]] eqn:d; try discriminate.
  apply andb_prop in ok as [h t]. apply eqb_eq in t.
  destruct (decl_body a) eqn:f; [discriminate|].
  exists b,z,s,a. repeat split; congruence.
Qed.

Definition handler ihs := branch_call 1 0 0 0 [0] ihs.

Lemma deep_call k ihs na sa sb A B : 0 < k ->
  abstract 2 1 #|ihs| (handler ihs) k []
    (tApp na sa sb A B (tRel (k+2)) (tRel 0)) = None.
Proof.
  intros lt. cbn [abstract]. destruct (abstract _ _ _ _ _ _ A); [|reflexivity].
  destruct (abstract _ _ _ _ _ _ B); [|reflexivity]. cbn [obind].
  rw (proj2 (Nat.leb_gt _ _) (ltac:(lia) : 0 < k+2))
     Nat.leb_refl (proj2 (Nat.ltb_lt _ _) (ltac:(lia) : k+2 < k+2+1)).
  unfold abstract_var. rw (proj2 (Nat.ltb_lt _ _) lt).
  replace (k+2+1-1-(k+2)) with 0 by lia.
  unfold handler, branch_call. cbn.
  now rw (proj2 (Nat.leb_gt _ _) (ltac:(lia) : 0 < k + #|ihs|)).
Qed.

(** Direct structural abstraction stops at the outer branch, so it
    cannot consume a recursive call on a newly bound predecessor. *)
Lemma chain_deep i k t obs ihs :
  chain i (k+2) t = Some obs ->
  abstract 2 1 #|ihs| (handler ihs) k [] t = None.
Proof.
  induction t using term_forall_list_ind in k |- *; intros ok; try discriminate.
  - cbn [chain] in ok. destruct (_ && _) eqn:r; [|discriminate].
    apply andb_prop in r as [r _]. apply Nat.leb_le in r.
    destruct (end_view _ _ _ _ _ ok) as [[-> [-> ->]]|(a & b & c & A & B & m & -> & rel & -> & ->)].
    + apply deep_call. lia.
    + generalize (deep_call k ihs a b c A B (ltac:(lia))). generalize (tApp a b c A B (tRel (k+2)) (tRel 0)).
      intros x hx. cbn [abstract]. rw hx. destruct (abstract _ _ _ _ _ _ t1); [|reflexivity].
      now destruct (abstract _ _ _ _ _ _ t2).
  - destruct t; try discriminate. destruct n; [|discriminate].
    match goal with l : list (branch term) |- _ => rename l into brs end.
    destruct brs as [|z [|s [|]]]; try discriminate.
    cbn [chain] in ok. destruct (valid_case _ _ _ _ _) eqn:v; [|discriminate].
    destruct (case_view _ _ _ _ _ v) as [a [b [c [d [e [f [j w]]]]]]].
    inversion X0 as [|? ? _ rest]; subst. inversion rest as [|? ? [_ ih] _]; subst.
    specialize (ih (S k) ok).
    cbn [abstract map]. rw c d j w. cbn [map map_option_out obind abstract].
    rw ih (proj2 (Nat.leb_gt _ _) (ltac:(lia) : 0 < k+2)).
    now destruct (abstract _ _ _ _ _ _ (preturn p)).
Qed.

Lemma root i t obs : chain i 1 t = Some obs ->
  exists ci p z s, t = tCase ci p (tRel 0) [z;s] /\
   valid_case i ci p z s = true /\ chain i 2 s.(bbody) = Some obs.
Proof.
  destruct t; try discriminate. destruct t; try discriminate. destruct n; [|discriminate].
  match goal with l : list (branch term) |- _ => rename l into brs end.
  destruct brs as [|z [|s [|]]]; try discriminate.
  cbn [chain]. destruct (valid_case _ _ _ _) eqn:v; [|discriminate].
  intros ok. do 4 eexists. exact (conj eq_refl (conj v ok)).
Qed.

Lemma incompatible lk mf obs :
  check lk mf = Some obs -> fix_obligations_lk lk mf = None.
Proof.
  intros ok. destruct (check_view _ _ _ ok) as
    (d & na & sa & sc & i & n & s & r & A & B & t & m & l & -> & ar & typ & bod & lk0 & un & rel & ch & ->).
  destruct (root _ _ _ ch) as (ci & p & z & b & -> & valid & tail).
  destruct (case_view _ _ _ _ _ valid) as [e [pu [pars [idx [sorts [lz [lb zero]]]]]]].
  destruct (unary_view _ _ un) as (np & _ & id & cz & cs & a & hi & _ & _ & ct & _ & args & _).
  unfold fix_obligations_lk. cbn [map]. unfold def_shape_lk. rw ar typ bod.
  cbn [obind strip_prods strip_up strip_up_s ty]. rw lk0. cbn [obind].
  destruct (_ && (map strip_lifts _ == _)); [|reflexivity].
  cbn [strip_lambdas peel_lambdas strip_prods_s obind]. rw e.
  destruct (_ && (_ == i)); [|reflexivity].
  destruct (_ && indices_ok _ _ _ _ _ _); [|reflexivity].
  cbn [map_option_out obind forallb uniform_block fs_ind andb]. rw lk0.
  destruct recargs_prefix_ok; [|reflexivity].
  cbn [map]. unfold def_obligations. cbn [fs_ind]. rw hi. cbn [obind fs_p fs_brs].
  destruct (_ && wf_branchesb _ _); [|reflexivity].
  rw pars idx. cbn [map map_option_out obind].
  destruct (_ && (Sort.is_propositional _ == _)); [|reflexivity].
  destruct ([] == fs_idxs _); [|reflexivity].
  rw ct. cbn [mapi mapi_rec combine].
  destruct (branch_obligation _ _ _ _ _ _ _ 0 _ _); [|reflexivity].
  unfold branch_obligation. rw args lb.
  cbn [fs_ind fs_p fs_rest fs_tele fs_nidx fs_nfixed fs_nup length map Nat.eqb obind].
  destruct (case_branch_type _ _ _ _ _ _ _ _).
  destruct (ih_entries _ _ _ _ _ _ _) as [ihs|]; [|reflexivity].
  cbn [obind Nat.add Nat.sub].
  have H := chain_deep i 0 _ _ ihs tail. unfold handler in H. rw H.
  reflexivity.
Qed.
End NestedMatches.
