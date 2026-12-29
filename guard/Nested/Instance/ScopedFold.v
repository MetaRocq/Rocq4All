(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICLiftSubst PCUICGuard PCUICCumulativitySpec PCUICReflect PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape PCUICNestedListGuard.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets SetModelGuardSpecification
  ModelNestedFix ModelSpine.

Module Type FoldBase (Z : IZFU).
Include SetModelGuardSpecification.SetModelGuardSpecification Z.
End FoldBase.

Module ScopedFold (Import Z : IZFU) (D : FoldBase Z).
Module F := ModelNestedFix.ModelNestedFixF Z D.
Module Ls := ModelSpine.ModelSpineF Z D.
Import D D.L Ls.
Set Default Goal Selector "!".

(** Unfold a typed singleton at a full tuple of arguments. The tuple
    supplies the first graph entry, even for dependent products. *)
Lemma helper_unfold g v γ (d : def sort term) a args Δ T inner :
  let m := S #|args| in
  let f := interp g v γ (tFix [d] 0) in
  FixShape.strip_prods m d.(dtype) = Some (Δ,T) ->
  FixShape.relprods m d.(dtype) ->
  FixShape.strip_lambdas m d.(dbody) = Some inner ->
  f ∈ interp g v γ d.(dtype) ->
  headok g v γ (tFix [d] 0) ->
  dom_ok g v γ [d] ->
  tup (a::args) ∈ dsetn g v m d.(dtype) γ ->
  apps f (a::args) ≡ interp g v (ctx_env m (List.rev (a::args)) (ctx_env 1 [f] γ)) inner.
Proof.
  intros m f shape rel strip typed hok hdom domain.
  assert (unfolded : f ≡ interp g v (ctx_env 1 [f] γ) d.(dbody)).
  { exact (F.typed_singleton_unfold g v γ d hok). }
  assert (hsem : dom_sem g v m d.(dtype) γ (ctx_env 1 [f] γ) d.(dbody)).
  { refine (hdom [f] eq_refl _ 0 m inner (le_n 1) strip rel).
    intros k hk. destruct k; [exact typed|cbn in hk; lia]. }
  refine (trans (sym (uncn_tup m _ _ _ f (a::args) shape eq_refl)) _).
  refine (trans (fequal (fun h => uncn m d.(dtype) h (tup (a::args))) unfolded) _).
  refine (trans (uncn_lambdas g v m d.(dtype) γ d.(dbody) inner (ctx_env 1 [f] γ) (tup (a::args)) strip rel
    hsem domain) _).
  apply interp_ext. exact (tenvn_tup (a::args) _).
Qed.

(** The list fold uses only variables and applications in its two
    branches. Track the computational sort and ignore cached types. *)
Inductive expr : Set :=
| var (i : nat)
| ap (f a : expr).

Inductive implements : term -> expr -> Prop :=
| impl_var i : implements (tRel i) (var i)
| impl_app na s r A B t u f a : Sort.is_propositional r = false ->
    implements t f -> implements u a -> implements (tApp na s r A B t u) (ap f a)
| impl_up s r t e : implements t e -> implements (tUp s r t) e
| impl_upA s r t e : implements t e -> implements (tUpA s r t) e.

Fixpoint eval (γ : nat -> ZFSet) e :=
  match e with var i => γ i | ap f a => app (eval γ f) (eval γ a) end.

Lemma eval_sound g v γ t e : implements t e -> interp g v γ t ≡ eval γ e.
Proof.
  induction 1; cbn [interp eval]; try reflexivity; try assumption.
  rw H. now apply fequal2.
Qed.

Definition tail_call := ap (ap (ap (ap (ap (var 7) (var 6)) (var 5)) (var 4)) (var 3)) (var 0).
Definition cons_body := ap (ap (ap (var 3) (var 1)) (var 0)) tail_call.

Section Lists.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) g (env : guard_environment (cf:=cf) Σ g)
  (i : inductive) md id nilc consc h t
  (decl : declared_inductive Σ i md id)
  (sort : Sort.is_propositional id.(ind_sort) = false)
  (ctors : id.(ind_ctors) = [nilc;consc])
  (fields : consc.(cstr_args) = [t;h])
  (hd : h.(decl_body) = None) (tl : t.(decl_body) = None).

Lemma cons_fields u v params indices a xs :
  g.(g_branch) i 1 u v params indices (cons_value a xs) ≡ [xs;a].
Proof.
  refine (trans (ge_branch Σ g env i 1 md id u v params indices _ decl consc
    ltac:(now rw ctors)) _).
  unfold branch_sem. rw ctors. cbn [nth_error].
  rw (branch_fields_rel _ _ _ _ sort) fields.
  have count : context_assumptions [t;h] = 2 by cbn; rw tl hd.
  rw count.
  assert (decoded : branch_bs id 2 (cons_value a xs) ≡ [a;xs]).
  { have E := dec_ctor_val id 1 [a;xs] sort. unfold ctor_val in E. now rw sort in E. }
  refine (trans (fequal (fun bs => map (tenv g _ (ctel consc) _ bs) (seq 0 #|[t;h]|)) decoded) _).
  unfold ctel. rw fields. cbn. now rw hd tl.
Qed.
End Lists.

(** The same unfolding applies to a local helper with captured
    parameters and to the declared fold with four fixed parameters. *)
Section Computation.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) g (env : guard_environment (cf:=cf) Σ g)
  (i : inductive) md id nilc consc h t
  (decl : declared_inductive Σ i md id)
  (informative : Sort.is_propositional id.(ind_sort) = false)
  (ctors : id.(ind_ctors) = [nilc;consc])
  (fields : consc.(cstr_args) = [t;h])
  (hd : h.(decl_body) = None) (tl : t.(decl_body) = None).

Context (v : valuation) (γ : nat -> ZFSet) (d : def sort term)
  (prefix : list ZFSet) (Δ : context) (T : term) (ci : case_info)
  (p : predicate term) (z s : branch term) (base step : expr).
Let m := S #|prefix|.
Let f := interp g v γ (tFix [d] 0).
Let args x := prefix ++ [x].
Let E x := ctx_env m (x :: List.rev prefix) (ctx_env 1 [f] γ).
Context (prods : FixShape.strip_prods m d.(dtype) = Some (Δ,T))
  (rel : FixShape.relprods m d.(dtype))
  (body : FixShape.strip_lambdas m d.(dbody) = Some (tCase ci p (tRel 0) [z;s]))
  (which : ci.(ci_ind) = i) (comp : Sort.is_propositional p.(psort) = false)
  (lz : #|z.(bcontext)| = 0) (ls : #|s.(bcontext)| = 2)
  (ez : implements z.(bbody) base) (es : implements s.(bbody) step)
  (typed : f ∈ interp g v γ d.(dtype))
  (hok : headok g v γ (tFix [d] 0)) (hdom : dom_ok g v γ [d]).

Definition accepts x := tup (args x) ∈ dsetn g v m d.(dtype) γ.

Lemma at_case x : accepts x ->
    apps f (args x) ≡ interp g v (E x) (tCase ci p (tRel 0) [z;s]).
Proof.
  unfold accepts, E.
  have len : #|args x| = m by unfold args, m; rw length_app; cbn; lia.
  have revx : List.rev (args x) = x :: List.rev prefix by unfold args; rw List.rev_app_distr.
  rw -revx. destruct (args x) as [|a rest]; [discriminate|].
  cbn [length] in len. rw -len. refine (helper_unfold g v γ d a rest Δ T _ _ _ _ typed hok hdom); rw len; assumption.
Qed.

Lemma at_nil : accepts nil_value ->
    apps f (args nil_value) ≡ eval (E nil_value) base.
Proof.
  intro ok. refine (trans (at_case _ ok) _).
  cbn [interp]. rw comp. cbn [mapi mapi_rec].
  match goal with |- case_sel _ ?vs ≡ _ =>
    refine (trans (case_sel_ctor 0 _ vs ltac:(cbn; lia)) _) end.
  cbn [nth]. rw lz. refine (trans _ (eval_sound g v _ _ _ ez)).
  apply interp_ext. intro q. unfold ctx_env. now rw Nat.sub_0_r.
Qed.

Lemma at_cons a xs : accepts (cons_value a xs) ->
    apps f (args (cons_value a xs)) ≡
      eval (ctx_env 2 [xs;a] (E (cons_value a xs))) step.
Proof.
  intro ok. refine (trans (at_case _ ok) _).
  cbn [interp]. rw comp which. cbn [mapi mapi_rec].
  match goal with |- case_sel _ ?vs ≡ _ =>
    refine (trans (case_sel_ctor 1 _ vs ltac:(cbn; lia)) _) end.
  cbn [nth]. rw ls. refine (trans _ (eval_sound g v _ _ _ es)).
  refine (fequal (fun bs => interp g v (ctx_env 2 bs (E (cons_value a xs))) s.(bbody)) _).
  exact (cons_fields Σ g env i md id nilc consc h t decl informative ctors fields hd tl _ _ _ _ _ _).
Qed.
End Computation.

(** The fixed arguments are A, Q, nil and cons for a global fold.
    A unary local helper captures cons and nil outside its recursive
    binder. Its branch environment starts with tail, head, list, self,
    cons, nil. *)
Definition local_step := ap (ap (ap (var 4) (var 1)) (var 0)) (ap (var 3) (var 0)).

Inductive layout (γ : nat -> ZFSet) (b c : ZFSet) :
    list ZFSet -> expr -> expr -> Prop :=
| global_fold A Q : layout γ b c [A;Q;b;c] (var 2) cons_body
| local_fold : γ 0 = c -> γ 1 = b -> layout γ b c [] (var 3) local_step.

Definition apply_step c a xs y := app (app (app c a) xs) y.

Fixpoint run b c l :=
  match l with
  | [] => b
  | a::xs => apply_step c a (spine xs) (run b c xs)
  end.

Fixpoint tails (P : ZFSet -> SProp) l : SProp :=
  P (spine l) ∧ match l with [] => TrueS | _::xs => tails P xs end.

(** Declarations only restrict the arity and the two constructor fields.
    The motive, universe instance, and annotations of each application
    can differ between calls. *)
Record list_shape (Σ : global_env_ext) (i : inductive) : Prop := {
  two_constructors : exists md id nilc consc h t,
    declared_inductive Σ i md id /\ Sort.is_propositional id.(ind_sort) = false /\
    id.(ind_ctors) = [nilc;consc] /\ consc.(cstr_args) = [t;h] /\
    h.(decl_body) = None /\ t.(decl_body) = None
}.

Definition fold_body i (d : def sort term) γ prefix b c :=
  let m := S #|prefix| in
  exists Δ T ci p z s base step,
    FixShape.strip_prods m d.(dtype) = Some (Δ,T) /\ FixShape.relprods m d.(dtype) /\
    FixShape.strip_lambdas m d.(dbody) = Some (tCase ci p (tRel 0) [z;s]) /\
    ci.(ci_ind) = i /\ Sort.is_propositional p.(psort) = false /\
    #|z.(bcontext)| = 0 /\ #|s.(bcontext)| = 2 /\
    implements z.(bbody) base /\ implements s.(bbody) step /\ layout γ b c prefix base step.

Lemma fold_run {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) g (env : guard_environment (cf:=cf) Σ g)
    i (shape : list_shape Σ i) v γ d prefix b c (syntax : fold_body i d γ prefix b c) :
    let f := interp g v γ (tFix [d] 0) in
    f ∈ interp g v γ d.(dtype) ->
    headok g v γ (tFix [d] 0) ->
    dom_ok g v γ [d] ->
    forall l, tails (accepts g v γ d prefix) l ->
      apps f (prefix ++ [spine l]) ≡ run b c l.
Proof.
  destruct shape as [(md & id & nilc & consc & h & t & decl & sort & ctors & fields & hd & tl)].
  destruct syntax as (Δ & T & ci & p & z & s & base & step & prods & rel & body &
    which & comp & lz & ls & ez & es & place).
  intros f typed hok hdom l. induction l as [|a l ih]; intros [valid rest].
  - refine (trans (at_nil g id v γ d prefix Δ T ci p z s base prods rel body
      comp lz ls ez typed hok hdom valid) _).
    destruct place as [A Q|hc hb]; [reflexivity|change (γ 1 ≡ b); now rw hb].
  - refine (trans (at_cons Σ g env i md id nilc consc h t decl sort ctors fields hd tl
      v γ d prefix Δ T ci p z s step prods rel body which comp lz ls es typed hok hdom a _ valid) _).
    specialize (ih rest). refine (trans _ (fequal (apply_step c a (spine l)) ih)).
    destruct place as [A Q|hc hb]; [reflexivity|].
    change (apply_step (γ 0) a (spine l) (app f (spine l)) ≡ apply_step c a (spine l) (app f (spine l))). now rw hc.
Qed.

Import NestedListGuard.
(** The original list representation proof only uses induction for the
    selected list declaration, its recursive universe and [genv_ok]. *)
Lemma list_representation (Σ : global_env) g (ok : genv_ok g) ind mdecl u v X x
    (induction_rule : forall P, declared_minductive Σ ind.(inductive_mind) mdecl ->
      rec_step g ind.(inductive_mind) mdecl u v P ->
      x ∈ g.(g_ind) ind u v [X] -> Box (P ind.(inductive_ind) [X] x))
    (instance_rule : forall i m b k c q dd Δ i' u' args s,
      declared_inductive Σ i m b -> nth_error b.(ind_ctors) k = Some c ->
      nth_error c.(cstr_args) q = Some dd -> dd.(decl_body) = None ->
      FixShape.decompose_prods dd.(decl_type) sProp = (Δ, tInd i' u' args, s) ->
      i'.(inductive_mind) = i.(inductive_mind) -> u' = abstract_ind_instance m) :
  list_shapedb Σ ind = true -> lookup_env Σ ind.(inductive_mind) = Some (InductiveDecl mdecl) ->
  #|u| = #|abstract_instance mdecl.(ind_universes)| ->
  x ∈ g.(g_ind) ind u v [X] ->
  exS (list ZFSet) (fun l => x ≡ spine l ∧ all_in (fun a => a ∈ X) l) ∧
  (forall b xs, x ≡ cons_value b xs -> xs ∈ g.(g_ind) ind u v [X]).
Proof.
  destruct ind as [kn j]. intros hsh hl hu hx. cbn in hl.
  enough (hB : Box (exS (list ZFSet) (fun l => x ≡ spine l ∧ all_in (fun a => a ∈ X) l) ∧
    (forall b xs, x ≡ cons_value b xs -> xs ∈ g.(g_ind) {| inductive_mind := kn; inductive_ind := j |} u v [X]))) by (destruct hB as [hB]; exact hB).
  have hd : declared_minductive Σ kn mdecl by exact (lookup_global_Some_if_In _ _ _ hl).
  unfold list_shapedb in hsh. cbn in hsh. rw hl in hsh.
  move/andP: hsh => [/andP [/andP [/andP [hj hnp] hpl] hnl] hb].
  apply eqb_eq in hj, hnp. subst j.
  destruct (ind_bodies mdecl) as [|b [|]] eqn:hbs; try discriminate.
  destruct (ind_ctors b) as [|cn [|cc [|]]] eqn:hcs; try discriminate.
  move/andP: hb => [/andP [/andP [/andP [/andP [ha0 ha2] hn0] hc2] hca] hpb].
  destruct (ind_params mdecl) as [|d0 [|]] eqn:hps; try discriminate.
  destruct (cstr_args cc) as [|dl [|da [|]]] eqn:hcc; try discriminate.
  destruct (cstr_args cn) eqn:hcn; try discriminate.
  unfold cons_argsb in hca. move/andP: hca => [hta htl].
  unfold plain_blockb in hpb. cbn in hpb. rw hl hbs in hpb. cbn in hpb.
  move/and3P: hpb => [_ /andP [hprop _] hlets]. rw hcs in hlets. cbn in hlets.
  rw hcc in hlets. cbn in hlets. move/andP: hlets => [_ hlc].
  have hdl : dl.(decl_body) = None.
  { move: hlc. destruct (decl_body dl), (decl_body da); cbn; try discriminate. auto. }
  have hda : da.(decl_body) = None.
  { move: hlc. destruct (decl_body dl), (decl_body da); cbn; try discriminate. auto. }
  have hd0 : d0.(decl_body) = None by (move: hnl; unfold no_letsb; cbn; destruct (decl_body d0); cbn; try discriminate; auto).
  pose (P := fun (j : nat) (a : list ZFSet) (y : ZFSet) =>
    exS (list ZFSet) (fun l => y ≡ spine l ∧ all_in (fun z => z ∈ nth 0 a ∅) l) ∧
    (forall b xs, y ≡ cons_value b xs -> xs ∈ g.(g_ind) {| inductive_mind := kn; inductive_ind := 0 |} u v [nth 0 a ∅])).
  refine (induction_rule P hd _ hx).
  intros j' idecl k cdecl pv iv bs hj' hk hpv hpt hfit hih.
  rw hbs in hj'. destruct j' as [|[]]; cbn in hj'; try discriminate. injection hj' as <-.
  unfold ctor_fits in hfit. rw hk in hfit. destruct hfit as [hlen [hts _]].
  destruct pv as [|p [|]]; cbn in hpv; try lia.
  unfold ctor_val. rw (negbTE hprop).
  rw hcs in hk. destruct k as [|[|k]]; cbn in hk; [| |destruct k; discriminate]; (have e := f_equal (fun o => match o with Some c => c | None => cdecl end) hk); cbn in e; destruct e; clear hk.
  - rw hcn in hlen. eapply eqS_nat_elim; [exact hlen|]. destruct bs; cbn; [|discriminate]. intros _.
    refine (mkAndS _ _); [exists []; exact (mkAndS (eqS_refl _) ttS)|].
    intros b' xs h. have h0 := tag_inj _ _ (fstS (pair_inj (tag 0) (enc []) (tag 1) (enc [b'; xs]) h)).
    eapply eqS_nat_elim; [exact h0|]. discriminate.
  - rw hcc in hlen. eapply eqS_nat_elim; [exact hlen|].
    cbn; rw hdl hda; cbn. destruct bs as [|b0 [|b1 []]]; cbn; try discriminate. intros _.
    move: hts hih. unfold ctel. rw hcc. cbn. rw hda hdl. cbn.
    have hta2 : decl_type da = tRel 0 by apply/eqb_eq. rw hta2.
    destruct (decl_type dl) eqn:htdl; try discriminate.
    destruct args as [|[] [|]]; try discriminate; destruct n as [|[|]]; try discriminate.
    have hi : ind = {| inductive_mind := kn; inductive_ind := 0 |} by apply/eqb_eq. subst ind.
    have hu0 : ui = abstract_ind_instance mdecl.
    { refine (instance_rule {| inductive_mind := kn; inductive_ind := 0 |} mdecl b 1 cc 0 dl [] _ ui [tRel 1] sProp _ _ _ hdl _ eq_refl).
      - split; [exact hd|cbn; rw hbs; reflexivity].
      - rw hcs; reflexivity.
      - rw hcc; reflexivity.
      - rw htdl; reflexivity. }
    subst ui.
    assert (hpe : forall i, penv g (PCUICUnivSubstitutionConv.subst_instance_valuation u v) mdecl [p] i ≡ scons p junk i).
    { intros i. unfold penv, ptel. rw hps. cbn. rw hd0. cbn. reflexivity. }
    cbn. intros [hb0 [hb1 _]] hih.
    have hp0 := hpe 0. cbn in hp0. have hb0' : b0 ∈ p := transpS (fun z => b0 ∈ z) hp0 hb0.
    have hb1a := transpS (fun z => b1 ∈ g.(g_ind) {| inductive_mind := kn; inductive_ind := 0 |} (abstract_ind_instance mdecl) (PCUICUnivSubstitutionConv.subst_instance_valuation u v) [z]) hp0 hb1.
    assert (hb1' : b1 ∈ g.(g_ind) {| inductive_mind := kn; inductive_ind := 0 |} u v [p]).
    { exact (transpS (fun z => b1 ∈ z) (g_ind_abstract _ ok mdecl u v _ [p] hu) hb1a). }
    have hrec := hih 0 dl [] {| inductive_mind := kn; inductive_ind := 0 |} (abstract_ind_instance mdecl) [tRel 1] sProp ltac:(rw hcc; reflexivity) hdl ltac:(rw htdl; reflexivity) eq_refl ∅ empty_in_oneS.
    cbn in hrec.
    destruct (hrec (transpS (fun z => b1 ∈ g.(g_ind) {| inductive_mind := kn; inductive_ind := 0 |} u v [z]) (sym hp0) hb1')) as [[l [e hl']] _].
    refine (mkAndS _ _); [|intros b' xs h; exact (transpS (fun z => z ∈ g.(g_ind) {| inductive_mind := kn; inductive_ind := 0 |} u v [p]) (fequal (fun l => nth 1 l ∅) (enc_inj [b0; b1] [b'; xs] eq_refl (sndS (pair_inj _ _ _ _ h)))) hb1')].
    exists (b0 :: l). refine (mkAndS _ _).
    + exact (transpS (fun z => cons_value b0 b1 ≡ cons_value b0 z) e (eqS_refl _)).
    + refine (mkAndS hb0' _). exact (transpS (fun z => all_in (fun a => a ∈ z) l) hp0 hl').
Qed.

(* A checked list declaration yields both the representation by a
   finite list of values and closure under taking the tail. *)
Lemma list_in_guard {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) g (env : guard_environment (cf:=cf) Σ g)
    i md u v X x
    (checked : list_shapedb Σ.1 i = true)
    (lookup : lookup_env Σ.1 i.(inductive_mind) = Some (InductiveDecl md))
    (finite : check_recursivity_kind (lookup_env Σ.1) i.(inductive_mind) Finite)
    (size : #|u| = #|abstract_instance md.(ind_universes)|)
    (sat : satisfies v (global_ext_constraints Σ)) :
    x ∈ g.(g_ind) i u v [X] ->
    exS (list ZFSet) (fun l => x ≡ spine l ∧ all_in (fun a => a ∈ X) l) ∧
    (forall b xs, x ≡ cons_value b xs -> xs ∈ g.(g_ind) i u v [X]).
Proof.
  refine (list_representation Σ.1 g (ge_ok _ _ env) i md u v X x _
    (ge_recinst _ _ env) checked lookup size).
  intros P decl step hy. constructor.
  exact (ge_rec Σ g env _ md u v P decl finite sat size step i.(inductive_ind) [X] x ltac:(now destruct i)).
Qed.


(** Descending through encoded constructor arguments only needs induction
    along the components of ordered pairs. This is a separate hypothesis
    on a set universe, since IZFU does not specify foundation. *)
Definition component (a x : ZFSet) : SProp :=
  forall P : ZFSet -> SProp,
    (forall b c, P (ZFpair b c) -> P b ∧ P c) ->
    (forall b c, x ≡ ZFpair b c -> P b ∧ P c) -> P a.

Definition pair_induction : SProp :=
  forall P : ZFSet -> SProp,
    (forall x, (forall a, component a x -> P a) -> P x) -> forall x, P x.

Lemma component_left a b : component a (ZFpair a b).
Proof. intros P _ h. exact (fstS (h a b (eqS_refl _))). Qed.
Lemma component_right a b : component b (ZFpair a b).
Proof. intros P _ h. exact (sndS (h a b (eqS_refl _))). Qed.
Lemma component_trans a b c : component a b -> component b c -> component a c.
Proof.
  intros h k P down start. refine (h P down _). intros x y e.
  exact (down _ _ (transpS P e (k P down start))).
Qed.

Lemma pair_induction_of_foundation
    (foundation : forall P : ZFSet -> SProp,
      (forall x, (forall y, y ∈ x -> P y) -> P x) -> forall x, P x) :
    pair_induction.
Proof.
  intros P step x.
  pose (Q := fun y => forall a, component a y -> P a).
  pose (R := fun y => Q y ∧ forall z, z ∈ y -> Q z).
  apply step. refine (fstS (foundation R _ x)).
  intros y ih. split; [|intros z hz; exact (fstS (ih z hz))].
  assert (children : forall b c, y ≡ ZFpair b c -> (P b ∧ Q b) ∧ (P c ∧ Q c)).
  { intros b c e.
    assert (h : {b;c} ∈ y).
    { refine (transpS (fun z => {b;c} ∈ z) (sym e) _).
      apply (sndS (ZFinpairing _ _ _)). right. reflexivity. }
    have both := sndS (ih _ h).
    assert (hb : b ∈ {b;c}) by (apply (sndS (ZFinpairing _ _ _)); left; reflexivity).
    assert (hc : c ∈ {b;c}) by (apply (sndS (ZFinpairing _ _ _)); right; reflexivity).
    exact (mkAndS (mkAndS (step b (both b hb)) (both b hb))
                  (mkAndS (step c (both c hc)) (both c hc))). }
  intros a below. refine (fstS (below (fun t => P t ∧ Q t) _ children)).
  intros b c [_ q]. split.
  - split; [exact (q b (component_left b c))|].
    intros z h. exact (q z (component_trans _ _ _ h (component_left b c))).
  - split; [exact (q c (component_right b c))|].
    intros z h. exact (q z (component_trans _ _ _ h (component_right b c))).
Qed.

Lemma component_enc bs j : j < #|bs| -> component (nth j bs ∅) (enc bs).
Proof.
  induction bs as [|a bs ih] in j |- *; cbn; [lia|].
  destruct j; cbn; intro lt; [apply component_left|].
  exact (component_trans _ _ _ (ih j ltac:(lia)) (component_right _ _)).
Qed.

Lemma component_spine (P : ZFSet -> SProp) l :
  (forall a, component a (spine l) -> P a) -> all_in P l.
Proof.
  induction l as [|a l ih]; intros h; [constructor|]. split.
  - apply h. exact (component_trans _ _ _ (component_left a (enc [spine l])) (component_right _ _)).
  - apply ih. intros b hb. apply h.
    refine (component_trans _ _ _ hb _).
    exact (component_trans _ _ _ (component_left (spine l) ∅)
      (component_trans _ _ _ (component_right a _) (component_right _ _))).
Qed.

Lemma list_by_components (induction_rule : pair_induction) {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) g (env : guard_environment (cf:=cf) Σ g)
    i md u v X x
    (checked : list_shapedb Σ.1 i = true)
    (lookup : lookup_env Σ.1 i.(inductive_mind) = Some (InductiveDecl md))
    (size : #|u| = #|abstract_instance md.(ind_universes)|)
    (sat : satisfies v (global_ext_constraints Σ)) :
    x ∈ g.(g_ind) i u v [X] ->
    exS (list ZFSet) (fun l => x ≡ spine l ∧ all_in (fun a => a ∈ X) l) ∧
    (forall b xs, x ≡ cons_value b xs -> xs ∈ g.(g_ind) i u v [X]).
Proof.
  refine (list_representation Σ.1 g (ge_ok _ _ env) i md u v X x _
    (ge_recinst _ _ env) checked lookup size).
  intros P decl step hx.
  unfold list_shapedb in checked. rw lookup in checked.
  move/andP: checked => [/andP [/andP [/andP [j np] _] _] ok].
  apply eqb_eq in j, np.
  destruct (ind_bodies md) as [|b [|]] eqn:bs; try discriminate.
  destruct (ind_ctors b) as [|cn [|cc [|]]] eqn:ctors; try discriminate.
  move/andP: ok => [/andP [/andP [/andP [_ hn] _] args] block].
  unfold plain_blockb in block. rw lookup bs j in block. cbn in block.
  move/and3P: block => [_ /andP [sort _] nolets]. rw ctors in nolets.
  destruct (cstr_args cc) as [|dl [|da [|]]] eqn:fields; try discriminate.
  destruct (cstr_args cn) eqn:nilargs; try discriminate.
  cbn in nolets. rw fields in nolets. cbn in nolets.
  move/andP: nolets => [_ nolets].
  have no : dl.(decl_body) = None /\ da.(decl_body) = None.
  { destruct (decl_body dl), (decl_body da); cbn in nolets; try discriminate; auto. }
  destruct no as [hl ha].
  unfold cons_argsb in args. move/andP: args => [hta htl]. apply eqb_eq in hta.
  have hi : nth_error md.(ind_bodies) i.(inductive_ind) = Some b by now rw bs j.
  have info : ind_informative b by (left; rw ctors; discriminate).
  constructor. revert x X hx.
  refine (induction_rule (fun x => forall X, x ∈ g.(g_ind) i u v [X] -> P i.(inductive_ind) [X] x) _).
  intros x ih X hx.
  destruct (ge_ind_sub _ _ env i md b u v [X] x (conj decl hi) info sat hx) as [[_ ht] [sem _]].
  destruct (sndS (fstS (ZFincomp _ _ _) sem)) as [k [vs [ex fit]]].
  rw np in ht fit.
  refine (transpS (P _ _) (sym ex) _).
  destruct (nth_error b.(ind_ctors) k) as [c|] eqn:hk; [|unfold ctor_fits in fit; rw hk in fit; destruct fit].
  refine (step _ _ _ _ [X] [] vs hi hk (eq_sym np) ht fit _).
  intros q dd Δ i' u' args' s hq hd decomp mind e he mem.
  rw ctors in hk. destruct k as [|[|k]]; cbn in hk; [| |destruct k; discriminate]; injection hk as <-.
  - rw nilargs in hq. destruct q; discriminate.
  - rw fields in hq. destruct q as [|[|q]]; cbn in hq; [| |destruct q; discriminate]; injection hq as <-.
    + destruct (decl_type dl) eqn:htdl; try discriminate.
      destruct args as [|[] [|]]; try discriminate; destruct n as [|[|]]; try discriminate.
      apply eqb_eq in htl. subst ind. cbn in decomp. injection decomp as <- <- <- <- <-.
      apply ih; [|exact mem].
      unfold ctor_fits in fit. rw ctors in fit. destruct fit as [len _].
      rw fields in len. cbn in len. rw hl ha in len. cbn in len.
      eapply eqS_nat_elim; [exact len|]. destruct vs as [|a [|t []]]; cbn; try discriminate. intros _.
      unfold ctel. rw fields. cbn. rw ha hl. cbn.
      refine (transpS (component t) (sym ex) _). unfold ctor_val. rw (negbTE sort).
      exact (component_trans _ _ _ (component_left t ∅)
        (component_trans _ _ _ (component_right a _) (component_right _ _))).
    + rw hta in decomp. discriminate.
Qed.

Lemma tup_append l r : tup (l ++ r) = tupcat l (tup r).
Proof. induction l; cbn [List.app tup tupcat]; congruence. Qed.

Lemma checked_shape (Σ : global_env_ext) ind md :
    list_shapedb Σ.1 ind = true ->
    lookup_env Σ.1 ind.(inductive_mind) = Some (InductiveDecl md) -> list_shape Σ ind.
Proof.
  unfold list_shapedb. intros check lk. rw lk in check.
  move/andP: check => [/andP [/andP [/andP [j _] _] _] ok].
  apply eqb_eq in j.
  destruct (ind_bodies md) as [|b [|]] eqn:bs; try discriminate.
  destruct (ind_ctors b) as [|cn [|cc [|]]] eqn:ctors; try discriminate.
  move/andP: ok => [/andP [_ args] block].
  unfold plain_blockb in block. rw lk bs j in block. cbn in block.
  move/and3P: block => [_ /andP [sort _] nolets]. rw ctors in nolets.
  destruct (cstr_args cc) as [|dl [|da [|]]] eqn:fields; try discriminate.
  constructor. exists md,b,cn,cc,da,dl. split.
  - split; [exact (lookup_global_Some_if_In _ _ _ lk)|now rw j bs].
  - split; [exact (negbTE sort)|]. split; [exact ctors|]. split; [exact fields|].
    cbn in nolets. rw fields in nolets. cbn in nolets. move/andP: nolets => [_ nolets].
    destruct (decl_body dl), (decl_body da); cbn in nolets; try discriminate; auto.
Qed.

(** A declared fold gets its typing and its unfolding equation from
    the global interpretation. *)
Lemma declared_fold {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) g (env : guard_environment (cf:=cf) Σ g)
    v γ c cb u body d :
    declared_constant Σ c cb -> cb.(cst_body) = Some body ->
    subst_instance u body = tFix [d] 0 ->
    subst_instance u cb.(cst_type) = d.(dtype) ->
    consistent_instance_ext Σ cb.(cst_universes) u ->
    satisfies v (global_ext_constraints Σ) ->
    (forall (Σ' : global_env_ext) d', PCUICGuardDepth.def_depth d' <= guard_depth Σ' d') ->
    g.(g_const) c u v ≡ interp g v γ (tFix [d] 0) ∧
    interp g v γ (tFix [d] 0) ∈ interp g v γ d.(dtype) ∧
    headok g v γ (tFix [d] 0) ∧ dom_ok g v γ [d].
Proof.
  intros decl def fixeq ty ui hv hdepth.
  pose proof (ci_delta Σ g (ge_constants Σ g env) c cb body u v γ decl def) as eq.
  pose proof (ci_const Σ g (ge_constants Σ g env) c cb u v γ decl ui hv) as mem.
  rw fixeq in eq. rw ty in mem. split; [exact eq|]. split; [exact (transpS (fun x => x ∈ _) eq mem)|].
  split.
  - have h := ge_body_ok Σ g env c cb body u v γ decl def ui hv. rw fixeq in h. exact h.
  - exact (ge_body_dom Σ g env c cb body u v γ [d] 0 decl hdepth def ui hv fixeq).
Qed.

(** The fixed prefix is checked once. Induction on the declared list
    supplies all recursive arguments of the helper. *)
Section Verified.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) g (env : guard_environment (cf:=cf) Σ g)
    i md (u : Instance.t) v (X : ZFSet)
    (checked : list_shapedb Σ.1 i = true)
    (lookup : lookup_env Σ.1 i.(inductive_mind) = Some (InductiveDecl md))
    (finite : check_recursivity_kind (lookup_env Σ.1) i.(inductive_mind) Finite)
    (size : #|u| = #|abstract_instance md.(ind_universes)|)
    (sat : satisfies v (global_ext_constraints Σ)).
Let L := g.(g_ind) i u v [X].

Definition valid_call γ (d : def sort term) prefix f : SProp :=
  f ≡ interp g v γ (tFix [d] 0) ∧
  f ∈ interp g v γ d.(dtype) ∧
  (∀ x ∈ L, accepts g v γ d prefix x) ∧
  headok g v γ (tFix [d] 0) ∧ dom_ok g v γ [d].

Lemma valid_prefix γ d prefix f na s r A B :
    f ≡ interp g v γ (tFix [d] 0) ->
    f ∈ interp g v γ d.(dtype) ->
    tup prefix ∈ dsetn g v #|prefix| d.(dtype) γ ->
    dconcln #|prefix| d.(dtype) = tProd na s r A B ->
    Sort.is_propositional r = false ->
    interp g v (tenvn #|prefix| γ (tup prefix)) A ≡ L ->
    headok g v γ (tFix [d] 0) -> dom_ok g v γ [d] ->
    valid_call γ d prefix f.
Proof.
  intros eq typed fixed last rel dom hok hdom.
  split; [exact eq|]. split; [exact typed|]. split; [|split; [exact hok|exact hdom]].
  intros y hy. unfold accepts. rw tup_append.
  replace (S #|prefix|) with (#|prefix| + 1) by lia.
  apply tupcat_in_dsetn; [exact fixed|]. rw last. cbn [tup].
  apply pair_in_dsetn; [exact rel| |exact empty_in_oneS].
  exact (transpS (fun Y => y ∈ Y) (sym dom) hy).
Qed.

Lemma compute_spine γ d prefix b c f (syntax : fold_body i d γ prefix b c) :
    valid_call γ d prefix f ->
    forall l, spine l ∈ L -> apps f (prefix ++ [spine l]) ≡ run b c l.
Proof.
  intros [eq [typed [args [hok hdom]]]] l mem.
  refine (trans (fequal (fun F => apps F (prefix ++ [spine l])) eq) _).
  refine (fold_run Σ g env i (checked_shape Σ i md checked lookup) v γ d prefix b c syntax
    (transpS (fun F => F ∈ _) eq typed) hok hdom l _).
  induction l as [|a l ih]; split; try exact (args _ mem).
  - exact ttS.
  - apply ih. exact (sndS (list_in_guard Σ g env i md u v X _ checked lookup finite size sat mem)
      a (spine l) (eqS_refl _)).
Qed.

Lemma compute_list γ d prefix b c f (syntax : fold_body i d γ prefix b c) :
    valid_call γ d prefix f ->
    forall xs, xs ∈ L -> exS (list ZFSet) (fun l =>
      xs ≡ spine l ∧ all_in (fun a => a ∈ X) l ∧ apps f (prefix ++ [xs]) ≡ run b c l).
Proof.
  intros valid xs mem.
  destruct (fstS (list_in_guard Σ g env i md u v X xs checked lookup finite size sat mem))
    as [l [eq all]].
  exists l. split; [exact eq|]. split; [exact all|].
  refine (trans (fequal (fun x => apps f (prefix ++ [x])) eq) _).
  exact (compute_spine γ d prefix b c f syntax valid l (transpS (fun y => y ∈ L) eq mem)).
Qed.
End Verified.
End ScopedFold.
