(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICInduction PCUICAst PCUICTyping PCUICClosed PCUICLiftSubst PCUICSigmaCalculus.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification PCUICPositivityDefault.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICNestedListGuard.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ConsistencySpec.
From MetaRocq.SetModel Require Import NestedDirectConsistency NestedGuardDirect NestedProduction.
From MetaRocq.SetModel Require Import ModelSpine ModelCaseAcc NestedFixedPoint ModelNestedFix.

(** * Semantics of the guard for recursion through [list] (run 294)

    Layer N1: the abstraction lemmas for the calls [f a] that
    [NestedListGuard.calls_only] admits.  The interpretation of such a
    term only depends on the environment through the value of the call
    ([calls_only_interp]), and replacing the calls by the slot of [f]
    holding the value of the call ([NestedListGuard.repl]) does not change
    the interpretation ([repl_interp]). *)

Module NestedListSemCore (Import Z : IZFU) (Import C : ChoiceOp Z).
Include NestedProduction.NestedProductionCore Z C.
Include ModelSpine.ModelSpineF Z.

Lemma is_call_rel f a u w : NestedListGuard.is_call f a u w = true -> u = tRel f /\ w = tRel a.
Proof.
  destruct u, w; cbn; try discriminate. intros h. move/andP: h => [h1 h2]. apply eqb_eq in h1, h2. subst. now split.
Qed.

Lemma calls_only_interp_box g v f a t : Box (forall γ0 γ1,
  NestedListGuard.calls_only f a t = true ->
  (forall i, (i == f) = false -> γ0 i ≡ γ1 i) ->
  app (γ0 f) (γ0 a) ≡ app (γ1 f) (γ1 a) ->
  interp g v γ0 t ≡ interp g v γ1 t).
Proof.
  induction t; constructor; intros γ0 γ1 hc he happ; try reflexivity;
    try (apply (interp_noccur g v _ (fun k => k == f)); [intros k hk; apply eqb_eq in hk; subst k; exact hc|exact he]).
  cbn in hc |- *. destruct (NestedListGuard.is_call f a t3 t4) eqn:hcall.
  - destruct (is_call_rel _ _ _ _ hcall) as [-> ->]. cbn.
    destruct Sort.is_propositional; [reflexivity|exact happ].
  - destruct IHt3 as [IH3], IHt4 as [IH4]. apply andb_prop in hc as [hc _]. apply andb_prop in hc as [hc _]. apply andb_prop in hc as [h3 h4].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal2 app (IH3 γ0 γ1 h3 he happ) (IH4 γ0 γ1 h4 he happ)).
Qed.

Lemma calls_only_interp g v f a t γ0 γ1 :
  NestedListGuard.calls_only f a t = true ->
  (forall i, (i == f) = false -> γ0 i ≡ γ1 i) ->
  app (γ0 f) (γ0 a) ≡ app (γ1 f) (γ1 a) ->
  interp g v γ0 t ≡ interp g v γ1 t.
Proof. destruct (calls_only_interp_box g v f a t) as [h]. apply h. Qed.

Lemma repl_interp_box g v f a t : Box (forall γ γ',
  NestedListGuard.calls_only f a t = true ->
  (forall i, (i == f) = false -> γ' i ≡ γ i) ->
  γ' f ≡ app (γ f) (γ a) ->
  interp g v γ' (NestedListGuard.repl f a t) ≡ interp g v γ t).
Proof.
  induction t; constructor; intros γ γ' hc he hf; try reflexivity;
    try (apply (interp_noccur g v _ (fun k => k == f)); [intros k hk; apply eqb_eq in hk; subst k; exact hc|exact he]).
  cbn in hc |- *. destruct (NestedListGuard.is_call f a t3 t4) eqn:hcall.
  - destruct (is_call_rel _ _ _ _ hcall) as [-> ->]. cbn.
    apply andb_prop in hc as [hc _]. apply andb_prop in hc as [hp _].
    rw (negbTE hp). exact hf.
  - destruct IHt3 as [IH3], IHt4 as [IH4]. apply andb_prop in hc as [hc _]. apply andb_prop in hc as [hc _]. apply andb_prop in hc as [h3 h4]. cbn.
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal2 app (IH3 γ γ' h3 he hf) (IH4 γ γ' h4 he hf)).
Qed.

Lemma repl_interp g v f a t γ γ' :
  NestedListGuard.calls_only f a t = true ->
  (forall i, (i == f) = false -> γ' i ≡ γ i) ->
  γ' f ≡ app (γ f) (γ a) ->
  interp g v γ' (NestedListGuard.repl f a t) ≡ interp g v γ t.
Proof. destruct (repl_interp_box g v f a t) as [h]. apply h. Qed.

Import NestedListGuard.

Lemma lookup_global_In' decls k d : lookup_global decls k = Some d -> In (k, d) decls.
Proof.
  induction decls as [|[k' d'] decls IH]; cbn; [discriminate|].
  destruct (eqb_spec k k') as [->|]; [intros [= ->]; now left|intros h; right; now apply IH].
Qed.

(** ** The values of a list-shaped block are spines (run 295, N2 model part)

    With [list_shapedb] (one parameter, constructors [nil] and
    [cons : A -> L A -> L A] with exactly these argument types), every
    element of the block at [[X]] is the spine of a list of elements of
    [X]: induction [em_rec] on the block. *)
Lemma list_model_shape {cf : checker_flags} Σ (m : env_model Σ) ind mdecl u v X x :
  list_shapedb Σ ind = true -> lookup_env Σ ind.(inductive_mind) = Some (InductiveDecl mdecl) ->
  #|u| = #|abstract_instance mdecl.(ind_universes)| ->
  x ∈ (genv_of Σ.(declarations)).(g_ind) ind u v [X] ->
  exS (list ZFSet) (fun l => x ≡ spine l ∧ all_in (fun a => a ∈ X) l) ∧
  (forall b xs, x ≡ cons_value b xs -> xs ∈ (genv_of Σ.(declarations)).(g_ind) ind u v [X]).
Proof.
  destruct ind as [kn j]. intros hsh hl hu hx. cbn in hl.
  enough (hB : Box (exS (list ZFSet) (fun l => x ≡ spine l ∧ all_in (fun a => a ∈ X) l) ∧
    (forall b xs, x ≡ cons_value b xs -> xs ∈ (genv_of Σ.(declarations)).(g_ind) {| inductive_mind := kn; inductive_ind := j |} u v [X]))) by (destruct hB as [hB]; exact hB).
  have hd : declared_minductive Σ kn mdecl by exact (lookup_global_In' _ _ _ hl).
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
  have nolet : forall c d, no_letsb c = true -> In d c -> d.(decl_body) = None.
  { intros c d hc hin. unfold no_letsb in hc. move/forallb_forall: hc => hc.
    move: (hc d hin). destruct (decl_body d); [discriminate|reflexivity]. }
  have hdl : dl.(decl_body) = None.
  { move: hlc. destruct (decl_body dl), (decl_body da); cbn; try discriminate. auto. }
  have hda : da.(decl_body) = None.
  { move: hlc. destruct (decl_body dl), (decl_body da); cbn; try discriminate. auto. }
  have hd0 : d0.(decl_body) = None by (move: hnl; unfold no_letsb; cbn; destruct (decl_body d0); cbn; try discriminate; auto).
  pose (P := fun (j : nat) (a : list ZFSet) (y : ZFSet) =>
    exS (list ZFSet) (fun l => y ≡ spine l ∧ all_in (fun z => z ∈ nth 0 a ∅) l) ∧
    (forall b xs, y ≡ cons_value b xs -> xs ∈ (genv_of Σ.(declarations)).(g_ind) {| inductive_mind := kn; inductive_ind := 0 |} u v [nth 0 a ∅])).
  refine (em_rec Σ m kn mdecl u v P hd hu _ 0 [X] x hx).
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
    { refine (em_recarg Σ m {| inductive_mind := kn; inductive_ind := 0 |} mdecl b 1 cc 0 dl [] _ ui [tRel 1] sProp _ _ _ hdl _ eq_refl).
      - split; [exact hd|cbn; rw hbs; reflexivity].
      - rw hcs; reflexivity.
      - rw hcc; reflexivity.
      - rw htdl; reflexivity. }
    subst ui.
    assert (hpe : forall i, penv (genv_of (declarations Σ)) (PCUICUnivSubstitutionConv.subst_instance_valuation u v) mdecl [p] i ≡ scons p junk i).
    { intros i. unfold penv, ptel. rw hps. cbn. rw hd0. cbn. reflexivity. }
    cbn. intros [hb0 [hb1 _]] hih.
    have hp0 := hpe 0. cbn in hp0. have hb0' : b0 ∈ p := transpS (fun z => b0 ∈ z) hp0 hb0.
    have hb1a := transpS (fun z => b1 ∈ (genv_of (declarations Σ)).(g_ind) {| inductive_mind := kn; inductive_ind := 0 |} (abstract_ind_instance mdecl) (PCUICUnivSubstitutionConv.subst_instance_valuation u v) [z]) hp0 hb1.
    assert (hb1' : b1 ∈ (genv_of (declarations Σ)).(g_ind) {| inductive_mind := kn; inductive_ind := 0 |} u v [p]).
    { exact (transpS (fun z => b1 ∈ z) (g_ind_abstract _ (genv_of_ok _) mdecl u v _ [p] hu) hb1a). }
    have hrec := hih 0 dl [] {| inductive_mind := kn; inductive_ind := 0 |} (abstract_ind_instance mdecl) [tRel 1] sProp ltac:(rw hcc; reflexivity) hdl ltac:(rw htdl; reflexivity) eq_refl ∅ empty_in_oneS.
    cbn in hrec.
    destruct (hrec (transpS (fun z => b1 ∈ (genv_of (declarations Σ)).(g_ind) {| inductive_mind := kn; inductive_ind := 0 |} u v [z]) (sym hp0) hb1')) as [[l [e hl']] _].
    refine (mkAndS _ _); [|intros b' xs h; exact (transpS (fun z => z ∈ (genv_of (declarations Σ)).(g_ind) {| inductive_mind := kn; inductive_ind := 0 |} u v [p]) (fequal (fun l => nth 1 l ∅) (enc_inj [b0; b1] [b'; xs] eq_refl (sndS (pair_inj _ _ _ _ h)))) hb1')].
    exists (b0 :: l). refine (mkAndS _ _).
    + exact (transpS (fun z => cons_value b0 b1 ≡ cons_value b0 z) e (eqS_refl _)).
    + refine (mkAndS hb0' _). exact (transpS (fun z => all_in (fun a => a ∈ z) l) hp0 hl').
Qed.

Lemma list_model_spine {cf : checker_flags} Σ (m : env_model Σ) ind mdecl u v X x :
  list_shapedb Σ ind = true -> lookup_env Σ ind.(inductive_mind) = Some (InductiveDecl mdecl) ->
  #|u| = #|abstract_instance mdecl.(ind_universes)| ->
  x ∈ (genv_of Σ.(declarations)).(g_ind) ind u v [X] ->
  exS (list ZFSet) (fun l => x ≡ spine l ∧ all_in (fun a => a ∈ X) l).
Proof. intros h1 h2 h3 h4. exact (fstS (list_model_shape Σ m ind mdecl u v X x h1 h2 h3 h4)). Qed.

Lemma list_model_tail {cf : checker_flags} Σ (m : env_model Σ) ind mdecl u v X b xs :
  list_shapedb Σ ind = true -> lookup_env Σ ind.(inductive_mind) = Some (InductiveDecl mdecl) ->
  #|u| = #|abstract_instance mdecl.(ind_universes)| ->
  cons_value b xs ∈ (genv_of Σ.(declarations)).(g_ind) ind u v [X] ->
  xs ∈ (genv_of Σ.(declarations)).(g_ind) ind u v [X].
Proof.
  intros h1 h2 h3 h4. exact (sndS (list_model_shape Σ m ind mdecl u v X _ h1 h2 h3 h4) b xs (eqS_refl _)).
Qed.


(** * Run 295: value of an accepted inner list fixpoint.

    For an inner [fix g (l : L) : Q := match l with nil => bn | cons a l' => bc end]
    accepted by [inner_okb], its interpretation is [lam ⟦L⟧ (lfold ⟦bn⟧ step)],
    the set-level list recursor of [ModelSpine]. *)

Module CA := ModelCaseAcc.ModelCaseAcc Z.
Module NF := ModelNestedFix.ModelNestedFix Z.

Local Ltac splitb := repeat match goal with H : (_ && _) = true |- _ => let a := fresh "hs" in let b := fresh "hs" in destruct (andb_prop _ _ H) as [a b]; clear H | H : is_true (_ && _) |- _ => let a := fresh "hs" in let b := fresh "hs" in destruct (andb_prop _ _ H) as [a b]; clear H end.

Lemma inner_okb_inv Σ T F d na sL sQ L Q na' s1 s2 A B ci p bn bc :
  inner_okb Σ T F d = true -> d.(dtype) = tProd na sL sQ L Q ->
  d.(BasicAst.dbody) = tLambda na' s1 s2 A B (tCase ci p (tRel 0) [bn; bc]) ->
  closedn 0 L /\ closedn 0 Q /\ Sort.is_propositional sQ = false /\
  Sort.is_propositional s2 = false /\ Sort.is_propositional p.(psort) = false /\
  A = L /\ L = tInd ci.(ci_ind) p.(puinst) [T] /\ list_shapedb Σ ci.(ci_ind) /\
  #|bn.(bcontext)| = 0 /\ closedn 0 bn.(bbody) /\ #|bc.(bcontext)| = 2 /\
  calls_only 3 0 bc.(bbody) /\ calls_only (4 + F) 1 (NestedListGuard.repl 3 0 bc.(bbody)) /\
  closedn (5 + F) (cons_body F bc.(bbody)) /\ noccur_between 2 1 (cons_body F bc.(bbody)) /\
  noccur_between 4 F (cons_body F bc.(bbody)).
Proof.
  unfold inner_okb. intros h hty hbd. rewrite hty hbd in h. cbn zeta in h.
  repeat match goal with H : (_ && _) = true |- _ => move/andP: H => [? ?] | H : is_true (_ && _) |- _ => move/andP: H => [? ?] end.
  repeat split; try assumption; try (apply/eqb_eq; assumption); try (apply negbTE; assumption).
Qed.

Lemma list_shape_facts Σ ind mdecl :
  list_shapedb Σ ind = true -> lookup_env Σ ind.(inductive_mind) = Some (InductiveDecl mdecl) ->
  exists idecl cn cc, nth_error mdecl.(ind_bodies) ind.(inductive_ind) = Some idecl /\
    idecl.(ind_ctors) = [cn; cc] /\ Sort.is_propositional idecl.(ind_sort) = false /\
    cn.(cstr_args) = [] /\ #|cc.(cstr_args)| = 2 /\ forallb io_ass cc.(cstr_args).
Proof.
  intros hsh hl. have hsh' := hsh. unfold list_shapedb in hsh. rewrite hl in hsh.
  destruct (ind_bodies mdecl) as [|b [|]] eqn:hb; try (splitb; discriminate).
  destruct (ind_ctors b) as [|cn [|cc [|]]] eqn:hc; try (splitb; discriminate).
  splitb. exists b, cn, cc.
  have hj : inductive_ind ind = 0 by apply/eqb_eq.
  move: hs2. unfold plain_blockb. rewrite hl /= hb ?hj /= hc /=. intros hpb. splitb.
  split; [reflexivity|]. split; [reflexivity|]. split; [apply negbTE; assumption|].
  split; [apply length_zero_iff_nil; apply/eqb_eq; assumption|].
  split; [apply/eqb_eq; assumption|]. exact hs11.
Qed.

Lemma interp_closed0 g v t γ γ' : closedn 0 t -> interp g v γ t ≡ interp g v γ' t.
Proof.
  intros h. apply (interp_noccur g v t (fun _ => true)); [|discriminate].
  intros k _. apply closedn_noccur_between. eapply closed_upwards; [exact h|lia].
Qed.

Lemma case_sel_at2 cv k vals : ctor_guard k cv -> k < #|vals| -> case_sel cv vals ≡ nth k vals ∅.
Proof. intros h1 h2. exact (CA.case_sel_at cv k vals h1 h2). Qed.


Section InnerFix.
Context {cf : checker_flags} (Σ : global_env) (m : env_model Σ) (v : valuation) (γ : nat -> ZFSet).
Context (T : term) (F : nat) (d : def sort term) (hd : inner_okb Σ T F d = true).
Context (na : aname) (sL sQ : sort) (L Q : term) (hty : d.(dtype) = tProd na sL sQ L Q).
Context (na' : aname) (s1 s2 : sort) (A B : term) (ci : case_info) (p : predicate term) (bn bc : branch term)
  (hbd : d.(BasicAst.dbody) = tLambda na' s1 s2 A B (tCase ci p (tRel 0) [bn; bc])).
Context (mdecl : mutual_inductive_body)
  (hl : lookup_env Σ ci.(ci_ind).(inductive_mind) = Some (InductiveDecl mdecl))
  (hu : #|p.(puinst)| = #|abstract_instance mdecl.(ind_universes)|).

Definition in_L := interp (genv_of Σ.(declarations)) v γ L.
Definition in_T := interp (genv_of Σ.(declarations)) v γ T.
Definition in_base := interp (genv_of Σ.(declarations)) v γ bn.(bbody).
Definition in_step (a xs y : ZFSet) :=
  interp (genv_of Σ.(declarations)) v (ctx_env 4 [xs; a; y; app (γ F) a] γ)
    (rename (cons_ren F) (cons_body F bc.(bbody))).
Definition in_E (s x : ZFSet) :=
  interp (genv_of Σ.(declarations)) v (scons x (ctx_env 1 [s] γ)) (tCase ci p (tRel 0) [bn; bc]).

Local Ltac inv := destruct (inner_okb_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hty hbd)
  as (hcL & hcQ & hsQ & hs2 & hps & hA & hLe & hsh & hbn0 & hcbn & hbc2 & hco1 & hco2 & hcc & hn2 & hnF).

Lemma in_L_eq : in_L ≡ (genv_of Σ.(declarations)).(g_ind) ci.(ci_ind) p.(puinst) v [in_T].
Proof. inv. unfold in_L. rewrite hLe. reflexivity. Qed.

Lemma in_body s : interp (genv_of Σ.(declarations)) v (ctx_env 1 [s] γ) d.(BasicAst.dbody) ≡ lam in_L (in_E s).
Proof.
  inv. rewrite hbd. cbn [interp]. rewrite hs2. apply lam_ext; [|intros; reflexivity].
  rewrite hA. exact (interp_closed0 _ _ _ _ _ hcL).
Qed.

Lemma in_nil s : in_E s nil_value ≡ in_base.
Proof.
  inv. unfold in_E. rewrite interp_tCase hps. unfold case_val. cbn [interp scons].
  refine (trans (case_sel_at2 _ 0 _ _ _) _).
  - left. exists (enc []). reflexivity.
  - cbn. lia.
  - cbn. exact (interp_closed0 _ _ _ _ _ hcbn).
Qed.
Lemma in_cons s a xs : in_E s (cons_value a xs) ≡ in_step a xs (app s xs).
Proof.
  inv. destruct (list_shape_facts _ _ _ hsh hl) as (idecl & cn & cc & hj & hcs & hprop & hcn & hcc2 & hio).
  have hdecl : declared_inductive Σ ci.(ci_ind) mdecl idecl by exact (conj (lookup_global_In' _ _ _ hl) hj).
  unfold in_E. rewrite interp_tCase hps. unfold case_val. cbn [interp scons].
  refine (trans (case_sel_at2 _ 1 _ _ _) _); [left; exists (enc [a; xs]); reflexivity|cbn; lia|].
  cbn [mapi mapi_rec nth]. rewrite hbc2.
  set (ρ0 := scons (cons_value a xs) (ctx_env 1 [s] γ)).
  set (ρ' := ctx_env 2 [xs; a] ρ0).
  destruct (em_branch Σ m ci.(ci_ind) 1 mdecl idecl p.(puinst) v
              (map (interp (genv_of Σ.(declarations)) v ρ0) p.(pparams))
              (map (interp (genv_of Σ.(declarations)) v ρ0) p.(pindices)) (cons_value a xs) hdecl) as [hbr].
  assert (hb : forall i, i < 2 -> nth i ((genv_of Σ.(declarations)).(g_branch) ci.(ci_ind) 1 p.(puinst) v
              (map (interp (genv_of Σ.(declarations)) v ρ0) p.(pparams))
              (map (interp (genv_of Σ.(declarations)) v ρ0) p.(pindices)) (cons_value a xs)) ∅ ≡ nth i [xs; a] ∅).
  { intros i _. refine (trans (fequal (fun l => nth i l ∅) hbr) _).
    exact (branch_sem_ass _ _ _ 1 cc _ _ _ _ [a; xs] i hprop ltac:(rewrite hcs; reflexivity) hio (eq_sym hcc2)). }
  refine (trans (interp_ext _ _ _ _ ρ' _) _).
  { intros n. unfold ρ', ctx_env. destruct (Nat.ltb_spec n 2) as [h|h]; [exact (hb n h)|reflexivity]. }
  set (ρ1 := fun i => if i == 3 then app (ρ' 3) (ρ' 0) else ρ' i).
  refine (trans (sym (repl_interp _ _ 3 0 _ ρ' ρ1 hco1 _ _)) _).
  { intros i hi. unfold ρ1. rewrite hi. reflexivity. }
  { reflexivity. }
  set (ρ2 := fun i => if i == 4 + F then app (ρ1 (4 + F)) (ρ1 1) else ρ1 i).
  refine (trans (sym (repl_interp _ _ (4 + F) 1 _ ρ1 ρ2 hco2 _ _)) _).
  { intros i hi. unfold ρ2. rewrite hi. reflexivity. }
  { unfold ρ2. rewrite eqb_refl. reflexivity. }
  unfold in_step. refine (trans _ (sym (interp_rename _ _ _ _ _))). fold (cons_body F bc.(bbody)).
  apply (interp_noccur _ _ _ (fun i => (i == 2) || ((4 <=? i) && (i <? 4 + F)) || (5 + F <=? i))).
  - intros k hk. destruct (Nat.eq_dec k 2) as [e2|h2]; [subst k; exact hn2|].
    destruct (Nat.leb_spec (5 + F) k) as [h3|h3].
    { apply closedn_noccur_between. eapply closed_upwards; [exact hcc|lia]. }
    destruct (Nat.leb_spec 4 k), (Nat.ltb_spec k (4 + F)).
    all: try (eapply noccur_between_sub; [exact hnF|lia|lia]).
    all: exfalso; apply h2; apply/eqb_eq; move: hk; rewrite ?andbF ?andbT ?orbF; auto.
  - intros i hi.
    have hi' : i = 0 \/ i = 1 \/ i = 3 \/ i = 4 + F.
    { move: hi. destruct (eqb_spec i 2), (Nat.leb_spec 4 i), (Nat.ltb_spec i (4 + F)), (Nat.leb_spec (5 + F) i);
        cbn; try discriminate; intros _; lia. }
    destruct hi' as [-> | [-> | [-> | ->]]].
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + unfold ρ2, cons_ren. rewrite eqb_refl.
      have e3 : (4 + F == 3) = false by (destruct (eqb_spec (4 + F) 3); [lia|reflexivity]).
      unfold ρ1. rewrite e3. unfold ρ', ρ0, ctx_env. simpl. have eF : S F - 1 = F by lia. rewrite eF. reflexivity.
Qed.
Lemma inner_fix_value
  (hpi : forall h, (forall x, x ∈ in_L -> h x ∈ interp (genv_of Σ.(declarations)) v γ Q) ->
     lam in_L h ∈ interp (genv_of Σ.(declarations)) v γ d.(dtype))
  (nil_ok : in_base ∈ interp (genv_of Σ.(declarations)) v γ Q)
  (cons_ok : forall a l y, a ∈ in_T -> all_in (fun b => b ∈ in_T) l -> spine l ∈ in_L ->
     y ∈ interp (genv_of Σ.(declarations)) v γ Q ->
     in_step a (spine l) y ∈ interp (genv_of Σ.(declarations)) v γ Q) :
  interp (genv_of Σ.(declarations)) v γ (tFix [d] 0) ≡ lam in_L (lfold in_base in_step).
Proof.
  inv.
  assert (hL : forall x, x ∈ in_L -> exS (list ZFSet) (fun l => x ≡ spine l ∧ all_in (fun a => a ∈ in_T) l)).
  { intros x hx. exact (list_model_spine Σ m _ mdecl _ v in_T x hsh hl hu (transpS (fun z => x ∈ z) in_L_eq hx)). }
  assert (htail : forall a xs, cons_value a xs ∈ in_L -> xs ∈ in_L).
  { intros a xs h. refine (transpS (fun z => xs ∈ z) (sym in_L_eq) _).
    exact (list_model_tail Σ m _ mdecl _ v in_T a xs hsh hl hu (transpS (fun z => _ ∈ z) in_L_eq h)). }
  pose (sol := lam in_L (lfold in_base in_step)).
  assert (hfix : sol ≡ lam in_L (in_E sol)).
  { exact (list_rec_exists in_L in_T in_base in_step in_E htail in_nil (fun s a l _ _ => in_cons s a (spine l)) hL). }
  assert (hmem : sol ∈ interp (genv_of Σ.(declarations)) v γ d.(dtype)).
  { apply hpi. intros x hx.
    exact (lfold_in in_L in_T in_base in_step htail hL (fun _ => interp (genv_of Σ.(declarations)) v γ Q)
             nil_ok cons_ok x hx). }
  assert (hsol : forall s', s' ≡ interp (genv_of Σ.(declarations)) v (ctx_env 1 [s'] γ) d.(BasicAst.dbody) -> s' ≡ sol).
  { intros s' h. exact (list_rec_eq in_L in_T in_base in_step in_E htail in_nil
      (fun s a l _ _ => in_cons s a (spine l)) hL s' (trans h (in_body s'))). }
  assert (hu1 : uniqueS (fix_sol 1 (fix_tys (genv_of Σ.(declarations)) v γ [d])
                                   (fix_bods (genv_of Σ.(declarations)) v γ [d])) [sol]).
  { refine (mkAndS _ _).
    - refine (mkAndS (eqS_refl _) _). intros k hk. destruct k; [|lia]. cbn.
      exact (mkAndS hmem (trans hfix (sym (in_body sol)))).
    - intros l' hl'. destruct hl' as [hl' hk]. apply (eqS_nat_elim _ _ _ hl'). intros e.
      destruct l' as [|s' [|]]; cbn in e; try discriminate.
      have h := sndS (hk 0 ltac:(lia)). cbn in h.
      exact (fequal (fun z => [z]) (sym (hsol s' h))). }
  rewrite interp_tFix. exact (fix_val_eq _ _ _ 0 [sol] hu1 ltac:(lia)).
Qed.
End InnerFix.

(** ** Run 298: the outer step without the inner fixpoints (layer N4)

    [repl_leaves_interp]: a branch body accepted by [branch_okb] has the
    value of its leaf-replaced form when every leaf has the value put in
    the slot of the outer function.  [lfold_ext]: the fold of a spine only
    reads the step at the elements of the spine. *)
Local Lemma all_term_in {P Q : term -> Type} {l} : All P l ->
  (forall a, In a l -> P a -> Q a) -> All Q l.
Proof.
  induction 1; intro h; constructor.
  - apply h; [now left|assumption].
  - apply IHX. intros a hin. apply h. now right.
Qed.

Lemma repl_leaves_interp_box g v (Σ : global_env) (T : term) (F k : nat) (y0 : ZFSet) t : Box (forall E E',
  branch_okb Σ T F k t = true ->
  (forall i, (i == F) = false -> E' i ≡ E i) -> E' F ≡ y0 ->
  (forall u j, In (u, j) (leaves t) -> forall na sA sB A B, Sort.is_propositional sB = false ->
     interp g v E (tApp na sA sB A B u (tRel j)) ≡ y0) ->
  interp g v E t ≡ interp g v E' (repl_leaves F t)).
Proof.
  induction t using term_forall_list_ind; constructor; intros E E' hb he hF hl;
    try (cbn [repl_leaves]; apply (interp_noccur g v _ (fun k => k == F));
      [intros k' hk; apply eqb_eq in hk; subst k'; exact hb|intros fresh_index hi; exact (sym (he fresh_index hi))]).
  all: try (cbn; reflexivity).
  1: { cbn [branch_okb] in hb. apply orb_true_iff in hb as [free|local].
       - cbn [repl_leaves]. eapply (interp_noccur g v _ (fun j => j == F)).
         + intros j hj. apply eqb_eq in hj. now subst.
         + intros j hj. exact (sym (he j hj)).
       - apply andb_prop in local as [_ local].
         unfold local_valueb in local. apply andb_prop in local as [body lifted].
         apply eqb_eq in body, lifted. subst t3.
         cbn [repl_leaves interp scons]. rw -lifted.
         refine (trans (interp_lift0 _ _ _ _ _) (trans _ (sym (interp_lift0 _ _ _ _ _)))).
         apply interp_ext. intro j. apply sym. apply he.
         destruct (eqb_spec (S F + j) F); [lia|reflexivity]. }
  2: { cbn [interp repl_leaves]. rw map_map. apply fequal. apply map_eqS.
       eapply all_term_in; [exact X|]. intros a ha [ih]. constructor.
       apply ih; [exact (proj1 (forallb_forall _ _) hb _ ha)|exact he|exact hF|].
       intros u' j hin. apply hl. apply in_concat. exists (leaves a).
       split; [now apply in_map|exact hin]. }
  try rename n into na.
  destruct IHt3 as [IH3], IHt4 as [IH4].
  cbn [branch_okb] in hb. apply andb_prop in hb as [_ hb].
  assert (gen : branch_okb Σ T F k t3 && branch_okb Σ T F k t4 = true ->
    leaves (tApp na sA sB t1 t2 t3 t4) = leaves t3 ++ leaves t4 ->
    repl_leaves F (tApp na sA sB t1 t2 t3 t4) = tApp na sA sB t1 t2 (repl_leaves F t3) (repl_leaves F t4) ->
    interp g v E (tApp na sA sB t1 t2 t3 t4) ≡ interp g v E' (repl_leaves F (tApp na sA sB t1 t2 t3 t4))).
  { intros h34 hlv hrp. apply andb_prop in h34 as [h3 h4]. rw hrp. cbn [interp]. destruct Sort.is_propositional; [reflexivity|].
    refine (fequal2 app (IH3 E E' h3 he hF _) (IH4 E E' h4 he hF _));
      intros u j hin; apply hl; rw hlv; apply in_or_app; [left|right]; exact hin. }
  destruct t3; try (exact (gen hb eq_refl eq_refl)).
  destruct mfix as [|d [|d' mfix]]; try (exact (gen hb eq_refl eq_refl)).
  destruct idx as [|idx]; try (exact (gen hb eq_refl eq_refl)).
  destruct t4; try (exact (gen hb eq_refl eq_refl)).
  apply andb_prop in hb as [hb _]. apply andb_prop in hb as [hs _]. cbn [repl_leaves]. refine (trans _ (sym hF)).
  exact (hl _ n (or_introl eq_refl) na sA sB t1 t2 (negbTE hs)).
Qed.

Lemma lrun_ext base step step' l :
  (forall a xs y, In a l -> step a xs y ≡ step' a xs y) -> lrun base step l ≡ lrun base step' l.
Proof.
  induction l as [|a l IH]; intros h; cbn; [reflexivity|].
  refine (trans (h a _ _ (or_introl eq_refl)) _).
  exact (fequal (step' a (spine l)) (IH (fun b xs y hb => h b xs y (or_intror hb)))).
Qed.

Lemma lfold_ext base step step' l :
  (forall a xs y, In a l -> step a xs y ≡ step' a xs y) ->
  lfold base step (spine l) ≡ lfold base step' (spine l).
Proof.
  intros h. refine (trans (lfold_spine base _ l) (trans (lrun_ext base step step' l h) (sym (lfold_spine base _ l)))).
Qed.

Lemma repl_leaves_interp g v (Σ : global_env) (T : term) (F k : nat) (y0 : ZFSet) t E E' :
  branch_okb Σ T F k t = true ->
  (forall i, (i == F) = false -> E' i ≡ E i) -> E' F ≡ y0 ->
  (forall u j, In (u, j) (leaves t) -> forall na sA sB A B, Sort.is_propositional sB = false ->
     interp g v E (tApp na sA sB A B u (tRel j)) ≡ y0) ->
  interp g v E t ≡ interp g v E' (repl_leaves F t).
Proof. destruct (repl_leaves_interp_box g v Σ T F k y0 t) as [h]. apply h. Qed.

(** Inductive interpretations of [genv_of] are local: prefixes not naming the
    inductive do not change it, and an undeclared inductive is empty. *)
Lemma genv_of_ind_app pre rest i u v args :
  ~ In i.(inductive_mind) (map fst pre) ->
  (genv_of (pre ++ rest)).(g_ind) i u v args = (genv_of rest).(g_ind) i u v args.
Proof.
  induction pre as [|[kn []] pre IH]; intros hn; [reflexivity| |].
  - change (((kn, ConstantDecl c) :: pre) ++ rest) with ((kn, ConstantDecl c) :: (pre ++ rest)).
    cbn [genv_of g_ind]. apply IH. intros h; apply hn; now right.
  - change (((kn, InductiveDecl m) :: pre) ++ rest) with ((kn, InductiveDecl m) :: (pre ++ rest)).
    cbn [genv_of g_ind]. unfold ind_of. destruct (eqb_spec i.(inductive_mind) kn) as [e|ne].
    + exfalso; apply hn; left; now symmetry.
    + apply IH. intros h; apply hn; now right.
Qed.

Lemma genv_of_ind_notin d i u v args :
  ~ In i.(inductive_mind) (map fst d) -> (genv_of d).(g_ind) i u v args = ∅.
Proof.
  intros hn. rw -(app_nil_r d) genv_of_ind_app //.
Qed.

(** A block with a field of type [list (ind ..)] at one of its inductives
    is not a variant block. *)
Lemma block_noocc_leaf kn mdecl idecl cdecl dcl i k j lst u' ind u pars :
  nth_error mdecl.(ind_bodies) i = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some cdecl ->
  nth_error cdecl.(cstr_args) j = Some dcl ->
  dcl.(decl_type) = tInd lst u' [tInd ind u pars] ->
  ind.(inductive_mind) = kn ->
  block_noocc kn mdecl = false.
Proof.
  intros hi hk hj ht hkn. destruct (block_noocc kn mdecl) eqn:hb; [|reflexivity]. exfalso.
  unfold block_noocc in hb. eapply forallb_forall in hb; [|eapply nth_error_In; exact hi].
  eapply forallb_forall in hb; [|eapply nth_error_In; exact hk].
  unfold variant_ctor_b in hb. move/andP: hb => [hb _].
  eapply forallb_forall in hb; [|eapply nth_error_In; exact hj].
  move/andP: hb => [hb _]. rw ht in hb. cbn in hb. subst kn.
  rw eqb_refl in hb. rw andb_false_r in hb. discriminate.
Qed.

(** N3-C (run 300): the leaf field [list (ind ..)] of a constructor value of
    the outer block, read under [gV R], is a spine of elements of the outer
    type. *)
Lemma ctor_fits_field g w mdecl idecl pv iv k bs cdecl dcl j :
  nth_error idecl.(ind_ctors) k = Some cdecl -> no_letsb cdecl.(cstr_args) = true ->
  nth_error cdecl.(cstr_args) j = Some dcl -> closedn 0 dcl.(decl_type) ->
  ctor_fits g w mdecl idecl pv iv k bs ->
  nth (#|cdecl.(cstr_args)| - S j) bs ∅ ∈ interp g w (fun _ => ∅) dcl.(decl_type).
Proof.
  intros hk hnl hj hc hf. unfold ctor_fits in hf. rw hk in hf. destruct hf as [hl [hs _]].
  have hF : Forall (fun d => d.(decl_body) = None) (ctel cdecl).
  { unfold ctel. apply Forall_rev. apply Forall_forall. intros d hd.
    unfold no_letsb in hnl. eapply forallb_forall in hnl; [|exact hd].
    destruct (decl_body d); [discriminate|reflexivity]. }
  have hca : context_assumptions cdecl.(cstr_args) = #|cdecl.(cstr_args)|.
  { clear -hnl. induction (cstr_args cdecl) as [|d c IH]; [reflexivity|].
    cbn in hnl |- *. move/andP: hnl => [h1 h2]. destruct (decl_body d); [discriminate|].
    cbn. now rw IH. }
  have hlen : #|bs| = #|ctel cdecl|.
  { unfold ctel. rw List.length_rev -hca. exact (eqS_nat _ _ hl). }
  have hq : nth_error (ctel cdecl) (#|cdecl.(cstr_args)| - S j) = Some dcl.
  { unfold ctel. have hjl := nth_error_Some_length hj.
    rw -(nth_error_rev _ j hjl). exact hj. }
  have h := tsat_ass_nth g w _ _ bs hF hlen hs _ _ hq.
  exact (transpS (fun X => _ ∈ X) (interp_closed0 _ _ _ _ _ hc) h).
Qed.

Lemma lookup_global_app_notin pre d kn rest :
  ~ In kn (map fst pre) -> lookup_global (pre ++ (kn, d) :: rest) kn = Some d.
Proof.
  induction pre as [|[k' d'] pre IH]; intros hn; cbn; [now rw eqb_refl|].
  destruct (eqb_spec kn k') as [->|]; [exfalso; apply hn; now left|].
  apply IH. intros h; apply hn; now right.
Qed.

Lemma single_decl_notin (pre : global_declarations) d rest a :
  #|filter (fun d : kername × global_decl => eqb d.1 a) (pre ++ d :: rest)| = 1 ->
  In a (map fst pre) -> ~ In a (map fst rest).
Proof.
  intros h hp hr. rw filter_app length_app in h. cbn in h.
  apply in_map_iff in hp as [[a1 d1] [e1 h1]]. apply in_map_iff in hr as [[a2 d2] [e2 h2]].
  cbn in e1, e2. subst.
  have f1 : In (a, d1) (filter (fun d : kername × global_decl => eqb d.1 a) pre) by (apply filter_In; split; [exact h1|cbn; apply eqb_refl]).
  have f2 : In (a, d2) (filter (fun d : kername × global_decl => eqb d.1 a) rest) by (apply filter_In; split; [exact h2|cbn; apply eqb_refl]).
  destruct (filter _ pre); [destruct f1|]. destruct (filter _ rest); [destruct f2|]. cbn in h.
  destruct (eqb d.1 a); cbn in h; lia.
Qed.

Lemma leaf_spine {cf : checker_flags} Σ (m : env_model Σ) pre rest kn mdecl R w γ idecl cdecl dcl
    ind k j lst pu' pi pars x :
  Σ.(declarations) = pre ++ (kn, InductiveDecl mdecl) :: rest ->
  ~ In kn (map fst pre) ->
  ind.(inductive_mind) = kn ->
  nth_error mdecl.(ind_bodies) ind.(inductive_ind) = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some cdecl ->
  nth_error cdecl.(cstr_args) j = Some dcl ->
  dcl.(decl_type) = tInd lst pu' [tInd ind pi pars] ->
  list_shapedb Σ lst = true ->
  (forall ml, lookup_env Σ lst.(inductive_mind) = Some (InductiveDecl ml) ->
     #|pu'| = #|abstract_instance ml.(ind_universes)|) ->
  x ∈ interp (gV (block_base (genv_of rest) kn mdecl) kn mdecl R) w γ dcl.(decl_type) ->
  exS (list ZFSet) (fun l => x ≡ spine l ∧
    all_in (fun a => a ∈ interp (gV (block_base (genv_of rest) kn mdecl) kn mdecl R) w γ (tInd ind pi pars)) l).
Proof.
  intros hd hpre hkn hi hk hj ht hls hu hx. rw ht in hx.
  set g0 := block_base (genv_of rest) kn mdecl.
  set X := interp (gV g0 kn mdecl R) w γ (tInd ind pi pars).
  have e : interp (gV g0 kn mdecl R) w γ (tInd lst pu' [tInd ind pi pars]) =
    (gV g0 kn mdecl R).(g_ind) lst pu' w [X] := eq_refl.
  rw e in hx. clear e.
  destruct (eqb_spec lst.(inductive_mind) kn) as [ekn|nkn].
  - exfalso.
    have hl : lookup_env Σ lst.(inductive_mind) = Some (InductiveDecl mdecl).
    { unfold lookup_env. rw hd ekn. exact (lookup_global_app_notin _ _ _ _ hpre). }
    unfold list_shapedb in hls. rw hl in hls.
    destruct (ind_bodies mdecl) as [|b [|b' bs]]; [(exfalso; revert hls; cbn; rw ?andb_false_r; discriminate)| |(exfalso; revert hls; cbn; rw ?andb_false_r; discriminate)].
    destruct (ind_ctors b) as [|cn [|cc [|cc' cs]]] eqn:hc; [(exfalso; revert hls; cbn; rw ?andb_false_r; discriminate)|(exfalso; revert hls; cbn; rw ?andb_false_r; discriminate)| |(exfalso; revert hls; cbn; rw ?andb_false_r; discriminate)].
    move/andP: hls => [_ hm]. move/andP: hm => [hm _]. move/andP: hm => [hm hca].
    destruct (inductive_ind ind) as [|[]]; cbn in hi; try discriminate. injection hi as <-.
    rw hc in hk. destruct k as [|[|k]]; cbn in hk; [| |destruct k; discriminate]; injection hk as <-.
    + destruct (cstr_args cn) as [|c0 cs0] eqn:hcn; [destruct j; discriminate|]. rtoProp. match goal with h : is_true (#|c0 :: cs0| == 0) |- _ => cbn in h; discriminate h end.
    + unfold cons_argsb in hca. destruct (cstr_args cc) as [|dl [|da []]]; try discriminate.
      rtoProp. destruct j as [|[|j]]; cbn in hj; try (destruct j; discriminate); injection hj as <-.
      * rw ht in H0. discriminate.
      * rw ht in H. discriminate.
  - have e : forall Y, (gV g0 kn mdecl R).(g_ind) lst pu' w [Y] = (genv_of rest).(g_ind) lst pu' w [Y].
    { intros Y. unfold gV. cbn [g_ind]. destruct (eqb_spec lst.(inductive_mind) kn); [contradiction|reflexivity]. }
    rw e in hx. clear e.
    have hsd : single_declb Σ lst.(inductive_mind) = true.
    { unfold list_shapedb in hls. destruct (lookup_env Σ lst.(inductive_mind)) as [[|ml]|]; try discriminate.
      move/andP: hls => [_ hm].
      destruct (ind_bodies ml) as [|b [|b' bs]]; try (cbn in hm; discriminate).
      destruct (ind_ctors b) as [|cn [|cc [|cc' cs]]]; try (cbn in hm; discriminate).
      move/andP: hm => [_ hm]. unfold plain_blockb in hm. move/andP: hm => [hm _]. exact hm. }
    destruct (lookup_env Σ lst.(inductive_mind)) as [[|ml]|] eqn:hlst; try (unfold list_shapedb in hls; rw hlst in hls; discriminate).
    destruct (in_dec Kername.eq_dec lst.(inductive_mind) (map fst pre)) as [hin|hnin].
    + exfalso. unfold single_declb in hsd. rw hd in hsd. apply eqb_eq in hsd.
      have hr := single_decl_notin pre _ rest _ hsd hin.
      rw (genv_of_ind_notin rest lst pu' w [X] hr) in hx. destruct (ZFinempty _ hx).
    + apply (list_model_spine Σ m lst ml pu' w X x hls hlst (hu ml eq_refl)).
      rw hd genv_of_ind_app //. cbn [genv_of g_ind]. unfold ind_of.
      destruct (eqb_spec lst.(inductive_mind) kn); [contradiction|exact hx].
Qed.

Lemma leaf_field_spine {cf : checker_flags} Σ (m : env_model Σ) pre rest kn mdecl R w pv iv bs
    idecl cdecl dcl ind k j lst pu' pi pars :
  Σ.(declarations) = pre ++ (kn, InductiveDecl mdecl) :: rest ->
  ~ In kn (map fst pre) ->
  ind.(inductive_mind) = kn ->
  nth_error mdecl.(ind_bodies) ind.(inductive_ind) = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some cdecl -> no_letsb cdecl.(cstr_args) = true ->
  nth_error cdecl.(cstr_args) j = Some dcl ->
  dcl.(decl_type) = tInd lst pu' [tInd ind pi pars] -> closedn 0 dcl.(decl_type) ->
  list_shapedb Σ lst = true ->
  (forall ml, lookup_env Σ lst.(inductive_mind) = Some (InductiveDecl ml) ->
     #|pu'| = #|abstract_instance ml.(ind_universes)|) ->
  ctor_fits (gV (block_base (genv_of rest) kn mdecl) kn mdecl R) w mdecl idecl pv iv k bs ->
  exS (list ZFSet) (fun l => nth (#|cdecl.(cstr_args)| - S j) bs ∅ ≡ spine l ∧
    all_in (fun a => a ∈ interp (gV (block_base (genv_of rest) kn mdecl) kn mdecl R) w (fun _ => ∅)
      (tInd ind pi pars)) l).
Proof.
  intros hd hpre hkn hi hk hnl hj ht hc hls hu hf.
  exact (leaf_spine Σ m pre rest kn mdecl R w _ idecl cdecl dcl ind k j lst pu' pi pars _ hd hpre hkn hi hk hj ht hls hu
    (ctor_fits_field _ w mdecl idecl pv iv k bs cdecl dcl j hk hnl hj hc hf)).
Qed.

(** N3-D (run 300): induction on the outer type of a nested list guard.
    Elements of [⟦T⟧] (the fibre of the block's least fixed point, see
    [genv_of_ind_block]) are constructor values whose leaf fields
    [list T] are spines of elements of [⟦T⟧] on which the property holds.
    The valuation agreement [vagree (subst_instance_valuation pi w) w] is
    a hypothesis; [vagree_inst_nil] and [vagree_inst_abstract] discharge
    it for the empty and the abstract instance. *)
Lemma all_in_impl (P Q : ZFSet -> SProp) l : (forall a, P a -> Q a) -> all_in P l -> all_in Q l.
Proof.
  intros h. induction l as [|a l IH]; cbn; [intros t; exact t|].
  intros [h1 h2]. exact (mkAndS (h a h1) (IH h2)).
Qed.

Lemma nested_leaf_ind {cf : checker_flags} Σ (m : env_model Σ) pre rest kn mdecl
    (hg0 : genv_ok (block_base (genv_of rest) kn mdecl))
    (hnpars : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params))
    (hpar : forall R R' w, tagree (gV (block_base (genv_of rest) kn mdecl) kn mdecl R) w
              (gV (block_base (genv_of rest) kn mdecl) kn mdecl R') w (ptel mdecl))
    (G : valuation -> Prop) (hGc : gclosed G) (hmG : ctor_mono_on (block_base (genv_of rest) kn mdecl) kn mdecl G)
    ind idecl pi pars lst pu' A0 w (P : ZFSet -> SProp) :
  Σ.(declarations) = pre ++ (kn, InductiveDecl mdecl) :: rest ->
  ~ In kn (map fst pre) ->
  ind.(inductive_mind) = kn ->
  nth_error mdecl.(ind_bodies) ind.(inductive_ind) = Some idecl ->
  G w ->
  vagree (PCUICUnivSubstitutionConv.subst_instance_valuation pi w) w ->
  (forall R, map (interp (gV (block_base (genv_of rest) kn mdecl) kn mdecl R) w (fun _ => ∅)) pars = A0) ->
  closedn 0 (tInd lst pu' [tInd ind pi pars]) ->
  list_shapedb Σ lst = true ->
  (forall ml, lookup_env Σ lst.(inductive_mind) = Some (InductiveDecl ml) ->
     #|pu'| = #|abstract_instance ml.(ind_universes)|) ->
  (forall k cdecl, nth_error idecl.(ind_ctors) k = Some cdecl -> no_letsb cdecl.(cstr_args) = true) ->
  (forall k cdecl bs x, nth_error idecl.(ind_ctors) k = Some cdecl ->
     x ∈ bbnd mdecl w ind.(inductive_ind) -> x ≡ ctor_val idecl k bs ->
     (forall j dcl, nth_error cdecl.(cstr_args) j = Some dcl ->
        dcl.(decl_type) = tInd lst pu' [tInd ind pi pars] ->
        exS (list ZFSet) (fun l => nth (#|cdecl.(cstr_args)| - S j) bs ∅ ≡ spine l ∧
          all_in (fun a => a ∈ fib (bbnd mdecl w) (block_lfp (block_base (genv_of rest) kn mdecl) kn mdecl w)
                             ind.(inductive_ind) A0 ∧ P a) l)) ->
     P x) ->
  forall x, x ∈ fib (bbnd mdecl w) (block_lfp (block_base (genv_of rest) kn mdecl) kn mdecl w)
              ind.(inductive_ind) A0 -> P x.
Proof.
  intros hd hpre hkn hi hGw hv hpars hcl hls hu hnl hstep x hx.
  set g0 := block_base (genv_of rest) kn mdecl.
  pose (P' := fun j a y => y ∈ bbnd mdecl w j -> j ≡ ind.(inductive_ind) -> a ≡ A0 -> P y).
  have hx' := fstS (ZFincomp _ _ _) hx.
  refine (block_lfp_ind_on g0 kn mdecl hg0 hnpars hpar G hGc hmG w P' hGw _ _ _ _ (sndS hx') (fstS hx') (eqS_refl _) (eqS_refl _)).
  clear x hx hx'. intros j a x hΨ hb ej ea.
  have hΨ' := transpS (fun j => blockΨ g0 kn mdecl _ w j a x) ej hΨ.
  have hΨ'' := transpS (fun a => blockΨ g0 kn mdecl _ w ind.(inductive_ind) a x) ea hΨ'.
  clear hΨ hΨ'. unfold blockΨ in hΨ''. rw hi in hΨ''. destruct hΨ'' as [_ [_ [hsem _]]].
  have hb' := transpS (fun j => x ∈ bbnd mdecl w j) ej hb.
  unfold ind_sem_v in hsem. destruct (sndS (fstS (ZFincomp _ _ _) hsem)) as [k [bs [hxv hf]]].
  have hf0 := hf. unfold ctor_fits in hf. destruct (nth_error idecl.(ind_ctors) k) as [cdecl|] eqn:hk; [|destruct hf].
  apply (hstep k cdecl bs x hk hb' hxv). intros jj dcl hj ht.
  destruct (leaf_field_spine Σ m pre rest kn mdecl _ w _ _ bs idecl cdecl dcl ind k jj lst pu' pi pars
    hd hpre hkn hi hk (hnl k cdecl hk) hj ht ltac:(rw ht; exact hcl) hls hu hf0) as [l [hl hall]].
  exists l. refine (mkAndS hl _). refine (all_in_impl _ _ l _ hall). clear hall.
  intros y hy.
  pose (R' := fun w1 j1 a1 x1 => block_lfp g0 kn mdecl w1 j1 a1 x1 ∧ (vagree w1 w -> P' j1 a1 x1)).
  change (y ∈ (gV g0 kn mdecl R').(g_ind) ind pi w (map (interp (gV g0 kn mdecl R') w (fun _ => ∅)) pars)) in hy.
  rw hpars in hy. unfold gV in hy. cbn [g_ind] in hy. rw hkn eqb_refl in hy.
  have hy' := fstS (ZFincomp _ _ _) hy. destruct hy' as [hyb [hyl hyP]].
  rw (bbnd_vagree mdecl _ _ _ hv) in hyb.
  have hyl' := block_lfp_inv g0 kn mdecl _ _ hv _ _ _ hyl.
  refine (mkAndS (sndS (ZFincomp _ _ _) (mkAndS hyb hyl')) (hyP hv hyb (eqS_refl _) (eqS_refl _))).
Qed.

Lemma vagree_inst_nil v :
  vagree (PCUICUnivSubstitutionConv.subst_instance_valuation [] (PCUICUnivSubstitutionConv.subst_instance_valuation [] v))
    (PCUICUnivSubstitutionConv.subst_instance_valuation [] v).
Proof. split; [reflexivity|]. intros [|n]; reflexivity. Qed.

Lemma vagree_inst_abstract mdecl v :
  vagree (PCUICUnivSubstitutionConv.subst_instance_valuation (abstract_ind_instance mdecl)
            (PCUICUnivSubstitutionConv.subst_instance_valuation (abstract_ind_instance mdecl) v))
    (PCUICUnivSubstitutionConv.subst_instance_valuation (abstract_ind_instance mdecl) v).
Proof. apply vagree_abstract. unfold abstract_ind_instance, Instance.of_level_instance. now rw length_map. Qed.

Lemma genv_of_ind_block Σ pre rest kn mdecl ind u v args :
  Σ.(declarations) = pre ++ (kn, InductiveDecl mdecl) :: rest ->
  ~ In kn (map fst pre) -> ind.(inductive_mind) = kn -> block_noocc kn mdecl = false ->
  (genv_of Σ.(declarations)).(g_ind) ind u v args =
  fib (bbnd mdecl (PCUICUnivSubstitutionConv.subst_instance_valuation u v))
    (block_lfp (block_base (genv_of rest) kn mdecl) kn mdecl (PCUICUnivSubstitutionConv.subst_instance_valuation u v))
    ind.(inductive_ind) args.
Proof.
  intros hd hpre hkn hb. rw hd genv_of_ind_app; [now rw hkn|].
  change (((kn, InductiveDecl mdecl) :: rest)) with ((kn, InductiveDecl mdecl) :: rest).
  cbn [genv_of g_ind]. unfold ind_of. rw hkn eqb_refl hb. reflexivity.
Qed.


(** ** Inversion of the checker (run 301, group A) *)
Lemma outer_okb_shape Σ d :
  outer_okb Σ d = true ->
  exists na sT sP T P na' s1 s2 A B ci p brs,
    d.(dtype) = tProd na sT sP T P /\
    d.(BasicAst.dbody) = tLambda na' s1 s2 A B (tCase ci p (tRel 0) brs).
Proof.
  unfold outer_okb. intros h. move/andP: h => [_ h].
  destruct (dtype d) eqn:e1; try discriminate h.
  destruct (BasicAst.dbody d) eqn:e2; try discriminate h.
  repeat match type of h with context [match ?t with _ => _ end] =>
    is_var t; destruct t; try discriminate h end.
  do 13 eexists; split; reflexivity.
Qed.

Lemma outer_okb_inv Σ d na sT sP T P na' s1 s2 A B ci p brs :
  outer_okb Σ d = true -> d.(dtype) = tProd na sT sP T P ->
  d.(BasicAst.dbody) = tLambda na' s1 s2 A B (tCase ci p (tRel 0) brs) ->
  d.(rarg) = 0 /\ closedn 0 T /\ closedn 0 P /\ Sort.is_propositional sT = false /\
  Sort.is_propositional sP = false /\ plain_blockb Σ ci.(ci_ind) /\ pred_noccur 1 p /\
  T = tInd ci.(ci_ind) p.(puinst) p.(pparams) /\
  (forall br, In br brs -> branch_okb Σ T (S #|br.(bcontext)|) #|br.(bcontext)| br.(bbody)) /\
  exists sQ Q, brs_codom brs = Some (sQ, Q) /\ brs_leaves_okb Σ ci.(ci_ind) sQ Q 0 brs.
Proof.
  unfold outer_okb. intros h hty hbd. rewrite hty hbd in h. splitb.
  destruct (brs_codom brs) as [[sQ Q]|] eqn:ec; [|discriminate].
  repeat split; try assumption; try (apply/eqb_eq; assumption); try (apply negbTE; assumption).
  - intros br hin. match goal with H : is_true (forallb _ brs) |- _ => exact (proj1 (forallb_forall _ _) H br hin) | H : forallb _ brs = true |- _ => exact (proj1 (forallb_forall _ _) H br hin) end.
  - exists sQ, Q. split; [reflexivity|assumption].
Qed.


Local Ltac leaves_tac := repeat match goal with |- context [match ?t with _ => _ end] => is_var t; destruct t end; cbn in *.

Lemma leaves_fix t u j : In (u, j) (leaves t) -> exists d', u = tFix [d'] 0.
Proof.
  induction t using term_forall_list_ind; cbn; try tauto.
  2: { intros h. apply in_concat in h as [l [hl hx]].
       apply in_map_iff in hl as [x [<- hin]].
       destruct (All_In _ _ x hin X) as [ih]. exact (ih hx). }
  leaves_tac.
  all: try tauto.
  all: intros h; first [destruct h as [h|[]]; inversion h; subst; eexists; reflexivity
                       | apply in_app_or in h; destruct h; eauto].
Qed.

Lemma leaves_obligations T P sT sP F t d' j :
  In (tFix [d'] 0, j) (leaves t) ->
  incl (inner_obligations T P sT sP F d') (branch_obligations T P sT sP F t).
Proof.
  induction t using term_forall_list_ind; cbn; try tauto.
  2: { intros h. apply in_concat in h as [l [hl hx]].
       apply in_map_iff in hl as [x [<- hin]].
       destruct (All_In _ _ x hin X) as [ih]. intros ob ho. apply in_concat. exists (branch_obligations T P sT sP F x).
       split; [now apply in_map|exact (ih hx ob ho)]. }
  leaves_tac.
  all: try tauto.
  all: intros h; first [destruct h as [h|[]]; inversion h; subst; apply incl_refl
                       | apply in_app_or in h; destruct h; eauto using incl_appl, incl_appr].
Qed.

Lemma brs_leaves_okb_nth Σ ind sQ Q k brs i br :
  brs_leaves_okb Σ ind sQ Q k brs = true -> nth_error brs i = Some br ->
  leaves_okb Σ ind sQ Q (k + i) br = true.
Proof.
  revert k i. induction brs as [|b brs IH]; intros k i h hi; [destruct i; discriminate|].
  cbn in h. move/andP: h => [h1 h2]. destruct i as [|i]; cbn in hi.
  - inversion hi; subst. now rw Nat.add_0_r.
  - rw Nat.add_succ_r -Nat.add_succ_l. exact (IH (S k) i h2 hi).
Qed.

Lemma leaves_okb_inv Σ ind sQ Q k br u j ls :
  leaves_okb Σ ind sQ Q k br = true -> leaves br.(bbody) = (u, j) :: ls ->
  (forall l, In l (leaves br.(bbody)) -> l = (u, j)) /\
  (exists sQ', fix_codom u = Some (sQ', Q) /\ tSort sQ' = tSort sQ) /\
  exists args dcl, ctor_args_of Σ ind k = Some args /\ nth_error args j = Some dcl /\
    dcl.(decl_type) = fix_dom u.
Proof.
  unfold leaves_okb. intros h hl. rewrite hl in h. splitb.
  split; [|split].
  - rw hl. intros l [<-|hin]; [reflexivity|].
    match goal with H : is_true (forallb _ ls) |- _ => have hf := proj1 (forallb_forall _ _) H l hin
                  | H : forallb _ ls = true |- _ => have hf := proj1 (forallb_forall _ _) H l hin end.
    move/andP: hf => [e1 e2]. destruct l as [l1 l2]. cbn in *. f_equal; apply/eqb_eq; assumption.
  - destruct (fix_codom u) as [[sQ' Q']|]; [|discriminate]. splitb. exists sQ'.
    split; [f_equal; f_equal; apply/eqb_eq; assumption|apply/eqb_eq; assumption].
  - destruct (ctor_args_of Σ ind k) as [args|]; [|discriminate].
    destruct (nth_error args j) as [dcl|] eqn:e; [|discriminate].
    exists args, dcl. split; [reflexivity|]. split; [exact e|apply/eqb_eq; assumption].
Qed.

Lemma nested_obligations_inner d na sT sP T P na' s1 s2 A B ci p brs br d' j :
  d.(dtype) = tProd na sT sP T P ->
  d.(BasicAst.dbody) = tLambda na' s1 s2 A B (tCase ci p (tRel 0) brs) ->
  In br brs -> In (tFix [d'] 0, j) (leaves br.(bbody)) ->
  incl (inner_obligations T P sT sP (S #|br.(bcontext)|) d') (nested_obligations [d]).
Proof.
  intros hty hbd hin hl. unfold nested_obligations. rw hty hbd.
  apply incl_appl. intros ob hob. apply in_concat.
  exists (branch_obligations T P sT sP (S #|br.(bcontext)|) br.(bbody)). split.
  - apply in_map_iff. exists br. split; [reflexivity|exact hin].
  - exact (leaves_obligations T P sT sP _ _ d' j hl ob hob).
Qed.

Lemma nested_obligations_outer d na sT sP T P na' s1 s2 A B ci p brs :
  d.(dtype) = tProd na sT sP T P ->
  d.(BasicAst.dbody) = tLambda na' s1 s2 A B (tCase ci p (tRel 0) brs) ->
  incl (outer_obligation sT sP T P ci p brs) (nested_obligations [d]).
Proof. intros hty hbd. unfold nested_obligations. rw hty hbd. apply incl_appr, incl_refl. Qed.


(** ** The cover of the outer recursion (run 301, group B)

    [cover_of_ind]: when the outer nodes are the nodes [(0, e)] whose
    argument [sel e] is in a set [TS] with an induction principle on the
    spine elements of the leaf fields, and the step is determined by
    the nodes of these elements, every node is in the least fixed point
    of [determined]. *)
Lemma cover_of_ind (TS : ZFSet) (Step : (ZFSet -> SProp) -> ZFSet -> SProp)
    (hind : forall P : ZFSet -> SProp, (forall x, Step P x -> P x) -> forall x, x ∈ TS -> P x)
    (D : nested_pred fnode) (Bs : fnode -> ZFSet) (H : fnode -> (fnode -> ZFSet) -> ZFSet)
    (sel : ZFSet -> ZFSet)
    (hD1 : forall n e, D (S n, e) -> FalseS) (hD0 : forall e, D (0, e) -> sel e ∈ TS)
    (hstep : forall (X : nested_pred fnode) x,
       Step (fun a => forall e, D (0, e) -> sel e ≡ a -> X (0, e)) x ->
       forall e, D (0, e) -> sel e ≡ x -> NF.determined D Bs H X (0, e)) :
  nested_le D (nested_lfp (NF.determined D Bs H)).
Proof.
  intros [[|n] e] hD; [|destruct (hD1 n e hD)].
  refine (hind (fun x => forall e, D (0, e) -> sel e ≡ x -> nested_lfp (NF.determined D Bs H) (0, e)) _
            (sel e) (hD0 e hD) e hD ltac:(reflexivity)).
  intros x hs e' hD' he'. apply (nested_lfp_closed _ (NF.determined_mono D Bs H)).
  exact (hstep _ x hs e' hD' he').
Qed.


(** [nested_cover]: the cover for the nodes of an inductive [ind] of a
    block whose constructors have leaf fields [list (ind pars)], by
    [nested_leaf_ind].  The step [hstep] is the locality of [H]: it may
    use the constructor form of the argument and the spines of its leaf
    fields, whose elements have nodes in [X]. *)
Lemma nested_cover {cf : checker_flags} Σ (m : env_model Σ) pre rest kn mdecl
    (hg0 : genv_ok (block_base (genv_of rest) kn mdecl))
    (hnpars : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params))
    (hpar : forall R R' w, tagree (gV (block_base (genv_of rest) kn mdecl) kn mdecl R) w
              (gV (block_base (genv_of rest) kn mdecl) kn mdecl R') w (ptel mdecl))
    (G : valuation -> Prop) (hGc : gclosed G) (hmG : ctor_mono_on (block_base (genv_of rest) kn mdecl) kn mdecl G)
    ind idecl u v args pi pars lst pu'
    (D : nested_pred fnode) (Bs : fnode -> ZFSet) (H : fnode -> (fnode -> ZFSet) -> ZFSet) (sel : ZFSet -> ZFSet) :
  Σ.(declarations) = pre ++ (kn, InductiveDecl mdecl) :: rest ->
  ~ In kn (map fst pre) ->
  ind.(inductive_mind) = kn -> block_noocc kn mdecl = false ->
  nth_error mdecl.(ind_bodies) ind.(inductive_ind) = Some idecl ->
  G (PCUICUnivSubstitutionConv.subst_instance_valuation u v) ->
  vagree (PCUICUnivSubstitutionConv.subst_instance_valuation pi (PCUICUnivSubstitutionConv.subst_instance_valuation u v))
    (PCUICUnivSubstitutionConv.subst_instance_valuation u v) ->
  (forall R, map (interp (gV (block_base (genv_of rest) kn mdecl) kn mdecl R)
                    (PCUICUnivSubstitutionConv.subst_instance_valuation u v) (fun _ => ∅)) pars = args) ->
  closedn 0 (tInd lst pu' [tInd ind pi pars]) ->
  list_shapedb Σ lst = true ->
  (forall ml, lookup_env Σ lst.(inductive_mind) = Some (InductiveDecl ml) ->
     #|pu'| = #|abstract_instance ml.(ind_universes)|) ->
  (forall k cdecl, nth_error idecl.(ind_ctors) k = Some cdecl -> no_letsb cdecl.(cstr_args) = true) ->
  (forall n e, D (S n, e) -> FalseS) ->
  (forall e, D (0, e) -> sel e ∈ (genv_of Σ.(declarations)).(g_ind) ind u v args) ->
  (forall (X : nested_pred fnode) x k cdecl bs,
     nth_error idecl.(ind_ctors) k = Some cdecl -> x ≡ ctor_val idecl k bs ->
     (forall j dcl, nth_error cdecl.(cstr_args) j = Some dcl ->
        dcl.(decl_type) = tInd lst pu' [tInd ind pi pars] ->
        exS (list ZFSet) (fun l => nth (#|cdecl.(cstr_args)| - S j) bs ∅ ≡ spine l ∧
          all_in (fun a => a ∈ (genv_of Σ.(declarations)).(g_ind) ind u v args ∧
                           forall e, D (0, e) -> sel e ≡ a -> X (0, e)) l)) ->
     forall e, D (0, e) -> sel e ≡ x -> NF.determined D Bs H X (0, e)) ->
  nested_le D (nested_lfp (NF.determined D Bs H)).
Proof.
  intros hd hpre hkn hb hid hG hva hpars hcl hsh hpu hlets hD1 hD0 hstep.
  have hT := genv_of_ind_block Σ pre rest kn mdecl ind u v args hd hpre hkn hb.
  refine (cover_of_ind ((genv_of Σ.(declarations)).(g_ind) ind u v args)
    (fun P x => forall K : SProp, (forall k cdecl bs, nth_error idecl.(ind_ctors) k = Some cdecl ->
        x ≡ ctor_val idecl k bs ->
        (forall j dcl, nth_error cdecl.(cstr_args) j = Some dcl ->
           dcl.(decl_type) = tInd lst pu' [tInd ind pi pars] ->
           exS (list ZFSet) (fun l => nth (#|cdecl.(cstr_args)| - S j) bs ∅ ≡ spine l ∧
             all_in (fun a => a ∈ (genv_of Σ.(declarations)).(g_ind) ind u v args ∧ P a) l)) -> K) -> K)
    _ D Bs H sel hD1 hD0 _).
  - intros P step x hx. rewrite hT in hx. revert x hx.
    refine (nested_leaf_ind Σ m pre rest kn mdecl hg0 hnpars hpar G hGc hmG ind idecl pi pars lst pu' args
              _ P hd hpre hkn hid hG hva hpars hcl hsh hpu hlets _).
    intros k cdecl bs x hk _ hxv hf. apply step. intros K hK. apply (hK k cdecl bs hk hxv).
    intros j dcl hj hdj. destruct (hf j dcl hj hdj) as [l [h1 h2]]. exists l. split; [exact h1|].
    refine (all_in_impl _ _ l _ h2). intros a [ha hp]. split; [|exact hp]. rewrite hT. exact ha.
  - intros X x hs e hDe hse. apply hs. intros k cdecl bs hk hxv hf.
    exact (hstep X x k cdecl bs hk hxv hf e hDe hse).
Qed.


(** ** Existence and uniqueness for an accepted nested fixpoint (run 301, group C)

    [outer_case_agree]: in the branch selected by the matched value, the
    outer body and the leaf-replaced body of the outer obligation agree
    when the slot [1] (the outer function, resp. [y]) is changed and the
    leaves of the branch have the value put in [y]. *)
Lemma nth_mapi_at {A} (f : nat -> A -> ZFSet) l k a :
  nth_error l k = Some a -> nth k (mapi f l) ∅ = f k a.
Proof. intros h. apply nth_error_nth. rw nth_error_mapi h. reflexivity. Qed.

Lemma outer_case_agree g v Σ T ci p brs br k E E' y :
  pred_noccur 1 p = true -> nth_error brs k = Some br ->
  branch_okb Σ T (S #|br.(bcontext)|) #|br.(bcontext)| br.(bbody) = true ->
  ctor_guard k (E 0) -> (forall i, (i == 1) = false -> E' i ≡ E i) -> E' 1 ≡ y ->
  (forall u j, In (u, j) (leaves br.(bbody)) -> forall na sA sB A B, Sort.is_propositional sB = false ->
     interp g v (ctx_env #|br.(bcontext)| (g.(g_branch) ci.(ci_ind) k p.(puinst) v
        (map (interp g v E) p.(pparams)) (map (interp g v E) p.(pindices)) (E 0)) E) (tApp na sA sB A B u (tRel j)) ≡ y) ->
  interp g v E (tCase ci p (tRel 0) brs) ≡
  interp g v E' (tCase ci p (tRel 0)
    (map (fun br => {| bcontext := br.(bcontext); bbody := repl_leaves (S #|br.(bcontext)|) br.(bbody) |}) brs)).
Proof.
  intros hpn hk hbr hg hE hy hl. rw !interp_tCase. destruct (Sort.is_propositional (psort p)); [reflexivity|].
  assert (hpv : map (interp g v E') p.(pparams) ≡ map (interp g v E) p.(pparams)).
  { apply map_eqS. unfold pred_noccur in hpn. move/andP: hpn => [hpn _]. move/andP: hpn => [hpn _].
    apply forallb_All in hpn. eapply All_impl; [exact hpn|]. intros t ht. constructor.
    apply (interp_noccur g v t (fun i => i == 1)); [|exact hE].
    intros k' e. have e' : k' = 1 by (apply/eqb_eq; exact e). subst k'. exact ht. }
  assert (hiv : map (interp g v E') p.(pindices) ≡ map (interp g v E) p.(pindices)).
  { apply map_eqS. unfold pred_noccur in hpn. move/andP: hpn => [hpn _]. move/andP: hpn => [_ hpn].
    apply forallb_All in hpn. eapply All_impl; [exact hpn|]. intros t ht. constructor.
    apply (interp_noccur g v t (fun i => i == 1)); [|exact hE].
    intros k' e. have e' : k' = 1 by (apply/eqb_eq; exact e). subst k'. exact ht. }
  pose proof (hE 0 eq_refl) as h0.
  refine (trans _ (sym (case_val_args _ _ _ _ _ _ _ _ _ _ _ _ hpv hiv h0))).
  have hlen : k < #|brs| by apply nth_error_Some_length in hk.
  unfold case_val. change (interp g v E (tRel 0)) with (E 0).
  refine (trans (case_sel_at2 _ k _ hg _) _); [now rw mapi_length|].
  refine (trans _ (sym (case_sel_at2 _ k _ hg _))); [|now rw mapi_length length_map].
  rw (nth_mapi_at _ _ _ _ hk).
  have hk' : nth_error (map (fun br => {| bcontext := br.(bcontext); bbody := repl_leaves (S #|br.(bcontext)|) br.(bbody) |}) brs) k
    = Some {| bcontext := br.(bcontext); bbody := repl_leaves (S #|br.(bcontext)|) br.(bbody) |} by rw nth_error_map hk.
  rw (nth_mapi_at _ _ _ _ hk'). cbn [bcontext bbody].
  refine (repl_leaves_interp g v Σ T (S #|br.(bcontext)|) #|br.(bcontext)| y _ _ _ hbr _ _ hl).
  - intros i hi. unfold ctx_env. destruct (i <? #|br.(bcontext)|) eqn:e; [reflexivity|].
    apply hE. apply Nat.ltb_ge in e. destruct (eqb_spec (i - #|br.(bcontext)|) 1) as [h|h]; [|reflexivity].
    assert (i = S #|br.(bcontext)|) as -> by lia. rw eqb_refl in hi. discriminate.
  - have e := ctx_env_after #|br.(bcontext)| (g_branch g (ci_ind ci) k (puinst p) v (map (interp g v E) (pparams p)) (map (interp g v E) (pindices p)) (E 0)) E' 1.
    rw Nat.add_1_r in e. rw e. exact hy.
Qed.


(** C2: the value of a leaf call [tFix [d] 0] applied to a variable. *)
Definition lval (g : genv) (v : valuation) (E : nat -> ZFSet) (F : nat) (u : term) (j : nat) : ZFSet :=
  match u with
  | tFix [d'] _ =>
    match d'.(BasicAst.dbody) with
    | tLambda _ _ _ _ _ (tCase _ _ _ [bn; bc]) =>
      lfold (interp g v E bn.(bbody))
        (fun a xs y => interp g v (ctx_env 4 [xs; a; y; app (E F) a] E)
          (rename (cons_ren F) (cons_body F bc.(bbody)))) (E j)
    | _ => ∅
    end
  | _ => ∅
  end.

Lemma leaf_value {cf : checker_flags} (Σ : global_env) (m : env_model Σ) (v : valuation) (γ : nat -> ZFSet)
  (T : term) (F : nat) (d : def sort term) (hd : inner_okb Σ T F d = true)
  (na : aname) (sL sQ : sort) (L Q : term) (hty : d.(dtype) = tProd na sL sQ L Q)
  (na' : aname) (s1 s2 : sort) (A B : term) (ci : case_info) (p : predicate term) (bn bc : branch term)
  (hbd : d.(BasicAst.dbody) = tLambda na' s1 s2 A B (tCase ci p (tRel 0) [bn; bc]))
  (mdecl : mutual_inductive_body)
  (hl : lookup_env Σ ci.(ci_ind).(inductive_mind) = Some (InductiveDecl mdecl))
  (hu : #|p.(puinst)| = #|abstract_instance mdecl.(ind_universes)|)
  (hpi : forall h, (forall x, x ∈ in_L Σ v γ L -> h x ∈ interp (genv_of Σ.(declarations)) v γ Q) ->
     lam (in_L Σ v γ L) h ∈ interp (genv_of Σ.(declarations)) v γ d.(dtype))
  (nil_ok : in_base Σ v γ bn ∈ interp (genv_of Σ.(declarations)) v γ Q)
  (cons_ok : forall a l y, a ∈ in_T Σ v γ T -> all_in (fun b => b ∈ in_T Σ v γ T) l -> spine l ∈ in_L Σ v γ L ->
     y ∈ interp (genv_of Σ.(declarations)) v γ Q ->
     in_step Σ v γ F bc a (spine l) y ∈ interp (genv_of Σ.(declarations)) v γ Q)
  (j : nat) (hj : γ j ∈ in_L Σ v γ L)
  (na0 : aname) (sA sB : sort) (A0 B0 : term) (hsB : Sort.is_propositional sB = false) :
  interp (genv_of Σ.(declarations)) v γ (tApp na0 sA sB A0 B0 (tFix [d] 0) (tRel j))
  ≡ lval (genv_of Σ.(declarations)) v γ F (tFix [d] 0) j.
Proof.
  have hfix := inner_fix_value Σ m v γ T F d hd na sL sQ L Q hty na' s1 s2 A B ci p bn bc hbd mdecl hl hu
    hpi nil_ok cons_ok.
  unfold lval. rewrite hbd.
  change (interp (genv_of Σ.(declarations)) v γ (tApp na0 sA sB A0 B0 (tFix [d] 0) (tRel j))) with
    (if Sort.is_propositional sB then ∅
     else app (interp (genv_of Σ.(declarations)) v γ (tFix [d] 0)) (γ j)).
  rewrite hsB.
  refine (trans (transpS (fun z => app (interp (genv_of Σ.(declarations)) v γ (tFix [d] 0)) (γ j) ≡ app z (γ j))
    hfix (eqS_refl _)) _).
  exact (app_lam _ _ _ hj).
Qed.

(** C3: the inner nil/cons premises of [inner_fix_value] from the inner obligations. *)
(** The renamed cons term reads only the four slots of its obligation. *)
Lemma cons_term_local g v Σ T F d na sL sQ L Q na' s1 s2 A B ci p bn bc
  (hd : inner_okb Σ T F d = true) (hty : d.(dtype) = tProd na sL sQ L Q)
  (hbd : d.(BasicAst.dbody) = tLambda na' s1 s2 A B (tCase ci p (tRel 0) [bn; bc]))
  (vals : list ZFSet) (γ γ' : nat -> ZFSet) :
  interp g v (ctx_env 4 vals γ) (rename (cons_ren F) (cons_body F bc.(bbody)))
  ≡ interp g v (ctx_env 4 vals γ') (rename (cons_ren F) (cons_body F bc.(bbody))).
Proof.
  destruct (inner_okb_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hty hbd)
    as (hcL & hcQ & hsQ & hs2 & hps & hA & hLe & hsh & hbn0 & hcbn & hbc2 & hco1 & hco2 & hcc & hn2 & hnF).
  refine (trans (interp_rename _ _ _ _ _) (trans _ (sym (interp_rename _ _ _ _ _)))).
  apply (interp_noccur _ _ _ (fun i => (i == 2) || ((4 <=? i) && (i <? 4 + F)) || (5 + F <=? i))).
  - intros k hk. destruct (Nat.eq_dec k 2) as [e2|h2]; [subst k; exact hn2|].
    destruct (Nat.leb_spec (5 + F) k) as [h3|h3].
    { apply closedn_noccur_between. eapply closed_upwards; [exact hcc|lia]. }
    destruct (Nat.leb_spec 4 k), (Nat.ltb_spec k (4 + F)).
    all: try (eapply noccur_between_sub; [exact hnF|lia|lia]).
    all: exfalso; apply h2; apply/eqb_eq; move: hk; rewrite ?andbF ?andbT ?orbF; auto.
  - intros i hi.
    have hi' : i = 0 \/ i = 1 \/ i = 3 \/ i = 4 + F.
    { move: hi. destruct (eqb_spec i 2), (Nat.leb_spec 4 i), (Nat.ltb_spec i (4 + F)), (Nat.leb_spec (5 + F) i);
        cbn; try discriminate; intros _; lia. }
    destruct hi' as [-> | [-> | [-> | ->]]].
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + unfold cons_ren. rewrite eqb_refl.
      have e3 : (4 + F == 3) = false by (destruct (eqb_spec (4 + F) 3); [lia|reflexivity]).
      rewrite e3. reflexivity.
Qed.

Lemma inner_nil_ok {cf : checker_flags} (Σ : global_env_ext) (Tt : context -> term -> term -> Type) (Γ : context)
  (v : valuation) (γ : nat -> ZFSet) (T P : term) (sT sP : sort) (F : nat) (d : def sort term)
  (hd : inner_okb Σ T F d = true)
  (na : aname) (sL sQ : sort) (L Q : term) (hty : d.(dtype) = tProd na sL sQ L Q)
  (na' : aname) (s1 s2 : sort) (A B : term) (ci : case_info) (p : predicate term) (bn bc : branch term)
  (hbd : d.(BasicAst.dbody) = tLambda na' s1 s2 A B (tCase ci p (tRel 0) [bn; bc]))
  (hob : forall ob, In ob (inner_obligations T P sT sP F d) ->
     on_obligation (Prop_local_conj Tt (PtyX Σ (genv_of Σ.(declarations)))) Γ ob)
  (hv : satisfies v Σ) (γ0 : nat -> ZFSet) (hΓ : sat_ctx (genv_of Σ.(declarations)) v γ0 Γ) :
  in_base Σ v γ bn ∈ interp (genv_of Σ.(declarations)) v γ Q.
Proof.
  destruct (inner_okb_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hty hbd)
    as (hcL & hcQ & hsQ & hs2 & hps & hA & hLe & hsh & hbn0 & hcbn & _).
  assert (hin : In (mk_fix_obligation [] bn.(bbody) Q sQ) (inner_obligations T P sT sP F d)).
  { unfold inner_obligations. rw hty hbd. left. reflexivity. }
  have h := obligation_at Σ (genv_of Σ.(declarations)) Γ Tt _ (hob _ hin) v γ0 hv hΓ [] eq_refl
    (ctx_env 0 [] γ0) (fun i => eqS_refl _) ltac:(cbn; constructor).
  cbn [ob_sort ob_term ob_type] in h. rw hsQ in h.
  unfold in_base.
  exact (transpS (fun z => z ∈ _) (interp_closed0 _ _ _ _ γ hcbn)
    (transpS (fun z => _ ∈ z) (interp_closed0 _ _ _ _ γ hcQ) h)).
Qed.

Lemma inner_cons_ok_at {cf : checker_flags} (Σ : global_env_ext) (Tt : context -> term -> term -> Type) (Γ : context)
  (v : valuation) (γ : nat -> ZFSet) (T P : term) (sT sP : sort) (F : nat) (d : def sort term)
  (hd : inner_okb Σ T F d = true)
  (na : aname) (sL sQ : sort) (L Q : term) (hty : d.(dtype) = tProd na sL sQ L Q)
  (na' : aname) (s1 s2 : sort) (A B : term) (ci : case_info) (p : predicate term) (bn bc : branch term)
  (hbd : d.(BasicAst.dbody) = tLambda na' s1 s2 A B (tCase ci p (tRel 0) [bn; bc]))
  (hob : forall ob, In ob (inner_obligations T P sT sP F d) ->
     on_obligation (Prop_local_conj Tt (PtyX Σ (genv_of Σ.(declarations)))) Γ ob)
  (hv : satisfies v Σ) (γ0 : nat -> ZFSet) (hΓ : sat_ctx (genv_of Σ.(declarations)) v γ0 Γ)
  (hcT : closedn 0 T) (hcP : closedn 0 P)
  :
  forall a l y, a ∈ in_T Σ v γ T -> app (γ F) a ∈ interp (genv_of Σ.(declarations)) v γ P -> spine l ∈ in_L Σ v γ L ->
     y ∈ interp (genv_of Σ.(declarations)) v γ Q ->
     in_step Σ v γ F bc a (spine l) y ∈ interp (genv_of Σ.(declarations)) v γ Q.
Proof.
  destruct (inner_okb_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hty hbd)
    as (hcL & hcQ & hsQ & _).
  intros a l y ha hFa hl hy.
  assert (hin : In (mk_fix_obligation [ob_bind sL L; ob_bind sT T; ob_bind sQ Q; ob_bind sP P]
       (rename (cons_ren F) (cons_body F bc.(bbody))) Q sQ) (inner_obligations T P sT sP F d)).
  { unfold inner_obligations. rw hty hbd. right. left. reflexivity. }
  pose (E := ctx_env 4 [spine l; a; y; app (γ F) a] γ0).
  assert (hs : sat_ass (genv_of Σ.(declarations)) v E [ob_bind sL L; ob_bind sT T; ob_bind sQ Q; ob_bind sP P]).
  { cbn [sat_ass ob_bind vass decl_body decl_type].
    split; [split; [split; [split|]|]|].
    - constructor.
    - exact (transpS (fun z => _ ∈ z) (interp_closed0 _ _ _ γ _ hcP) hFa).
    - exact (transpS (fun z => _ ∈ z) (interp_closed0 _ _ _ γ _ hcQ) hy).
    - exact (transpS (fun z => _ ∈ z) (interp_closed0 _ _ _ γ _ hcT) ha).
    - exact (transpS (fun z => _ ∈ z) (interp_closed0 _ _ _ γ _ hcL) hl). }
  have h := obligation_at Σ (genv_of Σ.(declarations)) Γ Tt _ (hob _ hin) v γ0 hv hΓ
    [spine l; a; y; app (γ F) a] eq_refl E (fun i => eqS_refl _) hs.
  cbn [ob_sort ob_term ob_type] in h. rw hsQ in h.
  exact (transpS (fun z => z ∈ _) (cons_term_local _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hty hbd _ γ0 γ)
    (transpS (fun z => _ ∈ z) (interp_closed0 _ _ _ E γ hcQ) h)).
Qed.

Lemma inner_cons_ok {cf : checker_flags} (Σ : global_env_ext) (Tt : context -> term -> term -> Type) (Γ : context)
  (v : valuation) (γ : nat -> ZFSet) (T P : term) (sT sP : sort) (F : nat) (d : def sort term)
  (hd : inner_okb Σ T F d = true)
  (na : aname) (sL sQ : sort) (L Q : term) (hty : d.(dtype) = tProd na sL sQ L Q)
  (na' : aname) (s1 s2 : sort) (A B : term) (ci : case_info) (p : predicate term) (bn bc : branch term)
  (hbd : d.(BasicAst.dbody) = tLambda na' s1 s2 A B (tCase ci p (tRel 0) [bn; bc]))
  (hob : forall ob, In ob (inner_obligations T P sT sP F d) ->
     on_obligation (Prop_local_conj Tt (PtyX Σ (genv_of Σ.(declarations)))) Γ ob)
  (hv : satisfies v Σ) (γ0 : nat -> ZFSet) (hΓ : sat_ctx (genv_of Σ.(declarations)) v γ0 Γ)
  (hcT : closedn 0 T) (hcP : closedn 0 P)
  (hF : forall a, a ∈ in_T Σ v γ T -> app (γ F) a ∈ interp (genv_of Σ.(declarations)) v γ P) :
  forall a l y, a ∈ in_T Σ v γ T -> all_in (fun b => b ∈ in_T Σ v γ T) l -> spine l ∈ in_L Σ v γ L ->
     y ∈ interp (genv_of Σ.(declarations)) v γ Q ->
     in_step Σ v γ F bc a (spine l) y ∈ interp (genv_of Σ.(declarations)) v γ Q.
Proof.
  intros a l y ha _ hl hy.
  exact (inner_cons_ok_at Σ Tt Γ v γ T P sT sP F d hd na sL sQ L Q hty na' s1 s2 A B ci p bn bc hbd hob hv γ0 hΓ hcT hcP
    a l y ha (hF a ha) hl hy).
Qed.


(** C4 (first piece): the typing premise [hpi] of [inner_fix_value], from the codomain being a set of the
    product's level. *)
Lemma inner_hpi (Σ : global_env) (v : valuation) (γ : nat -> ZFSet) (T : term) (F : nat) (d : def sort term)
  (hd : inner_okb Σ T F d = true)
  (na : aname) (sL sQ : sort) (L Q : term) (hty : d.(dtype) = tProd na sL sQ L Q)
  (na' : aname) (s1 s2 : sort) (A B : term) (ci : case_info) (p : predicate term) (bn bc : branch term)
  (hbd : d.(BasicAst.dbody) = tLambda na' s1 s2 A B (tCase ci p (tRel 0) [bn; bc]))
  (hQv : interp (genv_of Σ.(declarations)) v γ Q ∈ 𝕍 (lvl v (Sort.sort_of_product sL sQ))) :
  forall h, (forall x, x ∈ in_L Σ v γ L -> h x ∈ interp (genv_of Σ.(declarations)) v γ Q) ->
     lam (in_L Σ v γ L) h ∈ interp (genv_of Σ.(declarations)) v γ d.(dtype).
Proof.
  destruct (inner_okb_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hty hbd) as (hcL & hcQ & hsQ & _).
  intros h hh. rw hty. cbn [interp]. rw hsQ.
  apply InformativeProducts.lam_in_pi. intros a ha.
  exact (transpS (fun z => _ ∈ z) (interp_closed0 _ _ _ γ _ hcQ) (hh a ha)).
Qed.


(** A leaf call's value from the inner obligations: [leaf_value] with the premises of C3 and [inner_hpi]. *)
Lemma leaf_value_obl {cf : checker_flags} (Σ : global_env_ext) (m : env_model Σ) (Tt : context -> term -> term -> Type)
  (Γ : context) (v : valuation) (γ0 γ : nat -> ZFSet) (T P : term) (sT sP : sort) (F : nat) (d : def sort term)
  (hd : inner_okb Σ T F d = true)
  (na : aname) (sL sQ : sort) (L Q : term) (hty : d.(dtype) = tProd na sL sQ L Q)
  (na' : aname) (s1 s2 : sort) (A B : term) (ci : case_info) (p : predicate term) (bn bc : branch term)
  (hbd : d.(BasicAst.dbody) = tLambda na' s1 s2 A B (tCase ci p (tRel 0) [bn; bc]))
  (mdecl : mutual_inductive_body)
  (hl : lookup_env Σ ci.(ci_ind).(inductive_mind) = Some (InductiveDecl mdecl))
  (hu : #|p.(puinst)| = #|abstract_instance mdecl.(ind_universes)|)
  (hob : forall ob, In ob (inner_obligations T P sT sP F d) ->
     on_obligation (Prop_local_conj Tt (PtyX Σ (genv_of Σ.(declarations)))) Γ ob)
  (hv : satisfies v Σ) (hΓ : sat_ctx (genv_of Σ.(declarations)) v γ0 Γ)
  (hcT : closedn 0 T) (hcP : closedn 0 P)
  (hF : forall a, a ∈ in_T Σ v γ T -> app (γ F) a ∈ interp (genv_of Σ.(declarations)) v γ P)
  (hQv : interp (genv_of Σ.(declarations)) v γ Q ∈ 𝕍 (lvl v (Sort.sort_of_product sL sQ)))
  (j : nat) (hj : γ j ∈ in_L Σ v γ L)
  (na0 : aname) (sA sB : sort) (A0 B0 : term) (hsB : Sort.is_propositional sB = false) :
  interp (genv_of Σ.(declarations)) v γ (tApp na0 sA sB A0 B0 (tFix [d] 0) (tRel j))
  ≡ lval (genv_of Σ.(declarations)) v γ F (tFix [d] 0) j.
Proof.
  exact (leaf_value Σ m v γ T F d hd na sL sQ L Q hty na' s1 s2 A B ci p bn bc hbd mdecl hl hu
    (inner_hpi Σ v γ T F d hd na sL sQ L Q hty na' s1 s2 A B ci p bn bc hbd hQv)
    (inner_nil_ok Σ Tt Γ v γ T P sT sP F d hd na sL sQ L Q hty na' s1 s2 A B ci p bn bc hbd hob hv γ0 hΓ)
    (inner_cons_ok Σ Tt Γ v γ T P sT sP F d hd na sL sQ L Q hty na' s1 s2 A B ci p bn bc hbd hob hv γ0 hΓ hcT hcP hF)
    j hj na0 sA sB A0 B0 hsB).
Qed.


(** C4: the step function [H] reads the outer function [f] only through [Ysel]: the leaf value of the
    branch selected by the scrutinee [x], in that branch's environment. *)
Definition benv (g : genv) (v : valuation) (γ : nat -> ZFSet) (ci : case_info) (p : predicate term)
  (f x : ZFSet) (k : nat) (br : branch term) : nat -> ZFSet :=
  ctx_env #|br.(bcontext)|
    (g_branch g ci.(ci_ind) k p.(puinst) v (map (interp g v (scons x (ctx_env 1 [f] γ))) p.(pparams))
       (map (interp g v (scons x (ctx_env 1 [f] γ))) p.(pindices)) x)
    (scons x (ctx_env 1 [f] γ)).

Definition Ysel (g : genv) (v : valuation) (γ : nat -> ZFSet) (ci : case_info) (p : predicate term)
  (brs : list (branch term)) (f x : ZFSet) : ZFSet :=
  case_sel x (mapi (fun k br =>
    match leaves br.(bbody) with
    | (u, j) :: _ => lval g v (benv g v γ ci p f x k br) (S #|br.(bcontext)|) u j
    | [] => ∅
    end) brs).

Lemma Ysel_at g v γ ci p brs f x k br u j ls :
  (forall vals : list ZFSet, k < #|vals| -> case_sel x vals ≡ nth k vals ∅) -> nth_error brs k = Some br -> leaves br.(bbody) = (u, j) :: ls ->
  Ysel g v γ ci p brs f x ≡ lval g v (benv g v γ ci p f x k br) (S #|br.(bcontext)|) u j.
Proof.
  intros hx hk hlv. unfold Ysel.
  refine (trans (hx _ _) _).
  { first [rw length_mapi | rw mapi_length]. apply nth_error_Some. rw hk. discriminate. }
  rw (nth_mapi_at _ _ _ _ hk). cbv beta. rw hlv. reflexivity.
Qed.


(** The outer step at scrutinee [x] with the outer function [f] agrees with the outer obligation's term
    with [y := Ysel .. f x], once the selected branch's leaf has its [lval] value. *)
Lemma outer_step_agree g v (γ : nat -> ZFSet) Σ T ci p brs br k u j ls (f x : ZFSet) :
  NestedListGuard.pred_noccur 1 p = true ->
  nth_error brs k = Some br ->
  NestedListGuard.branch_okb Σ T (S #|bcontext br|) #|bcontext br| (bbody br) = true ->
  ctor_guard k x ->
  (forall vals : list ZFSet, k < #|vals| -> case_sel x vals ≡ nth k vals ∅) ->
  leaves br.(bbody) = (u, j) :: ls ->
  (forall l, In l (leaves br.(bbody)) -> l = (u, j)) ->
  (forall na sA (sB : sort) A B, Sort.is_propositional sB = false ->
     interp g v (benv g v γ ci p f x k br) (tApp na sA sB A B u (tRel j))
     ≡ lval g v (benv g v γ ci p f x k br) (S #|br.(bcontext)|) u j) ->
  interp g v (scons x (ctx_env 1 [f] γ)) (tCase ci p (tRel 0) brs)
  ≡ interp g v (scons x (ctx_env 1 [Ysel g v γ ci p brs f x] γ))
      (tCase ci p (tRel 0)
         (map (fun br0 => {| bcontext := bcontext br0;
                             bbody := NestedListGuard.repl_leaves (S #|bcontext br0|) (bbody br0) |}) brs)).
Proof.
  intros hpn hk hbo hg hsel hlv hall hleaf.
  refine (outer_case_agree g v Σ T ci p brs br k _ _ (Ysel g v γ ci p brs f x) hpn hk hbo hg _ (eqS_refl _) _).
  - intros [|[|i]] hi; [reflexivity|discriminate|reflexivity].
  - intros u' j' hin na sA sB A B hsB.
    have e := hall _ hin. injection e as -> ->.
    exact (trans (hleaf na sA sB A B hsB) (sym (Ysel_at g v γ ci p brs f x k br u j ls hsel hk hlv))).
Qed.

(** Run 303 (E1): the outer step [Hout], the outer obligation term at [y := Ysel]. *)
Definition obt (ci : case_info) (p : predicate term) (brs : list (branch term)) : term :=
  tCase ci p (tRel 0) (map (fun br0 => {| bcontext := bcontext br0;
    bbody := NestedListGuard.repl_leaves (S #|bcontext br0|) (bbody br0) |}) brs).

Definition Hout g v γ (d : def sort term) ci p brs (t : fnode) (r : fnode -> ZFSet) : ZFSet :=
  interp g v (scons (pfst t.2) (ctx_env 1 [Ysel g v γ ci p brs (curn g v 1 d.(dtype) γ (fun e => r (0, e)))
    (pfst t.2)] γ)) (obt ci p brs).

Lemma fstep_outer g v γ (d : def sort term) ci p brs e r :
  fstep g v γ [d] (fun _ => 1) (fun _ => tCase ci p (tRel 0) brs) (0, e) r
  = interp g v (scons (pfst e) (ctx_env 1 [curn g v 1 d.(dtype) γ (fun e => r (0, e))] γ))
      (tCase ci p (tRel 0) brs).
Proof. reflexivity. Qed.

Lemma Hout_agree_at g v (γ : nat -> ZFSet) Σ T (d : def sort term) ci p brs br k u j ls e r :
  NestedListGuard.pred_noccur 1 p = true ->
  nth_error brs k = Some br ->
  NestedListGuard.branch_okb Σ T (S #|bcontext br|) #|bcontext br| (bbody br) = true ->
  ctor_guard k (pfst e) ->
  (forall vals : list ZFSet, k < #|vals| -> case_sel (pfst e) vals ≡ nth k vals ∅) ->
  leaves br.(bbody) = (u, j) :: ls ->
  (forall l, In l (leaves br.(bbody)) -> l = (u, j)) ->
  (forall na sA (sB : sort) A B, Sort.is_propositional sB = false ->
     interp g v (benv g v γ ci p (curn g v 1 d.(dtype) γ (fun e => r (0, e))) (pfst e) k br)
       (tApp na sA sB A B u (tRel j))
     ≡ lval g v (benv g v γ ci p (curn g v 1 d.(dtype) γ (fun e => r (0, e))) (pfst e) k br)
         (S #|br.(bcontext)|) u j) ->
  Hout g v γ d ci p brs (0, e) r
  ≡ fstep g v γ [d] (fun _ => 1) (fun _ => tCase ci p (tRel 0) brs) (0, e) r.
Proof.
  intros hp hk hb hg hs hl hall hleaf. rw fstep_outer.
  exact (sym (outer_step_agree g v γ Σ T ci p brs br k u j ls _ _ hp hk hb hg hs hl hall hleaf)).
Qed.

(** The smallness of the inner codomain, from the sorting part of the base obligation. *)
Lemma inner_Q_small {cf : checker_flags} (Σ : global_env_ext) (Tt : context -> term -> term -> Type) (Γ : context)
  (v : valuation) (T P : term) (sT sP : sort) (F : nat) (d : def sort term)
  (hd : inner_okb Σ T F d = true)
  (na : aname) (sL sQ : sort) (L Q : term) (hty : d.(dtype) = tProd na sL sQ L Q)
  (na' : aname) (s1 s2 : sort) (A B : term) (ci : case_info) (p : predicate term) (bn bc : branch term)
  (hbd : d.(BasicAst.dbody) = tLambda na' s1 s2 A B (tCase ci p (tRel 0) [bn; bc]))
  (hob : forall ob, In ob (inner_obligations T P sT sP F d) ->
     on_obligation (Prop_local_conj Tt (PtyX Σ (genv_of Σ.(declarations)))) Γ ob)
  (hv : satisfies v Σ) (γ0 : nat -> ZFSet) (hΓ : sat_ctx (genv_of Σ.(declarations)) v γ0 Γ) (γ : nat -> ZFSet) :
  interp (genv_of Σ.(declarations)) v γ Q ∈ 𝕍 (lvl v (Sort.sort_of_product sL sQ)).
Proof.
  destruct (inner_okb_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hty hbd)
    as (hcL & hcQ & hsQ & _).
  assert (hin : In (mk_fix_obligation [] bn.(bbody) Q sQ) (inner_obligations T P sT sP F d)).
  { unfold inner_obligations. rw hty hbd. left. reflexivity. }
  destruct (hob _ hin) as [_ [_ [[_ hs] _]]].
  destruct (box2_fst hs) as [sorted]. have h := sorted v γ0 hv hΓ.
  cbn [ob_pi ob_pi_sort ob_ctx ob_type ob_sort it_mkProd_or_LetIn it_sort_of_prod] in h.
  rw interp_tSort in h.
  exact (transpS (fun z => z ∈ _) (interp_closed0 _ _ _ _ γ hcQ) (lvl_product_cod v sL sQ _ hsQ h)).
Qed.

(** A branch without leaves: the step does not read [f]. *)
Lemma Hout_agree_nil g v (γ : nat -> ZFSet) Σ T (d : def sort term) ci p brs br k e r :
  NestedListGuard.pred_noccur 1 p = true ->
  nth_error brs k = Some br ->
  NestedListGuard.branch_okb Σ T (S #|bcontext br|) #|bcontext br| (bbody br) = true ->
  ctor_guard k (pfst e) -> leaves br.(bbody) = [] ->
  Hout g v γ d ci p brs (0, e) r
  ≡ fstep g v γ [d] (fun _ => 1) (fun _ => tCase ci p (tRel 0) brs) (0, e) r.
Proof.
  intros hp hk hb hg hl. rw fstep_outer.
  refine (sym (outer_case_agree g v Σ T ci p brs br k _ _ _ hp hk hb hg _ (eqS_refl _) _)).
  - intros [|[|i]] hi; [reflexivity|discriminate|reflexivity].
  - intros u j hin. rw hl in hin. destruct hin.
Qed.

Lemma branch_okb_leaf Σ T F k t d' j :
  NestedListGuard.branch_okb Σ T F k t = true -> In (tFix [d'] 0, j) (leaves t) ->
  inner_okb Σ T F d' = true /\ j < k.
Proof.
  induction t using term_forall_list_ind; cbn; try tauto.
  2: { intros hb h. apply in_concat in h as [l [hl hx]].
       apply in_map_iff in hl as [x [<- hin]].
       destruct (All_In _ _ x hin X) as [ih]. exact (ih (proj1 (forallb_forall _ _) hb _ hin) hx). }
  leaves_tac.
  all: intros hb h.
  all: repeat match goal with H : (_ && _) = true |- _ => apply andb_prop in H; destruct H end.
  all: first [destruct h as [h|[]]; inversion h; subst; split; [assumption|apply Nat.ltb_lt; assumption]
             | solve [eauto] | apply in_app_or in h; destruct h; eauto].
Qed.

Lemma inner_okb_shape Σ T F d :
  inner_okb Σ T F d = true ->
  exists na sL sQ L Q na' s1 s2 A B ci p bn bc,
    d.(dtype) = tProd na sL sQ L Q /\
    d.(BasicAst.dbody) = tLambda na' s1 s2 A B (tCase ci p (tRel 0) [bn; bc]).
Proof.
  unfold inner_okb. intros h. move/andP: h => [_ h].
  destruct (dtype d) eqn:e1; try discriminate h.
  destruct (BasicAst.dbody d) eqn:e2; try discriminate h.
  repeat match type of h with context [match ?t with _ => _ end] =>
    is_var t; destruct t; try discriminate h end.
  do 14 eexists; split; reflexivity.
Qed.

Lemma benv_slot g v γ ci p f x k br : benv g v γ ci p f x k br (S #|br.(bcontext)|) = f.
Proof. unfold benv. rw -(Nat.add_1_r #|br.(bcontext)|) ctx_env_after. reflexivity. Qed.

(** A branch with leaves: the leaf calls agree with the selected leaf value. *)
Lemma Hout_agree_cons {cf : checker_flags} (Σ : global_env_ext) (m : env_model Σ)
  (Tt : context -> term -> term -> Type) (Γ : context) (v : valuation) (γ0 γ : nat -> ZFSet)
  (d : def sort term) (T P : term) (sT sP : sort) ci p brs br k d' j ls e r
  (hp : NestedListGuard.pred_noccur 1 p = true) (hk : nth_error brs k = Some br)
  (hb : NestedListGuard.branch_okb Σ T (S #|bcontext br|) #|bcontext br| (bbody br) = true)
  (hg : ctor_guard k (pfst e))
  (hs : forall vals : list ZFSet, k < #|vals| -> case_sel (pfst e) vals ≡ nth k vals ∅)
  (hl : leaves br.(bbody) = (tFix [d'] 0, j) :: ls)
  (hall : forall l, In l (leaves br.(bbody)) -> l = (tFix [d'] 0, j))
  (hob : forall ob, In ob (inner_obligations T P sT sP (S #|bcontext br|) d') ->
     on_obligation (Prop_local_conj Tt (PtyX Σ (genv_of Σ.(declarations)))) Γ ob)
  (hv : satisfies v Σ) (hΓ : sat_ctx (genv_of Σ.(declarations)) v γ0 Γ)
  (hcT : closedn 0 T) (hcP : closedn 0 P)
  (hlu : forall ci' p' (bn bc : branch term) na' s1 s2 A B,
     d'.(BasicAst.dbody) = tLambda na' s1 s2 A B (tCase ci' p' (tRel 0) [bn; bc]) ->
     exists mdecl, lookup_env Σ ci'.(ci_ind).(inductive_mind) = Some (InductiveDecl mdecl) /\
       #|p'.(puinst)| = #|abstract_instance mdecl.(ind_universes)|)
  (hF : forall a, a ∈ interp (genv_of Σ.(declarations)) v γ T ->
     app (curn (genv_of Σ.(declarations)) v 1 d.(dtype) γ (fun e => r (0, e))) a
     ∈ interp (genv_of Σ.(declarations)) v γ P)
  (hj : forall na sL sQ L Q, d'.(dtype) = tProd na sL sQ L Q ->
     benv (genv_of Σ.(declarations)) v γ ci p
       (curn (genv_of Σ.(declarations)) v 1 d.(dtype) γ (fun e => r (0, e))) (pfst e) k br j
     ∈ interp (genv_of Σ.(declarations)) v γ L) :
  Hout (genv_of Σ.(declarations)) v γ d ci p brs (0, e) r
  ≡ fstep (genv_of Σ.(declarations)) v γ [d] (fun _ => 1) (fun _ => tCase ci p (tRel 0) brs) (0, e) r.
Proof.
  have hin : In (tFix [d'] 0, j) (leaves br.(bbody)) by rw hl; left; reflexivity.
  destruct (branch_okb_leaf _ _ _ _ _ _ _ hb hin) as [hd _].
  destruct (inner_okb_shape _ _ _ _ hd) as (na & sL & sQ & L & Q & na' & s1 & s2 & A & B & ci' & p' & bn & bc & hty & hbd).
  destruct (hlu _ _ _ _ _ _ _ _ _ hbd) as (mdecl & hlk & hu).
  destruct (inner_okb_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hty hbd) as (hcL & hcQ & _).
  refine (Hout_agree_at _ v γ Σ T d ci p brs br k _ j ls e r hp hk hb hg hs hl hall _).
  intros na0 sA sB A0 B0 hsB.
  refine (leaf_value_obl Σ m Tt Γ v γ0 _ T P sT sP _ d' hd na sL sQ L Q hty na' s1 s2 A B ci' p' bn bc hbd
    mdecl hlk hu hob hv hΓ hcT hcP _ (inner_Q_small Σ Tt Γ v T P sT sP _ d' hd na sL sQ L Q hty na' s1 s2 A B ci' p' bn bc hbd hob hv γ0 hΓ _)
    j _ na0 sA sB A0 B0 hsB).
  - intros a ha. rw benv_slot.
    have ha' := transpS (fun z => a ∈ z) (interp_closed0 _ _ _ _ γ hcT) ha.
    exact (transpS (fun z => _ ∈ z) (sym (interp_closed0 _ _ _ _ γ hcP)) (hF a ha')).
  - exact (transpS (fun z => _ ∈ z) (interp_closed0 _ _ _ γ _ hcL) (hj _ _ _ _ _ hty)).
Qed.

(** Run 303 (E2): a leaf value is typed and determined by the values of [f] on the spine of its field. *)
Lemma lval_local {cf : checker_flags} (Σ : global_env_ext) (m : env_model Σ) (Tt : context -> term -> term -> Type)
  (Γ : context) (v : valuation) (γ0 E E' : nat -> ZFSet) (T P : term) (sT sP : sort) (F : nat) (d : def sort term)
  (hd : inner_okb Σ T F d = true)
  (na : aname) (sL sQ : sort) (L Q : term) (hty : d.(dtype) = tProd na sL sQ L Q)
  (na' : aname) (s1 s2 : sort) (A B : term) (ci : case_info) (p : predicate term) (bn bc : branch term)
  (hbd : d.(BasicAst.dbody) = tLambda na' s1 s2 A B (tCase ci p (tRel 0) [bn; bc]))
  (mdecl : mutual_inductive_body)
  (hl : lookup_env Σ ci.(ci_ind).(inductive_mind) = Some (InductiveDecl mdecl))
  (hu : #|p.(puinst)| = #|abstract_instance mdecl.(ind_universes)|)
  (hob : forall ob, In ob (inner_obligations T P sT sP F d) ->
     on_obligation (Prop_local_conj Tt (PtyX Σ (genv_of Σ.(declarations)))) Γ ob)
  (hv : satisfies v Σ) (hΓ : sat_ctx (genv_of Σ.(declarations)) v γ0 Γ)
  (hcT : closedn 0 T) (hcP : closedn 0 P) (j : nat) (l : list ZFSet)
  (hj : E j ≡ spine l) (hj' : E' j ≡ spine l) (hlL : spine l ∈ in_L Σ v E L)
  (hall : all_in (fun a => a ∈ in_T Σ v E T ∧ (app (E F) a ∈ interp (genv_of Σ.(declarations)) v E P ∧
                                                app (E F) a ≡ app (E' F) a)) l) :
  lval (genv_of Σ.(declarations)) v E F (tFix [d] 0) j ∈ interp (genv_of Σ.(declarations)) v E Q ∧
  lval (genv_of Σ.(declarations)) v E F (tFix [d] 0) j ≡ lval (genv_of Σ.(declarations)) v E' F (tFix [d] 0) j.
Proof.
  destruct (inner_okb_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hty hbd)
    as (hcL & hcQ & hsQ & hs2 & hps & hA & hLe & hsh & hbn0 & hcbn & _).
  assert (key : forall l, spine l ∈ in_L Σ v E L ->
    all_in (fun a => a ∈ in_T Σ v E T ∧ (app (E F) a ∈ interp (genv_of Σ.(declarations)) v E P ∧
                                         app (E F) a ≡ app (E' F) a)) l ->
    lrun (in_base Σ v E bn) (in_step Σ v E F bc) l ∈ interp (genv_of Σ.(declarations)) v E Q ∧
    lrun (in_base Σ v E bn) (in_step Σ v E F bc) l ≡ lrun (in_base Σ v E' bn) (in_step Σ v E' F bc) l).
  { induction l0 as [|a l0 IH]; intros hL hA0; cbn [lrun].
    - split.
      + exact (inner_nil_ok Σ Tt Γ v E T P sT sP F d hd na sL sQ L Q hty na' s1 s2 A B ci p bn bc hbd hob hv γ0 hΓ).
      + exact (interp_closed0 _ _ _ E E' hcbn).
    - destruct hA0 as [[ha [hFa heq]] hA0].
      assert (hL' : spine l0 ∈ in_L Σ v E L).
      { unfold in_L in hL |- *. rw hLe in hL |- *.
        exact (list_model_tail Σ m ci.(ci_ind) mdecl p.(puinst) v _ a (spine l0) hsh hl hu hL). }
      destruct (IH hL' hA0) as [hy hyy].
      split.
      + exact (inner_cons_ok_at Σ Tt Γ v E T P sT sP F d hd na sL sQ L Q hty na' s1 s2 A B ci p bn bc hbd hob hv γ0 hΓ
          hcT hcP a l0 _ ha hFa hL' hy).
      + unfold in_step.
        refine (trans (cons_term_local _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hty hbd _ E E') _).
        exact (fequal2 (fun y z => interp (genv_of Σ.(declarations)) v (ctx_env 4 [spine l0; a; y; z] E')
                 (rename (cons_ren F) (cons_body F bc.(bbody)))) hyy heq). }
  unfold lval. rw hbd. cbv beta iota.
  destruct (key l hlL hall) as [k1 k2].
  have e1 := trans (fequal (lfold (in_base Σ v E bn) (in_step Σ v E F bc)) hj) (lfold_spine _ _ l).
  have e2 := trans (fequal (lfold (in_base Σ v E' bn) (in_step Σ v E' F bc)) hj') (lfold_spine _ _ l).
  split.
  - exact (transpS (fun z => z ∈ _) (sym e1) k1).
  - exact (trans e1 (trans k2 (sym e2))).
Qed.


(** ** Node inversion (run 304, group F1)

    A value of a plain block inductive is a constructor value with the
    right number of fields ([node_inv]); its branch values are the
    reversed fields ([node_branch]); its tag is the constructor index
    ([ctor_val_guard]). *)
Lemma enc_inj_all l l' : enc l ≡ enc l' -> l ≡ l'.
Proof.
  induction l as [|a l IH] in l' |- *; destruct l' as [|a' l']; cbn; intros e.
  - reflexivity.
  - destruct (pair_not_empty _ _ (sym e)).
  - destruct (pair_not_empty _ _ e).
  - destruct (pair_inj _ _ _ _ e) as [e1 e2]. exact (fequal2 (@cons ZFSet) e1 (IH _ e2)).
Qed.

Lemma ctor_val_inj_all idecl k k' bs bs' :
  Sort.is_propositional idecl.(ind_sort) = false ->
  ctor_val idecl k bs ≡ ctor_val idecl k' bs' -> k = k' /\ Box (bs ≡ bs').
Proof.
  intros hp e. split; [exact (ctor_val_tag idecl k k' bs bs' hp e)|]. constructor.
  unfold ctor_val in e. rw hp in e. exact (enc_inj_all _ _ (sndS (pair_inj _ _ _ _ e))).
Qed.

Lemma node_inv {cf : checker_flags} Σ pre rest kn mdecl
    (hg0 : genv_ok (block_base (genv_of rest) kn mdecl))
    (hnpars : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params))
    (hpar : forall R R' w, tagree (gV (block_base (genv_of rest) kn mdecl) kn mdecl R) w
              (gV (block_base (genv_of rest) kn mdecl) kn mdecl R') w (ptel mdecl))
    (G : valuation -> Prop) (hGc : gclosed G) (hmG : ctor_mono_on (block_base (genv_of rest) kn mdecl) kn mdecl G)
    ind idecl u v args x :
  Σ.(declarations) = pre ++ (kn, InductiveDecl mdecl) :: rest ->
  ~ In kn (map fst pre) ->
  ind.(inductive_mind) = kn -> block_noocc kn mdecl = false ->
  nth_error mdecl.(ind_bodies) ind.(inductive_ind) = Some idecl ->
  G (PCUICUnivSubstitutionConv.subst_instance_valuation u v) ->
  x ∈ (genv_of Σ.(declarations)).(g_ind) ind u v args ->
  exS nat (fun k => exS (list ZFSet) (fun bs => x ≡ ctor_val idecl k bs ∧
    match nth_error idecl.(ind_ctors) k with
    | Some cdecl => #|bs| ≡ context_assumptions cdecl.(cstr_args) | None => FalseS end)).
Proof.
  intros hd hpre hkn hb hi hG hx.
  rw (genv_of_ind_block Σ pre rest kn mdecl ind u v args hd hpre hkn hb) in hx.
  set w := PCUICUnivSubstitutionConv.subst_instance_valuation u v in hx hG |- *.
  set g0 := block_base (genv_of rest) kn mdecl in hx hg0 hpar hmG |- *.
  pose (P' := fun j (a : list ZFSet) y => j ≡ ind.(inductive_ind) ->
    exS nat (fun k => exS (list ZFSet) (fun bs => y ≡ ctor_val idecl k bs ∧
    match nth_error idecl.(ind_ctors) k with
    | Some cdecl => #|bs| ≡ context_assumptions cdecl.(cstr_args) | None => FalseS end))).
  have hx' := fstS (ZFincomp _ _ _) hx.
  refine (block_lfp_ind_on g0 kn mdecl hg0 hnpars hpar G hGc hmG w P' hG _ _ _ _ (sndS hx') (eqS_refl _)).
  clear x hx hx'. intros j a x hΨ ej.
  have hΨ' := transpS (fun j => blockΨ g0 kn mdecl _ w j a x) ej hΨ.
  clear hΨ. unfold blockΨ in hΨ'. rw hi in hΨ'. destruct hΨ' as [_ [_ [hsem _]]].
  unfold ind_sem_v in hsem. destruct (sndS (fstS (ZFincomp _ _ _) hsem)) as [k [bs [hxv hf]]].
  exists k, bs. refine (mkAndS hxv _). unfold ctor_fits in hf.
  destruct (nth_error idecl.(ind_ctors) k); [exact (fstS hf)|exact hf].
Qed.

Lemma genv_of_branch_app pre rest i k u v pv iv cv :
  ~ In i.(inductive_mind) (map fst pre) ->
  (genv_of (pre ++ rest)).(g_branch) i k u v pv iv cv = (genv_of rest).(g_branch) i k u v pv iv cv.
Proof.
  induction pre as [|[kn []] pre IH]; intros hn; [reflexivity| |].
  - change (((kn, ConstantDecl c) :: pre) ++ rest) with ((kn, ConstantDecl c) :: (pre ++ rest)).
    cbn [genv_of g_branch]. apply IH. intros h; apply hn; now right.
  - change (((kn, InductiveDecl m) :: pre) ++ rest) with ((kn, InductiveDecl m) :: (pre ++ rest)).
    cbn [genv_of g_branch]. unfold branch_of. destruct (eqb_spec i.(inductive_mind) kn) as [e|ne].
    + exfalso; apply hn; left; now symmetry.
    + apply IH. intros h; apply hn; now right.
Qed.

Lemma node_branch Σ pre rest kn mdecl ind idecl k cdecl u v pv iv x bs i :
  Σ.(declarations) = pre ++ (kn, InductiveDecl mdecl) :: rest ->
  ~ In kn (map fst pre) -> ind.(inductive_mind) = kn ->
  nth_error mdecl.(ind_bodies) ind.(inductive_ind) = Some idecl ->
  Sort.is_propositional idecl.(ind_sort) = false ->
  nth_error idecl.(ind_ctors) k = Some cdecl -> no_letsb cdecl.(cstr_args) = true ->
  x ≡ ctor_val idecl k bs -> #|bs| ≡ context_assumptions cdecl.(cstr_args) ->
  nth i ((genv_of Σ.(declarations)).(g_branch) ind k u v pv iv x) ∅ ≡ nth i (List.rev bs) ∅.
Proof.
  intros hd hpre hkn hi hp hk hnl hx hl.
  rw hd genv_of_branch_app; [rw hkn; exact hpre|].
  cbn [genv_of g_branch]. unfold branch_of. rw hkn eqb_refl hi.
  have ha : forallb io_ass cdecl.(cstr_args) = true by exact hnl.
  rw (ctx_ass_len _ ha) in hl.
  destruct (Nat.eq_dec #|bs| #|cdecl.(cstr_args)|) as [e|ne].
  2:{ have h : (if Nat.eqb #|bs| #|cdecl.(cstr_args)| then TrueS else FalseS) :=
        transpS (fun z => if Nat.eqb #|bs| z then TrueS else FalseS) hl ltac:(cbv beta; rw Nat.eqb_refl; constructor).
      apply Nat.eqb_neq in ne. rw ne in h. destruct h. }
  refine (transpS (fun z => nth i (branch_sem _ mdecl idecl k u v pv iv z) ∅ ≡ _) (sym hx) _).
  unfold ctor_val. rw hp. exact (branch_sem_ass _ mdecl idecl k cdecl u v pv iv bs i hp hk ha e).
Qed.

Lemma ctor_val_guard idecl k bs x :
  Sort.is_propositional idecl.(ind_sort) = false -> x ≡ ctor_val idecl k bs -> ctor_guard k x.
Proof.
  intros hp hx. left. exists (enc bs). unfold ctor_val in hx. rw hp in hx. exact hx.
Qed.


(** * Local soundness of the outer step (run 304, group F2) *)

Local Notation "⟨ a ; b ⟩" := (L.setMkPair a b) (at level 0).

Lemma app_curn1 g v γ na sT sP T P F a :
  Sort.is_propositional sP = false -> a ∈ interp g v γ T ->
  app (curn g v 1 (tProd na sT sP T P) γ F) a ≡ F ⟨ a ; ∅ ⟩.
Proof. intros hs ha. cbn [curn]. rw hs. exact (app_lam _ _ _ ha). Qed.

Lemma Ysel_nil g v γ ci p brs f x k br :
  (forall vals : list ZFSet, k < #|vals| -> case_sel x vals ≡ nth k vals ∅) -> nth_error brs k = Some br ->
  leaves br.(bbody) = [] -> Ysel g v γ ci p brs f x ≡ ∅.
Proof.
  intros hx hk hlv. unfold Ysel.
  refine (trans (hx _ _) _).
  { first [rw length_mapi | rw mapi_length]. apply nth_error_Some. rw hk. discriminate. }
  rw (nth_mapi_at _ _ _ _ hk). cbv beta. rw hlv. reflexivity.
Qed.

Lemma outer_obl_at {cf : checker_flags} (Σ : global_env_ext) (Tt : context -> term -> term -> Type) (Γ : context)
  (v : valuation) (γ : nat -> ZFSet) (d : def sort term) na sT sP T P na' s1 s2 A B ci p brs sQ Q
  (hd : outer_okb Σ d = true) (hty : d.(dtype) = tProd na sT sP T P)
  (hbd : d.(BasicAst.dbody) = tLambda na' s1 s2 A B (tCase ci p (tRel 0) brs))
  (hcod : brs_codom brs = Some (sQ, Q)) (hcQ : closedn 0 Q)
  (hobs : forall ob, In ob (nested_obligations [d]) ->
     on_obligation (Prop_local_conj Tt (PtyX Σ (genv_of Σ.(declarations)))) Γ ob)
  (hv : satisfies v Σ) (hΓ : sat_ctx (genv_of Σ.(declarations)) v γ Γ) x y
  (hx : x ∈ interp (genv_of Σ.(declarations)) v γ T) (hy : y ∈ interp (genv_of Σ.(declarations)) v γ Q) :
  interp (genv_of Σ.(declarations)) v (scons x (ctx_env 1 [y] γ)) (obt ci p brs)
  ∈ interp (genv_of Σ.(declarations)) v γ P.
Proof.
  destruct (outer_okb_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hty hbd)
    as (_ & hcT & hcP & _ & hsP & _).
  assert (hin : In (mk_fix_obligation [ob_bind sT T; ob_bind sQ Q] (obt ci p brs) P sP)
                   (nested_obligations [d])).
  { apply (nested_obligations_outer d na sT sP T P na' s1 s2 A B ci p brs hty hbd).
    unfold outer_obligation. rw hcod. left. reflexivity. }
  pose (E := scons x (ctx_env 1 [y] γ)).
  assert (hs : sat_ass (genv_of Σ.(declarations)) v E [ob_bind sT T; ob_bind sQ Q]).
  { cbn [sat_ass ob_bind vass decl_body decl_type].
    split; [split; [constructor|]|].
    - exact (transpS (fun z => _ ∈ z) (interp_closed0 _ _ _ γ _ hcQ) hy).
    - exact (transpS (fun z => _ ∈ z) (interp_closed0 _ _ _ γ _ hcT) hx). }
  have h := obligation_at Σ (genv_of Σ.(declarations)) Γ Tt _ (hobs _ hin) v γ hv hΓ
    [x; y] eq_refl E (fun i => match i with 0 => eqS_refl _ | 1 => eqS_refl _ | S (S i) => eqS_refl _ end) hs.
  cbn [ob_sort ob_term ob_type] in h. rw hsP in h.
  exact (transpS (fun z => _ ∈ z) (interp_closed0 _ _ _ E γ hcP) h).
Qed.

Lemma Hout_leafless {cf : checker_flags} (Σ : global_env_ext) (Tt : context -> term -> term -> Type) (Γ : context)
  (v : valuation) (γ : nat -> ZFSet) (d : def sort term) na sT sP T P na' s1 s2 A B ci p brs sQ Q br k e r s y0
  (hd : outer_okb Σ d = true) (hty : d.(dtype) = tProd na sT sP T P)
  (hbd : d.(BasicAst.dbody) = tLambda na' s1 s2 A B (tCase ci p (tRel 0) brs))
  (hcod : brs_codom brs = Some (sQ, Q)) (hcQ : closedn 0 Q)
  (hobs : forall ob, In ob (nested_obligations [d]) ->
     on_obligation (Prop_local_conj Tt (PtyX Σ (genv_of Σ.(declarations)))) Γ ob)
  (hv : satisfies v Σ) (hΓ : sat_ctx (genv_of Σ.(declarations)) v γ Γ)
  (hk : nth_error brs k = Some br) (hg : ctor_guard k (pfst e))
  (hx : pfst e ∈ interp (genv_of Σ.(declarations)) v γ T)
  (hl : leaves br.(bbody) = []) (hy0 : y0 ∈ interp (genv_of Σ.(declarations)) v γ Q) :
  Hout (genv_of Σ.(declarations)) v γ d ci p brs (0, e) r ∈ interp (genv_of Σ.(declarations)) v γ P ∧
  Hout (genv_of Σ.(declarations)) v γ d ci p brs (0, e) r ≡ Hout (genv_of Σ.(declarations)) v γ d ci p brs (0, e) s.
Proof.
  destruct (outer_okb_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hty hbd)
    as (_ & hcT & hcP & _ & hsP & _ & hp & _ & hbr & _).
  set g := genv_of Σ.(declarations).
  have hs := fun vals => case_sel_at2 (pfst e) k vals hg.
  pose (H0 := fun y => interp g v (scons (pfst e) (ctx_env 1 [y] γ)) (obt ci p brs)).
  have hr : Hout g v γ d ci p brs (0, e) r ≡ H0 ∅ := fequal H0 (Ysel_nil g v γ ci p brs _ _ k br hs hk hl).
  have hs' : Hout g v γ d ci p brs (0, e) s ≡ H0 ∅ := fequal H0 (Ysel_nil g v γ ci p brs _ _ k br hs hk hl).
  refine (mkAndS _ (trans hr (sym hs'))).
  have hb := hbr br (nth_error_In _ _ hk).
  have agree := fun y => outer_case_agree g v Σ T ci p brs br k (scons (pfst e) (ctx_env 1 [∅] γ))
    (scons (pfst e) (ctx_env 1 [y] γ)) y hp hk hb hg
    (fun i => match i with 0 => fun _ => eqS_refl _ | 1 => fun h => ltac:(discriminate h) | S (S i) => fun _ => eqS_refl _ end)
    (eqS_refl _) (fun u j hin => ltac:(rw hl in hin; destruct hin)).
  have e0 : H0 ∅ ≡ H0 y0 := trans (sym (agree ∅)) (agree y0).
  exact (transpS (fun z => z ∈ _) (sym (trans hr e0))
    (outer_obl_at Σ Tt Γ v γ d na sT sP T P na' s1 s2 A B ci p brs sQ Q hd hty hbd hcod hcQ hobs hv hΓ _ _ hx hy0)).
Qed.

Lemma Hout_leaf {cf : checker_flags} (Σ : global_env_ext) (m : env_model Σ) (Tt : context -> term -> term -> Type) (Γ : context)
  (v : valuation) (γ : nat -> ZFSet) (d : def sort term) na sT sP T P na' s1 s2 A B ci p brs sQ Q br k d' j ls e r s
  (hd : outer_okb Σ d = true) (hty : d.(dtype) = tProd na sT sP T P)
  (hbd : d.(BasicAst.dbody) = tLambda na' s1 s2 A B (tCase ci p (tRel 0) brs))
  (hcod : brs_codom brs = Some (sQ, Q))
  (hobs : forall ob, In ob (nested_obligations [d]) ->
     on_obligation (Prop_local_conj Tt (PtyX Σ (genv_of Σ.(declarations)))) Γ ob)
  (hv : satisfies v Σ) (hΓ : sat_ctx (genv_of Σ.(declarations)) v γ Γ)
  (hk : nth_error brs k = Some br) (hg : ctor_guard k (pfst e))
  (hx : pfst e ∈ interp (genv_of Σ.(declarations)) v γ T)
  (hl : leaves br.(bbody) = (tFix [d'] 0, j) :: ls)
  (hlu : forall ci' p' (bn bc : branch term) na' s1 s2 A B,
     d'.(BasicAst.dbody) = tLambda na' s1 s2 A B (tCase ci' p' (tRel 0) [bn; bc]) ->
     exists mdecl, lookup_env Σ ci'.(ci_ind).(inductive_mind) = Some (InductiveDecl mdecl) /\
       #|p'.(puinst)| = #|abstract_instance mdecl.(ind_universes)|)
  (hsp : exS (list ZFSet) (fun l =>
     (forall f, benv (genv_of Σ.(declarations)) v γ ci p f (pfst e) k br j ≡ spine l) ∧
     (forall na sL sQ L Q, d'.(dtype) = tProd na sL sQ L Q -> spine l ∈ interp (genv_of Σ.(declarations)) v γ L) ∧
     all_in (fun a => a ∈ interp (genv_of Σ.(declarations)) v γ T ∧
       (r (0, ⟨ a ; ∅ ⟩) ∈ interp (genv_of Σ.(declarations)) v γ P ∧ r (0, ⟨ a ; ∅ ⟩) ≡ s (0, ⟨ a ; ∅ ⟩))) l)) :
  Hout (genv_of Σ.(declarations)) v γ d ci p brs (0, e) r ∈ interp (genv_of Σ.(declarations)) v γ P ∧
  Hout (genv_of Σ.(declarations)) v γ d ci p brs (0, e) r ≡ Hout (genv_of Σ.(declarations)) v γ d ci p brs (0, e) s.
Proof.
  destruct (outer_okb_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hty hbd)
    as (_ & hcT & hcP & _ & hsP & _ & hp & _ & hbr & sQ0 & Q0 & hcod0 & hlo).
  rw hcod in hcod0. injection hcod0 as <- <-.
  set g := genv_of Σ.(declarations).
  have hs := fun vals => case_sel_at2 (pfst e) k vals hg.
  have hb := hbr br (nth_error_In _ _ hk).
  have hin : In (tFix [d'] 0, j) (leaves br.(bbody)) by rw hl; left; reflexivity.
  destruct (branch_okb_leaf _ _ _ _ _ _ _ hb hin) as [hd' _].
  destruct (inner_okb_shape _ _ _ _ hd') as (na1 & sL & sQ1 & L & Q1 & na2 & s3 & s4 & A' & B' & ci' & p' & bn & bc & hty' & hbd').
  destruct (leaves_okb_inv _ _ _ _ _ _ _ _ _ (brs_leaves_okb_nth _ _ _ _ _ _ _ _ hlo hk) hl)
    as (_ & (sQ' & hfc & _) & _).
  cbn [fix_codom] in hfc. rw hty' in hfc. injection hfc as _ ->.
  destruct (hlu _ _ _ _ _ _ _ _ _ hbd') as (mdecl & hlk & hu).
  destruct (inner_okb_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd' hty' hbd') as (hcL & hcQ & _).
  have hob : forall ob, In ob (inner_obligations T P sT sP (S #|bcontext br|) d') ->
     on_obligation (Prop_local_conj Tt (PtyX Σ g)) Γ ob :=
    fun ob h => hobs ob (nested_obligations_inner d na sT sP T P na' s1 s2 A B ci p brs br d' j hty hbd
                           (nth_error_In _ _ hk) hin ob h).
  destruct hsp as [l [hj [hL hall]]].
  pose (H0 := fun y => interp g v (scons (pfst e) (ctx_env 1 [y] γ)) (obt ci p brs)).
  pose (fr := curn g v 1 d.(dtype) γ (fun e => r (0, e))).
  pose (fs := curn g v 1 d.(dtype) γ (fun e => s (0, e))).
  have hY := fun f => Ysel_at g v γ ci p brs f (pfst e) k br (tFix [d'] 0) j ls hs hk hl.
  assert (hall' : all_in (fun a => a ∈ in_T Σ v (benv g v γ ci p fr (pfst e) k br) T ∧
     (app (benv g v γ ci p fr (pfst e) k br (S #|bcontext br|)) a
        ∈ interp g v (benv g v γ ci p fr (pfst e) k br) P ∧
      app (benv g v γ ci p fr (pfst e) k br (S #|bcontext br|)) a
        ≡ app (benv g v γ ci p fs (pfst e) k br (S #|bcontext br|)) a)) l).
  { refine (all_in_impl _ _ l _ hall). intros a [ha [hra hrs]]. rw !benv_slot.
    assert (ear : app fr a ≡ r (0, ⟨ a ; ∅ ⟩)) by (unfold fr; rw hty; exact (app_curn1 _ _ _ _ _ _ _ _ _ _ hsP ha)).
    assert (eas : app fs a ≡ s (0, ⟨ a ; ∅ ⟩)) by (unfold fs; rw hty; exact (app_curn1 _ _ _ _ _ _ _ _ _ _ hsP ha)).
    refine (mkAndS _ (mkAndS _ (trans ear (trans hrs (sym eas))))).
    - unfold in_T. exact (transpS (fun z => a ∈ z) (interp_closed0 _ _ _ γ _ hcT) ha).
    - exact (transpS (fun z => z ∈ _) (sym ear) (transpS (fun z => _ ∈ z) (interp_closed0 _ _ _ γ _ hcP) hra)). }
  assert (hlL : spine l ∈ in_L Σ v (benv g v γ ci p fr (pfst e) k br) L).
  { unfold in_L. exact (transpS (fun z => _ ∈ z) (interp_closed0 _ _ _ γ _ hcL) (hL _ _ _ _ _ hty')). }
  destruct (lval_local Σ m Tt Γ v γ (benv g v γ ci p fr (pfst e) k br) (benv g v γ ci p fs (pfst e) k br)
    T P sT sP (S #|bcontext br|) d' hd' na1 sL sQ1 L Q hty' na2 s3 s4 A' B' ci' p' bn bc hbd' mdecl hlk hu hob hv hΓ
    hcT hcP j l (hj fr) (hj fs) hlL hall') as [hty0 heq].
  have er : Hout g v γ d ci p brs (0, e) r ≡ H0 (lval g v (benv g v γ ci p fr (pfst e) k br) (S #|bcontext br|) (tFix [d'] 0) j) :=
    fequal H0 (hY fr).
  have es : Hout g v γ d ci p brs (0, e) s ≡ H0 (lval g v (benv g v γ ci p fs (pfst e) k br) (S #|bcontext br|) (tFix [d'] 0) j) :=
    fequal H0 (hY fs).
  refine (mkAndS _ (trans er (trans (fequal H0 heq) (sym es)))).
  exact (transpS (fun z => z ∈ _) (sym er)
    (outer_obl_at Σ Tt Γ v γ d na sT sP T P na' s1 s2 A B ci p brs sQ Q hd hty hbd hcod hcQ hobs hv hΓ _ _ hx
      (transpS (fun z => _ ∈ z) (interp_closed0 _ _ _ _ γ hcQ) hty0))).
Qed.

Lemma brs_codom_leaf brs sQ Q :
  brs_codom brs = Some (sQ, Q) ->
  exists br d' j na sL L, In br brs /\ In (tFix [d'] 0, j) (leaves br.(bbody)) /\ d'.(dtype) = tProd na sL sQ L Q.
Proof.
  unfold brs_codom. destruct (concat _) as [|[u j] rest] eqn:hc; [discriminate|].
  intros hcod.
  have hin : In (u, j) (concat (map (fun br => leaves br.(bbody)) brs)) by rw hc; left; reflexivity.
  apply in_concat in hin. destruct hin as (l & hl & hul).
  apply in_map_iff in hl. destruct hl as (br & <- & hbr).
  destruct (leaves_fix _ _ _ hul) as [d' ->].
  cbn [fix_codom] in hcod. destruct (dtype d') eqn:ht; try discriminate.
  injection hcod as -> ->.
  exists br, d', j. do 3 eexists. split; [exact hbr|split; [exact hul|exact ht]].
Qed.

Lemma outer_y0 {cf : checker_flags} (Σ : global_env_ext) (Tt : context -> term -> term -> Type) (Γ : context)
  (v : valuation) (γ : nat -> ZFSet) (d : def sort term) na sT sP T P na' s1 s2 A B ci p brs sQ Q
  (hd : outer_okb Σ d = true) (hty : d.(dtype) = tProd na sT sP T P)
  (hbd : d.(BasicAst.dbody) = tLambda na' s1 s2 A B (tCase ci p (tRel 0) brs))
  (hcod : brs_codom brs = Some (sQ, Q))
  (hobs : forall ob, In ob (nested_obligations [d]) ->
     on_obligation (Prop_local_conj Tt (PtyX Σ (genv_of Σ.(declarations)))) Γ ob)
  (hv : satisfies v Σ) (γ0 : nat -> ZFSet) (hΓ : sat_ctx (genv_of Σ.(declarations)) v γ0 Γ) :
  exS ZFSet (fun y0 => y0 ∈ interp (genv_of Σ.(declarations)) v γ Q).
Proof.
  destruct (outer_okb_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hty hbd)
    as (_ & _ & _ & _ & _ & _ & _ & _ & hbr & _).
  destruct (brs_codom_leaf _ _ _ hcod) as (br & d' & j & na1 & sL & L & hbr0 & hin & hty').
  destruct (branch_okb_leaf _ _ _ _ _ _ _ (hbr br hbr0) hin) as [hd' _].
  destruct (inner_okb_shape _ _ _ _ hd') as (na2 & sL2 & sQ2 & L2 & Q2 & na3 & s3 & s4 & A' & B' & ci' & p' & bn & bc & hty2 & hbd').
  rw hty' in hty2. injection hty2 as <- <- <- <- <-.
  exists (in_base Σ v γ bn).
  exact (inner_nil_ok Σ Tt Γ v γ T P sT sP _ d' hd' na1 sL sQ L Q hty' na3 s3 s4 A' B' ci' p' bn bc hbd'
    (fun ob h => hobs ob (nested_obligations_inner d na sT sP T P na' s1 s2 A B ci p brs br d' j hty hbd hbr0 hin ob h))
    hv γ0 hΓ).
Qed.
(** The universe instances of the inner matches of the leaves of [brs]
    have the length of their inductive's abstract instance. *)
Definition leaf_univs (Σ : global_env_ext) (brs : list (branch term)) : Prop :=
  forall br k (d' : def sort term) j, nth_error brs k = Some br -> In (tFix [d'] 0, j) (leaves br.(bbody)) ->
  forall ci' p' (bn bc : branch term) na' s1 s2 A B,
     d'.(BasicAst.dbody) = tLambda na' s1 s2 A B (tCase ci' p' (tRel 0) [bn; bc]) ->
     exists mdecl, lookup_env Σ ci'.(ci_ind).(inductive_mind) = Some (InductiveDecl mdecl) /\
       #|p'.(puinst)| = #|abstract_instance mdecl.(ind_universes)|.

Lemma leaf_univs_of (Σ : global_env_ext) brs
  (hlu : forall (d' : def sort term) ci' p' (bn bc : branch term) na' s1 s2 A B,
     d'.(BasicAst.dbody) = tLambda na' s1 s2 A B (tCase ci' p' (tRel 0) [bn; bc]) ->
     exists mdecl, lookup_env Σ ci'.(ci_ind).(inductive_mind) = Some (InductiveDecl mdecl) /\
       #|p'.(puinst)| = #|abstract_instance mdecl.(ind_universes)|)
 : leaf_univs Σ brs.
Proof. intros br k d' j _ _. exact (hlu d'). Qed.

Lemma Hout_local_leaves {cf : checker_flags} (Σ : global_env_ext) (m : env_model Σ) (Tt : context -> term -> term -> Type) (Γ : context)
  (v : valuation) (γ : nat -> ZFSet) (d : def sort term) na sT sP T P na' s1 s2 A B ci p brs sQ Q br k e r s
  (hd : outer_okb Σ d = true) (hty : d.(dtype) = tProd na sT sP T P)
  (hbd : d.(BasicAst.dbody) = tLambda na' s1 s2 A B (tCase ci p (tRel 0) brs))
  (hcod : brs_codom brs = Some (sQ, Q))
  (hobs : forall ob, In ob (nested_obligations [d]) ->
     on_obligation (Prop_local_conj Tt (PtyX Σ (genv_of Σ.(declarations)))) Γ ob)
  (hv : satisfies v Σ) (hΓ : sat_ctx (genv_of Σ.(declarations)) v γ Γ)
  (hk : nth_error brs k = Some br) (hg : ctor_guard k (pfst e))
  (hx : pfst e ∈ interp (genv_of Σ.(declarations)) v γ T)
  (hlu : leaf_univs Σ brs)
  (hsp : forall (d' : def sort term) j ls, leaves br.(bbody) = (tFix [d'] 0, j) :: ls -> exS (list ZFSet) (fun l =>
     (forall f, benv (genv_of Σ.(declarations)) v γ ci p f (pfst e) k br j ≡ spine l) ∧
     (forall na sL sQ L Q, d'.(dtype) = tProd na sL sQ L Q -> spine l ∈ interp (genv_of Σ.(declarations)) v γ L) ∧
     all_in (fun a => a ∈ interp (genv_of Σ.(declarations)) v γ T ∧
       (r (0, ⟨ a ; ∅ ⟩) ∈ interp (genv_of Σ.(declarations)) v γ P ∧ r (0, ⟨ a ; ∅ ⟩) ≡ s (0, ⟨ a ; ∅ ⟩))) l)) :
  Hout (genv_of Σ.(declarations)) v γ d ci p brs (0, e) r ∈ interp (genv_of Σ.(declarations)) v γ P ∧
  Hout (genv_of Σ.(declarations)) v γ d ci p brs (0, e) r ≡ Hout (genv_of Σ.(declarations)) v γ d ci p brs (0, e) s.
Proof.
  destruct (leaves (bbody br)) as [|[u j] ls] eqn:hl.
  - destruct (outer_okb_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hty hbd) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & sQ0 & Q0 & hcod0 & _).
    rw hcod in hcod0. injection hcod0 as <- <-.
    have hcQ : closedn 0 Q.
    { destruct (brs_codom_leaf _ _ _ hcod) as (br0 & d' & j & na1 & sL & L & hbr0 & hin & hty').
      destruct (outer_okb_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hty hbd) as (_ & _ & _ & _ & _ & _ & _ & _ & hbr & _).
      destruct (branch_okb_leaf _ _ _ _ _ _ _ (hbr br0 hbr0) hin) as [hd' _].
      destruct (inner_okb_shape _ _ _ _ hd') as (na2 & sL2 & sQ2 & L2 & Q2 & na3 & s3 & s4 & A' & B' & ci' & p' & bn & bc & hty2 & hbd').
      destruct (inner_okb_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd' hty2 hbd') as (_ & hcQ & _).
      rw hty' in hty2. injection hty2 as _ _ _ _ <-. exact hcQ. }
    destruct (outer_y0 Σ Tt Γ v γ d na sT sP T P na' s1 s2 A B ci p brs sQ Q hd hty hbd hcod hobs hv γ hΓ) as [y0 hy0].
    exact (Hout_leafless Σ Tt Γ v γ d na sT sP T P na' s1 s2 A B ci p brs sQ Q br k e r s y0 hd hty hbd hcod hcQ hobs hv hΓ hk hg hx hl hy0).
  - have hin : In (u, j) (leaves br.(bbody)) by rw hl; left; reflexivity.
    destruct (leaves_fix _ _ _ hin) as [d' ->].
    exact (Hout_leaf Σ m Tt Γ v γ d na sT sP T P na' s1 s2 A B ci p brs sQ Q br k d' j ls e r s hd hty hbd hcod hobs hv hΓ hk hg hx hl (hlu br k d' j hk hin) (hsp d' j ls eq_refl)).
Qed.

Lemma Hout_local {cf : checker_flags} (Σ : global_env_ext) (m : env_model Σ) (Tt : context -> term -> term -> Type) (Γ : context)
  (v : valuation) (γ : nat -> ZFSet) (d : def sort term) na sT sP T P na' s1 s2 A B ci p brs sQ Q br k e r s
  (hd : outer_okb Σ d = true) (hty : d.(dtype) = tProd na sT sP T P)
  (hbd : d.(BasicAst.dbody) = tLambda na' s1 s2 A B (tCase ci p (tRel 0) brs))
  (hcod : brs_codom brs = Some (sQ, Q))
  (hobs : forall ob, In ob (nested_obligations [d]) ->
     on_obligation (Prop_local_conj Tt (PtyX Σ (genv_of Σ.(declarations)))) Γ ob)
  (hv : satisfies v Σ) (hΓ : sat_ctx (genv_of Σ.(declarations)) v γ Γ)
  (hk : nth_error brs k = Some br) (hg : ctor_guard k (pfst e))
  (hx : pfst e ∈ interp (genv_of Σ.(declarations)) v γ T)
  (hlu : forall (d' : def sort term) ci' p' (bn bc : branch term) na' s1 s2 A B,
     d'.(BasicAst.dbody) = tLambda na' s1 s2 A B (tCase ci' p' (tRel 0) [bn; bc]) ->
     exists mdecl, lookup_env Σ ci'.(ci_ind).(inductive_mind) = Some (InductiveDecl mdecl) /\
       #|p'.(puinst)| = #|abstract_instance mdecl.(ind_universes)|)
  (hsp : forall (d' : def sort term) j ls, leaves br.(bbody) = (tFix [d'] 0, j) :: ls -> exS (list ZFSet) (fun l =>
     (forall f, benv (genv_of Σ.(declarations)) v γ ci p f (pfst e) k br j ≡ spine l) ∧
     (forall na sL sQ L Q, d'.(dtype) = tProd na sL sQ L Q -> spine l ∈ interp (genv_of Σ.(declarations)) v γ L) ∧
     all_in (fun a => a ∈ interp (genv_of Σ.(declarations)) v γ T ∧
       (r (0, ⟨ a ; ∅ ⟩) ∈ interp (genv_of Σ.(declarations)) v γ P ∧ r (0, ⟨ a ; ∅ ⟩) ≡ s (0, ⟨ a ; ∅ ⟩))) l)) :
  Hout (genv_of Σ.(declarations)) v γ d ci p brs (0, e) r ∈ interp (genv_of Σ.(declarations)) v γ P ∧
  Hout (genv_of Σ.(declarations)) v γ d ci p brs (0, e) r ≡ Hout (genv_of Σ.(declarations)) v γ d ci p brs (0, e) s.
Proof.
  exact (Hout_local_leaves Σ m Tt Γ v γ d na sT sP T P na' s1 s2 A B ci p brs sQ Q br k e r s hd hty hbd hcod hobs hv hΓ hk hg hx (leaf_univs_of Σ brs hlu) hsp).
Qed.



(** The step premise of [nested_cover] for the outer fixpoint (run 304, group F2). *)

Lemma Hout_step_leaves {cf : checker_flags} (Σ : global_env_ext) (m : env_model Σ) (Tt : context -> term -> term -> Type) (Γ : context)
  (v : valuation) (γ : nat -> ZFSet) (d : def sort term) na sT sP T P na' s1 s2 A B ci p brs sQ Q
  pre rest kn mdecl idecl lst pu'
  (hd : outer_okb Σ d = true) (hty : d.(dtype) = tProd na sT sP T P)
  (hbd : d.(BasicAst.dbody) = tLambda na' s1 s2 A B (tCase ci p (tRel 0) brs))
  (hcod : brs_codom brs = Some (sQ, Q))
  (hobs : forall ob, In ob (nested_obligations [d]) ->
     on_obligation (Prop_local_conj Tt (PtyX Σ (genv_of Σ.(declarations)))) Γ ob)
  (hv : satisfies v Σ) (hΓ : sat_ctx (genv_of Σ.(declarations)) v γ Γ)
  (hlu : leaf_univs Σ brs)
  (hdecl : Σ.(declarations) = pre ++ (kn, InductiveDecl mdecl) :: rest)
  (hnotin : ~ In kn (map fst pre))
  (hlk : lookup_env Σ kn = Some (InductiveDecl mdecl))
  (hmind : ci.(ci_ind).(inductive_mind) = kn)
  (hidecl : nth_error mdecl.(ind_bodies) ci.(ci_ind).(inductive_ind) = Some idecl)
  (hnp : Sort.is_propositional idecl.(ind_sort) = false)
  (hlets : forall k cdecl, nth_error idecl.(ind_ctors) k = Some cdecl -> no_letsb cdecl.(cstr_args) = true)
  (hbrs : forall k cdecl, nth_error idecl.(ind_ctors) k = Some cdecl -> exists br, nth_error brs k = Some br)
  (hL1 : forall br k (d' : def sort term) j na sL sQ L Q, nth_error brs k = Some br ->
     In (tFix [d'] 0, j) (leaves br.(bbody)) -> d'.(dtype) = tProd na sL sQ L Q -> L = tInd lst pu' [T])
  (hlen : forall k cdecl bs, nth_error idecl.(ind_ctors) k = Some cdecl ->
     ctor_val idecl k bs ∈ interp (genv_of Σ.(declarations)) v γ T -> #|bs| = #|cdecl.(cstr_args)|)
  (hfld : forall k cdecl bs j dcl, nth_error idecl.(ind_ctors) k = Some cdecl ->
     ctor_val idecl k bs ∈ interp (genv_of Σ.(declarations)) v γ T ->
     nth_error cdecl.(cstr_args) j = Some dcl -> dcl.(decl_type) = tInd lst pu' [T] ->
     nth (#|cdecl.(cstr_args)| - S j) bs ∅ ∈ interp (genv_of Σ.(declarations)) v γ (tInd lst pu' [T])) :
  forall (X : fnode -> SProp) x k cdecl bs,
     nth_error idecl.(ind_ctors) k = Some cdecl -> x ≡ ctor_val idecl k bs ->
     (forall j dcl, nth_error cdecl.(cstr_args) j = Some dcl ->
        dcl.(decl_type) = tInd lst pu' [tInd ci.(ci_ind) p.(puinst) p.(pparams)] ->
        exS (list ZFSet) (fun l => nth (#|cdecl.(cstr_args)| - S j) bs ∅ ≡ spine l ∧
          all_in (fun a => a ∈ (genv_of Σ.(declarations)).(g_ind) ci.(ci_ind) p.(puinst) v
                                 (map (interp (genv_of Σ.(declarations)) v γ) p.(pparams)) ∧
                           forall e, fnodes (genv_of Σ.(declarations)) v γ [d] (fun _ => 1) (0, e) -> pfst e ≡ a -> X (0, e)) l)) ->
     forall e, fnodes (genv_of Σ.(declarations)) v γ [d] (fun _ => 1) (0, e) -> pfst e ≡ x ->
     NF.determined (fnodes (genv_of Σ.(declarations)) v γ [d] (fun _ => 1))
       (fconcl (genv_of Σ.(declarations)) v γ [d] (fun _ => 1))
       (fun t r => Hout (genv_of Σ.(declarations)) v γ d ci p brs t r) X (0, e).
Proof.
  destruct (outer_okb_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hty hbd)
    as (_ & hcT & hcP & _ & hsP & _ & hp & hT & hbr & sQ0 & Q0 & hcod0 & hlo).
  rw hcod in hcod0. injection hcod0 as <- <-.
  intros X x k cdecl bs hk hx hfield e hDe hsel.
  split; [exact hDe|]. intros r s hrs.
  set g := genv_of Σ.(declarations).
  assert (hcl : forall e', fconcl g v γ [d] (fun _ => 1) (0, e') ≡ interp g v γ P).
  { intros e'. unfold fconcl, fdty. cbn [fst nth_error]. rw hty. cbn [dconcln tenvn].
    exact (interp_closed0 _ _ _ _ _ hcP). }
  assert (hD : forall a, a ∈ interp g v γ T -> fnodes g v γ [d] (fun _ => 1) (0, ⟨ a ; ∅ ⟩)).
  { intros a ha. apply fnodes_intro; [cbn; lia|]. unfold fdty. cbn [nth_error]. rw hty.
    exact (pair_in_dsetn g v 0 na sT sP T P γ a ∅ hsP ha empty_in_oneS). }
  assert (hxT : pfst e ∈ interp g v γ T).
  { destruct (fnodes_inv _ _ _ _ _ _ hDe) as [_ [he]].
    unfold fdty in he. cbn [fst snd nth_error] in he. rw hty in he.
    destruct (in_dsetn_prod g v 0 na sT sP T P γ e hsP) as [h1 _].
    destruct (h1 he) as [a [ha [e' [_ heq]]]].
    exact (transpS (fun z => z ∈ _) (sym (trans (fequal pfst heq) (pfst_pair _ _))) ha). }
  have hxv : pfst e ≡ ctor_val idecl k bs := trans hsel hx.
  destruct (hbrs k cdecl hk) as [br hbk].
  have hg := ctor_val_guard idecl k bs (pfst e) hnp hxv.
  have hxc : ctor_val idecl k bs ∈ interp g v γ T := transpS (fun z => z ∈ _) hxv hxT.
  have hl0 := hlen k cdecl bs hk hxc.
  refine ((fun hh => _) (Hout_local_leaves Σ m Tt Γ v γ d na sT sP T P na' s1 s2 A B ci p brs sQ Q br k e r s hd hty hbd hcod hobs hv hΓ hbk hg hxT hlu _)).
  { destruct hh as [h1 h2]. exact (mkAndS (transpS (fun z => _ ∈ z) (sym (hcl e)) h1) h2). }
  intros d' j ls hl.
  have hin : In (tFix [d'] 0, j) (leaves br.(bbody)) by rw hl; left; reflexivity.
  destruct (branch_okb_leaf _ _ _ _ _ _ _ (hbr br (nth_error_In _ _ hbk)) hin) as [hd' hj].
  destruct (inner_okb_shape _ _ _ _ hd') as (na1 & sL & sQ1 & L & Q1 & na2 & s3 & s4 & A' & B' & ci' & p' & bn & bc & hty' & _).
  have hLe := hL1 br k d' j na1 sL sQ1 L Q1 hbk hin hty'.
  destruct (leaves_okb_inv _ _ _ _ _ _ _ _ _ (brs_leaves_okb_nth _ _ _ _ _ _ _ _ hlo hbk) hl) as (_ & _ & args & dcl & hargs & hdcl & hdt).
  assert (hargs' : args = cstr_args cdecl).
  { unfold ctor_args_of in hargs. rw hmind hlk hidecl hk in hargs. cbn in hargs. injection hargs as <-. reflexivity. }
  subst args.
  cbn [fix_dom] in hdt. rw hty' in hdt.
  assert (hdt1 : dcl.(decl_type) = tInd lst pu' [T]) by (rw hdt; exact hLe).
  assert (hdt' : dcl.(decl_type) = tInd lst pu' [tInd ci.(ci_ind) p.(puinst) p.(pparams)]) by (rw hdt1 hT; reflexivity).
  destruct (hfield j dcl hdcl hdt') as [l [hsp hall]].
  have hjb : j < #|bs| by rw hl0; apply nth_error_Some; rw hdcl; discriminate.
  exists l. split; [|split].
  - intros f. unfold benv, ctx_env. rw (proj2 (Nat.ltb_lt _ _) hj).
    refine (trans (node_branch Σ pre rest kn mdecl ci.(ci_ind) idecl k cdecl p.(puinst) v _ _ (pfst e) bs j hdecl hnotin hmind hidecl hnp hk (hlets k cdecl hk) hxv _) _).
    { rw (ctx_ass_len _ (hlets k cdecl hk)) hl0. reflexivity. }
    rw (rev_nth bs ∅ hjb) hl0. exact hsp.
  - intros na0 sL0 sQ0 L0 Q0 hty0. rw hty' in hty0. injection hty0 as _ _ _ <- _.
    rw hLe. exact (transpS (fun z => z ∈ _) hsp (hfld k cdecl bs j dcl hk hxc hdcl hdt1)).
  - refine (all_in_impl _ _ l _ hall). intros a [ha hX].
    assert (haT : a ∈ interp g v γ T) by (rw hT; exact ha).
    have hX0 := hX _ (hD a haT) (pfst_pair a ∅).
    destruct (hrs _ hX0) as [hb heq].
    exact (mkAndS haT (mkAndS (transpS (fun z => _ ∈ z) (hcl _) hb) heq)).
Qed.

Lemma Hout_step {cf : checker_flags} (Σ : global_env_ext) (m : env_model Σ) (Tt : context -> term -> term -> Type) (Γ : context)
  (v : valuation) (γ : nat -> ZFSet) (d : def sort term) na sT sP T P na' s1 s2 A B ci p brs sQ Q
  pre rest kn mdecl idecl lst pu'
  (hd : outer_okb Σ d = true) (hty : d.(dtype) = tProd na sT sP T P)
  (hbd : d.(BasicAst.dbody) = tLambda na' s1 s2 A B (tCase ci p (tRel 0) brs))
  (hcod : brs_codom brs = Some (sQ, Q))
  (hobs : forall ob, In ob (nested_obligations [d]) ->
     on_obligation (Prop_local_conj Tt (PtyX Σ (genv_of Σ.(declarations)))) Γ ob)
  (hv : satisfies v Σ) (hΓ : sat_ctx (genv_of Σ.(declarations)) v γ Γ)
  (hlu : forall (d' : def sort term) ci' p' (bn bc : branch term) na' s1 s2 A B,
     d'.(BasicAst.dbody) = tLambda na' s1 s2 A B (tCase ci' p' (tRel 0) [bn; bc]) ->
     exists mdecl, lookup_env Σ ci'.(ci_ind).(inductive_mind) = Some (InductiveDecl mdecl) /\
       #|p'.(puinst)| = #|abstract_instance mdecl.(ind_universes)|)
  (hdecl : Σ.(declarations) = pre ++ (kn, InductiveDecl mdecl) :: rest)
  (hnotin : ~ In kn (map fst pre))
  (hlk : lookup_env Σ kn = Some (InductiveDecl mdecl))
  (hmind : ci.(ci_ind).(inductive_mind) = kn)
  (hidecl : nth_error mdecl.(ind_bodies) ci.(ci_ind).(inductive_ind) = Some idecl)
  (hnp : Sort.is_propositional idecl.(ind_sort) = false)
  (hlets : forall k cdecl, nth_error idecl.(ind_ctors) k = Some cdecl -> no_letsb cdecl.(cstr_args) = true)
  (hbrs : forall k cdecl, nth_error idecl.(ind_ctors) k = Some cdecl -> exists br, nth_error brs k = Some br)
  (hL1 : forall br k (d' : def sort term) j na sL sQ L Q, nth_error brs k = Some br ->
     In (tFix [d'] 0, j) (leaves br.(bbody)) -> d'.(dtype) = tProd na sL sQ L Q -> L = tInd lst pu' [T])
  (hlen : forall k cdecl bs, nth_error idecl.(ind_ctors) k = Some cdecl ->
     ctor_val idecl k bs ∈ interp (genv_of Σ.(declarations)) v γ T -> #|bs| = #|cdecl.(cstr_args)|)
  (hfld : forall k cdecl bs j dcl, nth_error idecl.(ind_ctors) k = Some cdecl ->
     ctor_val idecl k bs ∈ interp (genv_of Σ.(declarations)) v γ T ->
     nth_error cdecl.(cstr_args) j = Some dcl -> dcl.(decl_type) = tInd lst pu' [T] ->
     nth (#|cdecl.(cstr_args)| - S j) bs ∅ ∈ interp (genv_of Σ.(declarations)) v γ (tInd lst pu' [T])) :
  forall (X : fnode -> SProp) x k cdecl bs,
     nth_error idecl.(ind_ctors) k = Some cdecl -> x ≡ ctor_val idecl k bs ->
     (forall j dcl, nth_error cdecl.(cstr_args) j = Some dcl ->
        dcl.(decl_type) = tInd lst pu' [tInd ci.(ci_ind) p.(puinst) p.(pparams)] ->
        exS (list ZFSet) (fun l => nth (#|cdecl.(cstr_args)| - S j) bs ∅ ≡ spine l ∧
          all_in (fun a => a ∈ (genv_of Σ.(declarations)).(g_ind) ci.(ci_ind) p.(puinst) v
                                 (map (interp (genv_of Σ.(declarations)) v γ) p.(pparams)) ∧
                           forall e, fnodes (genv_of Σ.(declarations)) v γ [d] (fun _ => 1) (0, e) -> pfst e ≡ a -> X (0, e)) l)) ->
     forall e, fnodes (genv_of Σ.(declarations)) v γ [d] (fun _ => 1) (0, e) -> pfst e ≡ x ->
     NF.determined (fnodes (genv_of Σ.(declarations)) v γ [d] (fun _ => 1))
       (fconcl (genv_of Σ.(declarations)) v γ [d] (fun _ => 1))
       (fun t r => Hout (genv_of Σ.(declarations)) v γ d ci p brs t r) X (0, e).
Proof.
  exact (Hout_step_leaves Σ m Tt Γ v γ d na sT sP T P na' s1 s2 A B ci p brs sQ Q pre rest kn mdecl idecl lst pu' hd hty hbd hcod hobs hv hΓ (leaf_univs_of Σ brs hlu) hdecl hnotin hlk hmind hidecl hnp hlets hbrs hL1 hlen hfld).
Qed.



(** * Existence and uniqueness for the outer fixpoint (run 304, group F3) *)

Lemma node_len {cf : checker_flags} Σ pre rest kn mdecl
    (hg0 : genv_ok (block_base (genv_of rest) kn mdecl))
    (hnpars : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params))
    (hpar : forall R R' w, tagree (gV (block_base (genv_of rest) kn mdecl) kn mdecl R) w
              (gV (block_base (genv_of rest) kn mdecl) kn mdecl R') w (ptel mdecl))
    (G : valuation -> Prop) (hGc : gclosed G) (hmG : ctor_mono_on (block_base (genv_of rest) kn mdecl) kn mdecl G)
    ind idecl u v args k cdecl bs :
  Σ.(declarations) = pre ++ (kn, InductiveDecl mdecl) :: rest ->
  ~ In kn (map fst pre) ->
  ind.(inductive_mind) = kn -> block_noocc kn mdecl = false ->
  nth_error mdecl.(ind_bodies) ind.(inductive_ind) = Some idecl ->
  G (PCUICUnivSubstitutionConv.subst_instance_valuation u v) ->
  Sort.is_propositional idecl.(ind_sort) = false ->
  nth_error idecl.(ind_ctors) k = Some cdecl -> no_letsb cdecl.(cstr_args) = true ->
  ctor_val idecl k bs ∈ (genv_of Σ.(declarations)).(g_ind) ind u v args ->
  #|bs| = #|cdecl.(cstr_args)|.
Proof.
  intros hd hn hm hb hi hG hnp hk hlet hx.
  assert (hb' : if Nat.eqb #|bs| #|cstr_args cdecl| then TrueS else FalseS).
  { destruct (node_inv Σ pre rest kn mdecl hg0 hnpars hpar G hGc hmG ind idecl u v args _ hd hn hm hb hi hG hx)
      as [k' [bs' [heq hl]]].
    destruct (ctor_val_inj_all idecl k k' bs bs' hnp heq) as [hkk [hbs]]. destruct hkk.
    rw hk in hl. rw (ctx_ass_len _ hlet) in hl.
    have hl' := transpS (fun z => #|z| ≡ #|cstr_args cdecl|) (sym hbs) hl.
    exact (transpS (fun z => if Nat.eqb #|bs| z then TrueS else FalseS) hl' ltac:(cbv beta; rw Nat.eqb_refl; constructor)). }
  destruct (Nat.eqb_spec #|bs| #|cstr_args cdecl|) as [e|_]; [exact e|destruct hb'].
Qed.
Lemma Hout_agree_all_leaves {cf : checker_flags} (Σ : global_env_ext) (m : env_model Σ) (Tt : context -> term -> term -> Type) (Γ : context)
  (v : valuation) (γ : nat -> ZFSet) (d : def sort term) na sT sP T P na' s1 s2 A B ci p brs sQ Q
  pre rest kn mdecl idecl lst pu'
  (hd : outer_okb Σ d = true) (hty : d.(dtype) = tProd na sT sP T P)
  (hbd : d.(BasicAst.dbody) = tLambda na' s1 s2 A B (tCase ci p (tRel 0) brs))
  (hcod : brs_codom brs = Some (sQ, Q))
  (hobs : forall ob, In ob (nested_obligations [d]) ->
     on_obligation (Prop_local_conj Tt (PtyX Σ (genv_of Σ.(declarations)))) Γ ob)
  (hv : satisfies v Σ) (hΓ : sat_ctx (genv_of Σ.(declarations)) v γ Γ)
  (hlu : leaf_univs Σ brs)
  (hdecl : Σ.(declarations) = pre ++ (kn, InductiveDecl mdecl) :: rest)
  (hnotin : ~ In kn (map fst pre))
  (hlk : lookup_env Σ kn = Some (InductiveDecl mdecl))
  (hmind : ci.(ci_ind).(inductive_mind) = kn)
  (hidecl : nth_error mdecl.(ind_bodies) ci.(ci_ind).(inductive_ind) = Some idecl)
  (hnp : Sort.is_propositional idecl.(ind_sort) = false)
  (hlets : forall k cdecl, nth_error idecl.(ind_ctors) k = Some cdecl -> no_letsb cdecl.(cstr_args) = true)
  (hbrs : forall k cdecl, nth_error idecl.(ind_ctors) k = Some cdecl -> exists br, nth_error brs k = Some br)
  (hL1 : forall br k (d' : def sort term) j na sL sQ L Q, nth_error brs k = Some br ->
     In (tFix [d'] 0, j) (leaves br.(bbody)) -> d'.(dtype) = tProd na sL sQ L Q -> L = tInd lst pu' [T])
  (hlen : forall k cdecl bs, nth_error idecl.(ind_ctors) k = Some cdecl ->
     ctor_val idecl k bs ∈ interp (genv_of Σ.(declarations)) v γ T -> #|bs| = #|cdecl.(cstr_args)|)
  (hfld : forall k cdecl bs j dcl, nth_error idecl.(ind_ctors) k = Some cdecl ->
     ctor_val idecl k bs ∈ interp (genv_of Σ.(declarations)) v γ T ->
     nth_error cdecl.(cstr_args) j = Some dcl -> dcl.(decl_type) = tInd lst pu' [T] ->
     nth (#|cdecl.(cstr_args)| - S j) bs ∅ ∈ interp (genv_of Σ.(declarations)) v γ (tInd lst pu' [T]))
  (hnode : forall x, x ∈ interp (genv_of Σ.(declarations)) v γ T ->
     exS nat (fun k => exS (list ZFSet) (fun bs => x ≡ ctor_val idecl k bs ∧
       match nth_error idecl.(ind_ctors) k with Some _ => TrueS | None => FalseS end))) :
  forall r, (forall t, fnodes (genv_of Σ.(declarations)) v γ [d] (fun _ => 1) t ->
                r t ∈ fconcl (genv_of Σ.(declarations)) v γ [d] (fun _ => 1) t) ->
  forall t, fnodes (genv_of Σ.(declarations)) v γ [d] (fun _ => 1) t ->
  Hout (genv_of Σ.(declarations)) v γ d ci p brs t r
  ≡ fstep (genv_of Σ.(declarations)) v γ [d] (fun _ => 1) (fun _ => tCase ci p (tRel 0) brs) t r.
Proof.
  destruct (outer_okb_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hty hbd)
    as (_ & hcT & hcP & _ & hsP & _ & hp & hT & hbr & sQ0 & Q0 & hcod0 & hlo).
  rw hcod in hcod0. injection hcod0 as <- <-.
  intros r hr [n e] hDe.
  destruct n as [|n]; [|unfold fnodes in hDe; cbn in hDe; destruct hDe].
  set g := genv_of Σ.(declarations).
  assert (hcl : forall e', fconcl g v γ [d] (fun _ => 1) (0, e') ≡ interp g v γ P).
  { intros e'. unfold fconcl, fdty. cbn [fst nth_error]. rw hty. cbn [dconcln tenvn].
    exact (interp_closed0 _ _ _ _ _ hcP). }
  assert (hD : forall a, a ∈ interp g v γ T -> fnodes g v γ [d] (fun _ => 1) (0, ⟨ a ; ∅ ⟩)).
  { intros a ha. apply fnodes_intro; [cbn; lia|]. unfold fdty. cbn [nth_error]. rw hty.
    exact (pair_in_dsetn g v 0 na sT sP T P γ a ∅ hsP ha empty_in_oneS). }
  assert (hxT : pfst e ∈ interp g v γ T).
  { destruct (fnodes_inv _ _ _ _ _ _ hDe) as [_ [he]].
    unfold fdty in he. cbn [fst snd nth_error] in he. rw hty in he.
    destruct (in_dsetn_prod g v 0 na sT sP T P γ e hsP) as [h1 _].
    destruct (h1 he) as [a [ha [e' [_ heq]]]].
    exact (transpS (fun z => z ∈ _) (sym (trans (fequal pfst heq) (pfst_pair _ _))) ha). }
  destruct (hnode _ hxT) as [k [bs [hxv hkk]]].
  destruct (nth_error (ind_ctors idecl) k) as [cdecl|] eqn:hk; [|destruct hkk].
  destruct (hbrs k cdecl hk) as [br hbk].
  have hg := ctor_val_guard idecl k bs (pfst e) hnp hxv.
  have hs := fun vals => case_sel_at2 (pfst e) k vals hg.
  have hxc : ctor_val idecl k bs ∈ interp g v γ T := transpS (fun z => z ∈ _) hxv hxT.
  have hl0 := hlen k cdecl bs hk hxc.
  have hb := hbr br (nth_error_In _ _ hbk).
  destruct (leaves (bbody br)) as [|[u j] ls] eqn:hl.
  { exact (Hout_agree_nil g v γ Σ T d ci p brs br k e r hp hbk hb hg hl). }
  have hin : In (u, j) (leaves br.(bbody)) by rw hl; left; reflexivity.
  destruct (leaves_fix _ _ _ hin) as [d' ->].
  destruct (branch_okb_leaf _ _ _ _ _ _ _ hb hin) as [hd' hj].
  destruct (inner_okb_shape _ _ _ _ hd') as (na1 & sL & sQ1 & L & Q1 & na2 & s3 & s4 & A' & B' & ci' & p' & bn & bc & hty' & _).
  have hLe := hL1 br k d' j na1 sL sQ1 L Q1 hbk hin hty'.
  destruct (leaves_okb_inv _ _ _ _ _ _ _ _ _ (brs_leaves_okb_nth _ _ _ _ _ _ _ _ hlo hbk) hl) as (hall & _ & args & dcl & hargs & hdcl & hdt).
  assert (hargs' : args = cstr_args cdecl).
  { unfold ctor_args_of in hargs. rw hmind hlk hidecl hk in hargs. cbn in hargs. injection hargs as <-. reflexivity. }
  subst args.
  cbn [fix_dom] in hdt. rw hty' in hdt.
  assert (hdt1 : dcl.(decl_type) = tInd lst pu' [T]) by (rw hdt; exact hLe).
  have hjb : j < #|bs| by rw hl0; apply nth_error_Some; rw hdcl; discriminate.
  have hob : forall ob, In ob (inner_obligations T P sT sP (S #|bcontext br|) d') ->
     on_obligation (Prop_local_conj Tt (PtyX Σ g)) Γ ob :=
    fun ob h => hobs ob (nested_obligations_inner d na sT sP T P na' s1 s2 A B ci p brs br d' j hty hbd
                           (nth_error_In _ _ hbk) hin ob h).
  refine (Hout_agree_cons Σ m Tt Γ v γ γ d T P sT sP ci p brs br k d' j ls e r hp hbk hb hg hs hl hall hob hv hΓ hcT hcP (hlu br k d' j hbk hin) _ _).
  - intros a ha. rw hty.
    refine (transpS (fun z => z ∈ _) (sym (app_curn1 g v γ na sT sP T P _ a hsP ha)) _).
    exact (transpS (fun z => _ ∈ z) (hcl _) (hr _ (hD a ha))).
  - intros na0 sL0 sQ0 L0 Q0 hty0. rw hty' in hty0. injection hty0 as _ _ _ <- _.
    rw hLe. unfold benv, ctx_env. rw (proj2 (Nat.ltb_lt _ _) hj).
    refine (transpS (fun z => z ∈ _) (sym (node_branch Σ pre rest kn mdecl ci.(ci_ind) idecl k cdecl p.(puinst) v _ _ (pfst e) bs j hdecl hnotin hmind hidecl hnp hk (hlets k cdecl hk) hxv _)) _).
    { rw (ctx_ass_len _ (hlets k cdecl hk)) hl0. reflexivity. }
    rw (rev_nth bs ∅ hjb) hl0. exact (hfld k cdecl bs j dcl hk hxc hdcl hdt1).
Qed.

Lemma Hout_agree_all {cf : checker_flags} (Σ : global_env_ext) (m : env_model Σ) (Tt : context -> term -> term -> Type) (Γ : context)
  (v : valuation) (γ : nat -> ZFSet) (d : def sort term) na sT sP T P na' s1 s2 A B ci p brs sQ Q
  pre rest kn mdecl idecl lst pu'
  (hd : outer_okb Σ d = true) (hty : d.(dtype) = tProd na sT sP T P)
  (hbd : d.(BasicAst.dbody) = tLambda na' s1 s2 A B (tCase ci p (tRel 0) brs))
  (hcod : brs_codom brs = Some (sQ, Q))
  (hobs : forall ob, In ob (nested_obligations [d]) ->
     on_obligation (Prop_local_conj Tt (PtyX Σ (genv_of Σ.(declarations)))) Γ ob)
  (hv : satisfies v Σ) (hΓ : sat_ctx (genv_of Σ.(declarations)) v γ Γ)
  (hlu : forall (d' : def sort term) ci' p' (bn bc : branch term) na' s1 s2 A B,
     d'.(BasicAst.dbody) = tLambda na' s1 s2 A B (tCase ci' p' (tRel 0) [bn; bc]) ->
     exists mdecl, lookup_env Σ ci'.(ci_ind).(inductive_mind) = Some (InductiveDecl mdecl) /\
       #|p'.(puinst)| = #|abstract_instance mdecl.(ind_universes)|)
  (hdecl : Σ.(declarations) = pre ++ (kn, InductiveDecl mdecl) :: rest)
  (hnotin : ~ In kn (map fst pre))
  (hlk : lookup_env Σ kn = Some (InductiveDecl mdecl))
  (hmind : ci.(ci_ind).(inductive_mind) = kn)
  (hidecl : nth_error mdecl.(ind_bodies) ci.(ci_ind).(inductive_ind) = Some idecl)
  (hnp : Sort.is_propositional idecl.(ind_sort) = false)
  (hlets : forall k cdecl, nth_error idecl.(ind_ctors) k = Some cdecl -> no_letsb cdecl.(cstr_args) = true)
  (hbrs : forall k cdecl, nth_error idecl.(ind_ctors) k = Some cdecl -> exists br, nth_error brs k = Some br)
  (hL1 : forall br k (d' : def sort term) j na sL sQ L Q, nth_error brs k = Some br ->
     In (tFix [d'] 0, j) (leaves br.(bbody)) -> d'.(dtype) = tProd na sL sQ L Q -> L = tInd lst pu' [T])
  (hlen : forall k cdecl bs, nth_error idecl.(ind_ctors) k = Some cdecl ->
     ctor_val idecl k bs ∈ interp (genv_of Σ.(declarations)) v γ T -> #|bs| = #|cdecl.(cstr_args)|)
  (hfld : forall k cdecl bs j dcl, nth_error idecl.(ind_ctors) k = Some cdecl ->
     ctor_val idecl k bs ∈ interp (genv_of Σ.(declarations)) v γ T ->
     nth_error cdecl.(cstr_args) j = Some dcl -> dcl.(decl_type) = tInd lst pu' [T] ->
     nth (#|cdecl.(cstr_args)| - S j) bs ∅ ∈ interp (genv_of Σ.(declarations)) v γ (tInd lst pu' [T]))
  (hnode : forall x, x ∈ interp (genv_of Σ.(declarations)) v γ T ->
     exS nat (fun k => exS (list ZFSet) (fun bs => x ≡ ctor_val idecl k bs ∧
       match nth_error idecl.(ind_ctors) k with Some _ => TrueS | None => FalseS end))) :
  forall r, (forall t, fnodes (genv_of Σ.(declarations)) v γ [d] (fun _ => 1) t ->
                r t ∈ fconcl (genv_of Σ.(declarations)) v γ [d] (fun _ => 1) t) ->
  forall t, fnodes (genv_of Σ.(declarations)) v γ [d] (fun _ => 1) t ->
  Hout (genv_of Σ.(declarations)) v γ d ci p brs t r
  ≡ fstep (genv_of Σ.(declarations)) v γ [d] (fun _ => 1) (fun _ => tCase ci p (tRel 0) brs) t r.
Proof.
  exact (Hout_agree_all_leaves Σ m Tt Γ v γ d na sT sP T P na' s1 s2 A B ci p brs sQ Q pre rest kn mdecl idecl lst pu' hd hty hbd hcod hobs hv hΓ (leaf_univs_of Σ brs hlu) hdecl hnotin hlk hmind hidecl hnp hlets hbrs hL1 hlen hfld hnode).
Qed.

Theorem nested_fix_sol_leaves {cf : checker_flags} (Σ : global_env_ext) (m : env_model Σ) (Tt : context -> term -> term -> Type) (Γ : context)
  (v : valuation) (γ : nat -> ZFSet) (d : def sort term) na sT sP T P na' s1 s2 A B ci p brs sQ Q
  pre rest kn mdecl idecl lst pu'
  (hg0 : genv_ok (block_base (genv_of rest) kn mdecl))
  (hnpars : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params))
  (hpar : forall R R' w, tagree (gV (block_base (genv_of rest) kn mdecl) kn mdecl R) w
            (gV (block_base (genv_of rest) kn mdecl) kn mdecl R') w (ptel mdecl))
  (G : valuation -> Prop) (hGc : gclosed G) (hmG : ctor_mono_on (block_base (genv_of rest) kn mdecl) kn mdecl G)
  (hd : outer_okb Σ d = true) (hty : d.(dtype) = tProd na sT sP T P)
  (hbd : d.(BasicAst.dbody) = tLambda na' s1 s2 A B (tCase ci p (tRel 0) brs))
  (hcod : brs_codom brs = Some (sQ, Q))
  (hobs : forall ob, In ob (nested_obligations [d]) ->
     on_obligation (Prop_local_conj Tt (PtyX Σ (genv_of Σ.(declarations)))) Γ ob)
  (hv : satisfies v Σ) (hΓ : sat_ctx (genv_of Σ.(declarations)) v γ Γ)
  (hlu : leaf_univs Σ brs)
  (hdecl : Σ.(declarations) = pre ++ (kn, InductiveDecl mdecl) :: rest)
  (hnotin : ~ In kn (map fst pre))
  (hlk : lookup_env Σ kn = Some (InductiveDecl mdecl))
  (hmind : ci.(ci_ind).(inductive_mind) = kn)
  (hidecl : nth_error mdecl.(ind_bodies) ci.(ci_ind).(inductive_ind) = Some idecl)
  (hnp : Sort.is_propositional idecl.(ind_sort) = false)
  (hlets : forall k cdecl, nth_error idecl.(ind_ctors) k = Some cdecl -> no_letsb cdecl.(cstr_args) = true)
  (hbrs : forall k cdecl, nth_error idecl.(ind_ctors) k = Some cdecl -> exists br, nth_error brs k = Some br)
  (hL1 : forall br k (d' : def sort term) j na sL sQ L Q, nth_error brs k = Some br ->
     In (tFix [d'] 0, j) (leaves br.(bbody)) -> d'.(dtype) = tProd na sL sQ L Q -> L = tInd lst pu' [T])
  (hnoocc : block_noocc kn mdecl = false)
  (hG : G (PCUICUnivSubstitutionConv.subst_instance_valuation p.(puinst) v))
  (hvag : vagree (PCUICUnivSubstitutionConv.subst_instance_valuation p.(puinst)
                   (PCUICUnivSubstitutionConv.subst_instance_valuation p.(puinst) v))
                 (PCUICUnivSubstitutionConv.subst_instance_valuation p.(puinst) v))
  (hpars : forall R, map (interp (gV (block_base (genv_of rest) kn mdecl) kn mdecl R)
                    (PCUICUnivSubstitutionConv.subst_instance_valuation p.(puinst) v) (fun _ => ∅)) p.(pparams)
                  = map (interp (genv_of Σ.(declarations)) v γ) p.(pparams))
  (hclo : closedn 0 (tInd lst pu' [tInd ci.(ci_ind) p.(puinst) p.(pparams)]))
  (hlsh : list_shapedb Σ lst = true)
  (hpu : forall ml, lookup_env Σ lst.(inductive_mind) = Some (InductiveDecl ml) ->
     #|pu'| = #|abstract_instance ml.(ind_universes)|)
  (hok : headok (genv_of Σ.(declarations)) v γ d.(dtype))
  (hbody : forall l, #|l| = #|[d]| ->
     (forall k, k < #|[d]| -> nth k l ∅ ∈ interp (genv_of Σ.(declarations)) v γ (fdty [d] k)) ->
     forall k, k < #|[d]| ->
     interp (genv_of Σ.(declarations)) v (ctx_env #|[d]| (List.rev l) γ) (fdbody [d] k)
       ∈ interp (genv_of Σ.(declarations)) v γ (fdty [d] k))
  (hfld : forall k cdecl bs j dcl, nth_error idecl.(ind_ctors) k = Some cdecl ->
     ctor_val idecl k bs ∈ interp (genv_of Σ.(declarations)) v γ T ->
     nth_error cdecl.(cstr_args) j = Some dcl -> dcl.(decl_type) = tInd lst pu' [T] ->
     nth (#|cdecl.(cstr_args)| - S j) bs ∅ ∈ interp (genv_of Σ.(declarations)) v γ (tInd lst pu' [T])) :
  exS (list ZFSet) (uniqueS (fix_sol #|[d]| (fix_tys (genv_of Σ.(declarations)) v γ [d])
                                        (fix_bods (genv_of Σ.(declarations)) v γ [d]))).
Proof.
  destruct (outer_okb_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hty hbd)
    as (_ & hcT & hcP & _ & hsP & _ & hp & hT & hbr & _).
  set g := genv_of Σ.(declarations).
  assert (hxT : forall e, fnodes g v γ [d] (fun _ => 1) (0, e) -> pfst e ∈ interp g v γ T).
  { intros e hDe. destruct (fnodes_inv _ _ _ _ _ _ hDe) as [_ [he]].
    unfold fdty in he. cbn [fst snd nth_error] in he. rw hty in he.
    destruct (in_dsetn_prod g v 0 na sT sP T P γ e hsP) as [h1 _].
    destruct (h1 he) as [a [ha [e' [_ heq]]]].
    exact (transpS (fun z => z ∈ _) (sym (trans (fequal pfst heq) (pfst_pair _ _))) ha). }
  assert (hlen : forall k cdecl bs, nth_error idecl.(ind_ctors) k = Some cdecl ->
     ctor_val idecl k bs ∈ interp g v γ T -> #|bs| = #|cdecl.(cstr_args)|).
  { intros k cdecl bs hk hx. rw hT in hx.
    exact (node_len Σ pre rest kn mdecl hg0 hnpars hpar G hGc hmG ci.(ci_ind) idecl p.(puinst) v _ k cdecl bs
             hdecl hnotin hmind hnoocc hidecl hG hnp hk (hlets k cdecl hk) hx). }
  assert (hnode : forall x, x ∈ interp g v γ T ->
     exS nat (fun k => exS (list ZFSet) (fun bs => x ≡ ctor_val idecl k bs ∧
       match nth_error idecl.(ind_ctors) k with Some _ => TrueS | None => FalseS end))).
  { intros x hx. rw hT in hx.
    destruct (node_inv Σ pre rest kn mdecl hg0 hnpars hpar G hGc hmG ci.(ci_ind) idecl p.(puinst) v _ x
                hdecl hnotin hmind hnoocc hidecl hG hx) as [k [bs [hxv hm]]].
    exists k. exists bs. split; [exact hxv|].
    destruct (nth_error (ind_ctors idecl) k); [constructor|destruct hm]. }
  pose (D := fnodes g v γ [d] (fun _ => 1)).
  pose (Bs := fconcl g v γ [d] (fun _ => 1)).
  pose (H := fun t r => Hout g v γ d ci p brs t r).
  have agree := Hout_agree_all_leaves Σ m Tt Γ v γ d na sT sP T P na' s1 s2 A B ci p brs sQ Q pre rest kn mdecl idecl lst pu'
               hd hty hbd hcod hobs hv hΓ hlu hdecl hnotin hlk hmind hidecl hnp hlets hbrs hL1 hlen hfld hnode.
  assert (hD1 : forall n e, D (S n, e) -> FalseS).
  { intros n e hDe. unfold D, fnodes in hDe. cbn in hDe. destruct hDe. }
  assert (hD0 : forall e, D (0, e) -> pfst e ∈ g.(g_ind) ci.(ci_ind) p.(puinst) v (map (interp g v γ) p.(pparams))).
  { intros e hDe. have h := hxT e hDe. rw hT in h. exact h. }
  have cover := (nested_cover Σ m pre rest kn mdecl hg0 hnpars hpar G hGc hmG ci.(ci_ind) idecl p.(puinst) v
      (map (interp g v γ) p.(pparams)) p.(puinst) p.(pparams) lst pu' D Bs H pfst
      hdecl hnotin hmind hnoocc hidecl hG hvag hpars hclo hlsh hpu hlets hD1 hD0
      (Hout_step_leaves Σ m Tt Γ v γ d na sT sP T P na' s1 s2 A B ci p brs sQ Q pre rest kn mdecl idecl lst pu'
         hd hty hbd hcod hobs hv hΓ hlu hdecl hnotin hlk hmind hidecl hnp hlets hbrs hL1 hlen hfld)).
  pose (V := NF.solution D Bs H).
  have typed : forall t, D t -> V t ∈ Bs t := fun t ht => fstS (NF.solution_step D Bs H t (cover t ht)).
  refine (fix_sol_of_nodes g v γ [d] (fun _ => 1) (fun _ => tCase ci p (tRel 0) brs) _ _ _ hbody V _ typed _).
  - intros [|k] hk; [|cbn in hk; lia]. unfold fdty. cbn [nth_error]. rw hty. cbn. rw hsP. reflexivity.
  - intros [|k] hk; [|cbn in hk; lia]. unfold fdbody. cbn [nth_error]. rw hbd. reflexivity.
  - intros [|k] hk; [|cbn in hk; lia]. exact hok.
  - intros t ht. exact (trans (sndS (NF.solution_step D Bs H t (cover t ht))) (agree V typed t ht)).
  - intros F typedF eq t ht.
    refine (NF.solution_unique D Bs H F _ t (cover t ht)).
    intros c hc. exact (trans (eq c hc) (sym (agree F typedF c hc))).
Qed.

Theorem nested_fix_sol {cf : checker_flags} (Σ : global_env_ext) (m : env_model Σ) (Tt : context -> term -> term -> Type) (Γ : context)
  (v : valuation) (γ : nat -> ZFSet) (d : def sort term) na sT sP T P na' s1 s2 A B ci p brs sQ Q
  pre rest kn mdecl idecl lst pu'
  (hg0 : genv_ok (block_base (genv_of rest) kn mdecl))
  (hnpars : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params))
  (hpar : forall R R' w, tagree (gV (block_base (genv_of rest) kn mdecl) kn mdecl R) w
            (gV (block_base (genv_of rest) kn mdecl) kn mdecl R') w (ptel mdecl))
  (G : valuation -> Prop) (hGc : gclosed G) (hmG : ctor_mono_on (block_base (genv_of rest) kn mdecl) kn mdecl G)
  (hd : outer_okb Σ d = true) (hty : d.(dtype) = tProd na sT sP T P)
  (hbd : d.(BasicAst.dbody) = tLambda na' s1 s2 A B (tCase ci p (tRel 0) brs))
  (hcod : brs_codom brs = Some (sQ, Q))
  (hobs : forall ob, In ob (nested_obligations [d]) ->
     on_obligation (Prop_local_conj Tt (PtyX Σ (genv_of Σ.(declarations)))) Γ ob)
  (hv : satisfies v Σ) (hΓ : sat_ctx (genv_of Σ.(declarations)) v γ Γ)
  (hlu : forall (d' : def sort term) ci' p' (bn bc : branch term) na' s1 s2 A B,
     d'.(BasicAst.dbody) = tLambda na' s1 s2 A B (tCase ci' p' (tRel 0) [bn; bc]) ->
     exists mdecl, lookup_env Σ ci'.(ci_ind).(inductive_mind) = Some (InductiveDecl mdecl) /\
       #|p'.(puinst)| = #|abstract_instance mdecl.(ind_universes)|)
  (hdecl : Σ.(declarations) = pre ++ (kn, InductiveDecl mdecl) :: rest)
  (hnotin : ~ In kn (map fst pre))
  (hlk : lookup_env Σ kn = Some (InductiveDecl mdecl))
  (hmind : ci.(ci_ind).(inductive_mind) = kn)
  (hidecl : nth_error mdecl.(ind_bodies) ci.(ci_ind).(inductive_ind) = Some idecl)
  (hnp : Sort.is_propositional idecl.(ind_sort) = false)
  (hlets : forall k cdecl, nth_error idecl.(ind_ctors) k = Some cdecl -> no_letsb cdecl.(cstr_args) = true)
  (hbrs : forall k cdecl, nth_error idecl.(ind_ctors) k = Some cdecl -> exists br, nth_error brs k = Some br)
  (hL1 : forall br k (d' : def sort term) j na sL sQ L Q, nth_error brs k = Some br ->
     In (tFix [d'] 0, j) (leaves br.(bbody)) -> d'.(dtype) = tProd na sL sQ L Q -> L = tInd lst pu' [T])
  (hnoocc : block_noocc kn mdecl = false)
  (hG : G (PCUICUnivSubstitutionConv.subst_instance_valuation p.(puinst) v))
  (hvag : vagree (PCUICUnivSubstitutionConv.subst_instance_valuation p.(puinst)
                   (PCUICUnivSubstitutionConv.subst_instance_valuation p.(puinst) v))
                 (PCUICUnivSubstitutionConv.subst_instance_valuation p.(puinst) v))
  (hpars : forall R, map (interp (gV (block_base (genv_of rest) kn mdecl) kn mdecl R)
                    (PCUICUnivSubstitutionConv.subst_instance_valuation p.(puinst) v) (fun _ => ∅)) p.(pparams)
                  = map (interp (genv_of Σ.(declarations)) v γ) p.(pparams))
  (hclo : closedn 0 (tInd lst pu' [tInd ci.(ci_ind) p.(puinst) p.(pparams)]))
  (hlsh : list_shapedb Σ lst = true)
  (hpu : forall ml, lookup_env Σ lst.(inductive_mind) = Some (InductiveDecl ml) ->
     #|pu'| = #|abstract_instance ml.(ind_universes)|)
  (hok : headok (genv_of Σ.(declarations)) v γ d.(dtype))
  (hbody : forall l, #|l| = #|[d]| ->
     (forall k, k < #|[d]| -> nth k l ∅ ∈ interp (genv_of Σ.(declarations)) v γ (fdty [d] k)) ->
     forall k, k < #|[d]| ->
     interp (genv_of Σ.(declarations)) v (ctx_env #|[d]| (List.rev l) γ) (fdbody [d] k)
       ∈ interp (genv_of Σ.(declarations)) v γ (fdty [d] k))
  (hfld : forall k cdecl bs j dcl, nth_error idecl.(ind_ctors) k = Some cdecl ->
     ctor_val idecl k bs ∈ interp (genv_of Σ.(declarations)) v γ T ->
     nth_error cdecl.(cstr_args) j = Some dcl -> dcl.(decl_type) = tInd lst pu' [T] ->
     nth (#|cdecl.(cstr_args)| - S j) bs ∅ ∈ interp (genv_of Σ.(declarations)) v γ (tInd lst pu' [T])) :
  exS (list ZFSet) (uniqueS (fix_sol #|[d]| (fix_tys (genv_of Σ.(declarations)) v γ [d])
                                        (fix_bods (genv_of Σ.(declarations)) v γ [d]))).
Proof.
  exact (nested_fix_sol_leaves Σ m Tt Γ v γ d na sT sP T P na' s1 s2 A B ci p brs sQ Q pre rest kn mdecl idecl lst pu' hg0 hnpars hpar G hGc hmG hd hty hbd hcod hobs hv hΓ (leaf_univs_of Σ brs hlu) hdecl hnotin hlk hmind hidecl hnp hlets hbrs hL1 hnoocc hG hvag hpars hclo hlsh hpu hok hbody hfld).
Qed.


(** ** Run 305: the data of an accepted nested fixpoint, read off the checker and the environment *)

Lemma lookup_global_split decls kn d :
  lookup_global decls kn = Some d ->
  exists pre rest, decls = pre ++ (kn, d) :: rest /\ ~ In kn (map fst pre).
Proof.
  induction decls as [|[k' d'] decls IH]; cbn; [discriminate|].
  destruct (eqb_spec kn k') as [->|ne].
  - intros [= ->]. exists [], decls. split; [reflexivity|intros []].
  - intros h. destruct (IH h) as (pre & rest & -> & hn).
    exists ((k', d') :: pre), rest. split; [reflexivity|].
    cbn. intros [e|i]; [exact (ne (eq_sym e))|exact (hn i)].
Qed.
Lemma plain_blockb_inv (Σ : global_env) ind :
  NestedListGuard.plain_blockb Σ ind = true ->
  exists mdecl idecl, lookup_env Σ ind.(inductive_mind) = Some (InductiveDecl mdecl) /\
    nth_error mdecl.(ind_bodies) ind.(inductive_ind) = Some idecl /\
    Sort.is_propositional idecl.(ind_sort) = false /\
    (forall k cdecl, nth_error idecl.(ind_ctors) k = Some cdecl -> no_letsb cdecl.(cstr_args) = true).
Proof.
  unfold NestedListGuard.plain_blockb. move/andP => [_ h].
  destruct (lookup_env Σ (inductive_mind ind)) as [[|mdecl]|]; try discriminate.
  destruct (nth_error (ind_bodies mdecl) (inductive_ind ind)) as [idecl|] eqn:hi; [|discriminate].
  move/andP: h => [/andP [hnp _] hl].
  exists mdecl, idecl. split; [reflexivity|]. split; [exact hi|]. split; [now destruct (Sort.is_propositional _)|].
  intros k cdecl hk. have hl2 := proj1 (forallb_forall _ _) hl.
  exact (hl2 _ (nth_error_In _ _ hk)).
Qed.
Lemma block_hpar {cf : checker_flags} univs retro kn mdecl rest :
  fresh_global kn rest ->
  tclosed (declared_name (mk_global_env univs rest retro)) 0 (List.rev mdecl.(ind_params)) ->
  forall R R' w, tagree (gV (block_base (genv_of rest) kn mdecl) kn mdecl R) w
     (gV (block_base (genv_of rest) kn mdecl) kn mdecl R') w (ptel mdecl).
Proof.
  intros hfresh hcl R R' w.
  apply (tagree_tclosed (declared_name (mk_global_env univs rest retro)) _ _ w 0).
  - exact (genv_agree_trans _ _ _ _ (gV_agree_rest univs retro kn mdecl rest R hfresh)
               (genv_agree_sym _ _ _ (gV_agree_rest univs retro kn mdecl rest R' hfresh))).
  - exact hcl.
Qed.

Lemma single_fresh (decls : global_declarations) pre rest kn d :
  #|filter (fun d => eqb d.1 kn) decls| = 1 -> decls = pre ++ (kn, d) :: rest -> fresh_global kn rest.
Proof.
  intros h ->. rw filter_app in h. cbn in h. rw eqb_refl in h. rw length_app in h. cbn in h.
  have h0 : #|filter (fun d => eqb d.1 kn) rest| = 0 by lia.
  apply length_zero_iff_nil in h0. unfold fresh_global. apply Forall_forall. intros x hx e.
  have hf : In x (filter (fun d => eqb d.1 kn) rest) by (apply filter_In; split; [exact hx|rw e; apply eqb_refl]).
  rw h0 in hf. destruct hf.
Qed.

Lemma nested_block_data {cf : checker_flags} (Σ : global_env) (m : env_model Σ) ind :
  NestedListGuard.plain_blockb Σ ind = true ->
  exists pre rest mdecl idecl,
    Σ.(declarations) = pre ++ (ind.(inductive_mind), InductiveDecl mdecl) :: rest /\
    ~ In ind.(inductive_mind) (map fst pre) /\
    lookup_env Σ ind.(inductive_mind) = Some (InductiveDecl mdecl) /\
    nth_error mdecl.(ind_bodies) ind.(inductive_ind) = Some idecl /\
    Sort.is_propositional idecl.(ind_sort) = false /\
    (forall k cdecl, nth_error idecl.(ind_ctors) k = Some cdecl -> no_letsb cdecl.(cstr_args) = true) /\
    mdecl.(ind_npars) = context_assumptions mdecl.(ind_params) /\
    fresh_global ind.(inductive_mind) rest.
Proof.
  intros hpl. have hpl' := hpl.
  destruct (plain_blockb_inv _ _ hpl') as (mdecl & idecl & hlk & hi & hnp & hlets).
  unfold NestedListGuard.plain_blockb in hpl. move/andP: hpl => [hs _].
  unfold single_declb in hs.
  destruct (eqb_spec #|filter (fun d => eqb d.1 (inductive_mind ind)) (declarations Σ)| 1) as [hs'|]; [|discriminate].
  destruct (lookup_global_split _ _ _ hlk) as (pre & rest & hdecl & hn).
  have hfr := single_fresh _ _ _ _ _ hs' hdecl.
  exists pre, rest, mdecl, idecl. repeat split; try assumption.
  - have hdi : declared_inductive Σ ind mdecl idecl by (split; [unfold declared_minductive; rw hdecl; apply in_or_app; right; left; reflexivity|exact hi]).
    exact (ic_npars _ _ _ (em_closed Σ m ind mdecl idecl hdi)).
Qed.

Lemma nested_listb_shape (Σ : global_env) mfix :
  nested_listb Σ mfix = true ->
  exists d na sT sP T P na' s1 s2 A B ci p brs, mfix = [d] /\ outer_okb Σ d = true /\
    d.(dtype) = tProd na sT sP T P /\
    d.(BasicAst.dbody) = tLambda na' s1 s2 A B (tCase ci p (tRel 0) brs).
Proof.
  destruct mfix as [|d [|]]; cbn; try discriminate. intros h0. move/andP: h0 => [h _].
  have h' := h. unfold outer_okb in h'. move/andP: h' => [_ h'].
  destruct d as [dn dty dbd dra]; cbn in h' |- *.
  destruct dty; try discriminate. destruct dbd; try discriminate. destruct dbd3; try discriminate. destruct dbd3; try discriminate. destruct n; try discriminate.
  idtac.
  do 14 eexists. split; [reflexivity|]. split; [exact h|]. split; reflexivity.
Qed.

Lemma outer_first_leaf (Σ : global_env) d na sT sP T P na' s1 s2 A B ci p brs sQ Q :
  outer_okb Σ d = true -> d.(dtype) = tProd na sT sP T P ->
  d.(BasicAst.dbody) = tLambda na' s1 s2 A B (tCase ci p (tRel 0) brs) ->
  brs_codom brs = Some (sQ, Q) ->
  exists k br d' j na1 sL ci' p' bn bc na3 s3 s4 A' B' args dcl,
    nth_error brs k = Some br /\ In (tFix [d'] 0, j) (leaves br.(bbody)) /\
    d'.(dtype) = tProd na1 sL sQ (tInd ci'.(ci_ind) p'.(puinst) [T]) Q /\
    d'.(BasicAst.dbody) = tLambda na3 s3 s4 A' B' (tCase ci' p' (tRel 0) [bn; bc]) /\
    list_shapedb Σ ci'.(ci_ind) = true /\ closedn 0 (tInd ci'.(ci_ind) p'.(puinst) [T]) /\
    ctor_args_of Σ ci.(ci_ind) k = Some args /\ nth_error args j = Some dcl /\
    dcl.(decl_type) = tInd ci'.(ci_ind) p'.(puinst) [T].
Proof.
  intros hd hty hbd hcod.
  destruct (outer_okb_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hty hbd)
    as (_ & _ & _ & _ & _ & _ & _ & _ & hbr & sQ0 & Q0 & hcod0 & hlo).
  rw hcod in hcod0. injection hcod0 as <- <-.
  destruct (brs_codom_leaf _ _ _ hcod) as (br & d' & j & na1 & sL & L & hbr0 & hin & hty').
  destruct (In_nth_error _ _ hbr0) as [k hk].
  destruct (branch_okb_leaf _ _ _ _ _ _ _ (hbr br hbr0) hin) as [hd' _].
  destruct (inner_okb_shape _ _ _ _ hd') as (na2 & sL2 & sQ2 & L2 & Q2 & na3 & s3 & s4 & A' & B' & ci' & p' & bn & bc & hty2 & hbd').
  destruct (inner_okb_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd' hty2 hbd') as (hcL & _ & _ & _ & _ & _ & hL & hls & _).
  rw hty' in hty2. injection hty2 as _ _ _ <- <-. subst L.
  destruct (leaves (bbody br)) as [|[u j0] ls] eqn:hl; [destruct hin|].
  destruct (leaves_okb_inv _ _ _ _ _ _ _ _ _ (brs_leaves_okb_nth _ _ _ _ _ _ _ _ hlo hk) hl)
    as (hall & _ & args & dcl & hargs & hdcl & hdt).
  rw -hl in hin. have e := hall _ hin. injection e as <- <-.
  exists k, br, d', j, na1, sL, ci', p', bn, bc, na3, s3, s4, A', B', args, dcl.
  rw hl. repeat split; try assumption.
  - now left.
  - rw hdt. cbn [fix_dom]. rw hty'. reflexivity.
Qed.


(** ** Run 305: obligations, type heads and bodies of an accepted nested fixpoint from [fix_prems] *)

Lemma fix_obligation_eq_dec (a b : fix_obligation) : sumbool (a = b) (a <> b).
Proof.
  destruct a as [c1 t1 T1 s1], b as [c2 t2 T2 s2].
  destruct (c1 == c2) eqn:hc1; [apply eqb_eq in hc1|right; intros e; injection e; intros; subst; rw eqb_refl in hc1; discriminate].
  destruct (t1 == t2) eqn:ht1; [apply eqb_eq in ht1|right; intros e; injection e; intros; subst; rw eqb_refl in ht1; discriminate].
  destruct (T1 == T2) eqn:hT1; [apply eqb_eq in hT1|right; intros e; injection e; intros; subst; rw eqb_refl in hT1; discriminate].
  destruct (s1 == s2) eqn:hs1; [apply eqb_eq in hs1|right; intros e; injection e; intros; subst; rw eqb_refl in hs1; discriminate].
  left; subst; reflexivity.
Defined.

Lemma All_In_ob (Q : fix_obligation -> Type) l : All Q l -> forall ob, In ob l -> Q ob.
Proof.
  intros a ob hin. induction a as [|x l hx _ IH]; [destruct hin|].
  destruct (fix_obligation_eq_dec x ob) as [<-|hne]; [exact hx|].
  apply IH. destruct hin as [h|h]; [contradiction|exact h].
Qed.

Lemma nested_prems_obs {cf : checker_flags} (Σ : global_env) φ Γ mfix :
  nested_listb Σ mfix = true ->
  @fix_prems cf list_nested_guard (Σ, φ) (genv_of Σ.(declarations)) Γ mfix ->
  forall ob, In ob (nested_obligations mfix) ->
    on_obligation (Prop_local_conj (fun Δ t T => @typing cf list_nested_guard (Σ, φ) Δ t T) (PtyX (Σ, φ) (genv_of Σ.(declarations)))) Γ ob.
Proof.
  intros hn (_ & _ & _ & _ & _ & obs) ob hob.
  have e : @guard_obligations list_nested_guard (Σ, φ) mfix = nested_obligations mfix by (cbn; rw hn; reflexivity).
  rw e in obs. exact (All_In_ob _ _ obs ob hob).
Qed.

Lemma nested_prems_headok {cf : checker_flags} {gc : GuardChecker} (Σ : global_env) φ Γ d :
  @fix_prems cf gc (Σ, φ) (genv_of Σ.(declarations)) Γ [d] ->
  forall v γ, satisfies v (global_ext_constraints (Σ, φ)) -> sat_ctx (genv_of Σ.(declarations)) v γ Γ ->
  headok (genv_of Σ.(declarations)) v γ d.(dtype).
Proof.
  intros (_ & _ & tys & _) v γ hv hγ.
  exact (ordinary_fix_headok (Σ, φ) (genv_of Σ.(declarations)) (fun Δ t T => @typing cf gc (Σ, φ) Δ t T) Γ [d] tys v γ hv hγ 0 (le_n _)).
Qed.

Lemma nested_prems_bodies {cf : checker_flags} {gc : GuardChecker} (Σ : global_env) φ Γ d :
  @fix_prems cf gc (Σ, φ) (genv_of Σ.(declarations)) Γ [d] ->
  forall v γ, satisfies v (global_ext_constraints (Σ, φ)) -> sat_ctx (genv_of Σ.(declarations)) v γ Γ ->
  forall l, #|l| = #|[d]| ->
     (forall k, k < #|[d]| -> nth k l ∅ ∈ interp (genv_of Σ.(declarations)) v γ (fdty [d] k)) ->
     forall k, k < #|[d]| ->
     interp (genv_of Σ.(declarations)) v (ctx_env #|[d]| (List.rev l) γ) (fdbody [d] k)
       ∈ interp (genv_of Σ.(declarations)) v γ (fdty [d] k).
Proof.
  intros (_ & _ & _ & bds & _) v γ hv hγ.
  exact (ordinary_fix_bodies (Σ, φ) (genv_of Σ.(declarations)) (fun Δ t T => @typing cf gc (Σ, φ) Δ t T) Γ [d] bds v γ hv hγ).
Qed.


(** ** Run 305: a leaf field of a node of the outer type is a list spine of nodes *)

Lemma node_field_spine {cf : checker_flags} Σ (m : env_model Σ) pre rest kn mdecl
    (hg0 : genv_ok (block_base (genv_of rest) kn mdecl))
    (hnpars : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params))
    (hpar : forall R R' w, tagree (gV (block_base (genv_of rest) kn mdecl) kn mdecl R) w
              (gV (block_base (genv_of rest) kn mdecl) kn mdecl R') w (ptel mdecl))
    (G : valuation -> Prop) (hGc : gclosed G) (hmG : ctor_mono_on (block_base (genv_of rest) kn mdecl) kn mdecl G)
    ind idecl pi pars lst pu' u v A0 k cdecl bs j dcl :
  Σ.(declarations) = pre ++ (kn, InductiveDecl mdecl) :: rest ->
  ~ In kn (map fst pre) ->
  ind.(inductive_mind) = kn -> block_noocc kn mdecl = false ->
  nth_error mdecl.(ind_bodies) ind.(inductive_ind) = Some idecl ->
  Sort.is_propositional idecl.(ind_sort) = false ->
  G (PCUICUnivSubstitutionConv.subst_instance_valuation u v) ->
  vagree (PCUICUnivSubstitutionConv.subst_instance_valuation pi (PCUICUnivSubstitutionConv.subst_instance_valuation u v))
         (PCUICUnivSubstitutionConv.subst_instance_valuation u v) ->
  (forall R, map (interp (gV (block_base (genv_of rest) kn mdecl) kn mdecl R)
                    (PCUICUnivSubstitutionConv.subst_instance_valuation u v) (fun _ => ∅)) pars = A0) ->
  closedn 0 (tInd lst pu' [tInd ind pi pars]) ->
  list_shapedb Σ lst = true ->
  (forall ml, lookup_env Σ lst.(inductive_mind) = Some (InductiveDecl ml) ->
     #|pu'| = #|abstract_instance ml.(ind_universes)|) ->
  nth_error idecl.(ind_ctors) k = Some cdecl -> no_letsb cdecl.(cstr_args) = true ->
  nth_error cdecl.(cstr_args) j = Some dcl ->
  dcl.(decl_type) = tInd lst pu' [tInd ind pi pars] ->
  ctor_val idecl k bs ∈ (genv_of Σ.(declarations)).(g_ind) ind u v A0 ->
  exS (list ZFSet) (fun l => nth (#|cdecl.(cstr_args)| - S j) bs ∅ ≡ spine l ∧
    all_in (fun a => a ∈ (genv_of Σ.(declarations)).(g_ind) ind u v A0) l).
Proof.
  intros hd hpre hkn hb hi hnp hG hv hpars hcl hls hu hk hnl hj ht hx.
  rw (genv_of_ind_block Σ pre rest kn mdecl ind u v A0 hd hpre hkn hb) in hx |- *.
  set w := PCUICUnivSubstitutionConv.subst_instance_valuation u v in hx hG hv hpars |- *.
  set g0 := block_base (genv_of rest) kn mdecl in hx hg0 hpar hmG hpars |- *.
  have hx' := fstS (ZFincomp _ _ _) hx.
  have hΨ := block_lfp_unfold_on g0 kn mdecl hg0 hnpars hpar G hGc hmG w _ _ _ hG (sndS hx').
  unfold blockΨ in hΨ. rw hi in hΨ. destruct hΨ as [_ [_ [hsem _]]].
  unfold ind_sem_v in hsem. destruct (sndS (fstS (ZFincomp _ _ _) hsem)) as [k' [bs' [hxv hf]]].
  destruct (ctor_val_inj_all idecl k k' bs bs' hnp hxv) as [hkk [hbs]]. destruct hkk.
  have hf' := transpS (fun z => ctor_fits _ w mdecl idecl _ _ k z) (sym hbs) hf.
  destruct (leaf_field_spine Σ m pre rest kn mdecl _ w _ _ bs idecl cdecl dcl ind k j lst pu' pi pars
    hd hpre hkn hi hk hnl hj ht ltac:(rw ht; exact hcl) hls hu hf') as [l [hl hall]].
  exists l. refine (mkAndS hl _). refine (all_in_impl _ _ l _ hall). clear hall.
  intros y hy.
  change (y ∈ (gV g0 kn mdecl (block_lfp g0 kn mdecl)).(g_ind) ind pi w (map (interp (gV g0 kn mdecl (block_lfp g0 kn mdecl)) w (fun _ => ∅)) pars)) in hy.
  rw hpars in hy. unfold gV in hy. cbn [g_ind] in hy. rw hkn eqb_refl in hy.
  have hy' := fstS (ZFincomp _ _ _) hy. destruct hy' as [hyb hyl].
  rw (bbnd_vagree mdecl _ _ _ hv) in hyb.
  have hyl' := block_lfp_inv g0 kn mdecl _ _ hv _ _ _ hyl.
  exact (sndS (ZFincomp _ _ _) (mkAndS hyb hyl')).
Qed.


End NestedListSemCore.
