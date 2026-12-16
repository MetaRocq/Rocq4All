(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification PCUICPositivityDefault.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ConsistencySpec.
From MetaRocq.SetModel Require Import NestedDirectConsistency NestedGuardDirect.
From MetaRocq.SetModel Require Import NestedListGuard ModelSpine.

(** * Semantics of the guard for recursion through [list] (run 294)

    Layer N1: the abstraction lemmas for the calls [f a] that
    [NestedListGuard.calls_only] admits.  The interpretation of such a
    term only depends on the environment through the value of the call
    ([calls_only_interp]), and replacing the calls by the slot of [f]
    holding the value of the call ([NestedListGuard.repl]) does not change
    the interpretation ([repl_interp]). *)

Module NestedListSemCore (Import Z : IZFU) (Import C : ChoiceOp Z).
Include NestedGuardDirect.NestedGuardDirectCore Z C.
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
Lemma list_model_spine {cf : checker_flags} Σ (m : env_model Σ) ind mdecl u v X x :
  list_shapedb Σ ind = true -> lookup_env Σ ind.(inductive_mind) = Some (InductiveDecl mdecl) ->
  #|u| = #|abstract_instance mdecl.(ind_universes)| ->
  x ∈ (genv_of Σ.(declarations)).(g_ind) ind u v [X] ->
  exS (list ZFSet) (fun l => x ≡ spine l ∧ all_in (fun a => a ∈ X) l).
Proof.
  destruct ind as [kn j]. intros hsh hl hu hx. cbn in hl.
  enough (hB : Box (exS (list ZFSet) (fun l => x ≡ spine l ∧ all_in (fun a => a ∈ X) l))) by (destruct hB as [hB]; exact hB).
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
    exS (list ZFSet) (fun l => y ≡ spine l ∧ all_in (fun z => z ∈ nth 0 a ∅) l)).
  refine (em_rec Σ m kn mdecl u v P hd hu _ 0 [X] x hx).
  intros j' idecl k cdecl pv iv bs hj' hk hpv hpt hfit hih.
  rw hbs in hj'. destruct j' as [|[]]; cbn in hj'; try discriminate. injection hj' as <-.
  unfold ctor_fits in hfit. rw hk in hfit. destruct hfit as [hlen [hts _]].
  destruct pv as [|p [|]]; cbn in hpv; try lia.
  unfold ctor_val. rw (negbTE hprop).
  rw hcs in hk. destruct k as [|[|k]]; cbn in hk; [| |destruct k; discriminate]; (have e := f_equal (fun o => match o with Some c => c | None => cdecl end) hk); cbn in e; destruct e; clear hk.
  - rw hcn in hlen. eapply eqS_nat_elim; [exact hlen|]. destruct bs; cbn; [|discriminate]. intros _.
    exists []. exact (mkAndS (eqS_refl _) ttS).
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
    destruct (hrec (transpS (fun z => b1 ∈ (genv_of (declarations Σ)).(g_ind) {| inductive_mind := kn; inductive_ind := 0 |} u v [z]) (sym hp0) hb1')) as [l [e hl']].
    exists (b0 :: l). refine (mkAndS _ _).
    + exact (transpS (fun z => cons_value b0 b1 ≡ cons_value b0 z) e (eqS_refl _)).
    + refine (mkAndS hb0' _). exact (transpS (fun z => all_in (fun a => a ∈ z) l) hp0 hl').
Qed.

End NestedListSemCore.
