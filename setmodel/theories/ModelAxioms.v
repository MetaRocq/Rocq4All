(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCtxInst PCUICAlphaAdmissible PCUICTelescopeWf.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelInterp ModelSound ModelGlobal
  ModelRelBlock ConsistencySpec.

(** * Axioms in the model

    An axiom, a constant without a body, denotes [∅] ([const_of]), the
    proof of every true proposition.  It is therefore sound when [∅]
    belongs to the interpretation of its type, that is when its type is a
    proposition true in the model ([axiom_valid]). *)

Module ModelAxioms (Import Z : IZFU).
Include ModelRelBlock.ModelRelBlock Z.
Import L.

Set Default Goal Selector "!".

(** The type [T] of an axiom with universe declaration [φ], read in the
    environment [Σr] before it, is a true proposition. *)
Definition axiom_valid {cf : checker_flags} (Σr : global_env) (φ : universes_decl) (T : term) : SProp :=
  forall v, satisfies v (global_ext_constraints (Σr, φ)) ->
    ∅ ∈ interp (genv_of Σr.(declarations)) v (fun _ => ∅) T.

(** The axioms of [decls] have types satisfying [P], each read in the
    declarations before it. *)
Fixpoint axioms_ok (P : global_declarations -> term -> Prop) (decls : global_declarations) : Prop :=
  match decls with
  | [] => True
  | (_, ConstantDecl cb) :: rest => (cb.(cst_body) = None -> P rest cb.(cst_type)) /\ axioms_ok P rest
  | (_, InductiveDecl _) :: rest => axioms_ok P rest
  end.

Lemma axioms_ok_tail P kn d rest : axioms_ok P ((kn, d) :: rest) -> axioms_ok P rest.
Proof. destruct d; cbn; [intros [_ h]; exact h|exact id]. Qed.

Lemma no_axioms_ok univs retro decls :
  no_axioms (mk_global_env univs decls retro) -> axioms_ok (fun _ _ => False) decls.
Proof.
  unfold no_axioms. cbn. induction 1 as [|[kn d] rest hd _ IH]; cbn; [exact I|].
  destruct d as [cb|]; [|exact IH]. split; [|exact IH]. intros e. exact (hd e).
Qed.

Lemma safe_axioms_ok decls :
  safe_axioms_decls decls -> axioms_ok (fun rest T => safe_axiom_type rest T) decls.
Proof.
  induction decls as [|[kn [cb|mdecl]] rest IH]; cbn; [easy| |exact IH].
  intros [h1 h2]. exact (conj h1 (IH h2)).
Qed.


(** ** Generic lemmas *)

(** Takes apart a boolean shape [h : shape x = true] by destructing the
    scrutinees of its matches until only the side conditions are left. *)
Ltac dmatch h :=
  cbv beta iota zeta in h;
  repeat match type of h with
    | context [match ?x with _ => _ end] =>
      destruct x; cbv beta iota zeta in h;
      try discriminate h; try (rewrite ?andb_false_r in h; discriminate h)
    end.

(** A product into propositions contains [∅] when its codomain does at every
    value of its domain. *)
Lemma empty_in_prod g v γ na sA sB A B :
  Sort.is_propositional sB ->
  (forall a, a ∈ interp g v γ A -> ∅ ∈ interp g v (scons a γ) B) ->
  ∅ ∈ interp g v γ (tProd na sA sB A B).
Proof. intros hs h. cbn. rw hs. apply empty_in_propPi. exact h. Qed.

Lemma type_sort_false s : type_sort s -> Sort.is_propositional s = false.
Proof. unfold type_sort. now destruct (Sort.is_propositional s). Qed.

Section Axioms.
Context {cf : checker_flags} (Σr : global_env) (hm : env_model Σr) (wfr : wf Σr).
Local Notation g := (genv_of Σr.(declarations)).

Lemma ind_shaped_inv shape ind :
  ind_shaped shape Σr.(declarations) ind ->
  ∑ mdecl, declared_minductive Σr ind.(inductive_mind) mdecl × (ind.(inductive_ind) = 0) × shape mdecl.
Proof.
  unfold ind_shaped. destruct lookup_global as [[cb|mdecl]|] eqn:hl; try discriminate.
  destruct (inductive_ind ind) eqn:hi; try discriminate.
  intros h. exists mdecl. split; [exact (lookup_global_Some_if_In _ _ _ hl)|]. split; [reflexivity|exact h].
Qed.

Lemma const_shaped_inv shape c :
  const_shaped shape Σr.(declarations) c -> ∑ cb, declared_constant Σr c cb × shape cb.
Proof.
  unfold const_shaped. destruct lookup_global as [[cb|mdecl]|] eqn:hl; try discriminate.
  intros h. exists cb. split; [exact (lookup_global_Some_if_In _ _ _ hl)|exact h].
Qed.

(** The only type of a block. *)
Lemma declared_single ind mdecl idecl idecl' :
  declared_inductive Σr ind mdecl idecl -> mdecl.(ind_bodies) = [idecl'] -> idecl = idecl'.
Proof.
  intros [_ hn] hb. rw hb in hn. destruct (inductive_ind ind) as [|[]]; cbn in hn; congruence.
Qed.

Lemma declared_ind0 ind mdecl idecl :
  declared_minductive Σr ind.(inductive_mind) mdecl -> ind.(inductive_ind) = 0 ->
  mdecl.(ind_bodies) = [idecl] -> declared_inductive Σr ind mdecl idecl.
Proof. intros hdm hi hb. split; [exact hdm|]. now rw hi hb. Qed.

(** A well typed inductive node: its parameters fit the declaration. *)
Lemma ind_node_fit φ Γ ind u args T v γ :
  (Σr, φ) ;;; Γ |- tInd ind u args : T ->
  satisfies v (global_ext_constraints (Σr, φ)) -> sat_ctx g v γ Γ ->
  ∑ mdecl idecl, declared_inductive Σr ind mdecl idecl ×
    consistent_instance_ext (Σr, φ) mdecl.(ind_universes) u ×
    Box (pars_fit g mdecl (subst_instance_valuation u v) (map (interp g v γ) args)).
Proof.
  intros ht hv hγ.
  destruct (@inversion_tInd _ (Σr, φ) wfr _ _ _ _ _ ht) as [mdecl [idecl [_ [hd [hu hinst]]]]].
  exists mdecl, idecl. split; [exact hd|]. split; [exact hu|].
  destruct (sound_in Σr φ Σr hm wfr eq_refl) as [snd _].
  assert (hinst' : ctx_inst (fun Δ t T => ((Σr, φ) ;;; Δ |- t : T) × Pty (Σr, φ) g Δ t T)
                     Γ args (List.rev (ind_telescope mdecl idecl u))).
  { eapply ctx_inst_impl; [exact hinst|]. intros t U h. exact (h, snd _ _ _ h). }
  destruct (ctx_inst_sem _ _ _ _ _ hinst') as [_ [hs]].
  have hcl := em_closed _ hm _ _ _ hd.
  set (av := map (interp g v γ) args). constructor.
  destruct (ind_telescope_split _ (genv_of_ok _) v u mdecl idecl γ av (ic_npars _ _ _ hcl) (hs v γ hv hγ))
    as [hp _].
  have hlen : mdecl.(ind_npars) <= #|av|.
  { unfold av. rw length_map (ctx_inst_length hinst) (ic_npars _ _ _ hcl).
    unfold ind_telescope. rw context_assumptions_rev context_assumptions_subst_instance.
    rw context_assumptions_app. lia. }
  have hpf := params_fit (Σr, φ) _ _ mdecl γ _ (ic_params _ _ _ hcl) hp.
  split; [|exact hpf]. destruct (Nat.leb_spec mdecl.(ind_npars) #|av|); [exact ttS|lia].
Qed.

(** A proof of a proposition of a block is [∅]. *)
Lemma prop_ind_proof ind mdecl idecl u v args x :
  declared_inductive Σr ind mdecl idecl -> idecl.(ind_ctors) <> [] ->
  Sort.is_propositional idecl.(ind_sort) ->
  x ∈ g.(g_ind) ind u v args -> x ≡ ∅.
Proof.
  intros hd hc hp hx.
  destruct (em_sub _ hm ind mdecl idecl u v args x hd (or_introl hc) hx) as [[_ [hx' _]]].
  unfold ind_sem, ind_carrier in hx'. rw hp in hx'. apply ZFincomp in hx'.
  apply in_oneS. exact (fstS hx').
Qed.

(** A constructor of a block of propositions denotes [∅]. *)
Lemma prop_ctor ind k mdecl idecl u v args :
  declared_inductive Σr ind mdecl idecl -> Sort.is_propositional idecl.(ind_sort) ->
  g.(g_ctor) ind k u v args ≡ ∅.
Proof.
  intros hd hp. destruct (em_ctor _ hm ind k mdecl idecl u v args hd) as [h].
  refine (trans h _). unfold ctor_sem, ctor_val. now rw hp.
Qed.

(** *** Equality *)

Lemma eq_shape_inv mdecl :
  eq_shape mdecl ->
  ∑ dx dA idecl cdecl,
    (mdecl.(ind_npars) = 2) × (mdecl.(ind_params) = [dx; dA]) ×
    (dx.(decl_body) = None) × (dA.(decl_body) = None) × (dx.(decl_type) = tRel 0) ×
    (mdecl.(ind_bodies) = [idecl]) × (Sort.is_propositional idecl.(ind_sort)) ×
    (idecl.(ind_ctors) = [cdecl]) × (cdecl.(cstr_args) = []) × (cdecl.(cstr_indices) = [tRel 0]).
Proof.
  intros h. unfold eq_shape in h. dmatch h.
  do 4 eexists. repeat split; try reflexivity. exact h.
Qed.

Lemma eq_proof ind u v args x :
  ind_shaped eq_shape Σr.(declarations) ind -> x ∈ g.(g_ind) ind u v args -> x ≡ ∅.
Proof.
  intros he hx. destruct (ind_shaped_inv _ _ he) as [mdecl [hdm [hi hsh]]].
  destruct (eq_shape_inv _ hsh) as [dx [dA [idecl [cdecl [hn [hp [hbx [hbA [htx [hb [hprop [hc [ha hidx]]]]]]]]]]]]].
  have hd := declared_ind0 _ _ _ hdm hi hb.
  refine (prop_ind_proof ind _ _ u v args x hd _ hprop hx). rw hc. discriminate.
Qed.

Lemma eq_elim ind u v A x y :
  ind_shaped eq_shape Σr.(declarations) ind -> ∅ ∈ g.(g_ind) ind u v [A; x; y] -> x ≡ y.
Proof.
  intros he hx. destruct (ind_shaped_inv _ _ he) as [mdecl [hdm [hi hsh]]].
  destruct (eq_shape_inv _ hsh) as [dx [dA [idecl [cdecl [hn [hp [hbx [hbA [htx [hb [hprop [hc [ha hidx]]]]]]]]]]]]].
  have hd := declared_ind0 _ _ _ hdm hi hb.
  have hinf : ind_informative idecl by (left; rw hc; discriminate).
  destruct (em_sub _ hm _ _ _ u v _ _ hd hinf hx) as [[_ [hx' _]]].
  have hc' := ind_sem_elim g mdecl idecl u v [A; x] [y] ∅ (eq_sym hn) hx'. clear hx'.
  destruct hc' as [k [bs [_ hfit]]].
  unfold ctor_fits in hfit. rw hc in hfit.
  destruct k as [|k]; [|destruct k; destruct hfit].
  destruct hfit as [_ [_ hix]]. cbn in hix.
  unfold cindices, ctel, penv, ptel in hix. rw hidx ha hp in hix. cbn in hix. rw hbA hbx in hix.
  exact (fequal (List.hd ∅) hix).
Qed.

Lemma eq_intro φ Γ ind u a x y T v γ :
  ind_shaped eq_shape Σr.(declarations) ind ->
  (Σr, φ) ;;; Γ |- tInd ind u [a; x; y] : T ->
  satisfies v (global_ext_constraints (Σr, φ)) -> sat_ctx g v γ Γ ->
  interp g v γ x ≡ interp g v γ y -> ∅ ∈ interp g v γ (tInd ind u [a; x; y]).
Proof.
  intros he ht hv hγ exy.
  destruct (ind_node_fit φ Γ ind u _ T v γ ht hv hγ) as [mdecl' [idecl' [hd [hu [hpf]]]]].
  destruct (ind_shaped_inv _ _ he) as [mdecl [hdm [hi hsh]]].
  have e := em_uniq _ hm _ _ _ hdm (proj1 hd). subst mdecl'.
  destruct (eq_shape_inv _ hsh) as [dx [dA [idecl [cdecl [hn [hp [hbx [hbA [htx [hb [hprop [hc [ha hidx]]]]]]]]]]]]].
  have ei := declared_single _ _ _ _ hd hb. subst idecl'.
  have hinf : ind_informative idecl by (left; rw hc; discriminate).
  destruct (em_ind _ hm φ ind _ _ u v _ hd hinf hu hv hpf) as [hind].
  cbn [interp]. refine (transpS (fun X => ∅ ∈ X) (sym hind) _).
  set (A := interp g v γ a). set (X := interp g v γ x). set (Y := interp g v γ y).
  change (map (interp g v γ) [a; x; y]) with ([A; X] ++ [Y]).
  have h := ind_sem_intro g mdecl idecl 0 u v [A; X] [Y] [] (eq_sym hn).
  unfold ctor_sem, ctor_val in h. rw hprop in h. apply h.
  unfold ctor_fits. rw hc. cbn [nth_error]. unfold ctel. rw ha. split; [reflexivity|]. split; [exact ttS|].
  unfold cindices, ctel, penv, ptel. rw hidx hp ha. cbn. rw hbA hbx. cbn.
  exact (fequal (fun z => [z]) exy).
Qed.

(** *** Conjunctions *)

Record two_fields (ta tb : term -> bool) (mdecl : mutual_inductive_body) : Type := {
  tf_dB : context_decl; tf_dA : context_decl; tf_sB : sort; tf_sA : sort;
  tf_idecl : one_inductive_body; tf_cdecl : constructor_body; tf_db : context_decl; tf_da : context_decl;
  tf_npars : mdecl.(ind_npars) = 2;
  tf_params : mdecl.(ind_params) = [tf_dB; tf_dA];
  tf_bB : tf_dB.(decl_body) = None;
  tf_bA : tf_dA.(decl_body) = None;
  tf_tB : tf_dB.(decl_type) = tSort tf_sB;
  tf_tA : tf_dA.(decl_type) = tSort tf_sA;
  tf_pB : Sort.is_propositional tf_sB;
  tf_pA : Sort.is_propositional tf_sA;
  tf_bodies : mdecl.(ind_bodies) = [tf_idecl];
  tf_ctors : tf_idecl.(ind_ctors) = [tf_cdecl];
  tf_args : tf_cdecl.(cstr_args) = [tf_db; tf_da];
  tf_bb : tf_db.(decl_body) = None;
  tf_ba : tf_da.(decl_body) = None;
  tf_ta : ta tf_da.(decl_type);
  tf_tb : tb tf_db.(decl_type) }.

Lemma two_field_inv ta tb mdecl : two_field_shape ta tb mdecl -> two_fields ta tb mdecl.
Proof.
  intros h. unfold two_field_shape in h. dmatch h.
  cbn [forallb] in h. unfold prop_sort in h. rtoProp.
  econstructor; solve [reflexivity|eassumption].
Qed.

(** The constructor of a proposition of [two_field_shape] at parameters
    [X] and [Y] has arguments in the types [a] and [b]. *)
Lemma two_field_elim ta tb ind u v X Y :
  ind_shaped (two_field_shape ta tb) Σr.(declarations) ind -> ∅ ∈ g.(g_ind) ind u v [X; Y] ->
  ∑ a b, ta a × tb b ×
    Box (X ∈ 𝒫 oneS ∧ Y ∈ 𝒫 oneS ∧
         exS ZFSet (fun b0 => b0 ∈ interp g (subst_instance_valuation u v) (scons Y (scons X junk)) a ∧
           exS ZFSet (fun b1 => b1 ∈ interp g (subst_instance_valuation u v) (scons b0 (scons Y (scons X junk))) b))).
Proof.
  intros ha hx. destruct (ind_shaped_inv _ _ ha) as [mdecl [hdm [hi hsh]]].
  destruct (two_field_inv _ _ _ hsh) as [dB dA sB sA idecl cdecl db da hn hp hbB hbA htB htA hpB hpA hb hc hargs hbb hba hta htb].
  exists da.(decl_type), db.(decl_type). split; [exact hta|]. split; [exact htb|].
  have hd := declared_ind0 _ _ _ hdm hi hb.
  have hinf : ind_informative idecl by (left; rw hc; discriminate).
  destruct (em_sub _ hm _ _ _ u v _ _ hd hinf hx) as [hsub].
  constructor. destruct hsub as [hpf [hx' _]].
  have hc' := ind_sem_elim g mdecl idecl u v [X; Y] [] ∅ (eq_sym hn) hx'. clear hx'.
  destruct hc' as [k [bs [_ hfit]]].
  unfold ctor_fits in hfit. rw hc in hfit.
  destruct k as [|k]; [|destruct k; destruct hfit].
  destruct hfit as [_ [hbs _]]. unfold ctel, penv, ptel in hbs. rw hargs hp in hbs. cbn in hbs.
  rw hbA hbB hba hbb in hbs. cbn in hbs.
  destruct hpf as [_ hpf]. unfold ptel in hpf. rw hn hp in hpf. cbn in hpf. rw hbA hbB in hpf. cbn in hpf.
  rw htA htB in hpf. cbn in hpf. rw (interp_sort_prop _ sA hpA) (interp_sort_prop _ sB hpB) in hpf.
  destruct hpf as [hXs [hYs _]]. split; [exact hXs|]. split; [exact hYs|].
  destruct hbs as [h0 [h1 _]]. exists (List.hd ∅ bs). split; [exact h0|]. exists (List.hd ∅ (tl bs)). exact h1.
Qed.

Lemma and_elim ind u v X Y :
  ind_shaped and_shape Σr.(declarations) ind -> ∅ ∈ g.(g_ind) ind u v [X; Y] -> ∅ ∈ X ∧ ∅ ∈ Y.
Proof.
  intros ha hx. destruct (two_field_elim _ _ _ _ _ _ _ ha hx) as [a [b [hta [htb [h]]]]].
  dmatch hta. dmatch htb. destruct h as [hX [hY [b0 [h0 [b1 h1]]]]]. cbn in h0, h1.
  split.
  - exact (transpS (fun z => z ∈ X) (in_prop_empty X b0 hX h0) h0).
  - exact (transpS (fun z => z ∈ Y) (in_prop_empty Y b1 hY h1) h1).
Qed.

Lemma Iff_elim ind u v X Y :
  ind_shaped Iff_shape Σr.(declarations) ind -> ∅ ∈ g.(g_ind) ind u v [X; Y] ->
  (∅ ∈ X -> ∅ ∈ Y) ∧ (∅ ∈ Y -> ∅ ∈ X).
Proof.
  intros ha hx. destruct (two_field_elim _ _ _ _ _ _ _ ha hx) as [a [b [hta [htb [h]]]]].
  dmatch hta. dmatch htb. unfold prop_sort in hta, htb.
  destruct h as [hX [hY [b0 [h0 [b1 h1]]]]]. cbn in h0, h1. rw hta in h0. rw htb in h1.
  split; intros he.
  - exact (propPi_app _ _ _ _ h0 he).
  - exact (propPi_app _ _ _ _ h1 he).
Qed.

(** Rocq's [iff P Q]. *)
Lemma iff_sem c u v P Q :
  const_shaped (iff_shape Σr.(declarations)) Σr.(declarations) c ->
  P ∈ 𝒫 oneS -> Q ∈ 𝒫 oneS ->
  ∅ ∈ app (app (g.(g_const) c u v) P) Q -> (∅ ∈ P -> ∅ ∈ Q) ∧ (∅ ∈ Q -> ∅ ∈ P).
Proof.
  intros hc hP hQ h. destruct (const_shaped_inv _ _ hc) as [cb [hdc hsh]].
  unfold iff_shape in hsh. destruct (cst_body cb) as [b|] eqn:hb; [|discriminate].
  dmatch hsh. cbn [forallb] in hsh. rtoProp.
  destruct (em_body _ hm c cb _ u v (fun _ => ∅) hdc hb) as [e].
  have e' := trans e (interp_subst_instance _ _ _ _ _ (genv_of_ok _)). clear e.
  repeat match goal with h : is_true (prop_sort _) |- _ => unfold prop_sort in h end.
  repeat match goal with h : is_true (type_sort _) |- _ => apply type_sort_false in h end.
  cbn in e'.
  repeat match goal with
  | h : Sort.is_propositional ?s = false |- _ => rewrite h in e'; clear h
  | h : is_true (Sort.is_propositional ?s) |- _ =>
    first [rewrite h in e' | rewrite (interp_sort_prop _ s h) in e']; clear h
  end.
  have h1 := transpS (fun F => ∅ ∈ app (app F P) Q) e' h.
  have h2 := transpS (fun F => ∅ ∈ app F Q) (app_lam _ _ _ hP) h1.
  have h3 := transpS (fun F => ∅ ∈ F) (app_lam _ _ _ hQ) h2. cbn beta in h3.
  match goal with ha : is_true (ind_shaped and_shape _ _) |- _ =>
    destruct (and_elim _ _ _ _ _ ha h3) as [hpq hqp] end.
  split; intros he; [exact (propPi_app _ _ _ _ hpq he)|exact (propPi_app _ _ _ _ hqp he)].
Qed.

End Axioms.

End ModelAxioms.
