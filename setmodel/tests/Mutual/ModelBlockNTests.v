(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.SetModel Require Import GuardShape SupportedSpec SupportedDec.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelNestedMono.

(** * A rose-tree block, nested through a container, in the parallel records
    (run 242, T4; opt-in, [_RocqTests.in])

    The constructor [node : A -> list (rose A) -> rose A] of a block [rose],
    nested through a container [ind_list] of another kernel name, is
    positive in the nested sense ([postel_n]) without the nested-to-mutual
    encoding: its last field is accessible ([acc_nested1]) from the
    container's least-tuple invariant ([container_inv]) and the block's own
    structural occurrence ([acc_of_mpos]). *)
Module ModelBlockNTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedMono.ModelNestedMono Z C.
Import L.
Set Default Goal Selector "!".

Section Rose.
Context (n : nat) (g0 : genv) (kn : kername) (mdecl : mutual_inductive_body)
  (idecl : one_inductive_body).
Context (hat : mdecl_at_i kn mdecl idecl (mkInd kn 0)) (hreal : ind_realargs idecl = 0).
Context (ind_list : inductive) (hl : inductive_mind ind_list <> kn) (ul : Instance.t).
Context (ci : forall v, container_inv n g0 ind_list ul v).

Definition rose_self : term := tInd (mkInd kn 0) (abstract_ind_instance mdecl) [].
Definition rose_field : term := tInd ind_list ul [rose_self].

Lemma rose_self_small bnd (hb : forall j, bnd j ∈ 𝕍 n) v γ X :
  AC.TSp n X -> opT g0 kn bnd v γ rose_self X ∈ 𝕍 n.
Proof.
  intros _. unfold opT, rose_self. cbn [interp gfam g_ind map].
  destruct (inductive_mind (mkInd kn 0) == kn) eqn:e; cbn [inductive_mind] in e.
  - apply (sub_in_univ n _ (bnd 0)); [|exact (hb 0)]. intros x hx. apply ZFincomp in hx. exact (fstS hx).
  - rw eqb_refl in e. discriminate.
Qed.

Lemma rose_field_apos bnd (hb : forall j, bnd j ∈ 𝕍 n) : apos n g0 kn bnd rose_field.
Proof.
  intros v γ. unfold rose_field.
  refine (acc_nested1 n g0 kn bnd ind_list ul v γ rose_self [] (ci v) hl _ (rose_self_small bnd hb v γ) All_nil).
  refine (acc_of_mpos n g0 kn bnd mdecl [] rose_self _ v γ).
  unfold rose_self. apply (mpos_concl _ _ _ [] _ idecl); [cbn; now rw hreal|constructor|exact hat].
Defined.

Definition bn (s : ident) : aname := {| binder_name := nNamed s; binder_relevance := Relevant |}.

Definition rose_ctor_tel (s : sort) : list context_decl :=
  [vass (bn "A") (Sort.super s) (tSort s); vass (bn "x") s (tRel 0); vass (bn "ts") s rose_field].

Lemma rose_postel_n s :
  postel_n kn mdecl 0 n g0 (rose_ctor_tel s) rose_self.
Proof.
  apply ptn_ass with (Γ := []); [reflexivity|apply mpos_closed; reflexivity|].
  apply ptn_ass with (Γ := []); [reflexivity|apply mpos_closed; reflexivity|].
  apply ptn_nest; [reflexivity|exact rose_field_apos|].
  apply (ptn_nil _ _ _ _ _ (empty_ext empty_global_env) []).
  intros ind u args e. inversion e. constructor.
Qed.

(** Run 243: a one-body, one-constructor block whose constructor telescope
    is [rose_ctor_tel s] gets the semantic positivity field [GM.bo_pos]
    (with [g0 := block_base g kn mdecl]) from [rose_postel_n] and the
    bridge premise [nest_bridge]; no nested-to-mutual encoding. *)
Lemma rose_ctor_mono s cdecl
  (hbodies : mdecl.(ind_bodies) = [idecl]) (hctors : idecl.(ind_ctors) = [cdecl])
  (htel : ptel mdecl ++ ctel cdecl = rose_ctor_tel s)
  (hconcl : cstr_concl kn mdecl 0 cdecl = rose_self)
  (hnpars : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params))
  (hb : nest_bridge n g0 kn mdecl) :
  ctor_mono g0 kn mdecl.
Proof.
  apply (ctor_mono_of_postel_n n g0 kn mdecl hnpars hb).
  intros j jd k cd hj hk. rw hbodies in hj.
  destruct j as [|[|j]]; cbn in hj; [|discriminate|discriminate].
  injection hj as <-. rw hctors in hk.
  destruct k as [|[|k]]; cbn in hk; [|discriminate|discriminate].
  injection hk as <-. rw htel hconcl. exact (rose_postel_n s).
Qed.

(** Run 244: the bridge premise of [rose_ctor_mono] is unsatisfiable for a
    container that, like every recursive block of the model
    ([ModelBlockN.rec_block_params]), has values only at parameters of a
    level [m] ([hpar]), that is inhabited at the empty parameter ([hnil],
    e.g. [nil]), when the rose body is not propositional and its level at
    some valuation is [>= m] ([hlvl]; for the real [rose A : Type@{l}]
    over [list : Type@{l} -> Type@{l}], every valuation).  The full family
    makes the rose fibre the whole bound [𝕍 (lvl w' s)], at which the
    container is empty.  So [nest_bridge] / [ctor_mono] over all families
    cannot be discharged; see [design/R244-nested-env.md]. *)
Lemma rose_nest_bridge_false w m y
  (hbodies : mdecl.(ind_bodies) = [idecl])
  (hsort : Sort.is_propositional idecl.(ind_sort) = false)
  (hlvl : m <= lvl (subst_instance_valuation (abstract_ind_instance mdecl) w) idecl.(ind_sort))
  (hpar : forall P z, z ∈ g0.(g_ind) ind_list ul w [P] -> P ∈ 𝕍 m)
  (hnil : forall P, (forall x, x ∈ P -> FalseS) -> y ∈ g0.(g_ind) ind_list ul w [P]) :
  nest_bridge n g0 kn mdecl -> FalseS.
Proof.
  intros hb.
  pose (R0 := fun (_ : valuation) (_ : nat) (_ : list ZFSet) (_ : ZFSet) => FalseS).
  pose (R1 := fun (_ : valuation) (_ : nat) (_ : list ZFSet) (_ : ZFSet) => TrueS).
  assert (hle : vfam_le R0 R1) by (intros w' j a x h; exact ttS).
  pose proof (hb R0 R1 w hle rose_field (fun bnd hbd => rose_field_apos bnd hbd) (fun _ => ∅)) as hs.
  unfold rose_field, rose_self in hs. cbn [interp map gV g_ind inductive_mind inductive_ind] in hs.
  destruct (ind_list.(inductive_mind) == kn) eqn:e; [apply eqb_eq in e; now destruct (hl e)|].
  rw eqb_refl in hs.
  set (w' := subst_instance_valuation (abstract_ind_instance mdecl) w) in *.
  refine (checked_container_not_mono g0 ind_list ul w [] m _ _ y hpar (hnil _ _) _ hs).
  - intros x hx. apply ZFincomp in hx. exact (sndS hx).
  - apply (univ_not_in_le (lvl w' idecl.(ind_sort)) m); [exact hlvl|].
    intros x hx. apply ZFincomp. split; [|exact ttS].
    unfold bbnd. rw hbodies. cbn. rw hsort. exact hx.
Qed.

End Rose.

(** Run 246 (design note R245): bounded positivity for the rose block.  The
    container's level may depend on the valuation; the semantic positivity
    field [ctor_mono] needs a closed invariant bound with small rose fibres. *)
Section RoseB.
Context (g0 : genv) (kn : kername) (mdecl : mutual_inductive_body) (idecl : one_inductive_body).
Context (ind_list : inductive) (hl : inductive_mind ind_list <> kn) (ul : Instance.t).
(** The container's level may depend on the valuation (e.g. [list@{l}] at
    the rose's own level). *)
Context (nc : valuation -> nat) (ci : forall v, container_inv (nc v) g0 ind_list ul v).

(** [container_mono] is the generic one of ModelNestedMono (run 248). *)

Let wa (w : valuation) := subst_instance_valuation (abstract_ind_instance mdecl) w.

(** A bound whose rose fibre is small at every valuation. *)
Definition rose_small (B : vfam) : SProp :=
  forall w, fib (bbnd mdecl (wa w)) (B (wa w)) 0 [] ∈ 𝕍 (nc w).

Lemma rose_field_mono B R R' w γ : rose_small B -> vfam_le R R' -> vfam_le R' B ->
  interp (gV g0 kn mdecl R) w γ (rose_field kn mdecl ind_list ul) ⊂ interp (gV g0 kn mdecl R') w γ (rose_field kn mdecl ind_list ul).
Proof.
  intros hB hR hRB. unfold rose_field, rose_self. cbn [interp map gV g_ind inductive_mind inductive_ind].
  destruct (ind_list.(inductive_mind) == kn) eqn:e; [apply eqb_eq in e; now destruct (hl e)|].
  rw eqb_refl. fold (wa w).
  assert (h' : fib (bbnd mdecl (wa w)) (R' (wa w)) 0 [] ∈ 𝕍 (nc w)).
  { apply (sub_in_univ (nc w) _ _ (fib_mono _ _ _ _ _ (hRB (wa w))) (hB w)). }
  assert (h : fib (bbnd mdecl (wa w)) (R (wa w)) 0 [] ∈ 𝕍 (nc w)).
  { apply (sub_in_univ (nc w) _ _ (fib_mono _ _ _ _ _ (hR (wa w))) h'). }
  exact (container_mono _ _ _ _ _ (ci w) _ _ [] h h' (fib_mono _ _ _ _ _ (hR (wa w)))).
Qed.

Section Ctor.
Context (s : sort) (cdecl : constructor_body)
  (hbodies : mdecl.(ind_bodies) = [idecl]) (hctors : idecl.(ind_ctors) = [cdecl])
  (htel : ptel mdecl ++ ctel cdecl = rose_ctor_tel kn mdecl ind_list ul s)
  (hconcl : cstr_concl kn mdecl 0 cdecl = rose_self kn mdecl)
  (hnpars : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params)).

Lemma rose_tel_mono_below B : rose_small B -> tel_mono_below g0 kn mdecl B.
Proof.
  intros hB R R' w j jd k cd hR hRB hj hk ind u l he γ bs.
  rw hbodies in hj. destruct j as [|[|j]]; cbn in hj; [|discriminate|discriminate].
  injection hj as <-. rw hctors in hk.
  destruct k as [|[|k]]; cbn in hk; [|discriminate|discriminate].
  injection hk as <-. rw hconcl in he. unfold rose_self in he. injection he as _ _ <-.
  split; [|reflexivity].
  rw htel. unfold rose_ctor_tel. cbn [tsat decl_body vass].
  intros [h1 [h2 [h3 _]]]. split; [exact h1|split; [exact h2|split; [|exact ttS]]].
  exact (rose_field_mono B R R' w _ hB hR hRB _ h3).
Qed.

Lemma rose_ctor_mono_below B : rose_small B -> ctor_mono_below g0 kn mdecl B.
Proof. intros hB. exact (ctor_mono_below_of_tel g0 kn mdecl hnpars B (rose_tel_mono_below B hB)). Qed.

(** The new [ctor_mono] (the [GM.bo_pos] field) of the rose block, from a
    small closed invariant bound: the remaining premise. *)
Theorem rose_ctor_mono_bounded B :
  vfam_inv B -> vfam_le (blockΨ g0 kn mdecl B) B -> rose_small B -> ctor_mono g0 kn mdecl.
Proof. intros hi hc hs. exact (ctor_mono_intro g0 kn mdecl B hi hc (rose_ctor_mono_below B hs)). Qed.
End Ctor.

(** The R244 counterexample is the full family, which is not small when the
    container's level is at most the rose's: it is excluded by [rose_small]. *)
Lemma rose_full_not_small w
  (hbodies : mdecl.(ind_bodies) = [idecl])
  (hsort : Sort.is_propositional idecl.(ind_sort) = false)
  (hlvl : nc w <= lvl (wa w) idecl.(ind_sort)) :
  rose_small vfam_full -> FalseS.
Proof.
  intros hs. refine (univ_not_in_le (lvl (wa w) idecl.(ind_sort)) (nc w) _ hlvl _ (hs w)).
  intros x hx. apply ZFincomp. split; [|exact ttS].
  unfold bbnd. rw hbodies. cbn. rw hsort. exact hx.
Qed.
(** When the container lives strictly above the rose, the full family is
    small: the remaining premise is discharged and the rose block gets the
    new field outright. *)
Lemma rose_full_small (hbodies : mdecl.(ind_bodies) = [idecl])
  (hlt : forall w, lvl (wa w) idecl.(ind_sort) < nc w) : rose_small vfam_full.
Proof.
  intros w. refine (sub_in_univ (nc w) _ (bbnd mdecl (wa w) 0) _ _).
  - intros x hx. apply ZFincomp in hx. exact (fstS hx).
  - unfold bbnd. rw hbodies. cbn. destruct (Sort.is_propositional (ind_sort idecl)).
    + apply oneS_in_univ.
    + have h := hlt w. refine (univ_le_incl h _ (ZFuniv_hierarchy _)).
Qed.

Theorem rose_ctor_mono_high (s : sort) (cdecl : constructor_body)
  (hbodies : mdecl.(ind_bodies) = [idecl]) (hctors : idecl.(ind_ctors) = [cdecl])
  (htel : ptel mdecl ++ ctel cdecl = rose_ctor_tel kn mdecl ind_list ul s)
  (hconcl : cstr_concl kn mdecl 0 cdecl = rose_self kn mdecl)
  (hnpars : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params))
  (hlt : forall w, lvl (wa w) idecl.(ind_sort) < nc w) : ctor_mono g0 kn mdecl.
Proof.
  refine (rose_ctor_mono_bounded s cdecl hbodies hctors htel hconcl hnpars vfam_full _ _
            (rose_full_small hbodies hlt)).
  - intros w w' _ j args x _. exact ttS.
  - intros w j args x _. exact ttS.
Qed.
End RoseB.

(** The old syntactic route still gives the new field (R245 Q3). *)
Lemma q3_postel g0 kn mdecl
  (hnp : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params))
  (hpos : forall j idecl k cdecl, nth_error mdecl.(ind_bodies) j = Some idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    postel kn mdecl j (ptel mdecl ++ ctel cdecl) (cstr_concl kn mdecl j cdecl)) :
  ctor_mono g0 kn mdecl.
Proof. exact (ctor_mono_of_postel g0 kn mdecl hnp hpos). Qed.

(** The [ModelNestedLawfulSlices] repair, shape-checked: the unbounded
    operator monotonicity of a syntactically positive block. *)
Lemma slices_shape g0 kn md (hnp : md.(ind_npars) = context_assumptions md.(ind_params))
  (hpar : forall R R' w, tagree (gV g0 kn md R) w (gV g0 kn md R') w (ptel md))
  (hpos : forall j idecl k cdecl, nth_error md.(ind_bodies) j = Some idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    postel kn md j (ptel md ++ ctel cdecl) (cstr_concl kn md j cdecl)) R S :
  vfam_inv R -> vfam_inv S -> vfam_le R S ->
  vfam_le (blockΨ g0 kn md R) (blockΨ g0 kn md S).
Proof.
  intros _ _ below. refine (blockΨ_mono_all g0 kn md hnp _ R S _ below).
  - exact hpar.
  - exact (ctor_fits_vmono g0 kn md hnp hpos).
Qed.

(** Run 246 (T2) proved the same-level case by hand (section RoseSL: the
    accessible least tuple [rs_T] as bound).  Run 248 (T2) replaced it by the
    generic [nested_ctor_mono] of ModelNestedMono; see [rose_hmono] below. *)

(** ** Run 247, T1: the container invariant of the real [list]

    [list (A : Type@{1}) : Type@{1}] with [nil] and [cons a l], declared
    under its own kernel name.  Since run 248 its container invariant
    [list_container_inv] is an instance of the generic [container_inv_gen]
    ([ModelContainerGen]): no hand-built operator or agreement proof. *)
Definition list_kn : kername := (MPfile ["SetModelR247"], "list").
Definition list_ind : inductive := mkInd list_kn 0.
Definition list_tA : term := tSort Sort.type1.
Definition list_nil : constructor_body :=
  {| cstr_name := "nil"; cstr_args := []; cstr_indices := []; cstr_type := list_tA; cstr_arity := 0 |}.
Definition list_cons : constructor_body :=
  {| cstr_name := "cons";
     cstr_args := [vass (bn "l") Sort.type1 (tInd list_ind [] [tRel 1]); vass (bn "a") Sort.type1 (tRel 0)];
     cstr_indices := []; cstr_type := list_tA; cstr_arity := 2 |}.
Definition list_body : one_inductive_body :=
  {| ind_name := "list"; ind_indices := []; ind_sort := Sort.type1;
     ind_type := tProd (bn "A") (Sort.super Sort.type1) (Sort.super Sort.type1) list_tA list_tA;
     ind_type_sort := Sort.super (Sort.super Sort.type1); ind_kelim := Some IntoAny;
     ind_ctors := [list_nil; list_cons]; ind_projs := []; ind_relevance := Relevant |}.
Definition list_mdecl : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 1; ind_npars_rec := 1;
     ind_params := [vass (bn "A") (Sort.super Sort.type1) list_tA];
     ind_bodies := [list_body]; ind_universes := Monomorphic_ctx; ind_variance := None |}.


(** The parameter [A] of [list], and the side conditions of the generic
    container invariant [container_inv_gen] (run 248, T1).  The joint
    operator, its accessibility and its agreement with the block's own
    operator all come from the telescopes. *)
Definition list_dP : context_decl := vass (bn "A") (Sort.super Sort.type1) list_tA.

Lemma list_hbodies j idecl : nth_error list_mdecl.(ind_bodies) j = Some idecl ->
  body_ok list_kn list_mdecl 0 idecl.
Proof. destruct j as [|j]; [|destruct j; discriminate]. intros h. injection h as <-. vm_compute. reflexivity. Qed.

Lemma list_hlvl w j idecl : nth_error list_mdecl.(ind_bodies) j = Some idecl -> lvl w idecl.(ind_sort) = 1.
Proof. destruct j as [|j]; [|destruct j; discriminate]. intros h. injection h as <-. reflexivity. Qed.
Section ListBlock.
Context (gb : genv).

Lemma list_hnpars : list_mdecl.(ind_npars) = context_assumptions list_mdecl.(ind_params).
Proof. reflexivity. Qed.

Lemma list_hpar R R' w : tagree (gV gb list_kn list_mdecl R) w (gV gb list_kn list_mdecl R') w (ptel list_mdecl).
Proof. cbn. split; [intros γ; reflexivity|exact ttS]. Qed.

Lemma list_hpos j idecl k cdecl : nth_error list_mdecl.(ind_bodies) j = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some cdecl ->
  postel list_kn list_mdecl j (ptel list_mdecl ++ ctel cdecl) (cstr_concl list_kn list_mdecl j cdecl).
Proof.
  intros hj hk. destruct j as [|j]; [|cbn in hj; destruct j; discriminate].
  cbn in hj. injection hj as <-. destruct k as [|[|k]]; cbn in hk; [| |destruct k; discriminate];
    injection hk as <-.
  - apply pt_ass with (Γ := []); [reflexivity|apply mpos_closed; reflexivity|].
    apply (pt_nil _ _ _ (empty_ext empty_global_env) [vass (bn "A") Sort.type1 list_tA]).
    intros ind u args e. injection e as _ _ <-. repeat constructor.
  - apply pt_ass with (Γ := []); [reflexivity|apply mpos_closed; reflexivity|].
    apply pt_ass with (Γ := []); [reflexivity|apply mpos_closed; reflexivity|].
    apply pt_ass with (Γ := []); [reflexivity|refine (mpos_concl list_kn list_mdecl _ [tRel 1] list_ind list_body eq_refl _ _); [repeat constructor|split; reflexivity]|].
    apply (pt_nil _ _ _ (empty_ext empty_global_env) (repeat (vass (bn "A") Sort.type1 list_tA) 3)).
    intros ind u args e. injection e as _ _ <-. repeat constructor.
Qed.

Lemma list_hmono : ctor_mono gb list_kn list_mdecl.
Proof. exact (ctor_mono_of_postel gb list_kn list_mdecl list_hnpars list_hpos). Qed.

Lemma list_hΨ R S : vfam_inv R -> vfam_inv S -> vfam_le R S ->
  vfam_le (blockΨ gb list_kn list_mdecl R) (blockΨ gb list_kn list_mdecl S).
Proof.
  intros _ _ below. exact (blockΨ_mono_all gb list_kn list_mdecl list_hnpars list_hpar R S
    (ctor_fits_vmono gb list_kn list_mdecl list_hnpars list_hpos) below).
Qed.

Context (hgb : genv_ok gb).

Lemma list_hPin w P : P ∈ 𝕍 1 -> P ∈ interp gb w junk list_dP.(decl_type).
Proof. intros h. exact h. Qed.

Lemma list_hPout w P : P ∈ interp gb w junk list_dP.(decl_type) -> P ∈ 𝕍 1.
Proof. intros h. exact h. Qed.

Lemma list_hfs w j idecl k cdecl i d γ : nth_error list_mdecl.(ind_bodies) j = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some cdecl -> nth_error (ctel cdecl) i = Some d ->
  is_par (0 + i) d.(decl_type) = false -> rview list_kn list_mdecl (0 + i) d.(decl_type) = None ->
  interp gb w γ d.(decl_type) ∈ 𝕍 1.
Proof.
  intros hj hk hi hp hr.
  destruct j as [|j]; [|destruct j; discriminate]. injection hj as <-.
  destruct k as [|[|k]]; [| |destruct k; discriminate]; injection hk as <-;
    destruct i as [|[|i]]; cbn in hi; try discriminate; try (destruct i; discriminate);
    injection hi as <-; vm_compute in hp, hr; discriminate.
Qed.

(** The container invariant of [list], by the generic theorem. *)
Theorem list_container_inv_gen (g : genv) u v
  (heq : forall args, g.(g_ind) list_ind u v args ≡
     fib (bbnd list_mdecl (subst_instance_valuation u v))
         (block_lfp gb list_kn list_mdecl (subst_instance_valuation u v)) 0 args) :
  container_inv 1 g list_ind u v.
Proof.
  exact (container_inv_gen gb list_kn list_mdecl 0 [] hgb (fun _ => 1) list_dP eq_refl eq_refl eq_refl
    eq_refl eq_refl eq_refl list_hbodies list_hPin list_hPout list_hlvl list_hfs list_hnpars list_hpar
    list_hmono list_hΨ (fun _ _ _ => eq_refl) (fun _ => eq_refl) g list_ind 0 u v heq).
Qed.

Lemma list_fib_small w P idx : P ∈ 𝕍 1 ->
  fib (bbnd list_mdecl w) (block_lfp gb list_kn list_mdecl w) 0 (P :: idx) ∈ 𝕍 1.
Proof.
  exact (fib_lfp_small_gen gb list_kn list_mdecl 0 [] hgb (fun _ => 1) list_dP eq_refl eq_refl eq_refl
    eq_refl eq_refl eq_refl list_hbodies list_hPin list_hPout list_hlvl list_hfs list_hnpars list_hpar
    list_hmono list_hΨ (fun _ _ _ => eq_refl) (fun _ => eq_refl) w 0 P idx).
Qed.
End ListBlock.


Definition list_env_g : genv := genv_of [(list_kn, InductiveDecl list_mdecl)].

(** The container invariant of [list] in the environment that declares it. *)
Theorem list_container_inv u v : container_inv 1 list_env_g list_ind u v.
Proof.
  apply (list_container_inv_gen (block_base (genv_of []) list_kn list_mdecl) (block_base_ok _ _ _ (genv_of_ok []))).
  intros args. reflexivity.
Qed.

(** * Run 247, T2: the [block_ok] of [list] and of [rose] nested through [list]

    Concrete monomorphic declarations: [list (A : Type@{1}) : Type@{1}] and
    [rose : Type@{1}] with [node (A : Type@{0}) (x : A) (ts : list rose)].
    [rose_hmono] is the generic [nested_ctor_mono] (run 248) with [rose_ci]
    from the generic container invariant; every [block_ok] field is proved
    directly (no typing derivation, no [plain_decl]). *)


Definition r_univs : ContextSet.t := ContextSet.empty.
Lemma list_supported : supported_decl list_kn list_mdecl.
Proof. apply supported_declb_spec. vm_compute. reflexivity. Qed.

Definition list_Σr : global_env := mk_global_env r_univs [] Retroknowledge.empty.
Definition list_g : genv := genv_of [].

Lemma list_lfp_small w A idx : A ∈ 𝕍 1 ->
  fib (bbnd list_mdecl w) (block_lfp (block_base list_g list_kn list_mdecl) list_kn list_mdecl w) 0 (A :: idx) ∈ 𝕍 1.
Proof.
  exact (list_fib_small (block_base list_g list_kn list_mdecl) (block_base_ok _ _ _ (genv_of_ok [])) w A idx).
Qed.

Lemma list_step_small v A : A ∈ 𝕍 1 -> g_ind (block_step list_g list_kn list_mdecl) list_ind [] v [A] ∈ 𝕍 1.
Proof. intros hA. exact (list_lfp_small _ A [] hA). Qed.

Lemma list_bo_small {cf : checker_flags} i idecl k cdecl v pv : nth_error list_mdecl.(ind_bodies) i = Some idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    Sort.is_propositional idecl.(ind_sort) = false ->
    #|pv| = context_assumptions list_mdecl.(ind_params) ->
    tsat (block_step list_g list_kn list_mdecl) v (ptel list_mdecl) junk pv ->
    Box (tsmall (block_step list_g list_kn list_mdecl) v (lvl v idecl.(ind_sort)) (ctel cdecl)
           (penv (block_step list_g list_kn list_mdecl) v list_mdecl pv)).
Proof.
  intros hi hk hs hl hp. destruct i as [|i]; [|destruct i; discriminate]. cbn in hi. injection hi as <-.
  destruct k as [|[|k]]; cbn in hk; [| |destruct k; discriminate]; injection hk as <-.
  - constructor. exact ttS.
  - constructor. destruct pv as [|A [|? ?]]; cbn in hl; try discriminate.
    cbn in hp. destruct hp as [hA _]. cbn -[block_step]. split; [exact hA|]. intros a _.
    split; [exact (list_step_small v A hA)|]. intros; exact ttS.
Qed.
Lemma r_udecl_mono : on_udecl r_univs Monomorphic_ctx.
Proof.
  split; [|split].
  - intros l hl. cbn in hl. apply LevelSet.empty_spec in hl. destruct hl.
  - intros c hc. cbn in hc. apply UnivConstraintSet.empty_spec in hc. destruct hc.
  - exists {| valuation_mono := fun _ => 1%positive; valuation_poly := fun _ => 0 |}.
    intros c hc. cbn in hc. apply UnivConstraintSet.union_spec in hc.
    destruct hc as [hc|hc]; apply UnivConstraintSet.empty_spec in hc; destruct hc.
Qed.

Ltac one_body hi := let i := match type of hi with nth_error _ ?i = _ => i end in
  destruct i as [|i]; [|destruct i; discriminate]; cbn in hi; injection hi as <-.

Definition list_block_ok {cf : checker_flags} : GM.block_ok list_Σr list_g list_kn list_mdecl.
Proof.
  constructor.
  - exact r_udecl_mono.
  - reflexivity.
  - intros i idecl hi. one_body hi. constructor; [reflexivity|reflexivity|].
    repeat constructor.
  - intros i idecl k cdecl v pv hi hk _. exact (list_bo_small i idecl k cdecl v pv hi hk).
  - intros i idecl s k cdecl hi. one_body hi. discriminate.
  - intros i idecl s cdecl v pv bs hi. one_body hi. discriminate.
  - intros i idecl hi. one_body hi. discriminate.
  - exact (list_hmono _).
  - intros i idecl hi. one_body hi. intros h; now destruct h.
  - intros i idecl cdecl v pv bs hi. one_body hi. intros h; now destruct h.
  - intros i idecl k cdecl q dd Δd ind' u' args' s' hi hk hq hb hd hm. one_body hi.
    destruct k as [|[|k]]; cbn in hk; [| |destruct k; discriminate]; injection hk as <-.
    + destruct q; discriminate.
    + destruct q as [|[|q]]; cbn in hq; [| |destruct q; discriminate]; injection hq as <-;
        cbn in hd; inversion hd; subst.
      split; [reflexivity|split; reflexivity].
  - intros i idecl hi. one_body hi. reflexivity.
  - intros i idecl k cdecl v pv bs hi. one_body hi. intros. constructor. exact ttS.
  - intros vr i idecl u u' v v' args hv. discriminate.
Qed.
Definition rose_kn : kername := (MPfile ["SetModelR247"], "rose").
Definition rose_ind : inductive := mkInd rose_kn 0.
Definition rose_node : constructor_body :=
  {| cstr_name := "node";
     cstr_args := [vass (bn "ts") Sort.type0 (tInd list_ind [] [tInd rose_ind [] []]);
                   vass (bn "x") Sort.type0 (tRel 0);
                   vass (bn "A") (Sort.super Sort.type0) (tSort Sort.type0)];
     cstr_indices := []; cstr_type := tSort Sort.type1; cstr_arity := 3 |}.
Definition rose_body : one_inductive_body :=
  {| ind_name := "rose"; ind_indices := []; ind_sort := Sort.type1;
     ind_type := tSort Sort.type1; ind_type_sort := Sort.super Sort.type1;
     ind_kelim := Some IntoAny; ind_ctors := [rose_node]; ind_projs := [];
     ind_relevance := Relevant |}.
Definition rose_mdecl : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 0; ind_npars_rec := 0; ind_params := [];
     ind_bodies := [rose_body]; ind_universes := Monomorphic_ctx; ind_variance := None |}.

Definition rose_Σr : global_env := mk_global_env r_univs [(list_kn, InductiveDecl list_mdecl)] Retroknowledge.empty.
Definition rose_g : genv := genv_of [(list_kn, InductiveDecl list_mdecl)].
Definition rose_g0 : genv := block_base rose_g rose_kn rose_mdecl.
Definition rose_nc : valuation -> nat := fun _ => 1.

Definition rose_ci v : container_inv (rose_nc v) rose_g0 list_ind [] v :=
  list_container_inv_gen (block_base list_g list_kn list_mdecl) (block_base_ok _ _ _ (genv_of_ok [])) rose_g0 [] v (fun args => eqS_refl _).

Lemma rose_hU w : interp_sort w Sort.type0 ∈ 𝕍 (rose_nc w).
Proof. exact (ZFuniv_hierarchy 0). Qed.
Lemma rose_hg0 : genv_ok rose_g0.
Proof. exact (block_base_ok _ _ _ (genv_of_ok _)). Qed.
Lemma rose_hnc w w' : vagree w w' -> rose_nc w = rose_nc w'.
Proof. reflexivity. Qed.

(** Run 248, T2: [rose_hmono] is an instance of the generic [nested_ctor_mono]. *)
Definition rose_cs : list (inductive × Instance.t) := [(list_ind, [])].

Definition rose_cis w k :
  container_inv (rose_nc w) rose_g0 (fst (nth k rose_cs (list_ind, []))) (snd (nth k rose_cs (list_ind, []))) w.
Proof. destruct k as [|[|k]]; exact (rose_ci w). Defined.

Lemma rose_hfs w j idecl k cdecl i d γ :
  nth_error rose_mdecl.(ind_bodies) j = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
  nth_error (ctel cdecl) i = Some d ->
  self_view rose_kn rose_mdecl d.(decl_type) = None -> nest_view rose_kn rose_mdecl rose_cs d.(decl_type) = None ->
  (forall m, γ m ∈ 𝕍 (rose_nc w)) -> interp rose_g0 w γ d.(decl_type) ∈ 𝕍 (rose_nc w).
Proof.
  intros hj hk hi hs hn hγ.
  destruct j as [|j]; [|destruct j; discriminate]. injection hj as <-.
  destruct k as [|k]; [|destruct k; discriminate]. injection hk as <-.
  destruct i as [|[|[|[|i]]]]; vm_compute in hi; try discriminate; injection hi as <-.
  - exact (rose_hU w).
  - exact (hγ 0).
  - vm_compute in hn. discriminate.
Qed.

Lemma rose_hbodies j idecl : nth_error rose_mdecl.(ind_bodies) j = Some idecl ->
  nbody_ok rose_kn rose_mdecl rose_cs idecl = true.
Proof. destruct j as [|j]; [|destruct j; discriminate]. intros [= <-]. vm_compute. reflexivity. Qed.

Lemma rose_hmono : ctor_mono rose_g0 rose_kn rose_mdecl.
Proof.
  exact (nested_ctor_mono rose_g0 rose_kn rose_mdecl rose_cs (list_ind, []) rose_nc rose_cis rose_hfs
           rose_hbodies rose_hg0 rose_hnc (fun _ => eq_refl) eq_refl eq_refl).
Qed.

Lemma rose_lfp_small v :
  fib (bbnd rose_mdecl (subst_instance_valuation [] v)) (block_lfp rose_g0 rose_kn rose_mdecl (subst_instance_valuation [] v)) 0 [] ∈ 𝕍 1.
Proof.
  exact (nested_lfp_small rose_g0 rose_kn rose_mdecl rose_cs (list_ind, []) rose_nc rose_cis rose_hfs
           rose_hbodies rose_hg0 rose_hnc (fun _ => eq_refl) eq_refl eq_refl v 0).
Qed.
Lemma rose_supported : supported_decl rose_kn rose_mdecl.
Proof. apply supported_declb_spec. vm_compute. reflexivity. Qed.

Lemma rose_bo_small i idecl k cdecl v pv : nth_error rose_mdecl.(ind_bodies) i = Some idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    Sort.is_propositional idecl.(ind_sort) = false ->
    #|pv| = context_assumptions rose_mdecl.(ind_params) ->
    tsat (block_step rose_g rose_kn rose_mdecl) v (ptel rose_mdecl) junk pv ->
    Box (tsmall (block_step rose_g rose_kn rose_mdecl) v (lvl v idecl.(ind_sort)) (ctel cdecl)
           (penv (block_step rose_g rose_kn rose_mdecl) v rose_mdecl pv)).
Proof.
  intros hi hk hs hl hp. one_body hi.
  destruct k as [|k]; cbn in hk; [|destruct k; discriminate]; injection hk as <-.
  destruct pv as [|? ?]; cbn in hl; try discriminate.
  constructor. cbn -[block_step]. split; [exact (ZFuniv_hierarchy 0)|]. intros A hA.
  split; [exact (ZFuniv_trans 1 _ _ hA (ZFuniv_hierarchy 0))|]. intros a _.
  split; [|intros; exact ttS].
  exact (list_lfp_small _ _ [] (rose_lfp_small v)).
Qed.

Definition rose_block_ok {cf : checker_flags} : GM.block_ok rose_Σr rose_g rose_kn rose_mdecl.
Proof.
  constructor.
  - exact r_udecl_mono.
  - reflexivity.
  - intros i idecl hi. one_body hi. constructor; [reflexivity|reflexivity|].
    repeat constructor.
  - intros i idecl k cdecl v pv hi hk _. exact (rose_bo_small i idecl k cdecl v pv hi hk).
  - intros i idecl s k cdecl hi. one_body hi. discriminate.
  - intros i idecl s cdecl v pv bs hi. one_body hi. discriminate.
  - intros i idecl hi. one_body hi. discriminate.
  - exact rose_hmono.
  - intros i idecl hi. one_body hi. intros h; now destruct h.
  - intros i idecl cdecl v pv bs hi. one_body hi. intros h; now destruct h.
  - intros i idecl k cdecl q dd Δd ind' u' args' s' hi hk hq hb hd hm. one_body hi.
    destruct k as [|k]; cbn in hk; [|destruct k; discriminate]; injection hk as <-.
    destruct q as [|[|[|q]]]; cbn in hq; [| | |destruct q; discriminate]; injection hq as <-;
      cbn in hd; inversion hd; subst; discriminate.
  - intros i idecl hi. one_body hi. reflexivity.
  - intros i idecl k cdecl v pv bs hi. one_body hi. intros. constructor. exact ttS.
  - intros vr i idecl u u' v v' args hv. discriminate.
Qed.

(** * Run 247, T3: [env_model] of the environment [list; rose]

    Two applications of [env_model_cons] from the empty environment.  The
    premise [wf Σ0] of [env_model_cons] is discharged for the empty global
    environment with no universe constraints; the typeclass instances stay
    as theorem arguments. *)

Definition r_Σ0 : global_env := mk_global_env r_univs [] Retroknowledge.empty.

Lemma r_Σ0_wf {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} : wf r_Σ0.
Proof.
  split; [|constructor]. constructor. split; [|split].
  - intros c hc. cbn in hc. apply UnivConstraintSet.empty_spec in hc. destruct hc.
  - intros l hl. cbn in hl. unfold global_levels in hl. apply LevelSet.union_spec in hl.
    destruct hl as [hl|hl]; [cbn in hl; apply LevelSet.empty_spec in hl; destruct hl|].
    apply LevelSet.singleton_spec in hl. subst l. reflexivity.
  - exists {| valuation_mono := fun _ => 1%positive; valuation_poly := fun _ => 0 |}. intros c hc. apply UnivConstraintSet.empty_spec in hc. destruct hc.
Qed.

Lemma r_env0 {cf : checker_flags} : env_model (mk_global_env r_univs [] Retroknowledge.empty).
Proof. constructor; try reflexivity; intros *; intros hc; exfalso; first [exact hc|exact (proj1 hc)]. Qed.

Theorem list_env_model {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect} {gsh : GuardShape} :
  env_model (mk_global_env r_univs [(list_kn, InductiveDecl list_mdecl)] Retroknowledge.empty).
Proof.
  refine (env_model_cons r_univs Retroknowledge.empty list_kn (InductiveDecl list_mdecl) [] r_Σ0
            r_Σ0_wf eq_refl _ r_env0 _).
  - constructor.
  - split; [exact list_supported|exact list_block_ok].
Qed.
(** The environment [list; rose]: [rose] is nested through [list] at the
    level of [list] itself, without the nested-to-mutual encoding. *)
Theorem list_rose_env_model {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect} {gsh : GuardShape} :
  env_model (mk_global_env r_univs [(rose_kn, InductiveDecl rose_mdecl); (list_kn, InductiveDecl list_mdecl)]
               Retroknowledge.empty).
Proof.
  refine (env_model_cons r_univs Retroknowledge.empty rose_kn (InductiveDecl rose_mdecl) _ r_Σ0
            r_Σ0_wf eq_refl _ list_env_model _).
  - constructor; [|constructor]. cbn. discriminate.
  - split; [exact rose_supported|exact rose_block_ok].
Qed.

End ModelBlockNTests.
