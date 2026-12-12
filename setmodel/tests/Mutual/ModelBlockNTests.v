(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.SetModel Require Import GuardShape.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelBlockLfp.

(** * A rose-tree block, nested through a container, in the parallel records
    (run 242, T4; opt-in, [_RocqTests.in])

    The constructor [node : A -> list (rose A) -> rose A] of a block [rose],
    nested through a container [ind_list] of another kernel name, is
    positive in the nested sense ([postel_n]) without the nested-to-mutual
    encoding: its last field is accessible ([acc_nested1]) from the
    container's least-tuple invariant ([container_inv]) and the block's own
    structural occurrence ([acc_of_mpos]). *)
Module ModelBlockNTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelBlockLfp.ModelBlockLfp Z C.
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

(** The container is monotone on small parameters (from its accessibility). *)
Lemma container_mono v P P' : P ∈ 𝕍 (nc v) -> P' ∈ 𝕍 (nc v) -> P ⊂ P' ->
  g0.(g_ind) ind_list ul v [P] ⊂ g0.(g_ind) ind_list ul v [P'].
Proof.
  intros hP hP' hs z hz. set (c := ci v).
  have e := ci_eq _ _ _ _ _ c P [] hP. have e' := ci_eq _ _ _ _ _ c P' [] hP'.
  have hm := AC.AccC_mono _ _ _ _ _ (AC.lfpP_acc _ _ _ _ (ci_hAX _ _ _ _ _ c) (ci_hAY _ _ _ _ _ c)
               _ _ _ _ (ci_maps _ _ _ _ _ c) (ci_acc _ _ _ _ _ c)).
  refine (transpS (fun X => z ∈ X) (sym e') _).
  refine (hm (fun _ => P) (fun _ => P') (fun _ => hP) (fun _ => hP') (fun _ => hs) _ z _).
  exact (transpS (fun X => z ∈ X) e hz).
Qed.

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
  exact (container_mono w _ _ h h' (fib_mono _ _ _ _ _ (hR (wa w)))).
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

End ModelBlockNTests.
