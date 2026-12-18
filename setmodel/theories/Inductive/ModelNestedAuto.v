(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICInduction PCUICTyping PCUICUnivSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelContAuto ModelConstSmall ModelDpi ModelIota ModelWalk ModelPCUICLemmas ModelSatClos.

(** * Run 255, T3: the nested shape of a block from booleans

    A block whose fields are free of it, its own types at the abstract
    instance, or a family container of an earlier block (an entry of
    [cont_env]) applied to a lambda nest ending in the block, has the
    [ctor_mono] and least-tuple smallness the nested shape asks
    ([qnested_ctor_mono], [qnested_lfp_small]), from the boolean
    [nested_okb] and the containers' data [cont_env].

    Not in the hot [Include] chain. *)

Module ModelNestedAuto (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelIota.ModelIota Z C.
Import L.
Set Default Goal Selector "!".

(** ** Universe-closed sorts and terms *)

Lemma lvl_closedu u v s : closedu_sort 0 s -> lvl (subst_instance_valuation u v) s = lvl v s.
Proof.
  intros h. unfold lvl. rw -subst_instance_sort_val'. rw (closedu_subst_instance_univ u s h). reflexivity.
Qed.

Lemma interp_closedu g w γ t : genv_ok g -> closedu 0 t ->
  interp g w γ t ≡ interp g (subst_instance_valuation [] w) γ t.
Proof.
  intros hg h. refine (trans _ (interp_subst_instance g w [] t γ hg)).
  rw (closedu_subst_instance [] t h). reflexivity.
Qed.

Lemma pushl_len l γ k : pushl l γ (#|l| + k) = γ k.
Proof.
  induction l as [|a l IH] in γ, k |- *; [reflexivity|]. cbn [pushl length].
  rw (_ : S #|l| + k = #|l| + S k); [lia|]. rw IH. reflexivity.
Qed.

Lemma pushl_rev l γ i : i < #|l| -> pushl l γ i = nth i (List.rev l) ∅.
Proof.
  induction l as [|a l IH] in γ, i |- *; cbn [pushl length List.rev]; [lia|]. intros hi.
  destruct (Nat.lt_ge_cases i #|l|) as [h|h].
  - rw (IH _ _ h). rw app_nth1; [rw List.length_rev; exact h|]. reflexivity.
  - assert (e : i = #|l| + 0) by lia. rw e. rw pushl_len. rw app_nth2; rw List.length_rev; [lia|].
    rw (_ : #|l| + 0 - #|l| = 0); [lia|]. reflexivity.
Qed.

(** ** Container entries and their data *)

Record centry := mkCE { ce_kn : kername; ce_md : mutual_inductive_body; ce_p1 : nat; ce_nq : nat; ce_s0 : sort }.

Definition ce_dP (c : centry) : context_decl := famdP c.(ce_md) c.(ce_p1) c.(ce_s0).
Definition ce_doms (c : centry) : list term := pidoms 0 (ce_dP c).(decl_type).

(** Run 322: a container is uniform when no product domain of a field
    ([pviewF] / [qviewF] layer) mentions a parameter before the family slot:
    layer [i] of a field at level [k] only sees the [k - nq] earlier fields
    and the [i] earlier binders of its telescope. *)
Fixpoint unif_dsb (dp : nat) (Ds : list (term * sort)) : bool :=
  match Ds with
  | [] => true
  | (A, _) :: Ds => if wfm (fun _ => true) dp A then unif_dsb (S dp) Ds else false
  end.

(** Run 328: the fields are read through the flagged views ([pviewR true] /
    [qviewR true]), so that a field whose domain is a parameter (rejected by
    the unflagged views) is seen, and the container is non-uniform. *)
Definition unif_fieldb (kn : kername) (md : mutual_inductive_body) (p1 nq k : nat) (t : term) : bool :=
  match pviewR kn md p1 true k t with Some (A, _, _, _) => wfm (fun _ => true) 0 A | None =>
  match qviewR kn md p1 nq true k t with Some (Ds, _) => unif_dsb (k - nq) Ds | None => true end end.

Definition ce_unifb (c : centry) : bool :=
  forallb (fun idecl => forallb (fun cdecl =>
      allj (fun i d => unif_fieldb c.(ce_kn) c.(ce_md) c.(ce_p1) c.(ce_nq) (c.(ce_nq) + i) d.(decl_type)) 0 (ctel cdecl))
    idecl.(ind_ctors)) c.(ce_md).(ind_bodies).

Fixpoint ce_lookup (cs : list centry) (ind : inductive) : option centry :=
  match cs with
  | [] => None
  | c :: cs => if c.(ce_kn) == ind.(inductive_mind) then Some c else ce_lookup cs ind
  end.

Lemma ce_lookup_kn cs ind c : ce_lookup cs ind = Some c -> c.(ce_kn) = ind.(inductive_mind).
Proof.
  induction cs as [|c' cs IH]; cbn; [discriminate|].
  destruct (eqb_spec (ce_kn c') (inductive_mind ind)) as [e|]; [|exact IH]. now intros [= <-].
Qed.

(** What an earlier block declared as a family container provides in a
    later environment [g]: its [ccomp] (with the domains read in the
    environment [co_g] of its declaration), the smallness of its types, and
    the agreement of [g] and [co_g] on its domains. *)
(** Run 262: a [ccompG] from a [ccomp] built under a decidable [P] (the
    data are read in the decided branch). *)
(** Run 262: values of small functions, and small graphs, are small. *)
Lemma app_small n F a : F ∈ 𝕍 n -> app F a ∈ 𝕍 n.
Proof.
  intros hF.
  have h1 : ⋃ F ∈ 𝕍 n := union_in_univ n F hF (fun x hx => ZFuniv_trans _ _ _ hx hF).
  have h2 : ⋃ (⋃ F) ∈ 𝕍 n := union_in_univ n _ h1 (fun x hx => ZFuniv_trans _ _ _ hx h1).
  unfold app. apply union_in_univ; [exact (setComp_sorting n h2)|].
  intros b hb. apply ZFincomp in hb. exact (ZFuniv_trans _ _ _ (fstS hb) h2).
Qed.

Lemma lam_small n A f : A ∈ 𝕍 n -> (∀ a ∈ A, f a ∈ 𝕍 n) -> lam A f ∈ 𝕍 n.
Proof.
  intros hA hf. exact (repl_in_univ n A (fun x => ⟨ x ; f x ⟩) hA
    (fun a ha => setMkPair_sorting (ZFuniv_trans _ _ _ ha hA) (hf a ha))).
Qed.

Lemma interp_strip_up0 g v γ t : interp g v γ (strip_up t) = interp g v γ t.
Proof. induction t; try reflexivity. exact IHt. Qed.

Definition ccompG_dec {P Q : Prop} {n C mk} (d : sumbool P (~ P)) (hQ : Q -> P) (f : P -> ccomp n C mk) :
    ccompG Q n C mk :=
  match d with
  | left h => ccompG_of (f h)
  | right hn =>
    {| cg_A := ∅; cg_B := fun _ _ => ∅; cg_g := fun _ _ _ => ∅;
       cg_hA := fun q => match hn (hQ q) with end; cg_acc := fun q => match hn (hQ q) with end;
       cg_small := fun q => match hn (hQ q) with end |}
  end.

(** The composition data of [cc_compB]/[cc_compG], read from the data of a
    [ccompG]; [cc_compB (ccomp_at c q)] is [cg_compB c] by conversion. *)
Definition cg_compB {Q n C mk} (c : ccompG Q n C mk) (idx : list ZFSet) (B2 : ZFSet -> ZFSet -> ZFSet)
    (g2 : ZFSet -> ZFSet -> ZFSet -> ZFSet) (x : ZFSet) : ZFSet :=
  AC.dpairs (cg_B c idx x) (fun a => B2 (pfst (cg_g c idx x a)) (psnd (cg_g c idx x a))).

Definition cg_compG {Q n C mk} (c : ccompG Q n C mk) (idx : list ZFSet) (B2 : ZFSet -> ZFSet -> ZFSet)
    (g2 : ZFSet -> ZFSet -> ZFSet -> ZFSet) (x p : ZFSet) : ZFSet :=
  g2 (pfst (cg_g c idx x (pfst p))) (psnd (cg_g c idx x (pfst p))) (psnd p).

(** Run 262: the guard of a container's composition: its sort is below the
    leaf sort of its family parameter's type (the family built from small
    values must have that type). *)
Definition cleaf (c : centry) (v : valuation) : Prop :=
  lvl v c.(ce_s0) <= lvl v (famsL c.(ce_md) c.(ce_p1) c.(ce_s0)).

Record cont_ok (G : valuation -> Prop) (g : genv) (c : centry) : Type := {
  co_g : genv;
  co_cc : forall j u v,
    ccompG (G (subst_instance_valuation u v) /\ cleaf c (subst_instance_valuation u v) /\ ce_unifb c = true)
      (lvl (subst_instance_valuation u v) c.(ce_s0)) (g.(g_ind) (mkInd c.(ce_kn) j) u v)
      (mkfamN c.(ce_p1) (famDs co_g c.(ce_md) c.(ce_p1) c.(ce_s0) (subst_instance_valuation u v)) enc);
  (** Run 322: the composition data on the fibre of a fixed prefix [q0] of
      small parameters before the family slot. *)
  co_ccq : forall j u v q0,
    ccompG (G (subst_instance_valuation u v) /\ cleaf c (subst_instance_valuation u v) /\ #|q0| = c.(ce_p1) /\
        (forall i, Box (nth i q0 ∅ ∈ 𝕍 (lvl (subst_instance_valuation u v) c.(ce_s0)))))
      (lvl (subst_instance_valuation u v) c.(ce_s0)) (g.(g_ind) (mkInd c.(ce_kn) j) u v)
      (fun F idx' => mkfamN c.(ce_p1) (famDs co_g c.(ce_md) c.(ce_p1) c.(ce_s0) (subst_instance_valuation u v)) enc F (q0 ++ idx'));
  co_small : forall j u w Pv idx, G (subst_instance_valuation u w) ->
    g.(g_ind) (mkInd c.(ce_kn) j) u w (insF c.(ce_p1) Pv idx) ∈ 𝕍 (lvl (subst_instance_valuation u w) c.(ce_s0));
  co_doms : forall v γ d, In d (ce_doms c) -> interp g v γ d ≡ interp co_g v γ d }.
Arguments co_g {G g c}.
Arguments co_cc {G g c}.
Arguments co_ccq {G g c}.
Arguments co_small {G g c}.
Arguments co_doms {G g c}.

Fixpoint cont_env (G : valuation -> Prop) (g : genv) (cs : list centry) : Type :=
  match cs with
  | [] => unit
  | c :: cs => cont_ok G g c * cont_env G g cs
  end.

(** Run 322: the registry data from a composition proved for every
    container (uniform or not): [co_cc] by weakening, [co_ccq] by
    restriction to the prefix. *)
Definition mk_cont_ok (G : valuation -> Prop) (g : genv) (c : centry) (cg : genv)
    (cc : forall j u v,
      ccompG (G (subst_instance_valuation u v) /\ cleaf c (subst_instance_valuation u v))
        (lvl (subst_instance_valuation u v) c.(ce_s0)) (g.(g_ind) (mkInd c.(ce_kn) j) u v)
        (mkfamN c.(ce_p1) (famDs cg c.(ce_md) c.(ce_p1) c.(ce_s0) (subst_instance_valuation u v)) enc))
    (sm : forall j u w Pv idx, G (subst_instance_valuation u w) ->
      g.(g_ind) (mkInd c.(ce_kn) j) u w (insF c.(ce_p1) Pv idx) ∈ 𝕍 (lvl (subst_instance_valuation u w) c.(ce_s0)))
    (dm : forall v γ d, In d (ce_doms c) -> interp g v γ d ≡ interp cg v γ d) : cont_ok G g c :=
  {| co_g := cg;
     co_cc := fun j u v => ccompG_weak (fun q => conj (proj1 q) (proj1 (proj2 q))) (cc j u v);
     co_ccq := fun j u v q0 => ccompG_restr q0 (fun q => conj (proj1 q) (proj1 (proj2 q))) (cc j u v);
     co_small := sm; co_doms := dm |}.

(** Run 327 (stage C, S2): use-site accessors of a container. A uniform
    container ([ce_unifb c = true]) is read through [co_cc] exactly as before;
    a non-uniform one through [co_ccq] at the prefix [q0], with the family
    arguments [skipn p1 idx]. [cqok] is what a use site must provide about [q0]. *)
Definition cq0 (g : genv) (w : valuation) (c : centry) (args : list term) : list ZFSet :=
  map (interp g w (fun _ => ∅)) (firstn c.(ce_p1) args).

Definition cqok (c : centry) (w : valuation) (q0 idx : list ZFSet) : Prop :=
  if ce_unifb c then True else
    #|q0| = c.(ce_p1) /\ (forall i, Box (nth i q0 ∅ ∈ 𝕍 (lvl w c.(ce_s0)))) /\ Box (firstn c.(ce_p1) idx ≡ q0).

Section ContUse.
Context {G : valuation -> Prop} {g : genv} {c : centry} (co : cont_ok G g c).

Definition cu_A j u v q0 : ZFSet :=
  if ce_unifb c then cg_A (co_cc co j u v) else cg_A (co_ccq co j u v q0).
Definition cu_B j u v q0 idx : ZFSet -> ZFSet :=
  if ce_unifb c then cg_B (co_cc co j u v) idx else cg_B (co_ccq co j u v q0) (skipn c.(ce_p1) idx).
Definition cu_g j u v q0 idx : ZFSet -> ZFSet -> ZFSet :=
  if ce_unifb c then cg_g (co_cc co j u v) idx else cg_g (co_ccq co j u v q0) (skipn c.(ce_p1) idx).

Definition cu_compB j u v q0 idx (B2 : ZFSet -> ZFSet -> ZFSet) (g2 : ZFSet -> ZFSet -> ZFSet -> ZFSet) (x : ZFSet) : ZFSet :=
  AC.dpairs (cu_B j u v q0 idx x) (fun a => B2 (pfst (cu_g j u v q0 idx x a)) (psnd (cu_g j u v q0 idx x a))).
Definition cu_compG j u v q0 idx (B2 : ZFSet -> ZFSet -> ZFSet) (g2 : ZFSet -> ZFSet -> ZFSet -> ZFSet) (x p : ZFSet) : ZFSet :=
  g2 (pfst (cu_g j u v q0 idx x (pfst p))) (psnd (cu_g j u v q0 idx x (pfst p))) (psnd p).

(** The container at one family index [idx] (constant [mk]). *)
Definition cu_cc j u v q0 idx
  (hG : G (subst_instance_valuation u v) /\ cleaf c (subst_instance_valuation u v))
  (hq : cqok c (subst_instance_valuation u v) q0 idx) :
  ccomp (lvl (subst_instance_valuation u v) c.(ce_s0)) (g.(g_ind) (mkInd c.(ce_kn) j) u v)
    (fun F _ => mkfamN c.(ce_p1) (famDs (co_g co) c.(ce_md) c.(ce_p1) c.(ce_s0) (subst_instance_valuation u v)) enc F idx).
Proof.
  refine {| cc_A := cu_A j u v q0; cc_B := fun _ => cu_B j u v q0 idx; cc_g := fun _ => cu_g j u v q0 idx |};
    revert hq; unfold cqok, cu_A, cu_B, cu_g; generalize (co_cc co j u v); destruct (ce_unifb c) eqn:e; intros cc hq.
  - exact (cg_hA cc (conj (proj1 hG) (conj (proj2 hG) eq_refl))).
  - exact (cg_hA (co_ccq co j u v q0) (conj (proj1 hG) (conj (proj2 hG) (conj (proj1 hq) (proj1 (proj2 hq)))))).
  - intros _. exact (cg_acc cc (conj (proj1 hG) (conj (proj2 hG) eq_refl)) idx).
  - intros _. destruct hq as [hl [hs [hf]]]. revert hl hs. destruct hf. intros hl hs.
    have h := cg_acc (co_ccq co j u v (firstn c.(ce_p1) idx)) (conj (proj1 hG) (conj (proj2 hG) (conj hl hs))) (skipn c.(ce_p1) idx).
    rw firstn_skipn in h. exact h.
  - intros F _. exact (cg_small cc (conj (proj1 hG) (conj (proj2 hG) eq_refl)) F idx).
  - intros F _ hF. destruct hq as [hl [hs [hf]]]. revert hl hs. destruct hf. intros hl hs.
    have h := cg_small (co_ccq co j u v (firstn c.(ce_p1) idx)) (conj (proj1 hG) (conj (proj2 hG) (conj hl hs))) F (skipn c.(ce_p1) idx) hF.
    rw firstn_skipn in h. exact h.
Defined.
End ContUse.

(** Container data on a guard set hold on every smaller set. *)
Definition cont_ok_weak (G G' : valuation -> Prop) (h : forall v, G' v -> G v) g c (co : cont_ok G g c) :
    cont_ok G' g c :=
  {| co_g := co_g co;
     co_cc := fun j u v => ccompG_weak (fun q => conj (h _ (proj1 q)) (proj2 q)) (co_cc co j u v);
     co_ccq := fun j u v q0 => ccompG_weak (fun q => conj (h _ (proj1 q)) (proj2 q)) (co_ccq co j u v q0);
     co_small := fun j u w Pv idx q => co_small co j u w Pv idx (h _ q);
     co_doms := co_doms co |}.

Fixpoint cont_env_weak (G G' : valuation -> Prop) (h : forall v, G' v -> G v) g cs : cont_env G g cs -> cont_env G' g cs :=
  match cs with
  | [] => fun _ => tt
  | c :: cs => fun e => (cont_ok_weak G G' h g c (fst e), cont_env_weak G G' h g cs (snd e))
  end.

Fixpoint ce_get G g cs : cont_env G g cs -> inductive -> option (sigT (cont_ok G g)) :=
  match cs with
  | [] => fun _ _ => None
  | c :: cs => fun h ind => if c.(ce_kn) == ind.(inductive_mind) then Some (existT _ c (fst h)) else ce_get G g cs (snd h) ind
  end.

Lemma ce_get_lookup G g cs h ind c : ce_lookup cs ind = Some c ->
  exists co, ce_get G g cs h ind = Some (existT _ c co).
Proof.
  induction cs as [|c' cs IH]; cbn; [discriminate|].
  destruct (ce_kn c' == inductive_mind ind); [intros [= <-]; now eexists|exact (IH (snd h))].
Qed.

Definition ce_find G g cs (h : cont_env G g cs) ind c : ce_lookup cs ind = Some c -> cont_ok G g c.
Proof.
  induction cs as [|c' cs IH]; cbn; [discriminate|].
  destruct (ce_kn c' == inductive_mind ind); [|exact (IH (snd h))].
  intros e. injection e as e. destruct e. exact (fst h).
Defined.

(** Run 266: a container may be registered at several family positions;
    a use picks the first entry of its name satisfying a check [P]. *)
Fixpoint ce_lookupP (P : centry -> bool) (cs : list centry) (ind : inductive) : option centry :=
  match cs with
  | [] => None
  | c :: cs => if (if c.(ce_kn) == ind.(inductive_mind) then P c else false) then Some c else ce_lookupP P cs ind
  end.

Fixpoint ce_getP (P : centry -> bool) G g cs : cont_env G g cs -> inductive -> option (sigT (cont_ok G g)) :=
  match cs with
  | [] => fun _ _ => None
  | c :: cs => fun h ind =>
    if (if c.(ce_kn) == ind.(inductive_mind) then P c else false) then Some (existT _ c (fst h))
    else ce_getP P G g cs (snd h) ind
  end.

Lemma ce_lookupP_kn P cs ind c : ce_lookupP P cs ind = Some c -> c.(ce_kn) = ind.(inductive_mind) /\ P c.
Proof.
  induction cs as [|c' cs IH]; cbn; [discriminate|].
  destruct (eqb_spec (ce_kn c') (inductive_mind ind)) as [e|]; [|exact IH].
  destruct (P c') eqn:hp; [|exact IH]. intros [= <-]. now split.
Qed.

Lemma ce_getP_lookupP P G g cs h ind c : ce_lookupP P cs ind = Some c ->
  exists co, ce_getP P G g cs h ind = Some (existT _ c co).
Proof.
  induction cs as [|c' cs IH]; cbn; [discriminate|].
  destruct (if ce_kn c' == inductive_mind ind then P c' else false); [intros [= <-]; now eexists|exact (IH (snd h))].
Qed.

(** The smallness oracle given by the container entries, at a sort [s0]. *)
(** Run 262: at the use's instance [u], the container's sort is below [s0]
    under every valuation ([lvl_leb], cumulativity). *)
Definition ce_okb (cs : list centry) (s0 : sort) (ind : inductive) (u : Instance.t) (n : nat) : bool :=
  match ce_lookup cs ind with
  | Some c => if (c.(ce_p1) <? n) then lvl_leb (subst_instance_sort u c.(ce_s0)) s0 else false
  | None => false
  end.

Lemma ce_ok_small G g cs (h : cont_env G g cs) s0 ind u w args : G (subst_instance_valuation u w) ->
  ce_okb cs s0 ind u #|args| -> g.(g_ind) ind u w args ∈ 𝕍 (lvl w s0).
Proof.
  unfold ce_okb. destruct (ce_lookup cs ind) as [c|] eqn:hl; [|discriminate].
  intros hG hb. apply andb_prop in hb as [hp hs]. apply Nat.ltb_lt in hp.
  pose proof (ce_lookup_kn cs ind c hl) as e. pose proof (ce_find G g cs h ind c hl) as co.
  rw -(ins_rm c.(ce_p1) args hp).
  refine (univ_le_incl _ _ _); [exact (lvl_leb_le w _ _ hs)|]. rw lvl_subst_instance.
  destruct ind as [mi j]. cbn in e. subst mi. exact (co_small co j u w _ _ hG).
Qed.

(** The same oracle at a use [tInd ind u args]: the container's level at
    the instance [u] must equal the level of [s0] (for every valuation, by
    [lvl_eqb]); the block sort may contain universe variables. *)
Definition ce_okub (φ : UnivConstraintSet.t) (cs : list centry) (s0 : sort) (ind : inductive) (u : Instance.t) (n : nat) : bool :=
  match ce_lookup cs ind with
  | Some c => if (c.(ce_p1) <? n) then lvl_eqcb φ (subst_instance_sort u c.(ce_s0)) s0 else false
  | None => false
  end.

Lemma ce_oku_small G g cs (h : cont_env G g cs) φ s0 ind u w args : G (subst_instance_valuation u w) ->
  satisfies w φ -> ce_okub φ cs s0 ind u #|args| -> g.(g_ind) ind u w args ∈ 𝕍 (lvl w s0).
Proof.
  unfold ce_okub. destruct (ce_lookup cs ind) as [c|] eqn:hl; [|discriminate].
  intros hG hφ hb. apply andb_prop in hb as [hp hs]. apply Nat.ltb_lt in hp.
  pose proof (ce_lookup_kn cs ind c hl) as e. pose proof (ce_find G g cs h ind c hl) as co.
  rw -(ins_rm c.(ce_p1) args hp).
  rw -(proj1 (lvl_eqcb_spec _ _ _ hs) w hφ) lvl_subst_instance.
  destruct ind as [mi j]. cbn in e. subst mi. exact (co_small co j u w _ _ hG).
Qed.

(** Run 262: equal levels, with each direction checked in the closure of
    [φ] towards its larger side ([clos_cs]). *)
Definition lvl_eqccb (φ : UnivConstraintSet.t) (s t : sort) : bool :=
  if lvl_eqcb φ s t then true else
  if lvl_leqcb (clos_cs φ t) s t then lvl_leqcb (clos_cs φ s) t s else false.

Lemma lvl_eqccb_spec φ s t : lvl_eqccb φ s t -> forall v, satisfies v φ -> lvl v s = lvl v t.
Proof.
  unfold lvl_eqccb. intros h v hv. destruct (lvl_eqcb φ s t) eqn:he.
  - exact (proj1 (lvl_eqcb_spec _ _ _ he) v hv).
  - cbn in h. apply andb_prop in h as [h1 h2].
    have := lvl_leqcb_spec _ _ _ h1 v (clos_cs_sat v φ t hv).
    have := lvl_leqcb_spec _ _ _ h2 v (clos_cs_sat v φ s hv). lia.
Qed.

(** The use of a container [c] at the instance [uc] in a block of sort [s0]:
    its sort is [s0], below the leaf sort of its family type (run 264: [φ]
    itself is tried before its closure, which is costly under [vm_compute]). *)
Definition cuseb (φ : UnivConstraintSet.t) (c : centry) (uc : Instance.t) (s0 : sort) : bool :=
  let σ := subst_instance_sort uc c.(ce_s0) in
  let L := subst_instance_sort uc (famsL c.(ce_md) c.(ce_p1) c.(ce_s0)) in
  if lvl_eqccb φ σ s0 then (if lvl_leqcb φ σ L then true else lvl_leqcb (clos_cs φ L) σ L) else false.

Lemma cuseb_lvl φ c uc s0 v : cuseb φ c uc s0 -> satisfies v φ ->
  lvl v s0 = lvl (subst_instance_valuation uc v) c.(ce_s0).
Proof.
  intros h hv. apply andb_prop in h as [h _]. rw -(lvl_eqccb_spec _ _ _ h v hv). exact (lvl_subst_instance v uc _).
Qed.

Lemma cuseb_leaf φ c uc s0 v : cuseb φ c uc s0 -> satisfies v φ -> cleaf c (subst_instance_valuation uc v).
Proof.
  intros h hv. apply andb_prop in h as [_ h]. unfold cleaf. rw -!lvl_subst_instance.
  destruct (lvl_leqcb φ _ _) eqn:e0 in h.
  - exact (lvl_leqcb_spec _ _ _ e0 v hv).
  - exact (lvl_leqcb_spec _ _ _ h v (clos_cs_sat v φ _ hv)).
Qed.

(** ** Moving container data along environments that agree off a name *)

Definition ccomp_transp n C C' mk (e : forall l, C l ≡ C' l) (cc : ccomp n C mk) : ccomp n C' mk :=
  {| cc_A := cc_A cc; cc_hA := cc_hA cc; cc_B := cc_B cc; cc_g := cc_g cc;
     cc_acc := fun idx => AccR_ext_T n _ _ _ _ _ (fun F _ => e (mk F idx)) (cc_acc cc idx);
     cc_small := fun F idx hF => transpS (fun s => s ∈ 𝕍 n) (e (mk F idx)) (cc_small cc F idx hF) |}.

Definition ccompG_transp Q n C C' mk (e : forall l, C l ≡ C' l) (cc : ccompG Q n C mk) : ccompG Q n C' mk :=
  {| cg_A := cg_A cc; cg_hA := cg_hA cc; cg_B := cg_B cc; cg_g := cg_g cc;
     cg_acc := fun q idx => AccR_ext_T n _ _ _ _ _ (fun F _ => e (mk F idx)) (cg_acc cc q idx);
     cg_small := fun q F idx hF => transpS (fun s => s ∈ 𝕍 n) (e (mk F idx)) (cg_small cc q F idx hF) |}.

Definition ce_freshb (kn : kername) (c : centry) : bool :=
  negb (kn == c.(ce_kn)) && forallb (wfm (fun c => negb (kn == c)) c.(ce_p1)) (ce_doms c).

Lemma agree_ind_ne g g' kn c (hag : genv_agree (fun c => negb (kn == c)) g g') (hk : negb (kn == c.(ce_kn))) :
  forall ind u v args, ind.(inductive_mind) = c.(ce_kn) -> g.(g_ind) ind u v args ≡ g'.(g_ind) ind u v args.
Proof. intros ind u v args e. apply (fstS (sndS hag)). rw e. exact hk. Qed.

Definition cont_ok_transp G g g' kn c
    (hag : genv_agree (fun c => negb (kn == c)) g g') (hf : ce_freshb kn c) (co : cont_ok G g c) : cont_ok G g' c.
Proof.
  pose proof (proj1 (andb_prop _ _ hf)) as hk. pose proof (proj1 (forallb_forall _ _) (proj2 (andb_prop _ _ hf))) as hd.
  pose proof (agree_ind_ne g g' kn c hag hk) as eI.
  refine {| co_g := co_g co |}.
  - intros j u v. exact (ccompG_transp _ _ _ _ _ (fun l => eI (mkInd (ce_kn c) j) u v l eq_refl) (co_cc co j u v)).
  - intros j u v q0. exact (ccompG_transp _ _ _ _ _ (fun l => eI (mkInd (ce_kn c) j) u v l eq_refl) (co_ccq co j u v q0)).
  - intros j u w Pv idx hG. exact (transpS (fun s => s ∈ 𝕍 _) (eI (mkInd (ce_kn c) j) u w _ eq_refl) (co_small co j u w Pv idx hG)).
  - intros v γ d hin. refine (trans (sym (interp_genv g g' v _ d γ _ (hd d hin) hag)) (co_doms co v γ d hin)).
Defined.

Fixpoint cont_env_transp G g g' kn (hag : genv_agree (fun c => negb (kn == c)) g g') cs :
    forallb (ce_freshb kn) cs -> cont_env G g cs -> cont_env G g' cs :=
  match cs with
  | [] => fun _ _ => tt
  | c :: cs => fun hf h =>
    (cont_ok_transp G g g' kn c hag (proj1 (andb_prop _ _ hf)) (fst h),
     cont_env_transp G g g' kn hag cs (proj2 (andb_prop _ _ hf)) (snd h))
  end.

Lemma step_agree_ne g kn d : genv_agree (fun c => negb (kn == c)) g (step_of g kn d).
Proof.
  destruct d as [cb|mdecl]; (split; [|split; [|split]]); cbn; try (intros; reflexivity).
  - intros c u v hc. unfold const_of. now rw (kn_ne _ _ hc).
  - intros ind u v args hc. unfold ind_of. now rw (kn_ne _ _ hc).
  - intros ind k u v args hc. unfold ctor_of. now rw (kn_ne _ _ hc).
  - intros ind k u v pv iv cv hc. unfold branch_of. now rw (kn_ne _ _ hc).
Qed.

Lemma genv_of_step kn d rest : genv_of ((kn, d) :: rest) = step_of (genv_of rest) kn d.
Proof. destruct d; reflexivity. Qed.


(** ** A family container field, generically *)
Section ContField.
Context (g0 : genv) (kn : kername) (mdecl : mutual_inductive_body) (w : valuation).
Context (ic : inductive) (uc : Instance.t) (hic : (inductive_mind ic == kn) = false)
  (l1 l2 : list term) (hl1 : forallb (no_ind_occ kn) l1 = true) (hl2 : forallb (no_ind_occ kn) l2 = true)
  (γ : nat -> ZFSet) (Ds : list ZFSet -> list ZFSet) (Es : list ZFSet)
  (hDs : Ds (map (interp g0 w γ) (l1 ++ l2)) = Es)
  (pk : list ZFSet -> ZFSet) (unpk : ZFSet -> list ZFSet) (hpk : forall l, #|l| = #|Es| -> unpk (pk l) ≡ l)
  (bs : list lbind) (b : term) (hok : Forall (lbind_ok kn) bs) (eD : doms_eq g0 w γ bs Es).

Definition ΨP (X : ZFSet -> ZFSet) (c : ZFSet) : ZFSet := Qop g0 kn mdecl w X (pushs (unpk c) γ) b.

Lemma Qop_famP X :
  Qop g0 kn mdecl w X γ (tInd ic uc (l1 ++ lams bs b :: l2)) ≡
  g0.(g_ind) ic uc w (mkfamN #|l1| Ds pk (ΨP X) (map (interp g0 w γ) (l1 ++ l2))).
Proof.
  refine (trans (Qop_cont g0 kn mdecl w ic uc hic l1 l2 hl1 hl2 γ X _ (fun _ => ∅)
    (fun _ _ => map (interp g0 w γ) l1 ++ Qop g0 kn mdecl w X γ (lams bs b) :: map (interp g0 w γ) l2)
    eq_refl) _).
  apply fequal. unfold mkfamN.
  destruct (firstn_skipn_app (map (interp g0 w γ) l1) (map (interp g0 w γ) l2) #|l1|) as [h1 h2];
    [now rw length_map|].
  assert (e : map (interp g0 w γ) (l1 ++ l2) = map (interp g0 w γ) l1 ++ map (interp g0 w γ) l2) by (apply map_app).
  rw e h1 h2. rw -e. rw hDs.
  refine (fequal (fun z => _ ++ z :: _) _).
  refine (trans (Qop_lams g0 kn mdecl w X γ bs Es b hok eD) _).
  apply lamN_ext. intros l hl. unfold ΨP.
  exact (fequal (fun l => Qop g0 kn mdecl w X (pushs l γ) b) (sym (hpk l hl))).
Qed.

Context (n : nat) (C : list ZFSet -> ZFSet) (eC : forall l, C l ≡ g0.(g_ind) ic uc w l)
  (p : nat) (hp : #|l1| = p) (mk : (ZFSet -> ZFSet) -> list ZFSet -> list ZFSet) (cc : ccomp n C mk)
  (hmk : forall F, mk F (map (interp g0 w γ) (l1 ++ l2)) = mkfamN p Ds pk F (map (interp g0 w γ) (l1 ++ l2))).

Lemma qacc_famP A2 B2 g2 :
  (forall c, AC.AccR n (fun X => ΨP X c) A2 (B2 c) (g2 c)) ->
  (forall c X, AC.TSp n X -> ΨP X c ∈ 𝕍 n) ->
  AC.AccR n (fun X => Qop g0 kn mdecl w X γ (tInd ic uc (l1 ++ lams bs b :: l2)))
    (cc_A cc ⨯ A2) (cc_compB cc (map (interp g0 w γ) (l1 ++ l2)) B2 g2)
    (cc_compG cc (map (interp g0 w γ) (l1 ++ l2)) B2 g2).
Proof.
  intros ha hm. subst p.
  refine (AccR_ext_T n _ _ _ _ _ _ (ccomp_comp cc _ ΨP A2 B2 g2 (fun X hX c => hm c X hX) ha)).
  intros X _. rw hmk. exact (trans (eC _) (sym (Qop_famP X))).
Qed.

Lemma qsmall_famP X : AC.TSp n X -> (forall c, ΨP X c ∈ 𝕍 n) ->
  Qop g0 kn mdecl w X γ (tInd ic uc (l1 ++ lams bs b :: l2)) ∈ 𝕍 n.
Proof.
  intros hX hm. subst p. refine (transpS (fun s => s ∈ 𝕍 n) (trans (eC _) (sym (Qop_famP X))) _).
  have h := cc_small cc (ΨP X) (map (interp g0 w γ) (l1 ++ l2)) hm. rw hmk in h. exact h.
Qed.
End ContField.

(** ** Field classes *)

Fixpoint strip_lams (m : nat) (t : term) : option (list lbind * term) :=
  match m with
  | 0 => Some ([], t)
  | S m =>
    match t with
    | tLambda na sA sB D Bt b =>
      match strip_lams m b with Some (bs, b') => Some ((na, sA, sB, D, Bt) :: bs, b') | None => None end
    | _ => None
    end
  end.

Lemma strip_lams_spec m t bs b : strip_lams m t = Some (bs, b) -> t = lams bs b.
Proof.
  induction m as [|m IH] in t, bs, b |- *; cbn; [now intros [= <- <-]|].
  destruct t; try discriminate. destruct (strip_lams m t3) as [[bs' b']|] eqn:e; [|discriminate].
  intros [= <- <-]. cbn. now rw -(IH _ _ _ e).
Qed.

Lemma nth_map_rev {A} (f : A -> ZFSet) l d i : i < #|l| -> nth i (List.rev (map f l)) ∅ = f (nth i (List.rev l) d).
Proof.
  intros h. rw -map_rev. rw (nth_indep _ ∅ (f d)); [rw length_map List.length_rev; exact h|].
  exact (map_nth f (List.rev l) d i).
Qed.

Lemma padF_self p q : #|q| = p -> padF p q = q.
Proof. intros h. unfold padF. rw h Nat.sub_diag. cbn. rw app_nil_r. apply firstn_all2. lia. Qed.

Section Block.
Context (g0 : genv) (kn : kername) (mdecl : mutual_inductive_body) (cs : list centry)
  (G : valuation -> Prop) (hGc : gclosed G) (hcs : cont_env G g0 cs) (s0 : sort)
  (φ : UnivConstraintSet.t) (bf : kername -> option mutual_inductive_body)
  (cdf : kername -> option constant_body) (cwalk : global_declarations)
  (tyf : term -> bool).

(** Run 261: an earlier block whose types are in the universe of their sort
    in the model of the declarations before the block ([hbsm] below): a
    relevant informative body of a block without local universe
    constraints. *)
Definition bsmallb (md : mutual_inductive_body) (idecl : one_inductive_body) : bool :=
  (if (if negb (Sort.is_propositional idecl.(ind_sort)) then match idecl.(ind_ctors), idecl.(ind_kelim) with [], None => false | _, _ => true end else false) then UnivConstraintSet.is_empty (constraints_of_udecl md.(ind_universes)) else false).

(** Run 260: the level checks hold under the constraints [φ], which hold on
    the guard set ([hGφ] below); a free inductive field may also be an
    earlier recursive block [bf] whose sort is below [s0]: its type lies in
    the bound [bbnd] of that block. *)
Definition bndb (ind : inductive) (u : Instance.t) : bool :=
  match bf ind.(inductive_mind) with
  | Some md =>
    match nth_error md.(ind_bodies) ind.(inductive_ind) with
    | Some idecl => (if (if Sort.is_propositional idecl.(ind_sort) then true else (if negb (block_noocc ind.(inductive_mind) md) then lvl_leqcb φ (Sort.super (subst_instance_sort u idecl.(ind_sort))) s0 else false)) then true else (if bsmallb md idecl then lvl_leqcb φ (subst_instance_sort u idecl.(ind_sort)) s0 else false))
    | None => false
    end
  | None => false
  end.

(** Run 262: a self occurrence may sit under cumulativity coercions
    [tUp], which the interpretation ignores ([interp_strip_up0]). *)
Definition selfb (t : term) : bool :=
  match strip_up t with
  | tInd ind u args => (if (if (inductive_mind ind == kn) then (u == abstract_ind_instance mdecl) else false) then forallb (no_ind_occ kn) args else false)
  | _ => false
  end.

(** Run 261: an earlier monomorphic constant applied to as many arguments
    as its type has products, ending in a sort below [s0]
    ([ModelConstSmall.ctyb]), with its value in its type ([hcf] below). *)
Definition cokb (cb : constant_body) (u : Instance.t) : bool :=
  match cb.(cst_universes) with Monomorphic_ctx => Nat.eqb #|u| 0 | _ => false end.

Definition constb (t : term) : bool :=
  match chead 0 t with
  | Some (c, u, k) =>
    match cdf c with
    | Some cb => (if (if cokb cb u then no_ind_occ kn (subst_instance u cb.(cst_type)) else false) then ctyb φ s0 k (subst_instance u cb.(cst_type)) else false)
    | None => false
    end
  | None => false
  end.

Fixpoint fsmall2b (t : term) : bool :=
  match t with
  | tRel _ => true
  | tSort s => (if negb (Sort.is_propositional s) then (if (Sort.super s == s0) then true else lvl_leqcb φ (Sort.super s) s0) else false)
  | tInd ind u args => (if (if ce_okub φ cs s0 ind u #|args| then forallb fsmall2b args else false) then true else bndb ind u)
  | tConst _ _ => constb t
  (* run 262: an application is small when its head is (the value of a
     small function at any argument is small), e.g. a bound-variable head;
     a λ is small when its domain and body are (no β-reduction). *)
  | tApp _ _ _ _ _ u _ => (if constb t then true else fsmall2b u)
  | tLambda _ _ _ A _ b => (if fsmall2b A then fsmall2b b else false)
  (* run 265: a product of small sets is small, at any level *)
  | tProd _ _ _ A B => (if fsmall2b A then fsmall2b B else false)
  (* run 274: a cumulativity coercion has the value of the lifted type *)
  | tUp _ _ A => fsmall2b A
  | _ => false
  end.

Fixpoint domsb (k : nat) (sb : list term) (bs : list lbind) (ds : list term) : bool :=
  match bs, ds with
  | [], [] => true
  | (_, _, sB, D, _) :: bs, d :: ds =>
    (if (if (if (if (if negb (Sort.is_propositional sB) then no_ind_occ kn D else false) then (D == lift0 k (subst sb 0 d)) else false) then wfm (fun _ => true) #|sb| d else false) then closedu 0 d else false) then domsb (S k) sb bs ds else false)
  | _, _ => false
  end.

(** Run 327 (stage C, S3): the parameter prefix of a non-uniform container
    must be closed and small.  Run 328 (T1): [q1nb] is the per-argument
    oracle, a closed term accepted by [fsmall2b] (sound by [fsmall2b_sound]
    in [cfb_q1_small]). *)
Definition q1nb (t : term) : bool := if wfm (fun _ => true) 0 t then fsmall2b t else false.
Lemma q1nb_closed t : q1nb t -> wfm (fun _ => true) 0 t.
Proof. unfold q1nb. by destruct (wfm (fun _ => true) 0 t). Qed.
Lemma q1nb_small t : q1nb t -> fsmall2b t.
Proof. unfold q1nb. by destruct (wfm (fun _ => true) 0 t). Qed.
Definition q1okb (l : list term) : bool := forallb q1nb l.

Lemma q1okb_closed g v γ γ' l : q1okb l -> map (interp g v γ) l ≡ map (interp g v γ') l.
Proof.
  unfold q1okb. induction l as [|t l IH]; cbn [map forallb]; [intros _; reflexivity|].
  intros h. destruct (andb_prop _ _ h) as [h1 h2]. have hc := q1nb_closed t h1.
  exact (trans (fequal (fun x => x :: map (interp g v γ) l)
    (interp_closed g v 0 t γ γ' (fun _ => true) hc (fun n hn => match Nat.nlt_0_r n hn with end)))
    (fequal (cons (interp g v γ' t)) (IH h2))).
Qed.

(** The container class, read from its entry [c], with the check [inner]
    on the family's body (run 258: [selfb] for a direct use, [contb] for a
    composition of two containers).  Run 264: the level check [cuseb], which
    may compute closures of [φ], comes last (lazy under [vm_compute]). *)
Definition contb_atP (inner : term -> bool) (c : centry) (ic : inductive) (uc : Instance.t) (args : list term) : bool :=
  let p1 := c.(ce_p1) in
  if p1 <? #|args| then
  if negb (inductive_mind ic == kn) then
  if forallb (no_ind_occ kn) (firstn p1 args) then
  if forallb (no_ind_occ kn) (skipn (S p1) args) then
    match strip_lams #|ce_doms c| (nth p1 args (tRel 0)) with
    | Some (bs, b) =>
      if inner b then
      if domsb 0 (List.rev (firstn p1 args)) bs (ce_doms c) then
      if (if ce_unifb c then true else q1okb (firstn p1 args)) then cuseb φ c uc s0 else false else false else false
    | None => false
    end
  else false else false else false else false.

Definition contb_at (c : centry) (ic : inductive) (uc : Instance.t) (args : list term) : bool :=
  contb_atP selfb c ic uc args.

Definition contPb (inner : term -> bool) (t : term) : bool :=
  match t with
  | tInd ic uc args => match ce_lookupP (fun c => contb_atP inner c ic uc args) cs ic with Some _ => true | None => false end
  | _ => false
  end.

Definition contb (t : term) : bool := contPb selfb t.

(** A field [C1 .. (fun .. => C2 .. (fun .. => self) ..) ..]: two registered
    containers composed (run 258, T2). *)
Definition contub (t : term) : bool := contb (strip_up t).
Definition cont2b (t : term) : bool := contPb contub t.

(** Run 265: a free field is small, or its head beta-reduct is
    ([ModelConstSmall.betar_sub0]: the redex denotes a subset of it). *)
Definition freeb (t : term) : bool := (if no_ind_occ kn t then (if fsmall2b t then true else fsmall2b (betar t [] [])) else false).

(** The field classes of run 264. *)
Definition blkb (t : term) : bool := (if (if selfb t then true else contb t) then true else cont2b t).
Definition field0b (t : term) : bool := (if blkb t then true else freeb t).

(** Run 265: one delta-beta step ([ModelConstSmall.dbody]) on a field
    headed by a monomorphic constant whose body is free of the block.  An
    argument is accepted at a sort domain if it is free of the block (its
    membership is read off any element of the field), or if it is a self
    or container occurrence and the block's level is below that sort.
    Run 269: a free argument is also accepted at a free domain.
    Run 270: a block argument may stand at a product domain ([dpig]), and
    the level test allows one intermediate universe ([lvl_leqcb2]). *)
Definition dfreeb (A : term) : bool :=
  if (if no_ind_occ kn A then wfm (fun _ => true) 0 A else false) then fsmall2b A else false.
(** Run 281: [lamify] turns a head application of transparent
    block-free constants into the λ its δ/β reduct is (δ-steps along
    [cwalk], as [ModelWalk.dwalk]) (the arguments
    consumed by the body's λs are checked by [largb], a [dpig] without
    [lamify], so the checks do not recurse); [lstrip] is [strip_lams]
    reading such a head as a λ.  Both are tried only where the syntactic
    form fails. *)
Definition largb (D a : term) : bool :=
  dpig (fun _ => None) (fun s => lvl_leqcb2 φ s0 s) (blkapp selfb dfreeb) dfreeb D a.

(** Run 281: one δ-step at a block-free head constant, the stack consumed
    by [dbodyk] (λ-arguments checked by [largb]). *)
Definition lam1 (t : term) : option (kername * term) :=
  match dstk t [] with
  | Some (c, u, stk) =>
    match cdf c with
    | Some cb =>
      if cokb cb u then
        match cb.(cst_body) with
        | Some b =>
          if no_ind_occ kn (subst_instance u b) then
            match dbodyk largb stk (subst_instance u b) [] with
            | Some t' => Some (c, t')
            | None => None
            end
          else None
        | None => None
        end
      else None
    | None => None
    end
  | None => None
  end.

Definition islam (t : term) : bool := match unupa t with tLambda _ _ _ _ _ _ => true | _ => false end.

(** δ-steps until a λ (through [UpA]), each next head constant looked up
    in the declarations after the previous one (as [ModelWalk.dwalk]). *)
Fixpoint lamw (c : kername) (t : term) (l : global_declarations) : option term :=
  match l with
  | [] => None
  | (k, _) :: l' =>
    if kn_eqf k c then
      if islam t then Some (unupa t) else
      match lam1 t with Some (c', t2) => lamw c' t2 l' | None => None end
    else lamw c t l'
  end.

Definition lamify (t : term) : option term :=
  match lam1 t with Some (c, t1) => lamw c t1 cwalk | None => None end.

(** Run 282: the head λ of [t], or of its [lamify] reduct. *)
Definition islamd (t : term) : option (lbind * term) :=
  match t with tLambda na sA sB D Bt b => Some ((na, sA, sB, D, Bt), b) | _ => None end.

Definition lopen (t : term) : option (lbind * term) :=
  match islamd t with
  | Some r => Some r
  | None => match lamify t with Some t' => islamd t' | None => None end
  end.

Fixpoint lstrip (m : nat) (t : term) : option (list lbind * term) :=
  match m with
  | 0 => Some ([], t)
  | S m =>
    match lopen t with
    | Some (bd, b) => match lstrip m b with Some (bs, b') => Some (bd :: bs, b') | None => None end
    | None => None
    end
  end.

(** Run 282: the type-level check.  A closed block argument at a closed
    domain whose sort-level bodies are accepted by [blkb] or by the
    field check [tyf] of the layer below (stratified at the top,
    [ModelTupleField.tyf0]); closedness makes the environments of the
    traversal small ([dpig_sound_s]). *)
Definition blkF (t : term) : bool := if blkb t then true else tyf t.

Definition dargF (D a : term) : bool :=
  if (if wfm (fun _ => true) 0 a then wfm (fun _ => true) 0 D else false)
  then dpig lamify (fun s => lvl_leqcb2 φ s0 s) (blkapp blkF dfreeb) dfreeb D a else false.

(** Run 283: the relativised check.  A family argument of a δ-step may
    mention one variable of the field's context (the outer [Σ] of
    [on_def_type (λ Γ, lift_typing0 (λ t T, convSpec0 Σ Γ t T))]) provided
    that variable occurs only as the first argument of the block's own
    types ([fpinb]); everything else is as for [dargF].  Its value is then
    that of the closed check at the family shifted by the variable's value
    ([fpin_sim], [Xsh]), so the check is sound at every environment. *)
Fixpoint fpinb (o k : nat) (t : term) {struct t} : bool :=
  match t with
  | tRel n => n <? k
  | tSort _ => true
  | tProd _ _ _ A B => if fpinb o k A then fpinb o (S k) B else false
  | tLambda _ _ _ A _ b => if fpinb o k A then fpinb o (S k) b else false
  | tApp _ _ _ _ _ f a => if fpinb o k f then fpinb o k a else false
  | tConst _ _ => true
  | tInd ind _ args =>
    if inductive_mind ind == kn then
      match args with
      | tRel r :: l => if r =? k + o then forallb (fpinb o k) l else false
      | _ => false
      end
    else forallb (fpinb o k) args
  | tConstruct _ _ _ args => forallb (fpinb o k) args
  | tUp _ _ A => fpinb o k A
  | tUpA _ _ f => fpinb o k f
  | _ => false
  end.

(** The pinned variable: the first argument of the first own type. *)
Fixpoint fpo (k : nat) (t : term) {struct t} : option nat :=
  let fix go (l : list term) : option nat :=
    match l with [] => None | x :: l' => match fpo k x with Some o => Some o | None => go l' end end in
  match t with
  | tProd _ _ _ A B => match fpo k A with Some o => Some o | None => fpo (S k) B end
  | tLambda _ _ _ A _ b => match fpo k A with Some o => Some o | None => fpo (S k) b end
  | tApp _ _ _ _ _ f a => match fpo k f with Some o => Some o | None => fpo k a end
  | tInd ind _ args =>
    if inductive_mind ind == kn then
      match args with tRel r :: _ => if k <=? r then Some (r - k) else None | _ => None end
    else go args
  | tConstruct _ _ _ args => go args
  | tUp _ _ A => fpo k A
  | tUpA _ _ f => fpo k f
  | _ => None
  end.

Definition dargFr (D a : term) : bool :=
  match fpo 0 a with
  | Some o =>
    if fpinb o 0 a then if fpinb o 0 D then
      dpig lamify (fun s => lvl_leqcb2 φ s0 s) (blkapp blkF dfreeb) dfreeb D a
    else false else false
  | None => false
  end.

Definition dargb (D a : term) : bool :=
  if no_ind_occ kn a then match D with tSort _ => true | _ => no_ind_occ kn D end
  else if dpig lamify (fun s => lvl_leqcb2 φ s0 s) (blkapp blkb dfreeb) dfreeb D a then true
  else if dargFr D a then true
  else dargF D a.

Definition deltab (t : term) : option term :=
  match dstk t [] with
  | Some (c, u, stk) =>
    match cdf c with
    | Some cb =>
      if cokb cb u then
        match cb.(cst_body) with
        | Some b => if no_ind_occ kn (subst_instance u b) then dbodyk dargb stk (subst_instance u b) [] else None
        | None => None
        end
      else None
    | None => None
    end
  | None => None
  end.

(** Run 269: a head β-redex [(λ ..) a1 .. ak] (checked as [dbody]) or a
    let, under [Up]s. *)
Fixpoint bspine (t : term) (args : list term) : option (term * list term) :=
  match t with
  | tApp _ _ sB _ _ f a => if Sort.is_propositional sB then None else bspine f (a :: args)
  | tLambda _ _ _ _ _ _ => match args with [] => None | _ :: _ => Some (t, args) end
  | _ => None
  end.

(** Run 270: leftover arguments are re-applied to the reduct ([dbodyk]). *)
Definition redb (t : term) : option term :=
  match bstk t [] with
  | Some (h, stk) => dbodyk dargb stk h []
  | None => match t with tLetIn _ _ b _ t' _ => Some (t' {0 := b}) | _ => None end
  end.


(** Run 273, T1(b): free reduction in [g0] (δ, β, ζ, ι, [tUp]), used to
    normalise a free constant argument whose domain is an earlier
    non-propositional inductive ([inorma]): the argument's value is an element
    of that inductive, hence nonempty, so the δβ guards of its reduction
    hold.  Run 274: δ ([idel]) is the measure of the walk ([ModelWalk.walk]):
    it continues with the suffix after the unfolded constant; the non-δ steps
    ([istn]: ι, ζ, [tUp], β) are a fixed composition between two δ steps. *)
Definition idelt (t : term) : option term :=
  match dstk t [] with
  | Some (c, u, stk) =>
    match cdf c with
    | Some cb =>
      if cokb cb u then
        match cb.(cst_body) with
        | Some b => if no_ind_occ kn (subst_instance u b) then dbodyk (fun _ _ => true) stk (subst_instance u b) [] else None
        | None => None
        end
      else None
    | None => None
    end
  | None => None
  end.

Definition idel (t : term) : option (kername * term) :=
  match dstk t [] with
  | Some (c, _, _) => match idelt t with Some t' => Some (c, t') | None => None end
  | None => None
  end.

Definition ibeta (t : term) : option term :=
  match bstk t [] with Some (h, stk) => dbodyk (fun _ _ => true) stk h [] | None => None end.

Definition istn (t : term) : option term :=
  match iotab bf kn t with
  | Some t' => Some t'
  | None =>
    match t with
    | tLetIn _ _ b _ t1 _ => Some (t1 {0 := b})
    | tUp _ _ A => Some A
    | tUpA _ _ f => Some f
    | _ => ibeta t
    end
  end.

Definition inormw (l : global_declarations) (t : term) : option term :=
  let '(_, p, t') := walk istn idel (fun _ => false) l t in if p then Some t' else None.

Definition inorma (D a : term) : option term :=
  if no_ind_occ kn D then
    match D with
    | tInd ind _ _ =>
      match io_find bf kn ind with
      | Some _ =>
        if no_ind_occ kn a then
          match inormw cwalk a with Some a' => if no_ind_occ kn a' then Some a' else None | None => None end
        else None
      | None => None
      end
    | _ => None
    end
  else None.

Fixpoint inargs (stk : list stkn) (b : term) (σ : list term) : option (list stkn) :=
  match stk with
  | [] => None
  | ((na, sA, sB0, A, B, a) as n) :: stk' =>
    match b with
    | tLambda _ _ _ D _ b' =>
      match inorma (subst σ 0 D) a with
      | Some a' => Some ((na, sA, sB0, A, B, a') :: match inargs stk' b' (a :: σ) with Some r => r | None => stk' end)
      | None => option_map (cons n) (inargs stk' b' (a :: σ))
      end
    | _ => None
    end
  end.

Definition iargn (t : term) : option term :=
  match dstk t [] with
  | Some (c, u, stk) =>
    match cdf c with
    | Some cb =>
      if cokb cb u then
        match cb.(cst_body) with
        | Some b =>
          if no_ind_occ kn (subst_instance u b) then
            match dbodyk (fun _ _ => true) stk (subst_instance u b) [] with
            | Some _ =>
              match inargs stk (subst_instance u b) [] with
              | Some stk' => if forallb snp stk' then Some (mkst (tConst c u) stk') else None
              | None => None
              end
            | None => None
            end
          else None
        | None => None
        end
      else None
    | None => None
    end
  | None => None
  end.


(** Run 274: the non-δ steps of a field (argument normalisation, β/ζ,
    ι) and its δ step; [stepP P t] is the first reduct of the walk
    ([ModelWalk.walk] on [cwalk]) accepted by [P]. *)
(** Run 281: a container field whose family argument is not syntactically
    a λ-abstraction of the registered arity, but is one after [lstrip]. *)
Definition lstep (t : term) : option term :=
  match strip_up t with
  | tInd ic uc args =>
    match ce_lookup cs ic with
    | Some c =>
      if c.(ce_p1) <? #|args| then
        match strip_lams #|ce_doms c| (nth c.(ce_p1) args (tRel 0)) with
        | Some _ => None
        | None =>
          match lstrip #|ce_doms c| (nth c.(ce_p1) args (tRel 0)) with
          | Some (bs, b) => Some (tInd ic uc (firstn c.(ce_p1) args ++ lams bs b :: skipn (S c.(ce_p1)) args))
          | None => None
          end
        end
      else None
    | None => None
    end
  | _ => None
  end.

Definition nstep (t : term) : option term :=
  match iargn t with Some t' => Some t' | None =>
  match redb (strip_up t) with Some t' => Some t' | None =>
  match iotab bf kn (strip_up t) with Some t' => Some t' | None => lstep t end end end.

Definition dstep (t : term) : option (kername * term) :=
  match dstk t [] with
  | Some (c, _, _) => match deltab t with Some t' => Some (c, t') | None => None end
  | None => None
  end.

Definition stepP (P : term -> bool) (t : term) : option term :=
  let '(a, _, t') := walk nstep dstep P cwalk t in if a then Some t' else None.

Definition field_okb (t : term) : bool :=
  if field0b t then true else match stepP field0b t with Some _ => true | None => false end.

Section W.
Context (w : valuation).
Let n := lvl w s0.

Definition self_G (γ : nat -> ZFSet) (b : term) : ZFSet -> ZFSet -> ZFSet :=
  match strip_up b with
  | tInd ind _ args => fun x _ => ⟨ AC.fcode ind.(inductive_ind) (map (interp g0 w γ) args) ; x ⟩
  | _ => fun _ _ => ∅
  end.

Definition cont_dataP (inner : term -> bool) (t : term) : option (sigT (cont_ok G g0)) :=
  match t with tInd ic uc args => ce_getP (fun c => contb_atP inner c ic uc args) G g0 cs hcs ic | _ => None end.

Definition fAc (t : term) : ZFSet :=
  match t, cont_dataP selfb t with
  | tInd ic uc args, Some (existT c co) => cu_A co ic.(inductive_ind) uc w (cq0 g0 w c args) ⨯ oneS
  | _, _ => ∅
  end.

Definition cont_idx (γ : nat -> ZFSet) (c : centry) (args : list term) : list ZFSet :=
  map (interp g0 w γ) (firstn c.(ce_p1) args ++ skipn (S c.(ce_p1)) args).

Definition cont_b (c : centry) (args : list term) : term :=
  match strip_lams #|ce_doms c| (nth c.(ce_p1) args (tRel 0)) with Some (_, b) => b | None => tRel 0 end.

Definition fBc (t : term) (γ : nat -> ZFSet) : ZFSet -> ZFSet :=
  match t, cont_dataP selfb t with
  | tInd ic uc args, Some (existT c co) =>
    cu_compB co ic.(inductive_ind) uc w (cq0 g0 w c args) (cont_idx γ c args) (fun _ _ => oneS)
      (fun c' => self_G (pushs (dec #|ce_doms c| c') γ) (cont_b c args))
  | _, _ => fun _ => ∅
  end.

Definition fGc (t : term) (γ : nat -> ZFSet) : ZFSet -> ZFSet -> ZFSet :=
  match t, cont_dataP selfb t with
  | tInd ic uc args, Some (existT c co) =>
    cu_compG co ic.(inductive_ind) uc w (cq0 g0 w c args) (cont_idx γ c args) (fun _ _ => oneS)
      (fun c' => self_G (pushs (dec #|ce_doms c| c') γ) (cont_b c args))
  | _, _ => fun _ _ => ∅
  end.

(** The data of a composition: the outer container's, with the inner
    container's data in its body. *)
Definition fA2 (t : term) : ZFSet :=
  match t, cont_dataP contub t with
  | tInd ic uc args, Some (existT c co) => cu_A co ic.(inductive_ind) uc w (cq0 g0 w c args) ⨯ fAc (strip_up (cont_b c args))
  | _, _ => ∅
  end.

Definition fB2 (t : term) (γ : nat -> ZFSet) : ZFSet -> ZFSet :=
  match t, cont_dataP contub t with
  | tInd ic uc args, Some (existT c co) =>
    cu_compB co ic.(inductive_ind) uc w (cq0 g0 w c args) (cont_idx γ c args)
      (fun c' => fBc (strip_up (cont_b c args)) (pushs (dec #|ce_doms c| c') γ))
      (fun c' => fGc (strip_up (cont_b c args)) (pushs (dec #|ce_doms c| c') γ))
  | _, _ => fun _ => ∅
  end.

Definition fG2 (t : term) (γ : nat -> ZFSet) : ZFSet -> ZFSet -> ZFSet :=
  match t, cont_dataP contub t with
  | tInd ic uc args, Some (existT c co) =>
    cu_compG co ic.(inductive_ind) uc w (cq0 g0 w c args) (cont_idx γ c args)
      (fun c' => fBc (strip_up (cont_b c args)) (pushs (dec #|ce_doms c| c') γ))
      (fun c' => fGc (strip_up (cont_b c args)) (pushs (dec #|ce_doms c| c') γ))
  | _, _ => fun _ _ => ∅
  end.

Definition fA0 (t : term) : ZFSet :=
  if selfb t then oneS else if contb t then fAc t else if cont2b t then fA2 t else ∅.

Definition fB0 (t : term) (γ : nat -> ZFSet) : ZFSet -> ZFSet :=
  if selfb t then (fun _ => oneS) else if contb t then fBc t γ else if cont2b t then fB2 t γ else (fun _ => ∅).

Definition fG0 (t : term) (γ : nat -> ZFSet) : ZFSet -> ZFSet -> ZFSet :=
  if selfb t then self_G γ t else if contb t then fGc t γ else if cont2b t then fG2 t γ else (fun _ _ => ∅).

(** Run 265: the access data of a field is read on its delta-beta reduct. *)
Definition dred (t : term) : term :=
  if field0b t then t else match stepP field0b t with Some t' => t' | None => t end.
Definition fA (t : term) : ZFSet := fA0 (dred t).
Definition fB (t : term) (γ : nat -> ZFSet) : ZFSet -> ZFSet := fB0 (dred t) γ.
Definition fG (t : term) (γ : nat -> ZFSet) : ZFSet -> ZFSet -> ZFSet := fG0 (dred t) γ.
End W.

Context (hg0 : genv_ok g0) (hGφ : forall w, G w -> satisfies w φ)
  (hbf : forall kn' md j idecl u w args, bf kn' = Some md ->
     nth_error md.(ind_bodies) j = Some idecl ->
     block_noocc kn' md = false \/ Sort.is_propositional idecl.(ind_sort) = true ->
     g0.(g_ind) (mkInd kn' j) u w args ⊂ bbnd md (subst_instance_valuation u w) j)
  (hbsm : forall kn' md j idecl u w args, bf kn' = Some md ->
     nth_error md.(ind_bodies) j = Some idecl -> bsmallb md idecl -> G w ->
     g0.(g_ind) (mkInd kn' j) u w args ∈ 𝕍 (lvl (subst_instance_valuation u w) idecl.(ind_sort)))
  (hcf : forall c cb u w γ, cdf c = Some cb -> cokb cb u -> no_ind_occ kn (subst_instance u cb.(cst_type)) ->
     G w -> g0.(g_const) c u w ∈ interp g0 w γ (subst_instance u cb.(cst_type)))
  (* run 265: the value of a monomorphic constant is its body's *)
  (hcb : forall c cb b u w γ, cdf c = Some cb -> cokb cb u -> cb.(cst_body) = Some b ->
     no_ind_occ kn (subst_instance u b) -> g0.(g_const) c u w ≡ interp g0 w γ (subst_instance u b))
  (* run 273: ι and nonemptiness for the earlier inductives *)
  (hio : iota_sem bf kn g0)
  (* run 282: the type-level field check bounds its fields at small
     environments *)
  (htyf : forall w X γ t, G w -> tyf t -> AC.TSp (lvl w s0) X -> (forall m, γ m ∈ 𝕍 (lvl w s0)) ->
     Qop g0 kn mdecl w X γ t ∈ 𝕍 (lvl w s0)).

Lemma constb_sound w (hw : G w) t γ : constb t -> interp g0 w γ t ∈ 𝕍 (lvl w s0).
Proof.
  unfold constb. destruct (chead 0 t) as [[[c u] k]|] eqn:e; [|discriminate].
  destruct (cdf c) as [cb|] eqn:hc; [|discriminate].
  intros h. apply andb_prop in h as [h h3]. apply andb_prop in h as [h1 h2].
  exact (chead_sound g0 w γ _ t 0 c u k e
    (ctyb_sound g0 w φ s0 (hGφ w hw) k _ γ _ h3 (hcf c cb u w γ hc h1 h2 hw))).
Qed.

Lemma bndb_sound w (hw : G w) ind u args : bndb ind u -> g0.(g_ind) ind u w args ∈ 𝕍 (lvl w s0).
Proof.
  unfold bndb. destruct ind as [mi j]. cbn.
  destruct (bf mi) as [md|] eqn:hf; [|discriminate].
  destruct (nth_error (ind_bodies md) j) as [idecl|] eqn:hj; [|discriminate].
  intros hb; apply orb_prop in hb as [hb|hb].
  2:{ apply andb_prop in hb as [hs hb]. have hl := lvl_leqcb_spec φ _ _ hb w (hGφ w hw).
      rw lvl_subst_instance in hl.
      exact (univ_le_incl hl _ (hbsm mi md j idecl u w args hf hj hs hw)). }
  assert (hs : g0.(g_ind) (mkInd mi j) u w args ⊂ bbnd md (subst_instance_valuation u w) j).
  { apply (hbf mi md j idecl u w args hf hj).
    destruct (Sort.is_propositional (ind_sort idecl)); [right; reflexivity|left].
    cbn in hb. move/andP: hb => [hn _]. destruct (block_noocc mi md); [discriminate|reflexivity]. }
  unfold bbnd in hs. rw hj in hs.
  apply (ZFuniv_trans _ _ (𝒫 (if Sort.is_propositional (ind_sort idecl) then oneS
                               else 𝕍 (lvl (subst_instance_valuation u w) (ind_sort idecl)))));
    [apply ZFinpower; exact hs|apply ZFuniv_power].
  destruct (Sort.is_propositional (ind_sort idecl)) eqn:hp; [exact (oneS_in_univ _)|].
  cbn in hb. apply andb_prop in hb as [_ hb]. have hl := lvl_leqcb_spec φ _ _ hb w (hGφ w hw).
  have hp' : Sort.is_propositional (subst_instance_sort u (ind_sort idecl)) = false.
  { destruct (ind_sort idecl); cbn in *; easy. }
  rw (lvl_super w _ hp') lvl_subst_instance in hl.
  exact (univ_le_incl hl _ (ZFuniv_hierarchy _)).
Qed.

Fixpoint fsmall2b_sound w (hw : G w) t : forall γ, fsmall2b t -> (forall m, γ m ∈ 𝕍 (lvl w s0)) ->
  interp g0 w γ t ∈ 𝕍 (lvl w s0).
Proof.
  destruct t; intros γ h hγ; try (exact (constb_sound w hw _ γ h)); cbn in h; try discriminate.
  all: try (match goal with |- interp _ _ _ (tLambda _ _ ?s2 ?A _ ?b) ∈ _ =>
    apply andb_prop in h as [hA hb]; have hA' := fsmall2b_sound w hw A γ hA hγ;
    cbn [interp]; destruct (Sort.is_propositional s2); [exact (empty_in_univ _)|];
    apply (lam_small _ _ _ hA'); intros a ha;
    apply (fsmall2b_sound w hw b (scons a γ) hb);
    intros [|m]; [exact (ZFuniv_trans _ _ _ ha hA')|exact (hγ m)] end).
  all: try (match goal with |- interp _ _ _ (tProd _ _ ?s2 ?A ?B) ∈ _ =>
    apply andb_prop in h as [hA hB]; have hA' := fsmall2b_sound w hw A γ hA hγ;
    cbn [interp]; destruct (Sort.is_propositional s2); [exact (propPi_small _ _ _)|];
    apply InformativeProducts.setPi_typing; [exact hA'|]; intros a ha;
    apply (fsmall2b_sound w hw B (scons a γ) hB);
    intros [|m]; [exact (ZFuniv_trans _ _ _ ha hA')|exact (hγ m)] end).
  all: try (match goal with |- interp _ _ _ (tApp _ _ ?sB _ _ ?u _) ∈ _ =>
    apply orb_prop in h as [h|h]; [exact (constb_sound w hw _ γ h)|];
    cbn [interp]; destruct (Sort.is_propositional sB); [exact (empty_in_univ _)|];
    exact (app_small _ _ _ (fsmall2b_sound w hw u γ h hγ)) end).
  all: try (match goal with |- interp _ _ _ (tUp _ _ ?A) ∈ _ =>
    cbn [interp]; exact (fsmall2b_sound w hw A γ h hγ) end).
  - exact (hγ _).
  - match goal with |- interp _ _ _ (tSort ?s) ∈ _ => rename s into s1 end.
    apply andb_prop in h as [h1 h2]. apply negb_true_iff in h1.
    cbn [interp]. rw (sort_univ_eq w s1 h1). apply orb_prop in h2 as [h2|h2].
    + apply eqb_eq in h2. rw -h2. rw (lvl_super w s1 h1). apply ZFuniv_hierarchy.
    + have hl := lvl_leqcb_spec φ _ _ h2 w (hGφ w hw). rw (lvl_super w s1 h1) in hl.
      exact (univ_le_incl hl _ (ZFuniv_hierarchy _)).
  - cbn [interp]. apply orb_prop in h as [h|h]; [|exact (bndb_sound w hw _ _ _ h)].
    apply (ce_oku_small G g0 cs hcs φ); [exact (proj2 hGc _ _ hw)|exact (hGφ w hw)|].
    rw length_map. exact (bool_l h).
Qed.

Lemma selfb_inv t : selfb t -> exists j args, strip_up t = tInd (mkInd kn j) (abstract_ind_instance mdecl) args /\
  forallb (no_ind_occ kn) args.
Proof.
  unfold selfb. destruct (strip_up t); try discriminate. destruct ind as [mi j]. cbn.
  intros h. apply andb_prop in h as [h h3]. apply andb_prop in h as [h1 h2].
  apply eqb_eq in h1. apply eqb_eq in h2. subst. now exists j, args.
Qed.

Lemma self_acc n w γ t : selfb t ->
  AC.AccR n (fun X => Qop g0 kn mdecl w X γ t) oneS (fun _ => oneS) (self_G w γ t).
Proof.
  intros h. destruct (selfb_inv t h) as [j [args [he ha]]].
  have e : forall X, Qop g0 kn mdecl w X γ t = Qop g0 kn mdecl w X γ (strip_up t).
  { intros X. unfold Qop. exact (eq_sym (interp_strip_up0 _ _ _ t)). }
  unfold self_G. rw he. refine (AccR_ext_T n _ _ _ _ _ _ (qacc_self g0 kn mdecl n w γ j args ha)).
  intros X _. rw e he. reflexivity.
Qed.

Lemma self_small n w X γ t : selfb t -> AC.TSp n X -> Qop g0 kn mdecl w X γ t ∈ 𝕍 n.
Proof.
  intros h hX. destruct (selfb_inv t h) as [j [args [he ha]]].
  unfold Qop. rw -(interp_strip_up0 _ _ _ t) he. exact (qself_small g0 kn mdecl n w X γ j args hX ha).
Qed.

Lemma domsb_ok k sb bs ds : domsb k sb bs ds -> Forall (lbind_ok kn) bs.
Proof.
  induction bs as [|[[[[na sA] sB] D] Bt] bs IH] in k, ds |- *; destruct ds as [|d ds]; cbn; try discriminate;
    intros hb; [constructor|].
  apply andb_prop in hb as [hb h6]. apply andb_prop in hb as [hb h5]. apply andb_prop in hb as [hb h4].
  apply andb_prop in hb as [hb h3]. apply andb_prop in hb as [h1 h2].
  constructor; [split; [exact (negbTE h1)|exact h2]|exact (IH _ _ h6)].
Qed.

Section Doms.
Context (w : valuation) (u0 : Instance.t) (gC : genv) (sb : list term) (γ E : nat -> ZFSet)
  (hE : forall i, i < #|sb| -> interp g0 w γ (nth i sb (tRel 0)) ≡ E i).

Lemma domsb_sound bs : forall ds k γ', (forall v γ d, In d ds -> interp g0 v γ d ≡ interp gC v γ d) ->
  domsb k sb bs ds -> (forall m, γ' (k + m) ≡ γ m) ->
  doms_eq g0 w γ' bs (map (interp gC (subst_instance_valuation u0 w) E) ds).
Proof.
  induction bs as [|[[[[na sA] sB] D] Bt] bs IH]; intros ds k γ' hC; destruct ds as [|d ds]; cbn;
    try discriminate; intros hb he; [exact ttS|].
  apply andb_prop in hb as [hb h6]. apply andb_prop in hb as [hb h5]. apply andb_prop in hb as [hb h4].
  apply andb_prop in hb as [hb h3]. apply andb_prop in hb as [h1 h2].
  apply eqb_eq in h3. subst D. split.
  - refine (trans (interp_lift0 g0 w k _ γ') _).
    refine (trans (interp_ext g0 w _ _ γ he) _).
    refine (trans (interp_subst g0 w sb 0 d γ) _).
    refine (trans (interp_closed g0 w #|sb| d _ E (fun _ => true) h4 _) _).
    + intros i hi. unfold subst_env. rw (proj2 (Nat.ltb_ge i 0) (Nat.le_0_l i)). rw Nat.sub_0_r.
      rw (proj2 (Nat.ltb_lt _ _) hi). exact (hE i hi).
    + refine (trans _ (hC _ _ d (in_eq _ _))).
      refine (trans _ (interp_subst_instance g0 w u0 d E hg0)). rw (closedu_subst_instance u0 d h5). reflexivity.
  - intros a. apply (IH ds (S k)); [|exact h6|exact he].
    intros v γ0 d' hd. exact (hC v γ0 d' (in_cons _ _ _ hd)).
Qed.
End Doms.

Lemma AccR_cast n n' F A B g : n = n' -> AC.AccR n' F A B g -> AC.AccR n F A B g.
Proof. intros e h. destruct e. exact h. Qed.

Lemma small_cast n n' x : n = n' -> x ∈ 𝕍 n' -> x ∈ 𝕍 n.
Proof. intros e h. destruct e. exact h. Qed.

Lemma TSp_cast n n' X : n = n' -> AC.TSp n X -> AC.TSp n' X.
Proof. intros e h. destruct e. exact h. Qed.

(** The data a container field reads. *)
Section ContFieldB.
Context (w : valuation) (γ : nat -> ZFSet) (j0 : nat) (uc : Instance.t) (args : list term) (c : centry)
  (co : cont_ok G g0 c) (bs : list lbind) (b : term) (inner : term -> bool) (hw : G w)
  (hst : strip_lams #|ce_doms c| (nth c.(ce_p1) args (tRel 0)) = Some (bs, b))
  (hc : contb_atP inner c (mkInd c.(ce_kn) j0) uc args).
Let p1 := c.(ce_p1).
Let l1 := firstn p1 args.
Let l2 := skipn (S p1) args.
Let Ds := famDs (co_g co) c.(ce_md) p1 c.(ce_s0) (subst_instance_valuation uc w).
Let idx := map (interp g0 w γ) (l1 ++ l2).

Lemma cfb_parts : [/\ p1 < #|args|, (ce_kn c == kn) = false, forallb (no_ind_occ kn) l1,
  forallb (no_ind_occ kn) l2, cuseb φ c uc s0,
  inner b & domsb 0 (List.rev l1) bs (ce_doms c)].
Proof.
  move: hc. unfold contb_atP. rw hst. cbn zeta.
  move=> /andP[e1 /andP[e2 /andP[e3 /andP[e4 /andP[e6 /andP[e7 /andP[_ h5]]]]]]].
  split; [exact (proj1 (Nat.ltb_lt _ _) e1)|exact (negbTE e2)|exact e3|exact e4|exact h5|exact e6|exact e7].
Qed.

Lemma cfb_len : #|l1| = p1.
Proof. destruct cfb_parts as [h ? ? ? ? ? ?]. unfold l1. rw length_firstn. lia. Qed.

Lemma cfb_lvl : lvl w s0 = lvl (subst_instance_valuation uc w) c.(ce_s0).
Proof.
  destruct cfb_parts as [? ? ? ? h5 ? ?]. exact (cuseb_lvl _ _ _ _ w h5 (hGφ w hw)).
Qed.

Lemma cfb_q1 : ce_unifb c = false -> q1okb l1.
Proof.
  intros e. move: hc. unfold contb_atP. rw hst. cbn zeta.
  move=> /andP[_ /andP[_ /andP[_ /andP[_ /andP[_ /andP[_ /andP[h _]]]]]]]. move: h. rw e. exact id.
Qed.

Lemma cfb_q1_small : q1okb l1 -> forall x, In x (map (interp g0 w (fun _ => ∅)) l1) -> x ∈ 𝕍 (lvl w s0).
Proof.
  unfold q1okb. intros h x hx. apply in_map_iff in hx. destruct hx as [t [<- ht]].
  exact (fsmall2b_sound w hw t (fun _ => ∅) (q1nb_small t (proj1 (forallb_forall _ _) h t ht)) (fun _ => empty_in_univ _)).
Qed.

Lemma cfb_q : G (subst_instance_valuation uc w) /\ cleaf c (subst_instance_valuation uc w).
Proof.
  split; [exact (proj2 hGc uc w hw)|].
  destruct cfb_parts as [? ? ? ? h5 ? ?]. exact (cuseb_leaf _ _ _ _ w h5 (hGφ w hw)).
Qed.

Lemma cfb_qq : cqok c (subst_instance_valuation uc w) (cq0 g0 w c args) idx.
Proof.
  unfold cqok. destruct (ce_unifb c) eqn:e; [exact I|].
  have hq := cfb_q1 e.
  split; [unfold cq0; rw length_map; exact cfb_len|split].
  - intros i. constructor. rw -cfb_lvl.
    destruct (Nat.lt_ge_cases i #|cq0 g0 w c args|) as [hi|hi].
    + exact (cfb_q1_small hq _ (nth_In _ _ hi)).
    + rw (nth_overflow _ _ hi). exact (empty_in_univ _).
  - constructor. unfold idx, cq0.
    destruct (firstn_skipn_app (map (interp g0 w γ) l1) (map (interp g0 w γ) l2) p1) as [h1 _];
      [rw length_map; exact (eq_sym cfb_len)|].
    rw map_app h1. exact (q1okb_closed _ _ _ _ _ hq).
Qed.

Lemma cfb_hE i : i < #|List.rev l1| ->
  interp g0 w γ (nth i (List.rev l1) (tRel 0)) ≡ pushl (padF p1 (firstn p1 idx)) junk i.
Proof.
  intros hi. rw List.length_rev in hi.
  destruct (firstn_skipn_app (map (interp g0 w γ) l1) (map (interp g0 w γ) l2) p1) as [h1 _];
    [rw length_map; exact (eq_sym cfb_len)|].
  unfold idx. rw map_app h1. rw padF_self; [rw length_map; exact cfb_len|].
  rw pushl_rev; [rw length_map; exact hi|]. rw (nth_map_rev _ _ (tRel 0) _ hi). reflexivity.
Qed.

Lemma cfb_eD : doms_eq g0 w γ bs (Ds idx).
Proof.
  destruct cfb_parts as [? ? ? ? ? ? hd].
  exact (domsb_sound w uc (co_g co) (List.rev l1) γ _ cfb_hE bs (ce_doms c) 0 γ (co_doms co) hd (fun m => eqS_refl _)).
Qed.

Lemma cfb_hpk l : #|l| = #|Ds idx| -> dec #|ce_doms c| (enc l) ≡ l.
Proof. intros hl. unfold Ds, famDs in hl. rw length_map in hl. unfold ce_doms, ce_dP. rw -hl. exact (dec_enc l). Qed.

Definition cfb_cc := cu_cc co j0 uc w (cq0 g0 w c args) idx cfb_q cfb_qq.

Section Body.
Context (A2 : ZFSet) (B2 : ZFSet -> ZFSet -> ZFSet) (g2 : ZFSet -> ZFSet -> ZFSet -> ZFSet)
  (ha : forall c', AC.AccR (lvl w s0) (fun X => Qop g0 kn mdecl w X (pushs (dec #|ce_doms c| c') γ) b)
     A2 (B2 c') (g2 c'))
  (hm : forall c' X, AC.TSp (lvl w s0) X -> Qop g0 kn mdecl w X (pushs (dec #|ce_doms c| c') γ) b ∈ 𝕍 (lvl w s0)).

Lemma cfb_accP : AC.AccR (lvl w s0) (fun X => Qop g0 kn mdecl w X γ (tInd (mkInd c.(ce_kn) j0) uc args))
  (cc_A cfb_cc ⨯ A2) (cc_compB cfb_cc idx B2 g2) (cc_compG cfb_cc idx B2 g2).
Proof.
  destruct cfb_parts as [hlt hic hl1 hl2 ? hb hd].
  apply (AccR_cast _ _ _ _ _ _ cfb_lvl).
  refine (AccR_ext_T _ _ _ _ _ _ _ (qacc_famP g0 kn mdecl w (mkInd c.(ce_kn) j0) uc hic l1 l2 hl1 hl2 γ Ds (Ds idx) eq_refl
    enc (dec #|ce_doms c|) cfb_hpk bs b (domsb_ok 0 _ bs _ hd) cfb_eD _ _ (fun l => eqS_refl _) p1 cfb_len _ cfb_cc (fun _ => eq_refl)
    A2 B2 g2 (fun c' => AccR_cast _ _ _ _ _ _ (eq_sym cfb_lvl) (ha c'))
    (fun c' X hX => small_cast _ _ _ (eq_sym cfb_lvl) (hm c' X (TSp_cast _ _ _ (eq_sym cfb_lvl) hX))))).
  intros X _. rw -(strip_lams_spec _ _ _ _ hst). unfold l1, l2. rw (split_nth p1 args (tRel 0) hlt). exact (eqS_refl _).
Qed.

Lemma cfb_smallP X : AC.TSp (lvl w s0) X ->
  Qop g0 kn mdecl w X γ (tInd (mkInd c.(ce_kn) j0) uc args) ∈ 𝕍 (lvl w s0).
Proof.
  destruct cfb_parts as [hlt hic hl1 hl2 ? hb hd]. intros hX.
  apply (small_cast _ _ _ cfb_lvl).
  have e := strip_lams_spec _ _ _ _ hst. have e2 := split_nth p1 args (tRel 0) hlt.
  rw e in e2. rw -e2.
  exact (qsmall_famP g0 kn mdecl w (mkInd c.(ce_kn) j0) uc hic l1 l2 hl1 hl2 γ Ds (Ds idx) eq_refl
    enc (dec #|ce_doms c|) cfb_hpk bs b (domsb_ok 0 _ bs _ hd) cfb_eD _ _ (fun l => eqS_refl _) p1 cfb_len _ cfb_cc (fun _ => eq_refl)
    X (TSp_cast _ _ _ cfb_lvl hX)
    (fun c' => small_cast _ _ _ (eq_sym cfb_lvl) (hm c' X hX))).
Qed.
End Body.

Lemma cfb_acc (hi : forall t, inner t -> selfb t) :
  AC.AccR (lvl w s0) (fun X => Qop g0 kn mdecl w X γ (tInd (mkInd c.(ce_kn) j0) uc args))
  (cc_A cfb_cc ⨯ oneS) (cc_compB cfb_cc idx (fun _ _ => oneS) (fun c' => self_G w (pushs (dec #|ce_doms c| c') γ) b))
  (cc_compG cfb_cc idx (fun _ _ => oneS) (fun c' => self_G w (pushs (dec #|ce_doms c| c') γ) b)).
Proof.
  destruct cfb_parts as [_ _ _ _ _ hb _].
  exact (cfb_accP oneS (fun _ _ => oneS) (fun c' => self_G w (pushs (dec #|ce_doms c| c') γ) b)
    (fun c' => self_acc _ w _ b (hi _ hb)) (fun c' X hX => self_small _ w X _ b (hi _ hb) hX)).
Qed.

Lemma cfb_small (hi : forall t, inner t -> selfb t) X : AC.TSp (lvl w s0) X ->
  Qop g0 kn mdecl w X γ (tInd (mkInd c.(ce_kn) j0) uc args) ∈ 𝕍 (lvl w s0).
Proof.
  destruct cfb_parts as [_ _ _ _ _ hb _].
  exact (cfb_smallP (fun c' X hX => self_small _ w X _ b (hi _ hb) hX) X).
Qed.
End ContFieldB.

Lemma contb_atP_inner inner c ic uc args bs b :
  strip_lams #|ce_doms c| (nth c.(ce_p1) args (tRel 0)) = Some (bs, b) -> contb_atP inner c ic uc args -> inner b.
Proof.
  intros hst. unfold contb_atP. rw hst. cbn zeta. by move=> /andP[_ /andP[_ /andP[_ /andP[_ /andP[]]]]].
Qed.

Lemma cont_caseP inner (P : term -> SProp) t : contPb inner t ->
  (forall j0 uc args c co bs b,
     ce_lookupP (fun c' => contb_atP inner c' (mkInd c.(ce_kn) j0) uc args) cs (mkInd c.(ce_kn) j0) = Some c ->
     ce_getP (fun c' => contb_atP inner c' (mkInd c.(ce_kn) j0) uc args) G g0 cs hcs (mkInd c.(ce_kn) j0) = Some (existT _ c co) ->
     strip_lams #|ce_doms c| (nth c.(ce_p1) args (tRel 0)) = Some (bs, b) ->
     contb_atP inner c (mkInd c.(ce_kn) j0) uc args -> P (tInd (mkInd c.(ce_kn) j0) uc args)) -> P t.
Proof.
  intros hc0 k. destruct t; try discriminate. destruct ind as [mi j0].
  unfold contPb in hc0. destruct (ce_lookupP _ cs (mkInd mi j0)) as [c|] eqn:hl; [|discriminate].
  destruct (ce_lookupP_kn _ _ _ _ hl) as [ek hc]. cbn in ek. subst mi.
  destruct (ce_getP_lookupP _ G g0 cs hcs _ c hl) as [co eco].
  destruct (strip_lams #|ce_doms c| (nth c.(ce_p1) args (tRel 0))) as [[bs b]|] eqn:hst.
  - exact (k j0 _ _ c co bs b hl eco hst hc).
  - exfalso. unfold contb_atP in hc. rw hst in hc. move: hc. cbn zeta. by move=> /andP[_ /andP[_ /andP[_ /andP[_]]]].
Qed.

Lemma cont_case (P : term -> SProp) t : contb t ->
  (forall j0 uc args c co bs b,
     ce_lookupP (fun c' => contb_atP selfb c' (mkInd c.(ce_kn) j0) uc args) cs (mkInd c.(ce_kn) j0) = Some c ->
     ce_getP (fun c' => contb_atP selfb c' (mkInd c.(ce_kn) j0) uc args) G g0 cs hcs (mkInd c.(ce_kn) j0) = Some (existT _ c co) ->
     strip_lams #|ce_doms c| (nth c.(ce_p1) args (tRel 0)) = Some (bs, b) ->
     contb_at c (mkInd c.(ce_kn) j0) uc args -> P (tInd (mkInd c.(ce_kn) j0) uc args)) -> P t.
Proof. exact (cont_caseP selfb P t). Qed.

Lemma cont_acc w (hw : G w) γ t : contb t ->
  AC.AccR (lvl w s0) (fun X => Qop g0 kn mdecl w X γ t) (fAc w t) (fBc w t γ) (fGc w t γ).
Proof.
  intros hc. refine (cont_case (fun t => AC.AccR (lvl w s0) (fun X => Qop g0 kn mdecl w X γ t)
    (fAc w t) (fBc w t γ) (fGc w t γ)) t hc _).
  intros j0 uc args c co bs b hl eco hst hca. cbv beta.
  unfold fAc, fBc, fGc, cont_dataP. cbv iota beta. rw eco. cbv iota beta. unfold cont_b. rw hst.
  exact (cfb_acc w γ j0 uc args c co bs b selfb hw hst hca (fun _ h => h)).
Qed.

Lemma cont_small w (hw : G w) X γ t : contb t -> AC.TSp (lvl w s0) X -> Qop g0 kn mdecl w X γ t ∈ 𝕍 (lvl w s0).
Proof.
  intros hc hX. refine (cont_case (fun t => Qop g0 kn mdecl w X γ t ∈ 𝕍 (lvl w s0)) t hc _).
  intros j0 uc args c co bs b hl eco hst hca. exact (cfb_small w γ j0 uc args c co bs b selfb hw hst hca (fun _ h => h) X hX).
Qed.

Lemma fAc_small w (hw : G w) t : contb t -> fAc w t ∈ 𝕍 (lvl w s0).
Proof.
  intros hc. refine (cont_case (fun t => fAc w t ∈ 𝕍 (lvl w s0)) t hc _).
  intros j0 uc args c co bs b hl eco hst hca. cbv beta.
  unfold fAc, cont_dataP. cbv iota beta. rw eco. cbv iota beta.
  apply (small_cast _ _ _ (cfb_lvl w j0 uc args c bs b selfb hw hst hca)).
  apply setProd_typing; [exact (cc_hA (cfb_cc w (fun _ => ∅) j0 uc args c _ bs b selfb hw hst hca))|apply oneS_in_univ].
Qed.

Lemma Qop_up w X γ t : Qop g0 kn mdecl w X γ (strip_up t) = Qop g0 kn mdecl w X γ t.
Proof. exact (interp_strip_up0 _ _ _ _). Qed.

Lemma contu_acc w (hw : G w) γ b : contub b ->
  AC.AccR (lvl w s0) (fun X => Qop g0 kn mdecl w X γ b) (fAc w (strip_up b)) (fBc w (strip_up b) γ) (fGc w (strip_up b) γ).
Proof.
  intros h X hX x hx. rw -Qop_up in hx. destruct (cont_acc w hw γ _ h X hX x hx) as [a1 [a2 a3]].
  split; [exact a1|split; [exact a2|]]. intros X' hX' hb. rw -Qop_up. exact (a3 X' hX' hb).
Qed.

Lemma contu_small w (hw : G w) X γ b : contub b -> AC.TSp (lvl w s0) X -> Qop g0 kn mdecl w X γ b ∈ 𝕍 (lvl w s0).
Proof. intros h hX. rw -Qop_up. exact (cont_small w hw X γ _ h hX). Qed.

Lemma cont2_acc w (hw : G w) γ t : cont2b t ->
  AC.AccR (lvl w s0) (fun X => Qop g0 kn mdecl w X γ t) (fA2 w t) (fB2 w t γ) (fG2 w t γ).
Proof.
  intros hc. refine (cont_caseP contub (fun t => AC.AccR (lvl w s0) (fun X => Qop g0 kn mdecl w X γ t)
    (fA2 w t) (fB2 w t γ) (fG2 w t γ)) t hc _).
  intros j0 uc args c co bs b hl eco hst hca. cbv beta.
  have hb := contb_atP_inner _ _ _ _ _ _ _ hst hca.
  unfold fA2, fB2, fG2, cont_dataP. cbv iota beta. rw eco. cbv iota beta. unfold cont_b. rw hst.
  exact (cfb_accP w γ j0 uc args c co bs b contub hw hst hca (fAc w (strip_up b))
    (fun c' => fBc w (strip_up b) (pushs (dec #|ce_doms c| c') γ)) (fun c' => fGc w (strip_up b) (pushs (dec #|ce_doms c| c') γ))
    (fun c' => contu_acc w hw _ b hb) (fun c' X hX => contu_small w hw X _ b hb hX)).
Qed.

Lemma cont2_small w (hw : G w) X γ t : cont2b t -> AC.TSp (lvl w s0) X -> Qop g0 kn mdecl w X γ t ∈ 𝕍 (lvl w s0).
Proof.
  intros hc hX. refine (cont_caseP contub (fun t => Qop g0 kn mdecl w X γ t ∈ 𝕍 (lvl w s0)) t hc _).
  intros j0 uc args c co bs b hl eco hst hca. have hb := contb_atP_inner _ _ _ _ _ _ _ hst hca.
  exact (cfb_smallP w γ j0 uc args c co bs b contub hw hst hca (fun c' X hX => contu_small w hw X _ b hb hX) X hX).
Qed.

Lemma fA2_small w (hw : G w) t : cont2b t -> fA2 w t ∈ 𝕍 (lvl w s0).
Proof.
  intros hc. refine (cont_caseP contub (fun t => fA2 w t ∈ 𝕍 (lvl w s0)) t hc _).
  intros j0 uc args c co bs b hl eco hst hca. cbv beta. have hb := contb_atP_inner _ _ _ _ _ _ _ hst hca.
  unfold fA2, cont_dataP. cbv iota beta. rw eco. cbv iota beta. unfold cont_b. rw hst.
  apply setProd_typing; [|exact (fAc_small w hw _ hb)].
  apply (small_cast _ _ _ (cfb_lvl w j0 uc args c bs b contub hw hst hca)). exact (cc_hA (cfb_cc w (fun _ => ∅) j0 uc args c _ bs b contub hw hst hca)).
Qed.

Lemma field0_acc w (hw : G w) γ t : field0b t ->
  AC.AccR (lvl w s0) (fun X => Qop g0 kn mdecl w X γ t) (fA0 w t) (fB0 w t γ) (fG0 w t γ).
Proof.
  intros hf. unfold fA0, fB0, fG0. destruct (selfb t) eqn:hs; [exact (self_acc _ w γ t hs)|].
  destruct (contb t) eqn:hc; [exact (cont_acc w hw γ t hc)|].
  destruct (cont2b t) eqn:hc2; [exact (cont2_acc w hw γ t hc2)|].
  unfold field0b, blkb in hf. rw hs hc hc2 in hf. cbn in hf. apply andb_prop in hf as [hf _].
  exact (qacc_free g0 kn mdecl _ w γ t hf).
Qed.

Lemma field0_small w (hw : G w) X γ t : field0b t -> AC.TSp (lvl w s0) X -> (forall m, γ m ∈ 𝕍 (lvl w s0)) ->
  Qop g0 kn mdecl w X γ t ∈ 𝕍 (lvl w s0).
Proof.
  intros hf hX hγ. unfold field0b, blkb in hf.
  destruct (selfb t) eqn:hs; [exact (self_small _ w X γ t hs hX)|].
  destruct (contb t) eqn:hc; [exact (cont_small w hw X γ t hc hX)|].
  destruct (cont2b t) eqn:hc2; [exact (cont2_small w hw X γ t hc2 hX)|].
  cbn in hf. apply andb_prop in hf as [hf1 hf2].
  refine (transpS (fun s => s ∈ 𝕍 _) (sym (Qop_free g0 kn mdecl w X γ t hf1)) _).
  apply orb_prop in hf2 as [hf2|hf2]; [exact (fsmall2b_sound w hw t γ hf2 hγ)|].
  exact (sub_small _ _ _ (betar_sub0 g0 w γ t) (fsmall2b_sound w hw _ γ hf2 hγ)).
Qed.

Lemma blkb_small w (hw : G w) X γ t : blkb t -> AC.TSp (lvl w s0) X -> Qop g0 kn mdecl w X γ t ∈ 𝕍 (lvl w s0).
Proof.
  intros hf hX. unfold blkb in hf.
  destruct (selfb t) eqn:hs; [exact (self_small _ w X γ t hs hX)|].
  destruct (contb t) eqn:hc; [exact (cont_small w hw X γ t hc hX)|].
  exact (cont2_small w hw X γ t hf hX).
Qed.

Lemma dfreeb_small w (hw : G w) X γ A : dfreeb A ->
  interp (gV g0 kn mdecl (RX X)) w γ A ∈ 𝕍 (lvl w s0).
Proof.
  unfold dfreeb. destruct (no_ind_occ kn A) eqn:hn; [|discriminate].
  destruct (wfm (fun _ => true) 0 A) eqn:hc; [|discriminate]. intros hsm.
  refine (transpS (fun z => z ∈ _) (sym (Qop_free g0 kn mdecl w X γ A hn)) _).
  refine (transpS (fun z => z ∈ _) (interp_closed g0 w 0 A (fun _ => ∅) γ (fun _ => true) hc
    (fun n hn' => match Nat.nlt_0_r n hn' with end)) _).
  exact (fsmall2b_sound w hw A (fun _ => ∅) hsm (fun _ => empty_in_univ _)).
Qed.

(** Run 265: the delta-beta step, element-wise.  An element of the field
    gives the free arguments' domain conditions; the block arguments meet
    theirs by level. *)
(** Run 270: [delta_head] over an annotated spine ([dstk]). *)
Lemma delta_headk w X γ t c u stk cb b : dstk t [] = Some (c, u, stk) -> cdf c = Some cb -> cokb cb u ->
  cb.(cst_body) = Some b -> no_ind_occ kn (subst_instance u b) ->
  Qop g0 kn mdecl w X γ t ≡ qapps w (gV g0 kn mdecl (RX X)) γ
    (interp (gV g0 kn mdecl (RX X)) w γ (subst [] 0 (subst_instance u b))) (map snode stk).
Proof.
  intros e hc hk hb hn. have h := dstk_sound w (gV g0 kn mdecl (RX X)) γ t [] c u stk e.
  cbn [qapps map] in h. unfold Qop. refine (trans h (fequal (fun F => qapps w _ γ F (map snode stk)) _)).
  rw PCUICLiftSubst.subst_empty. change ((gV g0 kn mdecl (RX X)).(g_const) c u w) with (g0.(g_const) c u w).
  refine (trans (hcb c cb b u w γ hc hk hb hn) _). exact (sym (Qop_free g0 kn mdecl w X γ _ hn)).
Qed.

(** Run 281: soundness of [lamify]/[lstrip]: same value at every
    small [X]. *)
Lemma largb_sound w (hw : G w) X γ D a : AC.TSp (lvl w s0) X -> largb D a ->
  interp (gV g0 kn mdecl (RX X)) w γ a ∈ interp (gV g0 kn mdecl (RX X)) w γ D.
Proof.
  intros hX h. exact (fstS (dpig_sound (gV g0 kn mdecl (RX X)) w (lvl w s0) (fun _ => None) _ (blkapp selfb dfreeb) dfreeb
      (fun γ' a' a'' e => ltac:(discriminate e))
      (fun s hl => lvl_leqcb2_spec φ s0 s hl w (hGφ w hw))
      (fun γ' a' hb => blkapp_small _ w _ selfb dfreeb (fun γ' a' hb => self_small _ w X γ' a' hb hX)
        (fun γ' A hf => dfreeb_small w hw X γ' A hf) a' γ' hb)
      (fun γ' A hf => dfreeb_small w hw X γ' A hf) D γ a h)).
Qed.

Lemma lam1_sem w (hw : G w) X γ t c t' : AC.TSp (lvl w s0) X -> lam1 t = Some (c, t') ->
  Qop g0 kn mdecl w X γ t ≡ Qop g0 kn mdecl w X γ t'.
Proof.
  intros hX. unfold lam1. destruct (dstk t []) as [[[c0 u] stk]|] eqn:e; [|discriminate].
  destruct (cdf c0) as [cb|] eqn:hc; [|discriminate]. destruct (cokb cb u) eqn:hk; [|discriminate].
  destruct (cst_body cb) as [b|] eqn:hb; [|discriminate]. destruct (no_ind_occ kn (subst_instance u b)) eqn:hn; [|discriminate].
  destruct (dbodyk largb stk (subst_instance u b) []) as [t1|] eqn:ed; [|discriminate].
  intros ex. injection ex as _ <-.
  refine (trans (delta_headk w X γ t c0 u stk cb b e hc hk hb hn) _).
  exact (dbodyk_eq w largb _ γ stk _ [] t1 _ ed
    (dbodyk_guard_ab w largb _ γ (fun D a h => largb_sound w hw X γ D a hX h) stk _ [] t1 ed) (eqS_refl _)).
Qed.

Lemma lamw_sem w (hw : G w) X γ (hX : AC.TSp (lvl w s0) X) :
  forall l c t t', lamw c t l = Some t' -> Qop g0 kn mdecl w X γ t ≡ Qop g0 kn mdecl w X γ t'.
Proof.
  intros l; induction l as [|[k d] l IH]; intros c t t' e; cbn [lamw] in e; [discriminate e|].
  destruct (kn_eqf k c); [|exact (IH c t t' e)].
  destruct (islam t).
  - injection e as <-. unfold Qop. rw (interp_unupa _ w γ t). reflexivity.
  - destruct (lam1 t) as [[c' t2]|] eqn:e1; [|discriminate e].
    exact (trans (lam1_sem w hw X γ t c' t2 hX e1) (IH c' t2 t' e)).
Qed.

Lemma lamify_sem w (hw : G w) X γ t t' : AC.TSp (lvl w s0) X -> lamify t = Some t' ->
  Qop g0 kn mdecl w X γ t ≡ Qop g0 kn mdecl w X γ t'.
Proof.
  intros hX. unfold lamify. destruct (lam1 t) as [[c t1]|] eqn:e1; [|discriminate].
  intros e. exact (trans (lam1_sem w hw X γ t c t1 hX e1) (lamw_sem w hw X γ hX cwalk c t1 t' e)).
Qed.

Lemma islamd_eq t bd b : islamd t = Some (bd, b) -> t = lams [bd] b.
Proof. destruct t; cbn; try discriminate. intros e. injection e as <- <-. reflexivity. Qed.

Lemma lopen_sem w (hw : G w) X γ t bd b : AC.TSp (lvl w s0) X -> lopen t = Some (bd, b) ->
  Qop g0 kn mdecl w X γ t ≡ Qop g0 kn mdecl w X γ (lams [bd] b).
Proof.
  intros hX. unfold lopen. destruct (islamd t) as [r|] eqn:e0.
  - intros e. injection e as ->. rw -(islamd_eq _ _ _ e0). reflexivity.
  - destruct (lamify t) as [t'|] eqn:el; [|discriminate]. intros e.
    rw -(islamd_eq _ _ _ e). exact (lamify_sem w hw X γ _ _ hX el).
Qed.

Lemma lstrip_sem w (hw : G w) X (hX : AC.TSp (lvl w s0) X) : forall m t bs b, lstrip m t = Some (bs, b) ->
  forall γ, Qop g0 kn mdecl w X γ t ≡ Qop g0 kn mdecl w X γ (lams bs b).
Proof.
  intros m; induction m as [|m IH]; intros t bs b e γ; cbn [lstrip] in e.
  - injection e as <- <-. reflexivity.
  - destruct (lopen t) as [[bd b0]|] eqn:eo; [|discriminate e].
    destruct (lstrip m b0) as [[bs' b']|] eqn:e1; [|discriminate e]. injection e as <- <-.
    refine (trans (lopen_sem w hw X γ t bd b0 hX eo) _). destruct bd as [[[[na sA] sB] D] Bt].
    cbn [lams]. unfold Qop. cbn [interp].
    destruct (Sort.is_propositional sB); [reflexivity|]. apply lam_ext; [reflexivity|].
    intros a _. exact (IH _ _ _ e1 (scons a γ)).
Qed.

(** The closed check at the empty environment (run 283: shared by
    [dargF_sound] and [dargF_sound_rel]). *)
Lemma dargF_core w (hw : G w) X D a : AC.TSp (lvl w s0) X ->
  dpig lamify (fun s => lvl_leqcb2 φ s0 s) (blkapp blkF dfreeb) dfreeb D a ->
  Qop g0 kn mdecl w X (fun _ => ∅) a ∈ Qop g0 kn mdecl w X (fun _ => ∅) D.
Proof.
  intros hX h.
  exact (fstS (dpig_sound_s (gV g0 kn mdecl (RX X)) w (lvl w s0) lamify _ (blkapp blkF dfreeb) dfreeb
      (fun γ' a' a'' e => lamify_sem w hw X γ' a' a'' hX e)
      (fun s hl => lvl_leqcb2_spec φ s0 s hl w (hGφ w hw))
      (fun γ' a' hγ' hb => blkapp_small_s _ w _ blkF dfreeb
        (fun γ'' a'' hγ'' hb' => match blkb a'' as b return blkb a'' = b -> _ with
          | true => fun e => blkb_small w hw X γ'' a'' e hX
          | false => fun e => htyf w X γ'' a'' hw (ltac:(unfold blkF in hb'; rewrite e in hb'; exact hb')) hX hγ''
          end eq_refl)
        (fun γ'' A hf => dfreeb_small w hw X γ'' A hf) a' γ' hγ' hb)
      (fun γ' A hf => dfreeb_small w hw X γ' A hf) D (fun _ => ∅) a (fun _ => empty_in_univ _) h)).
Qed.

Lemma dargF_sound w (hw : G w) X γ D a : AC.TSp (lvl w s0) X -> dargF D a ->
  Qop g0 kn mdecl w X γ a ∈ Qop g0 kn mdecl w X γ D.
Proof.
  intros hX. unfold dargF. destruct (wfm (fun _ => true) 0 a) eqn:ha; [|discriminate].
  destruct (wfm (fun _ => true) 0 D) eqn:hD; [|discriminate]. intros h.
  have e0 := fun t (hc : wfm (fun _ => true) 0 t) => interp_closed (gV g0 kn mdecl (RX X)) w 0 t (fun _ => ∅) γ
    (fun _ => true) hc (fun n hn' => match Nat.nlt_0_r n hn' with end).
  unfold Qop. refine (transpS (fun z => z ∈ _) (e0 a ha) (transpS (fun z => _ ∈ z) (e0 D hD) _)).
  exact (dargF_core w hw X D a hX h).
Qed.

Lemma sep_in_eqS B S S' : S ≡ S' -> { x ϵ B ∣ x ∈ S } ≡ { x ϵ B ∣ x ∈ S' }.
Proof. intros h. exact (fequal (fun T => { x ϵ B ∣ x ∈ T }) h). Qed.

Lemma map_eqS_fb (p : term -> bool) (f f' : term -> ZFSet) l :
  All (fun t => Box (p t -> f t ≡ f' t)) l -> forallb p l -> map f l ≡ map f' l.
Proof.
  induction 1 as [|x l [h] _ IH]; cbn; [reflexivity|]. intros hb.
  destruct (p x) eqn:hx; [|discriminate hb].
  exact (fequal2 (@cons ZFSet) (h eq_refl) (IH hb)).
Qed.

(** Run 283: the family with its first index shifted to [v]. *)
Definition Xsh (v : ZFSet) (X : ZFSet -> ZFSet) : ZFSet -> ZFSet :=
  fun c => X ⟨ pfst c ; ⟨ v ; psnd (psnd c) ⟩ ⟩.

Lemma Xsh_TSp n v X : AC.TSp n X -> AC.TSp n (Xsh v X).
Proof. intros h c. exact (h _). Qed.

Lemma fpin_sim_box w X v o t :
  Box (forall k γ γ', fpinb o k t -> (forall m, m < k -> γ m ≡ γ' m) -> γ (k + o) ≡ v ->
    Qop g0 kn mdecl w X γ t ≡ Qop g0 kn mdecl w (Xsh v X) γ' t).
Proof.
  unfold Qop. induction t using term_forall_list_ind; constructor; intros k γ γ' ht e ev;
    cbn [fpinb] in ht; try discriminate ht; cbn [interp].
  all: try solve [apply e; now apply Nat.ltb_lt].
  all: try reflexivity.
  all: try solve [destruct IHt as [IH]; exact (IH k γ γ' ht e ev)].
  all: try solve [destruct IHt2 as [IH]; exact (IH k γ γ' ht e ev)].
  - destruct (fpinb o k t1) eqn:h1; [|discriminate ht]. destruct IHt1 as [IH1], IHt2 as [IH2].
    assert (hB : forall a, interp (gV g0 kn mdecl (RX X)) w (scons a γ) t2 ≡
        interp (gV g0 kn mdecl (RX (Xsh v X))) w (scons a γ') t2).
    { intros a. apply (IH2 (S k)); [exact ht| |exact ev].
      intros [|m] hm; [reflexivity|apply e; lia]. }
    destruct Sort.is_propositional.
    + apply propPi_ext; [exact (IH1 k γ γ' h1 e ev)|intros a _; apply hB].
    + apply setPi_ext; [exact (IH1 k γ γ' h1 e ev)|intros a _; apply hB].
  - destruct (fpinb o k t1) eqn:h1; [|discriminate ht]. destruct IHt1 as [IH1], IHt3 as [IH3].
    destruct Sort.is_propositional; [reflexivity|].
    apply lam_ext; [exact (IH1 k γ γ' h1 e ev)|].
    intros a _. apply (IH3 (S k)); [exact ht| |exact ev].
    intros [|m] hm; [reflexivity|apply e; lia].
  - destruct (fpinb o k t3) eqn:h1; [|discriminate ht]. destruct IHt3 as [IH3], IHt4 as [IH4].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal2 app (IH3 k γ γ' h1 e ev) (IH4 k γ γ' ht e ev)).
  - unfold gV. cbn [g_ind]. destruct (inductive_mind i == kn).
    + destruct args as [|a0 l]; [discriminate ht|]. destruct a0; try discriminate ht.
      destruct (n =? k + o) eqn:hn; [|discriminate ht]. apply Nat.eqb_eq in hn. subst n.
      inversion X0 as [|? ? _ X1]; subst.
      assert (hl : map (interp (gV g0 kn mdecl (RX X)) w γ) l ≡ map (interp (gV g0 kn mdecl (RX (Xsh v X))) w γ') l).
      { refine (map_eqS_fb _ _ _ l _ ht). refine (All_impl X1 _). intros t [h]. constructor. intros hp. exact (h k γ γ' hp e ev). }
      cbn [map interp]. unfold fib, RX. apply sep_in_eqS. unfold Xsh, AC.fcode. cbn [enc].
      apply fequal. refine (fequal2 (fun a b => ⟨ a ; b ⟩) (sym (pfst_pair _ _)) _).
      refine (trans (fequal2 (fun a b => ⟨ a ; b ⟩) ev (fequal enc hl)) _).
      apply fequal. exact (sym (trans (fequal psnd (psnd_pair _ _)) (psnd_pair _ _))).
    + apply fequal. refine (map_eqS_fb _ _ _ _ _ ht). refine (All_impl X0 _). intros t [h]. constructor. intros hp. exact (h k γ γ' hp e ev).
  - unfold gV. cbn [g_ctor].
    apply fequal. refine (map_eqS_fb _ _ _ _ _ ht). refine (All_impl X0 _). intros t [h]. constructor. intros hp. exact (h k γ γ' hp e ev).
Qed.

Lemma dargF_sound_rel w (hw : G w) X γ D a : AC.TSp (lvl w s0) X -> dargFr D a ->
  Qop g0 kn mdecl w X γ a ∈ Qop g0 kn mdecl w X γ D.
Proof.
  intros hX. unfold dargFr. destruct (fpo 0 a) as [o|]; [|discriminate].
  destruct (fpinb o 0 a) eqn:ha; [|discriminate]. destruct (fpinb o 0 D) eqn:hD; [|discriminate]. intros h.
  have e0 := fun t (hc : fpinb o 0 t) => match fpin_sim_box w X (γ o) o t with box f =>
    f 0 γ (fun _ => ∅) hc (fun n hn' => match Nat.nlt_0_r n hn' with end) ltac:(reflexivity) end.
  refine (transpS (fun z => z ∈ _) (sym (e0 a ha)) (transpS (fun z => _ ∈ z) (sym (e0 D hD)) _)).
  exact (dargF_core w hw (Xsh (γ o) X) D a (Xsh_TSp _ _ _ hX) h).
Qed.



Lemma darg_transp w (hw : G w) X X' γ D a : AC.TSp (lvl w s0) X' -> dargb D a ->
  interp (gV g0 kn mdecl (RX X)) w γ a ∈ interp (gV g0 kn mdecl (RX X)) w γ D ->
  interp (gV g0 kn mdecl (RX X')) w γ a ∈ interp (gV g0 kn mdecl (RX X')) w γ D.
Proof.
  intros hX' h ha. unfold dargb in h. destruct (no_ind_occ kn a) eqn:hn.
  - refine (transpS (fun z => z ∈ _) (sym (Qop_free g0 kn mdecl w X' γ a hn)) _).
    have ha' := transpS (fun z => z ∈ _) (Qop_free g0 kn mdecl w X γ a hn) ha.
    destruct D; try exact ha'.
    all: refine (transpS (fun z => _ ∈ z) (sym (Qop_free g0 kn mdecl w X' γ _ h)) _).
    all: exact (transpS (fun z => _ ∈ z) (Qop_free g0 kn mdecl w X γ _ h) ha').
  - destruct (dpig lamify (fun s => lvl_leqcb2 φ s0 s) (blkapp blkb dfreeb) dfreeb D a) eqn:hd;
      [|destruct (dargFr D a) eqn:hr;
        [exact (dargF_sound_rel w hw X' γ D a hX' hr)|exact (dargF_sound w hw X' γ D a hX' h)]].
    clear h. rename hd into h.
    exact (fstS (dpig_sound (gV g0 kn mdecl (RX X')) w (lvl w s0) lamify _ (blkapp blkb dfreeb) dfreeb
      (fun γ' a' a'' e => lamify_sem w hw X' γ' a' a'' hX' e)
      (fun s hl => lvl_leqcb2_spec φ s0 s hl w (hGφ w hw))
      (fun γ' a' hb => blkapp_small _ w _ blkb dfreeb (fun γ' a' hb => blkb_small w hw X' γ' a' hb hX')
        (fun γ' A hf => dfreeb_small w hw X' γ' A hf) a' γ' hb)
      (fun γ' A hf => dfreeb_small w hw X' γ' A hf) D γ a h)).
Qed.

Lemma delta_head w X γ t c u args cb b : dspine t [] = Some (c, u, args) -> cdf c = Some cb -> cokb cb u ->
  cb.(cst_body) = Some b -> no_ind_occ kn (subst_instance u b) ->
  Qop g0 kn mdecl w X γ t ≡ qapps w (gV g0 kn mdecl (RX X)) γ
    (interp (gV g0 kn mdecl (RX X)) w γ (subst [] 0 (subst_instance u b))) args.
Proof.
  intros e hc hk hb hn. have h := dspine_sound w (gV g0 kn mdecl (RX X)) γ t [] c u args e.
  cbn [qapps] in h. unfold Qop. refine (trans h (fequal (fun F => qapps w _ γ F args) _)).
  rw PCUICLiftSubst.subst_empty. change ((gV g0 kn mdecl (RX X)).(g_const) c u w) with (g0.(g_const) c u w).
  refine (trans (hcb c cb b u w γ hc hk hb hn) _). exact (sym (Qop_free g0 kn mdecl w X γ _ hn)).
Qed.

Lemma delta_in w (hw : G w) γ t t' : deltab t = Some t' -> forall X, AC.TSp (lvl w s0) X -> forall x,
  x ∈ Qop g0 kn mdecl w X γ t -> x ∈ Qop g0 kn mdecl w X γ t' ∧
  (forall X', AC.TSp (lvl w s0) X' -> x ∈ Qop g0 kn mdecl w X' γ t' -> x ∈ Qop g0 kn mdecl w X' γ t).
Proof.
  unfold deltab. destruct (dstk t []) as [[[c u] stk]|] eqn:e; [|discriminate].
  destruct (cdf c) as [cb|] eqn:hc; [|discriminate]. destruct (cokb cb u) eqn:hk; [|discriminate].
  destruct (cst_body cb) as [b|] eqn:hb; [|discriminate]. destruct (no_ind_occ kn (subst_instance u b)) eqn:hn; [|discriminate].
  intros ed X hX x hx.
  have eX := delta_headk w X γ t c u stk cb b e hc hk hb hn.
  have hx' := transpS (fun z => x ∈ z) eX hx.
  have hg := dbodyk_guard w dargb _ γ stk _ [] t' _ x ed (eqS_refl _) hx'.
  split; [exact (transpS (fun z => x ∈ z) (dbodyk_eq w dargb _ γ stk _ [] t' _ ed hg (eqS_refl _)) hx')|].
  intros X' hX' hx2.
  have hg' := dguardk_transp w dargb _ (gV g0 kn mdecl (RX X')) γ stk _ [] t' ed
    (fun D a h ha => darg_transp w hw X X' γ D a hX' h ha) hg.
  refine (transpS (fun z => x ∈ z) (sym (delta_headk w X' γ t c u stk cb b e hc hk hb hn)) _).
  exact (transpS (fun z => x ∈ z) (sym (dbodyk_eq w dargb _ γ stk _ [] t' _ ed hg' (eqS_refl _))) hx2).
Qed.

(** Run 269: the β/ζ step and the δ step under the same element transfer. *)
Lemma bspine_sound w g γ t : forall acc h args, bspine t acc = Some (h, args) ->
  qapps w g γ (interp g w γ t) acc ≡ qapps w g γ (interp g w γ h) args.
Proof.
  induction t; intros acc h' args' e; cbn [bspine] in e; try discriminate e.
  - destruct acc; [discriminate e|]. injection e as <- <-. reflexivity.
  - destruct (Sort.is_propositional sB) eqn:hs; [discriminate e|].
    refine (trans _ (IHt3 _ _ _ e)); cbn [interp qapps]; rw hs; reflexivity.
Qed.

Lemma red_in w (hw : G w) γ t t' : redb t = Some t' -> forall X, AC.TSp (lvl w s0) X -> forall x,
  x ∈ Qop g0 kn mdecl w X γ t -> x ∈ Qop g0 kn mdecl w X γ t' ∧
  (forall X', AC.TSp (lvl w s0) X' -> x ∈ Qop g0 kn mdecl w X' γ t' -> x ∈ Qop g0 kn mdecl w X' γ t).
Proof.
  unfold redb. destruct (bstk t []) as [[h stk]|] eqn:e.
  - intros ed X hX x hx.
    pose proof (eq_sym (PCUICLiftSubst.subst_empty 0 h)) as es.
    pose (eF := fun X => match es in _ = y return interp (gV g0 kn mdecl (RX X)) w γ h ≡ interp (gV g0 kn mdecl (RX X)) w γ y
      with eq_refl => eqS_refl _ end).
    have eX := bstk_sound w (gV g0 kn mdecl (RX X)) γ t [] h stk e. cbn [qapps map] in eX.
    have hx' := transpS (fun z => x ∈ z) eX hx.
    have hg := dbodyk_guard w dargb _ γ stk _ [] t' _ x ed (eF X) hx'.
    split; [exact (transpS (fun z => x ∈ z) (dbodyk_eq w dargb _ γ stk _ [] t' _ ed hg (eF X)) hx')|].
    intros X' hX' hx2.
    have hg' := dguardk_transp w dargb _ (gV g0 kn mdecl (RX X')) γ stk _ [] t' ed
      (fun D a h ha => darg_transp w hw X X' γ D a hX' h ha) hg.
    have eX' := bstk_sound w (gV g0 kn mdecl (RX X')) γ t [] h stk e. cbn [qapps map] in eX'.
    refine (transpS (fun z => x ∈ z) (sym eX') _).
    exact (transpS (fun z => x ∈ z) (sym (dbodyk_eq w dargb _ γ stk _ [] t' _ ed hg' (eF X'))) hx2).
  - destruct t; try discriminate. intros ed. injection ed as <-.
    pose (ez := fun X => sym (interp_subst0 (gV g0 kn mdecl (RX X)) w t1 t3 γ)
      : Qop g0 kn mdecl w X γ (tLetIn na sB t1 t2 t3 t4) ≡ Qop g0 kn mdecl w X γ (t3 {0 := t1})).
    intros X hX x hx. split; [exact (transpS (fun z => x ∈ z) (ez X) hx)|].
    intros X' hX' hx2. exact (transpS (fun z => x ∈ z) (sym (ez X')) hx2).
Qed.


(** Run 273, T1(b): the free reduction, the argument normalisation and ι. *)
Lemma idelt_eq w γ t t' : idelt t = Some t' -> exS ZFSet (fun y => y ∈ interp g0 w γ t) ->
  interp g0 w γ t ≡ interp g0 w γ t'.
Proof.
  unfold idelt. destruct (dstk t []) as [[[c u] stk]|] eqn:e; [|discriminate].
  destruct (cdf c) as [cb|] eqn:hc; [|discriminate]. destruct (cokb cb u) eqn:hk; [|discriminate].
  destruct (cst_body cb) as [b|] eqn:hb; [|discriminate]. destruct (no_ind_occ kn (subst_instance u b)) eqn:hn; [|discriminate].
  intros ed [y hy].
  have h := dstk_sound w g0 γ t [] c u stk e. cbn [qapps map] in h.
  assert (hF : g0.(g_const) c u w ≡ interp g0 w γ (subst [] 0 (subst_instance u b))).
  { rw PCUICLiftSubst.subst_empty. exact (hcb c cb b u w γ hc hk hb hn). }
  have hy' := transpS (fun z => y ∈ z) h hy.
  have hg := dbodyk_guard w (fun _ _ => true) g0 γ stk _ [] t' _ y ed hF hy'.
  exact (trans h (dbodyk_eq w _ g0 γ stk _ [] t' _ ed hg hF)).
Qed.

Lemma ibeta_eq w γ t t' : ibeta t = Some t' ->
  exS ZFSet (fun y => y ∈ interp g0 w γ t) -> interp g0 w γ t ≡ interp g0 w γ t'.
Proof.
  unfold ibeta. destruct (bstk t []) as [[h stk]|] eqn:e2; [|discriminate]. intros ed [y hy].
  have eh := bstk_sound w g0 γ t [] h stk e2. cbn [qapps map] in eh.
  assert (hF : interp g0 w γ h ≡ interp g0 w γ (subst [] 0 h)) by (rw PCUICLiftSubst.subst_empty; reflexivity).
  have hy' := transpS (fun z => y ∈ z) eh hy.
  have hg := dbodyk_guard w (fun _ _ => true) g0 γ stk _ [] t' _ y ed hF hy'.
  exact (trans eh (dbodyk_eq w _ g0 γ stk _ [] t' _ ed hg hF)).
Qed.

Lemma istn_eq w γ t t' : istn t = Some t' -> exS ZFSet (fun y => y ∈ interp g0 w γ t) ->
  interp g0 w γ t ≡ interp g0 w γ t'.
Proof.
  unfold istn. destruct (iotab bf kn t) as [t1|] eqn:ei.
  - intros e _. injection e as <-. exact (iota_sound bf kn g0 (fstS hio) (fstS (sndS hio)) w γ t _ ei).
  - intros e hy. destruct t; try exact (ibeta_eq w γ _ t' e hy).
    all: injection e as <-; first [reflexivity | exact (sym (interp_subst0 g0 w _ _ γ))].
Qed.

Lemma idel_idelt t c t' : idel t = Some (c, t') -> idelt t = Some t'.
Proof.
  unfold idel. destruct (dstk t []) as [[[c' u] stk]|]; [|discriminate].
  destruct (idelt t) as [t1|]; [|discriminate]. intros e. injection e as _ <-. reflexivity.
Qed.

Lemma inormw_eq w γ l t t' : inormw l t = Some t' -> exS ZFSet (fun y => y ∈ interp g0 w γ t) ->
  interp g0 w γ t ≡ interp g0 w γ t'.
Proof.
  unfold inormw.
  have h := walk_R istn idel (fun _ => false)
    (fun t t' => exS ZFSet (fun y => y ∈ interp g0 w γ t) -> interp g0 w γ t ≡ interp g0 w γ t')
    (fun t _ => eqS_refl _)
    (fun a b c hab hbc hy => let e1 := hab hy in trans e1 (hbc (match hy with exS_intro y hy' => exS_intro _ _ y (transpS (fun z => y ∈ z) e1 hy') end)))
    (fun t t' e => istn_eq w γ t t' e)
    (fun t c t' e => idelt_eq w γ t t' (idel_idelt t c t' e))
    l t.
  destruct (walk istn idel (fun _ => false) l t) as [[a p] t1]. destruct p; [|discriminate].
  intros e. injection e as <-. exact h.
Qed.

Lemma inorma_sound w X γ D a a' : inorma D a = Some a' ->
  Qop g0 kn mdecl w X γ a ∈ Qop g0 kn mdecl w X γ D ->
  forall X', Qop g0 kn mdecl w X' γ a ≡ Qop g0 kn mdecl w X' γ a'.
Proof.
  unfold inorma. destruct (no_ind_occ kn D) eqn:hD; [|discriminate].
  destruct D; try discriminate.
  destruct (io_find bf kn ind) as [[md idecl]|] eqn:hf; [|discriminate].
  destruct (no_ind_occ kn a) eqn:ha; [|discriminate].
  destruct (inormw cwalk a) as [a1|] eqn:en; [|discriminate].
  destruct (no_ind_occ kn a1) eqn:ha1; [|discriminate]. intros e. injection e as <-.
  intros hm X'.
  have hm' := transpS (fun z => z ∈ _) (Qop_free g0 kn mdecl w X γ a ha) hm.
  have hm2 := transpS (fun z => _ ∈ z) (Qop_free g0 kn mdecl w X γ _ hD) hm'.
  cbn [interp] in hm2.
  have hne := sndS (sndS hio) _ _ _ _ _ _ _ hf hm2.
  refine (trans (Qop_free g0 kn mdecl w X' γ a ha) _).
  refine (trans (inormw_eq w γ _ _ _ en hne) _).
  exact (sym (Qop_free g0 kn mdecl w X' γ _ ha1)).
Qed.

Lemma inargs_eq w X γ : forall stk b σ stk', inargs stk b σ = Some stk' ->
  dguard w (gV g0 kn mdecl (RX X)) γ (map snode stk) b σ ->
  forall X' F, qapps w (gV g0 kn mdecl (RX X')) γ F (map snode stk) ≡ qapps w (gV g0 kn mdecl (RX X')) γ F (map snode stk').
Proof.
  induction stk as [|[[[[[na sA] sB0] A] B] a] stk IH]; intros b σ stk' e hg X' F; cbn [inargs] in e; [discriminate e|].
  destruct b; try discriminate e.
  destruct hg as [ha hg]. cbn [map snode qapps].
  destruct (inorma (subst σ 0 b1) a) as [a'|] eqn:hn.
  - injection e as <-. cbn [map snode qapps].
    have ea := inorma_sound w X γ _ a a' hn ha X'.
    refine (trans (qapps_ext w _ γ _ _ _ (fequal (fun z => app F z) ea)) _).
    destruct (inargs stk b3 (a :: σ)) as [r|] eqn:er; [|reflexivity].
    exact (IH _ _ _ er hg X' _).
  - destruct (inargs stk b3 (a :: σ)) as [r|] eqn:er; [|discriminate e]. cbn in e. injection e as <-.
    cbn [map snode qapps]. exact (IH _ _ _ er hg X' _).
Qed.

Lemma iargn_in w (hw : G w) γ t t' : iargn t = Some t' -> forall X, AC.TSp (lvl w s0) X -> forall x,
  x ∈ Qop g0 kn mdecl w X γ t -> x ∈ Qop g0 kn mdecl w X γ t' ∧
  (forall X', AC.TSp (lvl w s0) X' -> x ∈ Qop g0 kn mdecl w X' γ t' -> x ∈ Qop g0 kn mdecl w X' γ t).
Proof.
  unfold iargn. destruct (dstk t []) as [[[c u] stk]|] eqn:e; [|discriminate].
  destruct (cdf c) as [cb|] eqn:hc; [|discriminate]. destruct (cokb cb u) eqn:hk; [|discriminate].
  destruct (cst_body cb) as [b|] eqn:hb; [|discriminate]. destruct (no_ind_occ kn (subst_instance u b)) eqn:hn; [|discriminate].
  destruct (dbodyk (fun _ _ => true) stk (subst_instance u b) []) as [t1|] eqn:ed; [|discriminate].
  destruct (inargs stk (subst_instance u b) []) as [stk'|] eqn:en; [|discriminate].
  destruct (forallb snp stk') eqn:hs; [|discriminate]. intros ex. injection ex as <-.
  intros X hX x hx.
  have eX := delta_headk w X γ t c u stk cb b e hc hk hb hn.
  have hx' := transpS (fun z => x ∈ z) eX hx.
  have hg := dbodyk_guard w (fun _ _ => true) _ γ stk _ [] t1 _ x ed (eqS_refl _) hx'.
  assert (eq : forall X', Qop g0 kn mdecl w X' γ t ≡ Qop g0 kn mdecl w X' γ (mkst (tConst c u) stk')).
  { intros X'. have h := dstk_sound w (gV g0 kn mdecl (RX X')) γ t [] c u stk e. cbn [qapps map] in h.
    refine (trans h _). refine (trans (inargs_eq w X γ stk _ [] stk' en hg X' _) _).
    exact (qapps_mkst w _ γ stk' (tConst c u) hs). }
  split; [exact (transpS (fun z => x ∈ z) (eq X) hx)|].
  intros X' _ hx2. exact (transpS (fun z => x ∈ z) (sym (eq X')) hx2).
Qed.

Lemma iota_in w γ t t' : iotab bf kn (strip_up t) = Some t' -> forall X x,
  x ∈ Qop g0 kn mdecl w X γ t -> x ∈ Qop g0 kn mdecl w X γ t' ∧
  (forall X', x ∈ Qop g0 kn mdecl w X' γ t' -> x ∈ Qop g0 kn mdecl w X' γ t).
Proof.
  intros e.
  assert (eq : forall X, Qop g0 kn mdecl w X γ t ≡ Qop g0 kn mdecl w X γ t').
  { intros X. rw -Qop_up. exact (iota_sound bf kn (gV g0 kn mdecl (RX X)) (fstS hio) (fstS (sndS hio)) w γ _ _ e). }
  intros X x hx. split; [exact (transpS (fun z => x ∈ z) (eq X) hx)|].
  intros X' hx2. exact (transpS (fun z => x ∈ z) (sym (eq X')) hx2).
Qed.


(** Run 281: the family argument read as a λ ([lstep]) has the same value. *)
Lemma lstep_eq w (hw : G w) X γ t t' : AC.TSp (lvl w s0) X -> lstep t = Some t' ->
  Qop g0 kn mdecl w X γ t ≡ Qop g0 kn mdecl w X γ t'.
Proof.
  intros hX. unfold lstep. rw -(Qop_up w X γ t). set t0 := strip_up t. clearbody t0.
  destruct t0; try discriminate.
  destruct (ce_lookup cs ind) as [c|]; [|discriminate].
  destruct (ce_p1 c <? #|args|) eqn:hlt; [|discriminate]. apply Nat.ltb_lt in hlt.
  destruct (strip_lams _ _); [discriminate|].
  destruct (lstrip _ _) as [[bs b]|] eqn:el; [|discriminate].
  intros ex. injection ex as <-.
  have ea := lstrip_sem w hw X hX _ _ _ _ el γ.
  lazymatch goal with |- _ ≡ ?R =>
    refine (@eq_sind _ _ (fun z => Qop g0 kn mdecl w X γ (tInd ind ui z) ≡ R) _ _ (split_nth (ce_p1 c) args (tRel 0) hlt)) end.
  unfold Qop in ea |- *. cbn [interp]. rw !map_app. cbn [map].
  lazymatch goal with |- ?F (?L1 ++ ?A :: ?L2) ≡ ?F (?L1 ++ ?B :: ?L2) => exact (fequal (fun z => F (L1 ++ z :: L2)) ea) end.
Qed.

Lemma nstep_in w (hw : G w) γ t t' : nstep t = Some t' -> forall X, AC.TSp (lvl w s0) X -> forall x,
  x ∈ Qop g0 kn mdecl w X γ t -> x ∈ Qop g0 kn mdecl w X γ t' ∧
  (forall X', AC.TSp (lvl w s0) X' -> x ∈ Qop g0 kn mdecl w X' γ t' -> x ∈ Qop g0 kn mdecl w X' γ t).
Proof.
  unfold nstep. destruct (iargn t) as [t0|] eqn:ea.
  { intros e. injection e as <-. exact (iargn_in w hw γ t _ ea). }
  destruct (redb (strip_up t)) as [t2|] eqn:er.
  - intros e. injection e as <-. intros X hX x hx. rw -Qop_up in hx. destruct (red_in w hw γ _ _ er X hX x hx) as [h1 h2].
    split; [exact h1|]. intros X' hX' hx2. rw -Qop_up. exact (h2 X' hX' hx2).
  - destruct (iotab bf kn (strip_up t)) as [t3|] eqn:ei.
    + intros e X hX x hx. injection e as <-. destruct (iota_in w γ t t3 ei X x hx) as [h1 h2].
      split; [exact h1|]. intros X' _ hx2. exact (h2 X' hx2).
    + intros e X hX x hx. split; [exact (transpS (fun z => x ∈ z) (lstep_eq w hw X γ t t' hX e) hx)|].
      intros X' hX' hx2. exact (transpS (fun z => x ∈ z) (sym (lstep_eq w hw X' γ t t' hX' e)) hx2).
Qed.

Lemma dstep_in w (hw : G w) γ t c t' : dstep t = Some (c, t') -> forall X, AC.TSp (lvl w s0) X -> forall x,
  x ∈ Qop g0 kn mdecl w X γ t -> x ∈ Qop g0 kn mdecl w X γ t' ∧
  (forall X', AC.TSp (lvl w s0) X' -> x ∈ Qop g0 kn mdecl w X' γ t' -> x ∈ Qop g0 kn mdecl w X' γ t).
Proof.
  unfold dstep. destruct (dstk t []) as [[[c' u] stk]|]; [|discriminate].
  destruct (deltab t) as [t1|] eqn:ed; [|discriminate]. intros e. injection e as _ <-. exact (delta_in w hw γ t _ ed).
Qed.

Lemma stepP_in w (hw : G w) γ P t t' : stepP P t = Some t' -> forall X, AC.TSp (lvl w s0) X -> forall x,
  x ∈ Qop g0 kn mdecl w X γ t -> x ∈ Qop g0 kn mdecl w X γ t' ∧
  (forall X', AC.TSp (lvl w s0) X' -> x ∈ Qop g0 kn mdecl w X' γ t' -> x ∈ Qop g0 kn mdecl w X' γ t).
Proof.
  unfold stepP.
  have h := walk_R nstep dstep P
    (fun t t' => forall X, AC.TSp (lvl w s0) X -> forall x,
      x ∈ Qop g0 kn mdecl w X γ t -> x ∈ Qop g0 kn mdecl w X γ t' ∧
      (forall X', AC.TSp (lvl w s0) X' -> x ∈ Qop g0 kn mdecl w X' γ t' -> x ∈ Qop g0 kn mdecl w X' γ t))
    (fun t X _ x hx => mkAndS hx (fun X' _ h => h))
    (fun a b c hab hbc X hX x hx => match hab X hX x hx with mkAndS a1 a2 => match hbc X hX x a1 with mkAndS b1 b2 =>
       mkAndS b1 (fun X' hX' hx2 => a2 X' hX' (b2 X' hX' hx2)) end end)
    (fun t t' e => nstep_in w hw γ t t' e) (fun t c t' e => dstep_in w hw γ t c t' e) cwalk t.
  destruct (walk nstep dstep P cwalk t) as [[a p] t1]. destruct a; [|discriminate].
  intros e. injection e as <-. exact h.
Qed.

Lemma stepP_P P t t' : stepP P t = Some t' -> P t'.
Proof.
  unfold stepP. have h := walk_P nstep dstep P cwalk t.
  destruct (walk nstep dstep P cwalk t) as [[a p] t1]. destruct a; [|discriminate].
  intros e. injection e as <-. exact (h eq_refl).
Qed.

Lemma acc_transfer m F F' A B g : (forall X, AC.TSp m X -> forall x, x ∈ F X -> x ∈ F' X ∧
    (forall X', AC.TSp m X' -> x ∈ F' X' -> x ∈ F X')) ->
  AC.AccR m F' A B g -> AC.AccR m F A B g.
Proof.
  intros h h' X hX x hx. destruct (h X hX x hx) as [h1 h2]. destruct (h' X hX x h1) as [a1 [a2 a3]].
  split; [exact a1|split; [exact a2|]]. intros X' hX' hb. exact (h2 X' hX' (a3 X' hX' hb)).
Qed.

Lemma field_dred t : field_okb t -> field0b (dred t) /\ (field0b t = false -> stepP field0b t = Some (dred t)).
Proof.
  unfold field_okb, dred. destruct (field0b t) eqn:h0; [intros _; split; [exact h0|discriminate]|].
  destruct (stepP field0b t) as [t'|] eqn:e; [intros _; split; [exact (stepP_P _ _ _ e)|reflexivity]|discriminate].
Qed.

Lemma field_acc w (hw : G w) γ t : field_okb t ->
  AC.AccR (lvl w s0) (fun X => Qop g0 kn mdecl w X γ t) (fA w t) (fB w t γ) (fG w t γ).
Proof.
  intros hf. destruct (field_dred t hf) as [h0 hd]. unfold fA, fB, fG.
  destruct (field0b t) eqn:e.
  - have ed : dred t = t by (unfold dred; rw e; reflexivity). rw ed. exact (field0_acc w hw γ t e).
  - refine (acc_transfer _ _ _ _ _ _ (stepP_in w hw γ _ t _ (hd eq_refl)) (field0_acc w hw γ _ h0)).
Qed.

Lemma field_small w (hw : G w) X γ t : field_okb t -> AC.TSp (lvl w s0) X -> (forall m, γ m ∈ 𝕍 (lvl w s0)) ->
  Qop g0 kn mdecl w X γ t ∈ 𝕍 (lvl w s0).
Proof.
  intros hf hX hγ. destruct (field_dred t hf) as [h0 hd]. destruct (field0b t) eqn:e.
  - exact (field0_small w hw X γ t e hX hγ).
  - refine (sub_small _ _ _ _ (field0_small w hw X γ _ h0 hX hγ)).
    intros x hx. destruct (stepP_in w hw γ _ t _ (hd eq_refl) X hX x hx) as [h _]. exact h.
Qed.

Lemma fA_small w (hw : G w) t : fA w t ∈ 𝕍 (lvl w s0).
Proof.
  unfold fA, fA0. set (t' := dred t). destruct (selfb t') eqn:hs; [apply oneS_in_univ|].
  destruct (contb t') eqn:hc; [exact (fAc_small w hw t' hc)|].
  destruct (cont2b t') eqn:hc2; [exact (fA2_small w hw t' hc2)|apply empty_in_univ].
Qed.

(** ** The block's fields, and its access data *)

Definition allfields : list term :=
  flat_map (fun idecl => flat_map (fun cdecl => map decl_type (zt cdecl)) idecl.(ind_ctors)) mdecl.(ind_bodies).

Definition fld (j k i : nat) : term :=
  match nth_error mdecl.(ind_bodies) j with
  | Some idecl => match nth_error idecl.(ind_ctors) k with
    | Some cdecl => match nth_error (zt cdecl) i with Some d => d.(decl_type) | None => tRel 0 end
    | None => tRel 0 end
  | None => tRel 0 end.

Definition qAb (w : valuation) : ZFSet := union_list (map (fA w) allfields).
Definition qB w j k i γ := fB w (fld j k i) γ.
Definition qG w j k i γ := fG w (fld j k i) γ.

Lemma fld_in j idecl k cdecl i d : nth_error mdecl.(ind_bodies) j = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some cdecl -> nth_error (zt cdecl) i = Some d ->
  fld j k i = d.(decl_type) /\ In d.(decl_type) allfields.
Proof.
  intros hj hk hi. unfold fld. rw hj hk hi. split; [reflexivity|].
  apply in_flat_map. exists idecl. split; [exact (nth_error_In _ _ hj)|].
  apply in_flat_map. exists cdecl. split; [exact (nth_error_In _ _ hk)|].
  apply in_map. exact (nth_error_In _ _ hi).
Qed.

Lemma union_list_sub l a : In a l -> a ⊂ union_list l.
Proof.
  induction l as [|b l IH]; cbn; [easy|]. intros [->|h] x hx; apply inSetUnion; [left; exact hx|right; exact (IH h x hx)].
Qed.

Lemma qAb_small w (hw : G w) : qAb w ∈ 𝕍 (lvl w s0).
Proof.
  unfold qAb. apply union_list_in_univ. induction allfields as [|t l IH]; cbn; [exact ttS|].
  exact (mkAndS (fA_small w hw t) IH).
Qed.

Definition block_okb : bool :=
  (if (if (if (if (if (if forallb field_okb allfields then forallb (qbody_ok kn mdecl) mdecl.(ind_bodies) else false) then qass_tel mdecl.(ind_params) else false) then (#|mdecl.(ind_params)| =? mdecl.(ind_npars)) else false) then qsortsb s0 (ptel mdecl) else false) then negb (Sort.is_propositional s0) else false) then (subst_instance_sort (abstract_ind_instance mdecl) s0 == s0) else false).

Context (hb : block_okb).

Lemma block_parts : [/\ forallb field_okb allfields, forallb (qbody_ok kn mdecl) mdecl.(ind_bodies),
  qass_tel mdecl.(ind_params), #|mdecl.(ind_params)| = mdecl.(ind_npars),
  qsortsb s0 (ptel mdecl), Sort.is_propositional s0 = false &
  subst_instance_sort (abstract_ind_instance mdecl) s0 = s0].
Proof.
  move: hb. unfold block_okb. intros h.
  apply andb_prop in h as [h h7]. apply andb_prop in h as [h h6]. apply andb_prop in h as [h h5].
  apply andb_prop in h as [h h4]. apply andb_prop in h as [h h3]. apply andb_prop in h as [h1 h2].
  split; try assumption; [exact (proj1 (Nat.eqb_eq _ _) h4)|exact (negbTE h6)|exact (eqb_eq _ _ h7)].
Qed.

Definition qGp (w : valuation) (pv : list ZFSet) : SProp := forall i, nth i pv ∅ ∈ 𝕍 (lvl w s0).

Lemma block_hinv w w' : vagree w w' -> lvl w s0 = lvl w' s0.
Proof. intros h. unfold lvl. now rw (to_csort_agree w w' s0 h). Qed.

Lemma block_hwa w : lvl (subst_instance_valuation (abstract_ind_instance mdecl) w) s0 = lvl w s0.
Proof. destruct block_parts as [? ? ? ? ? ? h]. rw -lvl_subst_instance. now rw h. Qed.

Lemma block_hacc w j idecl k cdecl i d γ : G w -> nth_error mdecl.(ind_bodies) j = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some cdecl -> nth_error (zt cdecl) i = Some d ->
  AC.AccR (lvl w s0) (fun X => Qop g0 kn mdecl w X γ d.(decl_type)) (qAb w) (qB w j k i γ) (qG w j k i γ).
Proof.
  intros hw hj hk hi. destruct (fld_in j idecl k cdecl i d hj hk hi) as [ef hin].
  unfold qB, qG. rw ef. destruct block_parts as [hf ? ? ? ? ? ?].
  apply (acc_widen _ _ (fA w d.(decl_type))).
  - apply union_list_sub. apply in_map. exact hin.
  - apply (field_acc w hw). exact (proj1 (forallb_forall _ _) hf _ hin).
Qed.

Lemma block_hfs w j idecl k cdecl i d X pv bs : G w -> nth_error mdecl.(ind_bodies) j = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some cdecl -> nth_error (zt cdecl) i = Some d ->
  qGp w pv -> #|bs| = i -> (forall b, In b bs -> b ∈ 𝕍 (lvl w s0)) -> AC.TSp (lvl w s0) X ->
  Qop g0 kn mdecl w X (pushl bs (pushl pv junk)) d.(decl_type) ∈ 𝕍 (lvl w s0).
Proof.
  intros hw hj hk hi hp _ hbs hX. destruct (fld_in j idecl k cdecl i d hj hk hi) as [_ hin].
  destruct block_parts as [hf ? ? ? ? ? ?].
  apply (field_small w hw); [exact (proj1 (forallb_forall _ _) hf _ hin)|exact hX|].
  apply pushl_small; [apply pushl_small; [intros; apply empty_in_univ|exact hp]|].
  intros m. destruct (Nat.lt_ge_cases m #|bs|) as [h|h].
  - apply hbs. apply nth_In. exact h.
  - rw nth_overflow; [exact h|]. apply empty_in_univ.
Qed.

Lemma block_hGp_in R w pv (_ : G w) : #|pv| = mdecl.(ind_npars) -> tsat (gV g0 kn mdecl R) w (ptel mdecl) junk pv -> qGp w pv.
Proof.
  intros hl ht. destruct block_parts as [? ? ? hn hq hs ?].
  refine (tsat_sorts _ w s0 hs _ hq junk pv _ ht). unfold ptel. rw List.length_rev. lia.
Qed.

Theorem block_ctor_mono : ctor_mono_on g0 kn mdecl G.
Proof.
  destruct block_parts as [? hbo hpa hn ? ? ?].
  refine (qnested_ctor_mono g0 kn mdecl qGp G hGc (fun w => lvl w s0) qAb qAb_small qB qG (fun w j idecl k cdecl i d pv bs hw hj hk hi _ _ => block_hacc w j idecl k cdecl i d _ hw hj hk hi) block_hfs
    (fun j idecl h => proj1 (forallb_forall _ _) hbo _ (nth_error_In _ _ h)) hg0 block_hinv block_hwa
    _ _ hpa hn block_hGp_in).
  - intros w w' pv h hp i. rw -(block_hinv w w' h). exact (hp i).
  - intros w pv. split; intros hp i; [rw -(block_hwa w)|rw (block_hwa w)]; exact (hp i).
Qed.

Theorem block_small w (hw : G w) j args :
  fib (bbnd mdecl (subst_instance_valuation (abstract_ind_instance mdecl) w))
    (block_lfp g0 kn mdecl (subst_instance_valuation (abstract_ind_instance mdecl) w)) j args ∈ 𝕍 (lvl w s0).
Proof.
  destruct block_parts as [? hbo hpa hn ? ? ?].
  refine (qnested_lfp_small g0 kn mdecl qGp G hGc (fun w => lvl w s0) qAb qAb_small qB qG (fun w j idecl k cdecl i d pv bs hw hj hk hi _ _ => block_hacc w j idecl k cdecl i d _ hw hj hk hi) block_hfs
    (fun j idecl h => proj1 (forallb_forall _ _) hbo _ (nth_error_In _ _ h)) hg0 block_hinv block_hwa
    _ _ hpa hn block_hGp_in w hw j args).
  - intros w1 w' pv h hp i. rw -(block_hinv w1 w' h). exact (hp i).
  - intros w1 pv. split; intros hp i; [rw -(block_hwa w1)|rw (block_hwa w1)]; exact (hp i).
Qed.
End Block.

(** ** Earlier recursive blocks (run 260)

    The first inductive declaration of a name in an environment, kept when
    its block is recursive: its types lie in the bound [bbnd] of the
    block. *)
Fixpoint ind_find (kn : kername) (decls : global_declarations) : option mutual_inductive_body :=
  match decls with
  | [] => None
  | (kn', InductiveDecl md) :: rest => if kn == kn' then Some md else ind_find kn rest
  | (kn', ConstantDecl _) :: rest => if kn == kn' then None else ind_find kn rest
  end.

Definition bf_of (decls : global_declarations) (kn : kername) : option mutual_inductive_body :=
  match ind_find kn decls with
  | Some md => Some md
  | None => None
  end.

Lemma bf_of_ok decls kn md j idecl u w args : bf_of decls kn = Some md ->
  nth_error md.(ind_bodies) j = Some idecl ->
  block_noocc kn md = false \/ Sort.is_propositional idecl.(ind_sort) = true ->
  (genv_of decls).(g_ind) (mkInd kn j) u w args ⊂ bbnd md (subst_instance_valuation u w) j.
Proof.
  unfold bf_of. induction decls as [|[kn' [cb|md']] rest IH]; cbn; try discriminate.
  - destruct (kn == kn'); [discriminate|exact IH].
  - unfold ind_of. cbn. destruct (kn == kn') eqn:e.
    + apply eqb_eq in e. subst kn'. intros h hj hc. injection h as e'. subst md'.
      unfold bbnd. rw hj. destruct (block_noocc kn md) eqn:hn.
      * destruct hc as [hc|hc]; [discriminate|]. intros x hx.
        apply ZFincomp in hx. destruct hx as [hx _]. apply ZFincomp in hx.
        destruct hx as [hx _]. unfold ind_carrier in hx. rw hc in hx. rw hc. exact hx.
      * intros x hx. apply ZFincomp in hx. rw hj in hx. exact (fstS hx).
    + exact IH.
Qed.


(** The first constant declaration of a name (run 261). *)
Fixpoint cst_find (kn : kername) (decls : global_declarations) : option constant_body :=
  match decls with
  | [] => None
  | (kn', ConstantDecl cb) :: rest => if kn == kn' then Some cb else cst_find kn rest
  | (kn', InductiveDecl _) :: rest => if kn == kn' then None else cst_find kn rest
  end.

End ModelNestedAuto.
