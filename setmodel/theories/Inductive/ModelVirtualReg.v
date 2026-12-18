(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config UnivConstraintType Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping PCUICUnivSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ZFLibrary ModelSets ModelInterp ModelContAuto ModelNestedAuto ModelContRedex ModelTupleField ModelNestJoin ModelVirtualMember ModelVirtualNest.

(** * Registration of a nested block through its virtual member (run 288)

    The pieces of the [heq] argument of [vnest_ccomp_of] for a
    single-body block used as a container at its family parameter [p1]:
    the typed-parameter guards [vGp] of the block and of its virtual
    member agree up to [setq] ([vGp_setq], [vGp_setq_inv]). *)

Module ModelVirtualReg (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelVirtualNest.ModelVirtualNest Z C.
Import AC.L.

Lemma vptyq kn p1 md b q : ind_bodies md = [b] -> ptyq kn (vmd kn p1 md) q = ptyq kn md q.
Proof. destruct md as [? ? ? ? bodies ? ?]. cbn. intros ->. destruct b. reflexivity. Qed.

Lemma vpl_shift (l : list ZFSet) γ i : pushl l γ (#|l| + i) = γ i.
Proof. induction l as [|a l IH] in γ, i |- *; [reflexivity|]. cbn [pushl length]. replace (S #|l| + i) with (#|l| + S i) by lia. exact (IH _ _). Qed.

Lemma vpl_lt (l : list ZFSet) γ i : i < #|l| -> pushl l γ i = nth (#|l| - S i) l ∅.
Proof.
  induction l as [|a l IH] in γ, i |- *; cbn [length]; [lia|]. intros h. cbn [pushl].
  destruct (Nat.eq_dec i #|l|) as [->|hn].
  - have e := vpl_shift l (scons a γ) 0. rewrite Nat.add_0_r in e. rewrite e Nat.sub_diag. reflexivity.
  - rewrite (IH _ i ltac:(lia)). replace (S #|l| - S i) with (S (#|l| - S i)) by lia. reflexivity.
Qed.

Lemma pushl_setq p1 D pv q : p1 < #|pv| ->
  pushl (setq p1 D pv) junk q = if q =? #|pv| - S p1 then D else pushl pv junk q.
Proof.
  intros hp. destruct (Nat.ltb_spec q #|pv|) as [hq|hq].
  - rewrite (vpl_lt (setq p1 D pv)); [rewrite setq_len; lia|]. rewrite setq_len (vpl_lt _ _ _ hq).
    unfold setq, mapi. rewrite (vnth_setq_rec p1 D pv 0 (#|pv| - S q)); [lia|]. cbn.
    destruct (Nat.eqb_spec q (#|pv| - S p1)) as [e|e]; destruct (eqb_spec (#|pv| - S q) p1) as [e'|e']; try reflexivity; lia.
  - have e1 := vpl_shift (setq p1 D pv) junk (q - #|pv|). have e2 := vpl_shift pv junk (q - #|pv|).
    rewrite setq_len in e1. replace (#|pv| + (q - #|pv|)) with q in e1, e2 by lia.
    rewrite e1 e2. destruct (Nat.eqb_spec q (#|pv| - S p1)); [lia|reflexivity].
Qed.

Lemma nth_setq p1 D pv i : nth i (setq p1 D pv) ∅ = if i =? p1 then (if i <? #|pv| then D else ∅) else nth i pv ∅.
Proof.
  destruct (Nat.ltb_spec i #|pv|) as [hi|hi].
  - unfold setq, mapi. rewrite (vnth_setq_rec p1 D pv 0 i hi). cbn.
    destruct (eqb_spec i p1); destruct (Nat.eqb_spec i p1); try reflexivity; congruence.
  - rewrite !nth_overflow; [rewrite setq_len; lia|lia|]. now destruct (i =? p1).
Qed.

Section VGp.
Context (g0 : genv) (kn : kername) (md : mutual_inductive_body) (b : one_inductive_body)
  (hb : ind_bodies md = [b]) (s0 : sort) (p1 : nat) (w : valuation) (D : ZFSet) (pv : list ZFSet)
  (hl : #|pv| = ind_npars md) (hp1 : p1 < ind_npars md).

Lemma vGp_setq (hD : D ∈ 𝕍 (lvl w s0))
  (hDT : forall T γ', ptyq kn md (ind_npars md - S p1) = Some T -> D ∈ interp g0 w γ' T) :
  vGp g0 kn md s0 w pv -> vGp g0 kn (vmd kn p1 md) s0 w (setq p1 D pv).
Proof.
  intros [hq ht]. split.
  - intros i. rewrite nth_setq. destruct (i =? p1); [|exact (hq i)]. destruct (i <? #|pv|); [exact hD|]. have h0 := hq #|pv|. rewrite nth_overflow in h0; [lia|exact h0].
  - intros q T hT γ'. rewrite (vptyq kn p1 md b q hb) in hT. rewrite pushl_setq; [lia|].
    destruct (Nat.eqb_spec q (#|pv| - S p1)) as [e|e]; [|exact (ht q T hT γ')].
    rewrite hl in e. subst q. exact (hDT T γ' hT).
Qed.

Lemma vGp_setq_inv (hF : nth p1 pv ∅ ∈ 𝕍 (lvl w s0))
  (hFT : forall T γ', ptyq kn md (ind_npars md - S p1) = Some T -> nth p1 pv ∅ ∈ interp g0 w γ' T) :
  vGp g0 kn (vmd kn p1 md) s0 w (setq p1 D pv) -> vGp g0 kn md s0 w pv.
Proof.
  intros [hq ht]. split.
  - intros i. destruct (Nat.eqb_spec i p1) as [e|e]; [subst i; exact hF|].
    have h := hq i. rewrite nth_setq in h. now rewrite (proj2 (Nat.eqb_neq _ _) e) in h.
  - intros q T hT γ'. have h := ht q T. rewrite (vptyq kn p1 md b q hb) in h. specialize (h hT γ').
    rewrite pushl_setq in h; [lia|].
    destruct (Nat.eqb_spec q (#|pv| - S p1)) as [e|e]; [|exact h].
    rewrite hl in e. subst q. rewrite (vpl_lt pv junk (ind_npars md - S p1) ltac:(lia)).
    replace (#|pv| - S (ind_npars md - S p1)) with p1 by lia. exact (hFT T γ' hT).
Qed.
End VGp.

(** Run 288: the container of a nested block read through its virtual
    member, from the equation of its fibres with the least tuple [N]. *)
Definition vnest_ccomp_reg g0 kn p1 md b (hb : md.(ind_bodies) = [b]) (hp1 : p1 < md.(ind_npars)) w n
  (Ds : list ZFSet) (D : ZFSet) (Gp Gp' : valuation -> list ZFSet -> SProp) A B g
  (hacc : AC.AccC n (QΦ g0 kn (vmd kn p1 md) Gp' w) A B g) (hA : A ∈ 𝕍 n)
  (hm : AC.Maps n (QΦ g0 kn (vmd kn p1 md) Gp' w))
  (hΦm : AC.Maps n (QΦ g0 kn md Gp w)) (hΦo : AC.Mono n (QΦ g0 kn md Gp w))
  (hΦs : AC.TSp n (AC.mu n (QΦ g0 kn md Gp w)))
  (hDl : #|Ds| = #|vdoms (vptype p1 md)|)
  (hFb : forall F, AC.TSp n F -> forall l, #|l| = #|vdoms (vptype p1 md)| ->
     appN (lamN Ds (fun l => F (enc l))) l ⊂ bbnd (vmd kn p1 md) (subst_instance_valuation (abstract_ind_instance md) w) 1)
  (hcl : forall X' A γ1 γ2, In A (map (fun '(_, _, A) => A) (vdoms (vptype p1 md))) ->
     interp (gV g0 kn (vmd kn p1 md) (RX X')) w γ1 A ≡ interp (gV g0 kn (vmd kn p1 md) (RX X')) w γ2 A)
  (hns : Sort.is_propositional (vsort md) = false)
  (hDs : forall X' γ', map (fun '(_, _, A) => interp (gV g0 kn (vmd kn p1 md) (RX X')) w γ' A) (vdoms (vptype p1 md)) ≡ Ds)
  (hGp1 : forall F, AC.TSp n F -> forall pv, #|pv| = ind_npars md -> nth p1 pv ∅ ≡ lamN Ds (fun l => F (enc l)) ->
     Gp w pv -> Gp' w (setq p1 D pv))
  (hGp2 : forall F, AC.TSp n F -> forall pv, #|pv| = ind_npars md -> nth p1 pv ∅ ≡ lamN Ds (fun l => F (enc l)) ->
     Gp' w (setq p1 D pv) -> Gp w pv)
  (ni : nat)
  (hct : forall cdecl, In cdecl b.(ind_ctors) -> vctor_ok kn p1 md cdecl /\ #|cdecl.(cstr_indices)| = ni)
  (C : list ZFSet -> ZFSet) (mk : (ZFSet -> ZFSet) -> list ZFSet -> list ZFSet)
  (hC : forall F idx, AC.TSp n F ->
     C (mk F idx) ≡ AC.mu n (QΦ g0 kn md Gp w) (AC.fcode 0 (insF p1 (lamN Ds (fun l => F (enc l))) idx))) :
  ccomp n C mk :=
  vnest_ccomp_of n (QΦ g0 kn (vmd kn p1 md) Gp' w) (vDom Ds) A B g hacc hA hm C mk
    (fun idx => AC.fcode 0 (setq p1 D (insF p1 ∅ idx)))
    (fun F idx hF =>
      trans (hC F idx hF) (sym (vnest_heq g0 kn p1 md b hb hp1 w n F Ds D Gp Gp'
        (fstS (vnest_inner n _ (vDom Ds) A B g F hacc hA hm hF))
        (fstS (sndS (vnest_inner n _ (vDom Ds) A B g F hacc hA hm hF)))
        (sndS (sndS (vnest_inner n _ (vDom Ds) A B g F hacc hA hm hF)))
        hΦm hΦo hΦs hDl (hFb F hF) hcl hns hDs (hGp1 F hF) (hGp2 F hF) ni hct idx))).


(** ** Discharging [vnest_ccomp_reg] at a registered block (run 289)

    [vregck] checks, on the block and its family position [p1], what the
    side conditions of [vnest_ccomp_reg] and [vblock_fib] need beyond the
    two block checks ([vblock_okb] of the block and of its virtual-member
    block): the family's domains are closed and [kn]-free, the parameters
    are closed assumptions, no projections, and every constructor is
    [vctor_ok] ([vctor_okb], reflected).  [vreg_ccompG] is then the
    container of the block at [p1]. *)

Definition vctor_okb kn p1 md (cdecl : constructor_body) : bool :=
  forallb (fun '(i, d) => vsafe kn p1 #|vdoms (vptype p1 md)| (md.(ind_npars) + (0 + i) - S p1) 0 d.(decl_type))
    (combine (seq 0 #|zt cdecl|) (zt cdecl)) &&
  forallb (fun t => noccur_between (#|zt cdecl| + (md.(ind_npars) - S p1)) 1 t) (zidx cdecl).

Lemma vctor_okb_sound kn p1 md cdecl : vctor_okb kn p1 md cdecl -> vctor_ok kn p1 md cdecl.
Proof.
  unfold vctor_okb, vctor_ok. move/andP => [h1 h2]. split; [|exact h2].
  intros i d he. have hin : In (i, d) (combine (seq 0 #|zt cdecl|) (zt cdecl)).
  { have hl := nth_error_Some_length he.
    apply nth_error_In with (n := i). apply nth_error_combine; [|exact he].
    rewrite nth_error_seq. destruct (Nat.ltb_spec i #|zt cdecl|); [reflexivity|lia]. }
  exact (proj1 (forallb_forall _ _) h1 _ hin).
Qed.

Lemma mkfamN_insF p1 Dsf F idx : mkfamN p1 Dsf enc F idx = insF p1 (lamN (Dsf idx) (fun l => F (enc l))) idx.
Proof. reflexivity. Qed.

Lemma famDs_const gb md p1 s0 w idx :
  forallb (wfm (fun _ => true) 0) (pidoms 0 (famdP md p1 s0).(decl_type)) ->
  famDs gb md p1 s0 w idx ≡ famDs gb md p1 s0 w [].
Proof.
  unfold famDs. intros h. induction (pidoms 0 _) as [|d l IH]; [exact (eqS_refl _)|].
  cbn in h |- *. destruct (andb_prop _ _ h) as [h1 h2].
  have e := interp_closed gb w 0 d (pushl (padF p1 (firstn p1 idx)) junk) (pushl (padF p1 (firstn p1 [])) junk) _ h1 (fun n hn => ltac:(lia)).
  exact (trans (fequal (fun x => x :: _) e) (fequal (cons _) (IH h2))).
Qed.

Definition ccompG_fun {Q : Prop} {n C mk} A B g (f : Q -> ccomp n C mk)
  (eA : forall q, cc_A (f q) ≡ A) (eB : forall q, cc_B (f q) ≡ B) (eg : forall q, cc_g (f q) ≡ g) : ccompG Q n C mk.
Proof.
  refine {| cg_A := A; cg_B := B; cg_g := g |}.
  - intros q. exact (transpS (fun X => X ∈ 𝕍 n) (eA q) (cc_hA (f q))).
  - intros q idx. exact (transpS (fun X => AC.AccR n _ _ (X idx) _) (eB q)
      (transpS (fun X => AC.AccR n _ _ _ (X idx)) (eg q) (transpS (fun X => AC.AccR n _ X _ _) (eA q) (cc_acc (f q) idx)))).
  - intros q. exact (cc_small (f q)).
Defined.

Definition ctor_ni (b : one_inductive_body) : nat :=
  match b.(ind_ctors) with c :: _ => #|c.(cstr_indices)| | [] => 0 end.

Definition vdomsA (T : term) : list term := map (fun '(_, _, A) => A) (vdoms T).

Definition vregck kn md p1 s0 (fs : term -> bool) (lb : sort -> bool) : bool :=
  let T := vptype p1 md in
  (* run 290: lazy [&&], same left-nested shape *)
  (if (if (if (if (if (if (if (if (if (if (if (if (if ((famdP md p1 s0).(decl_type) == T)
   then (pidoms 0 T == vdomsA T) else false)
   then forallb (wfm (fun c => negb (kn == c)) 0) (vdomsA T) else false)
   then forallb (wfm xpredT 0) (vdomsA T) else false)
   then negb (Sort.is_propositional s0) else false)
   then forallb fs (vdomsA T) else false)
   then pi_okgb lb fs 0 T else false)
   then forallb (fun q => isSome (ptyq kn md q)) (seq 0 md.(ind_npars)) else false)
   then forallb (fun d => wfm (fun c => negb (kn == c)) 0 d.(decl_type)) md.(ind_params) else false)
   then tclosed (fun c => negb (kn == c)) 0 (ptel md) else false)
   then (md.(ind_npars) == context_assumptions md.(ind_params)) else false)
   then forallb (fun b => match b.(ind_projs) with [] => true | _ => false end) md.(ind_bodies) else false)
   then forallb (fun b => forallb (fun c => vctor_okb kn p1 md c && (#|c.(cstr_indices)| == ctor_ni b)) b.(ind_ctors)) md.(ind_bodies) else false)
   then (#|md.(ind_params)| == md.(ind_npars)) else false).

(** Run 290: [vregck] is the old [&&] chain (by conversion). *)
Lemma vregck_andb kn md p1 s0 (fs : term -> bool) (lb : sort -> bool) : vregck kn md p1 s0 fs lb =
  let T := vptype p1 md in
  ((famdP md p1 s0).(decl_type) == T) && (pidoms 0 T == vdomsA T) &&
  forallb (wfm (fun c => negb (kn == c)) 0) (vdomsA T) && forallb (wfm xpredT 0) (vdomsA T) &&
  negb (Sort.is_propositional s0) && forallb fs (vdomsA T) && pi_okgb lb fs 0 T &&
  forallb (fun q => isSome (ptyq kn md q)) (seq 0 md.(ind_npars)) &&
  forallb (fun d => wfm (fun c => negb (kn == c)) 0 d.(decl_type)) md.(ind_params) &&
  tclosed (fun c => negb (kn == c)) 0 (ptel md) &&
  (md.(ind_npars) == context_assumptions md.(ind_params)) &&
  forallb (fun b => match b.(ind_projs) with [] => true | _ => false end) md.(ind_bodies) &&
  forallb (fun b => forallb (fun c => vctor_okb kn p1 md c && (#|c.(cstr_indices)| == ctor_ni b)) b.(ind_ctors)) md.(ind_bodies) &&
  (#|md.(ind_params)| == md.(ind_npars)).
Proof. reflexivity. Qed.

Section VR.
Context (g0 : genv) (kn : kername) (mdecl : mutual_inductive_body) (cs : list centry)
  (G : valuation -> Prop) (hGc : gclosed G) (hcs : cont_env G g0 cs) (s0 : sort)
  (φ : UnivConstraintSet.t) (bf : kername -> option mutual_inductive_body)
  (cdf : kername -> option constant_body) (cwalk : global_declarations).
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
  (hcb : forall c cb b u w γ, cdf c = Some cb -> cokb cb u -> cb.(cst_body) = Some b ->
     no_ind_occ kn (subst_instance u b) -> g0.(g_const) c u w ≡ interp g0 w γ (subst_instance u b))
  (* run 271: the pair types of earlier blocks *)
  (hpair : forall kn' md sA sB idecl u w a b, bf kn' = Some md -> pairv kn' md = Some (sA, sB, idecl) ->
     pair_sem (g0.(g_ind) (mkInd kn' 0) u w [a; b]) u w sA sB a b)
  (* run 275: the dependent pair types of earlier blocks *)
  (hsig : forall kn' md sA s1 s2 sB idecl u w a b, bf kn' = Some md -> sigv kn' md = Some (sA, s1, s2, sB, idecl) ->
     sig_sem (g0.(g_ind) (mkInd kn' 0) u w [a; b]) u w sA s1 s2 sB a b)
  (* run 273 *)
  (hio : iota_sem bf kn g0)
  (htup : forall kn' md idecl cdecl PTs CTs u w pv x, bf kn' = Some md -> tupv kn' md = Some (idecl, cdecl, PTs, CTs) ->
     G w -> #|u| = 0 -> #|pv| = #|PTs| -> forallb (no_ind_occ kn) (PTs ++ CTs) ->
     x ∈ g0.(g_ind) (mkInd kn' 0) u w pv ↔
     (tfit g0 (subst_instance_valuation u w) PTs junk pv ∧
      exS (list ZFSet) (fun bs => ffit g0 (subst_instance_valuation u w) (ctx_env #|PTs| (List.rev pv) junk) CTs bs ∧
        x ≡ ⟨ tag 0 ; enc bs ⟩))).

Context (fs : term -> bool) (hfs : fs_sound g0 (fun w => lvl w s0) G fs)
  (lb : sort -> bool) (hlb : forall w s, G w -> lb s -> lvl w s <= lvl w s0)
  (p1 : nat) (b : one_inductive_body) (hb : mdecl.(ind_bodies) = [b]) (hp1 : p1 < mdecl.(ind_npars))
  (hs : b.(ind_sort) = s0)
  (hvb : vblock_okb kn mdecl cs s0 φ bf cdf cwalk = true)
  (hvv : vblock_okb kn (vmd kn p1 mdecl) cs s0 φ bf cdf cwalk = true)
  (hck : vregck kn mdecl p1 s0 fs lb = true).


Let T := vptype p1 mdecl.
Let n w := lvl w s0.
Let K := fun c => negb (kn == c).

Lemma vr_ck : [/\ (famdP mdecl p1 s0).(decl_type) = T, pidoms 0 T = vdomsA T,
  forallb (wfm K 0) (vdomsA T), forallb (wfm xpredT 0) (vdomsA T), Sort.is_propositional s0 = false,
  forallb fs (vdomsA T) & pi_okgb lb fs 0 T] /\
  [/\ forallb (fun q => isSome (ptyq kn mdecl q)) (seq 0 mdecl.(ind_npars)),
      forallb (fun d => wfm K 0 d.(decl_type)) mdecl.(ind_params),
      tclosed K 0 (ptel mdecl), mdecl.(ind_npars) = context_assumptions mdecl.(ind_params),
      forallb (fun b => match b.(ind_projs) with [] => true | _ => false end) mdecl.(ind_bodies) &
      forallb (fun b => forallb (fun c => vctor_okb kn p1 mdecl c && (#|c.(cstr_indices)| == ctor_ni b)) b.(ind_ctors)) mdecl.(ind_bodies)].
Proof.
  have h := hck. unfold vregck in h. fold T in h.
  apply andb_prop in h as [h _]. apply andb_prop in h as [h c13]. apply andb_prop in h as [h c12]. apply andb_prop in h as [h c11].
  apply andb_prop in h as [h c10]. apply andb_prop in h as [h c9]. apply andb_prop in h as [h c8].
  apply andb_prop in h as [h c7]. apply andb_prop in h as [h c6]. apply andb_prop in h as [h c5].
  apply andb_prop in h as [h c4]. apply andb_prop in h as [h c3]. apply andb_prop in h as [c1 c2].
  split; split; try assumption.
  all: first [apply eqb_eq; assumption|apply negb_true_iff; assumption|apply Nat.eqb_eq; assumption].
Qed.

Lemma vr_famDs w idx : famDs g0 mdecl p1 s0 w idx = map (interp g0 w (pushl (padF p1 (firstn p1 idx)) junk)) (vdomsA T).
Proof. destruct vr_ck as [[c1 c2] _]. unfold famDs. rewrite c1 c2. reflexivity. Qed.

Lemma vr_hDl w : #|famDs g0 mdecl p1 s0 w []| = #|vdoms T|.
Proof. rewrite vr_famDs length_map /vdomsA length_map. reflexivity. Qed.


Lemma vr_hns : Sort.is_propositional (vsort mdecl) = false.
Proof. destruct vr_ck as [[_ _ _ _ c5 _ _] _]. unfold vsort. rewrite hb hs. exact c5. Qed.

Lemma vr_hct cdecl : In cdecl (ind_ctors b) -> vctor_ok kn p1 mdecl cdecl /\ #|cstr_indices cdecl| = ctor_ni b.
Proof.
  destruct vr_ck as [_ [_ _ _ _ _ c13]]. intros hi.
  rewrite hb /= andb_true_r in c13.
  move: (proj1 (forallb_forall _ _) c13 cdecl hi) => /andP [h1 h2].
  split; [exact (vctor_okb_sound _ _ _ _ h1)|exact (proj1 (Nat.eqb_eq _ _) h2)].
Qed.

Lemma vr_wfx A : In A (vdomsA T) -> wfm xpredT 0 A /\ wfm K 0 A.
Proof.
  destruct vr_ck as [[_ _ c3 c4 _ _ _] _]. intros hi.
  split; [exact (proj1 (forallb_forall _ _) c4 A hi)|exact (proj1 (forallb_forall _ _) c3 A hi)].
Qed.

Lemma vr_hcl R w γ1 γ2 A : In A (vdomsA T) ->
  interp (gV g0 kn (vmd kn p1 mdecl) R) w γ1 A ≡ interp (gV g0 kn (vmd kn p1 mdecl) R) w γ2 A.
Proof.
  intros hi. apply (interp_closed _ _ 0 _ _ _ xpredT); [exact (proj1 (vr_wfx A hi))|].
  intros m hm. destruct (Nat.nlt_0_r _ hm).
Qed.

Lemma vr_closed0 gb w γ1 γ2 A : In A (vdomsA T) -> interp gb w γ1 A ≡ interp gb w γ2 A.
Proof.
  intros hi. apply (interp_closed _ _ 0 _ _ _ xpredT); [exact (proj1 (vr_wfx A hi))|].
  intros m hm. destruct (Nat.nlt_0_r _ hm).
Qed.

Lemma vr_mapin (f f' : term -> ZFSet) (l : list term) : (forall t, In t l -> f t ≡ f' t) -> map f l ≡ map f' l.
Proof.
  induction l as [|a l IH]; intros h; [reflexivity|]. cbn.
  exact (fequal2 (fun x y => x :: y) (h a (or_introl eq_refl)) (IH (fun t ht => h t (or_intror ht)))).
Qed.

Lemma vr_hDs R w γ' : map (fun '(_,_,A) => interp (gV g0 kn (vmd kn p1 mdecl) R) w γ' A) (vdoms T) ≡ famDs g0 mdecl p1 s0 w [].
Proof.
  rewrite vr_famDs.
  have -> : map (fun '(_,_,A) => interp (gV g0 kn (vmd kn p1 mdecl) R) w γ' A) (vdoms T)
    = map (interp (gV g0 kn (vmd kn p1 mdecl) R) w γ') (vdomsA T).
  { rewrite /vdomsA map_map. apply map_ext. intros [[? ?] ?]. reflexivity. }
  apply vr_mapin. intros t ht.
  refine (trans (interp_genv _ _ _ 0 _ _ K (proj2 (vr_wfx t ht)) (gV_gb_agree g0 kn (vmd kn p1 mdecl) R)) _).
  exact (vr_closed0 _ _ _ _ _ ht).
Qed.

Lemma vr_bbnd1 w' : bbnd (vmd kn p1 mdecl) w' 1 = 𝕍 (lvl w' s0).
Proof.
  have hb' := hb. have hs' := hs. have c5 := vr_hns.
  unfold bbnd, vmd, vsort in *. destruct mdecl as [? ? ? ? bs ? ?]; cbn in hb' |- *. subst bs.
  destruct b as [? ? so ? ? ? ? ? ?]. cbn in hs', c5 |- *. subst so. rewrite c5. reflexivity.
Qed.

Lemma vr_hFb w F : AC.TSp (lvl w s0) F -> forall l, #|l| = #|vdoms T| ->
  appN (lamN (famDs g0 mdecl p1 s0 w []) (fun l0 => F (enc l0))) l
  ⊂ bbnd (vmd kn p1 mdecl) (subst_instance_valuation (abstract_ind_instance mdecl) w) 1.
Proof.
  intros hF l hl z hz. rewrite vr_bbnd1 (vblock_hwa kn mdecl cs s0 φ bf cdf cwalk _ hvb w).
  rewrite -(vr_hDl w) in hl.
  exact (ZFuniv_trans _ _ _ (sndS (in_appN_lamN _ _ _ _ hl hz)) (hF (enc l))).
Qed.

Lemma vr_len : #|mdecl.(ind_params)| = mdecl.(ind_npars).
Proof. have h := hck. unfold vregck in h. apply andb_prop in h as [_ h]. exact (proj1 (Nat.eqb_eq _ _) h). Qed.

Lemma vr_ptyT T' : ptyq kn mdecl (ind_npars mdecl - S p1) = Some T' -> T' = T.
Proof.
  have hl := vr_len. have hp := hp1. unfold ptyq, T, vptype. rewrite -hl. rewrite -hl in hp.
  destruct (nth_error (ind_params mdecl) (#|ind_params mdecl| - S p1)) as [d|] eqn:E; [|discriminate].
  destruct (decl_body d); [discriminate|].
  destruct (_ && _ && _); [|discriminate]. intros [= <-].
  rewrite map_rev rev_nth; [rewrite length_map; exact hp|]. rewrite length_map.
  symmetry. apply nth_error_nth. rewrite nth_error_map E. reflexivity.
Qed.

Lemma vr_lamN_small k Ds : forall f, (forall D, In D Ds -> D ∈ 𝕍 k) -> (forall l, f l ∈ 𝕍 k) -> lamN Ds f ∈ 𝕍 k.
Proof.
  induction Ds as [|D Ds IH]; intros f hD hf; cbn; [exact (hf [])|].
  apply lam_small; [exact (hD D (or_introl eq_refl))|].
  intros a _. apply IH; [exact (fun D' h => hD D' (or_intror h))|]. intros l. exact (hf (a :: l)).
Qed.

Lemma vr_Ds_eq w γ : famDs g0 mdecl p1 s0 w [] ≡ map (interp g0 w γ) (vdomsA T).
Proof. rewrite vr_famDs. apply vr_mapin. intros t ht. exact (vr_closed0 _ _ _ _ _ ht). Qed.

Lemma vr_lam w (hw : G w) (hleaf : lvl w s0 <= lvl w (famsL mdecl p1 s0)) f (hf : forall l, f l ∈ 𝕍 (lvl w s0)) :
  lamN (famDs g0 mdecl p1 s0 w []) f ∈ 𝕍 (lvl w s0) ∧
  (forall T' γ', ptyq kn mdecl (ind_npars mdecl - S p1) = Some T' -> lamN (famDs g0 mdecl p1 s0 w []) f ∈ interp g0 w γ' T').
Proof.
  destruct vr_ck as [[c1 c2 _ _ c5 c6 c7] _]. split.
  - apply vr_lamN_small; [|exact hf]. rewrite vr_famDs. intros D hi.
    apply in_map_iff in hi as [t [<- ht]].
    refine (transpS (fun X => X ∈ 𝕍 _) (vr_closed0 g0 w (fun _ => ∅) _ t ht) _).
    exact (hfs w _ t hw (proj1 (forallb_forall _ _) c6 t ht) (fun _ => empty_in_univ _)).
  - intros T' γ' hT.
    have ht : wfm xpredT 0 T'. { have hT' := hT. move: hT'. unfold ptyq. destruct nth_error as [d|]; [|discriminate].
      destruct decl_body; [discriminate|]. destruct (wfm _ 0 _) eqn:E; [|discriminate]. cbn. destruct (_ && _); [|discriminate].
      intros [= <-]. exact E. }
    rewrite (vr_ptyT T' hT) in ht |- *.
    refine (transpS (fun X => _ ∈ X) (interp_closed g0 w 0 T (fun _ => ∅) γ' xpredT ht (fun m hm => match Nat.nlt_0_r _ hm with end)) _).
    refine (transpS (fun Ds => lamN Ds f ∈ _) (sym (vr_Ds_eq w (fun _ => ∅))) _).
    rewrite -c2.
    unfold famsL in hleaf. rewrite c1 in hleaf.
    exact (pi_tel_lam g0 w fs s0 (fun γ t h hγ => hfs w γ t hw h hγ) lb T 0 (fun _ => ∅) (fun _ => ∅) f c7 hleaf (fun _ => empty_in_univ _) (fun _ => eqS_refl _) hf).
Qed.

Lemma vr_tsat_closed gg v : forall Tl γ bs,
  (forall i d, nth_error Tl i = Some d -> decl_body d = None /\ wfm xpredT 0 (decl_type d)) ->
  (forall i d, nth_error Tl i = Some d -> nth i bs ∅ ∈ interp gg v (fun _ => ∅) (decl_type d)) ->
  tsat gg v Tl γ bs.
Proof.
  induction Tl as [|d Tl IH]; intros γ bs h1 h2; cbn; [constructor|].
  destruct (h1 0 d eq_refl) as [e hw]. rewrite e. split.
  - refine (transpS (fun X => _ ∈ X) (interp_closed gg v 0 _ (fun _ => ∅) γ xpredT hw (fun m hm => match Nat.nlt_0_r _ hm with end)) _).
    destruct bs; exact (h2 0 d eq_refl).
  - apply IH; [intros i d' h; exact (h1 (S i) d' h)|].
    intros i d' h. destruct bs as [|a bs]; [destruct i as [|i]; [exact (h2 1 d' h)|exact (h2 (S (S i)) d' h)]|exact (h2 (S i) d' h)].
Qed.

Lemma vr_par i d : nth_error (ptel mdecl) i = Some d ->
  [/\ i < ind_npars mdecl, decl_body d = None, wfm xpredT 0 (decl_type d), wfm K 0 (decl_type d)
    & ptyq kn mdecl (ind_npars mdecl - S i) = Some (decl_type d)].
Proof.
  destruct vr_ck as [_ [c8 c9 _ _ _ _]]. have hl := vr_len. intros h.
  have hi : i < #|ind_params mdecl|. { apply nth_error_Some_length in h. unfold ptel in h. rewrite List.length_rev in h. exact h. }
  have e : nth_error (ind_params mdecl) (#|ind_params mdecl| - S i) = Some d.
  { rewrite nth_error_rev; [lia|]. replace (#|ind_params mdecl| - S (#|ind_params mdecl| - S i)) with i by lia. exact h. }
  rewrite hl in hi e.
  have hq := proj1 (forallb_forall _ _) c8 (ind_npars mdecl - S i) ltac:(apply in_seq; lia).
  have hK : wfm K 0 (decl_type d) := proj1 (forallb_forall _ _) c9 d (nth_error_In _ _ e).
  unfold ptyq in hq |- *. rewrite e in hq |- *. destruct (decl_body d) eqn:eb; [discriminate|].
  destruct (wfm _ 0 _ && _ && _) eqn:ec; [|discriminate].
  have ec' := ec. apply andb_prop in ec' as [ec' _]. apply andb_prop in ec' as [ec' _].
  split; auto.
Qed.

Lemma vr_hGp_out R w pv : G w -> #|pv| = ind_npars mdecl -> vGp g0 kn mdecl s0 w pv ->
  tsat (gV g0 kn mdecl R) w (ptel mdecl) junk pv.
Proof.
  intros hw hl hG. apply vr_tsat_closed.
  - intros i d h. destruct (vr_par i d h) as [_ eb hwf _ _]. split; assumption.
  - intros i d h. destruct (vr_par i d h) as [hi _ _ hK hq].
    have m := sndS hG (ind_npars mdecl - S i) (decl_type d) hq (fun _ => ∅).
    have e : pushl pv junk (ind_npars mdecl - S i) = nth i pv ∅.
    { rewrite pushl_rev. all: try lia. rewrite rev_nth. all: try lia. f_equal. lia. }
    rewrite e in m.
    exact (transpS (fun X => _ ∈ X) (interp_genv _ _ _ 0 _ _ K hK (gb_gV_agree g0 kn mdecl R)) m).
Qed.

Lemma vr_hpT R R' w : tagree (gV g0 kn mdecl R) w (gV g0 kn mdecl R') w (ptel mdecl).
Proof.
  destruct vr_ck as [_ [_ _ c10 _ _ _]].
  exact (tagree_tclosed K _ _ w 0 (ptel mdecl) (genv_agree_trans _ _ _ _ (gV_gb_agree g0 kn mdecl R) (gb_gV_agree g0 kn mdecl R')) c10).
Qed.

Lemma vr_hproj j idecl : nth_error (ind_bodies mdecl) j = Some idecl -> ind_projs idecl = [].
Proof.
  destruct vr_ck as [_ [_ _ _ _ c12 _]]. intros h.
  have := proj1 (forallb_forall _ _) c12 idecl (nth_error_In _ _ h). destruct (ind_projs idecl); [reflexivity|discriminate].
Qed.

Lemma vr_famDs_const w idx : famDs g0 mdecl p1 s0 w idx ≡ famDs g0 mdecl p1 s0 w [].
Proof.
  rewrite (vr_famDs w idx).
  exact (trans (vr_mapin _ _ _ (fun t ht => vr_closed0 g0 w _ (fun _ => ∅) t ht)) (sym (vr_Ds_eq w (fun _ => ∅)))).
Qed.

Definition vreg_ccomp w (hw : G w) (hleaf : lvl w s0 <= lvl w (famsL mdecl p1 s0))
  (C : list ZFSet -> ZFSet) (hC : forall args, C args ≡ fib (bbnd mdecl w) (block_lfp g0 kn mdecl w) 0 args) :
  ccomp (lvl w s0) C (mkfamN p1 (famDs g0 mdecl p1 s0 w) enc).
Proof.
  pose proof (nblock_acc g0 kn (vmd kn p1 mdecl) cs G hGc hcs s0 φ bf cdf cwalk hg0 hGφ hbf hbsm hcf hcb hpair hsig hio htup hvv w hw) as hN1.
  pose proof (nblock_acc g0 kn mdecl cs G hGc hcs s0 φ bf cdf cwalk hg0 hGφ hbf hbsm hcf hcb hpair hsig hio htup hvb w hw) as hN0.
  refine (vnest_ccomp_reg g0 kn p1 mdecl b hb hp1 w (lvl w s0) (famDs g0 mdecl p1 s0 w []) (lamN (famDs g0 mdecl p1 s0 w []) (fun _ => ∅))
    (vGp g0 kn mdecl s0) (vGp g0 kn (vmd kn p1 mdecl) s0) _ _ _ (fstS hN1) (fstS (sndS hN1)) (fstS (sndS (sndS hN1))) (fstS (sndS (sndS hN0))) (AC.AccC_mono _ _ _ _ _ (fstS hN0)) (sndS (sndS (sndS hN0))) _ _ _ _ _ _ _ (ctor_ni b) _ C _ _).
  8: exact vr_hct. 5: exact (fun X' γ' => vr_hDs _ w γ'). 4: exact vr_hns. 3: exact (fun X' A γ1 γ2 hi => vr_hcl _ w γ1 γ2 A hi). 1: exact (vr_hDl w). 1: exact (vr_hFb w). 1: { intros F hF pv hl _ hG. have hL := vr_lam w hw hleaf (fun _ => ∅) (fun _ => empty_in_univ _).
  exact (vGp_setq g0 kn mdecl b hb s0 p1 w _ pv hl hp1 (fstS hL) (sndS hL) hG). }
1: { intros F hF pv hl he hG. have hL := vr_lam w hw hleaf (fun l => F (enc l)) (fun l => hF (enc l)).
  refine (vGp_setq_inv g0 kn mdecl b hb s0 p1 w _ pv hl hp1 _ _ hG).
  - exact (transpS (fun X => X ∈ 𝕍 _) (sym he) (fstS hL)).
  - intros T0 γ0 h0. exact (transpS (fun X => X ∈ interp g0 w γ0 T0) (sym he) (sndS hL T0 γ0 h0)). }
intros F idx hF.
destruct vr_ck as [_ [_ _ _ c11 _ _]].
have hb0 : nth_error (ind_bodies mdecl) 0 = Some b by rewrite hb.
refine (trans (hC _) _).
refine (trans (vblock_fib g0 kn mdecl cs G hGc hcs s0 φ bf cdf cwalk _ hg0 hGφ hbf hbsm hcf hcb hpair hsig hio
  (tyf0_small g0 kn mdecl cs G hGc hcs s0 φ bf cdf cwalk hg0 hGφ hbf hbsm hcf hcb hio htup) htup hvb vr_hpT c11 vr_hGp_out vr_hproj b hb0 hs w hw _) _).
exact (transpS (fun Ds => QNT g0 kn mdecl (vGp g0 kn mdecl s0) (fun w => lvl w s0) w (AC.fcode 0 (mkfamN p1 (famDs g0 mdecl p1 s0 w) enc F idx))
  ≡ AC.mu (lvl w s0) (QΦ g0 kn mdecl (vGp g0 kn mdecl s0) w) (AC.fcode 0 (insF p1 (lamN Ds (fun l => F (enc l))) idx)))
  (vr_famDs_const w idx) (eqS_refl _)).
Defined.

Definition vreg_ccompG w (C : list ZFSet -> ZFSet) (hC : forall args, C args ≡ fib (bbnd mdecl w) (block_lfp g0 kn mdecl w) 0 args) :
  ccompG (G w /\ lvl w s0 <= lvl w (famsL mdecl p1 s0)) (lvl w s0) C (mkfamN p1 (famDs g0 mdecl p1 s0 w) enc).
Proof.
  refine (ccompG_fun _ _ _ (fun q => vreg_ccomp w (proj1 q) (proj2 q) C hC) _ _ _).
  all: intros q; lazy beta delta [vreg_ccomp vnest_ccomp_reg vnest_ccomp_of vnest_ccomp cc_A cc_B cc_g] iota zeta; exact (eqS_refl _).
Defined.


(** The block's own interpretation is the [QNT] fixpoint, and is small. *)
Lemma vr_fib w (hw : G w) args :
  fib (bbnd mdecl w) (block_lfp g0 kn mdecl w) 0 args ≡ QNT g0 kn mdecl (vGp g0 kn mdecl s0) (fun w => lvl w s0) w (AC.fcode 0 args).
Proof.
  destruct vr_ck as [_ [_ _ _ c11 _ _]].
  have hb0 : nth_error (ind_bodies mdecl) 0 = Some b by rewrite hb.
  exact (vblock_fib g0 kn mdecl cs G hGc hcs s0 φ bf cdf cwalk _ hg0 hGφ hbf hbsm hcf hcb hpair hsig hio
    (tyf0_small g0 kn mdecl cs G hGc hcs s0 φ bf cdf cwalk hg0 hGφ hbf hbsm hcf hcb hio htup) htup hvb vr_hpT c11 vr_hGp_out vr_hproj b hb0 hs w hw args).
Qed.

Lemma vr_fib_small w (hw : G w) args : fib (bbnd mdecl w) (block_lfp g0 kn mdecl w) 0 args ∈ 𝕍 (lvl w s0).
Proof.
  refine (transpS (fun X => X ∈ 𝕍 _) (sym (vr_fib w hw args)) _).
  exact (sndS (sndS (sndS (nblock_acc g0 kn mdecl cs G hGc hcs s0 φ bf cdf cwalk hg0 hGφ hbf hbsm hcf hcb hpair hsig hio htup hvb w hw))) (AC.fcode 0 args)).
Qed.

Lemma vr_fibS w j R args z : z ∈ fib (bbnd mdecl w) R (S j) args -> FalseS.
Proof.
  intros hz. destruct (ZFincomp (bbnd mdecl w (S j)) (fun x => R (S j) args x) z) as [h1 _].
  have hz' := fstS (h1 hz). unfold bbnd in hz'. rewrite hb in hz'. destruct j; exact (ZFinempty z hz').
Qed.

Lemma vr_empty_small k X : (forall z, z ∈ X -> FalseS) -> X ∈ 𝕍 k.
Proof.
  intros h. refine (transpS (fun Y => Y ∈ 𝕍 k) (ZFext ∅ X (fun z hz => match ZFinempty z hz with end) (fun z hz => match h z hz with end)) (empty_in_univ k)).
Qed.

Definition vr_ccomp_empty k C mk (h : forall F idx z, z ∈ C (mk F idx) -> FalseS) : ccomp k C mk.
Proof.
  refine {| cc_A := ∅; cc_hA := empty_in_univ k; cc_B := fun _ _ => ∅; cc_g := fun _ _ _ => ∅ |}.
  - intros idx X hX x hx. destruct (h X idx x hx).
  - intros F idx _. exact (vr_empty_small k _ (h F idx)).
Defined.

(** The registration entry, in any [g] whose block is [g0]'s fixpoint and
    which agrees with [g0] on the family's [kn]-free domains. *)
Definition vreg_cont (g : genv)
  (hg : forall j u v args, g.(g_ind) (mkInd kn j) u v args ≡
     fib (bbnd mdecl (subst_instance_valuation u v)) (block_lfp g0 kn mdecl (subst_instance_valuation u v)) j args)
  (hdom : forall v γ d, wfm K 0 d -> interp g v γ d ≡ interp g0 v γ d) nq :
  cont_ok G g (mkCE kn mdecl p1 nq s0).
Proof.
  refine (mk_cont_ok _ _ _ g0 _ _ _).
  - intros [|j] u v.
    + exact (vreg_ccompG (subst_instance_valuation u v) _ (hg 0 u v)).
    + exact (ccompG_of (vr_ccomp_empty _ _ _ (fun F idx z hz => vr_fibS _ j _ _ z (transpS (fun X => z ∈ X) (hg (S j) u v _) hz)))).
  - intros [|j] u w Pv idx hw.
    + exact (transpS (fun X => X ∈ 𝕍 _) (sym (hg 0 u w _)) (vr_fib_small _ hw _)).
    + exact (vr_empty_small _ _ (fun z hz => vr_fibS _ j _ _ z (transpS (fun X => z ∈ X) (hg (S j) u w _) hz))).
  - intros v γ d hin. destruct vr_ck as [[c1 c2 _ _ _ _ _] _].
    unfold ce_doms, ce_dP in hin. cbn in hin. rewrite c1 c2 in hin.
    exact (hdom v γ d (proj2 (vr_wfx d hin))).
Defined.

End VR.
End ModelVirtualReg.
