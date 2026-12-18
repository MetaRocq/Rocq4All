(** * Run 277: fields typed by a non-recursive one-constructor inductive (tuples)

    A field [tInd ind u args] whose inductive has one body, one constructor,
    plain-assumption parameters and constructor arguments that do not depend
    on each other is read as the tuple of its components: the constructor
    argument types with the use-site arguments substituted.  Each component
    is accepted by the existing field check (through [upaarg]), after the
    β-redexes in argument position that the substitution creates are
    reduced; the β is exact because the parameters fit ([pars_fit]). *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config UnivConstraintType Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping PCUICUnivSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelContAuto ModelConstSmall ModelPCUICLemmas ModelSatClos ModelNestedAuto ModelContKind ModelContRedex ModelSigView ModelPairField.

Module ModelTupleField (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelPairField.ModelPairField Z C.
Import L.
Set Default Goal Selector "!".

(** ** The tuple view *)

(** Parameter types, in telescope order; all assumptions. *)
Fixpoint ass_tys (T : list context_decl) : option (list term) :=
  match T with
  | [] => Some []
  | d :: T => match d.(decl_body) with
              | Some _ => None
              | None => option_map (cons d.(decl_type)) (ass_tys T)
              end
  end.

(** Constructor argument types read under the parameters only: the [i]-th
    argument type is [lift0 i] of its component type. *)
Fixpoint indep_tys (i : nat) (T : list context_decl) : option (list term) :=
  match T with
  | [] => Some []
  | d :: T => match d.(decl_body) with
              | Some _ => None
              | None =>
                let T' := subst0 (repeat (tRel 0) i) d.(decl_type) in
                if lift0 i T' == d.(decl_type) then option_map (cons T') (indep_tys (S i) T) else None
              end
  end.

Fixpoint lifts (i : nat) (Ts : list term) : list term :=
  match Ts with [] => [] | T :: Ts => lift0 i T :: lifts (S i) Ts end.

Fixpoint wfl (k : nat) (Ts : list term) : bool :=
  match Ts with [] => true | T :: Ts => wfm (fun _ => true) k T && wfl (S k) Ts end.

Definition tup_view (md : mutual_inductive_body) :
    option (one_inductive_body * constructor_body * list term * list term) :=
  match md.(ind_bodies) with
  | [idecl] =>
    match idecl.(ind_indices), idecl.(ind_projs), idecl.(ind_ctors) with
    | [], [], [cdecl] =>
      match cdecl.(cstr_indices), ass_tys (ptel md), indep_tys 0 (ctel cdecl) with
      | [], Some PTs, Some CTs =>
        if (md.(ind_npars) =? #|md.(ind_params)|) && negb (Sort.is_propositional idecl.(ind_sort)) &&
           wfl 0 PTs && forallb (wfm (fun _ => true) #|PTs|) CTs
        then Some (idecl, cdecl, PTs, CTs) else None
      | _, _, _ => None
      end
    | _, _, _ => None
    end
  | _ => None
  end.

Lemma ass_tys_inv T Ts : ass_tys T = Some Ts -> map decl_type T = Ts /\ forall d, In d T -> d.(decl_body) = None.
Proof.
  induction T as [|d T IH] in Ts |- *; cbn.
  - intros e. injection e as <-. split; [reflexivity|intros ? []].
  - destruct (decl_body d) eqn:hb; [discriminate|]. destruct (ass_tys T) as [l|]; [|discriminate].
    intros e. injection e as <-. destruct (IH l eq_refl) as [e h]. split; [now rw e|].
    intros d' [<-|hi]; [exact hb|exact (h d' hi)].
Qed.

Lemma indep_tys_inv i T Ts : indep_tys i T = Some Ts -> map decl_type T = lifts i Ts /\ forall d, In d T -> d.(decl_body) = None.
Proof.
  induction T as [|d T IH] in i, Ts |- *; cbn.
  - intros e. injection e as <-. split; [reflexivity|intros ? []].
  - destruct (decl_body d) eqn:hb; [discriminate|].
    destruct (lift0 i _ == decl_type d) eqn:he; [|discriminate]. apply eqb_eq in he.
    destruct (indep_tys (S i) T) as [l|] eqn:hi; [|discriminate].
    intros e. injection e as <-. destruct (IH _ _ hi) as [e h]. cbn. split; [now rw e he|].
    intros d' [<-|hin]; [exact hb|exact (h d' hin)].
Qed.

(** ** Telescopes of assumptions *)
Section Fit.
Context (g : genv) (w : valuation).

Fixpoint tfit (Ts : list term) (γ : nat -> ZFSet) (bs : list ZFSet) : SProp :=
  match Ts, bs with
  | [], [] => TrueS
  | T :: Ts, b :: bs => b ∈ interp g w γ T ∧ tfit Ts (scons b γ) bs
  | _, _ => FalseS
  end.

Fixpoint ffit (E : nat -> ZFSet) (Ts : list term) (bs : list ZFSet) : SProp :=
  match Ts, bs with
  | [], [] => TrueS
  | T :: Ts, b :: bs => b ∈ interp g w E T ∧ ffit E Ts bs
  | _, _ => FalseS
  end.

Lemma tsat_tfit T γ bs : (forall d, In d T -> d.(decl_body) = None) -> #|bs| = #|T| ->
  tsat g w T γ bs ↔ tfit (map decl_type T) γ bs.
Proof.
  induction T as [|d T IH] in γ, bs |- *; intros hb hl; destruct bs as [|b bs]; cbn in hl |- *; try discriminate.
  - split; intros _; exact ttS.
  - rw (hb d (or_introl eq_refl)). cbn.
    have e := IH (scons b γ) bs (fun d' h => hb d' (or_intror h)) ltac:(lia).
    split; intros [h1 h2]; (split; [exact h1|]); [exact (fstS e h2)|exact (sndS e h2)].
Qed.

Lemma tenv_ctx T γ bs : (forall d, In d T -> d.(decl_body) = None) -> #|bs| = #|T| ->
  forall i, tenv g w T γ bs i ≡ ctx_env #|T| (List.rev bs) γ i.
Proof.
  induction T as [|d T IH] in γ, bs |- *; intros hb hl; destruct bs as [|b bs]; cbn in hl |- *; try discriminate.
  - intros i. unfold ctx_env. cbn. rw Nat.sub_0_r. reflexivity.
  - rw (hb d (or_introl eq_refl)). cbn. intros i.
    refine (trans (IH (scons b γ) bs (fun d' h => hb d' (or_intror h)) ltac:(lia) i) _).
    unfold ctx_env. have hr : #|List.rev bs| = #|T| by (rw List.length_rev; lia).
    destruct (Nat.ltb_spec i #|T|) as [h|h]; destruct (Nat.ltb_spec i (S #|T|)) as [h'|h']; try lia.
    + rw app_nth1; [lia|reflexivity].
    + destruct (Nat.eq_dec i #|T|) as [->|hn].
      * rw Nat.sub_diag. cbn. rw -{1}hr nth_middle. reflexivity.
      * lia.
    + have -> : i - #|T| = S (i - S #|T|) by lia. reflexivity.
Qed.

Lemma tfit_lifts Ts E : forall i γ bs, (forall m, γ (i + m) ≡ E m) ->
  tfit (lifts i Ts) γ bs ↔ ffit E Ts bs.
Proof.
  induction Ts as [|T Ts IH]; intros i γ bs he; destruct bs as [|b bs]; cbn; try (split; intros h; exact h).
  assert (e : interp g w γ (lift0 i T) ≡ interp g w E T).
  { refine (trans (interp_lift0 _ _ _ _ _) _). apply interp_ext. exact he. }
  have e2 := IH (S i) (scons b γ) bs (fun m => he m).
  split; intros [h1 h2]; split.
  - exact (transpS (fun z => b ∈ z) e h1).
  - exact (fstS e2 h2).
  - exact (transpS (fun z => b ∈ z) (sym e) h1).
  - exact (sndS e2 h2).
Qed.
End Fit.

Lemma ffit_len g w E Ts bs : ffit g w E Ts bs -> #|bs| = #|Ts|.
Proof.
  induction Ts as [|T Ts IH] in bs |- *; destruct bs as [|b bs]; cbn; intros h; try reflexivity; try destruct h.
  rw (IH bs (sndS h)). reflexivity.
Qed.

Lemma lifts_length i Ts : #|lifts i Ts| = #|Ts|.
Proof. induction Ts in i |- *; cbn; [reflexivity|now rw IHTs]. Qed.

Lemma ctx_ass_none T : (forall d, In d T -> d.(decl_body) = None) -> context_assumptions T = #|T|.
Proof.
  induction T as [|d T IH]; cbn; intros h; [reflexivity|].
  rw (h d (or_introl eq_refl)). rw (IH (fun d' hi => h d' (or_intror hi))). reflexivity.
Qed.

(** What [tup_view] guarantees. *)
Lemma tup_view_inv md idecl cdecl PTs CTs : tup_view md = Some (idecl, cdecl, PTs, CTs) ->
  [/\ md.(ind_bodies) = [idecl], idecl.(ind_projs) = [] /\ idecl.(ind_ctors) = [cdecl],
     cdecl.(cstr_indices) = [] /\ md.(ind_npars) = #|PTs|,
     Sort.is_propositional idecl.(ind_sort) = false &
     [/\ map decl_type (ptel md) = PTs, (forall d, In d (ptel md) -> d.(decl_body) = None),
        map decl_type (ctel cdecl) = lifts 0 CTs, (forall d, In d (ctel cdecl) -> d.(decl_body) = None) &
        wfl 0 PTs /\ forallb (wfm (fun _ => true) #|PTs|) CTs]].
Proof.
  unfold tup_view.
  destruct (ind_bodies md) as [|idecl' [|]] eqn:hb; try discriminate.
  destruct (ind_indices idecl'); try discriminate.
  destruct (ind_projs idecl') eqn:hpj; try discriminate.
  destruct (ind_ctors idecl') as [|cdecl' [|]] eqn:hct; try discriminate.
  destruct (cstr_indices cdecl') eqn:hci; try discriminate.
  destruct (ass_tys (ptel md)) as [PTs'|] eqn:hp; try discriminate.
  destruct (indep_tys 0 (ctel cdecl')) as [CTs'|] eqn:hc; try discriminate.
  destruct (ind_npars md =? #|ind_params md|) eqn:hn; cbn; try discriminate.
  destruct (Sort.is_propositional (ind_sort idecl')) eqn:hpr; cbn; try discriminate.
  destruct (wfl 0 PTs') eqn:hw; cbn; try discriminate.
  destruct (forallb _ CTs') eqn:hw'; cbn; try discriminate.
  intros e. injection e as <- <- <- <-.
  destruct (ass_tys_inv _ _ hp) as [ep hbp]. destruct (indep_tys_inv _ _ _ hc) as [ec hbc].
  apply Nat.eqb_eq in hn.
  split; [reflexivity|split; [exact hpj|exact hct]|split; [exact hci|]|exact hpr|split].
  - rw -ep length_map. unfold ptel. rw List.length_rev. exact hn.
  - exact ep.
  - exact hbp.
  - exact ec.
  - exact hbc.
  - split; [exact hw|exact hw'].
Qed.

Lemma tup_char g md idecl cdecl PTs CTs u w pv x : tup_view md = Some (idecl, cdecl, PTs, CTs) -> #|pv| = #|PTs| ->
  x ∈ { x ϵ ind_sem g md idecl u w pv ∣ pars_fit g md (subst_instance_valuation u w) pv ∧ projs_ok idecl x } ↔
  (tfit g (subst_instance_valuation u w) PTs junk pv ∧
   exS (list ZFSet) (fun bs => ffit g (subst_instance_valuation u w) (ctx_env #|PTs| (List.rev pv) junk) CTs bs ∧
     x ≡ ⟨ tag 0 ; enc bs ⟩)).
Proof.
  intros hv hl. destruct (tup_view_inv _ _ _ _ _ hv) as [hb [hpj hct] [hci hn] hp [ep hbp ec hbc _]].
  set w' := subst_instance_valuation u w.
  have hlp : #|pv| = #|ptel md| by (rw hl -ep length_map; reflexivity).
  assert (hpf : pars_fit g md w' pv ↔ tfit g w' PTs junk pv).
  { unfold pars_fit. rw hn -hl Nat.leb_refl firstn_all -ep. split.
    - intros [_ h]. exact (fstS (tsat_tfit g w' _ junk pv hbp hlp) h).
    - intros h. exact (mkAndS ttS (sndS (tsat_tfit g w' _ junk pv hbp hlp) h)). }
  assert (hpe : forall m, penv g w' md pv (0 + m) ≡ ctx_env #|PTs| (List.rev pv) junk m).
  { intros m. unfold penv. refine (trans (tenv_ctx g w' _ junk pv hbp hlp m) _). rw -ep length_map. reflexivity. }
  have hsplit : pv = pv ++ [] by (rw app_nil_r; reflexivity).
  have hcl : #|ctel cdecl| = #|CTs| by (rw -(lifts_length 0 CTs) -ec length_map; reflexivity).
  assert (hca : context_assumptions (cstr_args cdecl) = #|CTs|).
  { rw -(context_assumptions_rev (cstr_args cdecl)). change (context_assumptions (ctel cdecl) = #|CTs|).
    rw (ctx_ass_none _ hbc). exact hcl. }
  split.
  - intros hx. apply ZFincomp in hx. destruct hx as [hx [hf _]].
    split; [exact (fstS hpf hf)|].
    rw hsplit in hx. apply ind_sem_elim in hx; [|by rw hn hl].
    destruct hx as [k [bs [ex hfit]]]. unfold ctor_fits in hfit. rw hct in hfit.
    destruct k as [|k]; [|destruct k; destruct hfit].
    cbn in hfit. destruct hfit as [hlb [hs _]].
    rw hca in hlb. apply (eqS_nat_elim' _ _ _ hlb). intros hlb'.
    exists bs. split.
    + have hs' := fstS (tsat_tfit g w' _ _ bs hbc ltac:(lia)) hs.
      rw ec in hs'. exact (fstS (tfit_lifts g w' CTs _ 0 _ bs hpe) hs').
    + unfold ctor_val in ex. rw hp in ex. exact ex.
  - intros [hpa [bs [hfb ex]]].
    have hlb := ffit_len _ _ _ _ _ hfb.
    apply ZFincomp. split; [|split; [exact (sndS hpf hpa)|]].
    + rw hsplit. refine (transpS (fun z => z ∈ _) (sym ex) _).
      have e := ind_sem_intro g md idecl 0 u w pv [] bs ltac:(by rw hn hl).
      unfold ctor_sem in e. rw hn -hl skipn_app Nat.sub_diag skipn_all /= in e. unfold ctor_val in e. rw hp in e. apply e.
      unfold ctor_fits. rw hct. cbn. split; [rw hca hlb; reflexivity|split].
      * apply (sndS (tsat_tfit g w' _ _ bs hbc ltac:(lia))). rw ec.
        exact (sndS (tfit_lifts g w' CTs _ 0 _ bs hpe) hfb).
      * unfold cindices. rw hci. reflexivity.
    + unfold projs_ok. rw hp hpj. intros [|i] pdecl hi; discriminate.
Qed.

Lemma ctx_env_0 γ i : ctx_env 0 [] γ i ≡ γ i.
Proof. unfold ctx_env. cbn. rw Nat.sub_0_r. reflexivity. Qed.

Lemma ctx_env_S L b γ i : ctx_env #|L| L (scons b γ) i ≡ ctx_env (S #|L|) (L ++ [b]) γ i.
Proof.
  unfold ctx_env.
  destruct (Nat.ltb_spec i #|L|) as [h|h]; destruct (Nat.ltb_spec i (S #|L|)) as [h'|h']; try lia.
  - rw app_nth1; [lia|reflexivity].
  - destruct (Nat.eq_dec i #|L|) as [->|hn]; [|lia].
    rw Nat.sub_diag nth_middle. reflexivity.
  - have -> : i - #|L| = S (i - S #|L|) by lia. reflexivity.
Qed.

Section Fit2.
Context (g : genv) (w : valuation).

Lemma tfit_iff Ts : forall γ bs, #|bs| = #|Ts| -> tfit g w Ts γ bs ↔
  (forall q, q < #|Ts| -> nth q bs ∅ ∈ interp g w (ctx_env q (List.rev (firstn q bs)) γ) (nth q Ts (tRel 0))).
Proof.
  induction Ts as [|T Ts IH]; intros γ bs hl; destruct bs as [|b bs]; cbn in hl |- *; try discriminate.
  - split; [intros _ q hq; lia|intros _; exact ttS].
  - have e := IH (scons b γ) bs ltac:(lia).
    assert (he : forall q, q < #|Ts| -> interp g w (ctx_env q (List.rev (firstn q bs)) (scons b γ)) (nth q Ts (tRel 0)) ≡
       interp g w (ctx_env (S q) (List.rev (firstn q bs) ++ [b]) γ) (nth q Ts (tRel 0))).
    { intros q hq. apply interp_ext. intros i. have hr : #|List.rev (firstn q bs)| = q by (rw List.length_rev length_firstn; lia).
      generalize (ctx_env_S (List.rev (firstn q bs)) b γ i). rw hr. intros h0; exact h0. }
    split.
    + intros [h1 h2] q hq. destruct q as [|q].
      * cbn. refine (transpS (fun z => b ∈ z) _ h1). apply interp_ext. intros i. exact (sym (ctx_env_0 γ i)).
      * cbn. exact (transpS (fun z => _ ∈ z) (he q ltac:(lia)) (fstS e h2 q ltac:(lia))).
    + intros h. split.
      * refine (transpS (fun z => b ∈ z) _ (h 0 ltac:(lia))). apply interp_ext. intros i. exact (ctx_env_0 γ i).
      * apply (sndS e). intros q hq. exact (transpS (fun z => _ ∈ z) (sym (he q hq)) (h (S q) ltac:(lia))).
Qed.
End Fit2.

(** ** Finite products *)
Fixpoint NP (Fs : list ZFSet) : ZFSet :=
  match Fs with [] => oneS | F :: Fs => F ⨯ NP Fs end.

Fixpoint fitl (Fs : list ZFSet) (bs : list ZFSet) : SProp :=
  match Fs, bs with
  | [], [] => TrueS
  | F :: Fs, b :: bs => b ∈ F ∧ fitl Fs bs
  | _, _ => FalseS
  end.

Lemma in_NP Fs z : z ∈ NP Fs ↔ exS (list ZFSet) (fun bs => fitl Fs bs ∧ z ≡ enc bs).
Proof.
  induction Fs as [|F Fs IH] in z |- *; cbn.
  - split.
    + intros h. exists []. split; [exact ttS|]. exact (fstS (inSetSingl _ _) h).
    + intros [[|b bs] [h e]]; [|destruct h]. apply (sndS (inSetSingl _ _)). exact e.
  - split.
    + intros h. destruct (fstS (AC.in_prod _ _ _) h) as [a [ha [c [hc ez]]]].
      destruct (fstS (IH c) hc) as [bs [hb ec]]. exists (a :: bs). split; [exact (mkAndS ha hb)|].
      cbn. refine (trans ez _). exact (fequal (fun y => ⟨ a ; y ⟩) ec).
    + intros [[|b bs] [h e]]; [destruct h|]. destruct h as [hb hbs].
      apply (sndS (AC.in_prod _ _ _)). exists b. split; [exact hb|]. exists (enc bs).
      split; [apply (sndS (IH _)); exists bs; split; [exact hbs|reflexivity]|exact e].
Qed.

Lemma NP_small n Fs : all_in (fun F => F ∈ 𝕍 n) Fs -> NP Fs ∈ 𝕍 n.
Proof.
  induction Fs as [|F Fs IH]; cbn; intros h; [apply oneS_in_univ|].
  exact (setProd_typing n (fstS h) (IH (sndS h))).
Qed.

(** ** β in argument position

    [brd1 gd] reduces a β-redex, possibly under one [tUpA], when the guard
    [gd] holds of the λ's domain and the argument; it denotes the same set
    when the guard implies the argument lies in the domain. *)
Definition brdA (gd : term -> term -> bool) (a : term) : term :=
  match a with
  | tApp na sA sB A B (tLambda na' s1 s2 A' B' b) x =>
    if (negb (Sort.is_propositional sB) && negb (Sort.is_propositional s2)) && gd A' x then b {0 := x} else a
  | _ => a
  end.

Definition brd1 (gd : term -> term -> bool) (a : term) : term :=
  match a with tUpA T s a' => tUpA T s (brdA gd a') | _ => brdA gd a end.

(** Run 277: a structural ζ pass (let-ins inside lambda bodies, [tUp]
    and inductive arguments), used on the components of a tuple field. *)
Fixpoint zn (t : term) : term :=
  match t with
  | tLetIn _ _ b _ t' _ => subst1 b 0 (zn t')
  | tLambda na s1 s2 A B b => tLambda na s1 s2 A B (zn b)
  | tUp s s' A => tUp s s' (zn A)
  | tInd i u args => tInd i u (map zn args)
  | _ => t
  end.

Fixpoint zn_sound g w γ t {struct t} : interp g w γ (zn t) ≡ interp g w γ t.
Proof.
  destruct t; cbn [zn]; try reflexivity.
  all: lazymatch goal with
  | |- interp _ _ _ (subst1 ?b 0 (zn ?t')) ≡ _ =>
      refine (trans (interp_subst0 g w b (zn t') γ) _); cbn [interp]; exact (zn_sound g w _ t')
  | |- interp _ _ _ (tLambda _ _ _ _ _ (zn ?b)) ≡ _ =>
      cbn [interp]; lazymatch goal with |- (if ?c then _ else _) ≡ _ => destruct c end; [reflexivity|];
      apply lam_ext; [reflexivity|]; intros c _; exact (zn_sound g w _ b)
  | |- interp _ _ _ (tUp _ _ (zn ?A)) ≡ _ => cbn [interp]; exact (zn_sound g w γ A)
  | |- interp _ _ _ (tInd ?i ?u (map zn ?l)) ≡ _ =>
      cbn [interp]; refine (fequal (g_ind g i u w) _);
      exact ((fix F (xs : list term) : map (interp g w γ) (map zn xs) ≡ map (interp g w γ) xs :=
        match xs return map (interp g w γ) (map zn xs) ≡ map (interp g w γ) xs with
        | [] => ltac:(reflexivity) | y :: ys => fequal2 cons (zn_sound g w γ y) (F ys) end) l)
  end.
Qed.

Definition brd (gd : term -> term -> bool) (t : term) : term :=
  match strip_up t with tInd ic u args => tInd ic u (map (fun a => zn (brd1 gd a)) args) | _ => t end.

Lemma brdA_sound g w γ (gd : term -> term -> bool) a : (forall A x, gd A x -> interp g w γ x ∈ interp g w γ A) ->
  interp g w γ (brdA gd a) ≡ interp g w γ a.
Proof.
  intros hg. unfold brdA. destruct a; try reflexivity.
  match goal with |- interp _ _ _ (match ?f with _ => _ end) ≡ _ => destruct f; try reflexivity end.
  lazymatch goal with |- interp _ _ _ (if (negb (Sort.is_propositional ?sB) && negb (Sort.is_propositional ?s2)) && gd ?A ?x then _ else _) ≡ _ =>
    destruct (Sort.is_propositional sB) eqn:h1; cbn [negb andb]; [reflexivity|];
    destruct (Sort.is_propositional s2) eqn:h2; cbn [negb andb]; [reflexivity|];
    destruct (gd A x) eqn:h3; [|reflexivity]; cbn [interp]; rw h1 h2 end.
  refine (trans (interp_subst0 _ _ _ _ _) _). refine (sym (app_lam _ _ _ _)). exact (hg _ _ h3).
Qed.

Lemma brd1_sound g w γ (gd : term -> term -> bool) a : (forall A x, gd A x -> interp g w γ x ∈ interp g w γ A) ->
  interp g w γ (brd1 gd a) ≡ interp g w γ a.
Proof.
  intros hg. unfold brd1. destruct a; try exact (brdA_sound g w γ gd _ hg).
Qed.

Lemma map_eqS2 {A : Set} (f f' : A -> ZFSet) (l : list A) : (forall a, f a ≡ f' a) -> map f l ≡ map f' l.
Proof. intros h. induction l as [|a l IH]; [reflexivity|]. exact (fequal2 cons (h a) IH). Qed.

Lemma wfl_nth k Ts q : wfl k Ts -> q < #|Ts| -> wfm (fun _ => true) (k + q) (nth q Ts (tRel 0)).
Proof.
  induction Ts as [|T Ts IH] in k, q |- *; cbn; intros h hq; [lia|].
  move/andP: h => [h1 h2]. destruct q as [|q]; [by rw Nat.add_0_r|].
  rw -Nat.add_succ_comm. exact (IH (S k) q h2 ltac:(lia)).
Qed.

(** The parameter domains and the guard of [brd] at a use site. *)
Definition pdom (args : list term) (u : Instance.t) (PTs : list term) (q : nat) : term :=
  subst0 (List.rev (firstn q args)) (subst_instance u (nth q PTs (tRel 0))).

Definition bguard (args : list term) (u : Instance.t) (PTs : list term) (A x : term) : bool :=
  existsb (fun q => (nth q args (tRel 0) == x) && (A == pdom args u PTs q)) (seq 0 #|PTs|).

Definition tcomps (args : list term) (u : Instance.t) (PTs CTs : list term) : list term :=
  map (fun T => brd (bguard args u PTs) (subst0 (List.rev args) (subst_instance u T))) CTs.

Definition tupv (kn : kername) (md : mutual_inductive_body) :=
  if block_noocc kn md then
    match md.(ind_universes) with Monomorphic_ctx => tup_view md | _ => None end
  else None.

Lemma tupv_inv kn md r : tupv kn md = Some r -> tup_view md = Some r /\ md.(ind_universes) = Monomorphic_ctx.
Proof.
  unfold tupv. destruct (block_noocc kn md); [|discriminate].
  destruct (ind_universes md); [|discriminate]. intros h. split; [exact h|reflexivity].
Qed.

(** ** Tuple fields at a use site *)
Lemma brd_sound g w γ (gd : term -> term -> bool) t : (forall A x, gd A x -> interp g w γ x ∈ interp g w γ A) ->
  interp g w γ (brd gd t) ≡ interp g w γ t.
Proof.
  intros hg. unfold brd. rw -(interp_strip_up0 g w γ t).
  destruct (strip_up t) eqn:e; try (rw -e interp_strip_up0; reflexivity); cbn [interp].
  refine (fequal (g_ind g ind ui w) _). rw map_map.
  clear e. induction args as [|a args IH]; [reflexivity|]. exact (fequal2 cons (trans (zn_sound g w γ _) (brd1_sound g w γ gd a hg)) IH).
Qed.

Lemma ffit_map g w E Ts f bs : (forall T, In T Ts -> f T ≡ interp g w E T) ->
  ffit g w E Ts bs ↔ fitl (map f Ts) bs.
Proof.
  induction Ts as [|T Ts IH] in bs |- *; intros h; destruct bs as [|b bs]; cbn; try (split; intros x; exact x).
  have e := h T (or_introl eq_refl).
  have IH' := IH bs (fun T' hT => h T' (or_intror hT)).
  split.
  - intros [hb hr]. split; [exact (transpS (fun z => b ∈ z) (sym e) hb)|exact (fstS IH' hr)].
  - intros [hb hr]. split; [exact (transpS (fun z => b ∈ z) e hb)|exact (sndS IH' hr)].
Qed.

(** Moving the tuple semantics between two environments that agree on the
    parameter and argument types. *)
Lemma tfit_genv g g' w Ts : (forall T, In T Ts -> forall γ, interp g w γ T ≡ interp g' w γ T) ->
  forall γ bs, tfit g w Ts γ bs ↔ tfit g' w Ts γ bs.
Proof.
  induction Ts as [|T Ts IH]; intros h γ bs; destruct bs as [|b bs]; cbn; try (split; intros x; exact x).
  have e := h T (or_introl eq_refl). have IH' := IH (fun T' hT => h T' (or_intror hT)) (scons b γ) bs.
  split.
  - intros [hb hr]. split; [exact (transpS (fun z => b ∈ z) (e γ) hb)|exact (fstS IH' hr)].
  - intros [hb hr]. split; [exact (transpS (fun z => b ∈ z) (sym (e γ)) hb)|exact (sndS IH' hr)].
Qed.

Lemma tup_char_genv g g' (kn : kername) md idecl cdecl PTs CTs u w pv x :
  tup_view md = Some (idecl, cdecl, PTs, CTs) -> #|pv| = #|PTs| ->
  (forall T w γ, no_ind_occ kn T -> interp g w γ T ≡ interp g' w γ T) -> forallb (no_ind_occ kn) (PTs ++ CTs) ->
  x ∈ { x ϵ ind_sem g md idecl u w pv ∣ pars_fit g md (subst_instance_valuation u w) pv ∧ projs_ok idecl x } ↔
  (tfit g' (subst_instance_valuation u w) PTs junk pv ∧
   exS (list ZFSet) (fun bs => ffit g' (subst_instance_valuation u w) (ctx_env #|PTs| (List.rev pv) junk) CTs bs ∧
     x ≡ ⟨ tag 0 ; enc bs ⟩)).
Proof.
  intros hv hl he hn. rw forallb_app in hn. destruct (andb_prop _ _ hn) as [hnp hnc].
  move/forallb_forall: hnp => hnp. move/forallb_forall: hnc => hnc.
  have ht := tfit_genv g g' (subst_instance_valuation u w) PTs (fun T hT γ => he T _ γ (hnp T hT)) junk pv.
  assert (hf : forall bs, ffit g (subst_instance_valuation u w) (ctx_env #|PTs| (List.rev pv) junk) CTs bs ↔
      ffit g' (subst_instance_valuation u w) (ctx_env #|PTs| (List.rev pv) junk) CTs bs).
  { intros bs. have h1 := ffit_map g (subst_instance_valuation u w) (ctx_env #|PTs| (List.rev pv) junk) CTs
      (interp g' (subst_instance_valuation u w) (ctx_env #|PTs| (List.rev pv) junk)) bs
      (fun T hT => sym (he T _ _ (hnc T hT))).
    have h2 := ffit_map g' (subst_instance_valuation u w) (ctx_env #|PTs| (List.rev pv) junk) CTs
      (interp g' (subst_instance_valuation u w) (ctx_env #|PTs| (List.rev pv) junk)) bs (fun T hT => ltac:(reflexivity)).
    split; intros h; [exact (sndS h2 (fstS h1 h))|exact (sndS h1 (fstS h2 h))]. }
  have hc := tup_char g md idecl cdecl PTs CTs u w pv x hv hl.
  split.
  - intros h. destruct (fstS hc h) as [h1 [bs [h2 ex]]].
    split; [exact (fstS ht h1)|]. exists bs. split; [exact (fstS (hf bs) h2)|exact ex].
  - intros [h1 [bs [h2 ex]]]. apply (sndS hc). split; [exact (sndS ht h1)|].
    exists bs. split; [exact (sndS (hf bs) h2)|exact ex].
Qed.

(** Run 286: β-contraction of a λ applied to a typed block parameter.  The
    virtual member keeps a partial parameter spine as the redex
    [(λσ:D. L) σ] (see [ModelVirtualMember]).  Its value is
    [{z ∈ L[σ] | σ ∈ D}], which is not a λ-graph off the domain and cannot be
    checked under every environment without excluded middle.  At the
    environments of constructor fields the parameters are typed, so there the
    redex equals its contraction.  [bpar pt d t] contracts every such redex
    whose argument is a variable [tRel r], [d ≤ r], denoting the parameter
    [r - d] with closed type [D] ([pt (r - d) = Some D]). *)
Section BPar.
Context (pt : nat -> option term).

Definition bpar_red (d : nat) (sB : sort) (f a : term) : option term :=
  match f, a with
  | tLambda _ _ s2 D _ L, tRel r =>
    if (d <=? r) && negb (Sort.is_propositional s2) && negb (Sort.is_propositional sB) then
      match pt (r - d) with
      | Some T => if D == T then Some (subst1 (tRel r) 0 L) else None
      | None => None
      end
    else None
  | _, _ => None
  end.

Fixpoint bpar (d : nat) (t : term) : term :=
  match t with
  | tProd na s1 s2 A B => tProd na s1 s2 (bpar d A) (bpar (S d) B)
  | tLambda na sA s2 A B b => tLambda na sA s2 (bpar d A) B (bpar (S d) b)
  | tApp na sA sB A B f a =>
    match bpar_red d sB f a with
    | Some u => u
    | None => tApp na sA sB A B (bpar d f) (bpar d a)
    end
  | tInd ind u args => tInd ind u (map (bpar d) args)
  | _ => t
  end.

Lemma bpar_red_sem g v d γ sB f a u :
  (forall q T, pt q = Some T -> forall γ', γ (d + q) ∈ interp g v γ' T) ->
  bpar_red d sB f a = Some u ->
  interp g v γ u ≡ (if Sort.is_propositional sB then ∅ else app (interp g v γ f) (interp g v γ a)).
Proof.
  intros hp. unfold bpar_red. destruct f; try discriminate. destruct a; try discriminate.
  match goal with |- context [tLambda _ _ ?s ?D _ ?L] => rename s into s2; rename D into D0; rename L into L0 end.
  destruct (Nat.leb_spec d n) as [hd|]; [|discriminate]. cbn [andb].
  destruct (Sort.is_propositional s2) eqn:h2; [discriminate|].
  destruct (Sort.is_propositional sB) eqn:hB; [discriminate|]. cbn [negb].
  destruct (pt (n - d)) as [T|] eqn:hT; [|discriminate].
  destruct (eqb_spec D0 T) as [->|]; [|discriminate]. intros e. injection e as <-.
  cbn [interp]. rewrite h2. refine (trans (interp_subst0 g v (tRel n) L0 γ) _). cbn [interp].
  refine (sym (app_lam _ _ _ _)). have e : d + (n - d) = n by lia. rewrite <- e. exact (hp _ _ hT γ).
Qed.

Lemma bpar_sound_box g v t : Box (forall d γ,
  (forall q T, pt q = Some T -> forall γ', γ (d + q) ∈ interp g v γ' T) ->
  interp g v γ (bpar d t) ≡ interp g v γ t).
Proof.
  induction t using term_forall_list_ind; constructor; intros d γ hp.
  all: try (cbn [bpar]; reflexivity).
  - (* tProd *) destruct IHt1 as [IH1], IHt2 as [IH2]. cbn [bpar interp].
    assert (hB : forall a, interp g v (scons a γ) (bpar (S d) t2) ≡ interp g v (scons a γ) t2)
      by (intros a; apply IH2; intros q T h γ'; exact (hp q T h γ')).
    destruct Sort.is_propositional.
    + apply propPi_ext; [exact (IH1 d γ hp)|intros a _; apply hB].
    + apply InformativeProducts.setPi_ext; [exact (IH1 d γ hp)|intros a _; apply hB].
  - (* tLambda *) destruct IHt1 as [IH1], IHt3 as [IH3]. cbn [bpar interp].
    destruct Sort.is_propositional; [reflexivity|].
    apply lam_ext; [exact (IH1 d γ hp)|]. intros a _. apply IH3. intros q T h γ'. exact (hp q T h γ').
  - (* tApp *) destruct IHt3 as [IH3], IHt4 as [IH4]. cbn [bpar].
    destruct (bpar_red d sB t3 t4) as [u|] eqn:hr.
    + cbn [interp]. exact (bpar_red_sem g v d γ sB t3 t4 u hp hr).
    + cbn [interp]. destruct Sort.is_propositional; [reflexivity|].
      exact (fequal2 app (IH3 d γ hp) (IH4 d γ hp)).
  - (* tInd *) cbn [bpar interp]. apply fequal. rewrite map_map.
    induction X as [|x l [hx] _ IH]; cbn; [reflexivity|].
    exact (fequal2 (@cons ZFSet) (hx d γ hp) IH).
Qed.

Lemma bpar_sound g v d γ t :
  (forall q T, pt q = Some T -> forall γ', γ (d + q) ∈ interp g v γ' T) ->
  interp g v γ (bpar d t) ≡ interp g v γ t.
Proof. destruct (bpar_sound_box g v t) as [h]. apply h. Qed.
End BPar.

(** The closed, block-free, instance-stable types of the parameters, indexed
    from the innermost parameter (de Bruijn order of [ind_params]). *)
Definition ptyq (kn : kername) (mdecl : mutual_inductive_body) (q : nat) : option term :=
  match nth_error mdecl.(ind_params) q with
  | Some d =>
    match d.(decl_body) with
    | None =>
      if wfm (fun _ => true) 0 d.(decl_type) && no_ind_occ kn d.(decl_type)
         && (d.(decl_type)@[abstract_ind_instance mdecl] == d.(decl_type))
      then Some d.(decl_type) else None
    | Some _ => None
    end
  | None => None
  end.

(** Run 290: the field list without repeated fields (a field occurring
    several times is checked once); [forallb_tdedup]. *)
Definition tdedup (l : list term) : list term :=
  fold_left (fun acc t => if existsb (fun u => t == u) acc then acc else t :: acc) l [].

Lemma forallb_tdedup_gen (f : term -> bool) l acc :
  forallb f (fold_left (fun acc t => if existsb (fun u => t == u) acc then acc else t :: acc) l acc) =
  forallb f acc && forallb f l.
Proof.
  induction l as [|t l IH] in acc |- *; cbn; [now rewrite andb_true_r|].
  rewrite IH. destruct (existsb (fun u => t == u) acc) eqn:he.
  - apply existsb_exists in he as [u [hu e]]. apply eqb_eq in e. subst u.
    destruct (forallb f acc) eqn:hf; cbn; [|reflexivity].
    rewrite (proj1 (forallb_forall _ _) hf t hu). reflexivity.
  - cbn. destruct (f t), (forallb f acc); reflexivity.
Qed.

Lemma forallb_tdedup (f : term -> bool) l : forallb f (tdedup l) = forallb f l.
Proof. unfold tdedup. now rewrite forallb_tdedup_gen. Qed.

Section TB.
Context (g0 : genv) (kn : kername) (mdecl : mutual_inductive_body) (cs : list centry)
  (G : valuation -> Prop) (hGc : gclosed G) (hcs : cont_env G g0 cs) (s0 : sort)
  (φ : UnivConstraintSet.t) (bf : kername -> option mutual_inductive_body)
  (cdf : kername -> option constant_body) (cwalk : global_declarations)
  (tyf : term -> bool).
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
  (* run 282: the type-level field check of the layer below *)
  (htyf : forall w X γ t, G w -> tyf t -> AC.TSp (lvl w s0) X -> (forall m, γ m ∈ 𝕍 (lvl w s0)) ->
     Qop g0 kn mdecl w X γ t ∈ 𝕍 (lvl w s0))

  (* run 277: the tuple types of earlier blocks *)
  (htup : forall kn' md idecl cdecl PTs CTs u w pv x, bf kn' = Some md -> tupv kn' md = Some (idecl, cdecl, PTs, CTs) ->
     G w -> #|u| = 0 -> #|pv| = #|PTs| -> forallb (no_ind_occ kn) (PTs ++ CTs) ->
     x ∈ g0.(g_ind) (mkInd kn' 0) u w pv ↔
     (tfit g0 (subst_instance_valuation u w) PTs junk pv ∧
      exS (list ZFSet) (fun bs => ffit g0 (subst_instance_valuation u w) (ctx_env #|PTs| (List.rev pv) junk) CTs bs ∧
        x ≡ ⟨ tag 0 ; enc bs ⟩))).

Lemma qsub w X γ s u T : no_ind_occ kn (subst_instance u T) -> wfm (fun _ => true) #|s| T ->
  Qop g0 kn mdecl w X γ (subst0 s (subst_instance u T)) ≡
  interp g0 (subst_instance_valuation u w) (ctx_env #|s| (map (Qop g0 kn mdecl w X γ) s) junk) T.
Proof.
  intros hn hw. refine (trans (interp_subst_list _ _ _ _ _) _).
  refine (trans (Qop_free g0 kn mdecl w X _ _ hn) _).
  refine (trans (interp_subst_instance _ _ _ _ _ hg0) _).
  apply (interp_closed _ _ _ _ _ _ _ hw). intros n hn'. unfold ctx_env.
  destruct (Nat.ltb_spec n #|s|) as [h|h]; [reflexivity|lia].
Qed.

(** Field data for a term accepted by [vP]. *)
Definition dA w t : ZFSet :=
  if field0b kn mdecl cs s0 φ bf cdf t then fA g0 kn mdecl cs G hcs s0 φ bf cdf cwalk tyf w t
  else xA0 g0 kn mdecl cs G hcs s0 φ bf cdf cwalk tyf w t.
Definition dB w t γ : ZFSet -> ZFSet :=
  if field0b kn mdecl cs s0 φ bf cdf t then fB g0 kn mdecl cs G hcs s0 φ bf cdf cwalk tyf w t γ
  else xB0 g0 kn mdecl cs G hcs s0 φ bf cdf cwalk tyf w t γ.
Definition dG w t γ : ZFSet -> ZFSet -> ZFSet :=
  if field0b kn mdecl cs s0 φ bf cdf t then fG g0 kn mdecl cs G hcs s0 φ bf cdf cwalk tyf w t γ
  else xG0 g0 kn mdecl cs G hcs s0 φ bf cdf cwalk tyf w t γ.

Lemma vP_acc w (hw : G w) γ t : vP kn mdecl cs s0 φ bf cdf cwalk tyf t ->
  AC.AccR (lvl w s0) (fun X => Qop g0 kn mdecl w X γ t) (dA w t) (dB w t γ) (dG w t γ).
Proof.
  intros h0. unfold dA, dB, dG. unfold vP in h0. destruct (field0b kn mdecl cs s0 φ bf cdf t) eqn:hf.
  - exact (field_acc g0 kn mdecl cs G hGc hcs s0 φ bf cdf cwalk tyf hg0 hGφ hbf hbsm hcf hcb hio htyf w hw γ _ (field0_okb _ _ _ _ _ _ _ _ _ _ hf)).
  - exact (vf0_acc g0 kn mdecl cs G hGc hcs s0 φ bf cdf cwalk tyf hg0 hGφ hbf hbsm hcf hcb hpair hsig hio htyf w hw γ _ h0).
Qed.

Lemma vP_small w (hw : G w) X γ t : vP kn mdecl cs s0 φ bf cdf cwalk tyf t -> AC.TSp (lvl w s0) X ->
  (forall m, γ m ∈ 𝕍 (lvl w s0)) -> Qop g0 kn mdecl w X γ t ∈ 𝕍 (lvl w s0).
Proof.
  intros h0 hX hγ. unfold vP in h0. destruct (field0b kn mdecl cs s0 φ bf cdf t) eqn:hf.
  - exact (field_small g0 kn mdecl cs G hGc hcs s0 φ bf cdf cwalk tyf hg0 hGφ hbf hbsm hcf hcb hio htyf w hw X γ _ (field0_okb _ _ _ _ _ _ _ _ _ _ hf) hX hγ).
  - exact (vf0_small g0 kn mdecl cs G hGc hcs s0 φ bf cdf cwalk tyf hg0 hGφ hbf hbsm hcf hcb hio htyf w hw X γ _ h0 hX).
Qed.

Lemma dA_small w (hw : G w) t : vP kn mdecl cs s0 φ bf cdf cwalk tyf t -> dA w t ∈ 𝕍 (lvl w s0).
Proof.
  intros h0. unfold dA. unfold vP in h0. destruct (field0b kn mdecl cs s0 φ bf cdf t) eqn:hf.
  - exact (fA_small g0 kn mdecl cs G hGc hcs s0 φ bf cdf cwalk tyf hGφ hbf hbsm hcf w hw _).
  - exact (xA0_small g0 kn mdecl cs G hGc hcs s0 φ bf cdf cwalk tyf hGφ hbf hbsm hcf w hw _ h0).
Qed.

(** A tuple component: accepted by [vP] after the walk, possibly through
    [upaarg]. *)
Definition tcP (t : term) : bool :=
  if vP kn mdecl cs s0 φ bf cdf cwalk tyf t then true else vP kn mdecl cs s0 φ bf cdf cwalk tyf (upaarg t).
Definition tcokb (c : term) : bool :=
  match stepP kn mdecl cs s0 φ bf cdf cwalk tyf tcP c with Some _ => true | None => false end.
Definition tcd (c : term) : term :=
  match stepP kn mdecl cs s0 φ bf cdf cwalk tyf tcP c with Some t' => t' | None => c end.
Definition tcv (c : term) : term :=
  if vP kn mdecl cs s0 φ bf cdf cwalk tyf (tcd c) then tcd c else upaarg (tcd c).

Lemma c_spec c : tcokb c -> vP kn mdecl cs s0 φ bf cdf cwalk tyf (tcv c) /\ stepP kn mdecl cs s0 φ bf cdf cwalk tyf tcP c = Some (tcd c).
Proof.
  unfold tcokb, tcv, tcd. destruct (stepP kn mdecl cs s0 φ bf cdf cwalk tyf tcP c) as [t'|] eqn:e; [|discriminate].
  intros _. split; [|reflexivity]. have hp := stepP_P kn mdecl cs s0 φ bf cdf cwalk tyf _ _ _ e.
  unfold tcP in hp. destruct (vP kn mdecl cs s0 φ bf cdf cwalk tyf t') eqn:h; [exact h|exact hp].
Qed.

Lemma tcv_eq w X γ c : Qop g0 kn mdecl w X γ (tcv c) = Qop g0 kn mdecl w X γ (tcd c).
Proof. unfold tcv. destruct (vP kn mdecl cs s0 φ bf cdf cwalk tyf (tcd c)); [reflexivity|apply Qop_upaarg]. Qed.

Lemma c_acc w (hw : G w) γ c : tcokb c ->
  AC.AccR (lvl w s0) (fun X => Qop g0 kn mdecl w X γ c) (dA w (tcv c)) (dB w (tcv c) γ) (dG w (tcv c) γ).
Proof.
  intros h. destruct (c_spec c h) as [hv e].
  refine (acc_transfer _ _ _ _ _ _ (stepP_in g0 kn mdecl cs G hGc hcs s0 φ bf cdf cwalk tyf hg0 hGφ hbf hbsm hcf hcb hio htyf w hw γ _ c _ e) _).
  refine (AccR_ext_T _ (fun X => Qop g0 kn mdecl w X γ (tcv c)) _ _ _ _ _ (vP_acc w hw γ _ hv)).
  intros X _. rw tcv_eq. reflexivity.
Qed.

Lemma c_small w (hw : G w) X γ c : tcokb c -> AC.TSp (lvl w s0) X ->
  (forall m, γ m ∈ 𝕍 (lvl w s0)) -> Qop g0 kn mdecl w X γ c ∈ 𝕍 (lvl w s0).
Proof.
  intros h hX hγ. destruct (c_spec c h) as [hv e].
  refine (sub_small _ _ _ _ _).
  1:{ intros x hx. exact (fstS (stepP_in g0 kn mdecl cs G hGc hcs s0 φ bf cdf cwalk tyf hg0 hGφ hbf hbsm hcf hcb hio htyf w hw γ _ c _ e X hX x hx)). }
  rw -tcv_eq. exact (vP_small w hw X γ _ hv hX hγ).
Qed.

(** ** The tuple field check *)
Definition tinfo (t : term) : option (inductive * Instance.t * list term * mutual_inductive_body *
    one_inductive_body * constructor_body * list term * list term) :=
  match strip_up t with
  | tInd ind u args =>
    if inductive_mind ind == kn then None
    else if inductive_ind ind =? 0 then
      match bf (inductive_mind ind) with
      | Some md => match tupv (inductive_mind ind) md with
                   | Some (idecl, cdecl, PTs, CTs) => Some (ind, u, args, md, idecl, cdecl, PTs, CTs)
                   | None => None end
      | None => None end
    else None
  | _ => None
  end.

Lemma tinfo_inv t ind u args md idecl cdecl PTs CTs : tinfo t = Some (ind, u, args, md, idecl, cdecl, PTs, CTs) ->
  [/\ strip_up t = tInd ind u args, (inductive_mind ind == kn) = false, ind = mkInd (inductive_mind ind) 0,
      bf (inductive_mind ind) = Some md & tupv (inductive_mind ind) md = Some (idecl, cdecl, PTs, CTs)].
Proof.
  unfold tinfo. intros h. destruct (strip_up t) eqn:e; try discriminate h.
  lazymatch goal with e : strip_up t = tInd ?i ?u' ?a |- _ =>
  destruct (inductive_mind i == kn) eqn:h1; [discriminate h|];
  destruct (Nat.eqb_spec (inductive_ind i) 0) as [h2|h2]; [|discriminate h];
  destruct (bf (inductive_mind i)) as [md'|] eqn:h3; [|discriminate h];
  destruct (tupv (inductive_mind i) md') as [[[[i' c'] P'] C']|] eqn:h4; [|discriminate h];
  injection h as <- <- <- <- <- <- <- <-; split; [reflexivity|exact h1| |exact h3|exact h4];
  destruct i; cbn in h2 |- *; rw h2; reflexivity end.
Qed.

Definition tnoocc (u : Instance.t) (Ts : list term) : bool :=
  (forallb (fun T => no_ind_occ kn (subst_instance u T)) Ts && forallb (no_ind_occ kn) Ts) && (#|u| =? 0).

(** Run 277: a parameter argument whose λ-domain is a transparent,
    kn-free monomorphic constant is read with the constant's body
    ([dal]); the interpretation is unchanged ([dal_eq]). *)
Definition deqc (c : kername) (uc : Instance.t) (A : term) : bool :=
  match cdf c with
  | Some cb => [&& cokb cb uc, no_ind_occ kn A &
      match cb.(cst_body) with Some b => subst_instance uc b == A | None => false end]
  | None => false
  end.
Definition deq (A' A : term) : bool := match A' with tConst c uc => deqc c uc A | _ => false end.

Fixpoint dal (D a : term) : term :=
  match D with
  | tProd _ _ _ A D' => match unupa a with
     | tLambda na s1 s2 A' B b => tLambda na s1 s2 (if deq A' A then A else A') B (dal D' b)
     | _ => a end
  | tUp _ _ D' => dal D' a
  | _ => a end.

Lemma deq_eq w X γ A' A : deq A' A -> Qop g0 kn mdecl w X γ A' ≡ Qop g0 kn mdecl w X γ A.
Proof.
  destruct A'; try discriminate. unfold deq, deqc.
  lazymatch goal with |- context [cdf ?c] => destruct (cdf c) as [cb|] eqn:hc; [|discriminate] end.
  intros h. destruct (andb_prop _ _ h) as [h1 h']. destruct (andb_prop _ _ h') as [h2 h3].
  destruct (cst_body cb) as [b|] eqn:hb; [|discriminate]. lazymatch type of h3 with context [?x == A] => destruct (eqb_spec x A) as [e|]; [|discriminate] end. subst A.
  refine (trans _ (sym (Qop_free g0 kn mdecl w X γ _ h2))).
  unfold Qop. cbn [interp]. exact (hcb _ cb b _ w γ hc h1 hb h2).
Qed.

Fixpoint dal_eq w X γ D a {struct D} : Qop g0 kn mdecl w X γ (dal D a) ≡ Qop g0 kn mdecl w X γ a.
Proof.
  destruct D; cbn [dal]; try reflexivity.
  all: lazymatch goal with
  | |- Qop _ _ _ _ _ _ (dal ?D' _) ≡ _ => exact (dal_eq w X γ D' a)
  | |- _ => idtac end.
  lazymatch goal with |- context [unupa ?a0] => destruct (unupa a0) eqn:eu end; try reflexivity.
  unfold Qop. rewrite -(interp_unupa _ w γ a) eu. cbn [interp].
  lazymatch goal with |- (if ?c then _ else _) ≡ _ => destruct c end; [reflexivity|].
  lazymatch goal with |- lam (interp _ _ _ (if deq ?A' ?A then _ else _)) (fun c => interp _ _ _ (dal ?D' ?b)) ≡ _ =>
    apply lam_ext; [destruct (deq A' A) eqn:hq; [exact (sym (deq_eq w X γ A' A hq))|reflexivity]|];
    intros y _; exact (dal_eq w X (scons y γ) D' b) end.
Qed.

Definition pqb (args : list term) (u : Instance.t) (PTs : list term) (q : nat) : bool :=
  if dargb kn mdecl cs s0 φ bf cdf cwalk tyf (pdom args u PTs q) (nth q args (tRel 0)) then true else
  dargb kn mdecl cs s0 φ bf cdf cwalk tyf (pdom args u PTs q) (dal (pdom args u PTs q) (nth q args (tRel 0))).

Definition tupb (t : term) : bool :=
  match tinfo t with
  | Some (ind, u, args, md, idecl, cdecl, PTs, CTs) =>
    [&& #|args| =? #|PTs|, tnoocc u (PTs ++ CTs),
        forallb (pqb args u PTs) (seq 0 #|PTs|) &
        forallb tcokb (tcomps args u PTs CTs)]
  | None => false
  end.

Definition PQ w X γ args u PTs : SProp :=
  forall q, q < #|PTs| -> Qop g0 kn mdecl w X γ (nth q args (tRel 0)) ∈ Qop g0 kn mdecl w X γ (pdom args u PTs q).

Lemma memb_eq a a' A A' : a ≡ a' -> A ≡ A' -> a ∈ A -> a' ∈ A'.
Proof. intros e1 e2 h. exact (transpS (fun z => a' ∈ z) e2 (transpS (fun z => z ∈ A) e1 h)). Qed.

Lemma pdom_eq w X γ args u PTs q : q < #|PTs| -> #|args| = #|PTs| -> wfl 0 PTs ->
  no_ind_occ kn (subst_instance u (nth q PTs (tRel 0))) ->
  Qop g0 kn mdecl w X γ (pdom args u PTs q) ≡
  interp g0 (subst_instance_valuation u w) (ctx_env q (List.rev (firstn q (map (Qop g0 kn mdecl w X γ) args))) junk)
    (nth q PTs (tRel 0)).
Proof.
  intros hq hl hw hn. unfold pdom.
  have hlq : #|List.rev (firstn q args)| = q by (rw List.length_rev length_firstn; lia).
  refine (trans (qsub w X γ _ u _ hn _) _).
  - rw hlq. exact (wfl_nth 0 PTs q hw hq).
  - rw hlq List.map_rev firstn_map. reflexivity.
Qed.

Lemma tfit_PQ w X γ args u PTs : #|args| = #|PTs| -> wfl 0 PTs ->
  forallb (fun T => no_ind_occ kn (subst_instance u T)) PTs ->
  tfit g0 (subst_instance_valuation u w) PTs junk (map (Qop g0 kn mdecl w X γ) args) ↔ PQ w X γ args u PTs.
Proof.
  intros hl hw hn. have hl' : #|map (Qop g0 kn mdecl w X γ) args| = #|PTs| by rw length_map.
  have hn' : forall q, q < #|PTs| -> no_ind_occ kn (subst_instance u (nth q PTs (tRel 0))).
  { intros q hq. move/forallb_forall: hn => hn. apply hn. apply nth_In. exact hq. }
  have en : forall q, q < #|PTs| -> nth q (map (Qop g0 kn mdecl w X γ) args) ∅ = Qop g0 kn mdecl w X γ (nth q args (tRel 0)).
  { intros q hq. rw (nth_indep _ ∅ (Qop g0 kn mdecl w X γ (tRel 0))); [rw length_map; lia|]. exact (map_nth _ _ _ _). }
  split.
  - intros h q hq. have h' := fstS (tfit_iff g0 _ PTs junk _ hl') h q hq.
    rw (en q hq) in h'. exact (transpS (fun z => _ ∈ z) (sym (pdom_eq w X γ args u PTs q hq hl hw (hn' q hq))) h').
  - intros h. apply (sndS (tfit_iff g0 _ PTs junk _ hl')). intros q hq. rw (en q hq).
    exact (transpS (fun z => _ ∈ z) (pdom_eq w X γ args u PTs q hq hl hw (hn' q hq)) (h q hq)).
Qed.

Lemma tcomps_fit w X γ args u PTs CTs bs : #|args| = #|PTs| -> forallb (wfm (fun _ => true) #|PTs|) CTs ->
  forallb (fun T => no_ind_occ kn (subst_instance u T)) CTs -> PQ w X γ args u PTs ->
  ffit g0 (subst_instance_valuation u w) (ctx_env #|PTs| (List.rev (map (Qop g0 kn mdecl w X γ) args)) junk) CTs bs ↔
  fitl (map (Qop g0 kn mdecl w X γ) (tcomps args u PTs CTs)) bs.
Proof.
  intros hl hwc hn hq. unfold tcomps. rw map_map. apply ffit_map. intros T hT.
  move/forallb_forall: hwc => hwc. move/forallb_forall: hn => hn.
  refine (trans (brd_sound (gV g0 kn mdecl (RX X)) w γ _ _ _) _).
  - intros A y hg. unfold bguard in hg. apply existsb_exists in hg. destruct hg as [q [hin hg]].
    apply in_seq in hin. destruct (eqb_spec (nth q args (tRel 0)) y) as [<-|]; cbn in hg; [|discriminate hg].
    destruct (eqb_spec A (pdom args u PTs q)) as [->|]; [|discriminate hg]. exact (hq q ltac:(lia)).
  - have hwT : wfm (fun _ => true) #|List.rev args| T by (rw List.length_rev hl; exact (hwc T hT)).
    refine (trans (qsub w X γ _ u _ (hn T hT) hwT) _). rw List.length_rev hl List.map_rev. reflexivity.
Qed.

Lemma tq_char w (hw : G w) X γ t ind u args md idecl cdecl PTs CTs x :
  tinfo t = Some (ind, u, args, md, idecl, cdecl, PTs, CTs) -> #|args| = #|PTs| ->
  tnoocc u (PTs ++ CTs) ->
  x ∈ Qop g0 kn mdecl w X γ t ↔
  (PQ w X γ args u PTs ∧ exS (list ZFSet) (fun bs =>
     fitl (map (Qop g0 kn mdecl w X γ) (tcomps args u PTs CTs)) bs ∧ x ≡ ⟨ tag 0 ; enc bs ⟩)).
Proof.
  intros hi hl hn. destruct (tinfo_inv _ _ _ _ _ _ _ _ _ hi) as [es hk ei hb hv].
  have hv' : tup_view md = Some (idecl, cdecl, PTs, CTs).
  { exact (proj1 (tupv_inv _ _ _ hv)). }
  destruct (tup_view_inv _ _ _ _ _ hv') as [_ _ _ _ [_ _ _ _ [hwp hwc]]].
  destruct (andb_prop _ _ hn) as [hn2 hu0]. apply Nat.eqb_eq in hu0.
  destruct (andb_prop _ _ hn2) as [hn1 hn0].
  rw forallb_app in hn1. destruct (andb_prop _ _ hn1) as [hnp hnc].
  have e1 : Qop g0 kn mdecl w X γ t = Qop g0 kn mdecl w X γ (tInd ind u args)
    by (rw -es; exact (eq_sym (interp_strip_up0 _ _ _ _))).
  rw e1 (Qop_ind_ne g0 kn mdecl w X γ ind u args hk) ei.
  have hl' : #|map (Qop g0 kn mdecl w X γ) args| = #|PTs| by rw length_map.
  have hc := htup _ md idecl cdecl PTs CTs u w (map (Qop g0 kn mdecl w X γ) args) x hb hv hw hu0 hl' hn0.
  have hp := tfit_PQ w X γ args u PTs hl hwp hnp.
  split.
  - intros h. destruct (fstS hc h) as [ht [bs [hbs ex]]]. have hq := fstS hp ht.
    split; [exact hq|]. exists bs. split; [exact (fstS (tcomps_fit w X γ args u PTs CTs bs hl hwc hnc hq) hbs)|exact ex].
  - intros [hq [bs [hbs ex]]]. apply (sndS hc). split; [exact (sndS hp hq)|].
    exists bs. split; [exact (sndS (tcomps_fit w X γ args u PTs CTs bs hl hwc hnc hq) hbs)|exact ex].
Qed.

(** ** Accessibility of a tuple field *)
Fixpoint TpA w (l : list term) : ZFSet :=
  match l with [] => ∅ | c :: l => AC.tsumS (dA w (tcv c)) (TpA w l) end.
Fixpoint TpB w γ (l : list term) : ZFSet -> ZFSet :=
  match l with
  | [] => fun _ => ∅
  | c :: l => fun x => AC.tinj (dB w (tcv c) γ (pfst x)) (TpB w γ l (psnd x)) end.
Fixpoint TpG w γ (l : list term) : ZFSet -> ZFSet -> ZFSet :=
  match l with
  | [] => fun _ _ => ∅
  | c :: l => fun x p => AC.pick (pfst p) (dG w (tcv c) γ (pfst x) (psnd p)) (TpG w γ l (psnd x) (psnd p)) end.

Lemma NP_acc w (hw : G w) γ l : forallb tcokb l ->
  AC.AccR (lvl w s0) (fun X => NP (map (Qop g0 kn mdecl w X γ) l)) (TpA w l) (TpB w γ l) (TpG w γ l).
Proof.
  induction l as [|c l IH]; cbn; intros h; [exact (AC.acc_const _ _)|].
  destruct (andb_prop _ _ h) as [h1 h2].
  exact (AC.acc_prod _ _ _ _ _ _ _ _ _ (c_acc w hw γ c h1) (IH h2)).
Qed.

Lemma TpA_small w (hw : G w) l : forallb tcokb l -> TpA w l ∈ 𝕍 (lvl w s0).
Proof.
  induction l as [|c l IH]; cbn; intros h; [exact (empty_in_univ _)|].
  destruct (andb_prop _ _ h) as [h1 h2].
  exact (AC.tsumS_small _ _ _ (dA_small w hw _ (proj1 (c_spec c h1))) (IH h2)).
Qed.

Lemma NP_small' w (hw : G w) X γ l : forallb tcokb l -> AC.TSp (lvl w s0) X ->
  (forall m, γ m ∈ 𝕍 (lvl w s0)) -> NP (map (Qop g0 kn mdecl w X γ) l) ∈ 𝕍 (lvl w s0).
Proof.
  intros h hX hγ. apply NP_small. induction l as [|c l IH]; cbn in h |- *; [exact ttS|].
  destruct (andb_prop _ _ h) as [h1 h2]. split; [exact (c_small w hw X γ c h1 hX hγ)|exact (IH h2)].
Qed.

Lemma PQ_transp w (hw : G w) X X' γ args u PTs : AC.TSp (lvl w s0) X' ->
  forallb (pqb args u PTs) (seq 0 #|PTs|) ->
  PQ w X γ args u PTs -> PQ w X' γ args u PTs.
Proof.
  intros hX' hd h q hq. move/forallb_forall: hd => hd.
  have hq' := hd q (proj2 (in_seq _ _ _) (conj (Nat.le_0_l q) hq)). unfold pqb in hq'.
  destruct (dargb kn mdecl cs s0 φ bf cdf cwalk tyf (pdom args u PTs q) (nth q args (tRel 0))) eqn:h1.
  - exact (darg_transp g0 kn mdecl cs G hGc hcs s0 φ bf cdf cwalk tyf hg0 hGφ hbf hbsm hcf hcb htyf w hw X X' γ _ _ hX' h1 (h q hq)).
  - cbn in hq'.
    assert (hm : Qop g0 kn mdecl w X γ (dal (pdom args u PTs q) (nth q args (tRel 0))) ∈
                 Qop g0 kn mdecl w X γ (pdom args u PTs q)).
    { exact (transpS (fun z => z ∈ _) (sym (dal_eq w X γ _ _)) (h q hq)). }
    exact (transpS (fun z => z ∈ _) (dal_eq w X' γ _ _)
      (darg_transp g0 kn mdecl cs G hGc hcs s0 φ bf cdf cwalk tyf hg0 hGφ hbf hbsm hcf hcb htyf w hw X X' γ _ _ hX' hq' hm)).
Qed.

Definition tA w t : ZFSet :=
  match tinfo t with Some (_, u, args, _, _, _, PTs, CTs) => TpA w (tcomps args u PTs CTs) | None => ∅ end.
Definition tB w t γ : ZFSet -> ZFSet :=
  match tinfo t with Some (_, u, args, _, _, _, PTs, CTs) => fun y => TpB w γ (tcomps args u PTs CTs) (psnd y)
  | None => fun _ => ∅ end.
Definition tG w t γ : ZFSet -> ZFSet -> ZFSet :=
  match tinfo t with Some (_, u, args, _, _, _, PTs, CTs) => fun y => TpG w γ (tcomps args u PTs CTs) (psnd y)
  | None => fun _ _ => ∅ end.

Lemma tup_acc w (hw : G w) γ t : tupb t ->
  AC.AccR (lvl w s0) (fun X => Qop g0 kn mdecl w X γ t) (tA w t) (tB w t γ) (tG w t γ).
Proof.
  unfold tupb, tA, tB, tG. destruct (tinfo t) as [[[[[[[[ind u] args] md] idecl] cdecl] PTs] CTs]|] eqn:hi; [|discriminate].
  intros h4; destruct (andb_prop _ _ h4) as [hl h4']; destruct (andb_prop _ _ h4') as [hn h4'']; destruct (andb_prop _ _ h4'') as [hd hc]. apply Nat.eqb_eq in hl.
  assert (hX0 : AC.TSp (lvl w s0) (fun _ => ∅)) by (intros i; exact (empty_in_univ _)).
  refine (acc_img2 (lvl w s0) (PQ w (fun _ => ∅) γ args u PTs)
    (fun X => NP (map (Qop g0 kn mdecl w X γ) (tcomps args u PTs CTs))) (fun X => Qop g0 kn mdecl w X γ t)
    (fun z => ⟨ tag 0 ; z ⟩) psnd _ _ _ _ _ (NP_acc w hw γ _ hc)).
  - intros X hX y. split.
    + intros h. destruct (fstS (tq_char w hw X γ t ind u args md idecl cdecl PTs CTs y hi hl hn) h) as [hq [bs [hbs ex]]].
      split; [exact (PQ_transp w hw X _ γ args u PTs hX0 hd hq)|]. exists (enc bs).
      split; [apply (sndS (in_NP _ _)); exists bs; split; [exact hbs|reflexivity]|exact ex].
    + intros [hq [z [hz ex]]]. destruct (fstS (in_NP _ _) hz) as [bs [hbs ez]].
      apply (sndS (tq_char w hw X γ t ind u args md idecl cdecl PTs CTs y hi hl hn)).
      split; [exact (PQ_transp w hw _ X γ args u PTs hX hd hq)|]. exists bs.
      split; [exact hbs|exact (trans ex (fequal (fun v => ⟨ tag 0 ; v ⟩) ez))].
  - intros X _ x _. exact (psnd_pair _ _).
Qed.

Lemma tup_small w (hw : G w) X γ t : tupb t -> AC.TSp (lvl w s0) X ->
  (forall m, γ m ∈ 𝕍 (lvl w s0)) -> Qop g0 kn mdecl w X γ t ∈ 𝕍 (lvl w s0).
Proof.
  unfold tupb. destruct (tinfo t) as [[[[[[[[ind u] args] md] idecl] cdecl] PTs] CTs]|] eqn:hi; [|discriminate].
  intros h4; destruct (andb_prop _ _ h4) as [hl h4']; destruct (andb_prop _ _ h4') as [hn h4'']; destruct (andb_prop _ _ h4'') as [hd hc]. apply Nat.eqb_eq in hl. intros hX hγ.
  refine (sub_small _ _ (setSingl (tag 0) ⨯ NP (map (Qop g0 kn mdecl w X γ) (tcomps args u PTs CTs))) _ _).
  - intros x hx. destruct (fstS (tq_char w hw X γ t ind u args md idecl cdecl PTs CTs x hi hl hn) hx) as [_ [bs [hbs ex]]].
    refine (transpS (fun z => z ∈ _) (sym ex) (setMkPair_typing _ _)).
    + apply (sndS (inSetSingl _ _)). reflexivity.
    + apply (sndS (in_NP _ _)). exists bs. split; [exact hbs|reflexivity].
  - exact (setProd_typing _ (setSingl_sorting (tag_in_univ _ _)) (NP_small' w hw X γ _ hc hX hγ)).
Qed.

Lemma tA_small w (hw : G w) t : tupb t -> tA w t ∈ 𝕍 (lvl w s0).
Proof.
  unfold tupb, tA. destruct (tinfo t) as [[[[[[[[ind u] args] md] idecl] cdecl] PTs] CTs]|]; [|discriminate].
  intros h4; destruct (andb_prop _ _ h4) as [hl h4']; destruct (andb_prop _ _ h4') as [hn h4'']; destruct (andb_prop _ _ h4'') as [hd hc]. exact (TpA_small w hw _ hc).
Qed.

(** ** Fields of the block check: a pair/sigma/container field or a tuple field *)
Definition tfield_okb (t : term) : bool := if vfield_okb kn mdecl cs s0 φ bf cdf cwalk tyf t then true else tupb t.
Definition yA w t : ZFSet :=
  if vfield_okb kn mdecl cs s0 φ bf cdf cwalk tyf t then xA g0 kn mdecl cs G hcs s0 φ bf cdf cwalk tyf w t else tA w t.
Definition yB w t γ : ZFSet -> ZFSet :=
  if vfield_okb kn mdecl cs s0 φ bf cdf cwalk tyf t then xB g0 kn mdecl cs G hcs s0 φ bf cdf cwalk tyf w t γ else tB w t γ.
Definition yG w t γ : ZFSet -> ZFSet -> ZFSet :=
  if vfield_okb kn mdecl cs s0 φ bf cdf cwalk tyf t then xG g0 kn mdecl cs G hcs s0 φ bf cdf cwalk tyf w t γ else tG w t γ.

Lemma tfield_acc w (hw : G w) γ t : tfield_okb t ->
  AC.AccR (lvl w s0) (fun X => Qop g0 kn mdecl w X γ t) (yA w t) (yB w t γ) (yG w t γ).
Proof.
  unfold tfield_okb, yA, yB, yG. destruct (vfield_okb kn mdecl cs s0 φ bf cdf cwalk tyf t) eqn:h; cbn; intros h'.
  - exact (vfield_acc g0 kn mdecl cs G hGc hcs s0 φ bf cdf cwalk tyf hg0 hGφ hbf hbsm hcf hcb hpair hsig hio htyf w hw γ t h).
  - exact (tup_acc w hw γ t h').
Qed.

Lemma tfield_small w (hw : G w) X γ t : tfield_okb t -> AC.TSp (lvl w s0) X ->
  (forall m, γ m ∈ 𝕍 (lvl w s0)) -> Qop g0 kn mdecl w X γ t ∈ 𝕍 (lvl w s0).
Proof.
  unfold tfield_okb. destruct (vfield_okb kn mdecl cs s0 φ bf cdf cwalk tyf t) eqn:h; cbn; intros h'.
  - exact (vfield_small g0 kn mdecl cs G hGc hcs s0 φ bf cdf cwalk tyf hg0 hGφ hbf hbsm hcf hcb hio htyf w hw X γ t h).
  - exact (tup_small w hw X γ t h').
Qed.

Lemma yA_small w (hw : G w) t : tfield_okb t -> yA w t ∈ 𝕍 (lvl w s0).
Proof.
  unfold tfield_okb, yA. destruct (vfield_okb kn mdecl cs s0 φ bf cdf cwalk tyf t) eqn:h; cbn; intros h'.
  - exact (xA_small g0 kn mdecl cs G hGc hcs s0 φ bf cdf cwalk tyf hGφ hbf hbsm hcf w hw t h).
  - exact (tA_small w hw t h').
Qed.

(** Run 285: the parameter check.  A value parameter is accepted when
    its type is a [kn]-free accepted field type ([pfsb]), or a
    Π-telescope of such domains ending in a sort below [s0] or in a
    propositional sort ([pi_subgb]; the leaf
    sort is compared under [φ] by [plb]); a sort below [s0] is accepted by
    [qsortsgb] itself.  The inhabitants of an accepted type are small. *)
Definition pfsb (t : term) : bool := if no_ind_occ kn t then tfield_okb t else false.
Definition plb (s : sort) : bool := if lvl_leb s s0 then true else lvl_leqcb φ s s0.
Definition psmallb (t : term) : bool := if pfsb t then true else pi_subgb plb pfsb 0 t.

Lemma pfsb_sound R : fs_sound (gV g0 kn mdecl R) (fun w => lvl w s0) G pfsb.
Proof.
  intros w γ t hw ht hγ. unfold pfsb in ht. destruct (no_ind_occ kn t) eqn:hn; [|discriminate].
  refine (transpS (fun A => A ∈ 𝕍 (lvl w s0))
    (sym (interp_genv_noocc (gV g0 kn mdecl R) g0 w t γ kn (fun _ _ _ => eqS_refl _) (gV_gb_agree g0 kn mdecl R) hn)) _).
  refine (transpS (fun A => A ∈ 𝕍 (lvl w s0)) (Qop_free g0 kn mdecl w (fun _ => ∅) γ t hn) _).
  exact (tfield_small w hw (fun _ => ∅) γ t ht (fun _ => empty_in_univ _) hγ).
Qed.

Lemma psmallb_sound R : qs_sound (gV g0 kn mdecl R) (fun w => lvl w s0) G psmallb.
Proof.
  intros w γ t x hw ht hγ hx. unfold psmallb in ht. destruct (pfsb t) eqn:hf.
  - exact (fs_qs_sound _ _ _ _ (pfsb_sound R) w γ t x hw hf hγ hx).
  - refine (pi_sub_sub (gV g0 kn mdecl R) w pfsb s0 (fun γ t => pfsb_sound R w γ t hw) plb
      (fun s h => _) t 0 γ γ x ht hγ (fun m => eqS_refl _) hγ hx).
    unfold plb in h. destruct (lvl_leb s s0) eqn:e; [exact (lvl_leb_le w s s0 e)|].
    exact (lvl_leqcb_spec _ _ _ h w (hGφ w hw)).
Qed.

(** ** The block check with pair and tuple fields *)
(** Run 286: the fields are checked after [bpar] at their own depth. *)
Definition AFb : list term :=
  flat_map (fun idecl => flat_map (fun cdecl => mapi (fun i d => bpar (ptyq kn mdecl) i d.(decl_type)) (zt cdecl))
    idecl.(ind_ctors)) mdecl.(ind_bodies).
Let AF := AFb.
Definition fldb (j k i : nat) : term := bpar (ptyq kn mdecl) i (fld mdecl j k i).

Lemma fldb_in j idecl k cdecl i d : nth_error mdecl.(ind_bodies) j = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some cdecl -> nth_error (zt cdecl) i = Some d ->
  fldb j k i = bpar (ptyq kn mdecl) i d.(decl_type) /\ In (bpar (ptyq kn mdecl) i d.(decl_type)) AFb.
Proof.
  intros hj hk hi. unfold fldb. rewrite (proj1 (fld_in mdecl j idecl k cdecl i d hj hk hi)). split; [reflexivity|].
  apply in_flat_map. exists idecl. split; [exact (nth_error_In _ _ hj)|].
  apply in_flat_map. exists cdecl. split; [exact (nth_error_In _ _ hk)|].
  apply (nth_error_In _ i). rewrite nth_error_mapi hi. reflexivity.
Qed.

Definition vqAb (w : valuation) : ZFSet := union_list (map (yA w) AF).
Definition vqB w j k i γ := yB w (fldb j k i) γ.
Definition vqG w j k i γ := yG w (fldb j k i) γ.

Definition vblock_okbT : bool :=
  (if (if (if (if (if (if forallb tfield_okb (tdedup AF) then forallb (qbody_ok kn mdecl) mdecl.(ind_bodies) else false) then qass_tel mdecl.(ind_params) else false) then (#|mdecl.(ind_params)| =? mdecl.(ind_npars)) else false) then qsortsgb psmallb s0 (ptel mdecl) else false) then negb (Sort.is_propositional s0) else false) then (subst_instance_sort (abstract_ind_instance mdecl) s0 == s0) else false).

Context (hvb : vblock_okbT).

Lemma vblock_parts : [/\ forallb tfield_okb AF, forallb (qbody_ok kn mdecl) mdecl.(ind_bodies),
  qass_tel mdecl.(ind_params), #|mdecl.(ind_params)| = mdecl.(ind_npars),
  qsortsgb psmallb s0 (ptel mdecl), Sort.is_propositional s0 = false &
  subst_instance_sort (abstract_ind_instance mdecl) s0 = s0].
Proof.
  move: hvb. unfold vblock_okbT. intros h.
  apply andb_prop in h as [h h7]. apply andb_prop in h as [h h6]. apply andb_prop in h as [h h5].
  apply andb_prop in h as [h h4]. apply andb_prop in h as [h h3]. apply andb_prop in h as [h1 h2].
  rewrite forallb_tdedup in h1.
  split; try assumption; [exact (proj1 (Nat.eqb_eq _ _) h4)|exact (negbTE h6)|exact (eqb_eq _ _ h7)].
Qed.

Lemma vqAb_small w (hw : G w) : vqAb w ∈ 𝕍 (lvl w s0).
Proof.
  destruct vblock_parts as [hf ? ? ? ? ? ?]. move: hf. unfold vqAb. intros hf. apply union_list_in_univ.
  induction AF as [|t l IH]; cbn in hf |- *; [exact ttS|].
  apply andb_prop in hf as [h1 h2]. exact (mkAndS (yA_small w hw t h1) (IH h2)).
Qed.

Lemma vblock_hwa w : lvl (subst_instance_valuation (abstract_ind_instance mdecl) w) s0 = lvl w s0.
Proof. destruct vblock_parts as [? ? ? ? ? ? h]. rw -lvl_subst_instance. now rw h. Qed.

(** The typed parameters: the [qGp] smallness plus membership of every
    parameter whose type [ptyq] records. *)
Definition vGp (w : valuation) (pv : list ZFSet) : SProp :=
  qGp s0 w pv ∧ (forall q T, ptyq kn mdecl q = Some T -> forall γ', pushl pv junk q ∈ interp g0 w γ' T).

Lemma pushl_add (l : list ZFSet) γ q : pushl l γ (#|l| + q) = γ q.
Proof. induction l as [|a l IH] in γ, q |- *; cbn; [reflexivity|]. rewrite <- Nat.add_succ_r. exact (IH _ _). Qed.

Lemma vbpar_eq w X pv bs i t :
  (forall q T, ptyq kn mdecl q = Some T -> forall γ', pushl pv junk q ∈ interp g0 w γ' T) -> #|bs| = i ->
  Qop g0 kn mdecl w X (pushl bs (pushl pv junk)) (bpar (ptyq kn mdecl) i t) ≡ Qop g0 kn mdecl w X (pushl bs (pushl pv junk)) t.
Proof.
  intros hp hl. unfold Qop. apply bpar_sound. intros q T hT γ'.
  rewrite <- hl, pushl_add.
  lazymatch goal with |- _ ∈ interp (gV _ _ _ ?R) _ _ _ =>
    refine (transpS (fun s => _ ∈ s) (sym (interp_genv_noocc (gV g0 kn mdecl R) g0 w T γ' kn (fun _ _ _ => eqS_refl _) (gV_gb_agree g0 kn mdecl R) _)) (hp q T hT γ')) end.
  unfold ptyq in hT. destruct nth_error as [dq|]; [|discriminate]. destruct decl_body; [discriminate|].
  destruct (wfm _ 0 _ && no_ind_occ kn _ && _) eqn:hb; [|discriminate]. injection hT as <-.
  apply andb_prop in hb as [hb _]. apply andb_prop in hb as [_ hb]. exact hb.
Qed.

Lemma vblock_hacc w j idecl k cdecl i d pv bs : G w -> nth_error mdecl.(ind_bodies) j = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some cdecl -> nth_error (zt cdecl) i = Some d -> vGp w pv -> #|bs| = i ->
  AC.AccR (lvl w s0) (fun X => Qop g0 kn mdecl w X (pushl bs (pushl pv junk)) d.(decl_type)) (vqAb w)
    (vqB w j k i (pushl bs (pushl pv junk))) (vqG w j k i (pushl bs (pushl pv junk))).
Proof.
  intros hw hj hk hi [_ hp] hl. destruct (fldb_in j idecl k cdecl i d hj hk hi) as [ef hin].
  unfold vqB, vqG. rw ef. destruct vblock_parts as [hf ? ? ? ? ? ?].
  apply (acc_widen _ _ (yA w (bpar (ptyq kn mdecl) i d.(decl_type)))).
  - apply union_list_sub. apply in_map. exact hin.
  - refine (AC.AccR_ext _ _ _ _ _ _ _ _ _ (fun _ => eqS_refl _) (fun _ _ => eqS_refl _)
      (tfield_acc w hw _ _ (proj1 (forallb_forall _ _) hf _ hin))).
    intros X. exact (vbpar_eq w X pv bs i _ hp hl).
Qed.

Lemma vblock_hfs w j idecl k cdecl i d X pv bs : G w -> nth_error mdecl.(ind_bodies) j = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some cdecl -> nth_error (zt cdecl) i = Some d ->
  vGp w pv -> #|bs| = i -> (forall b, In b bs -> b ∈ 𝕍 (lvl w s0)) -> AC.TSp (lvl w s0) X ->
  Qop g0 kn mdecl w X (pushl bs (pushl pv junk)) d.(decl_type) ∈ 𝕍 (lvl w s0).
Proof.
  intros hw hj hk hi [hp hpt] hl hbs hX. destruct (fldb_in j idecl k cdecl i d hj hk hi) as [_ hin].
  refine (transpS (fun s => s ∈ _) (vbpar_eq w X pv bs i _ hpt hl) _).
  destruct vblock_parts as [hf ? ? ? ? ? ?].
  apply (tfield_small w hw); [exact (proj1 (forallb_forall _ _) hf _ hin)|exact hX|].
  apply pushl_small; [apply pushl_small; [intros; apply empty_in_univ|exact hp]|].
  intros m. destruct (Nat.lt_ge_cases m #|bs|) as [h|h].
  - apply hbs. apply nth_In. exact h.
  - rw nth_overflow; [exact h|]. apply empty_in_univ.
Qed.

Lemma sat_ass_nth g v E Δ q d : sat_ass g v E Δ -> nth_error Δ q = Some d -> d.(decl_body) = None ->
  E q ∈ interp g v (fun n => E (S q + n)) d.(decl_type).
Proof.
  induction Δ as [|d0 Δ IH] in E, q |- *; intros h hq hb; [destruct q; discriminate|].
  destruct q as [|q]; cbn in hq.
  - injection hq as ->. destruct h as [_ h]. rewrite hb in h. exact h.
  - destruct h as [h _]. exact (IH _ q h hq hb).
Qed.

Lemma ptyq_inv q T : ptyq kn mdecl q = Some T ->
  exists d, nth_error mdecl.(ind_params) q = Some d /\ d.(decl_body) = None /\ d.(decl_type) = T /\
    wfm (fun _ => true) 0 T /\ no_ind_occ kn T /\ T@[abstract_ind_instance mdecl] = T.
Proof.
  unfold ptyq. destruct nth_error as [d|]; [|discriminate]. destruct (decl_body d) eqn:hb; [discriminate|].
  destruct (wfm _ 0 _ && _ && _) eqn:h; [|discriminate]. intros e. injection e as <-. exists d.
  apply andb_prop in h as [h h3]. apply andb_prop in h as [h1 h2].
  repeat split; try assumption. now apply eqb_eq.
Qed.

Lemma vblock_hGp_in R w pv : G w -> #|pv| = mdecl.(ind_npars) -> tsat (gV g0 kn mdecl R) w (ptel mdecl) junk pv -> vGp w pv.
Proof.
  intros hw hl ht. destruct vblock_parts as [? ? hpa hn hq hs ?]. split.
  - refine (tsat_sortsg _ w s0 hs G psmallb (psmallb_sound R) hw _ hq junk pv (fun _ => empty_in_univ _) _ ht).
    unfold ptel. rw List.length_rev. lia.
  - intros q T hT γ'. destruct (ptyq_inv q T hT) as [d [hd [hb [<- [hwf [hno _]]]]]].
    unfold ptel in ht. have hsa := tsat_sat_ass (gV g0 kn mdecl R) w mdecl.(ind_params) junk pv ht.
    have hra : qass_tel (List.rev mdecl.(ind_params)).
    { move: hpa. unfold qass_tel. now rewrite forallb_rev. }
    rewrite (qtenv_ass (gV g0 kn mdecl R) w _ junk pv hra ltac:(rewrite List.length_rev; lia)) in hsa.
    have hm := sat_ass_nth _ _ _ _ _ _ hsa hd hb.
    refine (transpS (fun s => _ ∈ s) _ hm).
    refine (trans (interp_closed _ w 0 _ _ γ' _ hwf (fun n h => ltac:(lia))) _).
    exact (interp_genv_noocc (gV g0 kn mdecl R) g0 w _ γ' kn (fun _ _ _ => eqS_refl _) (gV_gb_agree g0 kn mdecl R) hno).
Qed.

Lemma vGp_v w w' pv : vagree w w' -> vGp w pv -> vGp w' pv.
Proof.
  intros h [hp ht]. split; [intros i; rw -(block_hinv s0 w w' h); exact (hp i)|].
  intros q T hT γ'. refine (transpS (fun s => _ ∈ s) _ (ht q T hT γ')).
  destruct (interp_agree_box g0 w w' T hg0 h) as [e]. exact (e γ').
Qed.

Lemma ptyq_wa w q T γ' : ptyq kn mdecl q = Some T ->
  interp g0 (subst_instance_valuation (abstract_ind_instance mdecl) w) γ' T ≡ interp g0 w γ' T.
Proof.
  intros hT. destruct (ptyq_inv q T hT) as [d [_ [_ [_ [_ [_ he]]]]]].
  refine (trans (sym (interp_subst_instance g0 w _ T γ' hg0)) _). rewrite he. exact (eqS_refl _).
Qed.

Lemma vGp_wa w pv : vGp (subst_instance_valuation (abstract_ind_instance mdecl) w) pv ↔ vGp w pv.
Proof.
  split; intros [hp ht]; split.
  - intros i. rw -(vblock_hwa w). exact (hp i).
  - intros q T hT γ'. exact (transpS (fun s => _ ∈ s) (ptyq_wa w q T γ' hT) (ht q T hT γ')).
  - intros i. rw (vblock_hwa w). exact (hp i).
  - intros q T hT γ'. exact (transpS (fun s => _ ∈ s) (sym (ptyq_wa w q T γ' hT)) (ht q T hT γ')).
Qed.

Theorem vblock_ctor_mono : ctor_mono_on g0 kn mdecl G.
Proof.
  destruct vblock_parts as [? hbo hpa hn ? ? ?].
  refine (qnested_ctor_mono g0 kn mdecl vGp G hGc (fun w => lvl w s0) vqAb vqAb_small vqB vqG vblock_hacc vblock_hfs
    (fun j idecl h => proj1 (forallb_forall _ _) hbo _ (nth_error_In _ _ h)) hg0 (block_hinv s0) vblock_hwa
    vGp_v vGp_wa hpa hn vblock_hGp_in).
Qed.

Theorem vblock_small w (hw : G w) j args :
  fib (bbnd mdecl (subst_instance_valuation (abstract_ind_instance mdecl) w))
    (block_lfp g0 kn mdecl (subst_instance_valuation (abstract_ind_instance mdecl) w)) j args ∈ 𝕍 (lvl w s0).
Proof.
  destruct vblock_parts as [? hbo hpa hn ? ? ?].
  refine (qnested_lfp_small g0 kn mdecl vGp G hGc (fun w => lvl w s0) vqAb vqAb_small vqB vqG vblock_hacc vblock_hfs
    (fun j idecl h => proj1 (forallb_forall _ _) hbo _ (nth_error_In _ _ h)) hg0 (block_hinv s0) vblock_hwa
    vGp_v vGp_wa hpa hn vblock_hGp_in w hw j args).
Qed.

(** Run 287: the access data of the tuple operator, exported for the
    tagged nest of a virtual member. *)
Theorem vblock_acc w (hw : G w) :
  AC.AccC (lvl w s0) (QΦ g0 kn mdecl vGp w) (AbigA (vqAb w) (Dm mdecl)) (QB mdecl vqB w) (QG mdecl vqG w).
Proof. exact (QΦ_acc g0 kn mdecl vGp G (fun w => lvl w s0) vqAb vqB vqG vblock_hacc w hw). Qed.

Theorem vblock_maps w (hw : G w) : AC.Maps (lvl w s0) (QΦ g0 kn mdecl vGp w).
Proof. exact (QΦ_maps g0 kn mdecl vGp G (fun w => lvl w s0) vblock_hfs w hw). Qed.

Theorem vblock_tsp w (hw : G w) : AC.TSp (lvl w s0) (QNT g0 kn mdecl vGp (fun w => lvl w s0) w).
Proof. exact (QT_small g0 kn mdecl vGp G (fun w => lvl w s0) vqAb vqAb_small vqB vqG vblock_hacc vblock_hfs w hw). Qed.
(** Run 288: the fibre of the block's least fixed point at [wa w] is the
    least tuple ([QNT_lfp_iff]), given the four side conditions of
    Section [QN]. *)
Theorem vblock_lfp_iff
  (hpT : forall R R' w, tagree (gV g0 kn mdecl R) w (gV g0 kn mdecl R') w (ptel mdecl))
  (hnpA : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params))
  (hGp_out : forall R w pv, G w -> #|pv| = mdecl.(ind_npars) -> vGp w pv -> tsat (gV g0 kn mdecl R) w (ptel mdecl) junk pv)
  (hproj : forall j idecl, nth_error mdecl.(ind_bodies) j = Some idecl -> idecl.(ind_projs) = [])
  w (hw : G w) j args x :
  block_lfp g0 kn mdecl w j args x ↔
    x ∈ QNT g0 kn mdecl vGp (fun w => lvl w s0) w (AC.fcode j args).
Proof.
  destruct vblock_parts as [? hbo hpa hn ? ? ?].
  exact (QNT_lfp_iff_at g0 kn mdecl vGp G hGc (fun w => lvl w s0) vqAb vqAb_small vqB vqG vblock_hacc vblock_hfs
    (fun j idecl h => proj1 (forallb_forall _ _) hbo _ (nth_error_In _ _ h)) hg0 (block_hinv s0) vblock_hwa
    vGp_v vGp_wa hpa hn vblock_hGp_in hpT hnpA hGp_out hproj w hw j args x).
Qed.

(** Run 288: the same as an equation of the fibre of a single body whose
    sort is the block's sort. *)
Theorem vblock_fib
  (hpT : forall R R' w, tagree (gV g0 kn mdecl R) w (gV g0 kn mdecl R') w (ptel mdecl))
  (hnpA : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params))
  (hGp_out : forall R w pv, G w -> #|pv| = mdecl.(ind_npars) -> vGp w pv -> tsat (gV g0 kn mdecl R) w (ptel mdecl) junk pv)
  (hproj : forall j idecl, nth_error mdecl.(ind_bodies) j = Some idecl -> idecl.(ind_projs) = [])
  b (hb0 : nth_error mdecl.(ind_bodies) 0 = Some b) (hs : b.(ind_sort) = s0) w (hw : G w) args :
  fib (bbnd mdecl w)
    (block_lfp g0 kn mdecl w) 0 args ≡
    QNT g0 kn mdecl vGp (fun w => lvl w s0) w (AC.fcode 0 args).
Proof.
  have hi := vblock_lfp_iff hpT hnpA hGp_out hproj w hw 0 args.
  apply ZFext; intros x hx.
  - apply ZFincomp in hx. exact (fstS (hi x) (sndS hx)).
  - apply ZFincomp. split; [|exact (sndS (hi x) hx)].
    destruct vblock_parts as [? ? ? ? ? hns ?].
    unfold bbnd. rewrite hb0 hs hns.
    exact (ZFuniv_trans _ _ _ hx (vblock_tsp w hw (AC.fcode 0 args))).
Qed.

End TB.

(** Run 282: the type-level field check, stratified once: the fields of
    the type-level block arguments are checked by [tfield_okb] of the
    layer without type-level arguments. *)
Definition tyf0 kn mdecl cs s0 φ bf cdf cwalk : term -> bool :=
  tfield_okb kn mdecl cs s0 φ bf cdf cwalk (fun _ => false).

Definition vblock_okb kn mdecl cs s0 φ bf cdf cwalk : bool :=
  vblock_okbT kn mdecl cs s0 φ bf cdf cwalk (tyf0 kn mdecl cs s0 φ bf cdf cwalk).


(** The block check or the block check with pair fields, as used by
    [ModelNestedShape.nested_shape_gen]. *)
Section NB.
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

(** Run 282: the bound of the stratified type-level field check. *)
Lemma tyf0_small w X γ t : G w -> tyf0 kn mdecl cs s0 φ bf cdf cwalk t -> AC.TSp (lvl w s0) X ->
  (forall m, γ m ∈ 𝕍 (lvl w s0)) -> Qop g0 kn mdecl w X γ t ∈ 𝕍 (lvl w s0).
Proof.
  intros hw ht hX hγ. refine (tfield_small g0 kn mdecl cs G hGc hcs s0 φ bf cdf cwalk (fun _ => false)
    hg0 hGφ hbf hbsm hcf hcb hio _ htup w hw X γ t ht hX hγ).
  intros ? ? ? ? ? hf. discriminate hf.
Qed.

Lemma nblock_parts
  (hb : vblock_okb kn mdecl cs s0 φ bf cdf cwalk = true) :
  ctor_mono_on g0 kn mdecl G ∧
  (forall w, G w -> forall j args,
    fib (bbnd mdecl (subst_instance_valuation (abstract_ind_instance mdecl) w))
      (block_lfp g0 kn mdecl (subst_instance_valuation (abstract_ind_instance mdecl) w)) j args ∈ 𝕍 (lvl w s0)).
Proof.
  split; [exact (vblock_ctor_mono g0 kn mdecl cs G hGc hcs s0 φ bf cdf cwalk _ hg0 hGφ hbf hbsm hcf hcb hpair hsig hio tyf0_small htup hb)|].
  exact (vblock_small g0 kn mdecl cs G hGc hcs s0 φ bf cdf cwalk _ hg0 hGφ hbf hbsm hcf hcb hpair hsig hio tyf0_small htup hb).
Qed.
(** Run 287: the access data of the tuple operator of a checked block. *)
Lemma nblock_acc
  (hb : vblock_okb kn mdecl cs s0 φ bf cdf cwalk = true) w (hw : G w) :
  AC.AccC (lvl w s0) (QΦ g0 kn mdecl (vGp g0 kn mdecl s0) w)
    (AbigA (vqAb g0 kn mdecl cs G hcs s0 φ bf cdf cwalk (tyf0 kn mdecl cs s0 φ bf cdf cwalk) w) (Dm mdecl))
    (QB mdecl (vqB g0 kn mdecl cs G hcs s0 φ bf cdf cwalk (tyf0 kn mdecl cs s0 φ bf cdf cwalk)) w)
    (QG mdecl (vqG g0 kn mdecl cs G hcs s0 φ bf cdf cwalk (tyf0 kn mdecl cs s0 φ bf cdf cwalk)) w) ∧
  AbigA (vqAb g0 kn mdecl cs G hcs s0 φ bf cdf cwalk (tyf0 kn mdecl cs s0 φ bf cdf cwalk) w) (Dm mdecl) ∈ 𝕍 (lvl w s0) ∧
  AC.Maps (lvl w s0) (QΦ g0 kn mdecl (vGp g0 kn mdecl s0) w) ∧
  AC.TSp (lvl w s0) (QNT g0 kn mdecl (vGp g0 kn mdecl s0) (fun w => lvl w s0) w).
Proof.
  split; [eapply vblock_acc|split; [apply AbigA_small; eapply vqAb_small|split; [eapply vblock_maps|eapply vblock_tsp]]];
  first [exact tyf0_small|exact hw|exact hb|eassumption].
Qed.
End NB.

End ModelTupleField.
