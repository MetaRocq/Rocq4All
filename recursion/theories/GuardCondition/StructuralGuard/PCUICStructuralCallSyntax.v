(* Distributed under the terms of the MIT license. *)
(** Syntax laws for the structural guard's branch-call handler. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICSigmaCalculus.
From MetaRocq.SetModel Require Import ModelAbsSyntax ModelPCUICLemmas.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape.
Import FixShape.
Set Default Goal Selector "!".

Section BranchCall.
  Context (nB nfixed nrest nidx : nat) (nidxs : list nat).

  Lemma branch_call_short ihs k k' stk :
    #|stk| <= nfixed + nth k' nidxs 0 ->
    branch_call nB nfixed nrest nidx nidxs ihs k k' stk = None.
  Proof.
    intros h. unfold branch_call.
    destruct (Nat.leb_spec #|stk| (nfixed + nth k' nidxs 0)); [reflexivity|lia].
  Qed.

  Lemma find_ih_app k nih m k' spine idx bargs rest rest2 l q :
    find_ih k nih m k' spine idx bargs (rest ++ rest2) l q =
    option_map (fun r => mkApps r rest2) (find_ih k nih m k' spine idx bargs rest l q).
  Proof.
    induction l as [|e l IH] in q |- *; cbn; [reflexivity|].
    destruct ((ih_pos e =? m) && (ih_def e =? k')); [|exact (IH _)].
    destruct (_ && _ && _ && _); [|reflexivity].
    cbn. f_equal. rw app_assoc. apply mkApps_app.
  Qed.

  Lemma branch_call_app ihs k k' stk stk2 :
    nfixed + nth k' nidxs 0 < #|stk| ->
    branch_call nB nfixed nrest nidx nidxs ihs k k' (stk ++ stk2) =
    option_map (fun r => mkApps r stk2) (branch_call nB nfixed nrest nidx nidxs ihs k k' stk).
  Proof.
    intros hl. unfold branch_call.
    set (n1 := nfixed + nth k' nidxs 0) in *.
    destruct (Nat.leb_spec #|stk| n1); [lia|].
    destruct (Nat.leb_spec #|stk ++ stk2| n1) as [h2|h2]; [rw length_app in h2; lia|].
    have hfix : forall m, m < nfixed -> nth_error (stk ++ stk2) m = nth_error stk m.
    { intros m hm. apply nth_error_app1. lia. }
    have hfo : forallb (fun m => match nth_error (stk ++ stk2) m with
        | Some a => a.(aa_arg) == tRel (k + #|ihs| + nB + nrest + nidx + nfixed - m) | None => false end) (seq 0 nfixed)
      = forallb (fun m => match nth_error stk m with
        | Some a => a.(aa_arg) == tRel (k + #|ihs| + nB + nrest + nidx + nfixed - m) | None => false end) (seq 0 nfixed).
    { apply eq_true_iff_eq. rw !forallb_forall. split.
      - intros h m hm. have hm' := hm. apply in_seq in hm'. have h' := h m hm. rw hfix in h'; [lia|]. exact h'.
      - intros h m hm. have hm' := hm. apply in_seq in hm'. have h' := h m hm. rw hfix; [lia|]. exact h'. }
    rw hfo. destruct (negb _); [reflexivity|].
    rw nth_error_app1; [lia|].
    destruct (nth_error stk n1) as [recarg|]; [|reflexivity].
    destruct (decompose_app (aa_arg recarg)) as [hd bargs].
    destruct hd; try reflexivity.
    destruct ((k + #|ihs| <=? n) && (n <? k + #|ihs| + nB)); [|reflexivity].
    have hidx : map aa_arg (firstn (nth k' nidxs 0) (skipn nfixed (stk ++ stk2))) =
                map aa_arg (firstn (nth k' nidxs 0) (skipn nfixed stk)).
    { rw (skipn_app nfixed stk stk2) (firstn_app (nth k' nidxs 0)).
      replace (nfixed - #|stk|) with 0 by lia. cbn [skipn].
      rw length_skipn. replace (nth k' nidxs 0 - (#|stk| - nfixed)) with 0 by lia.
      cbn [firstn]. now rw app_nil_r. }
    rw hidx (firstn_app (n1 + 1) stk stk2) (skipn_app (n1 + 1) stk stk2).
    replace (n1 + 1 - #|stk|) with 0 by lia. cbn [firstn skipn]. rw app_nil_r.
    apply find_ih_app.
  Qed.

  Lemma find_ih_head k nih m k' spine idx bargs rest l q r :
    find_ih k nih m k' spine idx bargs rest l q = Some r ->
    exists q' args, q <= q' < q + #|l| /\ r = mkApps (tRel (k + nih - 1 - q')) args.
  Proof.
    induction l as [|e l IH] in q |- *; cbn; [discriminate|].
    destruct ((ih_pos e =? m) && (ih_def e =? k')).
    - destruct (_ && _ && _ && _); [|discriminate].
      intros [= <-]. exists q, (app_spine (lift_context (k + nih - q) 0 (ih_tele e)) (ih_sort e)
               (lift (k + nih - q) #|ih_tele e| (ih_body e)) (map aa_arg bargs) ++ rest).
      split; [lia|reflexivity].
    - intros h. destruct (IH _ h) as [q' [args [hq ->]]]. exists q', args. split; [lia|reflexivity].
  Qed.

  Lemma branch_call_head ihs k k' stk r :
    branch_call nB nfixed nrest nidx nidxs ihs k k' stk = Some r ->
    exists q args, q < #|ihs| /\ r = mkApps (tRel (k + q)) args.
  Proof.
    unfold branch_call.
    destruct (_ <=? _); [discriminate|]. destruct (negb _); [discriminate|].
    destruct (nth_error stk _) as [recarg|]; [|discriminate].
    destruct (decompose_app (aa_arg recarg)) as [hd bargs].
    destruct hd; try discriminate.
    destruct (_ && _); [|discriminate].
    intros h. destruct (find_ih_head _ _ _ _ _ _ _ _ _ _ _ h) as [q' [args [hq ->]]].
    exists (#|ihs| - 1 - q'), args. split; [lia|]. f_equal. f_equal. lia.
  Qed.
End BranchCall.

Section BranchCallLift.
  Context (nB nfixed nrest nidx : nat) (nidxs : list nat).
  #[local] Abbreviation fl j c := (map (map_annot_k (lift j) c)).

  Lemma find_ih_lift j c k nih m k' spine idx bargs rest l q t : c <= k -> q + #|l| <= nih ->
    find_ih k nih m k' spine idx bargs rest l q = Some t ->
    find_ih (j + k) nih m k' (fl j c spine) (map (lift j c) idx) (fl j c bargs) (fl j c rest) l q =
    Some (lift j c t).
  Proof.
    intros hc. induction l as [|e l IH] in q |- *; cbn [find_ih]; [discriminate|]. intros hq.
    destruct ((ih_pos e =? m) && (ih_def e =? k')); [|apply IH; cbn in hq; lia].
    destruct ((#|bargs| =? #|ih_tele e|) && _ && _ && _) eqn:hcond; [|discriminate].
    move/andP: hcond => [/andP [/andP [hn hidx] hsp] hba].
    rw length_map hn !forallb_map. cbn [map_annot_k aa_scod]. rw hsp hba.
    rw (_ : (map (lift j c) idx == _) = true); [|cbn [andb]].
    { rw (eqb_eq _ _ hidx) !map_map. apply/eqb_spec. apply map_ext => x.
      rw distr_lift_subst map_rev !map_map. cbn [map_annot_k aa_arg]. f_equal.
      rw List.length_rev length_map (proj1 (Nat.eqb_eq _ _) hn).
      rw simpl_lift; try (cbn in hq; lia). f_equal. cbn in hq. lia. }
    intros [= <-]. rw lift_mkApps. cbn [lift].
    destruct (Nat.leb_spec c (k + nih - 1 - q)); [|cbn in hq; lia]. do 2 f_equal.
    - f_equal. cbn in hq. lia.
    - rw map_app lift_app_spine. f_equal. f_equal.
      + rw lift_context_lift_context_le; try (cbn in hq; lia). f_equal. cbn in hq. lia.
      + rw lift_context_length simpl_lift; try (cbn in hq; lia). f_equal. cbn in hq. lia.
      + rw !map_map. reflexivity.
  Qed.

  Lemma branch_call_lift ihs j c k k' stk r : c <= k ->
    branch_call nB nfixed nrest nidx nidxs ihs k k' stk = Some r ->
    branch_call nB nfixed nrest nidx nidxs ihs (j + k) k' (fl j c stk) = Some (lift j c r).
  Proof.
    intros hc. unfold branch_call. rw length_map.
    destruct (#|stk| <=? _) eqn:hs; [discriminate|].
    set (fo := forallb _ (seq 0 nfixed)). destruct fo eqn:hfo; cbn [negb]; [|discriminate].
    rw (_ : forallb _ (seq 0 nfixed) = true).
    { apply forallb_forall. intros m hm. apply in_seq in hm.
      have := proj1 (forallb_forall _ _) hfo m (proj2 (in_seq _ _ _) hm).
      rw nth_error_map. destruct (nth_error stk m) as [a|]; cbn; [|discriminate].
      intros ea. have ea2 := eqb_eq _ _ ea. rw ea2 /=.
      destruct (Nat.leb_spec c (k + #|ihs| + nB + nrest + nidx + nfixed - m)); [|lia].
      apply/eqb_spec. f_equal. lia. }
    cbn [negb]. rw nth_error_map.
    destruct (nth_error stk _) as [ra|] eqn:hr; cbn [option_map]; [|discriminate].
    destruct (decompose_app (aa_arg ra)) as [hd bargs] eqn:hdec.
    destruct hd; try discriminate.
    have hra := decompose_app_inv hdec.
    destruct ((k + #|ihs| <=? n) && (n <? k + #|ihs| + nB)) eqn:hrange; [|discriminate].
    move: (hrange) => /andP [/Nat.leb_le h1 /Nat.ltb_lt h2].
    intros h. cbn [map_annot_k aa_arg]. rw hra lift_mkApps. cbn [lift].
    destruct (Nat.leb_spec c n); [|lia].
    rw decompose_app_mkApps //.
    rw (_ : (j + k + #|ihs| <=? j + n) && (j + n <? j + k + #|ihs| + nB) = true).
    { apply/andP; split; [apply/Nat.leb_le|apply/Nat.ltb_lt]; lia. }
    rw (_ : j + n - (j + k) - #|ihs| = n - k - #|ihs|) ; [lia|].
    rw -map_skipn !firstn_map !map_map.
    have h' := find_ih_lift j c k #|ihs| _ _ _ _ _ _ ihs 0 r hc ltac:(lia) h.
    rw map_skipn map_map in h'. exact h'.
  Qed.
End BranchCallLift.

Section BranchCallInj.
  Context (nB nfixed nrest nidx : nat) (nidxs : list nat).

  Lemma find_ih_shape k nih m k' spine idx bargs rest l q0 r :
    find_ih k nih m k' spine idx bargs rest l q0 = Some r ->
    exists q e, nth_error l (q - q0) = Some e /\ q0 <= q /\ ih_pos e = m /\ ih_def e = k' /\
      #|bargs| = #|ih_tele e| /\
      idx = map (fun t => subst (List.rev (map aa_arg bargs)) 0 (lift (k + nih - q) #|ih_tele e| t)) (ih_idx e) /\
      forallb (fun a => Sort.is_propositional a.(aa_scod) == Sort.is_propositional e.(ih_sort)) spine /\
      forallb (fun a => Sort.is_propositional a.(aa_scod) == Sort.is_propositional e.(ih_ysort)) bargs /\
      r = mkApps (tRel (k + nih - 1 - q))
            (app_spine (lift_context (k + nih - q) 0 e.(ih_tele)) e.(ih_sort)
               (lift (k + nih - q) #|e.(ih_tele)| e.(ih_body)) (map aa_arg bargs) ++ rest).
  Proof.
    induction l as [|e l IH] in q0 |- *; cbn [find_ih]; [discriminate|].
    destruct ((ih_pos e =? m) && (ih_def e =? k')) eqn:hpd.
    - destruct ((#|bargs| =? #|ih_tele e|) && _ && _ && _) eqn:hc; [|discriminate].
      move/andP: hc => [/andP [/andP [/Nat.eqb_eq hn hidx] hsp] hba].
      move/andP: hpd => [/Nat.eqb_eq hp /Nat.eqb_eq hd].
      intros [= <-]. exists q0, e. rw Nat.sub_diag.
      repeat split; try assumption; try lia. exact (eqb_eq _ _ hidx).
    - intros h. destruct (IH _ h) as [q [e' [he [hq rest']]]]. exists q, e'.
      split; [|split; [lia|exact rest']].
      replace (q - q0) with (S (q - S q0)) by lia. exact he.
  Qed.

  Lemma branch_call_shape ihs k k' stk r :
    branch_call nB nfixed nrest nidx nidxs ihs k k' stk = Some r ->
    nfixed + nth k' nidxs 0 < #|stk| /\
    (forall m, m < nfixed -> exists a, nth_error stk m = Some a /\
       a.(aa_arg) = tRel (k + #|ihs| + nB + nrest + nidx + nfixed - m)) /\
    exists recarg jj bargs, nth_error stk (nfixed + nth k' nidxs 0) = Some recarg /\
      recarg.(aa_arg) = mkApps (tRel jj) bargs /\ k + #|ihs| <= jj < k + #|ihs| + nB /\
      find_ih k #|ihs| (jj - k - #|ihs|) k' (firstn (nfixed + nth k' nidxs 0 + 1) stk)
        (map aa_arg (firstn (nth k' nidxs 0) (skipn nfixed stk))) bargs
        (skipn (nfixed + nth k' nidxs 0 + 1) stk) ihs 0 = Some r.
  Proof.
    unfold branch_call.
    destruct (Nat.leb_spec #|stk| (nfixed + nth k' nidxs 0)) as [hs|hs]; [discriminate|].
    destruct (forallb _ (seq 0 nfixed)) eqn:hfo; cbn [negb]; [|discriminate].
    destruct (nth_error stk _) as [ra|] eqn:hr; [|discriminate].
    destruct (decompose_app (aa_arg ra)) as [hd bargs] eqn:hdec.
    destruct hd; try discriminate.
    have hra := decompose_app_inv hdec.
    destruct ((k + #|ihs| <=? n) && (n <? k + #|ihs| + nB)) eqn:hrange; [|discriminate].
    move: (hrange) => /andP [/Nat.leb_le h1 /Nat.ltb_lt h2].
    intros h. split; [lia|]. split.
    - intros m hm. have := proj1 (forallb_forall _ _) hfo m (proj2 (in_seq nfixed 0 m) ltac:(lia)).
      destruct (nth_error stk m) as [a|]; [|discriminate]. intros ea. exists a.
      split; [reflexivity|exact (eqb_eq _ _ ea)].
    - exists ra, n, bargs. repeat split; try assumption; lia.
  Qed.

  Lemma branch_call_inj ihs k k1 k2 stk1 stk2 r1 r2 :
    Forall (fun e => Forall (fun d => d.(decl_body) = None) e.(ih_tele)) ihs ->
    branch_call nB nfixed nrest nidx nidxs ihs k k1 stk1 = Some r1 ->
    branch_call nB nfixed nrest nidx nidxs ihs k k2 stk2 = Some r2 ->
    erase r1 = erase r2 -> k1 = k2 /\ map erase_annot stk1 = map erase_annot stk2.
  Proof.
    intros hass e1 e2 he.
    destruct (branch_call_shape _ _ _ _ _ e1) as [hl1 [hfx1 [ra1 [jj1 [bs1 [hr1 [ea1 [hjj1 hf1]]]]]]]].
    destruct (branch_call_shape _ _ _ _ _ e2) as [hl2 [hfx2 [ra2 [jj2 [bs2 [hr2 [ea2 [hjj2 hf2]]]]]]]].
    destruct (find_ih_shape _ _ _ _ _ _ _ _ _ _ _ hf1)
      as [q1 [en1 [hn1 [_ [hpos1 [hdef1 [hb1 [hidx1 [hsp1 [hba1 er1]]]]]]]]]].
    destruct (find_ih_shape _ _ _ _ _ _ _ _ _ _ _ hf2)
      as [q2 [en2 [hn2 [_ [hpos2 [hdef2 [hb2 [hidx2 [hsp2 [hba2 er2]]]]]]]]]].
    subst r1 r2. rw !Nat.sub_0_r in hn1 hn2.
    have hq1 := nth_error_Some_length hn1. have hq2 := nth_error_Some_length hn2.
    destruct (erase_mkApps_inj (tRel _) (tRel _) _ _ eq_refl eq_refl he) as [eh es].
    cbn in eh. injection eh as eq. have eqq : q1 = q2 by lia. subst q2.
    rw hn1 in hn2. injection hn2 as <-. set (e := en1) in *.
    split; [congruence|].
    have hte : Forall (fun d => d.(decl_body) = None) (lift_context (k + #|ihs| - q1) 0 (ih_tele e)).
    { apply lift_context_assumptions. exact (proj1 (Forall_forall _ _) hass e (nth_error_In _ _ hn1)). }
    rw !map_app in es.
    apply app_inj_length_l in es as [esp erest]; [|rw !length_map].
    2: { rw -(length_map aa_arg (app_spine _ _ _ (map aa_arg bs1))) -(length_map aa_arg (app_spine _ _ _ (map aa_arg bs2))).
         rw !app_spine_args ?length_map ?lift_context_length //; lia. }
    (* the arguments of the recursive argument *)
    have ebs : map erase (map aa_arg bs1) = map erase (map aa_arg bs2).
    { have := f_equal (map aa_arg) esp. rw !map_map /=. rw -!(map_map aa_arg erase).
      rw !app_spine_args ?length_map ?lift_context_length //; lia. }
    have ebs' : map erase_annot bs1 = map erase_annot bs2.
    { apply map_eq_nth; [lia|]. intros p a1 a2 h1 h2. rw /erase_annot. f_equal.
      - apply erase_sort_eq.
        have := proj1 (forallb_forall _ _) hba1 a1 (nth_error_In _ _ h1).
        have := proj1 (forallb_forall _ _) hba2 a2 (nth_error_In _ _ h2).
        intros i2 i1. rw (eqb_eq _ _ i1) (eqb_eq _ _ i2) //.
      - have := f_equal (fun l => nth_error l p) ebs. rw !nth_error_map h1 h2 /=. congruence. }
    have ejj : jj1 = jj2 by lia. subst jj2.
    (* the stacks *)
    rw -(firstn_skipn (nfixed + nth k1 nidxs 0 + 1) stk1) -(firstn_skipn (nfixed + nth k2 nidxs 0 + 1) stk2).
    have ek : k2 = k1 by congruence. rw ek in hl2 hr2 hfx2 hf2 erest hsp2 hidx2 |- *.
    rw !map_app erest. f_equal.
    apply map_eq_nth; [rw !length_firstn; lia|].
    intros p a1 a2 h1 h2.
    have hp : p < nfixed + nth k1 nidxs 0 + 1 by (have := nth_error_Some_length h1; rw length_firstn; lia).
    rw nth_error_firstn_lt in h1; [exact hp|]. rw nth_error_firstn_lt in h2; [exact hp|].
    rw /erase_annot. f_equal.
    { apply erase_sort_eq.
      have hin1 : In a1 (firstn (nfixed + nth k1 nidxs 0 + 1) stk1)
        by (apply nth_error_In with p; rw nth_error_firstn_lt //).
      have hin2 : In a2 (firstn (nfixed + nth k1 nidxs 0 + 1) stk2)
        by (apply nth_error_In with p; rw nth_error_firstn_lt //).
      have := proj1 (forallb_forall _ _) hsp1 a1 hin1. have := proj1 (forallb_forall _ _) hsp2 a2 hin2.
      intros i2 i1. rw (eqb_eq _ _ i1) (eqb_eq _ _ i2) //. }
    destruct (Compare_dec.lt_dec p nfixed) as [hpf|hpf].
    { destruct (hfx1 p hpf) as [b1 [hb1' eb1]]. destruct (hfx2 p hpf) as [b2 [hb2' eb2]].
      rw h1 in hb1'. rw h2 in hb2'. injection hb1' as <-. injection hb2' as <-.
      rw eb1 eb2 //. }
    destruct (Compare_dec.lt_dec p (nfixed + nth k1 nidxs 0)) as [hpi|hpi].
    { (* an index argument *)
      have hi : forall (stk : list app_annot) (a : app_annot), nth_error stk p = Some a ->
          nth_error (map aa_arg (firstn (nth k1 nidxs 0) (skipn nfixed stk))) (p - nfixed) = Some a.(aa_arg).
      { intros stk a ha. rw nth_error_map nth_error_firstn_lt; [lia|].
        rw nth_error_skipn. replace (nfixed + (p - nfixed)) with p by lia. rw ha //. }
      have i1 := hi _ _ h1. have i2 := hi _ _ h2.
      rw hidx1 in i1. rw hidx2 in i2.
      rw nth_error_map in i1. rw nth_error_map in i2.
      destruct (nth_error (ih_idx e) (p - nfixed)) as [x|]; cbn in i1, i2; [|discriminate].
      injection i1 as <-. injection i2 as <-.
      rw !erase_subst !map_rev !map_map. f_equal. f_equal.
      rw -!(map_map aa_arg erase). exact ebs. }
    (* the recursive argument *)
    have hp' : p = nfixed + nth k1 nidxs 0 by lia. subst p.
    rw hr1 in h1. rw hr2 in h2. injection h1 as <-. injection h2 as <-.
    rw ea1 ea2 !erase_mkApps ebs' //.
  Qed.
End BranchCallInj.

Lemma branch_call_syn nloc nfix nB nfixed nrest nidx nidxs ihs :
  Forall (fun e => Forall (fun d => d.(decl_body) = None) e.(ih_tele)) ihs ->
  CallSyn nloc nfix #|ihs|
    (branch_call nB nfixed nrest nidx nidxs ihs) (fun k' => nfixed + nth k' nidxs 0).
Proof.
  intros hass. split.
  - intros. apply branch_call_short. assumption.
  - intros. apply branch_call_app. assumption.
  - intros. eapply branch_call_head. eassumption.
  - intros. eapply branch_call_inj; eassumption.
  - intros. eapply branch_call_lift; eassumption.
Qed.
