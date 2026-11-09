(* Distributed under the terms of the MIT license. *)
(** Source-expression read-back for indexed mutual translation. The environment
    hypotheses below state the exact universe arities and source names needed
    at references. They are metadata obligations, not a source round-trip
    premise. Deriving them for the complete imported environment remains a
    separate value invariant. *)
From Stdlib Require Import List NArith Bool Lia.
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import LeanAst LeanQuotient LeanTranslate LeanTranslateRun
  LeanNorm LeanNormProps LeanBack LeanErase LeanBackInj LeanReadbackTerm
  LeanMutualTranslate LeanMutualTranslateRun LeanMutualBack.
Import ListNotations.
Local Open Scope bs_scope.

Lemma mutual_read_mkApps G be f args :
 mutual_lean_of_term G be (mkApps f args) =
 match mutual_lean_of_term G be f, omap (mutual_lean_of_term G be) args with
 | Some x, Some xs => Some (fold_left XApp xs x) | _,_ => None end.
Proof.
 destruct args as [|arg args]; cbn [omap mkApps]; [now destruct mutual_lean_of_term|].
 destruct f; cbn [mkApps mutual_lean_of_term]; try reflexivity.
 rewrite omap_app_eq. destruct (mutual_lean_of_term G be f); cbn; [|reflexivity].
 destruct (omap (mutual_lean_of_term G be) args0); cbn; [|reflexivity].
 destruct (mutual_lean_of_term G be arg); cbn; [|reflexivity].
 destruct (omap (mutual_lean_of_term G be) args); cbn; [|reflexivity].
 now rewrite fold_left_app.
Qed.

Section ReadSource.
Variable ds : list xdecl.
Variable groups : list (list xind).
Variable G : benv.
Variable Pres : kername -> Prop.
Abbreviation syms := (symbol_table ds).
Hypothesis HGc : forall c m, In (XDConst c) ds -> Pres (kn (xc_name c) m) ->
 N.shiftr m (N.of_nat (List.length (xc_univs c))) = 0%N ->
 univ_arity G false (kn (xc_name c) m) m = Some (List.length (xc_univs c)).
Hypothesis HGi : forall i m, In (XDInd i) ds -> Pres (kn (xi_name i) m) ->
 N.shiftr m (N.of_nat (List.length (xi_univs i))) = 0%N ->
 univ_arity G true (kn (xi_name i) m) m = Some (List.length (xi_univs i)).
Hypothesis HGin : forall i m, In (XDInd i) ds -> Pres (kn (xi_name i) m) ->
 mutual_ind_name G (mkInd (kn (xi_name i) m) 0) = Some (canon_name (xi_name i)).
Hypothesis HGk : forall i m j c, In (XDInd i) ds -> Pres (kn (xi_name i) m) ->
 nth_error (xi_ctors i) j = Some c ->
 mutual_ctor_name G (mkInd (kn (xi_name i) m) 0) j = Some (canon_name (xk_name c)).
Hypothesis HGr : forall i r m, rec_in ds i r -> Pres (kn_rec (xrec_name r) m) ->
 N.shiftr m (N.of_nat (List.length (xrec_univs r))) = 0%N ->
 univ_arity G false (kn_rec (xrec_name r) m) m = Some (List.length (xrec_univs r)).
Hypothesis HGq : forall q m, In (XDQuot q) ds -> Pres (kn (xq_name q) m) ->
 N.shiftr m (N.of_nat (List.length (xq_univs q))) = 0%N ->
 univ_arity G false (kn (xq_name q) m) m = Some (List.length (xq_univs q)).
Hypothesis HGgroup : forall i members first j m,
 In (XDInd i) ds -> mutual_group_for groups (xi_name i) = Some members ->
 nth_i members 0 = IOk first -> mutual_member_index (xi_name i) members = Some j ->
 Pres (kn (xi_name first) m) ->
 N.shiftr m (N.of_nat (List.length (xi_univs i))) = 0%N ->
 univ_arity G true (kn (xi_name first) m) m = Some (List.length (xi_univs i)) /\
 mutual_ind_name G (mkInd (kn (xi_name first) m) j) = Some (canon_name (xi_name i)) /\
 (forall k c, nth_error (xi_ctors i) k = Some c ->
 mutual_ctor_name G (mkInd (kn (xi_name first) m) j) k = Some (canon_name (xk_name c))).

Lemma mutual_read_ordinary_reference ns m ce n us ss t xs :
  cenv_at ns m = Some ce ->
  imap (level (fst (fst (ugen ns m 0 0)))) us = IOk ss ->
  omap (ce_level ce) us = Some xs -> tref syms n ss = IOk t -> Forall Pres (term_refs t) ->
  mutual_lean_of_term G (bea ns m) t = Some (XConst (canon_name n) xs).
Proof.
  intros hce hss hxs. unfold tref. destruct (symbol_of syms n) as [s| |] eqn:hs; cbn [ibind]; try discriminate.
  pose proof (symbol_kinds ds n s hs) as hk.
  destruct Nat.ltb; [discriminate|]. destruct (negb _) eqn:har; [discriminate|].
  apply negb_false_iff, Nat.eqb_eq in har.
  destruct (instance_of ss) as [u| |] eqn:hu; cbn [ibind]; try discriminate. intros [= <-] hpres.
  pose proof (read_instance _ _ _ _ _ _ _ hce hss hu hxs) as hri.
  pose proof (sort_mask_shiftr ss) as hsh.
  destruct s as [c|i|i j|i r|q].
  5: { destruct hk as [hin <-]. cbn [symbol_univs] in har. rewrite har in hsh.
       cbn [ref_term term_refs] in hpres |- *. inversion hpres as [|? ? hp _]; subst. cbn [mutual_lean_of_term].
       rewrite decode_kn_kn. unfold reference_of. rewrite decode_kn_kn.
       rewrite (HGq q _ hin hp hsh), hsh. cbn [N.eqb]. rewrite <- har, hri. reflexivity. }
  all: cbn [ref_term term_refs ind inductive_mind] in hpres |- *;
    inversion hpres as [|? ? hp _]; subst; cbn [mutual_lean_of_term]; try (unfold ind; cbv iota).
  - destruct hk as [hin <-]. rewrite decode_kn_kn. unfold reference_of. rewrite decode_kn_kn.
    cbn [symbol_univs] in har. rewrite har in hsh. rewrite (HGc c _ hin hp hsh), hsh. cbn [N.eqb].
    rewrite <- har, hri. reflexivity.
  - destruct hk as [hin <-]. rewrite (HGin i _ hin hp). unfold reference_of. cbn [inductive_mind].
    rewrite decode_kn_kn. cbn [symbol_univs] in har. rewrite har in hsh. rewrite (HGi i _ hin hp hsh), hsh. cbn [N.eqb].
    rewrite <- har, hri. reflexivity.
  - destruct hk as (hin & c & hc & <-). rewrite (HGk i _ j c hin hp hc). unfold reference_of. cbn [inductive_mind].
    rewrite decode_kn_kn. cbn [symbol_univs] in har. rewrite har in hsh. rewrite (HGi i _ hin hp hsh), hsh. cbn [N.eqb].
    rewrite <- har, hri. reflexivity.
  - destruct hk as [hr <-]. rewrite decode_kn_rec. unfold reference_of. rewrite decode_kn_rec.
    cbn [symbol_univs] in har. rewrite har in hsh. rewrite (HGr i r _ hr hp hsh), hsh. cbn [N.eqb].
    rewrite <- har, hri. reflexivity.
Qed.

Lemma mutual_source_reference_levels env n us t :
 mutual_source_reference syms groups env n us = IOk t ->
 exists ss, imap (level env) us = IOk ss.
Proof.
 assert (ordinary : tr syms env (XConst n us) = IOk t ->
   exists ss, imap (level env) us = IOk ss).
 { cbn [tr]. destruct (imap (level env) us) as [ss|err|err] eqn:levels;
   cbn [ibind]; try discriminate; intros _; exists ss; reflexivity. }
 unfold mutual_source_reference.
 destruct (symbol_of syms n) as [sym|err|err]; cbn [ibind]; try discriminate.
 destruct sym as [c|i|i k|i r|q]; cbn; try exact ordinary.
 all: destruct (mutual_group_for groups (xi_name i)) as [members|]; [|exact ordinary].
 all: destruct (nth_i members 0); cbn [ibind]; try discriminate.
 all: destruct (mutual_member_index (xi_name i) members); cbn [ibind]; try discriminate.
 all: destruct (imap (level env) us) as [ss|err|err] eqn:levels;
   cbn [ibind]; try discriminate; intros _; exists ss; reflexivity.
Qed.

Lemma mutual_read_source_reference ns m ce n us ss t xs :
 cenv_at ns m = Some ce ->
 imap (level (fst (fst (ugen ns m 0 0)))) us = IOk ss ->
 omap (ce_level ce) us = Some xs ->
 mutual_source_reference syms groups (fst (fst (ugen ns m 0 0))) n us = IOk t ->
 Forall Pres (term_refs t) ->
 mutual_lean_of_term G (bea ns m) t = Some (XConst (canon_name n) xs).
Proof.
 intros hce hss hxs.
 assert (ordinary : tr syms (fst (fst (ugen ns m 0 0))) (XConst n us) = IOk t ->
    Forall Pres (term_refs t) ->
    mutual_lean_of_term G (bea ns m) t = Some (XConst (canon_name n) xs)).
 { cbn [tr]. rewrite hss. cbn [ibind].
   exact (mutual_read_ordinary_reference ns m ce n us ss t xs hce hss hxs). }
 unfold mutual_source_reference.
 destruct (symbol_of syms n) as [sym|err|err] eqn:found; cbn [ibind]; try discriminate.
 pose proof (symbol_kinds ds n sym found) as owned.
 destruct sym as [c|i|i k|i r|q]; try exact ordinary.
 all: destruct (mutual_group_for groups (xi_name i)) as [members|] eqn:group; [|exact ordinary].
 all: destruct (nth_i members 0) as [first|err|err] eqn:head; cbn [ibind]; try discriminate.
 all: destruct (mutual_member_index (xi_name i) members) as [j|] eqn:member;
      cbn [ibind]; try discriminate.
 all: rewrite hss; cbn [ibind].
 all: match goal with |- context[if ?test then _ else _] =>
      destruct test eqn:valid end; [discriminate|].
 all: change (negb (Nat.eqb (List.length ss) (List.length (xi_univs i))) ||
       Nat.ltb 12 (List.length ss) = false) in valid.
 all: apply orb_false_iff in valid as [arity limit];
      apply negb_false_iff, Nat.eqb_eq in arity.
 all: destruct (instance_of ss) as [u|err|err] eqn:instance; cbn [ibind]; try discriminate.
 all: intros [= <-] present; cbn [term_refs inductive_mind] in present;
      inversion present as [|? ? available _]; subst.
 all: pose proof (sort_mask_shiftr ss) as bounded; rewrite arity in bounded.
 - destruct owned as [source <-].
   destruct (HGgroup i members first j (sort_mask ss) source group head member available bounded)
     as [universe [named constructors]].
   cbn [mutual_lean_of_term]. rewrite named. unfold reference_of. cbn [inductive_mind].
   rewrite decode_kn_kn, universe, bounded. cbn [N.eqb].
   rewrite <- arity, (read_instance _ _ _ _ _ _ _ hce hss instance hxs). reflexivity.
 - destruct owned as [source [constructor [selected <-]]].
   destruct (HGgroup i members first j (sort_mask ss) source group head member available bounded)
     as [universe [named constructors]].
   cbn [mutual_lean_of_term]. rewrite (constructors k constructor selected).
   unfold reference_of. cbn [inductive_mind]. rewrite decode_kn_kn, universe, bounded.
   cbn [N.eqb]. rewrite <- arity, (read_instance _ _ _ _ _ _ _ hce hss instance hxs). reflexivity.
Qed.
Lemma mutual_read_nat_chain be k tz ts :
  mutual_lean_of_term G be tz = Some (XConst nat_zero_name []) ->
  mutual_lean_of_term G be ts = Some (XConst nat_succ_name []) ->
  mutual_lean_of_term G be (Nat.iter k (fun acc => app ts [acc]) tz) = Some (nat_chain k).
Proof.
  intros hz hs. induction k as [|k ih]; [exact hz|].
  unfold nat_chain. rewrite !Nat.iter_succ. fold (nat_chain k). cbv beta.
  unfold app at 1. rewrite mutual_read_mkApps, hs. cbn [omap]. rewrite ih. reflexivity.
Qed.

Theorem mutual_read_source ns m env uctx ce e t x :
  universe_context ns m = IOk (env, uctx) -> cenv_at ns m = Some ce -> core_e e ->
  mutual_source_term syms groups env e = IOk t -> Forall Pres (term_refs t) -> canon_expr ce e = Some x ->
  mutual_lean_of_term G (bea ns m) t = Some x.
Proof.
  intros hu hce. pose proof (universe_context_spec _ _ _ _ hu) as hspec.
  destruct (ugen ns m 0 0) as [[e0 nm] k] eqn:hg. destruct hspec as [-> _].
  replace e0 with (fst (fst (ugen ns m 0 0))) by now rewrite hg. clear hg.
  induction e as [i|l|n us|f ihf a iha|n a iha b ihb|n a iha b ihb|n a iha v ihv b ihb|tn j c ihc|s|s]
    in t, x |- *; intros hc; cbn [mutual_source_term canon_expr].
  - intros [= <-] _ [= <-]. cbn. now rewrite N2Nat.id.
  - destruct (level _ l) as [srt| |] eqn:hl; cbn [ibind]; try discriminate. intros [= <-] _.
    destruct (ce_level ce l) as [y|] eqn:hy; cbn; [|discriminate]. intros [= <-].
    cbn [mutual_lean_of_term]. now rewrite (read_level _ _ _ _ _ _ hce hl hy).
  - intros ht hp. destruct (mutual_source_reference_levels _ _ _ _ ht) as [ss hss].
    destruct (omap (ce_level ce) us) as [xs|] eqn:hxs; [|discriminate]. intros [= <-].
    exact (mutual_read_source_reference _ _ _ _ _ _ _ _ hce hss hxs ht hp).
  - destruct hc as [hcf hca].
    destruct (mutual_source_term syms groups _ a) as [ta| |]; cbn [ibind]; try discriminate.
    destruct (mutual_source_term syms groups _ f) as [tf| |]; cbn [ibind]; try discriminate. intros [= <-] hp.
    apply Forall_refs_app1 in hp as [hpf hpa].
    destruct (canon_expr ce f) as [xf|] eqn:hxf; [|discriminate].
    destruct (canon_expr ce a) as [xa|] eqn:hxa; [|discriminate]. intros [= <-].
    change (mutual_lean_of_term G (bea ns m) (mkApps tf [ta]) = Some (XApp xf xa)).
    rewrite mutual_read_mkApps, (ihf tf xf hcf eq_refl hpf eq_refl). cbn [omap].
    rewrite (iha ta xa hca eq_refl hpa eq_refl). reflexivity.
  - destruct hc as [hca hcb].
    destruct (mutual_source_term syms groups _ b) as [tb| |]; cbn [ibind]; try discriminate.
    destruct (mutual_source_term syms groups _ a) as [ta| |]; cbn [ibind]; try discriminate. intros [= <-] hp.
    cbn [term_refs] in hp. apply Forall_app_inv in hp as [hpa hpb].
    destruct (canon_expr ce a) as [xa|] eqn:hxa; [|discriminate].
    destruct (canon_expr ce b) as [xb|] eqn:hxb; [|discriminate]. intros [= <-].
    cbn [mutual_lean_of_term option_map].
    rewrite (iha ta xa hca eq_refl hpa eq_refl), (ihb tb xb hcb eq_refl hpb eq_refl).
    now rewrite name_of_binder_binder.
  - destruct hc as [hca hcb].
    destruct (mutual_source_term syms groups _ b) as [tb| |]; cbn [ibind]; try discriminate.
    destruct (mutual_source_term syms groups _ a) as [ta| |]; cbn [ibind]; try discriminate. intros [= <-] hp.
    cbn [term_refs] in hp. apply Forall_app_inv in hp as [hpa hpb].
    destruct (canon_expr ce a) as [xa|] eqn:hxa; [|discriminate].
    destruct (canon_expr ce b) as [xb|] eqn:hxb; [|discriminate]. intros [= <-].
    cbn [mutual_lean_of_term option_map].
    rewrite (iha ta xa hca eq_refl hpa eq_refl), (ihb tb xb hcb eq_refl hpb eq_refl).
    now rewrite name_of_binder_binder.
  - destruct hc as (hca & hcv & hcb).
    destruct (mutual_source_term syms groups _ b) as [tb| |]; cbn [ibind]; try discriminate.
    destruct (mutual_source_term syms groups _ a) as [ta| |]; cbn [ibind]; try discriminate.
    destruct (mutual_source_term syms groups _ v) as [tv| |]; cbn [ibind]; try discriminate. intros [= <-] hp.
    cbn [term_refs] in hp. apply Forall_app_inv in hp as [hpv hp]. apply Forall_app_inv in hp as [hpa hpb].
    destruct (canon_expr ce a) as [xa|] eqn:hxa; [|discriminate].
    destruct (canon_expr ce v) as [xv|] eqn:hxv; [|discriminate].
    destruct (canon_expr ce b) as [xb|] eqn:hxb; [|discriminate]. intros [= <-].
    cbn [mutual_lean_of_term option_map].
    rewrite (iha ta xa hca eq_refl hpa eq_refl), (ihv tv xv hcv eq_refl hpv eq_refl),
      (ihb tb xb hcb eq_refl hpb eq_refl).
    now rewrite name_of_binder_binder.
  - destruct hc.
  - rewrite parse_decimal_value. destruct (decimal_value s) as [kk|]; [|discriminate].
    destruct (100000 <? kk)%N; [discriminate|].
    destruct (tref _ _ []) as [tz| |] eqn:hz; cbn [ibind]; try discriminate.
    destruct (tref _ (nat_name ++ [NStr "succ"])%list []) as [ts| |] eqn:hsu; cbn [ibind]; try discriminate.
    intros [= <-] hp [= <-]. destruct (N.to_nat kk) as [|k'].
    + exact (mutual_read_ordinary_reference ns m ce _ [] [] _ [] hce eq_refl eq_refl hz hp).
    + destruct (Forall_refs_nat_iter _ _ _ _ hp) as [hps hpz]. apply mutual_read_nat_chain.
      * exact (mutual_read_ordinary_reference ns m ce _ [] [] _ [] hce eq_refl eq_refl hz hpz).
      * exact (mutual_read_ordinary_reference ns m ce _ [] [] _ [] hce eq_refl eq_refl hsu hps).
  - discriminate.
Qed.

Lemma mutual_source_reference_plainb env n us t :
 mutual_source_reference syms groups env n us = IOk t -> plainb t = true.
Proof.
 unfold mutual_source_reference.
 destruct (symbol_of syms n) as [symbol|e|e]; cbn [ibind]; try discriminate.
 destruct symbol as [c|i|i k|i r|q]; cbn; try (change (tr syms env (XConst n us) = IOk t -> plainb t = true);
   apply (tr_plainb ds env (XConst n us) t I)).
 all: destruct (mutual_group_for groups (xi_name i)) as [members|];
   [|change (tr syms env (XConst n us) = IOk t -> plainb t = true);
     apply (tr_plainb ds env (XConst n us) t I)].
 all: destruct (nth_i members 0); cbn [ibind]; try discriminate.
 all: destruct (mutual_member_index (xi_name i) members); cbn [ibind]; try discriminate.
 all: destruct (imap (level env) us) as [sorts|e|e]; cbn [ibind]; try discriminate.
 all: match goal with |- context [if ?test then _ else _] => destruct test end;
   try discriminate.
 all: destruct (instance_of sorts); cbn [ibind]; try discriminate.
 all: intros [= <-]; reflexivity.
Qed.

Lemma mutual_source_plainb env e t : core_e e -> mutual_source_term syms groups env e = IOk t -> plainb t = true.
Proof.
  induction e as [i|l|n us|f ihf a iha|n a iha b ihb|n a iha b ihb|n a iha v ihv b ihb|tn j c ihc|s|s]
    in t |- *; cbn [mutual_source_term core_e]; intros hc.
  - now intros [= <-].
  - destruct level; cbn; try discriminate. now intros [= <-].
  - apply mutual_source_reference_plainb.
  - destruct hc as [hcf hca]. destruct (mutual_source_term syms groups _ a) as [ta| |]; cbn [ibind]; try discriminate.
    destruct (mutual_source_term syms groups _ f) as [tf| |]; cbn [ibind]; try discriminate. intros [= <-]. apply plainb_app; auto.
  - destruct hc as [hca hcb]. destruct (mutual_source_term syms groups _ b) as [tb| |]; cbn [ibind]; try discriminate.
    destruct (mutual_source_term syms groups _ a) as [ta| |]; cbn [ibind]; try discriminate. intros [= <-]. cbn.
    now rewrite (iha _ hca eq_refl), (ihb _ hcb eq_refl).
  - destruct hc as [hca hcb]. destruct (mutual_source_term syms groups _ b) as [tb| |]; cbn [ibind]; try discriminate.
    destruct (mutual_source_term syms groups _ a) as [ta| |]; cbn [ibind]; try discriminate. intros [= <-]. cbn.
    now rewrite (iha _ hca eq_refl), (ihb _ hcb eq_refl).
  - destruct hc as (hca & hcv & hcb). destruct (mutual_source_term syms groups _ b) as [tb| |]; cbn [ibind]; try discriminate.
    destruct (mutual_source_term syms groups _ a) as [ta| |]; cbn [ibind]; try discriminate.
    destruct (mutual_source_term syms groups _ v) as [tv| |]; cbn [ibind]; try discriminate. intros [= <-]. cbn.
    now rewrite (iha _ hca eq_refl), (ihv _ hcv eq_refl), (ihb _ hcb eq_refl).
  - destruct hc.
  - destruct parse_decimal; [|discriminate]. destruct (_ <? _)%N; [discriminate|].
    destruct (tref _ _ []) as [tz| |] eqn:hz; cbn [ibind]; try discriminate.
    destruct (tref _ (nat_name ++ [NStr "succ"])%list []) as [tsu| |] eqn:hsu; cbn [ibind]; try discriminate.
    intros [= <-]. apply plainb_nat_iter; eapply tref_plain; eassumption.
  - discriminate.
Qed.

Theorem mutual_read_annotated_source ns m env uctx ce e t T x :
 universe_context ns m = IOk (env,uctx) -> cenv_at ns m = Some ce -> core_e e ->
 mutual_source_term syms groups env e = IOk t -> ann t T ->
 Forall Pres (term_refs t) -> canon_expr ce e = Some x ->
 mutual_lean_of_term G (bea ns m) T = Some x.
Proof.
 intros universes canonical core translated annotated present normalized.
 pose proof (mutual_source_plainb env e t core translated) as plain.
 pose proof (ann_erd_plain t T annotated plain) as erased.
 rewrite <- (mutual_reader_erasure G (bea ns m) T), erased, mutual_reader_erasure.
 exact (mutual_read_source ns m env uctx ce e t x universes canonical core translated present normalized).
Qed.
Theorem mutual_read_annotated_execution ns m env uctx ce e t st st' g ctx T x :
 universe_context ns m = IOk (env,uctx) -> cenv_at ns m = Some ce -> core_e e ->
 graph (mutual_step syms groups) (CTranslate st env e) (IOk (t,st')) ->
 graph (mutual_step syms groups) (CAnnotate g ctx t) (IOk T) ->
 Forall Pres (term_refs t) -> canon_expr ce e = Some x ->
 mutual_lean_of_term G (bea ns m) T = Some x.
Proof.
 intros universes canonical core translated annotated present normalized.
 pose proof (mutual_translate_graph syms groups st env e t st' translated) as source.
 pose proof (mutual_source_plainb env e t core source) as plain.
 pose proof (proj1 (mutual_annotation_source ds groups g ctx t T annotated)
   (plain_rshb t plain)) as preserved.
 rewrite <- (mutual_reader_erasure G (bea ns m) T), (proj2 preserved), mutual_reader_erasure.
 exact (mutual_read_source ns m env uctx ce e t x universes canonical core source present normalized).
Qed.

End ReadSource.

(** These reference facts follow from an actual member's local builder
    contract. The import-wide invariant must preserve the lookup of that
    contract's block when later declarations are installed. *)
Lemma mutual_family_reference_metadata ds groups env first owner params j i body G mb mask uctx :
 mutual_family_source ds groups env first owner params (j,i) body ->
 lookup G owner = Some (Env.InductiveDecl mb) ->
 nth_error mb.(Env.ind_bodies) j = Some body ->
 mb.(Env.ind_universes) = uctx ->
 universe_context (xi_univs first) mask = IOk (env,uctx) ->
 N.shiftr mask (N.of_nat (List.length (xi_univs i))) = 0%N ->
 univ_arity G true owner mask = Some (List.length (xi_univs i)) /\
 mutual_ind_name G (mkInd owner j) = Some (canon_name (xi_name i)) /\
 (forall k c, nth_error (xi_ctors i) k = Some c ->
   mutual_ctor_name G (mkInd owner j) k = Some (canon_name (xk_name c))).
Proof.
 intros source found selected universes context bounded.
 pose proof (mutual_family_source_name ds groups env first owner params (j,i) body source) as named.
 pose proof (mutual_family_constructor_names ds groups env first owner params (j,i) body source) as ctors.
 assert (same_arity : List.length (xi_univs i) = List.length (xi_univs first)).
 { destruct source as [arity [constructors [arity_source rest]]].
   destruct arity_source as [parameters [same rest']].
   now apply forallb2_length in same. }
 split.
 - destruct (uctx_at _ _ _ _ context) as [constraints [uctx_shape rest]].
   unfold univ_arity. rewrite found. cbn [is_ind_decl Bool.eqb decl_universes].
   rewrite universes,uctx_shape. cbn. rewrite List.length_map.
   rewrite same_arity in bounded |- *. f_equal. now apply arity_mask.
 - split.
   + unfold mutual_ind_name, mutual_block_member. cbn [inductive_mind inductive_ind].
     rewrite found, selected. cbn. now rewrite named.
   + intros k c selected_ctor.
     destruct (Forall2_nth_error_Some k c ctors selected_ctor) as [out [at_ctor out_name]].
     unfold mutual_ctor_name, mutual_block_member. cbn [inductive_mind inductive_ind].
     rewrite found, selected. cbn. rewrite at_ctor. cbn. now rewrite out_name.
Qed.
