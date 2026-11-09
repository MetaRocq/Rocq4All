(* Distributed under the terms of the MIT license. *)
(** State effects of every actual mutual-translator call. The preservation
    engine is instantiated below to prove that no existing global key or
    emitted declaration prefix disappears. This says nothing about unchanged
    payloads: a compatible-header invariant is a further obligation. *)
From Stdlib Require Import List NArith Bool Lia.
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import LeanAst LeanQuotient LeanTranslate LeanTranslateRun LeanMutualTranslate LeanBack LeanBackInj LeanMutualTranslateRun LeanMutualResolve.
Import ListNotations.
Local Open Scope bs_scope.
Local Open Scope ires_scope.
Section StableState.
Variable invariant : genv -> Env.global_declarations -> Prop.
Hypothesis state_add : forall st key decl,
 invariant (st_globals st) (st_decls st) ->
 invariant (st_globals (add_global st key decl)) (st_decls (add_global st key decl)).
Hypothesis state_push : forall st key decl,
 invariant (st_globals st) (st_decls st) ->
 invariant (st_globals (push st key decl)) (st_decls (push st key decl)).
Local Definition allowed (_ : kername) (_ : Env.global_decl) : Prop := True.
Local Definition mutual_effect st := invariant (st_globals st) (st_decls st).
Definition effect_authority_constructor c := forall mask cb, allowed (ctor_params_name (xk_name c) mask) (Env.ConstantDecl cb).
Definition effect_authority_recursor r := forall mask cb, allowed (kn_rec (xrec_name r) mask) (Env.ConstantDecl cb).
Definition effect_authority_inductive i :=
 (forall mask mb, allowed (kn (xi_name i) mask) (Env.InductiveDecl mb)) /\
 (forall c, In c (xi_ctors i) -> effect_authority_constructor c) /\
 (forall r, In r (xi_recs i) -> effect_authority_recursor r).
Definition effect_authority_quotient q := forall mask cb,
 allowed (kn (xq_name q) mask) (Env.ConstantDecl cb) /\ allowed (quot_cert_of (kn (xq_name q) mask)) (Env.ConstantDecl cb).


Lemma mutual_effect_add st key decl : mutual_effect st -> allowed key decl ->
 mutual_effect (add_global st key decl).
Proof. intros valid _. now apply state_add. Qed.
Lemma mutual_effect_push st key decl : mutual_effect st -> allowed key decl ->
 mutual_effect (push st key decl).
Proof. intros valid _. now apply state_push. Qed.
Lemma mutual_effect_add_constant st key cb : mutual_effect st -> allowed key (Env.ConstantDecl cb) ->
 mutual_effect (add_global st key (Env.ConstantDecl cb)).
Proof. apply mutual_effect_add. Qed.
Lemma mutual_effect_push_constant st key cb : mutual_effect st -> allowed key (Env.ConstantDecl cb) ->
 mutual_effect (push st key (Env.ConstantDecl cb)).
Proof. apply mutual_effect_push. Qed.
Lemma mutual_effect_add_inductive st name mask mb : mutual_effect st -> allowed (kn name mask) (Env.InductiveDecl mb) ->
 mutual_effect (add_global st (kn name mask) (Env.InductiveDecl mb)).
Proof. apply mutual_effect_add. Qed.
Lemma mutual_effect_push_inductive st name mask mb : mutual_effect st -> allowed (kn name mask) (Env.InductiveDecl mb) ->
 mutual_effect (push st (kn name mask) (Env.InductiveDecl mb)).
Proof. apply mutual_effect_push. Qed.
Lemma mutual_effect_busy st busy : mutual_effect st -> mutual_effect (set_busy st busy).
Proof. exact (fun h => h). Qed.
Lemma mutual_effect_done st done : mutual_effect st -> mutual_effect (set_done st done).
Proof. exact (fun h => h). Qed.

Lemma effect_authority_combine_left {A B} xs ys (x:A) (y:B) : In (x,y) (combine xs ys) -> In x xs.
Proof. induction xs in ys |- *; destruct ys; cbn; [tauto|tauto|tauto|].
 intros [same|member]; [inversion same;now left|right;now apply IHxs in member]. Qed.
Lemma effect_authority_combine_right {A B} xs ys (x:A) (y:B) : In (x,y) (combine xs ys) -> In y ys.
Proof. induction xs in ys |- *; destruct ys; cbn; [tauto|tauto|tauto|].
 intros [same|member]; [inversion same;now left|right;now apply IHxs in member]. Qed.
Lemma effect_authority_filter_order {A} (predicate : A -> bool) xs x :
 In x (filter predicate xs ++ filter (fun y => negb (predicate y)) xs)%list -> In x xs.
Proof. intro member. apply in_app_or in member. destruct member;apply filter_In in H;tauto. Qed.
Lemma effect_authority_recursive_key i mask rs (bodies : list (def term)) key (d : def term) cb :
 effect_authority_inductive i -> incl rs (xi_recs i) ->
 In (key,d) (combine (map (fun r => kn_rec (xrec_name r) mask) rs) bodies) -> allowed key (Env.ConstantDecl cb).
Proof.
 intros permitted included member. apply effect_authority_combine_left in member.
 apply in_map_iff in member as [r [<- present]].
 exact (proj2 (proj2 permitted) r (included r present) mask cb).
Qed.
Definition mutual_effect_pre (c : call) : Prop :=
 match c with
 | CTranslate st _ _ | CEnsure st _ _ | CImport st _ => mutual_effect st
 | _ => True
 end.
Definition mutual_effect_post (c : call) : cret c -> Prop :=
 match c as c return cret c -> Prop with
 | CTranslate _ _ _ => okQ (fun p => mutual_effect (snd p))
 | CEnsure _ _ _ | CImport _ _ => okQ mutual_effect
 | _ => fun _ => True
 end.
Local Abbreviation owp_effects := (@owp mutual_effect_pre mutual_effect_post).

Lemma mutual_effect_pure c : pure_call c -> mutual_effect_pre c.
Proof. now destruct c. Qed.

Lemma mutual_effect_pure_any {A} (o : M A) :
 (forall pre post, (forall c, pure_call c -> pre c) ->
   @owp pre post _ o (okQ (fun _ => True))) ->
 owp_effects o (okQ (fun _ => True)).
Proof. intro pure. apply pure. exact mutual_effect_pure. Qed.

Lemma mutual_effect_translate {A} st env e (k : term * istate -> M A) P :
 mutual_effect st ->
 (forall t st', mutual_effect st' -> owp_effects (k (t,st')) (okQ P)) ->
 owp_effects (mbind (translate st env e) k) (okQ P).
Proof.
 intros valid next. apply owp_mbind. cbn [translate owp mutual_effect_pre].
 split; [exact valid|]. intros [[t st']|err|err] h;
 cbn [mutual_effect_post okQ] in h |- *; auto.
Qed.

Lemma mutual_effect_annotated {A} st env e (k : term * istate -> M A) P :
 mutual_effect st ->
 (forall t st', mutual_effect st' -> owp_effects (k (t,st')) (okQ P)) ->
 owp_effects (mbind (translate_annotated st env e) k) (okQ P).
Proof.
 intros valid next. unfold translate_annotated.
 apply owp_mbind. eapply owp_mono with (Q := okQ (fun p : term * istate => mutual_effect (snd p))).
 2: { apply mutual_effect_translate; [exact valid|]. intros t st' ready.
      apply owp_mbind. eapply owp_mono.
      2: { unfold annotate. cbn [owp mutual_effect_pre].
           split; [exact I|]. intros v _. exact I. }
      intros [t'|err|err] h; cbn [okQ]; try exact I.
      apply owp_mret. exact ready. }
 intros [[t st']|err|err] h; cbn [okQ] in h |- *; auto.
Qed.

Lemma mutual_effect_smap {A B} (f : istate -> A -> M (B * istate)) st xs :
 mutual_effect st ->
 (forall st' x, mutual_effect st' -> In x xs ->
    owp_effects (f st' x) (okQ (fun p => mutual_effect (snd p)))) ->
 owp_effects (smap f st xs) (okQ (fun p => mutual_effect (snd p))).
Proof.
 intros valid actions. induction xs as [|x xs IH] in st,valid,actions |- *;
 cbn [smap]; [now apply owp_mret|].
 apply owp_mbind. eapply owp_mono.
 2: { apply actions; [exact valid|now left]. }
 intros [[v st']|err|err] ready; cbn [okQ] in ready |- *; try exact I.
 apply owp_mbind. eapply owp_mono.
 2: { apply IH; [exact ready|]. intros st'' y valid' member. apply actions; auto. now right. }
 intros [[vs st'']|err|err] final; cbn [okQ] in final |- *; try exact I.
 now apply owp_mret.
Qed.

Lemma mutual_effect_any_then {A B} (o : M A) (k : A -> M B) P :
 owp_effects o (fun _ => True) -> (forall a, owp_effects (k a) (okQ P)) ->
 owp_effects (mbind o k) (okQ P).
Proof.
 intros first next. apply owp_mbind. eapply owp_mono; [|exact first].
 intros [v|err|err] _; cbn [okQ]; auto.
Qed.

Lemma mutual_effect_sort g ctx ty : owp_effects (sort_of g ctx ty) (fun _ => True).
Proof. owp_triv. Qed.

Lemma mutual_effect_annotation g ctx ty : owp_effects (annotate g ctx ty) (fun _ => True).
Proof. owp_triv. Qed.

Lemma mutual_effect_lift {A} (r : ires A) : owp_effects (mlift r) (fun _ => True).
Proof. destruct r; exact I. Qed.

Lemma mutual_effect_ensure st name mask : mutual_effect st ->
 owp_effects (ensure st name mask) (okQ mutual_effect).
Proof.
 intro valid. cbn [ensure owp mutual_effect_pre]. split; [exact valid|].
 intros v done. exact done.
Qed.

Ltac effects_pure :=
 eapply mutual_effect_any_then;
 [first [apply mutual_effect_lift|apply mutual_effect_sort|apply mutual_effect_annotation]|];
 intros.

Lemma mutual_effect_constant st env uctx mask name c : (forall cb, allowed (kn name mask) (Env.ConstantDecl cb)) -> mutual_effect st ->
 owp_effects (build_constant st env uctx mask name c) (okQ mutual_effect).
Proof.
 intros permitted valid. unfold build_constant.
 apply mutual_effect_annotated; [exact valid|]. intros ty st1 ready.
 eapply mutual_effect_any_then.
 - destruct (xc_theorem c); owp_triv.
 - intros _. apply owp_mbind.
   eapply owp_mono with (Q := okQ (fun p : option term * istate => mutual_effect (snd p))).
   2: { destruct (xc_body c) as [e|].
        - apply mutual_effect_annotated; [exact ready|]. intros b st2 ready2.
          now apply owp_mret.
        - now apply owp_mret. }
   intros [[b st2]|err|err] ready2; cbn [okQ] in ready2 |- *; try exact I.
   effects_pure. apply owp_mret. apply mutual_effect_push_constant; [assumption|exact I].
Qed.

Lemma mutual_effect_ctor env uctx mask key nparams params st c :
 effect_authority_constructor c -> mutual_effect st ->
 owp_effects (build_ctor env uctx mask key nparams params st c)
     (okQ (fun p => mutual_effect (snd p))).
Proof.
 intros permitted valid. unfold build_ctor.
 apply mutual_effect_annotated; [exact valid|]. intros ty st1 ready.
 destruct negb; [exact I|]. apply owp_mbind.
 eapply owp_mono with (Q := okQ mutual_effect).
 2: { destruct existsb; [|now apply owp_mret].
      effects_pure. effects_pure. effects_pure. effects_pure.
      apply owp_mret. apply mutual_effect_push_constant; [assumption|exact I]. }
 intros [st2|err|err] ready2; cbn [okQ] in ready2 |- *; try exact I.
 eapply mutual_effect_any_then; [apply mutual_effect_lift|]. intros renamed.
 destruct (products renamed) as [decls result].
 eapply mutual_effect_any_then; [apply mutual_effect_lift|]. intros fields.
 destruct negb; [exact I|]. destruct (deapp result) as [head args].
 eapply mutual_effect_any_then.
 - destruct head; try exact I. destruct eq_inductive; exact I.
 - intros _. effects_pure. now apply owp_mret.
Qed.

Lemma mutual_effect_indexed_ctor env uctx mask owner member nparams params st c :
 effect_authority_constructor c -> mutual_effect st ->
 owp_effects (mutual_build_ctor env uctx mask owner member nparams params st c)
     (okQ (fun p => mutual_effect (snd p))).
Proof.
 intros permitted valid. unfold mutual_build_ctor.
 apply mutual_effect_annotated; [exact valid|]. intros ty st1 ready.
 destruct negb; [exact I|]. apply owp_mbind.
 eapply owp_mono with (Q := okQ mutual_effect).
 2: { destruct existsb; [|now apply owp_mret].
      effects_pure. effects_pure. effects_pure. effects_pure.
      apply owp_mret. apply mutual_effect_push_constant; [assumption|exact I]. }
 intros [st2|err|err] ready2; cbn [okQ] in ready2 |- *; try exact I.
 eapply mutual_effect_any_then; [apply mutual_effect_lift|]. intros renamed.
 destruct (products renamed) as [decls result].
 eapply mutual_effect_any_then; [apply mutual_effect_lift|]. intros fields.
 destruct negb; [exact I|]. destruct (deapp result) as [head args].
 eapply mutual_effect_any_then.
 - destruct head; try exact I. destruct eq_inductive; exact I.
 - intros _. effects_pure. now apply owp_mret.
Qed.

Lemma mutual_effect_smap2 {A B C} (f : istate -> A -> B -> M (C * istate)) st xs ys :
 mutual_effect st ->
 (forall st' x y, mutual_effect st' -> In x xs ->
    owp_effects (f st' x y) (okQ (fun p => mutual_effect (snd p)))) ->
 owp_effects (smap2 f st xs ys) (okQ (fun p => mutual_effect (snd p))).
Proof.
 intros valid actions. induction xs as [|x xs IH] in st,ys,valid,actions |- *;
 destruct ys as [|y ys]; cbn [smap2 mdecline owp okQ]; try exact I;
 [exact valid|].
 apply owp_mbind. eapply owp_mono.
 2: { apply actions; [exact valid|now left]. }
 intros [[v st']|err|err] ready; cbn [okQ] in ready |- *; try exact I.
 apply owp_mbind. eapply owp_mono.
 2: { apply IH; [exact ready|]. intros st'' z w h member. apply actions; [exact h|now right]. }
 intros [[vs st'']|err|err] final; cbn [okQ] in final |- *; try exact I.
 now apply owp_mret.
Qed.

Lemma mutual_effect_bind_smap {A B C} (f : istate -> A -> M (B * istate)) st xs
 (k : list B * istate -> M C) P :
 mutual_effect st ->
 (forall st' x, mutual_effect st' -> In x xs ->
    owp_effects (f st' x) (okQ (fun p => mutual_effect (snd p)))) ->
 (forall vs st', mutual_effect st' -> owp_effects (k (vs,st')) (okQ P)) ->
 owp_effects (mbind (smap f st xs) k) (okQ P).
Proof.
 intros valid actions next. apply owp_mbind. eapply owp_mono.
 2: { apply mutual_effect_smap; eassumption. }
 intros [[vs st']|err|err] ready; cbn [okQ] in ready |- *; eauto.
Qed.

Lemma mutual_effect_bind_smap2 {A B C D} (f : istate -> A -> B -> M (C * istate)) st xs ys
 (k : list C * istate -> M D) P :
 mutual_effect st ->
 (forall st' x y, mutual_effect st' -> In x xs ->
    owp_effects (f st' x y) (okQ (fun p => mutual_effect (snd p)))) ->
 (forall vs st', mutual_effect st' -> owp_effects (k (vs,st')) (okQ P)) ->
 owp_effects (mbind (smap2 f st xs ys) k) (okQ P).
Proof.
 intros valid actions next. apply owp_mbind. eapply owp_mono.
 2: { apply mutual_effect_smap2; eassumption. }
 intros [[vs st']|err|err] ready; cbn [okQ] in ready |- *; eauto.
Qed.

Lemma mutual_effect_arities st env first members : mutual_effect st ->
 owp_effects (mutual_build_arities st env first members)
  (okQ (fun p => mutual_effect (snd p))).
Proof.
 intro valid. unfold mutual_build_arities.
 apply mutual_effect_annotated; [exact valid|]. intros ty st1 ready.
 apply mutual_effect_bind_smap; [exact ready| |].
 - intros st2 i ready2 member. cbn beta.
   destruct negb; [exact I|].
   apply mutual_effect_annotated; [exact ready2|]. intros ty' st3 ready3.
   destruct (products ty') as [decls result]. destruct negb; [exact I|].
   effects_pure. effects_pure.
   destruct result; cbn [mret mreject owp okQ]; try exact I. exact ready3.
 - intros bodies st2 ready2. now apply owp_mret.
Qed.

Lemma mutual_effect_block st env uctx mask first members :
 mutual_effect st -> effect_authority_inductive first -> Forall effect_authority_inductive members ->
 owp_effects (mutual_build_inductive st env uctx mask first members) (okQ mutual_effect).
Proof.
 intros valid named members_allowed. unfold mutual_build_inductive.
 apply owp_mbind.
 eapply owp_mono with (Q := okQ (fun p : (list Env.one_inductive_body * Env.context) * istate => mutual_effect (snd p))).
 2: { apply mutual_effect_arities. exact valid. }
 intros [[[bodies params] st1]|err|err] ready; cbn [okQ] in ready |- *; try exact I.
 apply mutual_effect_bind_smap2.
 - apply mutual_effect_add_inductive; [assumption|apply (proj1 named)].
 - intros st2 [j i] body ready2 member_in. cbn beta.
   pose proof (effect_authority_combine_right _ _ _ _ member_in) as member_source.
   pose proof (proj1 (Forall_forall _ _) members_allowed i member_source) as permit_i.
   apply mutual_effect_bind_smap; [exact ready2| |].
   + intros st3 c ready3 member. apply mutual_effect_indexed_ctor; [apply (proj1 (proj2 permit_i));exact member|exact ready3].
   + intros ctors st3 ready3. now apply owp_mret.
 - intros finished st2 ready2. destruct negb; [exact I|]. apply owp_mret.
   apply mutual_effect_push_inductive; [assumption|apply (proj1 named)].
Qed.

Lemma mutual_effect_bind_ensure {A} st name mask (k : istate -> M A) P :
 mutual_effect st ->
 (forall st', mutual_effect st' -> owp_effects (k st') (okQ P)) ->
 owp_effects (mbind (ensure st name mask) k) (okQ P).
Proof.
 intros ready next. apply owp_mbind. eapply owp_mono.
 2: { now apply mutual_effect_ensure. }
 intros [st'|err|err] valid; cbn [okQ] in valid |- *; auto.
Qed.

Lemma mutual_effect_reference syms st name us : mutual_effect st ->
 owp_effects (reference syms st name us) (okQ (fun p => mutual_effect (snd p))).
Proof.
 intro ready. unfold reference. effects_pure.
 destruct Nat.ltb; [exact I|]. destruct negb; [exact I|]. effects_pure.
 apply mutual_effect_bind_ensure; [exact ready|]. intros st' valid.
 now apply owp_mret.
Qed.

Lemma mutual_effect_bind_reference {A} syms st name us (k : term * istate -> M A) P :
 mutual_effect st ->
 (forall t st', mutual_effect st' -> owp_effects (k (t,st')) (okQ P)) ->
 owp_effects (mbind (reference syms st name us) k) (okQ P).
Proof.
 intros ready next. apply owp_mbind. eapply owp_mono.
 2: { now apply mutual_effect_reference. }
 intros [[t st']|err|err] valid; cbn [okQ] in valid |- *; auto.
Qed.

Lemma mutual_effect_translate_step syms st env e : mutual_effect st ->
 owp_effects (step_translate syms st env e) (okQ (fun p => mutual_effect (snd p))).
Proof.
 intro valid. destruct e; cbn [step_translate].
 - now apply owp_mret.
 - effects_pure. now apply owp_mret.
 - effects_pure. now apply mutual_effect_reference.
 - apply mutual_effect_translate; [exact valid|]. intros t st1 ready.
   apply mutual_effect_translate; [exact ready|]. intros u st2 ready2. now apply owp_mret.
 - apply mutual_effect_translate; [exact valid|]. intros t st1 ready.
   apply mutual_effect_translate; [exact ready|]. intros u st2 ready2. now apply owp_mret.
 - apply mutual_effect_translate; [exact valid|]. intros t st1 ready.
   apply mutual_effect_translate; [exact ready|]. intros u st2 ready2. now apply owp_mret.
 - apply mutual_effect_translate; [exact valid|]. intros t st1 ready.
   apply mutual_effect_translate; [exact ready|]. intros u st2 ready2.
   apply mutual_effect_translate; [exact ready2|]. intros b st3 ready3. now apply owp_mret.
 - apply mutual_effect_translate; [exact valid|]. intros t st1 ready. now apply owp_mret.
 - destruct (parse_decimal s) as [n|]; [|exact I]. destruct N.ltb; [exact I|].
   apply mutual_effect_bind_reference; [exact valid|]. intros z st1 ready.
   apply mutual_effect_bind_reference; [exact ready|]. intros succ st2 ready2. now apply owp_mret.
 - exact I.
Qed.

Lemma mutual_effect_done_fold {A} (update : istate -> A -> KernameSet.t) xs st :
 mutual_effect st ->
 mutual_effect (fold_left (fun state x => set_done state (update state x)) xs st).
Proof. intro ready. induction xs in st,ready |- *; cbn; auto. Qed.

Lemma mutual_effect_inductive st env uctx mask i :
 mutual_effect st -> effect_authority_inductive i ->
 owp_effects (build_inductive st env uctx mask i) (okQ mutual_effect).
Proof.
 intros ready named. unfold build_inductive.
 apply mutual_effect_annotated; [exact ready|]. intros ty st1 valid.
 destruct (products ty) as [decls result]. destruct negb; [exact I|].
 eapply mutual_effect_any_then; [destruct result; exact I|]. intros s.
 effects_pure. effects_pure.
 apply mutual_effect_bind_smap.
 - apply mutual_effect_add_inductive; [assumption|apply (proj1 named)].
 - intros st2 c valid2 member. apply mutual_effect_ctor; [apply (proj1 (proj2 named));exact member|exact valid2].
 - intros ctors st2 valid2. apply owp_mret. apply mutual_effect_done_fold.
   apply mutual_effect_push_inductive; [assumption|apply (proj1 named)].
Qed.

Lemma mutual_effect_signature env uctx mask st r : effect_authority_recursor r -> mutual_effect st ->
 owp_effects (nested_rec_signature env uctx mask st r)
     (okQ (fun p => mutual_effect (snd p))).
Proof.
 intros permitted ready. unfold nested_rec_signature. destruct negb; [exact I|].
 apply mutual_effect_annotated; [exact ready|]. intros ty st1 valid.
 effects_pure. apply owp_mret. apply mutual_effect_add_constant; [assumption|exact I].
Qed.

Lemma mutual_effect_rec_body i env st r ty : mutual_effect st ->
 owp_effects (nested_rec_body i env st r ty) (okQ (fun p => mutual_effect (snd p))).
Proof.
 intro ready. unfold nested_rec_body. destruct (products ty) as [decls result].
 destruct negb; [exact I|]. effects_pure.
 eapply mutual_effect_any_then.
 - unfold whnf. cbn [owp mutual_effect_pre]. split; [exact I|]. intros v _. exact I.
 - intros major. destruct (deapp major) as [head args].
   eapply mutual_effect_any_then; [destruct head; exact I|]. intros [ii iu].
   eapply mutual_effect_any_then; [apply mutual_effect_lift|]. intros [mb ib].
   destruct orb; [exact I|]. destruct (deapp result) as [motive ignored].
   apply mutual_effect_bind_smap; [exact ready| |].
   + intros st1 cd valid member. cbn beta.
     eapply mutual_effect_any_then.
     * repeat match goal with |- context[match ?x with _ => _ end] => destruct x end; exact I.
     * intros rule. destruct negb; [exact I|].
       apply mutual_effect_translate; [exact valid|]. intros rhs st2 valid2.
       now apply owp_mret.
   + intros branches st1 valid. effects_pure. now apply owp_mret.
Qed.

Lemma mutual_effect_native_recursors st env uctx mask i : effect_authority_inductive i -> mutual_effect st ->
 owp_effects (build_mutual_recursors st env uctx mask i) (okQ mutual_effect).
Proof.
 intros permitted ready. unfold build_mutual_recursors.
 apply mutual_effect_bind_smap; [exact ready| |].
 - intros st1 r valid member. apply mutual_effect_signature; [apply (proj2 (proj2 permitted)); eapply effect_authority_filter_order;exact member|exact valid].
 - intros types st1 valid.
   apply mutual_effect_bind_smap2; [exact valid| |].
   + intros st2 r ty valid2 member. now apply mutual_effect_rec_body.
   + intros bodies st2 valid2. effects_pure. destruct existsb; [exact I|].
     apply mutual_effect_bind_smap; [exact valid2| |].
     * intros st3 [j [key definition]] valid3 member. cbn beta.
       effects_pure. effects_pure. apply owp_mret.
       apply mutual_effect_push_constant; [exact valid3|].
       eapply effect_authority_recursive_key; [exact permitted|intros r present;now apply effect_authority_filter_order in present|].
       exact (effect_authority_combine_right _ _ _ _ member).
     * intros ignored st3 valid3. now apply owp_mret.
Qed.

Lemma mutual_effect_nested_recursors st env uctx mask i : effect_authority_inductive i -> mutual_effect st ->
 owp_effects (build_nested_recursors st env uctx mask i) (okQ mutual_effect).
Proof.
 intros permitted ready. unfold build_nested_recursors.
 apply mutual_effect_bind_smap; [exact ready| |].
 - intros st1 r valid member. apply mutual_effect_signature; [apply (proj2 (proj2 permitted)); eapply effect_authority_filter_order;exact member|exact valid].
 - intros types st1 valid.
   apply mutual_effect_bind_smap2; [exact valid| |].
   + intros st2 r ty valid2 member. now apply mutual_effect_rec_body.
   + intros bodies st2 valid2. effects_pure. destruct existsb; [exact I|].
     apply mutual_effect_bind_smap; [exact valid2| |].
     * intros st3 [key definition] valid3 member. cbn beta.
       effects_pure. effects_pure. effects_pure. apply owp_mret.
       apply mutual_effect_push_constant; [exact valid3|].
       eapply effect_authority_recursive_key; [exact permitted|intros r present;now apply effect_authority_filter_order in present|exact member].
     * intros ignored st3 valid3. now apply owp_mret.
Qed.

Lemma mutual_effect_recursor syms st env uctx mask i r : effect_authority_recursor r -> mutual_effect st ->
 owp_effects (build_recursor syms st env uctx mask i r) (okQ mutual_effect).
Proof.
 intros permitted ready. unfold build_recursor. destruct orb; [exact I|]. effects_pure.
 apply mutual_effect_bind_reference; [exact ready|]. intros it st1 valid.
 eapply mutual_effect_any_then; [destruct it; exact I|]. intros [ii iu].
 eapply mutual_effect_any_then; [apply mutual_effect_lift|]. intros [mb ib].
 apply mutual_effect_annotated; [exact valid|]. intros ty st2 valid2.
 destruct (products ty) as [decls result]. destruct negb; [exact I|]. effects_pure.
 apply mutual_effect_bind_smap2.
 - apply mutual_effect_add_constant; [assumption|exact I].
 - intros st3 c cd valid3 member. cbn beta.
   eapply mutual_effect_any_then.
   + repeat match goal with |- context[match ?x with _ => _ end] => destruct x end; exact I.
   + intros rule. destruct negb; [exact I|].
     apply mutual_effect_translate; [exact valid3|]. intros rhs st4 valid4.
     now apply owp_mret.
 - intros branches st3 valid3. effects_pure. effects_pure. effects_pure.
   apply owp_mret. apply mutual_effect_push_constant; [assumption|exact I].
Qed.

Lemma mutual_effect_references syms st refs : mutual_effect st ->
 owp_effects (reference_all syms st refs) (okQ mutual_effect).
Proof.
 intro ready. induction refs as [|[name us] refs IH] in st,ready |- *;
 cbn [reference_all]; [now apply owp_mret|].
 apply mutual_effect_bind_reference; [exact ready|]. intros t st1 valid.
 now apply IH.
Qed.

Lemma mutual_effect_quotient syms st env uctx mask q : effect_authority_quotient q -> mutual_effect st ->
 owp_effects (build_quotient syms st env uctx mask q) (okQ mutual_effect).
Proof.
 intros permitted ready. unfold build_quotient. apply owp_mbind. eapply owp_mono.
 2: { now apply mutual_effect_references. }
 intros [st1|err|err] valid; cbn [okQ] in valid |- *; try exact I.
 effects_pure. apply owp_mbind.
 eapply owp_mono with (Q := okQ (fun p : universes_decl * istate => mutual_effect (snd p))).
 2: { destruct N.eqb.
      - apply owp_mret. apply mutual_effect_push_constant; [assumption|exact I].
      - eapply mutual_effect_any_then; [apply mutual_effect_lift|]. intros [ty body].
        effects_pure. effects_pure. effects_pure.
        apply owp_mret. apply mutual_effect_push_constant; [assumption|exact I]. }
 intros [[uc st2]|err|err] valid2; cbn [okQ] in valid2 |- *; try exact I.
 apply mutual_effect_annotated; [exact valid2|]. intros claimed st3 valid3.
 effects_pure. apply owp_mret. apply mutual_effect_push_constant; [assumption|exact I].
Qed.

Lemma mutual_effect_state_bind {A} (o : M istate) (k : istate -> M A) P :
 owp_effects o (okQ mutual_effect) ->
 (forall st, mutual_effect st -> owp_effects (k st) (okQ P)) ->
 owp_effects (mbind o k) (okQ P).
Proof.
 intros action next. apply owp_mbind. eapply owp_mono; [|exact action].
 intros [st|err|err] ready; cbn [okQ] in ready |- *; auto.
Qed.


Definition mutual_effect_symbols syms := forall name sym,
 symbol_of syms name = IOk sym ->
 match sym with
 | SymC _ => forall mask cb, allowed (kn name mask) (Env.ConstantDecl cb)
 | SymI i | SymK i _ => effect_authority_inductive i
 | SymR i r => effect_authority_inductive i /\ effect_authority_recursor r
 | SymQ q => effect_authority_quotient q
 end.
Definition mutual_effect_groups groups := forall name members,
 mutual_group_for groups name = Some members -> Forall effect_authority_inductive members.

Lemma effect_authority_group_first groups name members first :
 mutual_effect_groups groups -> mutual_group_for groups name = Some members ->
 nth_i members 0 = IOk first -> effect_authority_inductive first.
Proof.
 intros scoped found selected. pose proof (scoped name members found) as all.
 apply nth_i_nth in selected. apply (proj1 (Forall_forall _ _) all first).
 now apply nth_error_In with (n:=0).
Qed.

Lemma effect_authority_combined_recursors first members :
 effect_authority_inductive first -> Forall effect_authority_inductive members ->
 effect_authority_inductive (mutual_with_recs first (flat_map xi_recs members)).
Proof.
 intros [own [constructors recursors]] ready. split; [exact own|]. split; [exact constructors|].
 intros r member. apply in_flat_map in member as [i [present member]].
 exact (proj2 (proj2 (proj1 (Forall_forall _ _) ready i present)) r member).
Qed.
Lemma mutual_effect_ordinary_ensure syms st name mask :
 mutual_effect_symbols syms -> mutual_effect st ->
 owp_effects (step_ensure syms st name mask) (okQ mutual_effect).
Proof.
 intros names ready. unfold step_ensure.
 destruct KernameSet.mem; [now apply owp_mret|].
 destruct (symbol_of syms name) as [sym|err|err] eqn:found;
 cbn [mlift mbind orec_bind]; try exact I.
 pose proof (names name sym found) as permitted. destruct sym; cbn in permitted; try (now apply mutual_effect_ensure).
 all: destruct KernameSet.mem;
 [destruct KernameMap.mem; [now apply owp_mret|exact I]|].
 all: match goal with |- context[universe_context ?us ?m] =>
 destruct (universe_context us m) as [[env uc]|err|err]
 end; cbn [mlift mbind orec_bind]; try exact I.
 all: eapply mutual_effect_state_bind;
 [first [apply mutual_effect_constant; [apply permitted|exact ready]|
         apply mutual_effect_inductive; [exact ready|exact permitted]|
         apply mutual_effect_recursor; [exact (proj2 permitted)|exact ready]|
         apply mutual_effect_quotient; [exact permitted|exact ready]]|
  intros st1 valid; now apply owp_mret].
Qed.

Lemma mutual_effect_nested_ensure syms st name mask :
 mutual_effect_symbols syms -> mutual_effect st ->
 owp_effects (step_nested_ensure syms st name mask) (okQ mutual_effect).
Proof.
 intros names ready. unfold step_nested_ensure.
 destruct (symbol_of syms name) as [sym|err|err] eqn:found;
 try (now apply mutual_effect_ordinary_ensure).
 pose proof (names name sym found) as permitted. destruct sym; cbn in permitted; try (now apply mutual_effect_ordinary_ensure).
 destruct ordinary_inductive_recursors; [now apply mutual_effect_ordinary_ensure|].
 destruct KernameSet.mem; [now apply owp_mret|].
 destruct KernameSet.mem;
 [destruct KernameMap.mem; [now apply owp_mret|exact I]|].
 eapply mutual_effect_any_then; [apply mutual_effect_lift|]. intros [env uc].
 apply mutual_effect_nested_recursors; [exact (proj1 permitted)|exact ready].
Qed.

Lemma mutual_effect_grouped_ensure syms groups st name mask :
 mutual_effect_symbols syms -> mutual_effect_groups groups -> mutual_effect st ->
 owp_effects (mutual_ensure syms groups st name mask) (okQ mutual_effect).
Proof.
 intros names grouped ready. unfold mutual_ensure.
 destruct (symbol_of syms name) as [sym|err|err] eqn:found;
 cbn [mlift mbind orec_bind]; try exact I.
 pose proof (names name sym found) as permitted. destruct sym; cbn in permitted; cbn beta iota zeta;
 try (now apply mutual_effect_nested_ensure);
 match goal with |- context[mutual_group_for groups ?name] =>
   destruct (mutual_group_for groups name) as [members|] eqn:group_found
 end; try (now apply mutual_effect_nested_ensure).
 all: destruct KernameSet.mem; [now apply owp_mret|].
 all: destruct (nth_i members 0) as [first|err|err] eqn:first_found;
 cbn [mlift mbind orec_bind]; try exact I.
 all: destruct KernameSet.mem;
 [destruct KernameMap.mem; [now apply owp_mret|exact I]|].
 all: match goal with |- context[universe_context ?us ?m] =>
 destruct (universe_context us m) as [[env uc]|err|err]
 end; cbn [mlift mbind orec_bind]; try exact I.
 all: first [
 change (owp_effects (build_mutual_recursors st env uc mask
   (mutual_with_recs first (flat_map xi_recs members))) (okQ mutual_effect));
 apply mutual_effect_native_recursors; [apply effect_authority_combined_recursors;
   [eapply effect_authority_group_first; eassumption|eapply grouped; exact group_found]|exact ready]|
 change (owp_effects (mutual_build_inductive st env uc mask first members) (okQ mutual_effect));
 apply mutual_effect_block; [exact ready|eapply effect_authority_group_first;eassumption|eapply grouped;exact group_found]].
Qed.

Lemma mutual_effect_mutual_reference syms groups st env name us : mutual_effect st ->
 owp_effects (mutual_reference syms groups st env name us) (okQ (fun p => mutual_effect (snd p))).
Proof.
 intro ready. unfold mutual_reference. effects_pure.
 destruct a; cbn beta iota zeta; try (now apply mutual_effect_translate_step);
 match goal with |- context[mutual_group_for ?gs ?key] =>
   destruct (mutual_group_for gs key)
 end; try (now apply mutual_effect_translate_step).
 all: effects_pure; effects_pure; effects_pure.
 all: match goal with |- context[if ?test then _ else _] => destruct test end; [exact I|].
 all: effects_pure; apply mutual_effect_bind_ensure; [exact ready|];
 intros st1 valid; now apply owp_mret.
Qed.

Lemma mutual_effect_initial st name univs : mutual_effect st ->
 owp_effects (initial st name univs) (okQ mutual_effect).
Proof.
 intro ready. unfold initial. destruct Nat.ltb; [exact I|now apply mutual_effect_ensure].
Qed.

Lemma mutual_effect_fold {A} (f : istate -> A -> M istate) xs m :
 (forall st x, mutual_effect st -> owp_effects (f st x) (okQ mutual_effect)) ->
 owp_effects m (okQ mutual_effect) ->
 owp_effects (fold_left (fun action x => mbind action (fun st => f st x)) xs m) (okQ mutual_effect).
Proof.
 intros actions ready. induction xs as [|x xs IH] in m,ready |- *; cbn [fold_left]; auto.
 apply IH. eapply mutual_effect_state_bind; eauto.
Qed.

Lemma mutual_effect_import_step st ds : mutual_effect st ->
 owp_effects (step_import st ds) (okQ mutual_effect).
Proof.
 intro ready. induction ds as [|d ds IH] in st,ready |- *; cbn [step_import];
 [now apply owp_mret|].
 destruct d; eapply mutual_effect_state_bind;
 [now apply mutual_effect_initial|intros st1 valid; now apply IH|
  now apply mutual_effect_initial|intros st1 valid|
  now apply mutual_effect_initial|intros st1 valid; now apply IH].
 eapply mutual_effect_state_bind.
 - apply mutual_effect_fold.
   + intros st2 r valid2. now apply mutual_effect_initial.
   + now apply owp_mret.
 - intros st2 valid2. now apply IH.
Qed.

Theorem mutual_effect_funind syms groups :
 mutual_effect_symbols syms -> mutual_effect_groups groups ->
 funind (mutual_step syms groups) mutual_effect_pre mutual_effect_post.
Proof.
 intros names grouped c valid. apply owp_ind_step. destruct c;
 cbn [mutual_step step_nested step mutual_effect_pre mutual_effect_post] in valid |- *.
 - eapply owp_mono; [intros _ _; exact I|]. apply owp_whnf_any. exact mutual_effect_pure.
 - eapply owp_mono; [intros _ _; exact I|]. apply owp_infer_any. exact mutual_effect_pure.
 - eapply owp_mono; [intros _ _; exact I|]. apply owp_annotate_any. exact mutual_effect_pure.
 - eapply owp_mono; [intros _ _; exact I|]. apply owp_project_any. exact mutual_effect_pure.
 - destruct e; try (now apply mutual_effect_translate_step).
   now apply mutual_effect_mutual_reference.
 - now apply mutual_effect_grouped_ensure.
 - now apply mutual_effect_import_step.
Qed.

Theorem mutual_effect_graph syms groups c result :
 mutual_effect_symbols syms -> mutual_effect_groups groups ->
 graph (mutual_step syms groups) c result -> mutual_effect_pre c ->
 mutual_effect_post c result.
Proof.
 intros names grouped executed ready.
 exact (funind_graph _ _ _ _ _ (mutual_effect_funind syms groups names grouped) ready executed).
Qed.


Lemma mutual_state_symbols_any syms : mutual_effect_symbols syms.
Proof. intros name sym found. destruct sym; cbn; repeat split; intros; exact I. Qed.
Lemma mutual_state_groups_any groups : mutual_effect_groups groups.
Proof. intros name members found. apply Forall_forall. intros i member.
 repeat split; intros; exact I. Qed.
Theorem mutual_state_preservation syms groups c result :
 graph (mutual_step syms groups) c result -> mutual_effect_pre c -> mutual_effect_post c result.
Proof. apply mutual_effect_graph; [apply mutual_state_symbols_any|apply mutual_state_groups_any]. Qed.
End StableState.

Definition mutual_growth_from (base : istate) (g : genv) (decls : Env.global_declarations) : Prop :=
 (forall key d, KernameMap.find key (st_globals base) = Some d ->
    exists d', KernameMap.find key g = Some d') /\
 exists prefix, decls = List.app prefix (st_decls base).

Lemma mutual_growth_add base st key decl :
 mutual_growth_from base (st_globals st) (st_decls st) ->
 mutual_growth_from base (st_globals (add_global st key decl)) (st_decls (add_global st key decl)).
Proof.
 intros [globals emitted]. split; [|exact emitted].
 intros k d old. destruct (globals k d old) as [value found].
 cbn [add_global st_globals]. rewrite KernameMapFact.F.add_o.
 destruct KernameMapFact.F.eq_dec; [exists decl;reflexivity|exists value;exact found].
Qed.
Lemma mutual_growth_push base st key decl :
 mutual_growth_from base (st_globals st) (st_decls st) ->
 mutual_growth_from base (st_globals (push st key decl)) (st_decls (push st key decl)).
Proof.
 intros ready. split.
 - exact (proj1 (mutual_growth_add base st key decl ready)).
 - destruct ready as [_ [prefix emitted]]. exists ((key,decl)::prefix).
   cbn [push st_decls]. now rewrite emitted.
Qed.
Lemma mutual_growth_seed st : mutual_growth_from st (st_globals st) (st_decls st).
Proof. split; [intros key d found;exists d;exact found|exists [];reflexivity]. Qed.

Theorem mutual_translate_state_growth syms groups st env expression term final :
 graph (mutual_step syms groups) (CTranslate st env expression) (IOk (term,final)) ->
 mutual_growth_from st (st_globals final) (st_decls final).
Proof.
 intro executed. exact (mutual_state_preservation (mutual_growth_from st)
   (mutual_growth_add st) (mutual_growth_push st) syms groups _ _ executed (mutual_growth_seed st)).
Qed.
Theorem mutual_ensure_state_growth syms groups st name mask final :
 graph (mutual_step syms groups) (CEnsure st name mask) (IOk final) ->
 mutual_growth_from st (st_globals final) (st_decls final).
Proof.
 intro executed. exact (mutual_state_preservation (mutual_growth_from st)
   (mutual_growth_add st) (mutual_growth_push st) syms groups _ _ executed (mutual_growth_seed st)).
Qed.
Theorem mutual_import_state_growth syms groups st declarations final :
 graph (mutual_step syms groups) (CImport st declarations) (IOk final) ->
 mutual_growth_from st (st_globals final) (st_decls final).
Proof.
 intro executed. exact (mutual_state_preservation (mutual_growth_from st)
   (mutual_growth_add st) (mutual_growth_push st) syms groups _ _ executed (mutual_growth_seed st)).
Qed.

Corollary mutual_translate_emitted_record syms groups st env expression term final entry :
 graph (mutual_step syms groups) (CTranslate st env expression) (IOk (term,final)) ->
 In entry (st_decls st) -> In entry (st_decls final).
Proof.
 intros executed present. destruct (mutual_translate_state_growth _ _ _ _ _ _ _ executed)
  as [_ [prefix emitted]]. rewrite emitted. apply in_or_app. now right.
Qed.

Corollary mutual_translate_execution_growth syms groups before env expression term final :
 translator_pfix (mutual_step syms groups) (CTranslate before env expression) ↦ IOk (term,final) ->
 mutual_growth_from before (st_globals final) (st_decls final).
Proof. intro executed. exact (mutual_translate_state_growth syms groups before env expression term final (translator_pfix_graph _ _ _ executed)). Qed.
Corollary mutual_ensure_execution_growth syms groups before name mask final :
 translator_pfix (mutual_step syms groups) (CEnsure before name mask) ↦ IOk final ->
 mutual_growth_from before (st_globals final) (st_decls final).
Proof. intro executed. exact (mutual_ensure_state_growth syms groups before name mask final (translator_pfix_graph _ _ _ executed)). Qed.
Corollary mutual_import_execution_growth syms groups before declarations final :
 translator_pfix (mutual_step syms groups) (CImport before declarations) ↦ IOk final ->
 mutual_growth_from before (st_globals final) (st_decls final).
Proof. intro executed. exact (mutual_import_state_growth syms groups before declarations final (translator_pfix_graph _ _ _ executed)). Qed.

Lemma mutual_growth_trans first middle final :
 mutual_growth_from first (st_globals middle) (st_decls middle) ->
 mutual_growth_from middle (st_globals final) (st_decls final) ->
 mutual_growth_from first (st_globals final) (st_decls final).
Proof.
 intros [globals [prefix old]] [globals' [prefix' newer]]. split.
 - intros key d found. destruct (globals key d found) as [d' found']. now apply (globals' key d').
 - exists (List.app prefix' prefix). now rewrite newer,old,List.app_assoc.
Qed.
