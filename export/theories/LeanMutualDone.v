(* Distributed under the terms of the MIT license. *)
(** Semantic done-cache invariant for a selected source recursor. *)
From Stdlib Require Import List NArith Bool Lia.
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import LeanAst LeanQuotient LeanTranslate LeanTranslateRun
 LeanBack LeanBackInj LeanReadbackTerm LeanNorm LeanNormProps LeanMutualTranslate
 LeanMutualTranslateRun LeanMutualResolve LeanMutualImportRequests LeanMutualRecursorMetadata
 LeanMutualRecursorCompletion LeanNestedRecursorCompletion.
Import ListNotations.
Local Open Scope bs_scope.
Local Open Scope ires_scope.
Definition done_source_arity count mask :=
 (List.length (filter (fun j => negb (N.testbit mask (N.of_nat j))) (seq 0 count)) + popcount mask)%nat.
Lemma done_context_arity ns mask env uctx :
 universe_context ns mask = IOk (env,uctx) ->
 mutual_universe_arity uctx mask = done_source_arity (List.length env) mask.
Proof.
 intro context. destruct (uctx_at _ _ _ _ context) as [cs [-> [_ ->]]].
 unfold mutual_universe_arity,done_source_arity. cbn [fst].
 rewrite List.length_map,length_unmasked,mutual_ugen_length. reflexivity.
Qed.
Section Cache.
Variables (ds : list xdecl) (current_groups : list (list xind)).
Let current_symbols := symbol_table ds.
Variables (watched : lean_name) (watch_mask : N) (watch_size : nat).
Let current_step := mutual_step current_symbols current_groups.
Let watched_key := kn watched watch_mask.
Definition done_record record := fst record = kn_rec watched watch_mask /\
 exists c body, snd record = Env.ConstantDecl c /\ Env.cst_body c = Some body /\
 mutual_universe_arity (Env.cst_universes c) watch_mask = done_source_arity watch_size watch_mask.
Definition done_recorded st := exists record, In record (st_decls st) /\ done_record record.
Definition mutual_done st :=
 KernameSet.mem watched_key (st_done st) = true -> done_recorded st.
Definition nonrec_name name := forall mask, kn name mask <> watched_key.
Definition done_authority_constructor c := nonrec_name (xk_name c).
Definition done_authority_recursor r := forall mask, kn (xrec_name r) mask = watched_key ->
 List.length (xrec_univs r) = watch_size.
Definition done_authority_inductive i := nonrec_name (xi_name i) /\
 (forall c, In c (xi_ctors i) -> done_authority_constructor c) /\
 (forall r, In r (xi_recs i) -> done_authority_recursor r).
Definition done_authority_quotient q := nonrec_name (xq_name q).
Local Definition allowed (_ : kername) (_ : Env.global_decl) : Prop := True.
Lemma mutual_done_add st key decl : mutual_done st -> allowed key decl ->
 mutual_done (add_global st key decl).
Proof. intros ready _. exact ready. Qed.
Lemma mutual_done_push st key decl : mutual_done st -> allowed key decl ->
 mutual_done (push st key decl).
Proof.
 intros ready _ marked. destruct (ready marked) as [record [present metadata]].
 exists record. split;[now right|exact metadata].
Qed.
Lemma mutual_done_add_constant st key cb : mutual_done st -> allowed key (Env.ConstantDecl cb) ->
 mutual_done (add_global st key (Env.ConstantDecl cb)).
Proof. apply mutual_done_add. Qed.
Lemma mutual_done_push_constant st key cb : mutual_done st -> allowed key (Env.ConstantDecl cb) ->
 mutual_done (push st key (Env.ConstantDecl cb)).
Proof. apply mutual_done_push. Qed.
Lemma mutual_done_add_inductive st name mask mb : mutual_done st -> allowed (kn name mask) (Env.InductiveDecl mb) ->
 mutual_done (add_global st (kn name mask) (Env.InductiveDecl mb)).
Proof. apply mutual_done_add. Qed.
Lemma mutual_done_push_inductive st name mask mb : mutual_done st -> allowed (kn name mask) (Env.InductiveDecl mb) ->
 mutual_done (push st (kn name mask) (Env.InductiveDecl mb)).
Proof. apply mutual_done_push. Qed.
Lemma mutual_done_busy st bits : mutual_done st -> mutual_done (set_busy st bits).
Proof. exact (fun h => h). Qed.
Lemma done_mark_other st name mask : nonrec_name name -> mutual_done st ->
 mutual_done (set_done st (KernameSet.add (kn name mask) (st_done st))).
Proof.
 intros different ready found. apply KernameSet.mem_spec in found.
 apply KernameSet.add_spec in found. destruct found as [same|old].
 - exfalso. apply (different mask). congruence.
 - apply ready. now apply KernameSet.mem_spec.
Qed.
Lemma done_mark_group st keys :
 Forall (fun key => key <> watched_key) keys -> mutual_done st ->
 mutual_done (set_done st (fold_left (fun bits key => KernameSet.add key bits) keys (st_done st))).
Proof.
 intros other ready marked. cbn [st_done set_done] in marked.
 apply mutual_done_fold in marked. destruct marked as [present|old];[|now apply ready].
 exfalso. exact (proj1 (Forall_forall _ _) other watched_key present eq_refl).
Qed.
Lemma done_authority_combine_left {A B} xs ys (x:A) (y:B) : In (x,y) (combine xs ys) -> In x xs.
Proof. induction xs in ys |- *; destruct ys; cbn; [tauto|tauto|tauto|].
 intros [same|member]; [inversion same;now left|right;now apply IHxs in member]. Qed.
Lemma done_authority_combine_right {A B} xs ys (x:A) (y:B) : In (x,y) (combine xs ys) -> In y ys.
Proof. induction xs in ys |- *; destruct ys; cbn; [tauto|tauto|tauto|].
 intros [same|member]; [inversion same;now left|right;now apply IHxs in member]. Qed.
Lemma done_authority_filter_order {A} (predicate : A -> bool) xs x :
 In x (filter predicate xs ++ filter (fun y => negb (predicate y)) xs)%list -> In x xs.
Proof. intro member. apply in_app_or in member. destruct member;apply filter_In in H;tauto. Qed.
Definition mutual_done_pre (c : call) : Prop :=
 match c with
 | CTranslate st _ _ | CEnsure st _ _ | CImport st _ => mutual_done st
 | _ => True
 end.
Definition mutual_done_post (c : call) : cret c -> Prop :=
 fun result => graph current_step c result /\
 match c as c return cret c -> Prop with
 | CTranslate _ _ _ => okQ (fun p => mutual_done (snd p))
 | CEnsure _ _ _ | CImport _ _ => okQ mutual_done
 | _ => fun _ => True
 end result.
Local Abbreviation owp_done := (@owp mutual_done_pre mutual_done_post).

Lemma mutual_done_pure c : pure_call c -> mutual_done_pre c.
Proof. now destruct c. Qed.

Lemma mutual_done_pure_any {A} (o : M A) :
 (forall pre post, (forall c, pure_call c -> pre c) ->
   @owp pre post _ o (okQ (fun _ => True))) ->
 owp_done o (okQ (fun _ => True)).
Proof. intro pure. apply pure. exact mutual_done_pure. Qed.

Lemma mutual_done_translate {A} st env e (k : term * istate -> M A) P :
 mutual_done st ->
 (forall t st', mutual_done st' -> owp_done (k (t,st')) (okQ P)) ->
 owp_done (mbind (translate st env e) k) (okQ P).
Proof.
 intros valid next. apply owp_mbind. cbn [translate owp mutual_done_pre].
 split; [exact valid|]. intros [[t st']|err|err] [executed h];
 cbn [mutual_done_post okQ] in h |- *; auto.
Qed.

Lemma mutual_done_annotated {A} st env e (k : term * istate -> M A) P :
 mutual_done st ->
 (forall t st', mutual_done st' -> owp_done (k (t,st')) (okQ P)) ->
 owp_done (mbind (translate_annotated st env e) k) (okQ P).
Proof.
 intros valid next. unfold translate_annotated.
 apply owp_mbind. eapply owp_mono with (Q := okQ (fun p : term * istate => mutual_done (snd p))).
 2: { apply mutual_done_translate; [exact valid|]. intros t st' ready.
      apply owp_mbind. eapply owp_mono.
      2: { unfold annotate. cbn [owp mutual_done_pre].
           split; [exact I|]. intros v _. exact I. }
      intros [t'|err|err] h; cbn [okQ]; try exact I.
      apply owp_mret. exact ready. }
 intros [[t st']|err|err] h; cbn [okQ] in h |- *; auto.
Qed.

Lemma mutual_done_smap {A B} (f : istate -> A -> M (B * istate)) st xs :
 mutual_done st ->
 (forall st' x, mutual_done st' -> In x xs ->
    owp_done (f st' x) (okQ (fun p => mutual_done (snd p)))) ->
 owp_done (smap f st xs) (okQ (fun p => mutual_done (snd p))).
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

Lemma mutual_done_any_then {A B} (o : M A) (k : A -> M B) P :
 owp_done o (fun _ => True) -> (forall a, owp_done (k a) (okQ P)) ->
 owp_done (mbind o k) (okQ P).
Proof.
 intros first next. apply owp_mbind. eapply owp_mono; [|exact first].
 intros [v|err|err] _; cbn [okQ]; auto.
Qed.

Lemma mutual_done_sort g ctx ty : owp_done (sort_of g ctx ty) (fun _ => True).
Proof. owp_triv. Qed.

Lemma mutual_done_annotation g ctx ty : owp_done (annotate g ctx ty) (fun _ => True).
Proof. owp_triv. Qed.

Lemma mutual_done_lift {A} (r : ires A) : owp_done (mlift r) (fun _ => True).
Proof. destruct r; exact I. Qed.

Lemma mutual_done_ensure st name mask : mutual_done st ->
 owp_done (ensure st name mask) (okQ mutual_done).
Proof.
 intro valid. cbn [ensure owp mutual_done_pre]. split; [exact valid|].
 intros v [executed done]. exact done.
Qed.

Ltac done_pure :=
 eapply mutual_done_any_then;
 [first [apply mutual_done_lift|apply mutual_done_sort|apply mutual_done_annotation]|];
 intros.

Lemma mutual_done_constant st env uctx mask name c : (forall cb, allowed (kn name mask) (Env.ConstantDecl cb)) -> mutual_done st ->
 owp_done (build_constant st env uctx mask name c) (okQ mutual_done).
Proof.
 intros permitted valid. unfold build_constant.
 apply mutual_done_annotated; [exact valid|]. intros ty st1 ready.
 eapply mutual_done_any_then.
 - destruct (xc_theorem c); owp_triv.
 - intros _. apply owp_mbind.
   eapply owp_mono with (Q := okQ (fun p : option term * istate => mutual_done (snd p))).
   2: { destruct (xc_body c) as [e|].
        - apply mutual_done_annotated; [exact ready|]. intros b st2 ready2.
          now apply owp_mret.
        - now apply owp_mret. }
   intros [[b st2]|err|err] ready2; cbn [okQ] in ready2 |- *; try exact I.
   done_pure. apply owp_mret. apply mutual_done_push_constant; [assumption|exact I].
Qed.

Lemma mutual_done_ctor env uctx mask key nparams params st c :
 done_authority_constructor c -> mutual_done st ->
 owp_done (build_ctor env uctx mask key nparams params st c)
     (okQ (fun p => mutual_done (snd p))).
Proof.
 intros permitted valid. unfold build_ctor.
 apply mutual_done_annotated; [exact valid|]. intros ty st1 ready.
 destruct negb; [exact I|]. apply owp_mbind.
 eapply owp_mono with (Q := okQ mutual_done).
 2: { destruct existsb; [|now apply owp_mret].
      done_pure. done_pure. done_pure. done_pure.
      apply owp_mret. apply mutual_done_push_constant; [assumption|exact I]. }
 intros [st2|err|err] ready2; cbn [okQ] in ready2 |- *; try exact I.
 eapply mutual_done_any_then; [apply mutual_done_lift|]. intros renamed.
 destruct (products renamed) as [decls result].
 eapply mutual_done_any_then; [apply mutual_done_lift|]. intros fields.
 destruct negb; [exact I|]. destruct (deapp result) as [head args].
 eapply mutual_done_any_then.
 - destruct head; try exact I. destruct eq_inductive; exact I.
 - intros _. done_pure. now apply owp_mret.
Qed.

Lemma mutual_done_indexed_ctor env uctx mask owner member nparams params st c :
 done_authority_constructor c -> mutual_done st ->
 owp_done (mutual_build_ctor env uctx mask owner member nparams params st c)
     (okQ (fun p => mutual_done (snd p))).
Proof.
 intros permitted valid. unfold mutual_build_ctor.
 apply mutual_done_annotated; [exact valid|]. intros ty st1 ready.
 destruct negb; [exact I|]. apply owp_mbind.
 eapply owp_mono with (Q := okQ mutual_done).
 2: { destruct existsb; [|now apply owp_mret].
      done_pure. done_pure. done_pure. done_pure.
      apply owp_mret. apply mutual_done_push_constant; [assumption|exact I]. }
 intros [st2|err|err] ready2; cbn [okQ] in ready2 |- *; try exact I.
 eapply mutual_done_any_then; [apply mutual_done_lift|]. intros renamed.
 destruct (products renamed) as [decls result].
 eapply mutual_done_any_then; [apply mutual_done_lift|]. intros fields.
 destruct negb; [exact I|]. destruct (deapp result) as [head args].
 eapply mutual_done_any_then.
 - destruct head; try exact I. destruct eq_inductive; exact I.
 - intros _. done_pure. now apply owp_mret.
Qed.

Lemma mutual_done_smap2 {A B C} (f : istate -> A -> B -> M (C * istate)) st xs ys :
 mutual_done st ->
 (forall st' x y, mutual_done st' -> In x xs ->
    owp_done (f st' x y) (okQ (fun p => mutual_done (snd p)))) ->
 owp_done (smap2 f st xs ys) (okQ (fun p => mutual_done (snd p))).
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

Lemma mutual_done_bind_smap {A B C} (f : istate -> A -> M (B * istate)) st xs
 (k : list B * istate -> M C) P :
 mutual_done st ->
 (forall st' x, mutual_done st' -> In x xs ->
    owp_done (f st' x) (okQ (fun p => mutual_done (snd p)))) ->
 (forall vs st', mutual_done st' -> owp_done (k (vs,st')) (okQ P)) ->
 owp_done (mbind (smap f st xs) k) (okQ P).
Proof.
 intros valid actions next. apply owp_mbind. eapply owp_mono.
 2: { apply mutual_done_smap; eassumption. }
 intros [[vs st']|err|err] ready; cbn [okQ] in ready |- *; eauto.
Qed.

Lemma mutual_done_bind_smap2 {A B C D} (f : istate -> A -> B -> M (C * istate)) st xs ys
 (k : list C * istate -> M D) P :
 mutual_done st ->
 (forall st' x y, mutual_done st' -> In x xs ->
    owp_done (f st' x y) (okQ (fun p => mutual_done (snd p)))) ->
 (forall vs st', mutual_done st' -> owp_done (k (vs,st')) (okQ P)) ->
 owp_done (mbind (smap2 f st xs ys) k) (okQ P).
Proof.
 intros valid actions next. apply owp_mbind. eapply owp_mono.
 2: { apply mutual_done_smap2; eassumption. }
 intros [[vs st']|err|err] ready; cbn [okQ] in ready |- *; eauto.
Qed.

Lemma mutual_done_arities st env first members : mutual_done st ->
 owp_done (mutual_build_arities st env first members)
  (okQ (fun p => mutual_done (snd p))).
Proof.
 intro valid. unfold mutual_build_arities.
 apply mutual_done_annotated; [exact valid|]. intros ty st1 ready.
 apply mutual_done_bind_smap; [exact ready| |].
 - intros st2 i ready2 member. cbn beta.
   destruct negb; [exact I|].
   apply mutual_done_annotated; [exact ready2|]. intros ty' st3 ready3.
   destruct (products ty') as [decls result]. destruct negb; [exact I|].
   done_pure. done_pure.
   destruct result; cbn [mret mreject owp okQ]; try exact I. exact ready3.
 - intros bodies st2 ready2. now apply owp_mret.
Qed.

Lemma mutual_done_block st env uctx mask first members :
 mutual_done st -> done_authority_inductive first -> Forall done_authority_inductive members ->
 owp_done (mutual_build_inductive st env uctx mask first members) (okQ mutual_done).
Proof.
 intros valid named members_allowed. unfold mutual_build_inductive.
 apply owp_mbind.
 eapply owp_mono with (Q := okQ (fun p : (list Env.one_inductive_body * Env.context) * istate => mutual_done (snd p))).
 2: { apply mutual_done_arities. exact valid. }
 intros [[[bodies params] st1]|err|err] ready; cbn [okQ] in ready |- *; try exact I.
 apply mutual_done_bind_smap2.
 - apply mutual_done_add_inductive; [assumption|exact I].
 - intros st2 [j i] body ready2 member_in. cbn beta.
   pose proof (done_authority_combine_right _ _ _ _ member_in) as member_source.
   pose proof (proj1 (Forall_forall _ _) members_allowed i member_source) as permit_i.
   apply mutual_done_bind_smap; [exact ready2| |].
   + intros st3 c ready3 member. apply mutual_done_indexed_ctor; [apply (proj1 (proj2 permit_i));exact member|exact ready3].
   + intros ctors st3 ready3. now apply owp_mret.
 - intros finished st2 ready2. destruct negb; [exact I|]. apply owp_mret.
   apply done_mark_group.
   + apply Forall_forall. intros key present. apply in_app_or in present as [families|constructors].
     * apply in_map_iff in families as [i [<- included]].
       exact (proj1 (proj1 (Forall_forall _ _) members_allowed i included) mask).
     * apply in_flat_map in constructors as [i [included constructor]].
       apply in_map_iff in constructor as [c [<- chosen]].
       exact (proj1 (proj2 (proj1 (Forall_forall _ _) members_allowed i included)) c chosen mask).
   + apply mutual_done_busy. apply mutual_done_push_inductive; [assumption|exact I].
Qed.

Lemma mutual_done_bind_ensure {A} st name mask (k : istate -> M A) P :
 mutual_done st ->
 (forall st', mutual_done st' -> owp_done (k st') (okQ P)) ->
 owp_done (mbind (ensure st name mask) k) (okQ P).
Proof.
 intros ready next. apply owp_mbind. eapply owp_mono.
 2: { now apply mutual_done_ensure. }
 intros [st'|err|err] valid; cbn [okQ] in valid |- *; auto.
Qed.

Lemma mutual_done_reference syms st name us : mutual_done st ->
 owp_done (reference syms st name us) (okQ (fun p => mutual_done (snd p))).
Proof.
 intro ready. unfold reference. done_pure.
 destruct Nat.ltb; [exact I|]. destruct negb; [exact I|]. done_pure.
 apply mutual_done_bind_ensure; [exact ready|]. intros st' valid.
 now apply owp_mret.
Qed.

Lemma mutual_done_bind_reference {A} syms st name us (k : term * istate -> M A) P :
 mutual_done st ->
 (forall t st', mutual_done st' -> owp_done (k (t,st')) (okQ P)) ->
 owp_done (mbind (reference syms st name us) k) (okQ P).
Proof.
 intros ready next. apply owp_mbind. eapply owp_mono.
 2: { now apply mutual_done_reference. }
 intros [[t st']|err|err] valid; cbn [okQ] in valid |- *; auto.
Qed.

Lemma mutual_done_translate_step syms st env e : mutual_done st ->
 owp_done (step_translate syms st env e) (okQ (fun p => mutual_done (snd p))).
Proof.
 intro valid. destruct e; cbn [step_translate].
 - now apply owp_mret.
 - done_pure. now apply owp_mret.
 - done_pure. now apply mutual_done_reference.
 - apply mutual_done_translate; [exact valid|]. intros t st1 ready.
   apply mutual_done_translate; [exact ready|]. intros u st2 ready2. now apply owp_mret.
 - apply mutual_done_translate; [exact valid|]. intros t st1 ready.
   apply mutual_done_translate; [exact ready|]. intros u st2 ready2. now apply owp_mret.
 - apply mutual_done_translate; [exact valid|]. intros t st1 ready.
   apply mutual_done_translate; [exact ready|]. intros u st2 ready2. now apply owp_mret.
 - apply mutual_done_translate; [exact valid|]. intros t st1 ready.
   apply mutual_done_translate; [exact ready|]. intros u st2 ready2.
   apply mutual_done_translate; [exact ready2|]. intros b st3 ready3. now apply owp_mret.
 - apply mutual_done_translate; [exact valid|]. intros t st1 ready. now apply owp_mret.
 - destruct (parse_decimal s) as [n|]; [|exact I]. destruct N.ltb; [exact I|].
   apply mutual_done_bind_reference; [exact valid|]. intros z st1 ready.
   apply mutual_done_bind_reference; [exact ready|]. intros succ st2 ready2. now apply owp_mret.
 - exact I.
Qed.

Lemma mutual_done_done_fold mask xs st :
 (forall c, In c xs -> done_authority_constructor c) -> mutual_done st ->
 mutual_done (fold_left (fun state c => set_done state
   (KernameSet.add (kn (xk_name c) mask) (st_done state))) xs st).
Proof.
 intros permitted ready. induction xs as [|c xs IH] in st,ready,permitted |- *; cbn [fold_left];auto.
 apply IH; [intros item present;apply permitted;now right|].
 apply done_mark_other; [apply permitted;now left|exact ready].
Qed.

Lemma mutual_done_inductive st env uctx mask i :
 mutual_done st -> done_authority_inductive i ->
 owp_done (build_inductive st env uctx mask i) (okQ mutual_done).
Proof.
 intros ready named. unfold build_inductive.
 apply mutual_done_annotated; [exact ready|]. intros ty st1 valid.
 destruct (products ty) as [decls result]. destruct negb; [exact I|].
 eapply mutual_done_any_then; [destruct result; exact I|]. intros s.
 done_pure. done_pure.
 apply mutual_done_bind_smap.
 - apply mutual_done_add_inductive; [assumption|exact I].
 - intros st2 c valid2 member. apply mutual_done_ctor; [apply (proj1 (proj2 named));exact member|exact valid2].
 - intros ctors st2 valid2. apply owp_mret. apply mutual_done_done_fold; [exact (proj1 (proj2 named))|].
   apply mutual_done_push_inductive; [assumption|exact I].
Qed.

Lemma mutual_done_signature env uctx mask st r : done_authority_recursor r -> mutual_done st ->
 owp_done (nested_rec_signature env uctx mask st r)
     (okQ (fun p => mutual_done (snd p))).
Proof.
 intros permitted ready. unfold nested_rec_signature. destruct negb; [exact I|].
 apply mutual_done_annotated; [exact ready|]. intros ty st1 valid.
 done_pure. apply owp_mret. apply mutual_done_add_constant; [assumption|exact I].
Qed.

Lemma mutual_done_rec_body i env st r ty : mutual_done st ->
 owp_done (nested_rec_body i env st r ty) (okQ (fun p => mutual_done (snd p))).
Proof.
 intro ready. unfold nested_rec_body. destruct (products ty) as [decls result].
 destruct negb; [exact I|]. done_pure.
 eapply mutual_done_any_then.
 - unfold whnf. cbn [owp mutual_done_pre]. split; [exact I|]. intros v _. exact I.
 - intros major. destruct (deapp major) as [head args].
   eapply mutual_done_any_then; [destruct head; exact I|]. intros [ii iu].
   eapply mutual_done_any_then; [apply mutual_done_lift|]. intros [mb ib].
   destruct orb; [exact I|]. destruct (deapp result) as [motive ignored].
   apply mutual_done_bind_smap; [exact ready| |].
   + intros st1 cd valid member. cbn beta.
     eapply mutual_done_any_then.
     * repeat match goal with |- context[match ?x with _ => _ end] => destruct x end; exact I.
     * intros rule. destruct negb; [exact I|].
       apply mutual_done_translate; [exact valid|]. intros rhs st2 valid2.
       now apply owp_mret.
   + intros branches st1 valid. done_pure. now apply owp_mret.
Qed.


Local Abbreviation gwp := (@owp (fun _ => True) (graph current_step)).
Lemma done_refine A (operation : M A) P Q :
 owp_done operation P -> gwp operation Q ->
 owp_done operation (fun v => P v /\ Q v).
Proof.
 induction operation as [v|guard next IH|request next IH]; cbn [owp]; intros first second.
 - now split.
 - intro evidence. apply IH; auto.
 - split;[exact (proj1 first)|]. intros response callback.
   apply IH;[exact (proj2 first response callback)|exact (proj2 second response (proj1 callback))].
Qed.

Lemma done_emission_retains uctx entries before final record :
 nested_record_emission uctx entries before final -> In record (st_decls before) ->
 In record (st_decls final).
Proof.
 intro trace. induction trace;intro present;[exact present|].
 apply IHtrace. now right.
Qed.
Lemma done_emitted_group (env : uenv) uctx mask ordered bodies before final :
 mutual_universe_arity uctx mask = done_source_arity (List.length env) mask ->
 Forall2 (fun r (_ : def term) => List.length (xrec_univs r) = List.length env) ordered bodies ->
 (forall r, In r ordered -> done_authority_recursor r) ->
 nested_record_emission uctx (combine (map (fun r => kn_rec (xrec_name r) mask) ordered) bodies) before final ->
 forall r, In r ordered -> kn (xrec_name r) mask = watched_key -> done_recorded final.
Proof.
 intros arity related. induction related as [|head d rest bodies size related IH] in before,final |- *;
 intros permitted trace r member same;[contradiction|].
 inversion trace;subst. destruct member as [<-|member].
 - assert (source_size : List.length (xrec_univs head) = watch_size)
    by (apply (permitted head (or_introl eq_refl) mask);exact same).
   unfold watched_key in same. apply kn_inj in same as [name mask_same]. subst mask.
   eexists (kn_rec (xrec_name head) watch_mask,_). split.
   + eapply done_emission_retains;[eassumption|now left].
   + split;[now rewrite name|]. eexists. eexists. split;[reflexivity|].
     split;[reflexivity|]. cbn [Env.cst_universes]. now rewrite <- source_size,size.
 - eapply IH;[intros item included;apply permitted;now right|eassumption|exact member|exact same].
Qed.

Lemma done_native_trace uctx group entries before final :
 native_emission_trace ds current_groups uctx group entries before final ->
 nested_record_emission uctx (map snd entries) before final.
Proof. intro trace. induction trace;cbn [map snd];[constructor|]. econstructor. exact IHtrace. Qed.
Lemma done_indexed_entries {A} (xs : list A) : forall offset,
 map snd (combine (seq offset (List.length xs)) xs) = xs.
Proof. induction xs;intro offset;cbn;[reflexivity|]. now rewrite IHxs. Qed.
Lemma done_group_marked mask ordered state : mutual_done state ->
 (forall r, In r ordered -> kn (xrec_name r) mask = watched_key -> done_recorded state) ->
 mutual_done (set_done state (fold_left (fun bits key => KernameSet.add key bits)
   (map (fun r => kn (xrec_name r) mask) ordered) (st_done state))).
Proof.
 intros ready records marked. cbn [set_done st_done] in marked. apply mutual_done_fold in marked.
 destruct marked as [member|old];[|now apply ready].
 apply in_map_iff in member as [r [same member]]. now apply (records r member same).
Qed.

Lemma done_signature_details env uctx mask st r :
 mutual_done st -> done_authority_recursor r ->
 owp_done (nested_rec_signature env uctx mask st r)
 (okQ (fun p => mutual_done (snd p) /\ List.length (xrec_univs r) = List.length env)).
Proof.
 intros ready permitted. eapply owp_mono.
 2: { apply done_refine; [now apply mutual_done_signature|apply mutual_signature_universe_length]. }
 intros [[ty state]|error|error] [valid size];cbn [okQ] in *;auto.
Qed.

Lemma done_signatures_details env uctx mask st rs : mutual_done st ->
 (forall r, In r rs -> done_authority_recursor r) ->
 owp_done (smap (nested_rec_signature env uctx mask) st rs)
 (okQ (fun p => mutual_done (snd p) /\
 Forall2 (fun r (_ : term) => List.length (xrec_univs r) = List.length env) rs (fst p))).
Proof.
 intros ready permitted. eapply owp_mono.
 2: { apply done_refine.
      - apply mutual_done_smap;[exact ready|]. intros state r valid member.
        now apply mutual_done_signature.
      - apply mutual_gwp_smap with (R := fun r (_ : term) => List.length (xrec_univs r) = List.length env). intros. apply mutual_signature_universe_length. }
 intros [[types state]|error|error] [valid sizes];cbn [okQ] in *;auto.
Qed.
Lemma done_bodies_details env first st rs types : mutual_done st ->
 Forall2 (fun r (_ : term) => List.length (xrec_univs r) = List.length env) rs types ->
 owp_done (smap2 (nested_rec_body first env) st rs types)
 (okQ (fun p => mutual_done (snd p) /\
 Forall2 (fun r (_ : def term) => List.length (xrec_univs r) = List.length env) rs (fst p))).
Proof.
 intros ready typed. eapply owp_mono.
 2: { apply done_refine.
      - apply mutual_done_smap2;[exact ready|]. intros. now apply mutual_done_rec_body.
      - eapply mutual_gwp_smap2 with (S := fun r (_ : def term) => List.length (xrec_univs r) = List.length env);[|exact typed]. intros state r ty size.
        eapply owp_mono;[|apply mutual_gwp_true]. intros [result|error|error] ignored;cbn [okQ];auto. }
 intros [[bodies state]|error|error] [valid sizes];cbn [okQ] in *;auto.
Qed.

Lemma mutual_done_native_recursors st env uctx mask first :
 done_authority_inductive first -> mutual_done st ->
 mutual_universe_arity uctx mask = done_source_arity (List.length env) mask ->
 owp_done (build_mutual_recursors st env uctx mask first) (okQ mutual_done).
Proof.
 intros named ready arity. unfold build_mutual_recursors. apply owp_mbind. eapply owp_mono.
 2: { apply done_signatures_details;[exact ready|]. intros r member.
      apply (proj2 (proj2 named)). eapply done_authority_filter_order;exact member. }
 intros [[types state1]|error|error] firstpass;cbn [okQ] in firstpass |- *;try exact I.
 destruct firstpass as [valid1 typed]. apply owp_mbind. eapply owp_mono.
 2: { eapply done_bodies_details; eassumption. }
 intros [[bodies state2]|error|error] secondpass;cbn [okQ] in secondpass |- *;try exact I.
 destruct secondpass as [valid2 body_sizes]. done_pure. destruct existsb;[exact I|].
 apply owp_mbind. eapply owp_mono.
 2: { apply done_refine.
      - apply mutual_done_smap;[exact valid2|]. intros state [j [key d]] valid member.
        cbn beta. done_pure. done_pure. apply owp_mret.
        apply mutual_done_push_constant;[exact valid|exact I].
      - apply mutual_native_emission_source. }
 intros [[values state3]|error|error] thirdpass;cbn [okQ] in thirdpass |- *;try exact I.
 destruct thirdpass as [valid3 emitted]. apply owp_mret. apply done_group_marked.
 - apply mutual_done_busy. exact valid3.
 - intros r member same. change (done_recorded state3).
   refine (done_emitted_group env uctx mask _ bodies _ state3 arity body_sizes _ _ r member same).
   + intros item included. apply (proj2 (proj2 named)). eapply done_authority_filter_order;exact included.
   + pose proof (done_native_trace _ _ _ _ _ emitted) as trace.
     rewrite done_indexed_entries in trace. exact trace.
Qed.

Lemma mutual_done_nested_recursors st env uctx mask first :
 done_authority_inductive first -> mutual_done st ->
 mutual_universe_arity uctx mask = done_source_arity (List.length env) mask ->
 owp_done (build_nested_recursors st env uctx mask first) (okQ mutual_done).
Proof.
 intros named ready arity. unfold build_nested_recursors. apply owp_mbind. eapply owp_mono.
 2: { apply done_signatures_details;[exact ready|]. intros r member.
      apply (proj2 (proj2 named)). eapply done_authority_filter_order;exact member. }
 intros [[types state1]|error|error] firstpass;cbn [okQ] in firstpass |- *;try exact I.
 destruct firstpass as [valid1 typed]. apply owp_mbind. eapply owp_mono.
 2: { eapply done_bodies_details; eassumption. }
 intros [[bodies state2]|error|error] secondpass;cbn [okQ] in secondpass |- *;try exact I.
 destruct secondpass as [valid2 body_sizes]. done_pure. destruct existsb;[exact I|].
 apply owp_mbind. eapply owp_mono.
 2: { apply done_refine.
      - apply mutual_done_smap;[exact valid2|]. intros state [key d] valid member.
        cbn beta. done_pure. done_pure. done_pure. apply owp_mret.
        apply mutual_done_push_constant;[exact valid|exact I].
      - apply nested_record_emit_list. intros state [key d].
        apply mutual_gwp_any_then. intro body. apply mutual_gwp_any_then. intro annotated.
        apply mutual_gwp_any_then. intro s. apply owp_mret. econstructor. constructor. }
 intros [[values state3]|error|error] thirdpass;cbn [okQ] in thirdpass |- *;try exact I.
 destruct thirdpass as [valid3 emitted]. apply owp_mret. apply done_group_marked.
 - apply mutual_done_busy. exact valid3.
 - intros r member same. change (done_recorded state3).
   refine (done_emitted_group env uctx mask _ bodies _ state3 arity body_sizes _ emitted r member same).
   intros item included. apply (proj2 (proj2 named)). eapply done_authority_filter_order;exact included.
Qed.

Definition done_header r mask uctx := kn (xrec_name r) mask = watched_key ->
 mutual_universe_arity uctx watch_mask = done_source_arity watch_size watch_mask.
Lemma mutual_done_recursor syms st env uctx mask i r : done_header r mask uctx -> mutual_done st ->
 owp_done (build_recursor syms st env uctx mask i r)
 (okQ (fun final => mutual_done final /\
    (kn (xrec_name r) mask = watched_key -> done_recorded final))).
Proof.
 intros header ready. unfold build_recursor. destruct orb;[exact I|]. done_pure.
 apply mutual_done_bind_reference;[exact ready|]. intros it state1 valid1.
 eapply mutual_done_any_then;[destruct it;exact I|]. intros [ii iu].
 eapply mutual_done_any_then;[apply mutual_done_lift|]. intros [mb ib].
 apply mutual_done_annotated;[exact valid1|]. intros ty state2 valid2.
 destruct (products ty) as [binders result]. destruct negb;[exact I|]. done_pure.
 apply mutual_done_bind_smap2.
 - apply mutual_done_add_constant;[exact valid2|exact I].
 - intros state3 c cd valid3 member. cbn beta. eapply mutual_done_any_then.
   + repeat match goal with |- context[match ?x with _ => _ end] => destruct x end;exact I.
   + intros rule. destruct negb;[exact I|].
     apply mutual_done_translate;[exact valid3|]. intros rhs state4 valid4. now apply owp_mret.
 - intros branches state3 valid3. done_pure. done_pure. done_pure. apply owp_mret. split.
   + apply mutual_done_push_constant;[exact valid3|exact I].
   + intro same. eexists. split;[now left|]. split.
     * unfold watched_key in same. apply kn_inj in same as [names masks]. now rewrite names,masks.
     * eexists. eexists. split;[reflexivity|]. split;[reflexivity|]. exact (header same).
Qed.
Lemma mutual_done_references syms st refs : mutual_done st ->
 owp_done (reference_all syms st refs) (okQ mutual_done).
Proof.
 intro ready. induction refs as [|[name us] refs IH] in st,ready |- *;
 cbn [reference_all]; [now apply owp_mret|].
 apply mutual_done_bind_reference; [exact ready|]. intros t st1 valid.
 now apply IH.
Qed.

Lemma mutual_done_quotient syms st env uctx mask q : done_authority_quotient q -> mutual_done st ->
 owp_done (build_quotient syms st env uctx mask q) (okQ mutual_done).
Proof.
 intros permitted ready. unfold build_quotient. apply owp_mbind. eapply owp_mono.
 2: { now apply mutual_done_references. }
 intros [st1|err|err] valid; cbn [okQ] in valid |- *; try exact I.
 done_pure. apply owp_mbind.
 eapply owp_mono with (Q := okQ (fun p : universes_decl * istate => mutual_done (snd p))).
 2: { destruct N.eqb.
      - apply owp_mret. apply mutual_done_push_constant; [assumption|exact I].
      - eapply mutual_done_any_then; [apply mutual_done_lift|]. intros [ty body].
        done_pure. done_pure. done_pure.
        apply owp_mret. apply mutual_done_push_constant; [assumption|exact I]. }
 intros [[uc st2]|err|err] valid2; cbn [okQ] in valid2 |- *; try exact I.
 apply mutual_done_annotated; [exact valid2|]. intros claimed st3 valid3.
 done_pure. apply owp_mret. apply mutual_done_push_constant; [assumption|exact I].
Qed.

Lemma mutual_done_state_bind {A} (o : M istate) (k : istate -> M A) P :
 owp_done o (okQ mutual_done) ->
 (forall st, mutual_done st -> owp_done (k st) (okQ P)) ->
 owp_done (mbind o k) (okQ P).
Proof.
 intros action next. apply owp_mbind. eapply owp_mono; [|exact action].
 intros [st|err|err] ready; cbn [okQ] in ready |- *; auto.
Qed.



Lemma done_mark_record st name mask : mutual_done st ->
 (kn name mask = watched_key -> done_recorded st) ->
 mutual_done (set_done st (KernameSet.add (kn name mask) (st_done st))).
Proof.
 intros ready record marked. apply KernameSet.mem_spec in marked.
 apply KernameSet.add_spec in marked. destruct marked as [same|old].
 - apply record. congruence.
 - apply ready. now apply KernameSet.mem_spec.
Qed.
Lemma done_header_context env uctx mask r :
 universe_context (xrec_univs r) mask = IOk (env,uctx) ->
 done_authority_recursor r -> done_header r mask uctx.
Proof.
 intros context compatible same. pose proof (compatible mask same) as size.
 unfold watched_key in same. apply kn_inj in same as [names masks]. subst mask.
 rewrite <- size. pose proof (done_context_arity _ _ _ _ context) as arity.
 assert (count : List.length env = List.length (xrec_univs r)).
 { destruct (uctx_at _ _ _ _ context) as [cs [shape [constraints ->]]]. apply mutual_ugen_length. }
 now rewrite count in arity.
Qed.
Lemma done_header_plain r mask uctx : done_header r mask uctx -> done_header r mask (plain_universes uctx).
Proof. intros header same. unfold done_header in header. rewrite recursor_plain_universe_arity. now apply header. Qed.

Definition mutual_done_symbols syms := forall name symbol,
 symbol_of syms name = IOk symbol ->
 match symbol with
 | SymC _ => nonrec_name name
 | SymI i | SymK i _ => nonrec_name name /\ done_authority_inductive i
 | SymR i r => name = xrec_name r /\ done_authority_inductive i /\ done_authority_recursor r
 | SymQ q => nonrec_name name /\ done_authority_quotient q
 end.
Definition mutual_done_groups groups := forall name members,
 mutual_group_for groups name = Some members -> Forall done_authority_inductive members.
Lemma done_authority_group_first groups name members first :
 mutual_done_groups groups -> mutual_group_for groups name = Some members ->
 nth_i members 0 = IOk first -> done_authority_inductive first.
Proof.
 intros scoped found selected. pose proof (scoped name members found) as all.
 apply nth_i_nth in selected. apply (proj1 (Forall_forall _ _) all first).
 now apply nth_error_In with (n:=0).
Qed.

Lemma done_authority_combined_recursors first members :
 done_authority_inductive first -> Forall done_authority_inductive members ->
 done_authority_inductive (mutual_with_recs first (flat_map xi_recs members)).
Proof.
 intros [own [constructors recursors]] ready. split; [exact own|]. split; [exact constructors|].
 intros r member. apply in_flat_map in member as [i [present member]].
 exact (proj2 (proj2 (proj1 (Forall_forall _ _) ready i present)) r member).
Qed.

Lemma mutual_done_ordinary_ensure syms st name mask :
 mutual_done_symbols syms -> mutual_done st ->
 owp_done (step_ensure syms st name mask) (okQ mutual_done).
Proof.
 intros names ready. unfold step_ensure.
 destruct KernameSet.mem;[now apply owp_mret|].
 destruct (symbol_of syms name) as [symbol|error|error] eqn:found;
 cbn [mlift mbind orec_bind];try exact I.
 pose proof (names name symbol found) as permitted.
 destruct symbol as [c|i|i j|i r|q];cbn in permitted;try(now apply mutual_done_ensure).
 all:destruct KernameSet.mem;
 [destruct KernameMap.mem;[now apply owp_mret|exact I]|].
 all:match goal with |- context[universe_context ?ns ?m] =>
 destruct (universe_context ns m) as [[env uc]|error|error] eqn:context
 end;cbn [mlift mbind orec_bind];try exact I.
 - eapply mutual_done_state_bind.
   + apply mutual_done_constant;[intros;exact I|exact ready].
   + intros final valid. apply owp_mret. apply done_mark_other;[exact permitted|exact valid].
 - eapply mutual_done_state_bind.
   + apply mutual_done_inductive;[exact ready|exact (proj2 permitted)].
   + intros final valid. apply owp_mret. apply done_mark_other;[exact (proj1 permitted)|exact valid].
 - apply owp_mbind. eapply owp_mono.
   2: { apply mutual_done_recursor;[|exact ready].
        destruct permitted as [-> [owned compatible]].
        destruct andb;[apply done_header_plain|];eapply done_header_context;eassumption. }
   intros [final|error|error] progress;cbn [okQ] in progress |- *;try exact I.
   destruct progress as [valid record]. apply owp_mret. apply done_mark_record;[exact valid|].
   destruct permitted as [-> ignored]. exact record.
 - eapply mutual_done_state_bind.
   + apply mutual_done_quotient;[exact (proj2 permitted)|exact ready].
   + intros final valid. apply owp_mret. apply done_mark_other;[exact (proj1 permitted)|exact valid].
Qed.
Lemma mutual_done_nested_ensure syms st name mask :
 mutual_done_symbols syms -> mutual_done st ->
 owp_done (step_nested_ensure syms st name mask) (okQ mutual_done).
Proof.
 intros names ready. unfold step_nested_ensure.
 destruct (symbol_of syms name) as [symbol|error|error] eqn:found;
 try(now apply mutual_done_ordinary_ensure).
 pose proof (names name symbol found) as permitted.
 destruct symbol;cbn in permitted;try(now apply mutual_done_ordinary_ensure).
 destruct ordinary_inductive_recursors;[now apply mutual_done_ordinary_ensure|].
 destruct KernameSet.mem;[now apply owp_mret|].
 destruct KernameSet.mem;[destruct KernameMap.mem;[now apply owp_mret|exact I]|].
 match goal with |- context[universe_context ?ns ?m] =>
 destruct (universe_context ns m) as [[env uc]|error|error] eqn:context
 end;cbn [mlift mbind orec_bind];try exact I.
 apply mutual_done_nested_recursors;[exact (proj1 (proj2 permitted))|exact ready|].
 eapply done_context_arity;exact context.
Qed.
Lemma mutual_done_grouped_ensure syms groups st name mask :
 mutual_done_symbols syms -> mutual_done_groups groups -> mutual_done st ->
 owp_done (mutual_ensure syms groups st name mask) (okQ mutual_done).
Proof.
 intros names grouped ready. unfold mutual_ensure.
 destruct (symbol_of syms name) as [sym|err|err] eqn:found;
 cbn [mlift mbind orec_bind]; try exact I.
 pose proof (names name sym found) as permitted. destruct sym; cbn in permitted; cbn beta iota zeta;
 try (now apply mutual_done_nested_ensure);
 match goal with |- context[mutual_group_for groups ?name] =>
   destruct (mutual_group_for groups name) as [members|] eqn:group_found
 end; try (now apply mutual_done_nested_ensure).
 all: destruct KernameSet.mem; [now apply owp_mret|].
 all: destruct (nth_i members 0) as [first|err|err] eqn:first_found;
 cbn [mlift mbind orec_bind]; try exact I.
 all: destruct KernameSet.mem;
 [destruct KernameMap.mem; [now apply owp_mret|exact I]|].
 all: match goal with |- context[universe_context ?us ?m] =>
 destruct (universe_context us m) as [[env uc]|err|err] eqn:context
 end; cbn [mlift mbind orec_bind]; try exact I.
 all: first [
 change (owp_done (build_mutual_recursors st env uc mask
   (mutual_with_recs first (flat_map xi_recs members))) (okQ mutual_done));
 apply mutual_done_native_recursors; [apply done_authority_combined_recursors;
   [eapply done_authority_group_first; eassumption|eapply grouped; exact group_found]|exact ready|eapply done_context_arity;exact context]|
 change (owp_done (mutual_build_inductive st env uc mask first members) (okQ mutual_done));
 apply mutual_done_block; [exact ready|eapply done_authority_group_first;eassumption|eapply grouped;exact group_found]].
Qed.

Lemma mutual_done_mutual_reference syms groups st env name us : mutual_done st ->
 owp_done (mutual_reference syms groups st env name us) (okQ (fun p => mutual_done (snd p))).
Proof.
 intro ready. unfold mutual_reference. done_pure.
 destruct a; cbn beta iota zeta; try (now apply mutual_done_translate_step);
 match goal with |- context[mutual_group_for ?gs ?key] =>
   destruct (mutual_group_for gs key)
 end; try (now apply mutual_done_translate_step).
 all: done_pure; done_pure; done_pure.
 all: match goal with |- context[if ?test then _ else _] => destruct test end; [exact I|].
 all: done_pure; apply mutual_done_bind_ensure; [exact ready|];
 intros st1 valid; now apply owp_mret.
Qed.

Lemma mutual_done_initial st name univs : mutual_done st ->
 owp_done (initial st name univs) (okQ mutual_done).
Proof.
 intro ready. unfold initial. destruct Nat.ltb; [exact I|now apply mutual_done_ensure].
Qed.

Lemma mutual_done_fold {A} (f : istate -> A -> M istate) xs m :
 (forall st x, mutual_done st -> owp_done (f st x) (okQ mutual_done)) ->
 owp_done m (okQ mutual_done) ->
 owp_done (fold_left (fun action x => mbind action (fun st => f st x)) xs m) (okQ mutual_done).
Proof.
 intros actions ready. induction xs as [|x xs IH] in m,ready |- *; cbn [fold_left]; auto.
 apply IH. eapply mutual_done_state_bind; eauto.
Qed.

Lemma mutual_done_import_step st source_declarations : mutual_done st ->
 owp_done (step_import st source_declarations) (okQ mutual_done).
Proof.
 intro ready. induction source_declarations as [|d source_declarations IH] in st,ready |- *; cbn [step_import];
 [now apply owp_mret|].
 destruct d; eapply mutual_done_state_bind;
 [now apply mutual_done_initial|intros st1 valid; now apply IH|
  now apply mutual_done_initial|intros st1 valid|
  now apply mutual_done_initial|intros st1 valid; now apply IH].
 eapply mutual_done_state_bind.
 - apply mutual_done_fold.
   + intros st2 r valid2. now apply mutual_done_initial.
   + now apply owp_mret.
 - intros st2 valid2. now apply IH.
Qed.


Lemma done_complete_graph a (operation : orec call cret (cret a)) (Q : cret a -> Prop) :
 owp_done operation Q ->
 owp_done operation (fun result => orec_graph current_step operation result /\ Q result).
Proof.
 intro correct. eapply owp_mono.
 2: { apply done_refine;[exact correct|apply mutual_request_reconstruct]. }
 intros result [valid executed]. now split.
Qed.
Theorem mutual_done_step_wp :
 mutual_done_symbols current_symbols -> mutual_done_groups current_groups ->
 forall c, mutual_done_pre c -> owp_done (current_step c) (mutual_done_post c).
Proof.
 intros names grouped c ready.
 unfold mutual_done_post. apply (done_complete_graph c (current_step c)).
 destruct c; cbn [current_step mutual_step step_nested step mutual_done_pre] in ready |- *.
 - eapply owp_mono;[intros _ _;exact I|]. apply owp_whnf_any. exact mutual_done_pure.
 - eapply owp_mono;[intros _ _;exact I|]. apply owp_infer_any. exact mutual_done_pure.
 - eapply owp_mono;[intros _ _;exact I|]. apply owp_annotate_any. exact mutual_done_pure.
 - eapply owp_mono;[intros _ _;exact I|]. apply owp_project_any. exact mutual_done_pure.
 - destruct e;try(now apply mutual_done_translate_step).
   now apply mutual_done_mutual_reference.
 - now apply mutual_done_grouped_ensure.
 - now apply mutual_done_import_step.
Qed.
Theorem mutual_done_funind :
 mutual_done_symbols current_symbols -> mutual_done_groups current_groups ->
 funind current_step mutual_done_pre mutual_done_post.
Proof. intros names grouped c ready. apply owp_ind_step. now apply mutual_done_step_wp. Qed.
Theorem mutual_done_graph c result :
 mutual_done_symbols current_symbols -> mutual_done_groups current_groups ->
 graph current_step c result -> mutual_done_pre c -> mutual_done_post c result.
Proof.
 intros names grouped executed ready.
 exact (funind_graph _ _ _ _ _ (mutual_done_funind names grouped) ready executed).
Qed.
(** Finite operational prefixes, including unfinished recursive requests.
    A continuation can only be reached after an actual response graph. *)
Inductive mutual_call_prefix (target : call) : forall A, orec call cret A -> Prop :=
 | DonePrefixCall : forall A (continuation : cret target -> orec call cret A),
     mutual_call_prefix target A (o_rec target continuation)
 | DonePrefixGuard : forall A (guard : hProp) (continuation : guard -> orec call cret A) (evidence : guard),
     mutual_call_prefix target A (continuation evidence) ->
     mutual_call_prefix target A (o_grd guard continuation)
 | DonePrefixNext : forall A (request : call) (continuation : cret request -> orec call cret A) (response : cret request),
     graph current_step request response ->
     mutual_call_prefix target A (continuation response) ->
     mutual_call_prefix target A (o_rec request continuation)
 | DonePrefixDescend : forall A (request : call) (continuation : cret request -> orec call cret A),
     mutual_call_prefix target (cret request) (current_step request) ->
     mutual_call_prefix target A (o_rec request continuation).

Theorem mutual_done_prefix_valid :
 mutual_done_symbols current_symbols -> mutual_done_groups current_groups ->
 forall target A (operation : orec call cret A),
 mutual_call_prefix target A operation ->
 owp_done operation (fun _ => True) -> mutual_done_pre target.
Proof.
 intros names grouped target A operation reached. induction reached;intro ready;cbn [owp] in ready.
 - exact (proj1 ready).
 - apply IHreached. exact (ready evidence).
 - apply IHreached. apply (proj2 ready response).
   eapply mutual_done_graph;[exact names|exact grouped|exact H|exact (proj1 ready)].
 - apply IHreached. eapply owp_mono;[intros;exact I|].
   eapply mutual_done_step_wp;[exact names|exact grouped|exact (proj1 ready)].
Qed.
Lemma mutual_done_seed : mutual_done st_init.
Proof. intro marked. discriminate marked. Qed.
Theorem mutual_done_import final :
 mutual_done_symbols current_symbols -> mutual_done_groups current_groups ->
 graph current_step (CImport st_init ds) (IOk final) -> mutual_done final.
Proof.
 intros names grouped executed.
 exact (proj2 (mutual_done_graph _ _ names grouped executed mutual_done_seed)).
Qed.
End Cache.

Section SourceAuthority.
Variable ds : list xdecl.
Hypothesis unique : NoDup (map name_key (LeanNorm.all_names ds)).
Variables (watch_owner : xind) (watch_rec : xrec) (mask : N).
Hypothesis observed : rec_in ds watch_owner watch_rec.
Local Abbreviation watch_name := (xrec_name watch_rec).
Local Abbreviation watch_arity := (List.length (xrec_univs watch_rec)).
Lemma done_source_nonrec d : In d ds -> nonrec_name watch_name mask (LeanNorm.xdecl_name d).
Proof.
 intros member instance same. apply kn_inj in same as [same masks].
 apply (rec_not_decl ds unique watch_owner watch_rec d observed member).
 now rewrite same.
Qed.
Lemma done_source_constructor i c : In (XDInd i) ds -> In c (xi_ctors i) ->
 done_authority_constructor watch_name mask c.
Proof.
 intros owner member instance same. apply kn_inj in same as [same masks].
 apply (rec_not_ctor ds unique watch_owner watch_rec i c observed owner member).
 now rewrite same.
Qed.
Lemma done_source_recursor i r : In (XDInd i) ds -> In r (xi_recs i) ->
 done_authority_recursor watch_name mask watch_arity r.
Proof.
 intros owner member instance same. apply kn_inj in same as [same masks].
 assert (identical : r = watch_rec).
 { symmetry. exact (proj2 (rec_same ds unique watch_owner watch_rec i r observed
      (conj owner member) (eq_sym (f_equal name_key same)))). }
 now subst r.
Qed.
Lemma done_source_inductive i : In (XDInd i) ds ->
 done_authority_inductive watch_name mask watch_arity i.
Proof.
 intro member. split;[exact (done_source_nonrec (XDInd i) member)|].
 split;[intros;now apply done_source_constructor with i|intros;now apply done_source_recursor with i].
Qed.
Lemma done_source_symbols :
 mutual_done_symbols watch_name mask watch_arity (symbol_table ds).
Proof.
 intros name sym found. unfold symbol_of in found.
 destruct (KernameMap.find (name_key name) (symbol_table ds)) as [actual|] eqn:lookup;
 [|discriminate]. injection found as same. subst sym.
 pose proof (symbol_table_find ds _ _ lookup) as owner.
 destruct actual as [c|i|i j|i r|q];cbn in owner |- *.
 - destruct owner as [member same]. apply name_key_inj in same. subst name.
   exact (done_source_nonrec (XDConst c) member).
 - destruct owner as [member same]. apply name_key_inj in same. subst name.
   split;[exact (done_source_nonrec (XDInd i) member)|now apply done_source_inductive].
 - destruct owner as [member [c [selected same]]]. apply name_key_inj in same. subst name.
   split;[eapply done_source_constructor;[exact member|eapply nth_error_In;exact selected]|now apply done_source_inductive].
 - destruct owner as [member [included same]]. apply name_key_inj in same. subst name.
   split;[reflexivity|]. split;[now apply done_source_inductive|eapply done_source_recursor;eassumption].
 - destruct owner as [member same]. apply name_key_inj in same. subst name.
   split;exact (done_source_nonrec (XDQuot q) member).
Qed.
End SourceAuthority.

Lemma done_resolved_groups lines resolved groups watch_owner watch_rec mask :
 mutual_resolve_lines rs_init [] lines = IOk (resolved,groups) ->
 NoDup (map name_key (LeanNorm.all_names (List.rev (rs_decls resolved)))) ->
 rec_in (List.rev (rs_decls resolved)) watch_owner watch_rec ->
 mutual_done_groups (xrec_name watch_rec) mask (List.length (xrec_univs watch_rec)) groups.
Proof.
 intros resolution unique observed name members selected.
 apply List.find_some in selected as [present found]. apply Forall_forall.
 intros i member. eapply done_source_inductive;[exact unique|exact observed|].
 apply <- in_rev. rewrite List.rev_involutive.
 eapply mutual_resolved_group_member;eassumption.
Qed.

Theorem mutual_resolved_done_cache lines resolved groups final :
 mutual_resolve_lines rs_init [] lines = IOk (resolved,groups) ->
 NoDup (map name_key (LeanNorm.all_names (List.rev (rs_decls resolved)))) ->
 graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
   (CImport st_init (List.rev (rs_decls resolved))) (IOk final) ->
 forall owner r mask, rec_in (List.rev (rs_decls resolved)) owner r ->
 KernameSet.mem (kn (xrec_name r) mask) (st_done final) = true ->
 done_recorded (xrec_name r) mask (List.length (xrec_univs r)) final.
Proof.
 intros resolution unique executed owner r mask observed marked.
 pose proof (mutual_done_import (List.rev (rs_decls resolved)) groups
   (xrec_name r) mask (List.length (xrec_univs r)) final
   (done_source_symbols _ unique owner r mask observed)
   (done_resolved_groups _ _ _ _ _ _ resolution unique observed) executed) as valid.
 exact (valid marked).
Qed.

Lemma done_source_arity_bounded (ns : list lean_name) mask :
 N.shiftr mask (N.of_nat (List.length ns)) = 0%N ->
 done_source_arity (List.length ns) mask = List.length ns.
Proof. intro bounded. unfold done_source_arity. rewrite <- length_unmasked. now apply arity_mask. Qed.

Theorem mutual_reachable_done_cache lines resolved groups target :
 mutual_resolve_lines rs_init [] lines = IOk (resolved,groups) ->
 NoDup (map name_key (LeanNorm.all_names (List.rev (rs_decls resolved)))) ->
 mutual_call_prefix (List.rev (rs_decls resolved)) groups target _
   (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups
     (CImport st_init (List.rev (rs_decls resolved)))) ->
 forall before name instance,
 target = CEnsure before name instance ->
 forall owner r mask, rec_in (List.rev (rs_decls resolved)) owner r ->
 N.shiftr mask (N.of_nat (List.length (xrec_univs r))) = 0%N ->
 KernameSet.mem (kn (xrec_name r) mask) (st_done before) = true ->
 exists record, In record (st_decls before) /\ mutual_recursor_record_metadata mask r record.
Proof.
 intros resolution unique reached before name instance -> owner r mask observed bounded marked.
 pose proof (mutual_done_prefix_valid (List.rev (rs_decls resolved)) groups
  (xrec_name r) mask (List.length (xrec_univs r))
  (done_source_symbols _ unique owner r mask observed)
  (done_resolved_groups _ _ _ _ _ _ resolution unique observed)
  _ _ _ reached) as prefix.
 assert (safe : mutual_done_pre (xrec_name r) mask (List.length (xrec_univs r)) (CEnsure before name instance)).
 { apply prefix. eapply owp_mono;[intros;exact I|].
   eapply mutual_done_step_wp.
   - exact (done_source_symbols _ unique owner r mask observed).
   - exact (done_resolved_groups _ _ _ owner r mask resolution unique observed).
   - apply mutual_done_seed. }
 destruct (safe marked) as [record [present [key [c [body [decl [value arity]]]]]]].
 exists record. split;[exact present|]. split;[exact key|].
 exists c,body. split;[exact decl|]. split;[exact value|].
 now rewrite (done_source_arity_bounded _ _ bounded) in arity.
Qed.

Corollary mutual_resolved_done_records lines resolved groups final :
 mutual_resolve_lines rs_init [] lines = IOk (resolved,groups) ->
 NoDup (map name_key (LeanNorm.all_names (List.rev (rs_decls resolved)))) ->
 graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
   (CImport st_init (List.rev (rs_decls resolved))) (IOk final) ->
 forall owner r mask, rec_in (List.rev (rs_decls resolved)) owner r ->
 N.shiftr mask (N.of_nat (List.length (xrec_univs r))) = 0%N ->
 KernameSet.mem (kn (xrec_name r) mask) (st_done final) = true ->
 exists record, In record (st_decls final) /\ mutual_recursor_record_metadata mask r record.
Proof.
 intros resolution unique executed owner r mask observed bounded marked.
 destruct (mutual_resolved_done_cache _ _ _ _ resolution unique executed owner r mask observed marked)
  as [record [present [key [c [body [decl [value arity]]]]]]].
 exists record. split;[exact present|]. split;[exact key|].
 exists c,body. split;[exact decl|]. split;[exact value|].
 now rewrite (done_source_arity_bounded _ _ bounded) in arity.
Qed.
