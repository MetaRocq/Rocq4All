(* Distributed under the terms of the MIT license. *)
(** Completed translator calls leak no busy flags. This is a state-effect
    property, independent of cache validity and source-readback correspondence. *)
From Stdlib Require Import List NArith Bool Lia.
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import LeanAst LeanQuotient LeanTranslate LeanTranslateRun
 LeanMutualTranslate LeanBack LeanBackInj LeanMutualTranslateRun LeanMutualResolve
 LeanMutualRecursorCompletion LeanMutualImportRequests LeanMutualStateGrowth
 LeanMutualRecursorEnsure LeanMutualRecursorMetadata.
Import ListNotations.
Local Open Scope bs_scope.
Local Open Scope ires_scope.
Definition mutual_busy bound st := forall key,
 KernameSet.mem key (st_busy st) = true -> KernameSet.mem key bound = true.
Lemma mutual_busy_refl st : mutual_busy (st_busy st) st.
Proof. intros key found. exact found. Qed.
Lemma mutual_busy_trans bound before after :
 mutual_busy bound before -> mutual_busy (st_busy before) after -> mutual_busy bound after.
Proof. intros first second key found. apply first,second,found. Qed.

Definition mutual_busy_allow keys bits := fold_left (fun b k => KernameSet.add k b) keys bits.
Lemma mutual_busy_allowed bound st keys : mutual_busy bound st ->
 mutual_busy (mutual_busy_allow keys bound)
  (set_busy st (mutual_busy_allow keys (st_busy st))).
Proof.
 intros ready key found. unfold mutual_busy_allow in *.
 apply mutual_done_fold in found. apply mutual_done_fold.
 destruct found as [present|present]; [now left|right;now apply ready].
Qed.
Lemma mutual_busy_removed keys bits key :
 KernameSet.mem key (fold_left (fun b k => KernameSet.remove k b) keys bits) = true ->
 KernameSet.mem key bits = true /\ ~ In key keys.
Proof.
 induction keys as [|head keys IH] in bits |- *; cbn [fold_left In].
 - tauto.
 - intro found. destruct (IH _ found) as [previous excluded].
   apply KernameSet.mem_spec in previous. apply KernameSet.remove_spec in previous.
   split; [apply KernameSet.mem_spec;tauto|]. intuition congruence.
Qed.
Lemma mutual_busy_cleared bound st keys : mutual_busy (mutual_busy_allow keys bound) st ->
 mutual_busy bound (set_busy st (fold_left (fun b k => KernameSet.remove k b) keys (st_busy st))).
Proof.
 intros ready key found. destruct (mutual_busy_removed _ _ _ found) as [previous excluded].
 specialize (ready key previous). unfold mutual_busy_allow in ready.
 apply mutual_done_fold in ready. tauto.
Qed.
Local Definition allowed (_ : kername) (_ : Env.global_decl) : Prop := True.
Definition busy_authority_constructor c := forall mask cb, allowed (ctor_params_name (xk_name c) mask) (Env.ConstantDecl cb).
Definition busy_authority_recursor r := forall mask cb, allowed (kn_rec (xrec_name r) mask) (Env.ConstantDecl cb).
Definition busy_authority_inductive i :=
 (forall mask mb, allowed (kn (xi_name i) mask) (Env.InductiveDecl mb)) /\
 (forall c, In c (xi_ctors i) -> busy_authority_constructor c) /\
 (forall r, In r (xi_recs i) -> busy_authority_recursor r).
Definition busy_authority_quotient q := forall mask cb,
 allowed (kn (xq_name q) mask) (Env.ConstantDecl cb) /\ allowed (quot_cert_of (kn (xq_name q) mask)) (Env.ConstantDecl cb).


Lemma mutual_busy_add bound st key decl : mutual_busy bound st -> allowed key decl ->
 mutual_busy bound (add_global st key decl).
Proof. intros valid _. exact valid. Qed.
Lemma mutual_busy_push bound st key decl : mutual_busy bound st -> allowed key decl ->
 mutual_busy bound (push st key decl).
Proof. intros valid _. exact valid. Qed.
Lemma mutual_busy_add_constant bound st key cb : mutual_busy bound st -> allowed key (Env.ConstantDecl cb) ->
 mutual_busy bound (add_global st key (Env.ConstantDecl cb)).
Proof. apply mutual_busy_add. Qed.
Lemma mutual_busy_push_constant bound st key cb : mutual_busy bound st -> allowed key (Env.ConstantDecl cb) ->
 mutual_busy bound (push st key (Env.ConstantDecl cb)).
Proof. apply mutual_busy_push. Qed.
Lemma mutual_busy_add_inductive bound st name mask mb : mutual_busy bound st -> allowed (kn name mask) (Env.InductiveDecl mb) ->
 mutual_busy bound (add_global st (kn name mask) (Env.InductiveDecl mb)).
Proof. apply mutual_busy_add. Qed.
Lemma mutual_busy_push_inductive bound st name mask mb : mutual_busy bound st -> allowed (kn name mask) (Env.InductiveDecl mb) ->
 mutual_busy bound (push st (kn name mask) (Env.InductiveDecl mb)).
Proof. apply mutual_busy_push. Qed.
Lemma mutual_busy_done bound st done : mutual_busy bound st -> mutual_busy bound (set_done st done).
Proof. exact (fun h => h). Qed.

Lemma busy_authority_combine_left {A B} xs ys (x:A) (y:B) : In (x,y) (combine xs ys) -> In x xs.
Proof. induction xs in ys |- *; destruct ys; cbn; [tauto|tauto|tauto|].
 intros [same|member]; [inversion same;now left|right;now apply IHxs in member]. Qed.
Lemma busy_authority_combine_right {A B} xs ys (x:A) (y:B) : In (x,y) (combine xs ys) -> In y ys.
Proof. induction xs in ys |- *; destruct ys; cbn; [tauto|tauto|tauto|].
 intros [same|member]; [inversion same;now left|right;now apply IHxs in member]. Qed.
Lemma busy_authority_filter_order {A} (predicate : A -> bool) xs x :
 In x (filter predicate xs ++ filter (fun y => negb (predicate y)) xs)%list -> In x xs.
Proof. intro member. apply in_app_or in member. destruct member;apply filter_In in H;tauto. Qed.
Lemma busy_authority_recursive_key i mask rs (bodies : list (def term)) key (d : def term) cb :
 busy_authority_inductive i -> incl rs (xi_recs i) ->
 In (key,d) (combine (map (fun r => kn_rec (xrec_name r) mask) rs) bodies) -> allowed key (Env.ConstantDecl cb).
Proof.
 intros permitted included member. apply busy_authority_combine_left in member.
 apply in_map_iff in member as [r [<- present]].
 exact (proj2 (proj2 permitted) r (included r present) mask cb).
Qed.
Definition mutual_busy_pre (_ : call) : Prop := True.
Definition mutual_busy_post (c : call) : cret c -> Prop :=
 match c as c return cret c -> Prop with
 | CTranslate st _ _ => okQ (fun p => mutual_busy (st_busy st) (snd p))
 | CEnsure st _ _ | CImport st _ => okQ (mutual_busy (st_busy st))
 | _ => fun _ => True
 end.
Local Abbreviation owp_busy := (@owp mutual_busy_pre mutual_busy_post).

Lemma mutual_busy_pure c : pure_call c -> mutual_busy_pre c.
Proof. now destruct c. Qed.

Lemma mutual_busy_pure_any {A} (o : M A) :
 (forall pre post, (forall c, pure_call c -> pre c) ->
   @owp pre post _ o (okQ (fun _ => True))) ->
 owp_busy o (okQ (fun _ => True)).
Proof. intro pure. apply pure. exact mutual_busy_pure. Qed.

Lemma mutual_busy_translate (bound : KernameSet.t) {A} st env e (k : term * istate -> M A) P :
 (mutual_busy bound) st ->
 (forall t st', (mutual_busy bound) st' -> owp_busy (k (t,st')) (okQ P)) ->
 owp_busy (mbind (translate st env e) k) (okQ P).
Proof.
 intros valid next. apply owp_mbind. cbn [translate owp mutual_busy_pre].
 split; [exact I|]. intros [[t st']|err|err] h;
 cbn [mutual_busy_post okQ] in h |- *; try exact I.
 apply next. eapply mutual_busy_trans; eassumption.
Qed.

Lemma mutual_busy_annotated (bound : KernameSet.t) {A} st env e (k : term * istate -> M A) P :
 (mutual_busy bound) st ->
 (forall t st', (mutual_busy bound) st' -> owp_busy (k (t,st')) (okQ P)) ->
 owp_busy (mbind (translate_annotated st env e) k) (okQ P).
Proof.
 intros valid next. unfold translate_annotated.
 apply owp_mbind. eapply owp_mono with (Q := okQ (fun p : term * istate => (mutual_busy bound) (snd p))).
 2: { apply (mutual_busy_translate bound); [exact valid|]. intros t st' ready.
      apply owp_mbind. eapply owp_mono.
      2: { unfold annotate. cbn [owp mutual_busy_pre].
           split; [exact I|]. intros v _. exact I. }
      intros [t'|err|err] h; cbn [okQ]; try exact I.
      apply owp_mret. exact ready. }
 intros [[t st']|err|err] h; cbn [okQ] in h |- *; auto.
Qed.

Lemma mutual_busy_smap (bound : KernameSet.t) {A B} (f : istate -> A -> M (B * istate)) st xs :
 (mutual_busy bound) st ->
 (forall st' x, (mutual_busy bound) st' -> In x xs ->
    owp_busy (f st' x) (okQ (fun p => (mutual_busy bound) (snd p)))) ->
 owp_busy (smap f st xs) (okQ (fun p => (mutual_busy bound) (snd p))).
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

Lemma mutual_busy_any_then {A B} (o : M A) (k : A -> M B) P :
 owp_busy o (fun _ => True) -> (forall a, owp_busy (k a) (okQ P)) ->
 owp_busy (mbind o k) (okQ P).
Proof.
 intros first next. apply owp_mbind. eapply owp_mono; [|exact first].
 intros [v|err|err] _; cbn [okQ]; auto.
Qed.

Lemma mutual_busy_sort g ctx ty : owp_busy (sort_of g ctx ty) (fun _ => True).
Proof. owp_triv. Qed.

Lemma mutual_busy_annotation g ctx ty : owp_busy (annotate g ctx ty) (fun _ => True).
Proof. owp_triv. Qed.

Lemma mutual_busy_lift {A} (r : ires A) : owp_busy (mlift r) (fun _ => True).
Proof. destruct r; exact I. Qed.

Lemma mutual_busy_ensure (bound : KernameSet.t) st name mask : (mutual_busy bound) st ->
 owp_busy (ensure st name mask) (okQ (mutual_busy bound)).
Proof.
 intro valid. cbn [ensure owp mutual_busy_pre]. split; [exact I|].
 intros [state|error|error] done; cbn [mutual_busy_post okQ] in *; try exact I.
 eapply mutual_busy_trans; eassumption.
Qed.

Ltac busy_pure :=
 eapply mutual_busy_any_then;
 [first [apply mutual_busy_lift|apply mutual_busy_sort|apply mutual_busy_annotation]|];
 intros.

Lemma mutual_busy_constant (bound : KernameSet.t) st env uctx mask name c : (forall cb, allowed (kn name mask) (Env.ConstantDecl cb)) -> (mutual_busy bound) st ->
 owp_busy (build_constant st env uctx mask name c) (okQ (mutual_busy bound)).
Proof.
 intros permitted valid. unfold build_constant.
 apply (mutual_busy_annotated bound); [exact valid|]. intros ty st1 ready.
 eapply mutual_busy_any_then.
 - destruct (xc_theorem c); owp_triv.
 - intros _. apply owp_mbind.
   eapply owp_mono with (Q := okQ (fun p : option term * istate => (mutual_busy bound) (snd p))).
   2: { destruct (xc_body c) as [e|].
        - apply (mutual_busy_annotated bound); [exact ready|]. intros b st2 ready2.
          now apply owp_mret.
        - now apply owp_mret. }
   intros [[b st2]|err|err] ready2; cbn [okQ] in ready2 |- *; try exact I.
   busy_pure. apply owp_mret. apply mutual_busy_push_constant; [assumption|exact I].
Qed.

Lemma mutual_busy_ctor (bound : KernameSet.t) env uctx mask key nparams params st c :
 busy_authority_constructor c -> (mutual_busy bound) st ->
 owp_busy (build_ctor env uctx mask key nparams params st c)
     (okQ (fun p => (mutual_busy bound) (snd p))).
Proof.
 intros permitted valid. unfold build_ctor.
 apply (mutual_busy_annotated bound); [exact valid|]. intros ty st1 ready.
 destruct negb; [exact I|]. apply owp_mbind.
 eapply owp_mono with (Q := okQ (mutual_busy bound)).
 2: { destruct existsb; [|now apply owp_mret].
      busy_pure. busy_pure. busy_pure. busy_pure.
      apply owp_mret. apply mutual_busy_push_constant; [assumption|exact I]. }
 intros [st2|err|err] ready2; cbn [okQ] in ready2 |- *; try exact I.
 eapply mutual_busy_any_then; [apply mutual_busy_lift|]. intros renamed.
 destruct (products renamed) as [decls result].
 eapply mutual_busy_any_then; [apply mutual_busy_lift|]. intros fields.
 destruct negb; [exact I|]. destruct (deapp result) as [head args].
 eapply mutual_busy_any_then.
 - destruct head; try exact I. destruct eq_inductive; exact I.
 - intros _. busy_pure. now apply owp_mret.
Qed.

Lemma mutual_busy_indexed_ctor (bound : KernameSet.t) env uctx mask owner member nparams params st c :
 busy_authority_constructor c -> (mutual_busy bound) st ->
 owp_busy (mutual_build_ctor env uctx mask owner member nparams params st c)
     (okQ (fun p => (mutual_busy bound) (snd p))).
Proof.
 intros permitted valid. unfold mutual_build_ctor.
 apply (mutual_busy_annotated bound); [exact valid|]. intros ty st1 ready.
 destruct negb; [exact I|]. apply owp_mbind.
 eapply owp_mono with (Q := okQ (mutual_busy bound)).
 2: { destruct existsb; [|now apply owp_mret].
      busy_pure. busy_pure. busy_pure. busy_pure.
      apply owp_mret. apply mutual_busy_push_constant; [assumption|exact I]. }
 intros [st2|err|err] ready2; cbn [okQ] in ready2 |- *; try exact I.
 eapply mutual_busy_any_then; [apply mutual_busy_lift|]. intros renamed.
 destruct (products renamed) as [decls result].
 eapply mutual_busy_any_then; [apply mutual_busy_lift|]. intros fields.
 destruct negb; [exact I|]. destruct (deapp result) as [head args].
 eapply mutual_busy_any_then.
 - destruct head; try exact I. destruct eq_inductive; exact I.
 - intros _. busy_pure. now apply owp_mret.
Qed.

Lemma mutual_busy_smap2 (bound : KernameSet.t) {A B C} (f : istate -> A -> B -> M (C * istate)) st xs ys :
 (mutual_busy bound) st ->
 (forall st' x y, (mutual_busy bound) st' -> In x xs ->
    owp_busy (f st' x y) (okQ (fun p => (mutual_busy bound) (snd p)))) ->
 owp_busy (smap2 f st xs ys) (okQ (fun p => (mutual_busy bound) (snd p))).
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

Lemma mutual_busy_bind_smap (bound : KernameSet.t) {A B C} (f : istate -> A -> M (B * istate)) st xs
 (k : list B * istate -> M C) P :
 (mutual_busy bound) st ->
 (forall st' x, (mutual_busy bound) st' -> In x xs ->
    owp_busy (f st' x) (okQ (fun p => (mutual_busy bound) (snd p)))) ->
 (forall vs st', (mutual_busy bound) st' -> owp_busy (k (vs,st')) (okQ P)) ->
 owp_busy (mbind (smap f st xs) k) (okQ P).
Proof.
 intros valid actions next. apply owp_mbind. eapply owp_mono.
 2: { apply (mutual_busy_smap bound); eassumption. }
 intros [[vs st']|err|err] ready; cbn [okQ] in ready |- *; eauto.
Qed.

Lemma mutual_busy_bind_smap2 (bound : KernameSet.t) {A B C D} (f : istate -> A -> B -> M (C * istate)) st xs ys
 (k : list C * istate -> M D) P :
 (mutual_busy bound) st ->
 (forall st' x y, (mutual_busy bound) st' -> In x xs ->
    owp_busy (f st' x y) (okQ (fun p => (mutual_busy bound) (snd p)))) ->
 (forall vs st', (mutual_busy bound) st' -> owp_busy (k (vs,st')) (okQ P)) ->
 owp_busy (mbind (smap2 f st xs ys) k) (okQ P).
Proof.
 intros valid actions next. apply owp_mbind. eapply owp_mono.
 2: { apply (mutual_busy_smap2 bound); eassumption. }
 intros [[vs st']|err|err] ready; cbn [okQ] in ready |- *; eauto.
Qed.

Lemma mutual_busy_arities (bound : KernameSet.t) st env first members : (mutual_busy bound) st ->
 owp_busy (mutual_build_arities st env first members)
  (okQ (fun p => (mutual_busy bound) (snd p))).
Proof.
 intro valid. unfold mutual_build_arities.
 apply (mutual_busy_annotated bound); [exact valid|]. intros ty st1 ready.
 apply (mutual_busy_bind_smap bound); [exact ready| |].
 - intros st2 i ready2 member. cbn beta.
   destruct negb; [exact I|].
   apply (mutual_busy_annotated bound); [exact ready2|]. intros ty' st3 ready3.
   destruct (products ty') as [decls result]. destruct negb; [exact I|].
   busy_pure. busy_pure.
   destruct result; cbn [mret mreject owp okQ]; try exact I. exact ready3.
 - intros bodies st2 ready2. now apply owp_mret.
Qed.

Lemma mutual_busy_block (bound : KernameSet.t) st env uctx mask first members :
 (mutual_busy bound) st -> busy_authority_inductive first -> Forall busy_authority_inductive members ->
 owp_busy (mutual_build_inductive st env uctx mask first members) (okQ (mutual_busy bound)).
Proof.
 intros valid named members_allowed. set (keys := map (fun i => kn (xi_name i) mask) members). unfold mutual_build_inductive. fold keys.
 apply owp_mbind.
 eapply owp_mono with (Q := okQ (fun p : (list Env.one_inductive_body * Env.context) * istate => (mutual_busy (mutual_busy_allow keys bound)) (snd p))).
 2: { apply (mutual_busy_arities (mutual_busy_allow keys bound)). now apply mutual_busy_allowed. }
 intros [[[bodies params] st1]|err|err] ready; cbn [okQ] in ready |- *; try exact I.
 apply (mutual_busy_bind_smap2 (mutual_busy_allow keys bound)).
 - apply mutual_busy_add_inductive; [assumption|apply (proj1 named)].
 - intros st2 [j i] body ready2 member_in. cbn beta.
   pose proof (busy_authority_combine_right _ _ _ _ member_in) as member_source.
   pose proof (proj1 (Forall_forall _ _) members_allowed i member_source) as permit_i.
   apply (mutual_busy_bind_smap (mutual_busy_allow keys bound)); [exact ready2| |].
   + intros st3 c ready3 member. apply (mutual_busy_indexed_ctor (mutual_busy_allow keys bound)); [apply (proj1 (proj2 permit_i));exact member|exact ready3].
   + intros ctors st3 ready3. now apply owp_mret.
 - intros finished st2 ready2. destruct negb; [exact I|]. apply owp_mret.
   apply (mutual_busy_done bound). apply (mutual_busy_cleared bound _ keys).
   apply mutual_busy_push_inductive; [assumption|apply (proj1 named)].
Qed.

Lemma mutual_busy_bind_ensure (bound : KernameSet.t) {A} st name mask (k : istate -> M A) P :
 (mutual_busy bound) st ->
 (forall st', (mutual_busy bound) st' -> owp_busy (k st') (okQ P)) ->
 owp_busy (mbind (ensure st name mask) k) (okQ P).
Proof.
 intros ready next. apply owp_mbind. eapply owp_mono.
 2: { now apply (mutual_busy_ensure bound). }
 intros [st'|err|err] valid; cbn [okQ] in valid |- *; auto.
Qed.

Lemma mutual_busy_reference (bound : KernameSet.t) syms st name us : (mutual_busy bound) st ->
 owp_busy (reference syms st name us) (okQ (fun p => (mutual_busy bound) (snd p))).
Proof.
 intro ready. unfold reference. busy_pure.
 destruct Nat.ltb; [exact I|]. destruct negb; [exact I|]. busy_pure.
 apply (mutual_busy_bind_ensure bound); [exact ready|]. intros st' valid.
 now apply owp_mret.
Qed.

Lemma mutual_busy_bind_reference (bound : KernameSet.t) {A} syms st name us (k : term * istate -> M A) P :
 (mutual_busy bound) st ->
 (forall t st', (mutual_busy bound) st' -> owp_busy (k (t,st')) (okQ P)) ->
 owp_busy (mbind (reference syms st name us) k) (okQ P).
Proof.
 intros ready next. apply owp_mbind. eapply owp_mono.
 2: { now apply (mutual_busy_reference bound). }
 intros [[t st']|err|err] valid; cbn [okQ] in valid |- *; auto.
Qed.

Lemma mutual_busy_translate_step (bound : KernameSet.t) syms st env e : (mutual_busy bound) st ->
 owp_busy (step_translate syms st env e) (okQ (fun p => (mutual_busy bound) (snd p))).
Proof.
 intro valid. destruct e; cbn [step_translate].
 - now apply owp_mret.
 - busy_pure. now apply owp_mret.
 - busy_pure. now apply (mutual_busy_reference bound).
 - apply (mutual_busy_translate bound); [exact valid|]. intros t st1 ready.
   apply (mutual_busy_translate bound); [exact ready|]. intros u st2 ready2. now apply owp_mret.
 - apply (mutual_busy_translate bound); [exact valid|]. intros t st1 ready.
   apply (mutual_busy_translate bound); [exact ready|]. intros u st2 ready2. now apply owp_mret.
 - apply (mutual_busy_translate bound); [exact valid|]. intros t st1 ready.
   apply (mutual_busy_translate bound); [exact ready|]. intros u st2 ready2. now apply owp_mret.
 - apply (mutual_busy_translate bound); [exact valid|]. intros t st1 ready.
   apply (mutual_busy_translate bound); [exact ready|]. intros u st2 ready2.
   apply (mutual_busy_translate bound); [exact ready2|]. intros b st3 ready3. now apply owp_mret.
 - apply (mutual_busy_translate bound); [exact valid|]. intros t st1 ready. now apply owp_mret.
 - destruct (parse_decimal s) as [n|]; [|exact I]. destruct N.ltb; [exact I|].
   apply (mutual_busy_bind_reference bound); [exact valid|]. intros z st1 ready.
   apply (mutual_busy_bind_reference bound); [exact ready|]. intros succ st2 ready2. now apply owp_mret.
 - exact I.
Qed.

Lemma mutual_busy_done_fold (bound : KernameSet.t) {A} (update : istate -> A -> KernameSet.t) xs st :
 (mutual_busy bound) st ->
 (mutual_busy bound) (fold_left (fun state x => set_done state (update state x)) xs st).
Proof. intro ready. induction xs in st,ready |- *; cbn; auto. Qed.

Lemma mutual_busy_inductive (bound : KernameSet.t) st env uctx mask i :
 (mutual_busy bound) st -> busy_authority_inductive i ->
 owp_busy (build_inductive st env uctx mask i) (okQ (mutual_busy bound)).
Proof.
 intros ready named. unfold build_inductive.
 apply (mutual_busy_annotated bound); [exact ready|]. intros ty st1 valid.
 destruct (products ty) as [decls result]. destruct negb; [exact I|].
 eapply mutual_busy_any_then; [destruct result; exact I|]. intros s.
 busy_pure. busy_pure.
 apply (mutual_busy_bind_smap bound).
 - apply mutual_busy_add_inductive; [assumption|apply (proj1 named)].
 - intros st2 c valid2 member. apply (mutual_busy_ctor bound); [apply (proj1 (proj2 named));exact member|exact valid2].
 - intros ctors st2 valid2. apply owp_mret. apply (mutual_busy_done_fold bound).
   apply mutual_busy_push_inductive; [assumption|apply (proj1 named)].
Qed.

Lemma mutual_busy_signature (bound : KernameSet.t) env uctx mask st r : busy_authority_recursor r -> (mutual_busy bound) st ->
 owp_busy (nested_rec_signature env uctx mask st r)
     (okQ (fun p => (mutual_busy bound) (snd p))).
Proof.
 intros permitted ready. unfold nested_rec_signature. destruct negb; [exact I|].
 apply (mutual_busy_annotated bound); [exact ready|]. intros ty st1 valid.
 busy_pure. apply owp_mret. apply mutual_busy_add_constant; [assumption|exact I].
Qed.

Lemma mutual_busy_rec_body (bound : KernameSet.t) i env st r ty : (mutual_busy bound) st ->
 owp_busy (nested_rec_body i env st r ty) (okQ (fun p => (mutual_busy bound) (snd p))).
Proof.
 intro ready. unfold nested_rec_body. destruct (products ty) as [decls result].
 destruct negb; [exact I|]. busy_pure.
 eapply mutual_busy_any_then.
 - unfold whnf. cbn [owp mutual_busy_pre]. split; [exact I|]. intros v _. exact I.
 - intros major. destruct (deapp major) as [head args].
   eapply mutual_busy_any_then; [destruct head; exact I|]. intros [ii iu].
   eapply mutual_busy_any_then; [apply mutual_busy_lift|]. intros [mb ib].
   destruct orb; [exact I|]. destruct (deapp result) as [motive ignored].
   apply (mutual_busy_bind_smap bound); [exact ready| |].
   + intros st1 cd valid member. cbn beta.
     eapply mutual_busy_any_then.
     * repeat match goal with |- context[match ?x with _ => _ end] => destruct x end; exact I.
     * intros rule. destruct negb; [exact I|].
       apply (mutual_busy_translate bound); [exact valid|]. intros rhs st2 valid2.
       now apply owp_mret.
   + intros branches st1 valid. busy_pure. now apply owp_mret.
Qed.

Lemma mutual_busy_native_recursors (bound : KernameSet.t) st env uctx mask i : busy_authority_inductive i -> (mutual_busy bound) st ->
 owp_busy (build_mutual_recursors st env uctx mask i) (okQ (mutual_busy bound)).
Proof.
 intros permitted ready. set (keys := map (fun r => kn (xrec_name r) mask)
 (List.app (filter (fun r => Kername.eqb (kn_rec (xrec_name r) mask) (kn_rec (nested_rec_name (xi_name i) 0) mask)) (xi_recs i))
 (filter (fun r => negb (Kername.eqb (kn_rec (xrec_name r) mask) (kn_rec (nested_rec_name (xi_name i) 0) mask))) (xi_recs i)))). unfold build_mutual_recursors. fold keys.
 apply (mutual_busy_bind_smap (mutual_busy_allow keys bound)); [now apply mutual_busy_allowed| |].
 - intros st1 r valid member. apply (mutual_busy_signature (mutual_busy_allow keys bound)); [apply (proj2 (proj2 permitted)); eapply busy_authority_filter_order;exact member|exact valid].
 - intros types st1 valid.
   apply (mutual_busy_bind_smap2 (mutual_busy_allow keys bound)); [exact valid| |].
   + intros st2 r ty valid2 member. now apply (mutual_busy_rec_body (mutual_busy_allow keys bound)).
   + intros bodies st2 valid2. busy_pure. destruct existsb; [exact I|].
     apply (mutual_busy_bind_smap (mutual_busy_allow keys bound)); [exact valid2| |].
     * intros st3 [j [key definition]] valid3 member. cbn beta.
       busy_pure. busy_pure. apply owp_mret.
       apply mutual_busy_push_constant; [exact valid3|].
       eapply busy_authority_recursive_key; [exact permitted|intros r present;now apply busy_authority_filter_order in present|].
       exact (busy_authority_combine_right _ _ _ _ member).
     * intros ignored st3 valid3. apply owp_mret.
       apply (mutual_busy_done bound). now apply (mutual_busy_cleared bound _ keys).
Qed.

Lemma mutual_busy_nested_recursors (bound : KernameSet.t) st env uctx mask i : busy_authority_inductive i -> (mutual_busy bound) st ->
 owp_busy (build_nested_recursors st env uctx mask i) (okQ (mutual_busy bound)).
Proof.
 intros permitted ready. set (keys := map (fun r => kn (xrec_name r) mask)
 (List.app (filter (fun r => Kername.eqb (kn_rec (xrec_name r) mask) (kn_rec (nested_rec_name (xi_name i) 0) mask)) (xi_recs i))
 (filter (fun r => negb (Kername.eqb (kn_rec (xrec_name r) mask) (kn_rec (nested_rec_name (xi_name i) 0) mask))) (xi_recs i)))). unfold build_nested_recursors. fold keys.
 apply (mutual_busy_bind_smap (mutual_busy_allow keys bound)); [now apply mutual_busy_allowed| |].
 - intros st1 r valid member. apply (mutual_busy_signature (mutual_busy_allow keys bound)); [apply (proj2 (proj2 permitted)); eapply busy_authority_filter_order;exact member|exact valid].
 - intros types st1 valid.
   apply (mutual_busy_bind_smap2 (mutual_busy_allow keys bound)); [exact valid| |].
   + intros st2 r ty valid2 member. now apply (mutual_busy_rec_body (mutual_busy_allow keys bound)).
   + intros bodies st2 valid2. busy_pure. destruct existsb; [exact I|].
     apply (mutual_busy_bind_smap (mutual_busy_allow keys bound)); [exact valid2| |].
     * intros st3 [key definition] valid3 member. cbn beta.
       busy_pure. busy_pure. busy_pure. apply owp_mret.
       apply mutual_busy_push_constant; [exact valid3|].
       eapply busy_authority_recursive_key; [exact permitted|intros r present;now apply busy_authority_filter_order in present|exact member].
     * intros ignored st3 valid3. apply owp_mret.
       apply (mutual_busy_done bound). now apply (mutual_busy_cleared bound _ keys).
Qed.

Lemma mutual_busy_recursor (bound : KernameSet.t) syms st env uctx mask i r : busy_authority_recursor r -> (mutual_busy bound) st ->
 owp_busy (build_recursor syms st env uctx mask i r) (okQ (mutual_busy bound)).
Proof.
 intros permitted ready. unfold build_recursor. destruct orb; [exact I|]. busy_pure.
 apply (mutual_busy_bind_reference bound); [exact ready|]. intros it st1 valid.
 eapply mutual_busy_any_then; [destruct it; exact I|]. intros [ii iu].
 eapply mutual_busy_any_then; [apply mutual_busy_lift|]. intros [mb ib].
 apply (mutual_busy_annotated bound); [exact valid|]. intros ty st2 valid2.
 destruct (products ty) as [decls result]. destruct negb; [exact I|]. busy_pure.
 apply (mutual_busy_bind_smap2 bound).
 - apply mutual_busy_add_constant; [assumption|exact I].
 - intros st3 c cd valid3 member. cbn beta.
   eapply mutual_busy_any_then.
   + repeat match goal with |- context[match ?x with _ => _ end] => destruct x end; exact I.
   + intros rule. destruct negb; [exact I|].
     apply (mutual_busy_translate bound); [exact valid3|]. intros rhs st4 valid4.
     now apply owp_mret.
 - intros branches st3 valid3. busy_pure. busy_pure. busy_pure.
   apply owp_mret. apply mutual_busy_push_constant; [assumption|exact I].
Qed.

Lemma mutual_busy_references (bound : KernameSet.t) syms st refs : (mutual_busy bound) st ->
 owp_busy (reference_all syms st refs) (okQ (mutual_busy bound)).
Proof.
 intro ready. induction refs as [|[name us] refs IH] in st,ready |- *;
 cbn [reference_all]; [now apply owp_mret|].
 apply (mutual_busy_bind_reference bound); [exact ready|]. intros t st1 valid.
 now apply IH.
Qed.

Lemma mutual_busy_quotient (bound : KernameSet.t) syms st env uctx mask q : busy_authority_quotient q -> (mutual_busy bound) st ->
 owp_busy (build_quotient syms st env uctx mask q) (okQ (mutual_busy bound)).
Proof.
 intros permitted ready. unfold build_quotient. apply owp_mbind. eapply owp_mono.
 2: { now apply (mutual_busy_references bound). }
 intros [st1|err|err] valid; cbn [okQ] in valid |- *; try exact I.
 busy_pure. apply owp_mbind.
 eapply owp_mono with (Q := okQ (fun p : universes_decl * istate => (mutual_busy bound) (snd p))).
 2: { destruct N.eqb.
      - apply owp_mret. apply mutual_busy_push_constant; [assumption|exact I].
      - eapply mutual_busy_any_then; [apply mutual_busy_lift|]. intros [ty body].
        busy_pure. busy_pure. busy_pure.
        apply owp_mret. apply mutual_busy_push_constant; [assumption|exact I]. }
 intros [[uc st2]|err|err] valid2; cbn [okQ] in valid2 |- *; try exact I.
 apply (mutual_busy_annotated bound); [exact valid2|]. intros claimed st3 valid3.
 busy_pure. apply owp_mret. apply mutual_busy_push_constant; [assumption|exact I].
Qed.

Lemma mutual_busy_state_bind (bound : KernameSet.t) {A} (o : M istate) (k : istate -> M A) P :
 owp_busy o (okQ (mutual_busy bound)) ->
 (forall st, (mutual_busy bound) st -> owp_busy (k st) (okQ P)) ->
 owp_busy (mbind o k) (okQ P).
Proof.
 intros action next. apply owp_mbind. eapply owp_mono; [|exact action].
 intros [st|err|err] ready; cbn [okQ] in ready |- *; auto.
Qed.


Definition mutual_busy_symbols syms := forall name sym,
 symbol_of syms name = IOk sym ->
 match sym with
 | SymC _ => forall mask cb, allowed (kn name mask) (Env.ConstantDecl cb)
 | SymI i | SymK i _ => busy_authority_inductive i
 | SymR i r => busy_authority_inductive i /\ busy_authority_recursor r
 | SymQ q => busy_authority_quotient q
 end.
Definition mutual_busy_groups groups := forall name members,
 mutual_group_for groups name = Some members -> Forall busy_authority_inductive members.

Lemma busy_authority_group_first groups name members first :
 mutual_busy_groups groups -> mutual_group_for groups name = Some members ->
 nth_i members 0 = IOk first -> busy_authority_inductive first.
Proof.
 intros scoped found selected. pose proof (scoped name members found) as all.
 apply nth_i_nth in selected. apply (proj1 (Forall_forall _ _) all first).
 now apply nth_error_In with (n:=0).
Qed.

Lemma busy_authority_combined_recursors first members :
 busy_authority_inductive first -> Forall busy_authority_inductive members ->
 busy_authority_inductive (mutual_with_recs first (flat_map xi_recs members)).
Proof.
 intros [own [constructors recursors]] ready. split; [exact own|]. split; [exact constructors|].
 intros r member. apply in_flat_map in member as [i [present member]].
 exact (proj2 (proj2 (proj1 (Forall_forall _ _) ready i present)) r member).
Qed.
Lemma mutual_busy_ordinary_ensure (bound : KernameSet.t) syms st name mask :
 mutual_busy_symbols syms -> (mutual_busy bound) st ->
 owp_busy (step_ensure syms st name mask) (okQ (mutual_busy bound)).
Proof.
 intros names ready. unfold step_ensure.
 destruct KernameSet.mem; [now apply owp_mret|].
 destruct (symbol_of syms name) as [sym|err|err] eqn:found;
 cbn [mlift mbind orec_bind]; try exact I.
 pose proof (names name sym found) as permitted. destruct sym; cbn in permitted; try (now apply (mutual_busy_ensure bound)).
 all: destruct KernameSet.mem;
 [destruct KernameMap.mem; [now apply owp_mret|exact I]|].
 all: match goal with |- context[universe_context ?us ?m] =>
 destruct (universe_context us m) as [[env uc]|err|err]
 end; cbn [mlift mbind orec_bind]; try exact I.
 all: assert (wide : mutual_busy (mutual_busy_allow [kn name mask] bound)
 (set_busy st (KernameSet.add (kn name mask) (st_busy st))))
 by (apply mutual_busy_allowed;exact ready).
 all: eapply (mutual_busy_state_bind (mutual_busy_allow [kn name mask] bound));
 [first [apply (mutual_busy_constant (mutual_busy_allow [kn name mask] bound)); [apply permitted|exact wide]|
         apply (mutual_busy_inductive (mutual_busy_allow [kn name mask] bound)); [exact wide|exact permitted]|
         apply (mutual_busy_recursor (mutual_busy_allow [kn name mask] bound)); [exact (proj2 permitted)|exact wide]|
         apply (mutual_busy_quotient (mutual_busy_allow [kn name mask] bound)); [exact permitted|exact wide]]|
  intros st1 valid; apply owp_mret; apply (mutual_busy_done bound);
   exact (mutual_busy_cleared bound st1 [kn name mask] valid)].
Qed.

Lemma mutual_busy_nested_ensure (bound : KernameSet.t) syms st name mask :
 mutual_busy_symbols syms -> (mutual_busy bound) st ->
 owp_busy (step_nested_ensure syms st name mask) (okQ (mutual_busy bound)).
Proof.
 intros names ready. unfold step_nested_ensure.
 destruct (symbol_of syms name) as [sym|err|err] eqn:found;
 try (now apply (mutual_busy_ordinary_ensure bound)).
 pose proof (names name sym found) as permitted. destruct sym; cbn in permitted; try (now apply (mutual_busy_ordinary_ensure bound)).
 destruct ordinary_inductive_recursors; [now apply (mutual_busy_ordinary_ensure bound)|].
 destruct KernameSet.mem; [now apply owp_mret|].
 destruct KernameSet.mem;
 [destruct KernameMap.mem; [now apply owp_mret|exact I]|].
 eapply mutual_busy_any_then; [apply mutual_busy_lift|]. intros [env uc].
 apply (mutual_busy_nested_recursors bound); [exact (proj1 permitted)|exact ready].
Qed.

Lemma mutual_busy_grouped_ensure (bound : KernameSet.t) syms groups st name mask :
 mutual_busy_symbols syms -> mutual_busy_groups groups -> (mutual_busy bound) st ->
 owp_busy (mutual_ensure syms groups st name mask) (okQ (mutual_busy bound)).
Proof.
 intros names grouped ready. unfold mutual_ensure.
 destruct (symbol_of syms name) as [sym|err|err] eqn:found;
 cbn [mlift mbind orec_bind]; try exact I.
 pose proof (names name sym found) as permitted. destruct sym; cbn in permitted; cbn beta iota zeta;
 try (now apply (mutual_busy_nested_ensure bound));
 match goal with |- context[mutual_group_for groups ?name] =>
   destruct (mutual_group_for groups name) as [members|] eqn:group_found
 end; try (now apply (mutual_busy_nested_ensure bound)).
 all: destruct KernameSet.mem; [now apply owp_mret|].
 all: destruct (nth_i members 0) as [first|err|err] eqn:first_found;
 cbn [mlift mbind orec_bind]; try exact I.
 all: destruct KernameSet.mem;
 [destruct KernameMap.mem; [now apply owp_mret|exact I]|].
 all: match goal with |- context[universe_context ?us ?m] =>
 destruct (universe_context us m) as [[env uc]|err|err]
 end; cbn [mlift mbind orec_bind]; try exact I.
 all: first [
 change (owp_busy (build_mutual_recursors st env uc mask
   (mutual_with_recs first (flat_map xi_recs members))) (okQ (mutual_busy bound)));
 apply (mutual_busy_native_recursors bound); [apply busy_authority_combined_recursors;
   [eapply busy_authority_group_first; eassumption|eapply grouped; exact group_found]|exact ready]|
 change (owp_busy (mutual_build_inductive st env uc mask first members) (okQ (mutual_busy bound)));
 apply (mutual_busy_block bound); [exact ready|eapply busy_authority_group_first;eassumption|eapply grouped;exact group_found]].
Qed.

Lemma mutual_busy_mutual_reference (bound : KernameSet.t) syms groups st env name us : (mutual_busy bound) st ->
 owp_busy (mutual_reference syms groups st env name us) (okQ (fun p => (mutual_busy bound) (snd p))).
Proof.
 intro ready. unfold mutual_reference. busy_pure.
 destruct a; cbn beta iota zeta; try (now apply (mutual_busy_translate_step bound));
 match goal with |- context[mutual_group_for ?gs ?key] =>
   destruct (mutual_group_for gs key)
 end; try (now apply (mutual_busy_translate_step bound)).
 all: busy_pure; busy_pure; busy_pure.
 all: match goal with |- context[if ?test then _ else _] => destruct test end; [exact I|].
 all: busy_pure; apply (mutual_busy_bind_ensure bound); [exact ready|];
 intros st1 valid; now apply owp_mret.
Qed.

Lemma mutual_busy_initial (bound : KernameSet.t) st name univs : (mutual_busy bound) st ->
 owp_busy (initial st name univs) (okQ (mutual_busy bound)).
Proof.
 intro ready. unfold initial. destruct Nat.ltb; [exact I|now apply (mutual_busy_ensure bound)].
Qed.

Lemma mutual_busy_fold (bound : KernameSet.t) {A} (f : istate -> A -> M istate) xs m :
 (forall st x, (mutual_busy bound) st -> owp_busy (f st x) (okQ (mutual_busy bound))) ->
 owp_busy m (okQ (mutual_busy bound)) ->
 owp_busy (fold_left (fun action x => mbind action (fun st => f st x)) xs m) (okQ (mutual_busy bound)).
Proof.
 intros actions ready. induction xs as [|x xs IH] in m,ready |- *; cbn [fold_left]; auto.
 apply IH. eapply (mutual_busy_state_bind bound); eauto.
Qed.

Lemma mutual_busy_import_step (bound : KernameSet.t) st ds : (mutual_busy bound) st ->
 owp_busy (step_import st ds) (okQ (mutual_busy bound)).
Proof.
 intro ready. induction ds as [|d ds IH] in st,ready |- *; cbn [step_import];
 [now apply owp_mret|].
 destruct d; eapply (mutual_busy_state_bind bound);
 [now apply (mutual_busy_initial bound)|intros st1 valid; now apply IH|
  now apply (mutual_busy_initial bound)|intros st1 valid|
  now apply (mutual_busy_initial bound)|intros st1 valid; now apply IH].
 eapply (mutual_busy_state_bind bound).
 - apply (mutual_busy_fold bound).
   + intros st2 r valid2. now apply (mutual_busy_initial bound).
   + now apply owp_mret.
 - intros st2 valid2. now apply IH.
Qed.

Theorem mutual_busy_funind syms groups :
 mutual_busy_symbols syms -> mutual_busy_groups groups ->
 funind (mutual_step syms groups) mutual_busy_pre mutual_busy_post.
Proof.
 intros names grouped c valid. apply owp_ind_step. destruct c;
 cbn [mutual_step step_nested step mutual_busy_pre mutual_busy_post] in valid |- *.
 - eapply owp_mono; [intros _ _; exact I|]. apply owp_whnf_any. exact mutual_busy_pure.
 - eapply owp_mono; [intros _ _; exact I|]. apply owp_infer_any. exact mutual_busy_pure.
 - eapply owp_mono; [intros _ _; exact I|]. apply owp_annotate_any. exact mutual_busy_pure.
 - eapply owp_mono; [intros _ _; exact I|]. apply owp_project_any. exact mutual_busy_pure.
 - destruct e; try (eapply mutual_busy_translate_step; apply mutual_busy_refl).
   eapply mutual_busy_mutual_reference; apply mutual_busy_refl.
 - eapply mutual_busy_grouped_ensure; [exact names|exact grouped|apply mutual_busy_refl].
 - eapply mutual_busy_import_step; apply mutual_busy_refl.
Qed.

Theorem mutual_busy_graph syms groups c result :
 mutual_busy_symbols syms -> mutual_busy_groups groups ->
 graph (mutual_step syms groups) c result -> mutual_busy_pre c ->
 mutual_busy_post c result.
Proof.
 intros names grouped executed ready.
 exact (funind_graph _ _ _ _ _ (mutual_busy_funind syms groups names grouped) ready executed).
Qed.


Lemma mutual_busy_symbols_any syms : mutual_busy_symbols syms.
Proof. intros name sym found. destruct sym; cbn; repeat split; intros; exact I. Qed.
Lemma mutual_busy_groups_any groups : mutual_busy_groups groups.
Proof. intros name members found. apply Forall_forall. intros i member.
 repeat split; intros; exact I. Qed.
Theorem mutual_busy_preservation syms groups c result :
 graph (mutual_step syms groups) c result -> mutual_busy_pre c -> mutual_busy_post c result.
Proof. apply mutual_busy_graph; [apply mutual_busy_symbols_any|apply mutual_busy_groups_any]. Qed.

Corollary mutual_translate_busy syms groups before env e t after :
 graph (mutual_step syms groups) (CTranslate before env e) (IOk (t,after)) ->
 mutual_busy (st_busy before) after.
Proof. intro executed. exact (mutual_busy_preservation syms groups _ _ executed I). Qed.
Corollary mutual_ensure_busy syms groups before name mask after :
 graph (mutual_step syms groups) (CEnsure before name mask) (IOk after) ->
 mutual_busy (st_busy before) after.
Proof. intro executed. exact (mutual_busy_preservation syms groups _ _ executed I). Qed.
Corollary mutual_import_busy syms groups before ds after :
 graph (mutual_step syms groups) (CImport before ds) (IOk after) ->
 mutual_busy (st_busy before) after.
Proof. intro executed. exact (mutual_busy_preservation syms groups _ _ executed I). Qed.
Definition mutual_idle st := forall key, KernameSet.mem key (st_busy st) = false.
Lemma mutual_idle_frame before after : mutual_idle before ->
 mutual_busy (st_busy before) after -> mutual_idle after.
Proof.
 intros idle bounded key. destruct (KernameSet.mem key (st_busy after)) eqn:found; [|reflexivity].
 specialize (bounded key found). rewrite idle in bounded. discriminate.
Qed.
Lemma mutual_init_idle : mutual_idle st_init.
Proof. intro key. reflexivity. Qed.
Corollary mutual_ensure_idle syms groups before name mask after :
 graph (mutual_step syms groups) (CEnsure before name mask) (IOk after) ->
 mutual_idle before -> mutual_idle after.
Proof. intros executed idle. eapply mutual_idle_frame; [exact idle|eapply mutual_ensure_busy;exact executed]. Qed.
Corollary mutual_import_idle syms groups before ds after :
 graph (mutual_step syms groups) (CImport before ds) (IOk after) ->
 mutual_idle before -> mutual_idle after.
Proof. intros executed idle. eapply mutual_idle_frame; [exact idle|eapply mutual_import_busy;exact executed]. Qed.
Corollary mutual_import_execution_idle syms groups before ds after :
 translator_pfix (mutual_step syms groups) (CImport before ds) ↦ IOk after ->
 mutual_idle before -> mutual_idle after.
Proof. intros executed. apply translator_pfix_graph in executed. eapply mutual_import_idle;exact executed. Qed.

Section IdleRequests.
Variables (syms : symbols) (groups : list (list xind)).
Let f := mutual_step syms groups.
Local Abbreviation gwp := (@owp (fun _ => True) (graph f)).
Definition mutual_idle_request_recorded final name : Prop :=
 exists before after, mutual_idle before /\ mutual_idle after /\
 graph f (CEnsure before name 0) (IOk after) /\
 mutual_growth_from after (st_globals final) (st_decls final).
Lemma mutual_idle_request_frame before final name :
 mutual_growth_from before (st_globals final) (st_decls final) ->
 mutual_idle_request_recorded before name -> mutual_idle_request_recorded final name.
Proof.
 intros grown [input [output [idle [idle' [called retained]]]]].
 exists input,output. split;[exact idle|]. split;[exact idle'|].
 split;[exact called|]. eapply mutual_growth_trans; eassumption.
Qed.
Lemma mutual_idle_request_list_frame before final names :
 mutual_growth_from before (st_globals final) (st_decls final) ->
 Forall (mutual_idle_request_recorded before) names -> Forall (mutual_idle_request_recorded final) names.
Proof. intros grown prior. eapply Forall_impl; [exact prior|]. intros name called.
 eapply mutual_idle_request_frame; eassumption. Qed.
Lemma mutual_idle_initial_request st name universes : mutual_idle st ->
 gwp (initial st name universes)
 (okQ (fun after => mutual_idle after /\ mutual_growth_from st (st_globals after) (st_decls after) /\
                    mutual_idle_request_recorded after name)).
Proof.
 intro idle. unfold initial. destruct Nat.ltb; [exact I|]. unfold ensure. cbn [owp].
 split; [exact I|]. intros [after|error|error] called; cbn [okQ]; try exact I.
 pose proof (mutual_ensure_idle syms groups _ _ _ _ called idle) as idle'.
 split; [exact idle'|]. split; [now apply mutual_ensure_state_growth in called|].
 exists st,after. split; [exact idle|]. split; [exact idle'|].
 split; [exact called|apply mutual_growth_seed].
Qed.
Lemma mutual_idle_request_fold recursors action prior :
 gwp action (okQ (fun st => mutual_idle st /\ Forall (mutual_idle_request_recorded st) prior)) ->
 gwp (fold_left (fun m r => mbind m (fun st => initial st (xrec_name r) (xrec_univs r))) recursors action)
 (okQ (fun final => mutual_idle final /\
   Forall (mutual_idle_request_recorded final) (List.app prior (map xrec_name recursors)))).
Proof.
 induction recursors as [|r rest IH] in action,prior |- *; intro ready; cbn [fold_left map].
 - now rewrite List.app_nil_r.
 - replace (List.app prior (xrec_name r :: map xrec_name rest)) with
    (List.app (List.app prior [xrec_name r]) (map xrec_name rest)) by (now rewrite <- List.app_assoc).
   apply IH. apply owp_mbind. eapply owp_mono; [|exact ready].
   intros [st|error|error] previous; cbn [okQ] in *; try exact I.
   destruct previous as [idle previous]. eapply owp_mono; [|apply mutual_idle_initial_request;exact idle].
   intros [after|error|error] progress; cbn [okQ] in *; try exact I.
   destruct progress as [idle' [grown called]]. split; [exact idle'|].
   apply List.Forall_app. split.
   + eapply mutual_idle_request_list_frame; eassumption.
   + constructor; [exact called|constructor].
Qed.
Lemma mutual_idle_requests_append st ds prior :
 gwp (step_import st ds) (okQ (fun final => mutual_idle final /\
   Forall (mutual_idle_request_recorded final) (mutual_source_requests ds))) ->
 Forall (mutual_idle_request_recorded st) prior ->
 gwp (step_import st ds) (okQ (fun final => mutual_idle final /\
   Forall (mutual_idle_request_recorded final) (List.app prior (mutual_source_requests ds)))).
Proof.
 intros ready previous. eapply owp_mono.
 2: { apply mutual_owp_conjunction; [exact ready|apply mutual_import_step_growth]. }
 intros [final|error|error] progress; cbn [okQ] in *; try exact I.
 destruct progress as [[idle covered] grown]. split; [exact idle|].
 apply List.Forall_app. split; [|exact covered]. eapply mutual_idle_request_list_frame; eassumption.
Qed.
Theorem mutual_idle_import_step_requests ds : forall st, mutual_idle st ->
 gwp (step_import st ds) (okQ (fun final => mutual_idle final /\
   Forall (mutual_idle_request_recorded final) (mutual_source_requests ds))).
Proof.
 induction ds as [|d ds IH]; intros st idle; [apply owp_mret;split;[exact idle|constructor]|].
 destruct d as [c|i|q]; cbn [step_import mutual_source_requests flat_map mutual_declaration_requests].
 - apply owp_mbind. eapply owp_mono; [|apply mutual_idle_initial_request;exact idle].
   intros [after|error|error] progress; cbn [okQ] in *; try exact I.
   destruct progress as [idle' [_ called]].
   change (gwp (step_import after ds) (okQ (fun final => mutual_idle final /\
     Forall (mutual_idle_request_recorded final) (List.app [xc_name c] (mutual_source_requests ds))))).
   apply mutual_idle_requests_append; [now apply IH|constructor;auto].
 - apply owp_mbind. eapply owp_mono; [|apply mutual_idle_initial_request;exact idle].
   intros [after|error|error] progress; cbn [okQ] in *; try exact I.
   destruct progress as [idle' [_ called]]. apply owp_mbind. eapply owp_mono.
   2: { apply (mutual_idle_request_fold (xi_recs i) (mret after) [xi_name i]).
        apply owp_mret. split;[exact idle'|constructor;auto]. }
   intros [finished|error|error] earlier; cbn [okQ] in *; try exact I.
   destruct earlier as [idle'' earlier].
   change (gwp (step_import finished ds) (okQ (fun final => mutual_idle final /\
     Forall (mutual_idle_request_recorded final)
       (List.app (List.app [xi_name i] (map xrec_name (xi_recs i))) (mutual_source_requests ds))))).
   apply mutual_idle_requests_append; [now apply IH|exact earlier].
 - apply owp_mbind. eapply owp_mono; [|apply mutual_idle_initial_request;exact idle].
   intros [after|error|error] progress; cbn [okQ] in *; try exact I.
   destruct progress as [idle' [_ called]].
   change (gwp (step_import after ds) (okQ (fun final => mutual_idle final /\
     Forall (mutual_idle_request_recorded final) (List.app [xq_name q] (mutual_source_requests ds))))).
   apply mutual_idle_requests_append; [now apply IH|constructor;auto].
Qed.
Theorem mutual_idle_import_requests st ds final :
 graph f (CImport st ds) (IOk final) -> mutual_idle st ->
 mutual_idle final /\ Forall (mutual_idle_request_recorded final) (mutual_source_requests ds).
Proof.
 intros executed idle. eapply (mutual_graph_owp f (CImport st ds) _ _ executed
 (okQ (fun final => mutual_idle final /\ Forall (mutual_idle_request_recorded final) (mutual_source_requests ds)))).
 now apply mutual_idle_import_step_requests.
Qed.
End IdleRequests.
