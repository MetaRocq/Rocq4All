(* Distributed under the terms of the MIT license. *)
(** Successful calls preserve every outstanding request: an active key
    remains active or becomes done. Clearing a scoped busy key is paired with
    marking that key done. This does not assume normalization or source metadata. *)
From Stdlib Require Import List NArith Bool Lia.
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import LeanAst LeanQuotient LeanTranslate LeanTranslateRun
 LeanMutualTranslate LeanBack LeanBackInj LeanMutualTranslateRun LeanMutualResolve
 LeanMutualRecursorCompletion LeanMutualImportRequests LeanMutualStateGrowth
 LeanMutualRecursorEnsure LeanMutualRecursorMetadata LeanMutualBusy.
Import ListNotations.
Local Open Scope bs_scope.
Local Open Scope ires_scope.
Definition mutual_pending_keys st := KernameSet.union (st_busy st) (st_done st).
Definition mutual_pending bound st := forall key,
 KernameSet.mem key bound = true ->
 KernameSet.mem key (st_busy st) = true \/ KernameSet.mem key (st_done st) = true.
Lemma mutual_pending_keys_spec st key :
 KernameSet.mem key (mutual_pending_keys st) = true <->
 KernameSet.mem key (st_busy st) = true \/ KernameSet.mem key (st_done st) = true.
Proof.
 unfold mutual_pending_keys. split;intro found.
 - apply KernameSet.mem_spec,KernameSet.union_spec in found.
   destruct found;[left|right];now apply KernameSet.mem_spec.
 - apply KernameSet.mem_spec,KernameSet.union_spec.
   destruct found;[left|right];now apply KernameSet.mem_spec.
Qed.
Lemma mutual_pending_refl st : mutual_pending (mutual_pending_keys st) st.
Proof. intros key found. now apply mutual_pending_keys_spec. Qed.
Lemma mutual_pending_trans bound before after :
 mutual_pending bound before -> mutual_pending (mutual_pending_keys before) after -> mutual_pending bound after.
Proof. intros first second key found. apply second,mutual_pending_keys_spec,first,found. Qed.
Definition mutual_pending_allow keys bits := fold_left (fun b k => KernameSet.add k b) keys bits.
Lemma mutual_pending_allowed bound st keys : mutual_pending bound st ->
 mutual_pending bound (set_busy st (mutual_pending_allow keys (st_busy st))).
Proof.
 intros ready key found. destruct (ready key found) as [active|done];[left|now right].
 apply mutual_done_fold. now right.
Qed.
Lemma mutual_pending_remove keys bits key :
 KernameSet.mem key bits = true -> ~ In key keys ->
 KernameSet.mem key (fold_left (fun b k => KernameSet.remove k b) keys bits) = true.
Proof.
 induction keys as [|head keys IH] in bits |- *;cbn [fold_left In];[auto|].
 intros found absent. apply IH;[|tauto].
 apply KernameSet.mem_spec,KernameSet.remove_spec.
 split;[now apply KernameSet.mem_spec|]. intro same. apply absent. now left.
Qed.
Lemma mutual_pending_finish bound st removed marked : incl removed marked ->
 mutual_pending bound st ->
 mutual_pending bound
  (set_done (set_busy st (fold_left (fun b k => KernameSet.remove k b) removed (st_busy st)))
    (fold_left (fun b k => KernameSet.add k b) marked (st_done st))).
Proof.
 intros included ready key found. destruct (ready key found) as [active|done].
 - destruct (in_dec Kername.eq_dec key removed) as [removed_key|other].
   + right. apply mutual_done_fold. left. now apply included.
   + left. now apply mutual_pending_remove.
 - right. apply mutual_done_fold. now right.
Qed.
Local Definition allowed (_ : kername) (_ : Env.global_decl) : Prop := True.
Definition pending_authority_constructor c := forall mask cb, allowed (ctor_params_name (xk_name c) mask) (Env.ConstantDecl cb).
Definition pending_authority_recursor r := forall mask cb, allowed (kn_rec (xrec_name r) mask) (Env.ConstantDecl cb).
Definition pending_authority_inductive i :=
 (forall mask mb, allowed (kn (xi_name i) mask) (Env.InductiveDecl mb)) /\
 (forall c, In c (xi_ctors i) -> pending_authority_constructor c) /\
 (forall r, In r (xi_recs i) -> pending_authority_recursor r).
Definition pending_authority_quotient q := forall mask cb,
 allowed (kn (xq_name q) mask) (Env.ConstantDecl cb) /\ allowed (quot_cert_of (kn (xq_name q) mask)) (Env.ConstantDecl cb).


Lemma mutual_pending_add bound st key decl : mutual_pending bound st -> allowed key decl ->
 mutual_pending bound (add_global st key decl).
Proof. intros valid _. exact valid. Qed.
Lemma mutual_pending_push bound st key decl : mutual_pending bound st -> allowed key decl ->
 mutual_pending bound (push st key decl).
Proof. intros valid _. exact valid. Qed.
Lemma mutual_pending_add_constant bound st key cb : mutual_pending bound st -> allowed key (Env.ConstantDecl cb) ->
 mutual_pending bound (add_global st key (Env.ConstantDecl cb)).
Proof. apply mutual_pending_add. Qed.
Lemma mutual_pending_push_constant bound st key cb : mutual_pending bound st -> allowed key (Env.ConstantDecl cb) ->
 mutual_pending bound (push st key (Env.ConstantDecl cb)).
Proof. apply mutual_pending_push. Qed.
Lemma mutual_pending_add_inductive bound st name mask mb : mutual_pending bound st -> allowed (kn name mask) (Env.InductiveDecl mb) ->
 mutual_pending bound (add_global st (kn name mask) (Env.InductiveDecl mb)).
Proof. apply mutual_pending_add. Qed.
Lemma mutual_pending_push_inductive bound st name mask mb : mutual_pending bound st -> allowed (kn name mask) (Env.InductiveDecl mb) ->
 mutual_pending bound (push st (kn name mask) (Env.InductiveDecl mb)).
Proof. apply mutual_pending_push. Qed.
Lemma mutual_pending_done bound st key : mutual_pending bound st ->
 mutual_pending bound (set_done st (KernameSet.add key (st_done st))).
Proof.
 intros ready k found. destruct (ready k found) as [active|done];[now left|right].
 apply KernameSet.mem_spec,KernameSet.add_spec. right. now apply KernameSet.mem_spec.
Qed.

Lemma pending_authority_combine_left {A B} xs ys (x:A) (y:B) : In (x,y) (combine xs ys) -> In x xs.
Proof. induction xs in ys |- *; destruct ys; cbn; [tauto|tauto|tauto|].
 intros [same|member]; [inversion same;now left|right;now apply IHxs in member]. Qed.
Lemma pending_authority_combine_right {A B} xs ys (x:A) (y:B) : In (x,y) (combine xs ys) -> In y ys.
Proof. induction xs in ys |- *; destruct ys; cbn; [tauto|tauto|tauto|].
 intros [same|member]; [inversion same;now left|right;now apply IHxs in member]. Qed.
Lemma pending_authority_filter_order {A} (predicate : A -> bool) xs x :
 In x (filter predicate xs ++ filter (fun y => negb (predicate y)) xs)%list -> In x xs.
Proof. intro member. apply in_app_or in member. destruct member;apply filter_In in H;tauto. Qed.
Lemma pending_authority_recursive_key i mask rs (bodies : list (def term)) key (d : def term) cb :
 pending_authority_inductive i -> incl rs (xi_recs i) ->
 In (key,d) (combine (map (fun r => kn_rec (xrec_name r) mask) rs) bodies) -> allowed key (Env.ConstantDecl cb).
Proof.
 intros permitted included member. apply pending_authority_combine_left in member.
 apply in_map_iff in member as [r [<- present]].
 exact (proj2 (proj2 permitted) r (included r present) mask cb).
Qed.
Definition mutual_pending_pre (_ : call) : Prop := True.
Definition mutual_pending_post (c : call) : cret c -> Prop :=
 match c as c return cret c -> Prop with
 | CTranslate st _ _ => okQ (fun p => mutual_pending (mutual_pending_keys st) (snd p))
 | CEnsure st _ _ | CImport st _ => okQ (mutual_pending (mutual_pending_keys st))
 | _ => fun _ => True
 end.
Local Abbreviation owp_pending := (@owp mutual_pending_pre mutual_pending_post).

Lemma mutual_pending_pure c : pure_call c -> mutual_pending_pre c.
Proof. now destruct c. Qed.

Lemma mutual_pending_pure_any {A} (o : M A) :
 (forall pre post, (forall c, pure_call c -> pre c) ->
   @owp pre post _ o (okQ (fun _ => True))) ->
 owp_pending o (okQ (fun _ => True)).
Proof. intro pure. apply pure. exact mutual_pending_pure. Qed.

Lemma mutual_pending_translate (bound : KernameSet.t) {A} st env e (k : term * istate -> M A) P :
 (mutual_pending bound) st ->
 (forall t st', (mutual_pending bound) st' -> owp_pending (k (t,st')) (okQ P)) ->
 owp_pending (mbind (translate st env e) k) (okQ P).
Proof.
 intros valid next. apply owp_mbind. cbn [translate owp mutual_pending_pre].
 split; [exact I|]. intros [[t st']|err|err] h;
 cbn [mutual_pending_post okQ] in h |- *; try exact I.
 apply next. eapply mutual_pending_trans; eassumption.
Qed.

Lemma mutual_pending_annotated (bound : KernameSet.t) {A} st env e (k : term * istate -> M A) P :
 (mutual_pending bound) st ->
 (forall t st', (mutual_pending bound) st' -> owp_pending (k (t,st')) (okQ P)) ->
 owp_pending (mbind (translate_annotated st env e) k) (okQ P).
Proof.
 intros valid next. unfold translate_annotated.
 apply owp_mbind. eapply owp_mono with (Q := okQ (fun p : term * istate => (mutual_pending bound) (snd p))).
 2: { apply (mutual_pending_translate bound); [exact valid|]. intros t st' ready.
      apply owp_mbind. eapply owp_mono.
      2: { unfold annotate. cbn [owp mutual_pending_pre].
           split; [exact I|]. intros v _. exact I. }
      intros [t'|err|err] h; cbn [okQ]; try exact I.
      apply owp_mret. exact ready. }
 intros [[t st']|err|err] h; cbn [okQ] in h |- *; auto.
Qed.

Lemma mutual_pending_smap (bound : KernameSet.t) {A B} (f : istate -> A -> M (B * istate)) st xs :
 (mutual_pending bound) st ->
 (forall st' x, (mutual_pending bound) st' -> In x xs ->
    owp_pending (f st' x) (okQ (fun p => (mutual_pending bound) (snd p)))) ->
 owp_pending (smap f st xs) (okQ (fun p => (mutual_pending bound) (snd p))).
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

Lemma mutual_pending_any_then {A B} (o : M A) (k : A -> M B) P :
 owp_pending o (fun _ => True) -> (forall a, owp_pending (k a) (okQ P)) ->
 owp_pending (mbind o k) (okQ P).
Proof.
 intros first next. apply owp_mbind. eapply owp_mono; [|exact first].
 intros [v|err|err] _; cbn [okQ]; auto.
Qed.

Lemma mutual_pending_sort g ctx ty : owp_pending (sort_of g ctx ty) (fun _ => True).
Proof. owp_triv. Qed.

Lemma mutual_pending_annotation g ctx ty : owp_pending (annotate g ctx ty) (fun _ => True).
Proof. owp_triv. Qed.

Lemma mutual_pending_lift {A} (r : ires A) : owp_pending (mlift r) (fun _ => True).
Proof. destruct r; exact I. Qed.

Lemma mutual_pending_ensure (bound : KernameSet.t) st name mask : (mutual_pending bound) st ->
 owp_pending (ensure st name mask) (okQ (mutual_pending bound)).
Proof.
 intro valid. cbn [ensure owp mutual_pending_pre]. split; [exact I|].
 intros [state|error|error] done; cbn [mutual_pending_post okQ] in *; try exact I.
 eapply mutual_pending_trans; eassumption.
Qed.

Ltac pending_pure :=
 eapply mutual_pending_any_then;
 [first [apply mutual_pending_lift|apply mutual_pending_sort|apply mutual_pending_annotation]|];
 intros.

Lemma mutual_pending_constant (bound : KernameSet.t) st env uctx mask name c : (forall cb, allowed (kn name mask) (Env.ConstantDecl cb)) -> (mutual_pending bound) st ->
 owp_pending (build_constant st env uctx mask name c) (okQ (mutual_pending bound)).
Proof.
 intros permitted valid. unfold build_constant.
 apply (mutual_pending_annotated bound); [exact valid|]. intros ty st1 ready.
 eapply mutual_pending_any_then.
 - destruct (xc_theorem c); owp_triv.
 - intros _. apply owp_mbind.
   eapply owp_mono with (Q := okQ (fun p : option term * istate => (mutual_pending bound) (snd p))).
   2: { destruct (xc_body c) as [e|].
        - apply (mutual_pending_annotated bound); [exact ready|]. intros b st2 ready2.
          now apply owp_mret.
        - now apply owp_mret. }
   intros [[b st2]|err|err] ready2; cbn [okQ] in ready2 |- *; try exact I.
   pending_pure. apply owp_mret. apply mutual_pending_push_constant; [assumption|exact I].
Qed.

Lemma mutual_pending_ctor (bound : KernameSet.t) env uctx mask key nparams params st c :
 pending_authority_constructor c -> (mutual_pending bound) st ->
 owp_pending (build_ctor env uctx mask key nparams params st c)
     (okQ (fun p => (mutual_pending bound) (snd p))).
Proof.
 intros permitted valid. unfold build_ctor.
 apply (mutual_pending_annotated bound); [exact valid|]. intros ty st1 ready.
 destruct negb; [exact I|]. apply owp_mbind.
 eapply owp_mono with (Q := okQ (mutual_pending bound)).
 2: { destruct existsb; [|now apply owp_mret].
      pending_pure. pending_pure. pending_pure. pending_pure.
      apply owp_mret. apply mutual_pending_push_constant; [assumption|exact I]. }
 intros [st2|err|err] ready2; cbn [okQ] in ready2 |- *; try exact I.
 eapply mutual_pending_any_then; [apply mutual_pending_lift|]. intros renamed.
 destruct (products renamed) as [decls result].
 eapply mutual_pending_any_then; [apply mutual_pending_lift|]. intros fields.
 destruct negb; [exact I|]. destruct (deapp result) as [head args].
 eapply mutual_pending_any_then.
 - destruct head; try exact I. destruct eq_inductive; exact I.
 - intros _. pending_pure. now apply owp_mret.
Qed.

Lemma mutual_pending_indexed_ctor (bound : KernameSet.t) env uctx mask owner member nparams params st c :
 pending_authority_constructor c -> (mutual_pending bound) st ->
 owp_pending (mutual_build_ctor env uctx mask owner member nparams params st c)
     (okQ (fun p => (mutual_pending bound) (snd p))).
Proof.
 intros permitted valid. unfold mutual_build_ctor.
 apply (mutual_pending_annotated bound); [exact valid|]. intros ty st1 ready.
 destruct negb; [exact I|]. apply owp_mbind.
 eapply owp_mono with (Q := okQ (mutual_pending bound)).
 2: { destruct existsb; [|now apply owp_mret].
      pending_pure. pending_pure. pending_pure. pending_pure.
      apply owp_mret. apply mutual_pending_push_constant; [assumption|exact I]. }
 intros [st2|err|err] ready2; cbn [okQ] in ready2 |- *; try exact I.
 eapply mutual_pending_any_then; [apply mutual_pending_lift|]. intros renamed.
 destruct (products renamed) as [decls result].
 eapply mutual_pending_any_then; [apply mutual_pending_lift|]. intros fields.
 destruct negb; [exact I|]. destruct (deapp result) as [head args].
 eapply mutual_pending_any_then.
 - destruct head; try exact I. destruct eq_inductive; exact I.
 - intros _. pending_pure. now apply owp_mret.
Qed.

Lemma mutual_pending_smap2 (bound : KernameSet.t) {A B C} (f : istate -> A -> B -> M (C * istate)) st xs ys :
 (mutual_pending bound) st ->
 (forall st' x y, (mutual_pending bound) st' -> In x xs ->
    owp_pending (f st' x y) (okQ (fun p => (mutual_pending bound) (snd p)))) ->
 owp_pending (smap2 f st xs ys) (okQ (fun p => (mutual_pending bound) (snd p))).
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

Lemma mutual_pending_bind_smap (bound : KernameSet.t) {A B C} (f : istate -> A -> M (B * istate)) st xs
 (k : list B * istate -> M C) P :
 (mutual_pending bound) st ->
 (forall st' x, (mutual_pending bound) st' -> In x xs ->
    owp_pending (f st' x) (okQ (fun p => (mutual_pending bound) (snd p)))) ->
 (forall vs st', (mutual_pending bound) st' -> owp_pending (k (vs,st')) (okQ P)) ->
 owp_pending (mbind (smap f st xs) k) (okQ P).
Proof.
 intros valid actions next. apply owp_mbind. eapply owp_mono.
 2: { apply (mutual_pending_smap bound); eassumption. }
 intros [[vs st']|err|err] ready; cbn [okQ] in ready |- *; eauto.
Qed.

Lemma mutual_pending_bind_smap2 (bound : KernameSet.t) {A B C D} (f : istate -> A -> B -> M (C * istate)) st xs ys
 (k : list C * istate -> M D) P :
 (mutual_pending bound) st ->
 (forall st' x y, (mutual_pending bound) st' -> In x xs ->
    owp_pending (f st' x y) (okQ (fun p => (mutual_pending bound) (snd p)))) ->
 (forall vs st', (mutual_pending bound) st' -> owp_pending (k (vs,st')) (okQ P)) ->
 owp_pending (mbind (smap2 f st xs ys) k) (okQ P).
Proof.
 intros valid actions next. apply owp_mbind. eapply owp_mono.
 2: { apply (mutual_pending_smap2 bound); eassumption. }
 intros [[vs st']|err|err] ready; cbn [okQ] in ready |- *; eauto.
Qed.

Lemma mutual_pending_arities (bound : KernameSet.t) st env first members : (mutual_pending bound) st ->
 owp_pending (mutual_build_arities st env first members)
  (okQ (fun p => (mutual_pending bound) (snd p))).
Proof.
 intro valid. unfold mutual_build_arities.
 apply (mutual_pending_annotated bound); [exact valid|]. intros ty st1 ready.
 apply (mutual_pending_bind_smap bound); [exact ready| |].
 - intros st2 i ready2 member. cbn beta.
   destruct negb; [exact I|].
   apply (mutual_pending_annotated bound); [exact ready2|]. intros ty' st3 ready3.
   destruct (products ty') as [decls result]. destruct negb; [exact I|].
   pending_pure. pending_pure.
   destruct result; cbn [mret mreject owp okQ]; try exact I. exact ready3.
 - intros bodies st2 ready2. now apply owp_mret.
Qed.

Lemma mutual_pending_block (bound : KernameSet.t) st env uctx mask first members :
 (mutual_pending bound) st -> pending_authority_inductive first -> Forall pending_authority_inductive members ->
 owp_pending (mutual_build_inductive st env uctx mask first members) (okQ (mutual_pending bound)).
Proof.
 intros valid named members_allowed. set (keys := map (fun i => kn (xi_name i) mask) members). unfold mutual_build_inductive. fold keys.
 apply owp_mbind.
 eapply owp_mono with (Q := okQ (fun p : (list Env.one_inductive_body * Env.context) * istate => (mutual_pending bound) (snd p))).
 2: { apply (mutual_pending_arities bound). now apply mutual_pending_allowed. }
 intros [[[bodies params] st1]|err|err] ready; cbn [okQ] in ready |- *; try exact I.
 apply (mutual_pending_bind_smap2 bound).
 - apply mutual_pending_add_inductive; [assumption|apply (proj1 named)].
 - intros st2 [j i] body ready2 member_in. cbn beta.
   pose proof (pending_authority_combine_right _ _ _ _ member_in) as member_source.
   pose proof (proj1 (Forall_forall _ _) members_allowed i member_source) as permit_i.
   apply (mutual_pending_bind_smap bound); [exact ready2| |].
   + intros st3 c ready3 member. apply (mutual_pending_indexed_ctor bound); [apply (proj1 (proj2 permit_i));exact member|exact ready3].
   + intros ctors st3 ready3. now apply owp_mret.
 - intros finished st2 ready2. destruct negb; [exact I|]. apply owp_mret.
   match goal with |- mutual_pending _ (set_done (set_busy ?state _) _) =>
     eapply (mutual_pending_finish bound state keys) end.
   + intros key member. apply in_or_app. now left.
   + apply mutual_pending_push_inductive; [assumption|apply (proj1 named)].
Qed.

Lemma mutual_pending_bind_ensure (bound : KernameSet.t) {A} st name mask (k : istate -> M A) P :
 (mutual_pending bound) st ->
 (forall st', (mutual_pending bound) st' -> owp_pending (k st') (okQ P)) ->
 owp_pending (mbind (ensure st name mask) k) (okQ P).
Proof.
 intros ready next. apply owp_mbind. eapply owp_mono.
 2: { now apply (mutual_pending_ensure bound). }
 intros [st'|err|err] valid; cbn [okQ] in valid |- *; auto.
Qed.

Lemma mutual_pending_reference (bound : KernameSet.t) syms st name us : (mutual_pending bound) st ->
 owp_pending (reference syms st name us) (okQ (fun p => (mutual_pending bound) (snd p))).
Proof.
 intro ready. unfold reference. pending_pure.
 destruct Nat.ltb; [exact I|]. destruct negb; [exact I|]. pending_pure.
 apply (mutual_pending_bind_ensure bound); [exact ready|]. intros st' valid.
 now apply owp_mret.
Qed.

Lemma mutual_pending_bind_reference (bound : KernameSet.t) {A} syms st name us (k : term * istate -> M A) P :
 (mutual_pending bound) st ->
 (forall t st', (mutual_pending bound) st' -> owp_pending (k (t,st')) (okQ P)) ->
 owp_pending (mbind (reference syms st name us) k) (okQ P).
Proof.
 intros ready next. apply owp_mbind. eapply owp_mono.
 2: { now apply (mutual_pending_reference bound). }
 intros [[t st']|err|err] valid; cbn [okQ] in valid |- *; auto.
Qed.

Lemma mutual_pending_translate_step (bound : KernameSet.t) syms st env e : (mutual_pending bound) st ->
 owp_pending (step_translate syms st env e) (okQ (fun p => (mutual_pending bound) (snd p))).
Proof.
 intro valid. destruct e; cbn [step_translate].
 - now apply owp_mret.
 - pending_pure. now apply owp_mret.
 - pending_pure. now apply (mutual_pending_reference bound).
 - apply (mutual_pending_translate bound); [exact valid|]. intros t st1 ready.
   apply (mutual_pending_translate bound); [exact ready|]. intros u st2 ready2. now apply owp_mret.
 - apply (mutual_pending_translate bound); [exact valid|]. intros t st1 ready.
   apply (mutual_pending_translate bound); [exact ready|]. intros u st2 ready2. now apply owp_mret.
 - apply (mutual_pending_translate bound); [exact valid|]. intros t st1 ready.
   apply (mutual_pending_translate bound); [exact ready|]. intros u st2 ready2. now apply owp_mret.
 - apply (mutual_pending_translate bound); [exact valid|]. intros t st1 ready.
   apply (mutual_pending_translate bound); [exact ready|]. intros u st2 ready2.
   apply (mutual_pending_translate bound); [exact ready2|]. intros b st3 ready3. now apply owp_mret.
 - apply (mutual_pending_translate bound); [exact valid|]. intros t st1 ready. now apply owp_mret.
 - destruct (parse_decimal s) as [n|]; [|exact I]. destruct N.ltb; [exact I|].
   apply (mutual_pending_bind_reference bound); [exact valid|]. intros z st1 ready.
   apply (mutual_pending_bind_reference bound); [exact ready|]. intros succ st2 ready2. now apply owp_mret.
 - exact I.
Qed.

Lemma mutual_pending_done_fold (bound : KernameSet.t) {A} (key : A -> kername) xs st :
 mutual_pending bound st ->
 mutual_pending bound (fold_left (fun state x => set_done state (KernameSet.add (key x) (st_done state))) xs st).
Proof.
 intro ready. induction xs in st,ready |- *;cbn;[exact ready|].
 apply IHxs. now apply mutual_pending_done.
Qed.

Lemma mutual_pending_inductive (bound : KernameSet.t) st env uctx mask i :
 (mutual_pending bound) st -> pending_authority_inductive i ->
 owp_pending (build_inductive st env uctx mask i) (okQ (mutual_pending bound)).
Proof.
 intros ready named. unfold build_inductive.
 apply (mutual_pending_annotated bound); [exact ready|]. intros ty st1 valid.
 destruct (products ty) as [decls result]. destruct negb; [exact I|].
 eapply mutual_pending_any_then; [destruct result; exact I|]. intros s.
 pending_pure. pending_pure.
 apply (mutual_pending_bind_smap bound).
 - apply mutual_pending_add_inductive; [assumption|apply (proj1 named)].
 - intros st2 c valid2 member. apply (mutual_pending_ctor bound); [apply (proj1 (proj2 named));exact member|exact valid2].
 - intros ctors st2 valid2. apply owp_mret. apply (mutual_pending_done_fold bound).
   apply mutual_pending_push_inductive; [assumption|apply (proj1 named)].
Qed.

Lemma mutual_pending_signature (bound : KernameSet.t) env uctx mask st r : pending_authority_recursor r -> (mutual_pending bound) st ->
 owp_pending (nested_rec_signature env uctx mask st r)
     (okQ (fun p => (mutual_pending bound) (snd p))).
Proof.
 intros permitted ready. unfold nested_rec_signature. destruct negb; [exact I|].
 apply (mutual_pending_annotated bound); [exact ready|]. intros ty st1 valid.
 pending_pure. apply owp_mret. apply mutual_pending_add_constant; [assumption|exact I].
Qed.

Lemma mutual_pending_rec_body (bound : KernameSet.t) i env st r ty : (mutual_pending bound) st ->
 owp_pending (nested_rec_body i env st r ty) (okQ (fun p => (mutual_pending bound) (snd p))).
Proof.
 intro ready. unfold nested_rec_body. destruct (products ty) as [decls result].
 destruct negb; [exact I|]. pending_pure.
 eapply mutual_pending_any_then.
 - unfold whnf. cbn [owp mutual_pending_pre]. split; [exact I|]. intros v _. exact I.
 - intros major. destruct (deapp major) as [head args].
   eapply mutual_pending_any_then; [destruct head; exact I|]. intros [ii iu].
   eapply mutual_pending_any_then; [apply mutual_pending_lift|]. intros [mb ib].
   destruct orb; [exact I|]. destruct (deapp result) as [motive ignored].
   apply (mutual_pending_bind_smap bound); [exact ready| |].
   + intros st1 cd valid member. cbn beta.
     eapply mutual_pending_any_then.
     * repeat match goal with |- context[match ?x with _ => _ end] => destruct x end; exact I.
     * intros rule. destruct negb; [exact I|].
       apply (mutual_pending_translate bound); [exact valid|]. intros rhs st2 valid2.
       now apply owp_mret.
   + intros branches st1 valid. pending_pure. now apply owp_mret.
Qed.

Lemma mutual_pending_native_recursors (bound : KernameSet.t) st env uctx mask i : pending_authority_inductive i -> (mutual_pending bound) st ->
 owp_pending (build_mutual_recursors st env uctx mask i) (okQ (mutual_pending bound)).
Proof.
 intros permitted ready. set (keys := map (fun r => kn (xrec_name r) mask)
 (List.app (filter (fun r => Kername.eqb (kn_rec (xrec_name r) mask) (kn_rec (nested_rec_name (xi_name i) 0) mask)) (xi_recs i))
 (filter (fun r => negb (Kername.eqb (kn_rec (xrec_name r) mask) (kn_rec (nested_rec_name (xi_name i) 0) mask))) (xi_recs i)))). unfold build_mutual_recursors. fold keys.
 apply (mutual_pending_bind_smap bound); [now apply mutual_pending_allowed| |].
 - intros st1 r valid member. apply (mutual_pending_signature bound); [apply (proj2 (proj2 permitted)); eapply pending_authority_filter_order;exact member|exact valid].
 - intros types st1 valid.
   apply (mutual_pending_bind_smap2 bound); [exact valid| |].
   + intros st2 r ty valid2 member. now apply (mutual_pending_rec_body bound).
   + intros bodies st2 valid2. pending_pure. destruct existsb; [exact I|].
     apply (mutual_pending_bind_smap bound); [exact valid2| |].
     * intros st3 [j [key definition]] valid3 member. cbn beta.
       pending_pure. pending_pure. apply owp_mret.
       apply mutual_pending_push_constant; [exact valid3|].
       eapply pending_authority_recursive_key; [exact permitted|intros r present;now apply pending_authority_filter_order in present|].
       exact (pending_authority_combine_right _ _ _ _ member).
     * intros ignored st3 valid3. apply owp_mret.
       apply (mutual_pending_finish bound st3 keys keys);[intros key present;exact present|exact valid3].
Qed.

Lemma mutual_pending_nested_recursors (bound : KernameSet.t) st env uctx mask i : pending_authority_inductive i -> (mutual_pending bound) st ->
 owp_pending (build_nested_recursors st env uctx mask i) (okQ (mutual_pending bound)).
Proof.
 intros permitted ready. set (keys := map (fun r => kn (xrec_name r) mask)
 (List.app (filter (fun r => Kername.eqb (kn_rec (xrec_name r) mask) (kn_rec (nested_rec_name (xi_name i) 0) mask)) (xi_recs i))
 (filter (fun r => negb (Kername.eqb (kn_rec (xrec_name r) mask) (kn_rec (nested_rec_name (xi_name i) 0) mask))) (xi_recs i)))). unfold build_nested_recursors. fold keys.
 apply (mutual_pending_bind_smap bound); [now apply mutual_pending_allowed| |].
 - intros st1 r valid member. apply (mutual_pending_signature bound); [apply (proj2 (proj2 permitted)); eapply pending_authority_filter_order;exact member|exact valid].
 - intros types st1 valid.
   apply (mutual_pending_bind_smap2 bound); [exact valid| |].
   + intros st2 r ty valid2 member. now apply (mutual_pending_rec_body bound).
   + intros bodies st2 valid2. pending_pure. destruct existsb; [exact I|].
     apply (mutual_pending_bind_smap bound); [exact valid2| |].
     * intros st3 [key definition] valid3 member. cbn beta.
       pending_pure. pending_pure. pending_pure. apply owp_mret.
       apply mutual_pending_push_constant; [exact valid3|].
       eapply pending_authority_recursive_key; [exact permitted|intros r present;now apply pending_authority_filter_order in present|exact member].
     * intros ignored st3 valid3. apply owp_mret.
       apply (mutual_pending_finish bound st3 keys keys);[intros key present;exact present|exact valid3].
Qed.

Lemma mutual_pending_recursor (bound : KernameSet.t) syms st env uctx mask i r : pending_authority_recursor r -> (mutual_pending bound) st ->
 owp_pending (build_recursor syms st env uctx mask i r) (okQ (mutual_pending bound)).
Proof.
 intros permitted ready. unfold build_recursor. destruct orb; [exact I|]. pending_pure.
 apply (mutual_pending_bind_reference bound); [exact ready|]. intros it st1 valid.
 eapply mutual_pending_any_then; [destruct it; exact I|]. intros [ii iu].
 eapply mutual_pending_any_then; [apply mutual_pending_lift|]. intros [mb ib].
 apply (mutual_pending_annotated bound); [exact valid|]. intros ty st2 valid2.
 destruct (products ty) as [decls result]. destruct negb; [exact I|]. pending_pure.
 apply (mutual_pending_bind_smap2 bound).
 - apply mutual_pending_add_constant; [assumption|exact I].
 - intros st3 c cd valid3 member. cbn beta.
   eapply mutual_pending_any_then.
   + repeat match goal with |- context[match ?x with _ => _ end] => destruct x end; exact I.
   + intros rule. destruct negb; [exact I|].
     apply (mutual_pending_translate bound); [exact valid3|]. intros rhs st4 valid4.
     now apply owp_mret.
 - intros branches st3 valid3. pending_pure. pending_pure. pending_pure.
   apply owp_mret. apply mutual_pending_push_constant; [assumption|exact I].
Qed.

Lemma mutual_pending_references (bound : KernameSet.t) syms st refs : (mutual_pending bound) st ->
 owp_pending (reference_all syms st refs) (okQ (mutual_pending bound)).
Proof.
 intro ready. induction refs as [|[name us] refs IH] in st,ready |- *;
 cbn [reference_all]; [now apply owp_mret|].
 apply (mutual_pending_bind_reference bound); [exact ready|]. intros t st1 valid.
 now apply IH.
Qed.

Lemma mutual_pending_quotient (bound : KernameSet.t) syms st env uctx mask q : pending_authority_quotient q -> (mutual_pending bound) st ->
 owp_pending (build_quotient syms st env uctx mask q) (okQ (mutual_pending bound)).
Proof.
 intros permitted ready. unfold build_quotient. apply owp_mbind. eapply owp_mono.
 2: { now apply (mutual_pending_references bound). }
 intros [st1|err|err] valid; cbn [okQ] in valid |- *; try exact I.
 pending_pure. apply owp_mbind.
 eapply owp_mono with (Q := okQ (fun p : universes_decl * istate => (mutual_pending bound) (snd p))).
 2: { destruct N.eqb.
      - apply owp_mret. apply mutual_pending_push_constant; [assumption|exact I].
      - eapply mutual_pending_any_then; [apply mutual_pending_lift|]. intros [ty body].
        pending_pure. pending_pure. pending_pure.
        apply owp_mret. apply mutual_pending_push_constant; [assumption|exact I]. }
 intros [[uc st2]|err|err] valid2; cbn [okQ] in valid2 |- *; try exact I.
 apply (mutual_pending_annotated bound); [exact valid2|]. intros claimed st3 valid3.
 pending_pure. apply owp_mret. apply mutual_pending_push_constant; [assumption|exact I].
Qed.

Lemma mutual_pending_state_bind (bound : KernameSet.t) {A} (o : M istate) (k : istate -> M A) P :
 owp_pending o (okQ (mutual_pending bound)) ->
 (forall st, (mutual_pending bound) st -> owp_pending (k st) (okQ P)) ->
 owp_pending (mbind o k) (okQ P).
Proof.
 intros action next. apply owp_mbind. eapply owp_mono; [|exact action].
 intros [st|err|err] ready; cbn [okQ] in ready |- *; auto.
Qed.


Definition mutual_pending_symbols syms := forall name sym,
 symbol_of syms name = IOk sym ->
 match sym with
 | SymC _ => forall mask cb, allowed (kn name mask) (Env.ConstantDecl cb)
 | SymI i | SymK i _ => pending_authority_inductive i
 | SymR i r => pending_authority_inductive i /\ pending_authority_recursor r
 | SymQ q => pending_authority_quotient q
 end.
Definition mutual_pending_groups groups := forall name members,
 mutual_group_for groups name = Some members -> Forall pending_authority_inductive members.

Lemma pending_authority_group_first groups name members first :
 mutual_pending_groups groups -> mutual_group_for groups name = Some members ->
 nth_i members 0 = IOk first -> pending_authority_inductive first.
Proof.
 intros scoped found selected. pose proof (scoped name members found) as all.
 apply nth_i_nth in selected. apply (proj1 (Forall_forall _ _) all first).
 now apply nth_error_In with (n:=0).
Qed.

Lemma pending_authority_combined_recursors first members :
 pending_authority_inductive first -> Forall pending_authority_inductive members ->
 pending_authority_inductive (mutual_with_recs first (flat_map xi_recs members)).
Proof.
 intros [own [constructors recursors]] ready. split; [exact own|]. split; [exact constructors|].
 intros r member. apply in_flat_map in member as [i [present member]].
 exact (proj2 (proj2 (proj1 (Forall_forall _ _) ready i present)) r member).
Qed.
Lemma mutual_pending_ordinary_ensure (bound : KernameSet.t) syms st name mask :
 mutual_pending_symbols syms -> (mutual_pending bound) st ->
 owp_pending (step_ensure syms st name mask) (okQ (mutual_pending bound)).
Proof.
 intros names ready. unfold step_ensure.
 destruct KernameSet.mem; [now apply owp_mret|].
 destruct (symbol_of syms name) as [sym|err|err] eqn:found;
 cbn [mlift mbind orec_bind]; try exact I.
 pose proof (names name sym found) as permitted. destruct sym; cbn in permitted; try (now apply (mutual_pending_ensure bound)).
 all: destruct KernameSet.mem;
 [destruct KernameMap.mem; [now apply owp_mret|exact I]|].
 all: match goal with |- context[universe_context ?us ?m] =>
 destruct (universe_context us m) as [[env uc]|err|err]
 end; cbn [mlift mbind orec_bind]; try exact I.
 all: assert (wide : mutual_pending bound
 (set_busy st (KernameSet.add (kn name mask) (st_busy st))))
 by (exact (mutual_pending_allowed bound st [kn name mask] ready)).
 all: eapply (mutual_pending_state_bind bound);
 [first [apply (mutual_pending_constant bound); [apply permitted|exact wide]|
         apply (mutual_pending_inductive bound); [exact wide|exact permitted]|
         apply (mutual_pending_recursor bound); [exact (proj2 permitted)|exact wide]|
         apply (mutual_pending_quotient bound); [exact permitted|exact wide]]|
  intros st1 valid; apply owp_mret;
  exact (mutual_pending_finish bound st1 [kn name mask] [kn name mask] (fun k h => h) valid)].
Qed.

Lemma mutual_pending_nested_ensure (bound : KernameSet.t) syms st name mask :
 mutual_pending_symbols syms -> (mutual_pending bound) st ->
 owp_pending (step_nested_ensure syms st name mask) (okQ (mutual_pending bound)).
Proof.
 intros names ready. unfold step_nested_ensure.
 destruct (symbol_of syms name) as [sym|err|err] eqn:found;
 try (now apply (mutual_pending_ordinary_ensure bound)).
 pose proof (names name sym found) as permitted. destruct sym; cbn in permitted; try (now apply (mutual_pending_ordinary_ensure bound)).
 destruct ordinary_inductive_recursors; [now apply (mutual_pending_ordinary_ensure bound)|].
 destruct KernameSet.mem; [now apply owp_mret|].
 destruct KernameSet.mem;
 [destruct KernameMap.mem; [now apply owp_mret|exact I]|].
 eapply mutual_pending_any_then; [apply mutual_pending_lift|]. intros [env uc].
 apply (mutual_pending_nested_recursors bound); [exact (proj1 permitted)|exact ready].
Qed.

Lemma mutual_pending_grouped_ensure (bound : KernameSet.t) syms groups st name mask :
 mutual_pending_symbols syms -> mutual_pending_groups groups -> (mutual_pending bound) st ->
 owp_pending (mutual_ensure syms groups st name mask) (okQ (mutual_pending bound)).
Proof.
 intros names grouped ready. unfold mutual_ensure.
 destruct (symbol_of syms name) as [sym|err|err] eqn:found;
 cbn [mlift mbind orec_bind]; try exact I.
 pose proof (names name sym found) as permitted. destruct sym; cbn in permitted; cbn beta iota zeta;
 try (now apply (mutual_pending_nested_ensure bound));
 match goal with |- context[mutual_group_for groups ?name] =>
   destruct (mutual_group_for groups name) as [members|] eqn:group_found
 end; try (now apply (mutual_pending_nested_ensure bound)).
 all: destruct KernameSet.mem; [now apply owp_mret|].
 all: destruct (nth_i members 0) as [first|err|err] eqn:first_found;
 cbn [mlift mbind orec_bind]; try exact I.
 all: destruct KernameSet.mem;
 [destruct KernameMap.mem; [now apply owp_mret|exact I]|].
 all: match goal with |- context[universe_context ?us ?m] =>
 destruct (universe_context us m) as [[env uc]|err|err]
 end; cbn [mlift mbind orec_bind]; try exact I.
 all: first [
 change (owp_pending (build_mutual_recursors st env uc mask
   (mutual_with_recs first (flat_map xi_recs members))) (okQ (mutual_pending bound)));
 apply (mutual_pending_native_recursors bound); [apply pending_authority_combined_recursors;
   [eapply pending_authority_group_first; eassumption|eapply grouped; exact group_found]|exact ready]|
 change (owp_pending (mutual_build_inductive st env uc mask first members) (okQ (mutual_pending bound)));
 apply (mutual_pending_block bound); [exact ready|eapply pending_authority_group_first;eassumption|eapply grouped;exact group_found]].
Qed.

Lemma mutual_pending_mutual_reference (bound : KernameSet.t) syms groups st env name us : (mutual_pending bound) st ->
 owp_pending (mutual_reference syms groups st env name us) (okQ (fun p => (mutual_pending bound) (snd p))).
Proof.
 intro ready. unfold mutual_reference. pending_pure.
 destruct a; cbn beta iota zeta; try (now apply (mutual_pending_translate_step bound));
 match goal with |- context[mutual_group_for ?gs ?key] =>
   destruct (mutual_group_for gs key)
 end; try (now apply (mutual_pending_translate_step bound)).
 all: pending_pure; pending_pure; pending_pure.
 all: match goal with |- context[if ?test then _ else _] => destruct test end; [exact I|].
 all: pending_pure; apply (mutual_pending_bind_ensure bound); [exact ready|];
 intros st1 valid; now apply owp_mret.
Qed.

Lemma mutual_pending_initial (bound : KernameSet.t) st name univs : (mutual_pending bound) st ->
 owp_pending (initial st name univs) (okQ (mutual_pending bound)).
Proof.
 intro ready. unfold initial. destruct Nat.ltb; [exact I|now apply (mutual_pending_ensure bound)].
Qed.

Lemma mutual_pending_fold (bound : KernameSet.t) {A} (f : istate -> A -> M istate) xs m :
 (forall st x, (mutual_pending bound) st -> owp_pending (f st x) (okQ (mutual_pending bound))) ->
 owp_pending m (okQ (mutual_pending bound)) ->
 owp_pending (fold_left (fun action x => mbind action (fun st => f st x)) xs m) (okQ (mutual_pending bound)).
Proof.
 intros actions ready. induction xs as [|x xs IH] in m,ready |- *; cbn [fold_left]; auto.
 apply IH. eapply (mutual_pending_state_bind bound); eauto.
Qed.

Lemma mutual_pending_import_step (bound : KernameSet.t) st ds : (mutual_pending bound) st ->
 owp_pending (step_import st ds) (okQ (mutual_pending bound)).
Proof.
 intro ready. induction ds as [|d ds IH] in st,ready |- *; cbn [step_import];
 [now apply owp_mret|].
 destruct d; eapply (mutual_pending_state_bind bound);
 [now apply (mutual_pending_initial bound)|intros st1 valid; now apply IH|
  now apply (mutual_pending_initial bound)|intros st1 valid|
  now apply (mutual_pending_initial bound)|intros st1 valid; now apply IH].
 eapply (mutual_pending_state_bind bound).
 - apply (mutual_pending_fold bound).
   + intros st2 r valid2. now apply (mutual_pending_initial bound).
   + now apply owp_mret.
 - intros st2 valid2. now apply IH.
Qed.

Theorem mutual_pending_funind syms groups :
 mutual_pending_symbols syms -> mutual_pending_groups groups ->
 funind (mutual_step syms groups) mutual_pending_pre mutual_pending_post.
Proof.
 intros names grouped c valid. apply owp_ind_step. destruct c;
 cbn [mutual_step step_nested step mutual_pending_pre mutual_pending_post] in valid |- *.
 - eapply owp_mono; [intros _ _; exact I|]. apply owp_whnf_any. exact mutual_pending_pure.
 - eapply owp_mono; [intros _ _; exact I|]. apply owp_infer_any. exact mutual_pending_pure.
 - eapply owp_mono; [intros _ _; exact I|]. apply owp_annotate_any. exact mutual_pending_pure.
 - eapply owp_mono; [intros _ _; exact I|]. apply owp_project_any. exact mutual_pending_pure.
 - destruct e; try (eapply mutual_pending_translate_step; apply mutual_pending_refl).
   eapply mutual_pending_mutual_reference; apply mutual_pending_refl.
 - eapply mutual_pending_grouped_ensure; [exact names|exact grouped|apply mutual_pending_refl].
 - eapply mutual_pending_import_step; apply mutual_pending_refl.
Qed.

Theorem mutual_pending_graph syms groups c result :
 mutual_pending_symbols syms -> mutual_pending_groups groups ->
 graph (mutual_step syms groups) c result -> mutual_pending_pre c ->
 mutual_pending_post c result.
Proof.
 intros names grouped executed ready.
 exact (funind_graph _ _ _ _ _ (mutual_pending_funind syms groups names grouped) ready executed).
Qed.


Lemma mutual_pending_symbols_any syms : mutual_pending_symbols syms.
Proof. intros name sym found. destruct sym; cbn; repeat split; intros; exact I. Qed.
Lemma mutual_pending_groups_any groups : mutual_pending_groups groups.
Proof. intros name members found. apply Forall_forall. intros i member.
 repeat split; intros; exact I. Qed.
Theorem mutual_pending_preservation syms groups c result :
 graph (mutual_step syms groups) c result -> mutual_pending_pre c -> mutual_pending_post c result.
Proof. apply mutual_pending_graph; [apply mutual_pending_symbols_any|apply mutual_pending_groups_any]. Qed.

Corollary mutual_translate_pending syms groups before env e t after :
 graph (mutual_step syms groups) (CTranslate before env e) (IOk (t,after)) ->
 mutual_pending (mutual_pending_keys before) after.
Proof. intro executed. exact (mutual_pending_preservation syms groups _ _ executed I). Qed.
Corollary mutual_ensure_pending syms groups before name mask after :
 graph (mutual_step syms groups) (CEnsure before name mask) (IOk after) ->
 mutual_pending (mutual_pending_keys before) after.
Proof. intro executed. exact (mutual_pending_preservation syms groups _ _ executed I). Qed.
Corollary mutual_import_pending syms groups before ds after :
 graph (mutual_step syms groups) (CImport before ds) (IOk after) ->
 mutual_pending (mutual_pending_keys before) after.
Proof. intro executed. exact (mutual_pending_preservation syms groups _ _ executed I). Qed.

(** An outstanding key is settled whenever its enclosing successful call
    returns without that key active. This lemma does not assert that every
    intermediate request has yet been connected to such an enclosing call. *)
Lemma mutual_pending_settled before after key :
 mutual_pending (mutual_pending_keys before) after ->
 (KernameSet.mem key (st_busy before) = true \/ KernameSet.mem key (st_done before) = true) ->
 KernameSet.mem key (st_busy after) = false ->
 KernameSet.mem key (st_done after) = true.
Proof.
 intros preserved outstanding inactive.
 destruct (preserved key (proj2 (mutual_pending_keys_spec before key) outstanding)) as [active|done];
 [congruence|exact done].
Qed.
Corollary mutual_ensure_pending_settled syms groups before name mask after key :
 graph (mutual_step syms groups) (CEnsure before name mask) (IOk after) ->
 (KernameSet.mem key (st_busy before) = true \/ KernameSet.mem key (st_done before) = true) ->
 KernameSet.mem key (st_busy after) = false ->
 KernameSet.mem key (st_done after) = true.
Proof.
 intros executed outstanding inactive. eapply mutual_pending_settled;
 [eapply mutual_ensure_pending;exact executed|exact outstanding|exact inactive].
Qed.
