(* Distributed under the terms of the MIT license. *)
(** Whole-execution source provenance for keys and declaration kinds, both in
    temporary globals and in the emitted environment. The source authority is
    derived from successful resolution; no output-origin premise is supplied.
    This does not relate arity/type/body payloads to their source semantics or
    establish the stronger value/reference/read-back invariant. *)
From Stdlib Require Import List NArith Bool Lia.
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import LeanAst LeanQuotient LeanTranslate LeanTranslateRun LeanMutualTranslate LeanBack LeanBackInj LeanMutualTranslateRun LeanMutualResolve.
Import ListNotations.
Local Open Scope bs_scope.
Local Open Scope ires_scope.
Section Provenance.
Variable allowed : kername -> Env.global_decl -> Prop.
Definition mutual_origins st :=
 (forall key decl, KernameMap.find key (st_globals st) = Some decl -> allowed key decl) /\
 Forall (fun kd => allowed (fst kd) (snd kd)) (st_decls st).

Definition origin_constructor c := forall mask cb, allowed (ctor_params_name (xk_name c) mask) (Env.ConstantDecl cb).
Definition origin_recursor r := forall mask cb, allowed (kn_rec (xrec_name r) mask) (Env.ConstantDecl cb).
Definition origin_inductive i :=
 (forall mask mb, allowed (kn (xi_name i) mask) (Env.InductiveDecl mb)) /\
 (forall c, In c (xi_ctors i) -> origin_constructor c) /\
 (forall r, In r (xi_recs i) -> origin_recursor r).
Definition origin_quotient q := forall mask cb,
 allowed (kn (xq_name q) mask) (Env.ConstantDecl cb) /\ allowed (quot_cert_of (kn (xq_name q) mask)) (Env.ConstantDecl cb).

Lemma mutual_origins_add st key decl : mutual_origins st -> allowed key decl ->
 mutual_origins (add_global st key decl).
Proof.
 intros [global emitted] permitted. split; [|exact emitted].
 intros k d found. cbn [add_global st_globals] in found.
 apply find_add in found as [[same value]|old]; [now subst|eapply global;eassumption].
Qed.
Lemma mutual_origins_push st key decl : mutual_origins st -> allowed key decl ->
 mutual_origins (push st key decl).
Proof.
 intros valid permitted. split.
 - exact (proj1 (mutual_origins_add st key decl valid permitted)).
 - constructor; [exact permitted|exact (proj2 valid)].
Qed.
Lemma mutual_origins_add_constant st key cb : mutual_origins st -> allowed key (Env.ConstantDecl cb) ->
 mutual_origins (add_global st key (Env.ConstantDecl cb)).
Proof. apply mutual_origins_add. Qed.
Lemma mutual_origins_push_constant st key cb : mutual_origins st -> allowed key (Env.ConstantDecl cb) ->
 mutual_origins (push st key (Env.ConstantDecl cb)).
Proof. apply mutual_origins_push. Qed.
Lemma mutual_origins_add_inductive st name mask mb : mutual_origins st -> allowed (kn name mask) (Env.InductiveDecl mb) ->
 mutual_origins (add_global st (kn name mask) (Env.InductiveDecl mb)).
Proof. apply mutual_origins_add. Qed.
Lemma mutual_origins_push_inductive st name mask mb : mutual_origins st -> allowed (kn name mask) (Env.InductiveDecl mb) ->
 mutual_origins (push st (kn name mask) (Env.InductiveDecl mb)).
Proof. apply mutual_origins_push. Qed.
Lemma mutual_origins_busy st busy : mutual_origins st -> mutual_origins (set_busy st busy).
Proof. exact (fun h => h). Qed.
Lemma mutual_origins_done st done : mutual_origins st -> mutual_origins (set_done st done).
Proof. exact (fun h => h). Qed.

Lemma origin_combine_left {A B} xs ys (x:A) (y:B) : In (x,y) (combine xs ys) -> In x xs.
Proof. induction xs in ys |- *; destruct ys; cbn; [tauto|tauto|tauto|].
 intros [same|member]; [inversion same;now left|right;now apply IHxs in member]. Qed.
Lemma origin_combine_right {A B} xs ys (x:A) (y:B) : In (x,y) (combine xs ys) -> In y ys.
Proof. induction xs in ys |- *; destruct ys; cbn; [tauto|tauto|tauto|].
 intros [same|member]; [inversion same;now left|right;now apply IHxs in member]. Qed.
Lemma origin_filter_order {A} (predicate : A -> bool) xs x :
 In x (filter predicate xs ++ filter (fun y => negb (predicate y)) xs)%list -> In x xs.
Proof. intro member. apply in_app_or in member. destruct member;apply filter_In in H;tauto. Qed.
Lemma origin_recursive_key i mask rs (bodies : list (def term)) key (d : def term) cb :
 origin_inductive i -> incl rs (xi_recs i) ->
 In (key,d) (combine (map (fun r => kn_rec (xrec_name r) mask) rs) bodies) -> allowed key (Env.ConstantDecl cb).
Proof.
 intros permitted included member. apply origin_combine_left in member.
 apply in_map_iff in member as [r [<- present]].
 exact (proj2 (proj2 permitted) r (included r present) mask cb).
Qed.
Definition mutual_origins_pre (c : call) : Prop :=
 match c with
 | CTranslate st _ _ | CEnsure st _ _ | CImport st _ => mutual_origins st
 | _ => True
 end.
Definition mutual_origins_post (c : call) : cret c -> Prop :=
 match c as c return cret c -> Prop with
 | CTranslate _ _ _ => okQ (fun p => mutual_origins (snd p))
 | CEnsure _ _ _ | CImport _ _ => okQ mutual_origins
 | _ => fun _ => True
 end.
Local Abbreviation owp_origins := (@owp mutual_origins_pre mutual_origins_post).

Lemma mutual_origins_pure c : pure_call c -> mutual_origins_pre c.
Proof. now destruct c. Qed.

Lemma mutual_origins_pure_any {A} (o : M A) :
 (forall pre post, (forall c, pure_call c -> pre c) ->
   @owp pre post _ o (okQ (fun _ => True))) ->
 owp_origins o (okQ (fun _ => True)).
Proof. intro pure. apply pure. exact mutual_origins_pure. Qed.

Lemma mutual_origins_translate {A} st env e (k : term * istate -> M A) P :
 mutual_origins st ->
 (forall t st', mutual_origins st' -> owp_origins (k (t,st')) (okQ P)) ->
 owp_origins (mbind (translate st env e) k) (okQ P).
Proof.
 intros valid next. apply owp_mbind. cbn [translate owp mutual_origins_pre].
 split; [exact valid|]. intros [[t st']|err|err] h;
 cbn [mutual_origins_post okQ] in h |- *; auto.
Qed.

Lemma mutual_origins_annotated {A} st env e (k : term * istate -> M A) P :
 mutual_origins st ->
 (forall t st', mutual_origins st' -> owp_origins (k (t,st')) (okQ P)) ->
 owp_origins (mbind (translate_annotated st env e) k) (okQ P).
Proof.
 intros valid next. unfold translate_annotated.
 apply owp_mbind. eapply owp_mono with (Q := okQ (fun p : term * istate => mutual_origins (snd p))).
 2: { apply mutual_origins_translate; [exact valid|]. intros t st' ready.
      apply owp_mbind. eapply owp_mono.
      2: { unfold annotate. cbn [owp mutual_origins_pre].
           split; [exact I|]. intros v _. exact I. }
      intros [t'|err|err] h; cbn [okQ]; try exact I.
      apply owp_mret. exact ready. }
 intros [[t st']|err|err] h; cbn [okQ] in h |- *; auto.
Qed.

Lemma mutual_origins_smap {A B} (f : istate -> A -> M (B * istate)) st xs :
 mutual_origins st ->
 (forall st' x, mutual_origins st' -> In x xs ->
    owp_origins (f st' x) (okQ (fun p => mutual_origins (snd p)))) ->
 owp_origins (smap f st xs) (okQ (fun p => mutual_origins (snd p))).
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

Lemma mutual_origins_any_then {A B} (o : M A) (k : A -> M B) P :
 owp_origins o (fun _ => True) -> (forall a, owp_origins (k a) (okQ P)) ->
 owp_origins (mbind o k) (okQ P).
Proof.
 intros first next. apply owp_mbind. eapply owp_mono; [|exact first].
 intros [v|err|err] _; cbn [okQ]; auto.
Qed.

Lemma mutual_origins_sort g ctx ty : owp_origins (sort_of g ctx ty) (fun _ => True).
Proof. owp_triv. Qed.

Lemma mutual_origins_annotation g ctx ty : owp_origins (annotate g ctx ty) (fun _ => True).
Proof. owp_triv. Qed.

Lemma mutual_origins_lift {A} (r : ires A) : owp_origins (mlift r) (fun _ => True).
Proof. destruct r; exact I. Qed.

Lemma mutual_origins_ensure st name mask : mutual_origins st ->
 owp_origins (ensure st name mask) (okQ mutual_origins).
Proof.
 intro valid. cbn [ensure owp mutual_origins_pre]. split; [exact valid|].
 intros v done. exact done.
Qed.

Ltac origins_pure :=
 eapply mutual_origins_any_then;
 [first [apply mutual_origins_lift|apply mutual_origins_sort|apply mutual_origins_annotation]|];
 intros.

Lemma mutual_origins_constant st env uctx mask name c : (forall cb, allowed (kn name mask) (Env.ConstantDecl cb)) -> mutual_origins st ->
 owp_origins (build_constant st env uctx mask name c) (okQ mutual_origins).
Proof.
 intros permitted valid. unfold build_constant.
 apply mutual_origins_annotated; [exact valid|]. intros ty st1 ready.
 eapply mutual_origins_any_then.
 - destruct (xc_theorem c); owp_triv.
 - intros _. apply owp_mbind.
   eapply owp_mono with (Q := okQ (fun p : option term * istate => mutual_origins (snd p))).
   2: { destruct (xc_body c) as [e|].
        - apply mutual_origins_annotated; [exact ready|]. intros b st2 ready2.
          now apply owp_mret.
        - now apply owp_mret. }
   intros [[b st2]|err|err] ready2; cbn [okQ] in ready2 |- *; try exact I.
   origins_pure. apply owp_mret. apply mutual_origins_push_constant; [assumption|unfold origin_constructor, origin_recursor, origin_quotient in *; first [apply permitted|exact (proj1 (permitted mask _))|exact (proj2 (permitted mask _))]].
Qed.

Lemma mutual_origins_ctor env uctx mask key nparams params st c :
 origin_constructor c -> mutual_origins st ->
 owp_origins (build_ctor env uctx mask key nparams params st c)
     (okQ (fun p => mutual_origins (snd p))).
Proof.
 intros permitted valid. unfold build_ctor.
 apply mutual_origins_annotated; [exact valid|]. intros ty st1 ready.
 destruct negb; [exact I|]. apply owp_mbind.
 eapply owp_mono with (Q := okQ mutual_origins).
 2: { destruct existsb; [|now apply owp_mret].
      origins_pure. origins_pure. origins_pure. origins_pure.
      apply owp_mret. apply mutual_origins_push_constant; [assumption|unfold origin_constructor, origin_recursor, origin_quotient in *; first [apply permitted|exact (proj1 (permitted mask _))|exact (proj2 (permitted mask _))]]. }
 intros [st2|err|err] ready2; cbn [okQ] in ready2 |- *; try exact I.
 eapply mutual_origins_any_then; [apply mutual_origins_lift|]. intros renamed.
 destruct (products renamed) as [decls result].
 eapply mutual_origins_any_then; [apply mutual_origins_lift|]. intros fields.
 destruct negb; [exact I|]. destruct (deapp result) as [head args].
 eapply mutual_origins_any_then.
 - destruct head; try exact I. destruct eq_inductive; exact I.
 - intros _. origins_pure. now apply owp_mret.
Qed.

Lemma mutual_origins_indexed_ctor env uctx mask owner member nparams params st c :
 origin_constructor c -> mutual_origins st ->
 owp_origins (mutual_build_ctor env uctx mask owner member nparams params st c)
     (okQ (fun p => mutual_origins (snd p))).
Proof.
 intros permitted valid. unfold mutual_build_ctor.
 apply mutual_origins_annotated; [exact valid|]. intros ty st1 ready.
 destruct negb; [exact I|]. apply owp_mbind.
 eapply owp_mono with (Q := okQ mutual_origins).
 2: { destruct existsb; [|now apply owp_mret].
      origins_pure. origins_pure. origins_pure. origins_pure.
      apply owp_mret. apply mutual_origins_push_constant; [assumption|unfold origin_constructor, origin_recursor, origin_quotient in *; first [apply permitted|exact (proj1 (permitted mask _))|exact (proj2 (permitted mask _))]]. }
 intros [st2|err|err] ready2; cbn [okQ] in ready2 |- *; try exact I.
 eapply mutual_origins_any_then; [apply mutual_origins_lift|]. intros renamed.
 destruct (products renamed) as [decls result].
 eapply mutual_origins_any_then; [apply mutual_origins_lift|]. intros fields.
 destruct negb; [exact I|]. destruct (deapp result) as [head args].
 eapply mutual_origins_any_then.
 - destruct head; try exact I. destruct eq_inductive; exact I.
 - intros _. origins_pure. now apply owp_mret.
Qed.

Lemma mutual_origins_smap2 {A B C} (f : istate -> A -> B -> M (C * istate)) st xs ys :
 mutual_origins st ->
 (forall st' x y, mutual_origins st' -> In x xs ->
    owp_origins (f st' x y) (okQ (fun p => mutual_origins (snd p)))) ->
 owp_origins (smap2 f st xs ys) (okQ (fun p => mutual_origins (snd p))).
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

Lemma mutual_origins_bind_smap {A B C} (f : istate -> A -> M (B * istate)) st xs
 (k : list B * istate -> M C) P :
 mutual_origins st ->
 (forall st' x, mutual_origins st' -> In x xs ->
    owp_origins (f st' x) (okQ (fun p => mutual_origins (snd p)))) ->
 (forall vs st', mutual_origins st' -> owp_origins (k (vs,st')) (okQ P)) ->
 owp_origins (mbind (smap f st xs) k) (okQ P).
Proof.
 intros valid actions next. apply owp_mbind. eapply owp_mono.
 2: { apply mutual_origins_smap; eassumption. }
 intros [[vs st']|err|err] ready; cbn [okQ] in ready |- *; eauto.
Qed.

Lemma mutual_origins_bind_smap2 {A B C D} (f : istate -> A -> B -> M (C * istate)) st xs ys
 (k : list C * istate -> M D) P :
 mutual_origins st ->
 (forall st' x y, mutual_origins st' -> In x xs ->
    owp_origins (f st' x y) (okQ (fun p => mutual_origins (snd p)))) ->
 (forall vs st', mutual_origins st' -> owp_origins (k (vs,st')) (okQ P)) ->
 owp_origins (mbind (smap2 f st xs ys) k) (okQ P).
Proof.
 intros valid actions next. apply owp_mbind. eapply owp_mono.
 2: { apply mutual_origins_smap2; eassumption. }
 intros [[vs st']|err|err] ready; cbn [okQ] in ready |- *; eauto.
Qed.

Lemma mutual_origins_arities st env first members : mutual_origins st ->
 owp_origins (mutual_build_arities st env first members)
  (okQ (fun p => mutual_origins (snd p))).
Proof.
 intro valid. unfold mutual_build_arities.
 apply mutual_origins_annotated; [exact valid|]. intros ty st1 ready.
 apply mutual_origins_bind_smap; [exact ready| |].
 - intros st2 i ready2 member. cbn beta.
   destruct negb; [exact I|].
   apply mutual_origins_annotated; [exact ready2|]. intros ty' st3 ready3.
   destruct (products ty') as [decls result]. destruct negb; [exact I|].
   origins_pure. origins_pure.
   destruct result; cbn [mret mreject owp okQ]; try exact I. exact ready3.
 - intros bodies st2 ready2. now apply owp_mret.
Qed.

Lemma mutual_origins_block st env uctx mask first members :
 mutual_origins st -> origin_inductive first -> Forall origin_inductive members ->
 owp_origins (mutual_build_inductive st env uctx mask first members) (okQ mutual_origins).
Proof.
 intros valid named members_allowed. unfold mutual_build_inductive.
 apply owp_mbind.
 eapply owp_mono with (Q := okQ (fun p : (list Env.one_inductive_body * Env.context) * istate => mutual_origins (snd p))).
 2: { apply mutual_origins_arities. exact valid. }
 intros [[[bodies params] st1]|err|err] ready; cbn [okQ] in ready |- *; try exact I.
 apply mutual_origins_bind_smap2.
 - apply mutual_origins_add_inductive; [assumption|apply (proj1 named)].
 - intros st2 [j i] body ready2 member_in. cbn beta.
   pose proof (origin_combine_right _ _ _ _ member_in) as member_source.
   pose proof (proj1 (Forall_forall _ _) members_allowed i member_source) as permit_i.
   apply mutual_origins_bind_smap; [exact ready2| |].
   + intros st3 c ready3 member. apply mutual_origins_indexed_ctor; [apply (proj1 (proj2 permit_i));exact member|exact ready3].
   + intros ctors st3 ready3. now apply owp_mret.
 - intros finished st2 ready2. destruct negb; [exact I|]. apply owp_mret.
   apply mutual_origins_push_inductive; [assumption|apply (proj1 named)].
Qed.

Lemma mutual_origins_bind_ensure {A} st name mask (k : istate -> M A) P :
 mutual_origins st ->
 (forall st', mutual_origins st' -> owp_origins (k st') (okQ P)) ->
 owp_origins (mbind (ensure st name mask) k) (okQ P).
Proof.
 intros ready next. apply owp_mbind. eapply owp_mono.
 2: { now apply mutual_origins_ensure. }
 intros [st'|err|err] valid; cbn [okQ] in valid |- *; auto.
Qed.

Lemma mutual_origins_reference syms st name us : mutual_origins st ->
 owp_origins (reference syms st name us) (okQ (fun p => mutual_origins (snd p))).
Proof.
 intro ready. unfold reference. origins_pure.
 destruct Nat.ltb; [exact I|]. destruct negb; [exact I|]. origins_pure.
 apply mutual_origins_bind_ensure; [exact ready|]. intros st' valid.
 now apply owp_mret.
Qed.

Lemma mutual_origins_bind_reference {A} syms st name us (k : term * istate -> M A) P :
 mutual_origins st ->
 (forall t st', mutual_origins st' -> owp_origins (k (t,st')) (okQ P)) ->
 owp_origins (mbind (reference syms st name us) k) (okQ P).
Proof.
 intros ready next. apply owp_mbind. eapply owp_mono.
 2: { now apply mutual_origins_reference. }
 intros [[t st']|err|err] valid; cbn [okQ] in valid |- *; auto.
Qed.

Lemma mutual_origins_translate_step syms st env e : mutual_origins st ->
 owp_origins (step_translate syms st env e) (okQ (fun p => mutual_origins (snd p))).
Proof.
 intro valid. destruct e; cbn [step_translate].
 - now apply owp_mret.
 - origins_pure. now apply owp_mret.
 - origins_pure. now apply mutual_origins_reference.
 - apply mutual_origins_translate; [exact valid|]. intros t st1 ready.
   apply mutual_origins_translate; [exact ready|]. intros u st2 ready2. now apply owp_mret.
 - apply mutual_origins_translate; [exact valid|]. intros t st1 ready.
   apply mutual_origins_translate; [exact ready|]. intros u st2 ready2. now apply owp_mret.
 - apply mutual_origins_translate; [exact valid|]. intros t st1 ready.
   apply mutual_origins_translate; [exact ready|]. intros u st2 ready2. now apply owp_mret.
 - apply mutual_origins_translate; [exact valid|]. intros t st1 ready.
   apply mutual_origins_translate; [exact ready|]. intros u st2 ready2.
   apply mutual_origins_translate; [exact ready2|]. intros b st3 ready3. now apply owp_mret.
 - apply mutual_origins_translate; [exact valid|]. intros t st1 ready. now apply owp_mret.
 - destruct (parse_decimal s) as [n|]; [|exact I]. destruct N.ltb; [exact I|].
   apply mutual_origins_bind_reference; [exact valid|]. intros z st1 ready.
   apply mutual_origins_bind_reference; [exact ready|]. intros succ st2 ready2. now apply owp_mret.
 - exact I.
Qed.

Lemma mutual_origins_done_fold {A} (update : istate -> A -> KernameSet.t) xs st :
 mutual_origins st ->
 mutual_origins (fold_left (fun state x => set_done state (update state x)) xs st).
Proof. intro ready. induction xs in st,ready |- *; cbn; auto. Qed.

Lemma mutual_origins_inductive st env uctx mask i :
 mutual_origins st -> origin_inductive i ->
 owp_origins (build_inductive st env uctx mask i) (okQ mutual_origins).
Proof.
 intros ready named. unfold build_inductive.
 apply mutual_origins_annotated; [exact ready|]. intros ty st1 valid.
 destruct (products ty) as [decls result]. destruct negb; [exact I|].
 eapply mutual_origins_any_then; [destruct result; exact I|]. intros s.
 origins_pure. origins_pure.
 apply mutual_origins_bind_smap.
 - apply mutual_origins_add_inductive; [assumption|apply (proj1 named)].
 - intros st2 c valid2 member. apply mutual_origins_ctor; [apply (proj1 (proj2 named));exact member|exact valid2].
 - intros ctors st2 valid2. apply owp_mret. apply mutual_origins_done_fold.
   apply mutual_origins_push_inductive; [assumption|apply (proj1 named)].
Qed.

Lemma mutual_origins_signature env uctx mask st r : origin_recursor r -> mutual_origins st ->
 owp_origins (nested_rec_signature env uctx mask st r)
     (okQ (fun p => mutual_origins (snd p))).
Proof.
 intros permitted ready. unfold nested_rec_signature. destruct negb; [exact I|].
 apply mutual_origins_annotated; [exact ready|]. intros ty st1 valid.
 origins_pure. apply owp_mret. apply mutual_origins_add_constant; [assumption|apply permitted].
Qed.

Lemma mutual_origins_rec_body i env st r ty : mutual_origins st ->
 owp_origins (nested_rec_body i env st r ty) (okQ (fun p => mutual_origins (snd p))).
Proof.
 intro ready. unfold nested_rec_body. destruct (products ty) as [decls result].
 destruct negb; [exact I|]. origins_pure.
 eapply mutual_origins_any_then.
 - unfold whnf. cbn [owp mutual_origins_pre]. split; [exact I|]. intros v _. exact I.
 - intros major. destruct (deapp major) as [head args].
   eapply mutual_origins_any_then; [destruct head; exact I|]. intros [ii iu].
   eapply mutual_origins_any_then; [apply mutual_origins_lift|]. intros [mb ib].
   destruct orb; [exact I|]. destruct (deapp result) as [motive ignored].
   apply mutual_origins_bind_smap; [exact ready| |].
   + intros st1 cd valid member. cbn beta.
     eapply mutual_origins_any_then.
     * repeat match goal with |- context[match ?x with _ => _ end] => destruct x end; exact I.
     * intros rule. destruct negb; [exact I|].
       apply mutual_origins_translate; [exact valid|]. intros rhs st2 valid2.
       now apply owp_mret.
   + intros branches st1 valid. origins_pure. now apply owp_mret.
Qed.

Lemma mutual_origins_native_recursors st env uctx mask i : origin_inductive i -> mutual_origins st ->
 owp_origins (build_mutual_recursors st env uctx mask i) (okQ mutual_origins).
Proof.
 intros permitted ready. unfold build_mutual_recursors.
 apply mutual_origins_bind_smap; [exact ready| |].
 - intros st1 r valid member. apply mutual_origins_signature; [apply (proj2 (proj2 permitted)); eapply origin_filter_order;exact member|exact valid].
 - intros types st1 valid.
   apply mutual_origins_bind_smap2; [exact valid| |].
   + intros st2 r ty valid2 member. now apply mutual_origins_rec_body.
   + intros bodies st2 valid2. origins_pure. destruct existsb; [exact I|].
     apply mutual_origins_bind_smap; [exact valid2| |].
     * intros st3 [j [key definition]] valid3 member. cbn beta.
       origins_pure. origins_pure. apply owp_mret.
       apply mutual_origins_push_constant; [exact valid3|].
       eapply origin_recursive_key; [exact permitted|intros r present;now apply origin_filter_order in present|].
       exact (origin_combine_right _ _ _ _ member).
     * intros ignored st3 valid3. now apply owp_mret.
Qed.

Lemma mutual_origins_nested_recursors st env uctx mask i : origin_inductive i -> mutual_origins st ->
 owp_origins (build_nested_recursors st env uctx mask i) (okQ mutual_origins).
Proof.
 intros permitted ready. unfold build_nested_recursors.
 apply mutual_origins_bind_smap; [exact ready| |].
 - intros st1 r valid member. apply mutual_origins_signature; [apply (proj2 (proj2 permitted)); eapply origin_filter_order;exact member|exact valid].
 - intros types st1 valid.
   apply mutual_origins_bind_smap2; [exact valid| |].
   + intros st2 r ty valid2 member. now apply mutual_origins_rec_body.
   + intros bodies st2 valid2. origins_pure. destruct existsb; [exact I|].
     apply mutual_origins_bind_smap; [exact valid2| |].
     * intros st3 [key definition] valid3 member. cbn beta.
       origins_pure. origins_pure. origins_pure. apply owp_mret.
       apply mutual_origins_push_constant; [exact valid3|].
       eapply origin_recursive_key; [exact permitted|intros r present;now apply origin_filter_order in present|exact member].
     * intros ignored st3 valid3. now apply owp_mret.
Qed.

Lemma mutual_origins_recursor syms st env uctx mask i r : origin_recursor r -> mutual_origins st ->
 owp_origins (build_recursor syms st env uctx mask i r) (okQ mutual_origins).
Proof.
 intros permitted ready. unfold build_recursor. destruct orb; [exact I|]. origins_pure.
 apply mutual_origins_bind_reference; [exact ready|]. intros it st1 valid.
 eapply mutual_origins_any_then; [destruct it; exact I|]. intros [ii iu].
 eapply mutual_origins_any_then; [apply mutual_origins_lift|]. intros [mb ib].
 apply mutual_origins_annotated; [exact valid|]. intros ty st2 valid2.
 destruct (products ty) as [decls result]. destruct negb; [exact I|]. origins_pure.
 apply mutual_origins_bind_smap2.
 - apply mutual_origins_add_constant; [assumption|apply permitted].
 - intros st3 c cd valid3 member. cbn beta.
   eapply mutual_origins_any_then.
   + repeat match goal with |- context[match ?x with _ => _ end] => destruct x end; exact I.
   + intros rule. destruct negb; [exact I|].
     apply mutual_origins_translate; [exact valid3|]. intros rhs st4 valid4.
     now apply owp_mret.
 - intros branches st3 valid3. origins_pure. origins_pure. origins_pure.
   apply owp_mret. apply mutual_origins_push_constant; [assumption|unfold origin_constructor, origin_recursor, origin_quotient in *; first [apply permitted|exact (proj1 (permitted mask _))|exact (proj2 (permitted mask _))]].
Qed.

Lemma mutual_origins_references syms st refs : mutual_origins st ->
 owp_origins (reference_all syms st refs) (okQ mutual_origins).
Proof.
 intro ready. induction refs as [|[name us] refs IH] in st,ready |- *;
 cbn [reference_all]; [now apply owp_mret|].
 apply mutual_origins_bind_reference; [exact ready|]. intros t st1 valid.
 now apply IH.
Qed.

Lemma mutual_origins_quotient syms st env uctx mask q : origin_quotient q -> mutual_origins st ->
 owp_origins (build_quotient syms st env uctx mask q) (okQ mutual_origins).
Proof.
 intros permitted ready. unfold build_quotient. apply owp_mbind. eapply owp_mono.
 2: { now apply mutual_origins_references. }
 intros [st1|err|err] valid; cbn [okQ] in valid |- *; try exact I.
 origins_pure. apply owp_mbind.
 eapply owp_mono with (Q := okQ (fun p : universes_decl * istate => mutual_origins (snd p))).
 2: { destruct N.eqb.
      - apply owp_mret. apply mutual_origins_push_constant; [assumption|unfold origin_constructor, origin_recursor, origin_quotient in *; first [apply permitted|exact (proj1 (permitted mask _))|exact (proj2 (permitted mask _))]].
      - eapply mutual_origins_any_then; [apply mutual_origins_lift|]. intros [ty body].
        origins_pure. origins_pure. origins_pure.
        apply owp_mret. apply mutual_origins_push_constant; [assumption|unfold origin_constructor, origin_recursor, origin_quotient in *; first [apply permitted|exact (proj1 (permitted mask _))|exact (proj2 (permitted mask _))]]. }
 intros [[uc st2]|err|err] valid2; cbn [okQ] in valid2 |- *; try exact I.
 apply mutual_origins_annotated; [exact valid2|]. intros claimed st3 valid3.
 origins_pure. apply owp_mret. apply mutual_origins_push_constant; [assumption|unfold origin_constructor, origin_recursor, origin_quotient in *; first [apply permitted|exact (proj1 (permitted mask _))|exact (proj2 (permitted mask _))]].
Qed.

Lemma mutual_origins_state_bind {A} (o : M istate) (k : istate -> M A) P :
 owp_origins o (okQ mutual_origins) ->
 (forall st, mutual_origins st -> owp_origins (k st) (okQ P)) ->
 owp_origins (mbind o k) (okQ P).
Proof.
 intros action next. apply owp_mbind. eapply owp_mono; [|exact action].
 intros [st|err|err] ready; cbn [okQ] in ready |- *; auto.
Qed.


Definition mutual_origins_symbols syms := forall name sym,
 symbol_of syms name = IOk sym ->
 match sym with
 | SymC _ => forall mask cb, allowed (kn name mask) (Env.ConstantDecl cb)
 | SymI i | SymK i _ => origin_inductive i
 | SymR i r => origin_inductive i /\ origin_recursor r
 | SymQ q => origin_quotient q
 end.
Definition mutual_origins_groups groups := forall name members,
 mutual_group_for groups name = Some members -> Forall origin_inductive members.

Lemma origin_group_first groups name members first :
 mutual_origins_groups groups -> mutual_group_for groups name = Some members ->
 nth_i members 0 = IOk first -> origin_inductive first.
Proof.
 intros scoped found selected. pose proof (scoped name members found) as all.
 apply nth_i_nth in selected. apply (proj1 (Forall_forall _ _) all first).
 now apply nth_error_In with (n:=0).
Qed.

Lemma origin_combined_recursors first members :
 origin_inductive first -> Forall origin_inductive members ->
 origin_inductive (mutual_with_recs first (flat_map xi_recs members)).
Proof.
 intros [own [constructors recursors]] ready. split; [exact own|]. split; [exact constructors|].
 intros r member. apply in_flat_map in member as [i [present member]].
 exact (proj2 (proj2 (proj1 (Forall_forall _ _) ready i present)) r member).
Qed.
Lemma mutual_origins_ordinary_ensure syms st name mask :
 mutual_origins_symbols syms -> mutual_origins st ->
 owp_origins (step_ensure syms st name mask) (okQ mutual_origins).
Proof.
 intros names ready. unfold step_ensure.
 destruct KernameSet.mem; [now apply owp_mret|].
 destruct (symbol_of syms name) as [sym|err|err] eqn:found;
 cbn [mlift mbind orec_bind]; try exact I.
 pose proof (names name sym found) as permitted. destruct sym; cbn in permitted; try (now apply mutual_origins_ensure).
 all: destruct KernameSet.mem;
 [destruct KernameMap.mem; [now apply owp_mret|exact I]|].
 all: match goal with |- context[universe_context ?us ?m] =>
 destruct (universe_context us m) as [[env uc]|err|err]
 end; cbn [mlift mbind orec_bind]; try exact I.
 all: eapply mutual_origins_state_bind;
 [first [apply mutual_origins_constant; [apply permitted|exact ready]|
         apply mutual_origins_inductive; [exact ready|exact permitted]|
         apply mutual_origins_recursor; [exact (proj2 permitted)|exact ready]|
         apply mutual_origins_quotient; [exact permitted|exact ready]]|
  intros st1 valid; now apply owp_mret].
Qed.

Lemma mutual_origins_nested_ensure syms st name mask :
 mutual_origins_symbols syms -> mutual_origins st ->
 owp_origins (step_nested_ensure syms st name mask) (okQ mutual_origins).
Proof.
 intros names ready. unfold step_nested_ensure.
 destruct (symbol_of syms name) as [sym|err|err] eqn:found;
 try (now apply mutual_origins_ordinary_ensure).
 pose proof (names name sym found) as permitted. destruct sym; cbn in permitted; try (now apply mutual_origins_ordinary_ensure).
 destruct ordinary_inductive_recursors; [now apply mutual_origins_ordinary_ensure|].
 destruct KernameSet.mem; [now apply owp_mret|].
 destruct KernameSet.mem;
 [destruct KernameMap.mem; [now apply owp_mret|exact I]|].
 eapply mutual_origins_any_then; [apply mutual_origins_lift|]. intros [env uc].
 apply mutual_origins_nested_recursors; [exact (proj1 permitted)|exact ready].
Qed.

Lemma mutual_origins_grouped_ensure syms groups st name mask :
 mutual_origins_symbols syms -> mutual_origins_groups groups -> mutual_origins st ->
 owp_origins (mutual_ensure syms groups st name mask) (okQ mutual_origins).
Proof.
 intros names grouped ready. unfold mutual_ensure.
 destruct (symbol_of syms name) as [sym|err|err] eqn:found;
 cbn [mlift mbind orec_bind]; try exact I.
 pose proof (names name sym found) as permitted. destruct sym; cbn in permitted; cbn beta iota zeta;
 try (now apply mutual_origins_nested_ensure);
 match goal with |- context[mutual_group_for groups ?name] =>
   destruct (mutual_group_for groups name) as [members|] eqn:group_found
 end; try (now apply mutual_origins_nested_ensure).
 all: destruct KernameSet.mem; [now apply owp_mret|].
 all: destruct (nth_i members 0) as [first|err|err] eqn:first_found;
 cbn [mlift mbind orec_bind]; try exact I.
 all: destruct KernameSet.mem;
 [destruct KernameMap.mem; [now apply owp_mret|exact I]|].
 all: match goal with |- context[universe_context ?us ?m] =>
 destruct (universe_context us m) as [[env uc]|err|err]
 end; cbn [mlift mbind orec_bind]; try exact I.
 all: first [
 change (owp_origins (build_mutual_recursors st env uc mask
   (mutual_with_recs first (flat_map xi_recs members))) (okQ mutual_origins));
 apply mutual_origins_native_recursors; [apply origin_combined_recursors;
   [eapply origin_group_first; eassumption|eapply grouped; exact group_found]|exact ready]|
 change (owp_origins (mutual_build_inductive st env uc mask first members) (okQ mutual_origins));
 apply mutual_origins_block; [exact ready|eapply origin_group_first;eassumption|eapply grouped;exact group_found]].
Qed.

Lemma mutual_origins_mutual_reference syms groups st env name us : mutual_origins st ->
 owp_origins (mutual_reference syms groups st env name us) (okQ (fun p => mutual_origins (snd p))).
Proof.
 intro ready. unfold mutual_reference. origins_pure.
 destruct a; cbn beta iota zeta; try (now apply mutual_origins_translate_step);
 match goal with |- context[mutual_group_for ?gs ?key] =>
   destruct (mutual_group_for gs key)
 end; try (now apply mutual_origins_translate_step).
 all: origins_pure; origins_pure; origins_pure.
 all: match goal with |- context[if ?test then _ else _] => destruct test end; [exact I|].
 all: origins_pure; apply mutual_origins_bind_ensure; [exact ready|];
 intros st1 valid; now apply owp_mret.
Qed.

Lemma mutual_origins_initial st name univs : mutual_origins st ->
 owp_origins (initial st name univs) (okQ mutual_origins).
Proof.
 intro ready. unfold initial. destruct Nat.ltb; [exact I|now apply mutual_origins_ensure].
Qed.

Lemma mutual_origins_fold {A} (f : istate -> A -> M istate) xs m :
 (forall st x, mutual_origins st -> owp_origins (f st x) (okQ mutual_origins)) ->
 owp_origins m (okQ mutual_origins) ->
 owp_origins (fold_left (fun action x => mbind action (fun st => f st x)) xs m) (okQ mutual_origins).
Proof.
 intros actions ready. induction xs as [|x xs IH] in m,ready |- *; cbn [fold_left]; auto.
 apply IH. eapply mutual_origins_state_bind; eauto.
Qed.

Lemma mutual_origins_import_step st ds : mutual_origins st ->
 owp_origins (step_import st ds) (okQ mutual_origins).
Proof.
 intro ready. induction ds as [|d ds IH] in st,ready |- *; cbn [step_import];
 [now apply owp_mret|].
 destruct d; eapply mutual_origins_state_bind;
 [now apply mutual_origins_initial|intros st1 valid; now apply IH|
  now apply mutual_origins_initial|intros st1 valid|
  now apply mutual_origins_initial|intros st1 valid; now apply IH].
 eapply mutual_origins_state_bind.
 - apply mutual_origins_fold.
   + intros st2 r valid2. now apply mutual_origins_initial.
   + now apply owp_mret.
 - intros st2 valid2. now apply IH.
Qed.

Theorem mutual_origins_funind syms groups :
 mutual_origins_symbols syms -> mutual_origins_groups groups ->
 funind (mutual_step syms groups) mutual_origins_pre mutual_origins_post.
Proof.
 intros names grouped c valid. apply owp_ind_step. destruct c;
 cbn [mutual_step step_nested step mutual_origins_pre mutual_origins_post] in valid |- *.
 - eapply owp_mono; [intros _ _; exact I|]. apply owp_whnf_any. exact mutual_origins_pure.
 - eapply owp_mono; [intros _ _; exact I|]. apply owp_infer_any. exact mutual_origins_pure.
 - eapply owp_mono; [intros _ _; exact I|]. apply owp_annotate_any. exact mutual_origins_pure.
 - eapply owp_mono; [intros _ _; exact I|]. apply owp_project_any. exact mutual_origins_pure.
 - destruct e; try (now apply mutual_origins_translate_step).
   now apply mutual_origins_mutual_reference.
 - now apply mutual_origins_grouped_ensure.
 - now apply mutual_origins_import_step.
Qed.

Theorem mutual_origins_graph syms groups c result :
 mutual_origins_symbols syms -> mutual_origins_groups groups ->
 graph (mutual_step syms groups) c result -> mutual_origins_pre c ->
 mutual_origins_post c result.
Proof.
 intros names grouped executed ready.
 exact (funind_graph _ _ _ _ _ (mutual_origins_funind syms groups names grouped) ready executed).
Qed.

Lemma mutual_origins_init : mutual_origins st_init.
Proof. split; [intros key decl found;now apply find_empty in found|constructor]. Qed.

Corollary mutual_origins_translate_graph syms groups st env e t st' :
 mutual_origins_symbols syms -> mutual_origins_groups groups -> mutual_origins st ->
 graph (mutual_step syms groups) (CTranslate st env e) (IOk (t,st')) ->
 mutual_origins st'.
Proof.
 intros names grouped ready executed.
 exact (mutual_origins_graph syms groups _ _ names grouped executed ready).
Qed.

Corollary mutual_origins_import_graph syms groups st ds st' :
 mutual_origins_symbols syms -> mutual_origins_groups groups -> mutual_origins st ->
 graph (mutual_step syms groups) (CImport st ds) (IOk st') -> mutual_origins st'.
Proof.
 intros names grouped ready executed.
 exact (mutual_origins_graph syms groups _ _ names grouped executed ready).
Qed.


End Provenance.

(** The permitted keys are now instantiated solely from the resolved source,
    not from the generated state or an assumed output-origin certificate. *)
Definition mutual_source_kind (source : xdecl) (target : Env.global_decl) : Prop :=
 match source,target with
 | XDInd _,Env.InductiveDecl _ => True
 | XDConst _,Env.ConstantDecl _ | XDQuot _,Env.ConstantDecl _ => True
 | _,_ => False
 end.
Inductive mutual_source_origin (ds : list xdecl) : kername -> Env.global_decl -> Prop :=
| MutualOriginDeclaration d mask target : In d ds -> mutual_source_kind d target ->
    mutual_source_origin ds (kn (LeanNorm.xdecl_name d) mask) target
| MutualOriginParameters i c mask cb : In (XDInd i) ds -> In c (xi_ctors i) ->
    mutual_source_origin ds (ctor_params_name (xk_name c) mask) (Env.ConstantDecl cb)
| MutualOriginRecursor i r mask cb : In (XDInd i) ds -> In r (xi_recs i) ->
    mutual_source_origin ds (kn_rec (xrec_name r) mask) (Env.ConstantDecl cb)
| MutualOriginQuotient q mask cb : In (XDQuot q) ds ->
    mutual_source_origin ds (quot_cert_of (kn (xq_name q) mask)) (Env.ConstantDecl cb).

Lemma mutual_source_origin_inductive ds i : In (XDInd i) ds ->
 origin_inductive (mutual_source_origin ds) i.
Proof.
 intro present. split.
 - intros mask mb. exact (MutualOriginDeclaration ds (XDInd i) mask (Env.InductiveDecl mb) present I).
 - split.
   + intros c member mask cb. exact (MutualOriginParameters ds i c mask cb present member).
   + intros r member mask cb. exact (MutualOriginRecursor ds i r mask cb present member).
Qed.

Lemma mutual_source_origin_symbols ds :
 mutual_origins_symbols (mutual_source_origin ds) (symbol_table ds).
Proof.
 intros name sym found. unfold symbol_of in found.
 destruct (KernameMap.find (name_key name) (symbol_table ds)) as [actual|] eqn:lookup;
 [|discriminate]. injection found as <-.
 pose proof (symbol_table_find _ _ _ lookup) as owned.
 destruct actual as [c|i|i j|i r|q]; cbn in owned |- *.
 - destruct owned as [present same]. intros mask cb.
   apply (f_equal snd) in same. cbn [name_key snd] in same. unfold kn. rewrite same.
   exact (MutualOriginDeclaration ds (XDConst c) mask (Env.ConstantDecl cb) present I).
 - apply mutual_source_origin_inductive. exact (proj1 owned).
 - apply mutual_source_origin_inductive. exact (proj1 owned).
 - destruct owned as [present [member same]]. split.
   + now apply mutual_source_origin_inductive.
   + intros mask cb. exact (MutualOriginRecursor ds i r mask cb present member).
 - destruct owned as [present same]. intros mask cb. split.
   + exact (MutualOriginDeclaration ds (XDQuot q) mask (Env.ConstantDecl cb) present I).
   + exact (MutualOriginQuotient ds q mask cb present).
Qed.

Lemma mutual_source_origin_groups lines resolved groups :
 mutual_resolve_lines rs_init [] lines = IOk (resolved,groups) ->
 mutual_origins_groups (mutual_source_origin (List.rev (rs_decls resolved))) groups.
Proof.
 intros resolution name members selected. apply List.find_some in selected as [present _].
 apply Forall_forall. intros i member. apply mutual_source_origin_inductive.
 apply <- in_rev. rewrite List.rev_involutive. eapply mutual_resolved_group_member; eassumption.
Qed.

Theorem mutual_import_source_origins f raw :
 import_lean_mutual f ↦ ImportOk raw ->
 exists resolved groups st,
 mutual_resolve_lines rs_init [] (lf_lines f) = IOk (resolved,groups) /\
 graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
   (CImport st_init (List.rev (rs_decls resolved))) (IOk st) /\
 raw.(Env.declarations) = st_decls st /\
 (forall key decl, KernameMap.find key (st_globals st) = Some decl ->
    mutual_source_origin (List.rev (rs_decls resolved)) key decl) /\
 Forall (fun kd => mutual_source_origin (List.rev (rs_decls resolved)) (fst kd) (snd kd)) raw.(Env.declarations).
Proof.
 intro executed. destruct (mutual_import_execution _ _ executed)
   as [resolved [groups [st [retro [resolution [trace output]]]]]].
 pose proof (mutual_origins_import_graph
   (mutual_source_origin (List.rev (rs_decls resolved))) _ _ _ _ _
   (mutual_source_origin_symbols _) (mutual_source_origin_groups _ _ _ resolution)
   (mutual_origins_init _) trace) as [globals declarations].
 exists resolved,groups,st. split; [exact resolution|]. split; [exact trace|].
 rewrite output. cbn [Env.declarations]. split; [reflexivity|]. now split.
Qed.

(** Unlike key-only provenance, this consequence identifies a source inductive
    for an actual generated inductive declaration.  It makes no claim about
    the arity, constructor types, or value of that declaration. *)
Lemma mutual_inductive_origin ds key mb :
 mutual_source_origin ds key (Env.InductiveDecl mb) ->
 exists i mask, In (XDInd i) ds /\ key = kn (xi_name i) mask.
Proof.
 intro origin. inversion origin; subst.
 destruct d; cbn [mutual_source_kind] in *; try contradiction.
 eexists _,_. split; [eassumption|reflexivity].
Qed.

Corollary mutual_import_no_foreign_inductive f raw :
 import_lean_mutual f ↦ ImportOk raw ->
 exists resolved groups,
 mutual_resolve_lines rs_init [] (lf_lines f) = IOk (resolved,groups) /\
 (forall key mb, In (key,Env.InductiveDecl mb) raw.(Env.declarations) ->
    exists i mask, In (XDInd i) (List.rev (rs_decls resolved)) /\
      key = kn (xi_name i) mask).
Proof.
 intro imported. destruct (mutual_import_source_origins _ _ imported)
   as [resolved [groups [st [resolution [trace [output [globals emitted]]]]]]].
 exists resolved,groups. split; [exact resolution|].
 intros key mb present. apply (mutual_inductive_origin _ key mb).
 exact (proj1 (Forall_forall _ _) emitted (key,Env.InductiveDecl mb) present).
Qed.

Lemma mutual_constant_origin_rebuild ds key cb cb' :
 mutual_source_origin ds key (Env.ConstantDecl cb) ->
 mutual_source_origin ds key (Env.ConstantDecl cb').
Proof.
 intro origin. inversion origin; subst.
 - eapply MutualOriginDeclaration; [eassumption|].
   destruct d; cbn [mutual_source_kind] in *; tauto.
 - eapply MutualOriginParameters; eassumption.
 - eapply MutualOriginRecursor; eassumption.
 - eapply MutualOriginQuotient; eassumption.
Qed.

Lemma mutual_inductive_origin_rebuild ds key mb mb' :
 mutual_source_origin ds key (Env.InductiveDecl mb) ->
 mutual_source_origin ds key (Env.InductiveDecl mb').
Proof.
 intro origin. destruct (mutual_inductive_origin _ _ _ origin) as [i [mask [present ->]]].
 exact (MutualOriginDeclaration ds (XDInd i) mask (Env.InductiveDecl mb') present I).
Qed.
