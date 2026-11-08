(* Distributed under the terms of the MIT license. *)
(** Import-wide namespace preservation, including temporary arities and native
    mutual recursor construction. The source naming restriction is computable;
    it is the existing non-Quot condition on inductives, not an assumption of
    generated typing or semantics. Other state-classification and read-back
    invariants remain separate. *)
From Stdlib Require Import List NArith Bool Lia.
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import LeanAst LeanQuotient LeanTranslate LeanTranslateRun LeanMutualTranslate LeanBackInj LeanMutualTranslateRun.
Import ListNotations.
Local Open Scope bs_scope.
Local Open Scope ires_scope.

Definition mutual_namespace (st : istate) := genv_ok (st_globals st).

Lemma mutual_namespace_add_constant st key cb : mutual_namespace st ->
 mutual_namespace (add_global st key (Env.ConstantDecl cb)).
Proof.
 intros valid k mb found. cbn [st_globals add_global] in found.
 apply find_add in found as [[same impossible]|found]; [discriminate|].
 now apply valid with (mb := mb).
Qed.

Lemma mutual_namespace_add_inductive st name mask mb :
 mutual_namespace st -> name <> quot_name ->
 mutual_namespace (add_global st (kn name mask) (Env.InductiveDecl mb)).
Proof.
 intros valid different key body found. cbn [st_globals add_global] in found.
 apply find_add in found as [[same declaration]|found].
 - subst key. exists name,mask. split; [reflexivity|]. now apply quot_kn_ne.
 - now apply valid with (mb := body).
Qed.

Lemma mutual_namespace_push_constant st key cb : mutual_namespace st ->
 mutual_namespace (push st key (Env.ConstantDecl cb)).
Proof. apply mutual_namespace_add_constant. Qed.

Lemma mutual_namespace_push_inductive st name mask mb :
 mutual_namespace st -> name <> quot_name ->
 mutual_namespace (push st (kn name mask) (Env.InductiveDecl mb)).
Proof. apply mutual_namespace_add_inductive. Qed.

Lemma mutual_namespace_busy st busy : mutual_namespace st -> mutual_namespace (set_busy st busy).
Proof. exact (fun h => h). Qed.
Lemma mutual_namespace_done st done : mutual_namespace st -> mutual_namespace (set_done st done).
Proof. exact (fun h => h). Qed.

Definition mutual_namespace_pre (c : call) : Prop :=
 match c with
 | CTranslate st _ _ | CEnsure st _ _ | CImport st _ => mutual_namespace st
 | _ => True
 end.
Definition mutual_namespace_post (c : call) : cret c -> Prop :=
 match c as c return cret c -> Prop with
 | CTranslate _ _ _ => okQ (fun p => mutual_namespace (snd p))
 | CEnsure _ _ _ | CImport _ _ => okQ mutual_namespace
 | _ => fun _ => True
 end.
Local Abbreviation nwp := (@owp mutual_namespace_pre mutual_namespace_post).

Lemma mutual_namespace_pure c : pure_call c -> mutual_namespace_pre c.
Proof. now destruct c. Qed.

Lemma mutual_namespace_pure_any {A} (o : M A) :
 (forall pre post, (forall c, pure_call c -> pre c) ->
   @owp pre post _ o (okQ (fun _ => True))) ->
 nwp o (okQ (fun _ => True)).
Proof. intro pure. apply pure. exact mutual_namespace_pure. Qed.

Lemma mutual_namespace_translate {A} st env e (k : term * istate -> M A) P :
 mutual_namespace st ->
 (forall t st', mutual_namespace st' -> nwp (k (t,st')) (okQ P)) ->
 nwp (mbind (translate st env e) k) (okQ P).
Proof.
 intros valid next. apply owp_mbind. cbn [translate owp mutual_namespace_pre].
 split; [exact valid|]. intros [[t st']|err|err] h;
 cbn [mutual_namespace_post okQ] in h |- *; auto.
Qed.

Lemma mutual_namespace_annotated {A} st env e (k : term * istate -> M A) P :
 mutual_namespace st ->
 (forall t st', mutual_namespace st' -> nwp (k (t,st')) (okQ P)) ->
 nwp (mbind (translate_annotated st env e) k) (okQ P).
Proof.
 intros valid next. unfold translate_annotated.
 apply owp_mbind. eapply owp_mono with (Q := okQ (fun p : term * istate => mutual_namespace (snd p))).
 2: { apply mutual_namespace_translate; [exact valid|]. intros t st' ready.
      apply owp_mbind. eapply owp_mono.
      2: { unfold annotate. cbn [owp mutual_namespace_pre].
           split; [exact I|]. intros v _. exact I. }
      intros [t'|err|err] h; cbn [okQ]; try exact I.
      apply owp_mret. exact ready. }
 intros [[t st']|err|err] h; cbn [okQ] in h |- *; auto.
Qed.

Lemma mutual_namespace_smap {A B} (f : istate -> A -> M (B * istate)) st xs :
 mutual_namespace st ->
 (forall st' x, mutual_namespace st' -> In x xs ->
    nwp (f st' x) (okQ (fun p => mutual_namespace (snd p)))) ->
 nwp (smap f st xs) (okQ (fun p => mutual_namespace (snd p))).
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

Lemma mutual_namespace_any_then {A B} (o : M A) (k : A -> M B) P :
 nwp o (fun _ => True) -> (forall a, nwp (k a) (okQ P)) ->
 nwp (mbind o k) (okQ P).
Proof.
 intros first next. apply owp_mbind. eapply owp_mono; [|exact first].
 intros [v|err|err] _; cbn [okQ]; auto.
Qed.

Lemma mutual_namespace_sort g ctx ty : nwp (sort_of g ctx ty) (fun _ => True).
Proof. owp_triv. Qed.

Lemma mutual_namespace_annotation g ctx ty : nwp (annotate g ctx ty) (fun _ => True).
Proof. owp_triv. Qed.

Lemma mutual_namespace_lift {A} (r : ires A) : nwp (mlift r) (fun _ => True).
Proof. destruct r; exact I. Qed.

Lemma mutual_namespace_ensure st name mask : mutual_namespace st ->
 nwp (ensure st name mask) (okQ mutual_namespace).
Proof.
 intro valid. cbn [ensure owp mutual_namespace_pre]. split; [exact valid|].
 intros v done. exact done.
Qed.

Ltac namespace_pure :=
 eapply mutual_namespace_any_then;
 [first [apply mutual_namespace_lift|apply mutual_namespace_sort|apply mutual_namespace_annotation]|];
 intros.

Lemma mutual_namespace_constant st env uctx mask name c : mutual_namespace st ->
 nwp (build_constant st env uctx mask name c) (okQ mutual_namespace).
Proof.
 intro valid. unfold build_constant.
 apply mutual_namespace_annotated; [exact valid|]. intros ty st1 ready.
 eapply mutual_namespace_any_then.
 - destruct (xc_theorem c); owp_triv.
 - intros _. apply owp_mbind.
   eapply owp_mono with (Q := okQ (fun p : option term * istate => mutual_namespace (snd p))).
   2: { destruct (xc_body c) as [e|].
        - apply mutual_namespace_annotated; [exact ready|]. intros b st2 ready2.
          now apply owp_mret.
        - now apply owp_mret. }
   intros [[b st2]|err|err] ready2; cbn [okQ] in ready2 |- *; try exact I.
   namespace_pure. apply owp_mret. now apply mutual_namespace_push_constant.
Qed.

Lemma mutual_namespace_ctor env uctx mask key nparams params st c :
 mutual_namespace st ->
 nwp (build_ctor env uctx mask key nparams params st c)
     (okQ (fun p => mutual_namespace (snd p))).
Proof.
 intro valid. unfold build_ctor.
 apply mutual_namespace_annotated; [exact valid|]. intros ty st1 ready.
 destruct negb; [exact I|]. apply owp_mbind.
 eapply owp_mono with (Q := okQ mutual_namespace).
 2: { destruct existsb; [|now apply owp_mret].
      namespace_pure. namespace_pure. namespace_pure. namespace_pure.
      apply owp_mret. now apply mutual_namespace_push_constant. }
 intros [st2|err|err] ready2; cbn [okQ] in ready2 |- *; try exact I.
 eapply mutual_namespace_any_then; [apply mutual_namespace_lift|]. intros renamed.
 destruct (products renamed) as [decls result].
 eapply mutual_namespace_any_then; [apply mutual_namespace_lift|]. intros fields.
 destruct negb; [exact I|]. destruct (deapp result) as [head args].
 eapply mutual_namespace_any_then.
 - destruct head; try exact I. destruct eq_inductive; exact I.
 - intros _. namespace_pure. now apply owp_mret.
Qed.

Lemma mutual_namespace_indexed_ctor env uctx mask owner member nparams params st c :
 mutual_namespace st ->
 nwp (mutual_build_ctor env uctx mask owner member nparams params st c)
     (okQ (fun p => mutual_namespace (snd p))).
Proof.
 intro valid. unfold mutual_build_ctor.
 apply mutual_namespace_annotated; [exact valid|]. intros ty st1 ready.
 destruct negb; [exact I|]. apply owp_mbind.
 eapply owp_mono with (Q := okQ mutual_namespace).
 2: { destruct existsb; [|now apply owp_mret].
      namespace_pure. namespace_pure. namespace_pure. namespace_pure.
      apply owp_mret. now apply mutual_namespace_push_constant. }
 intros [st2|err|err] ready2; cbn [okQ] in ready2 |- *; try exact I.
 eapply mutual_namespace_any_then; [apply mutual_namespace_lift|]. intros renamed.
 destruct (products renamed) as [decls result].
 eapply mutual_namespace_any_then; [apply mutual_namespace_lift|]. intros fields.
 destruct negb; [exact I|]. destruct (deapp result) as [head args].
 eapply mutual_namespace_any_then.
 - destruct head; try exact I. destruct eq_inductive; exact I.
 - intros _. namespace_pure. now apply owp_mret.
Qed.

Lemma mutual_namespace_smap2 {A B C} (f : istate -> A -> B -> M (C * istate)) st xs ys :
 mutual_namespace st ->
 (forall st' x y, mutual_namespace st' ->
    nwp (f st' x y) (okQ (fun p => mutual_namespace (snd p)))) ->
 nwp (smap2 f st xs ys) (okQ (fun p => mutual_namespace (snd p))).
Proof.
 intros valid actions. induction xs as [|x xs IH] in st,ys,valid |- *;
 destruct ys as [|y ys]; cbn [smap2 mdecline owp okQ]; try exact I;
 [exact valid|].
 apply owp_mbind. eapply owp_mono.
 2: { apply actions. exact valid. }
 intros [[v st']|err|err] ready; cbn [okQ] in ready |- *; try exact I.
 apply owp_mbind. eapply owp_mono.
 2: { apply IH. exact ready. }
 intros [[vs st'']|err|err] final; cbn [okQ] in final |- *; try exact I.
 now apply owp_mret.
Qed.

Lemma mutual_namespace_bind_smap {A B C} (f : istate -> A -> M (B * istate)) st xs
 (k : list B * istate -> M C) P :
 mutual_namespace st ->
 (forall st' x, mutual_namespace st' -> In x xs ->
    nwp (f st' x) (okQ (fun p => mutual_namespace (snd p)))) ->
 (forall vs st', mutual_namespace st' -> nwp (k (vs,st')) (okQ P)) ->
 nwp (mbind (smap f st xs) k) (okQ P).
Proof.
 intros valid actions next. apply owp_mbind. eapply owp_mono.
 2: { apply mutual_namespace_smap; eassumption. }
 intros [[vs st']|err|err] ready; cbn [okQ] in ready |- *; eauto.
Qed.

Lemma mutual_namespace_bind_smap2 {A B C D} (f : istate -> A -> B -> M (C * istate)) st xs ys
 (k : list C * istate -> M D) P :
 mutual_namespace st ->
 (forall st' x y, mutual_namespace st' ->
    nwp (f st' x y) (okQ (fun p => mutual_namespace (snd p)))) ->
 (forall vs st', mutual_namespace st' -> nwp (k (vs,st')) (okQ P)) ->
 nwp (mbind (smap2 f st xs ys) k) (okQ P).
Proof.
 intros valid actions next. apply owp_mbind. eapply owp_mono.
 2: { apply mutual_namespace_smap2; eassumption. }
 intros [[vs st']|err|err] ready; cbn [okQ] in ready |- *; eauto.
Qed.

Lemma mutual_namespace_arities st env first members : mutual_namespace st ->
 nwp (mutual_build_arities st env first members)
  (okQ (fun p => mutual_namespace (snd p))).
Proof.
 intro valid. unfold mutual_build_arities.
 apply mutual_namespace_annotated; [exact valid|]. intros ty st1 ready.
 apply mutual_namespace_bind_smap; [exact ready| |].
 - intros st2 i ready2 member. cbn beta.
   destruct negb; [exact I|].
   apply mutual_namespace_annotated; [exact ready2|]. intros ty' st3 ready3.
   destruct (products ty') as [decls result]. destruct negb; [exact I|].
   namespace_pure. namespace_pure.
   destruct result; cbn [mret mreject owp okQ]; try exact I. exact ready3.
 - intros bodies st2 ready2. now apply owp_mret.
Qed.

Lemma mutual_namespace_block st env uctx mask first members :
 mutual_namespace st -> xi_name first <> quot_name ->
 nwp (mutual_build_inductive st env uctx mask first members) (okQ mutual_namespace).
Proof.
 intros valid named. unfold mutual_build_inductive.
 apply owp_mbind.
 eapply owp_mono with (Q := okQ (fun p : (list Env.one_inductive_body * Env.context) * istate => mutual_namespace (snd p))).
 2: { apply mutual_namespace_arities. exact valid. }
 intros [[[bodies params] st1]|err|err] ready; cbn [okQ] in ready |- *; try exact I.
 apply mutual_namespace_bind_smap2.
 - now apply mutual_namespace_add_inductive.
 - intros st2 [j i] body ready2. cbn beta.
   apply mutual_namespace_bind_smap; [exact ready2| |].
   + intros st3 c ready3 member. now apply mutual_namespace_indexed_ctor.
   + intros ctors st3 ready3. now apply owp_mret.
 - intros finished st2 ready2. destruct negb; [exact I|]. apply owp_mret.
   now apply mutual_namespace_push_inductive.
Qed.

Lemma mutual_namespace_bind_ensure {A} st name mask (k : istate -> M A) P :
 mutual_namespace st ->
 (forall st', mutual_namespace st' -> nwp (k st') (okQ P)) ->
 nwp (mbind (ensure st name mask) k) (okQ P).
Proof.
 intros ready next. apply owp_mbind. eapply owp_mono.
 2: { now apply mutual_namespace_ensure. }
 intros [st'|err|err] valid; cbn [okQ] in valid |- *; auto.
Qed.

Lemma mutual_namespace_reference syms st name us : mutual_namespace st ->
 nwp (reference syms st name us) (okQ (fun p => mutual_namespace (snd p))).
Proof.
 intro ready. unfold reference. namespace_pure.
 destruct Nat.ltb; [exact I|]. destruct negb; [exact I|]. namespace_pure.
 apply mutual_namespace_bind_ensure; [exact ready|]. intros st' valid.
 now apply owp_mret.
Qed.

Lemma mutual_namespace_bind_reference {A} syms st name us (k : term * istate -> M A) P :
 mutual_namespace st ->
 (forall t st', mutual_namespace st' -> nwp (k (t,st')) (okQ P)) ->
 nwp (mbind (reference syms st name us) k) (okQ P).
Proof.
 intros ready next. apply owp_mbind. eapply owp_mono.
 2: { now apply mutual_namespace_reference. }
 intros [[t st']|err|err] valid; cbn [okQ] in valid |- *; auto.
Qed.

Lemma mutual_namespace_translate_step syms st env e : mutual_namespace st ->
 nwp (step_translate syms st env e) (okQ (fun p => mutual_namespace (snd p))).
Proof.
 intro valid. destruct e; cbn [step_translate].
 - now apply owp_mret.
 - namespace_pure. now apply owp_mret.
 - namespace_pure. now apply mutual_namespace_reference.
 - apply mutual_namespace_translate; [exact valid|]. intros t st1 ready.
   apply mutual_namespace_translate; [exact ready|]. intros u st2 ready2. now apply owp_mret.
 - apply mutual_namespace_translate; [exact valid|]. intros t st1 ready.
   apply mutual_namespace_translate; [exact ready|]. intros u st2 ready2. now apply owp_mret.
 - apply mutual_namespace_translate; [exact valid|]. intros t st1 ready.
   apply mutual_namespace_translate; [exact ready|]. intros u st2 ready2. now apply owp_mret.
 - apply mutual_namespace_translate; [exact valid|]. intros t st1 ready.
   apply mutual_namespace_translate; [exact ready|]. intros u st2 ready2.
   apply mutual_namespace_translate; [exact ready2|]. intros b st3 ready3. now apply owp_mret.
 - apply mutual_namespace_translate; [exact valid|]. intros t st1 ready. now apply owp_mret.
 - destruct (parse_decimal s) as [n|]; [|exact I]. destruct N.ltb; [exact I|].
   apply mutual_namespace_bind_reference; [exact valid|]. intros z st1 ready.
   apply mutual_namespace_bind_reference; [exact ready|]. intros succ st2 ready2. now apply owp_mret.
 - exact I.
Qed.

Lemma mutual_namespace_done_fold {A} (update : istate -> A -> KernameSet.t) xs st :
 mutual_namespace st ->
 mutual_namespace (fold_left (fun state x => set_done state (update state x)) xs st).
Proof. intro ready. induction xs in st,ready |- *; cbn; auto. Qed.

Lemma mutual_namespace_inductive st env uctx mask i :
 mutual_namespace st -> xi_name i <> quot_name ->
 nwp (build_inductive st env uctx mask i) (okQ mutual_namespace).
Proof.
 intros ready named. unfold build_inductive.
 apply mutual_namespace_annotated; [exact ready|]. intros ty st1 valid.
 destruct (products ty) as [decls result]. destruct negb; [exact I|].
 eapply mutual_namespace_any_then; [destruct result; exact I|]. intros s.
 namespace_pure. namespace_pure.
 apply mutual_namespace_bind_smap.
 - now apply mutual_namespace_add_inductive.
 - intros st2 c valid2 member. now apply mutual_namespace_ctor.
 - intros ctors st2 valid2. apply owp_mret. apply mutual_namespace_done_fold.
   now apply mutual_namespace_push_inductive.
Qed.

Lemma mutual_namespace_signature env uctx mask st r : mutual_namespace st ->
 nwp (nested_rec_signature env uctx mask st r)
     (okQ (fun p => mutual_namespace (snd p))).
Proof.
 intro ready. unfold nested_rec_signature. destruct negb; [exact I|].
 apply mutual_namespace_annotated; [exact ready|]. intros ty st1 valid.
 namespace_pure. apply owp_mret. now apply mutual_namespace_add_constant.
Qed.

Lemma mutual_namespace_rec_body i env st r ty : mutual_namespace st ->
 nwp (nested_rec_body i env st r ty) (okQ (fun p => mutual_namespace (snd p))).
Proof.
 intro ready. unfold nested_rec_body. destruct (products ty) as [decls result].
 destruct negb; [exact I|]. namespace_pure.
 eapply mutual_namespace_any_then.
 - unfold whnf. cbn [owp mutual_namespace_pre]. split; [exact I|]. intros v _. exact I.
 - intros major. destruct (deapp major) as [head args].
   eapply mutual_namespace_any_then; [destruct head; exact I|]. intros [ii iu].
   eapply mutual_namespace_any_then; [apply mutual_namespace_lift|]. intros [mb ib].
   destruct orb; [exact I|]. destruct (deapp result) as [motive ignored].
   apply mutual_namespace_bind_smap; [exact ready| |].
   + intros st1 cd valid member. cbn beta.
     eapply mutual_namespace_any_then.
     * repeat match goal with |- context[match ?x with _ => _ end] => destruct x end; exact I.
     * intros rule. destruct negb; [exact I|].
       apply mutual_namespace_translate; [exact valid|]. intros rhs st2 valid2.
       now apply owp_mret.
   + intros branches st1 valid. namespace_pure. now apply owp_mret.
Qed.

Lemma mutual_namespace_native_recursors st env uctx mask i : mutual_namespace st ->
 nwp (build_mutual_recursors st env uctx mask i) (okQ mutual_namespace).
Proof.
 intro ready. unfold build_mutual_recursors.
 apply mutual_namespace_bind_smap; [exact ready| |].
 - intros st1 r valid member. now apply mutual_namespace_signature.
 - intros types st1 valid.
   apply mutual_namespace_bind_smap2; [exact valid| |].
   + intros st2 r ty valid2. now apply mutual_namespace_rec_body.
   + intros bodies st2 valid2. namespace_pure. destruct existsb; [exact I|].
     apply mutual_namespace_bind_smap; [exact valid2| |].
     * intros st3 [j [key definition]] valid3 member. cbn beta.
       namespace_pure. namespace_pure. apply owp_mret.
       now apply mutual_namespace_push_constant.
     * intros ignored st3 valid3. now apply owp_mret.
Qed.

Lemma mutual_namespace_nested_recursors st env uctx mask i : mutual_namespace st ->
 nwp (build_nested_recursors st env uctx mask i) (okQ mutual_namespace).
Proof.
 intro ready. unfold build_nested_recursors.
 apply mutual_namespace_bind_smap; [exact ready| |].
 - intros st1 r valid member. now apply mutual_namespace_signature.
 - intros types st1 valid.
   apply mutual_namespace_bind_smap2; [exact valid| |].
   + intros st2 r ty valid2. now apply mutual_namespace_rec_body.
   + intros bodies st2 valid2. namespace_pure. destruct existsb; [exact I|].
     apply mutual_namespace_bind_smap; [exact valid2| |].
     * intros st3 [key definition] valid3 member. cbn beta.
       namespace_pure. namespace_pure. namespace_pure. apply owp_mret.
       now apply mutual_namespace_push_constant.
     * intros ignored st3 valid3. now apply owp_mret.
Qed.

Lemma mutual_namespace_recursor syms st env uctx mask i r : mutual_namespace st ->
 nwp (build_recursor syms st env uctx mask i r) (okQ mutual_namespace).
Proof.
 intro ready. unfold build_recursor. destruct orb; [exact I|]. namespace_pure.
 apply mutual_namespace_bind_reference; [exact ready|]. intros it st1 valid.
 eapply mutual_namespace_any_then; [destruct it; exact I|]. intros [ii iu].
 eapply mutual_namespace_any_then; [apply mutual_namespace_lift|]. intros [mb ib].
 apply mutual_namespace_annotated; [exact valid|]. intros ty st2 valid2.
 destruct (products ty) as [decls result]. destruct negb; [exact I|]. namespace_pure.
 apply mutual_namespace_bind_smap2.
 - now apply mutual_namespace_add_constant.
 - intros st3 c cd valid3. cbn beta.
   eapply mutual_namespace_any_then.
   + repeat match goal with |- context[match ?x with _ => _ end] => destruct x end; exact I.
   + intros rule. destruct negb; [exact I|].
     apply mutual_namespace_translate; [exact valid3|]. intros rhs st4 valid4.
     now apply owp_mret.
 - intros branches st3 valid3. namespace_pure. namespace_pure. namespace_pure.
   apply owp_mret. now apply mutual_namespace_push_constant.
Qed.

Lemma mutual_namespace_references syms st refs : mutual_namespace st ->
 nwp (reference_all syms st refs) (okQ mutual_namespace).
Proof.
 intro ready. induction refs as [|[name us] refs IH] in st,ready |- *;
 cbn [reference_all]; [now apply owp_mret|].
 apply mutual_namespace_bind_reference; [exact ready|]. intros t st1 valid.
 now apply IH.
Qed.

Lemma mutual_namespace_quotient syms st env uctx mask q : mutual_namespace st ->
 nwp (build_quotient syms st env uctx mask q) (okQ mutual_namespace).
Proof.
 intro ready. unfold build_quotient. apply owp_mbind. eapply owp_mono.
 2: { now apply mutual_namespace_references. }
 intros [st1|err|err] valid; cbn [okQ] in valid |- *; try exact I.
 namespace_pure. apply owp_mbind.
 eapply owp_mono with (Q := okQ (fun p : universes_decl * istate => mutual_namespace (snd p))).
 2: { destruct N.eqb.
      - apply owp_mret. now apply mutual_namespace_push_constant.
      - eapply mutual_namespace_any_then; [apply mutual_namespace_lift|]. intros [ty body].
        namespace_pure. namespace_pure. namespace_pure.
        apply owp_mret. now apply mutual_namespace_push_constant. }
 intros [[uc st2]|err|err] valid2; cbn [okQ] in valid2 |- *; try exact I.
 apply mutual_namespace_annotated; [exact valid2|]. intros claimed st3 valid3.
 namespace_pure. apply owp_mret. now apply mutual_namespace_push_constant.
Qed.

Definition mutual_namespace_symbols (syms : symbols) :=
 forall name i, symbol_of syms name = IOk (SymI i) -> xi_name i <> quot_name.
Definition mutual_namespace_groups (groups : list (list xind)) :=
 forall name members first, mutual_group_for groups name = Some members ->
   nth_i members 0 = IOk first -> xi_name first <> quot_name.

Lemma mutual_namespace_state_bind {A} (o : M istate) (k : istate -> M A) P :
 nwp o (okQ mutual_namespace) ->
 (forall st, mutual_namespace st -> nwp (k st) (okQ P)) ->
 nwp (mbind o k) (okQ P).
Proof.
 intros action next. apply owp_mbind. eapply owp_mono; [|exact action].
 intros [st|err|err] ready; cbn [okQ] in ready |- *; auto.
Qed.

Lemma mutual_namespace_ordinary_ensure syms st name mask :
 mutual_namespace_symbols syms -> mutual_namespace st ->
 nwp (step_ensure syms st name mask) (okQ mutual_namespace).
Proof.
 intros names ready. unfold step_ensure.
 destruct KernameSet.mem; [now apply owp_mret|].
 destruct (symbol_of syms name) as [sym|err|err] eqn:found;
 cbn [mlift mbind orec_bind]; try exact I.
 destruct sym; try (now apply mutual_namespace_ensure).
 all: destruct KernameSet.mem;
 [destruct KernameMap.mem; [now apply owp_mret|exact I]|].
 all: match goal with |- context[universe_context ?us ?m] =>
 destruct (universe_context us m) as [[env uc]|err|err]
 end; cbn [mlift mbind orec_bind]; try exact I.
 all: eapply mutual_namespace_state_bind;
 [first [now apply mutual_namespace_constant|
         apply mutual_namespace_inductive; [exact ready|eapply names; exact found]|
         now apply mutual_namespace_recursor|
         now apply mutual_namespace_quotient]|
  intros st1 valid; now apply owp_mret].
Qed.

Lemma mutual_namespace_nested_ensure syms st name mask :
 mutual_namespace_symbols syms -> mutual_namespace st ->
 nwp (step_nested_ensure syms st name mask) (okQ mutual_namespace).
Proof.
 intros names ready. unfold step_nested_ensure.
 destruct (symbol_of syms name) as [sym|err|err] eqn:found;
 try (now apply mutual_namespace_ordinary_ensure).
 destruct sym; try (now apply mutual_namespace_ordinary_ensure).
 destruct ordinary_inductive_recursors; [now apply mutual_namespace_ordinary_ensure|].
 destruct KernameSet.mem; [now apply owp_mret|].
 destruct KernameSet.mem;
 [destruct KernameMap.mem; [now apply owp_mret|exact I]|].
 eapply mutual_namespace_any_then; [apply mutual_namespace_lift|]. intros [env uc].
 now apply mutual_namespace_nested_recursors.
Qed.

Lemma mutual_namespace_grouped_ensure syms groups st name mask :
 mutual_namespace_symbols syms -> mutual_namespace_groups groups -> mutual_namespace st ->
 nwp (mutual_ensure syms groups st name mask) (okQ mutual_namespace).
Proof.
 intros names grouped ready. unfold mutual_ensure.
 destruct (symbol_of syms name) as [sym|err|err] eqn:found;
 cbn [mlift mbind orec_bind]; try exact I.
 destruct sym; cbn beta iota zeta;
 try (now apply mutual_namespace_nested_ensure);
 match goal with |- context[mutual_group_for groups ?name] =>
   destruct (mutual_group_for groups name) as [members|] eqn:group_found
 end; try (now apply mutual_namespace_nested_ensure).
 all: destruct KernameSet.mem; [now apply owp_mret|].
 all: destruct (nth_i members 0) as [first|err|err] eqn:first_found;
 cbn [mlift mbind orec_bind]; try exact I.
 all: destruct KernameSet.mem;
 [destruct KernameMap.mem; [now apply owp_mret|exact I]|].
 all: match goal with |- context[universe_context ?us ?m] =>
 destruct (universe_context us m) as [[env uc]|err|err]
 end; cbn [mlift mbind orec_bind]; try exact I.
 all: first [
 change (nwp (build_mutual_recursors st env uc mask
   (mutual_with_recs first (flat_map xi_recs members))) (okQ mutual_namespace));
 now apply mutual_namespace_native_recursors|
 change (nwp (mutual_build_inductive st env uc mask first members) (okQ mutual_namespace));
 apply mutual_namespace_block; [exact ready|eapply grouped; eassumption]].
Qed.

Lemma mutual_namespace_mutual_reference syms groups st env name us : mutual_namespace st ->
 nwp (mutual_reference syms groups st env name us) (okQ (fun p => mutual_namespace (snd p))).
Proof.
 intro ready. unfold mutual_reference. namespace_pure.
 destruct a; cbn beta iota zeta; try (now apply mutual_namespace_translate_step);
 match goal with |- context[mutual_group_for ?gs ?key] =>
   destruct (mutual_group_for gs key)
 end; try (now apply mutual_namespace_translate_step).
 all: namespace_pure; namespace_pure; namespace_pure.
 all: match goal with |- context[if ?test then _ else _] => destruct test end; [exact I|].
 all: namespace_pure; apply mutual_namespace_bind_ensure; [exact ready|];
 intros st1 valid; now apply owp_mret.
Qed.

Lemma mutual_namespace_initial st name univs : mutual_namespace st ->
 nwp (initial st name univs) (okQ mutual_namespace).
Proof.
 intro ready. unfold initial. destruct Nat.ltb; [exact I|now apply mutual_namespace_ensure].
Qed.

Lemma mutual_namespace_fold {A} (f : istate -> A -> M istate) xs m :
 (forall st x, mutual_namespace st -> nwp (f st x) (okQ mutual_namespace)) ->
 nwp m (okQ mutual_namespace) ->
 nwp (fold_left (fun action x => mbind action (fun st => f st x)) xs m) (okQ mutual_namespace).
Proof.
 intros actions ready. induction xs as [|x xs IH] in m,ready |- *; cbn [fold_left]; auto.
 apply IH. eapply mutual_namespace_state_bind; eauto.
Qed.

Lemma mutual_namespace_import_step st ds : mutual_namespace st ->
 nwp (step_import st ds) (okQ mutual_namespace).
Proof.
 intro ready. induction ds as [|d ds IH] in st,ready |- *; cbn [step_import];
 [now apply owp_mret|].
 destruct d; eapply mutual_namespace_state_bind;
 [now apply mutual_namespace_initial|intros st1 valid; now apply IH|
  now apply mutual_namespace_initial|intros st1 valid|
  now apply mutual_namespace_initial|intros st1 valid; now apply IH].
 eapply mutual_namespace_state_bind.
 - apply mutual_namespace_fold.
   + intros st2 r valid2. now apply mutual_namespace_initial.
   + now apply owp_mret.
 - intros st2 valid2. now apply IH.
Qed.

Theorem mutual_namespace_funind syms groups :
 mutual_namespace_symbols syms -> mutual_namespace_groups groups ->
 funind (mutual_step syms groups) mutual_namespace_pre mutual_namespace_post.
Proof.
 intros names grouped c valid. apply owp_ind_step. destruct c;
 cbn [mutual_step step_nested step mutual_namespace_pre mutual_namespace_post] in valid |- *.
 - eapply owp_mono; [intros _ _; exact I|]. apply owp_whnf_any. exact mutual_namespace_pure.
 - eapply owp_mono; [intros _ _; exact I|]. apply owp_infer_any. exact mutual_namespace_pure.
 - eapply owp_mono; [intros _ _; exact I|]. apply owp_annotate_any. exact mutual_namespace_pure.
 - eapply owp_mono; [intros _ _; exact I|]. apply owp_project_any. exact mutual_namespace_pure.
 - destruct e; try (now apply mutual_namespace_translate_step).
   now apply mutual_namespace_mutual_reference.
 - now apply mutual_namespace_grouped_ensure.
 - now apply mutual_namespace_import_step.
Qed.

Theorem mutual_namespace_graph syms groups c result :
 mutual_namespace_symbols syms -> mutual_namespace_groups groups ->
 graph (mutual_step syms groups) c result -> mutual_namespace_pre c ->
 mutual_namespace_post c result.
Proof.
 intros names grouped executed ready.
 exact (funind_graph _ _ _ _ _ (mutual_namespace_funind syms groups names grouped) ready executed).
Qed.

Lemma mutual_namespace_init : mutual_namespace st_init.
Proof. intros k mb found. now apply find_empty in found. Qed.

Corollary mutual_namespace_translate_graph syms groups st env e t st' :
 mutual_namespace_symbols syms -> mutual_namespace_groups groups -> mutual_namespace st ->
 graph (mutual_step syms groups) (CTranslate st env e) (IOk (t,st')) ->
 mutual_namespace st'.
Proof.
 intros names grouped ready executed.
 exact (mutual_namespace_graph syms groups _ _ names grouped executed ready).
Qed.

Corollary mutual_namespace_import_graph syms groups st ds st' :
 mutual_namespace_symbols syms -> mutual_namespace_groups groups -> mutual_namespace st ->
 graph (mutual_step syms groups) (CImport st ds) (IOk st') -> mutual_namespace st'.
Proof.
 intros names grouped ready executed.
 exact (mutual_namespace_graph syms groups _ _ names grouped executed ready).
Qed.

(** This is the inductive-name restriction already present in [decl_shape],
    applied also to the registry. It is an input condition, not a new kernel
    axiom or an executable acceptance change. Quotient primitives are exempt. *)
Definition mutual_namespace_sourcesb (ds : list xdecl) (groups : list (list xind)) :=
 forallb (fun d => match d with XDInd i => negb (name_eqb (xi_name i) quot_name) | _ => true end) ds &&
 forallb (forallb (fun i => negb (name_eqb (xi_name i) quot_name))) groups.

Lemma mutual_namespace_symbol_table ds :
 (forall i, In (XDInd i) ds -> xi_name i <> quot_name) ->
 mutual_namespace_symbols (symbol_table ds).
Proof.
 intros named name i selected. unfold symbol_of in selected.
 destruct (KernameMap.find (name_key name) (symbol_table ds)) as [s|] eqn:found;
 [|discriminate]. inversion selected; subst.
 apply symbol_table_find in found as [member _]. now apply named.
Qed.

Lemma mutual_namespace_source_check ds groups : mutual_namespace_sourcesb ds groups = true ->
 mutual_namespace_symbols (symbol_table ds) /\ mutual_namespace_groups groups.
Proof.
 unfold mutual_namespace_sourcesb. rewrite andb_true_iff. intros [names registry]. split.
 - apply mutual_namespace_symbol_table. intros i member.
   apply forallb_forall with (x := XDInd i) in names; [|exact member].
   apply Bool.negb_true_iff in names. intro same.
   rewrite same in names. pose proof (proj2 (LeanNorm.name_eqb_eq quot_name quot_name) eq_refl). congruence.
 - intros name members first found selected. unfold mutual_group_for in found.
   apply List.find_some in found as [member _].
   apply forallb_forall with (x := members) in registry; [|exact member].
   apply nth_i_nth in selected. apply nth_error_In in selected.
   apply forallb_forall with (x := first) in registry; [|exact selected].
   apply Bool.negb_true_iff in registry. intro same.
   rewrite same in registry. pose proof (proj2 (LeanNorm.name_eqb_eq quot_name quot_name) eq_refl). congruence.
Qed.

Corollary mutual_namespaced_annotation ds groups st env e t st' ctx annotated :
 mutual_namespace_sourcesb ds groups = true -> mutual_namespace st ->
 graph (mutual_step (symbol_table ds) groups) (CTranslate st env e) (IOk (t,st')) ->
 graph (mutual_step (symbol_table ds) groups)
   (CAnnotate (st_globals st') ctx t) (IOk annotated) ->
 mutual_namespace st' /\
 mutual_source_term (symbol_table ds) groups env e = IOk t /\ ann t annotated.
Proof.
 intros checked ready translated annotated_run.
 destruct (mutual_namespace_source_check ds groups checked) as [names grouped].
 pose proof (mutual_namespace_translate_graph _ _ _ _ _ _ _ names grouped ready translated) as valid.
 split; [exact valid|].
 exact (mutual_translated_annotation ds groups st env e t st' (st_globals st') ctx annotated
   translated annotated_run valid).
Qed.

(** Naming is checked on the resolved source, not postulated for a generated
    environment. This is the namespace component only: no declaration
    classification, reference-validity or read-back claim is made here. *)
Definition mutual_source_namespace_file (f : lfile) : Prop :=
 forall resolved groups,
 mutual_resolve_lines rs_init [] (lf_lines f) = IOk (resolved,groups) ->
 mutual_namespace_sourcesb (List.rev (rs_decls resolved)) groups = true.

Theorem mutual_import_namespace f raw : mutual_source_namespace_file f ->
 import_lean_mutual f ↦ ImportOk raw ->
 exists resolved groups st R,
 mutual_resolve_lines rs_init [] (lf_lines f) = IOk (resolved,groups) /\
 graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
   (CImport st_init (List.rev (rs_decls resolved))) (IOk st) /\
 raw = {| Env.universes := ContextSet.empty; Env.declarations := st_decls st;
          Env.retroknowledge := R |} /\ mutual_namespace st.
Proof.
 intros named imported.
 destruct (mutual_import_execution f raw imported) as
   [resolved [groups [st [R [resolution [executed output]]]]]].
 destruct (mutual_namespace_source_check _ _ (named _ _ resolution)) as [names grouped].
 exists resolved,groups,st,R. split; [exact resolution|].
 split; [exact executed|]. split; [exact output|].
 exact (mutual_namespace_import_graph _ _ _ _ _ names grouped mutual_namespace_init executed).
Qed.


Definition mutual_source_namespace_check (f : lfile) : bool :=
 match mutual_resolve_lines rs_init [] (lf_lines f) with
 | IOk (resolved,groups) =>
   mutual_namespace_sourcesb (List.rev (rs_decls resolved)) groups
 | _ => false
 end.

Lemma mutual_source_namespace_check_sound f :
 mutual_source_namespace_check f = true -> mutual_source_namespace_file f.
Proof.
 unfold mutual_source_namespace_check, mutual_source_namespace_file.
 destruct (mutual_resolve_lines rs_init [] (lf_lines f)) as [[resolved groups]| | ] eqn:resolution;
   try discriminate.
 intros checked actual actual_groups same. inversion same; subst.
 exact checked.
Qed.
