(* Distributed under the terms of the MIT license. *)
(** Source-expression preservation for the experimental mutual translator.

    The source-directed interpretation below resolves global references to a
    block/member pair, keeping all source expression constructors. Successful
    runs agree with it. This is a syntactic source correspondence, separate from
    kernel well-formedness. Whole-environment and recursor-closure correspondence
    must additionally account for declarations emitted by ensure. Local
    arity/constructor/block contracts retain source and annotation witnesses,
    but do not by themselves establish that global declaration invariant or
    the computation equations of finite recursor-group closure. *)
From Stdlib Require Import List NArith Bool Lia.
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import LeanAst LeanFormat LeanQuotient LeanTranslate LeanTranslateRun LeanMutualTranslate LeanMutualNativeFix LeanMutualAnnotation.
Import ListNotations.
Local Open Scope bs_scope.
Local Open Scope ires_scope.
Section Source.
Variable syms : symbols.
Variable groups : list (list xind).
Definition mutual_source_reference (env : uenv) (n : lean_name) (us : list xlev) : ires term :=
 ilet s := symbol_of syms n in
 let i := match s with SymI i | SymK i _ => Some i | _ => None end in
 match i with
 | None => tr syms env (XConst n us)
 | Some i => match mutual_group_for groups (xi_name i) with
   | None => tr syms env (XConst n us)
   | Some members =>
     ilet first := nth_i members 0 in
     ilet j := (match mutual_member_index (xi_name i) members with
        Some j => IOk j | _ => IReject "missing mutual member" end) in
     ilet sorts := imap (level env) us in
     if negb (Nat.eqb (List.length sorts) (List.length (symbol_univs s))) ||
        Nat.ltb 12 (List.length sorts) then IReject "mutual instance arity mismatch" else
     let mask := sort_mask sorts in
     ilet u := instance_of sorts in
     let ind := mkInd (kn (xi_name first) mask) j in
     IOk (match s with SymK _ k => tConstruct ind k u | _ => tInd ind u end)
   end
 end.

Fixpoint mutual_source_term (env : uenv) (e : xexpr) : ires term :=
  match e with
  | XBVar n => IOk (rel (N.to_nat n))
  | XSort l => ilet s := level env l in IOk (tSort s)
  | XConst n us => mutual_source_reference env n us
  | XApp f x => ilet x := mutual_source_term env x in ilet f := mutual_source_term env f in IOk (app f [x])
  | XLam n a b => ilet b := mutual_source_term env b in ilet a := mutual_source_term env a in IOk (tLambda (binder n) a b)
  | XPi n a b => ilet b := mutual_source_term env b in ilet a := mutual_source_term env a in IOk (tProd (binder n) a b)
  | XLet n a v b =>
    ilet b := mutual_source_term env b in ilet a := mutual_source_term env a in ilet v := mutual_source_term env v in IOk (tLetIn (binder n) v a b)
  | XProj n k c =>
    ilet c := mutual_source_term env c in IOk (tApp (tVar (projection_prefix ^ render_name n ^ ":" ^ string_of_N k)) [c])
  | XNat s =>
    match parse_decimal s with
    | Some k =>
      if (100000 <? k)%N then IDecline "" else
      ilet zero := tref syms (nat_name ++ [NStr "zero"])%list [] in
      ilet succ := tref syms (nat_name ++ [NStr "succ"])%list [] in
      IOk (Nat.iter (N.to_nat k) (fun acc => app succ [acc]) zero)
    | None => IDecline ""
    end
  | XStr _ => IDecline ""
  end.


Definition mutual_expression_post (c : call) : cret c -> Prop :=
 match c as c return cret c -> Prop with
 | CTranslate _ env e => okQ (fun p => mutual_source_term env e = IOk (fst p))
 | _ => fun _ => True
 end.
Local Abbreviation mwp := (@owp (fun _ => True) mutual_expression_post).

Lemma mutual_owp_true {A} (o : orec call cret A) : mwp o (fun _ => True).
Proof.
 induction o as [v|P k IH|x k IH]; cbn [owp].
 - exact I.
 - intros p. exact (IH p).
 - split; [exact I|]. intros v _. exact (IH v).
Qed.

Lemma mutual_reference_ordinary st n sorts :
 mwp (reference syms st n sorts)
   (okQ (fun p => tref syms n sorts = IOk (fst p))).
Proof.
 unfold mwp, reference, tref.
 destruct (symbol_of syms n) as [sym|e|e]; cbn [mbind mlift ibind orec_bind owp okQ]; try exact I.
 destruct (Nat.ltb 12 (List.length (symbol_univs sym))); cbn [mdecline orec_bind owp okQ]; try exact I.
 destruct (negb (Nat.eqb (List.length sorts) (List.length (symbol_univs sym))));
   cbn [mreject orec_bind owp okQ]; try exact I.
 destruct (instance_of sorts); cbn [mbind mlift ibind orec_bind owp okQ]; try exact I.
 cbn [ensure owp mutual_expression_post]. split; [exact I|].
 intros [st'|e|e] _; cbn [mbind mret orec_bind owp okQ]; reflexivity.
Qed.

Lemma mutual_constant_ordinary st env n us :
 mwp (step_translate syms st env (XConst n us))
   (okQ (fun p => tr syms env (XConst n us) = IOk (fst p))).
Proof.
 cbn [step_translate tr].
 apply owp_mbind. destruct (imap (level env) us) eqn:levels;
   cbn [mlift owp okQ]; try exact I.
 eapply owp_mono; [|apply mutual_reference_ordinary].
 intros [p|e|e]; cbn [okQ]; auto.
Qed.

Lemma mutual_reference_source st env n us :
 mwp (mutual_reference syms groups st env n us)
   (okQ (fun p => mutual_source_reference env n us = IOk (fst p))).
Proof.
 unfold mwp, mutual_reference, mutual_source_reference.
 destruct (symbol_of syms n) as [sym|e|e] eqn:found;
   cbn [mbind mlift ibind orec_bind owp okQ]; try exact I.
 destruct sym as [c|i|i k|i r|q]; cbn;
   try apply mutual_constant_ordinary.
 all: destruct (mutual_group_for groups (xi_name i)) as [members|] eqn:group;
   [|apply mutual_constant_ordinary].
 all: destruct (nth_i members 0) as [first|e|e] eqn:head;
   cbn [mlift mbind ibind orec_bind owp okQ]; try exact I.
 all: destruct (mutual_member_index (xi_name i) members) as [j|] eqn:member;
   cbn [mlift mbind ibind orec_bind owp okQ]; try exact I.
 all: destruct (imap (level env) us) as [sorts|e|e] eqn:levels;
   cbn [mlift mbind ibind orec_bind owp okQ]; try exact I.
 all: match goal with |- context [if ?test then _ else _] => destruct test end;
   cbn [mreject orec_bind owp okQ]; try exact I.
 all: destruct (instance_of sorts); cbn [mlift mbind ibind orec_bind owp okQ]; try exact I.
 all: cbn [ensure owp mutual_expression_post]; split; [exact I|];
   intros [st'|e|e] _; cbn [mbind mret orec_bind owp okQ]; reflexivity.
Qed.

Lemma mutual_wp_translate {B} st env e (k : term * istate -> M B) P :
 (forall t st', mutual_source_term env e = IOk t -> mwp (k (t,st')) (okQ P)) ->
 mwp (mbind (translate st env e) k) (okQ P).
Proof.
 intro h. apply owp_mbind. cbn [translate owp]. split; [exact I|].
 intros [[t st']|e'|e'] ht; cbn [okQ mutual_expression_post] in ht |- *; auto.
Qed.

Lemma mutual_wp_reference {B} st n sorts (k : term * istate -> M B) P :
 (forall t st', tref syms n sorts = IOk t -> mwp (k (t,st')) (okQ P)) ->
 mwp (mbind (reference syms st n sorts) k) (okQ P).
Proof.
 intro h. apply owp_mbind. eapply owp_mono; [|apply mutual_reference_ordinary].
 intros [[t st']|e|e]; cbn [okQ]; auto.
Qed.

Local Ltac pair_red := cbv beta iota zeta.

Lemma mutual_translate_source st env e :
 mwp (mutual_step syms groups (CTranslate st env e))
     (mutual_expression_post (CTranslate st env e)).
Proof.
 destruct e as [i|l|n us|f x|n a b|n a b|n a v b|tn k c|s|s];
   cbn [mutual_step step_nested step mutual_expression_post].
 - apply owp_mret. reflexivity.
 - apply owp_mbind. destruct (level env l) eqn:hl; cbn [mlift owp okQ]; try exact I.
   apply owp_mret. cbn [mutual_source_term]. now rewrite hl.
 - apply mutual_reference_source.
 - apply mutual_wp_translate. intros tx st1 htx. pair_red.
   apply mutual_wp_translate. intros tf st2 htf. pair_red.
   apply owp_mret. cbn [mutual_source_term]. now rewrite htx, htf.
 - apply mutual_wp_translate. intros tb st1 htb. pair_red.
   apply mutual_wp_translate. intros ta st2 hta. pair_red.
   apply owp_mret. cbn [mutual_source_term]. now rewrite htb, hta.
 - apply mutual_wp_translate. intros tb st1 htb. pair_red.
   apply mutual_wp_translate. intros ta st2 hta. pair_red.
   apply owp_mret. cbn [mutual_source_term]. now rewrite htb, hta.
 - apply mutual_wp_translate. intros tb st1 htb. pair_red.
   apply mutual_wp_translate. intros ta st2 hta. pair_red.
   apply mutual_wp_translate. intros tv st3 htv. pair_red.
   apply owp_mret. cbn [mutual_source_term]. now rewrite htb, hta, htv.
 - apply mutual_wp_translate. intros tc st1 htc. pair_red.
   apply owp_mret. cbn [mutual_source_term]. now rewrite htc.
 - cbn [step_translate]. destruct (parse_decimal s) as [k|] eqn:parsed; [|exact I].
   destruct (100000 <? k)%N eqn:bounded; [exact I|].
   apply mutual_wp_reference. intros zero st1 hz. pair_red.
   apply mutual_wp_reference. intros succ st2 hs. pair_red.
   apply owp_mret. cbn [mutual_source_term]. now rewrite parsed, bounded, hz, hs.
 - exact I.
Qed.

Theorem mutual_expression_funind :
 funind (mutual_step syms groups) (fun _ => True) mutual_expression_post.
Proof.
 intros c _. apply owp_ind_step.
 destruct c; try apply mutual_owp_true. apply mutual_translate_source.
Qed.

Theorem mutual_translate_graph st env e t st' :
 graph (mutual_step syms groups) (CTranslate st env e) (IOk (t,st')) ->
 mutual_source_term env e = IOk t.
Proof.
 intro executed. exact (funind_graph _ _ _ _ _ mutual_expression_funind I executed).
Qed.

Corollary mutual_translate_execution st env e t st' :
 translator_pfix (mutual_step syms groups) (CTranslate st env e) ↦
   IOk (t,st') -> mutual_source_term env e = IOk t.
Proof.
 intro executed. apply mutual_translate_graph with (st := st) (st' := st').
 now apply translator_pfix_graph.
Qed.

(** None of these four local operations calls translation or declaration
    installation. The mutual dispatcher therefore preserves their call trees. *)
Theorem mutual_pure_funind :
 funind (mutual_step syms groups) pure_call (graph (step syms)).
Proof.
 intros c pure. destruct c; cbn [pure_call] in pure; try contradiction;
   apply owp_ind_step; cbn [mutual_step step_nested step].
 - eapply owp_mono.
   2: { eapply (owp_graph (step syms) pure_call pure_call (graph (step syms)));
        [intros y w _ executed; exact executed|].
        apply owp_whnf_any. intros next hnext. now split. }
   intros v [executed _]. exact executed.
 - eapply owp_mono.
   2: { eapply (owp_graph (step syms) pure_call pure_call (graph (step syms)));
        [intros y w _ executed; exact executed|].
        apply owp_infer_any. intros next hnext. now split. }
   intros v [executed _]. exact executed.
 - eapply owp_mono.
   2: { eapply (owp_graph (step syms) pure_call pure_call (graph (step syms)));
        [intros y w _ executed; exact executed|].
        apply owp_annotate_any. intros next hnext. now split. }
   intros v [executed _]. exact executed.
 - eapply owp_mono.
   2: { eapply (owp_graph (step syms) pure_call pure_call (graph (step syms)));
        [intros y w _ executed; exact executed|].
        apply owp_project_any. intros next hnext. now split. }
   intros v [executed _]. exact executed.
Qed.

Theorem mutual_pure_graph c v : pure_call c ->
 graph (mutual_step syms groups) c v -> graph (step syms) c v.
Proof.
 intros pure executed.
 exact (funind_graph _ _ _ _ _ mutual_pure_funind pure executed).
Qed.
End Source.

Section OrdinarySource.
Variable ordinary_syms : symbols.

Lemma mutual_source_reference_ordinary env n us t :
 mutual_source_reference ordinary_syms [] env n us = IOk t ->
 tr ordinary_syms env (XConst n us) = IOk t.
Proof.
 unfold mutual_source_reference. destruct (symbol_of ordinary_syms n) as [symbol|e|e];
 cbn [ibind]; try discriminate. destruct symbol; exact (fun h => h).
Qed.

Theorem mutual_source_ordinary env e t :
 mutual_source_term ordinary_syms [] env e = IOk t -> tr ordinary_syms env e = IOk t.
Proof.
 induction e as [i|l|n us|f ihf a iha|n a iha b ihb|n a iha b ihb|n a iha v ihv b ihb|tn j c ihc|s|s]
   in t |- *; cbn [mutual_source_term]; try (exact (fun h => h)).
 - apply mutual_source_reference_ordinary.
 - destruct (mutual_source_term ordinary_syms [] env a) as [ta|e|e] eqn:arg;
     cbn [ibind]; try discriminate.
   destruct (mutual_source_term ordinary_syms [] env f) as [tf|e|e] eqn:fn;
     cbn [ibind]; try discriminate.
   intro built. cbn [tr]. rewrite (iha ta eq_refl), (ihf tf eq_refl). exact built.
 - destruct (mutual_source_term ordinary_syms [] env b) as [tb|e|e] eqn:body;
     cbn [ibind]; try discriminate.
   destruct (mutual_source_term ordinary_syms [] env a) as [ta|e|e] eqn:dom;
     cbn [ibind]; try discriminate.
   intro built. cbn [tr]. rewrite (ihb tb eq_refl), (iha ta eq_refl). exact built.
 - destruct (mutual_source_term ordinary_syms [] env b) as [tb|e|e] eqn:body;
     cbn [ibind]; try discriminate.
   destruct (mutual_source_term ordinary_syms [] env a) as [ta|e|e] eqn:dom;
     cbn [ibind]; try discriminate.
   intro built. cbn [tr]. rewrite (ihb tb eq_refl), (iha ta eq_refl). exact built.
 - destruct (mutual_source_term ordinary_syms [] env b) as [tb|e|e] eqn:body;
     cbn [ibind]; try discriminate.
   destruct (mutual_source_term ordinary_syms [] env a) as [ta|e|e] eqn:dom;
     cbn [ibind]; try discriminate.
   destruct (mutual_source_term ordinary_syms [] env v) as [tv|e|e] eqn:val;
     cbn [ibind]; try discriminate.
   intro built. cbn [tr]. rewrite (ihb tb eq_refl), (iha ta eq_refl), (ihv tv eq_refl). exact built.
 - destruct (mutual_source_term ordinary_syms [] env c) as [tc|e|e] eqn:major;
     cbn [ibind]; try discriminate.
   intro built. cbn [tr]. rewrite (ihc tc eq_refl). exact built.
Qed.

End OrdinarySource.

Section Annotation.
Variable ds : list xdecl.
Local Definition syms := symbol_table ds.
Variable groups : list (list xind).


Lemma mutual_source_reference_plain env n us t :
 mutual_source_reference syms groups env n us = IOk t -> pplain t.
Proof.
 unfold mutual_source_reference.
 destruct (symbol_of syms n) as [symbol|e|e]; cbn [ibind]; try discriminate.
 destruct symbol as [c|i|i k|i r|q]; cbn; try (change (tr syms env (XConst n us) = IOk t -> pplain t);
   apply (tr_pplain ds env (XConst n us) t)).
 all: destruct (mutual_group_for groups (xi_name i)) as [members|];
   [|change (tr syms env (XConst n us) = IOk t -> pplain t);
     apply (tr_pplain ds env (XConst n us) t)].
 all: destruct (nth_i members 0); cbn [ibind]; try discriminate.
 all: destruct (mutual_member_index (xi_name i) members); cbn [ibind]; try discriminate.
 all: destruct (imap (level env) us) as [sorts|e|e]; cbn [ibind]; try discriminate.
 all: match goal with |- context [if ?test then _ else _] => destruct test end;
   try discriminate.
 all: destruct (instance_of sorts); cbn [ibind]; try discriminate.
 all: intros [= <-]; exact I.
Qed.

Lemma mutual_source_pplain env e t : mutual_source_term syms groups env e = IOk t -> pplain t.
Proof.
  induction e as [i|l|n us|f ihf a iha|n a iha b ihb|n a iha b ihb|n a iha v ihv b ihb|tn j c ihc|s|s]
    in t |- *; cbn [mutual_source_term].
  - now intros [= <-].
  - destruct level; cbn; try discriminate. now intros [= <-].
  - apply mutual_source_reference_plain.
  - destruct (mutual_source_term _ _ _ a) as [ta| |]; cbn [ibind]; try discriminate.
    destruct (mutual_source_term _ _ _ f) as [tf| |]; cbn [ibind]; try discriminate. intros [= <-]. now apply pplain_app.
  - destruct (mutual_source_term _ _ _ b) as [tb| |]; cbn [ibind]; try discriminate.
    destruct (mutual_source_term _ _ _ a) as [ta| |]; cbn [ibind]; try discriminate. intros [= <-]. now split.
  - destruct (mutual_source_term _ _ _ b) as [tb| |]; cbn [ibind]; try discriminate.
    destruct (mutual_source_term _ _ _ a) as [ta| |]; cbn [ibind]; try discriminate. intros [= <-]. now split.
  - destruct (mutual_source_term _ _ _ b) as [tb| |]; cbn [ibind]; try discriminate.
    destruct (mutual_source_term _ _ _ a) as [ta| |]; cbn [ibind]; try discriminate.
    destruct (mutual_source_term _ _ _ v) as [tv| |]; cbn [ibind]; try discriminate. intros [= <-]. now repeat split.
  - destruct (mutual_source_term _ _ _ c) as [tc| |]; cbn [ibind]; try discriminate. intros [= <-].
    apply pplain_var. split; [exists tn, j; apply projection_var_spec|]. split; [now apply ihc|constructor].
  - destruct parse_decimal; [|discriminate]. destruct (_ <? _)%N; [discriminate|].
    destruct (tref _ _ []) as [tz| |] eqn:hz; cbn [ibind]; try discriminate.
    destruct (tref _ (nat_name ++ [NStr "succ"])%list []) as [tsu| |] eqn:hsu; cbn [ibind]; try discriminate.
    intros [= <-]. apply plain_pplain, plainb_nat_iter; eapply tref_plain; eassumption.
  - discriminate.
Qed.

Lemma owp_pure_restrict {A} (o : orec call cret A) Q :
 @owp (run_pre ds) (run_post ds) _ o Q ->
 @owp pure_call (run_post ds) _ o (fun _ => True) ->
 @owp pure_call (run_post ds) _ o Q.
Proof.
 induction o as [v|P k IH|x k IH]; cbn [owp]; intros h hpure.
 - exact h.
 - intro p. exact (IH p (h p) (hpure p)).
 - destruct h as [_ h]. destruct hpure as [pure hpure]. split; [exact pure|].
   intros v hv. exact (IH v (h v hv) (hpure v hv)).
Qed.

Theorem ordinary_pure_source_funind :
 funind (step syms) pure_call (run_post ds).
Proof.
 intros c pure. destruct c; cbn [pure_call] in pure; try contradiction;
   apply owp_ind_step; cbn [step].
 - eapply owp_mono.
   2: { eapply (owp_graph (step syms) pure_call iw_call (run_post ds)).
        - intros [] w h executed; try contradiction; exact executed.
        - apply owp_whnf_iw. intros [] h; try contradiction; now split. }
   intros v [executed _]. exact executed.
 - eapply owp_mono.
   2: { eapply (owp_graph (step syms) pure_call iw_call (run_post ds)).
        - intros [] w h executed; try contradiction; exact executed.
        - apply owp_infer_iw. intros [] h; try contradiction; now split. }
   intros v [executed _]. exact executed.
 - apply owp_pure_restrict; [apply step_annotate_ok|].
   apply owp_annotate_any. auto.
 - apply owp_pure_restrict; [apply step_project_ok|].
   apply owp_project_any. auto.
Qed.

Theorem mutual_pure_source_post c v : pure_call c ->
 graph (mutual_step syms groups) c v -> run_post ds c v.
Proof.
 intros pure executed. apply (mutual_pure_graph syms groups) in executed; [|exact pure].
 exact (funind_graph _ _ _ _ _ ordinary_pure_source_funind pure executed).
Qed.

Corollary mutual_annotation_source g ctx t t' :
 graph (mutual_step syms groups) (CAnnotate g ctx t) (IOk t') ->
 (rshb t = true -> rshb t' = true /\ erd t' = erd t) /\
 (genv_ok g -> pplain t -> ann t t').
Proof.
 intro executed. exact (mutual_pure_source_post (CAnnotate g ctx t) (IOk t') I executed).
Qed.

Theorem mutual_translated_annotation st env e t st' g ctx annotated :
 graph (mutual_step syms groups) (CTranslate st env e) (IOk (t,st')) ->
 graph (mutual_step syms groups) (CAnnotate g ctx t) (IOk annotated) ->
 genv_ok g ->
 mutual_source_term syms groups env e = IOk t /\ ann t annotated.
Proof.
 intros translated checked globals.
 pose proof (mutual_translate_graph syms groups st env e t st' translated) as source_term.
 pose proof (mutual_source_pplain env e t source_term) as source.
 split; [now apply (mutual_translate_graph syms groups st env e t st')|].
 exact ((proj2 (mutual_annotation_source g ctx t annotated checked)) globals source).
Qed.

Local Abbreviation gwp := (@owp (fun _ => True) (graph (mutual_step syms groups))).

Definition mutual_annotated_source env e t st :=
 exists source, mutual_source_term syms groups env e = IOk source /\
   pplain source /\ annR (st_globals st) source t.

Lemma mutual_annotated_source_ok st env e :
 gwp (translate_annotated st env e)
   (okQ (fun p => mutual_annotated_source env e (fst p) (snd p))).
Proof.
 unfold translate_annotated. apply owp_mbind. cbn [translate owp].
 split; [exact I|]. intros [[source st']|e'|e'] translated; cbn [okQ]; try exact I.
 cbv beta iota zeta. apply owp_mbind. cbn [annotate owp].
 split; [exact I|]. intros [annotated|e'|e'] checked; cbn [okQ]; try exact I.
 apply owp_mret. exists source.
 pose proof (mutual_translate_graph syms groups st env e source st' translated) as term_source.
 split; [exact term_source|]. split; [now apply (mutual_source_pplain env e)|].
 exact (mutual_annotation_source (st_globals st') [] source annotated checked).
Qed.

Lemma mutual_gwp_translate_annotated {B} st env e (k : term * istate -> M B) P :
 (forall t st', mutual_annotated_source env e t st' -> gwp (k (t,st')) (okQ P)) ->
 gwp (mbind (translate_annotated st env e) k) (okQ P).
Proof.
 intro h. apply owp_mbind. eapply owp_mono; [|apply mutual_annotated_source_ok].
 intros [[t st']|e'|e']; cbn [okQ]; auto.
Qed.

Lemma mutual_gwp_true {A} (o : orec call cret A) : gwp o (fun _ => True).
Proof.
 induction o as [v|P k IH|x k IH]; cbn [owp].
 - exact I.
 - intro p. exact (IH p).
 - split; [exact I|]. intros v _. exact (IH v).
Qed.

Lemma mutual_gwp_any_then {A B} (o : M A) (k : A -> M B) P :
 (forall a, gwp (k a) (okQ P)) -> gwp (mbind o k) (okQ P).
Proof.
 intro h. apply owp_mbind. eapply owp_mono; [|apply mutual_gwp_true].
 intros [a|e|e] _; cbn [okQ]; auto.
Qed.

(** Local constructor correspondence. The annotation environment is recorded
    explicitly; its namespace invariant belongs to the surrounding declaration
    invariant, not to a new kernel assumption. *)
Definition mutual_constructor_source env owner member nparams params c
    (out : Env.constructor_body) :=
 exists source annotated g fields args u,
   mutual_source_term syms groups env (xk_type c) = IOk source /\
   pplain source /\ annR g source annotated /\
   rename params annotated = IOk out.(Env.cstr_type) /\
   products out.(Env.cstr_type) = (List.app (params_of nparams out.(Env.cstr_type)) fields,
                                   snd (products out.(Env.cstr_type))) /\
   deapp (snd (products out.(Env.cstr_type))) = (tInd (mkInd owner member) u,args) /\
   out.(Env.cstr_name) = show_name (xk_name c) /\
   out.(Env.cstr_args) = List.rev fields /\
   out.(Env.cstr_indices) = skipn nparams args /\
   out.(Env.cstr_arity) = xk_nfields c /\ List.length fields = xk_nfields c.

Lemma mutual_build_constructor_source env uctx mask owner member nparams params st c :
 gwp (mutual_build_ctor env uctx mask owner member nparams params st c)
   (okQ (fun p => mutual_constructor_source env owner member nparams params c (fst p))).
Proof.
 unfold mutual_build_ctor. apply mutual_gwp_translate_annotated.
 intros annotated st1 (source & source_term & source_plain & source_annotation).
 cbv beta iota zeta.
 destruct (negb (Nat.eqb _ _)); [exact I|].
 apply mutual_gwp_any_then. intro st2. apply owp_mbind.
 destruct (rename params annotated) as [ty|e|e] eqn:renamed;
   cbn [mlift owp okQ]; try exact I.
 destruct (products ty) as [binders result] eqn:telescope. apply owp_mbind.
 destruct (drop nparams binders) as [fields|e|e] eqn:rest;
   cbn [mlift owp okQ]; try exact I.
 destruct (negb (Nat.eqb (List.length fields) (xk_nfields c))) eqn:count; [exact I|].
 destruct (deapp result) as [head args] eqn:conclusion.
 apply owp_mbind. destruct head; try exact I.
 match goal with |- context[eq_inductive ?ind (mkInd owner member)] =>
   destruct (eq_inductive ind (mkInd owner member)) eqn:family; [|exact I] end.
 cbn [mret owp okQ]. apply owp_mbind.
 destruct (drop nparams args) as [indices|e|e] eqn:indices_ok;
   cbn [mlift owp okQ]; try exact I.
 apply owp_mret.
 match type of conclusion with _ = (tInd _ ?universes, _) =>
   exists source, annotated, (st_globals st1), fields, args, universes end.
 cbn [fst Env.cstr_type Env.cstr_name Env.cstr_args Env.cstr_indices Env.cstr_arity].
 apply negb_false_iff, Nat.eqb_eq in count.
 apply eqb_eq in family. subst.
 apply drop_ok in rest as [field_eq _].
 apply drop_ok in indices_ok as [index_eq _].
 split; [exact source_term|]. split; [exact source_plain|].
 split; [exact source_annotation|]. split; [exact renamed|].
 split.
 - unfold params_of. rewrite telescope. cbn [fst snd]. rewrite field_eq.
   now rewrite firstn_skipn.
 - split; [now rewrite telescope|].
   split; [reflexivity|]. split; [reflexivity|]. split; [exact index_eq|].
   split; [reflexivity|exact count].
Qed.
Lemma mutual_gwp_bind {A B} (o : M A) (k : A -> M B) R P :
 gwp o (okQ R) -> (forall a, R a -> gwp (k a) (okQ P)) ->
 gwp (mbind o k) (okQ P).
Proof.
 intros first next. apply owp_mbind. eapply owp_mono; [|exact first].
 intros [a|e|e]; cbn [okQ]; auto.
Qed.

Lemma mutual_gwp_smap {A B} (f : istate -> A -> M (B * istate)) R :
 (forall st x, gwp (f st x) (okQ (fun p => R x (fst p)))) ->
 forall st xs, gwp (smap f st xs) (okQ (fun p => Forall2 R xs (fst p))).
Proof.
 intros each st xs. revert st. induction xs as [|x xs IH]; intro st; cbn [smap].
 - apply owp_mret. constructor.
 - eapply mutual_gwp_bind; [apply each|]. intros [y st1] related.
   eapply mutual_gwp_bind; [apply IH|]. intros [ys st2] rest.
   apply owp_mret. now constructor.
Qed.

Local Definition mutual_arity_action env first params st i :=
 if negb (Nat.eqb (xi_nparams i) (xi_nparams first) &&
      forallb2 name_eqb (xi_univs i) (xi_univs first))
 then mdecline "mutual parameter/universe mismatch" else
 mlet (ty,st) := translate_annotated st env (xi_type i) in
 let '(ds,result) := products ty in
 if negb (Nat.eqb (List.length ds) (xi_nparams i + xi_nindices i) &&
     forallb2 (fun p q => same_term (decl_type p) (decl_type q)) params (firstn (xi_nparams i) ds))
 then mdecline "mutual arity telescope mismatch" else
 mlet ty := mlift (rename params ty) in
 mlet indices := mlift (drop (xi_nparams i) ds) in
 mlet s := (match result with tSort s => mret s | _ => mreject "mutual arity not a sort" end) in
 mret ({| Env.ind_name := show_name (xi_name i); Env.ind_indices := List.rev indices;
    Env.ind_sort := s; Env.ind_type := ty; Env.ind_kelim := IntoSProp;
    Env.ind_ctors := []; Env.ind_projs := []; Env.ind_relevance := relevance_of_sort s |},st).

Definition mutual_arity_source env first params i (body : Env.one_inductive_body) :=
 xi_nparams i = xi_nparams first /\
 forallb2 name_eqb (xi_univs i) (xi_univs first) = true /\
 exists source annotated g binders,
   mutual_source_term syms groups env (xi_type i) = IOk source /\
   pplain source /\ annR g source annotated /\
   products annotated = (binders,tSort body.(Env.ind_sort)) /\
   List.length binders = (xi_nparams i + xi_nindices i)%nat /\
   forallb2 (fun p q => same_term (decl_type p) (decl_type q))
     params (firstn (xi_nparams i) binders) = true /\
   rename params annotated = IOk body.(Env.ind_type) /\
   body.(Env.ind_name) = show_name (xi_name i) /\
   body.(Env.ind_indices) = List.rev (skipn (xi_nparams i) binders) /\
   body.(Env.ind_relevance) = relevance_of_sort body.(Env.ind_sort) /\
   body.(Env.ind_ctors) = [].

Lemma mutual_arity_action_source env first params st i :
 gwp (mutual_arity_action env first params st i)
   (okQ (fun p => mutual_arity_source env first params i (fst p))).
Proof.
 unfold mutual_arity_action.
 destruct (negb (Nat.eqb _ _ && _)) eqn:header; [exact I|].
 apply negb_false_iff, andb_true_iff in header as [parameters universes].
 apply Nat.eqb_eq in parameters.
 apply mutual_gwp_translate_annotated.
 intros annotated st1 (source & translated & plain & annotation).
 cbv beta iota zeta. destruct (products annotated) as [binders result] eqn:telescope.
 destruct (negb (Nat.eqb _ _ && _)) eqn:layout; [exact I|].
 apply negb_false_iff, andb_true_iff in layout as [count shared].
 apply Nat.eqb_eq in count.
 apply owp_mbind. destruct (rename params annotated) as [ty|e|e] eqn:renamed;
   cbn [mlift owp okQ]; try exact I.
 apply owp_mbind. destruct (drop (xi_nparams i) binders) as [indices|e|e] eqn:dropped;
   cbn [mlift owp okQ]; try exact I.
 apply owp_mbind. destruct result; cbn [mret mreject owp okQ]; try exact I.
 unfold mutual_arity_source. cbn [fst Env.ind_sort Env.ind_type Env.ind_name Env.ind_indices Env.ind_relevance].
 split; [exact parameters|]. split; [exact universes|].
 exists source, annotated, (st_globals st1), binders.
 split; [exact translated|]. split; [exact plain|]. split; [exact annotation|].
 split; [exact telescope|]. split; [exact count|]. split; [exact shared|].
 split; [exact renamed|]. split; [reflexivity|]. split; [|split; reflexivity].
 apply drop_ok in dropped as [-> _]. reflexivity.
Qed.

Theorem mutual_build_arities_source st env first members :
 gwp (mutual_build_arities st env first members)
   (okQ (fun p => let '(bodies,params,_) := p in
      Forall2 (mutual_arity_source env first params) members bodies)).
Proof.
 unfold mutual_build_arities. apply mutual_gwp_any_then. intros [first_ty st1].
 eapply mutual_gwp_bind.
 - apply mutual_gwp_smap. intros st2 i. apply mutual_arity_action_source.
 - intros [bodies st2] related. apply owp_mret. exact related.
Qed.

Lemma mutual_gwp_smap2 {A B C} (f : istate -> A -> B -> M (C * istate)) R S :
 (forall st x y, R x y -> gwp (f st x y) (okQ (fun p => S x (fst p)))) ->
 forall xs ys, Forall2 R xs ys ->
 forall st, gwp (smap2 f st xs ys) (okQ (fun p => Forall2 S xs (fst p))).
Proof.
 intros each xs ys related. induction related as [|x y xs ys h related IH]; intro st; cbn [smap2].
 - apply owp_mret. constructor.
 - eapply mutual_gwp_bind; [now apply each|]. intros [z st1] head.
   eapply mutual_gwp_bind; [apply IH|]. intros [zs st2] tail.
   apply owp_mret. now constructor.
Qed.

Lemma mutual_indexed_related {A B} (R : A -> B -> Prop) xs ys :
 Forall2 R xs ys -> forall n,
 Forall2 (fun p y => R (snd p) y) (combine (seq n (List.length xs)) xs) ys.
Proof.
 intro related. induction related; intro n; cbn; constructor; auto.
Qed.

Definition mutual_family_source env first owner params (entry : nat * xind)
    (body : Env.one_inductive_body) :=
 exists arity ctors,
   mutual_arity_source env first params (snd entry) arity /\
   Forall2 (mutual_constructor_source env owner (fst entry) (xi_nparams first) params)
           (xi_ctors (snd entry)) ctors /\
   body = mutual_finish_body arity ctors.

Definition mutual_block_emitted env uctx mask first members (st : istate) :=
 exists params bodies earlier,
   st_decls st = (kn (xi_name first) mask, Env.InductiveDecl
     {| Env.ind_finite := Finite; Env.ind_npars := xi_nparams first;
        Env.ind_npars_rec := xi_nparams first; Env.ind_params := List.rev params;
        Env.ind_bodies := bodies; Env.ind_universes := uctx; Env.ind_variance := None |}) :: earlier /\
   Forall2 (mutual_family_source env first (kn (xi_name first) mask) params)
     (combine (seq 0 (List.length members)) members) bodies /\
   Bool.eqb (mutual_block_recursive (kn (xi_name first) mask) bodies) (xi_recursive first) = true.

Theorem mutual_build_inductive_source st env uctx mask first members :
 gwp (mutual_build_inductive st env uctx mask first members)
   (okQ (mutual_block_emitted env uctx mask first members)).
Proof.
 unfold mutual_build_inductive. eapply mutual_gwp_bind; [apply mutual_build_arities_source|].
 intros [[arities params] st1] related. cbv beta iota zeta in related |- *.
 eapply mutual_gwp_bind.
 - eapply mutual_gwp_smap2 with
     (R := fun entry body => mutual_arity_source env first params (snd entry) body)
     (S := mutual_family_source env first (kn (xi_name first) mask) params).
   + intros st2 [j i] body arity. cbv beta iota zeta in arity |- *.
     eapply mutual_gwp_bind.
     * apply mutual_gwp_smap. intros st3 c. apply mutual_build_constructor_source.
     * intros [ctors st3] constructors. apply owp_mret.
       exists body, ctors. split; [exact arity|]. split; [exact constructors|reflexivity].
   + now apply mutual_indexed_related.
 - intros [bodies st2] sources. destruct negb eqn:approved; [exact I|]. apply owp_mret.
   exists params, bodies, (st_decls st2). split; [reflexivity|].
   split; [exact sources|]. now apply negb_false_iff in approved.
Qed.

End Annotation.

(** Completed imports retain their resolver result and actual translation
    graph, so the call-level correspondences above apply to that execution. *)
Theorem mutual_import_execution f raw :
 import_lean_mutual f ↦ ImportOk raw ->
 exists resolved groups st R,
   mutual_resolve_lines rs_init [] (lf_lines f) = IOk (resolved,groups) /\
   graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
     (CImport st_init (List.rev (rs_decls resolved))) (IOk st) /\
   raw = {| Env.universes := ContextSet.empty; Env.declarations := st_decls st;
            Env.retroknowledge := R |}.
Proof.
 unfold import_lean_mutual.
 destruct (mutual_resolve_lines rs_init [] (lf_lines f)) as [[resolved groups]|e|e] eqn:resolution.
 2,3: intros [_ returned]; specialize (returned I); discriminate.
 intros completed.
 destruct (translator_pfix (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
   (CImport st_init (List.rev (rs_decls resolved)))) as [domain value] eqn:computation.
 destruct completed as [[defined proof] returned]. cbn in defined, proof, returned.
 specialize (returned (ex_intro _ defined proof)). cbn in returned.
 assert (executed : translator_pfix
   (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
   (CImport st_init (List.rev (rs_decls resolved))) ↦ value defined).
 { rewrite computation. split; [exact defined|]. intros other. cbn.
   f_equal. apply isprop. }
 apply translator_pfix_graph in executed.
 destruct (value defined) as [st|e|e]; cbn in returned; try discriminate.
 injection returned as <-. exists resolved, groups, st. eexists.
 split; [reflexivity|]. split; [exact executed|reflexivity].
Qed.

Corollary mutual_file_execution input raw :
 import_mutual_file input ↦ ImportOk raw ->
 exists f, parse_lean input = Some f /\ import_lean_mutual f ↦ ImportOk raw.
Proof.
 unfold import_mutual_file. destruct (parse_lean input) as [f|] eqn:parsed.
 - intro completed. exists f. split; [reflexivity|exact completed].
 - intros [_ returned]. specialize (returned I). discriminate.
Qed.

Section RecursorRules.
Variable ds : list xdecl.
Local Definition recursor_syms := symbol_table ds.
Variable groups : list (list xind).
Local Abbreviation gwp := (@owp (fun _ => True) (graph (mutual_step recursor_syms groups))).

(** The actual exported rule is retained, rather than postulating a new branch
    equation for the emitted fixpoint. The latter is a separate obligation. *)
Definition mutual_rule_source env r prefix total cd b : Prop :=
 exists rule rhs,
   filter (fun q => String.eqb (show_name (xru_ctor q)) (Env.cstr_name cd)) (xrec_rules r) = [rule] /\
   xru_nfields rule = List.length (Env.cstr_args cd) /\
   mutual_source_term recursor_syms groups env (xru_rhs rule) = IOk rhs /\
   pplain rhs /\
   bcontext b = map decl_name (Env.cstr_args cd) /\
   bbody b = app rhs (List.app
     (map (lift0 (List.length (Env.cstr_args cd))) (vars prefix total))
     (vars (List.length (Env.cstr_args cd)) (List.length (Env.cstr_args cd)))).

Local Definition mutual_rule_action env r prefix total st cd : M (branch term * istate) :=
 mlet q := (match filter (fun q => String.eqb (show_name (xru_ctor q)) (Env.cstr_name cd)) (xrec_rules r) with
   | [q] => mret q | _ => mreject "missing/duplicate nested recursor rule" end) in
 let nf := List.length (Env.cstr_args cd) in
 if negb (Nat.eqb (xru_nfields q) nf) then mreject "nested recursor rule field count mismatch" else
 mlet (rhs, st) := translate st env (xru_rhs q) in
 mret ({| bcontext := map decl_name (Env.cstr_args cd);
   bbody := app rhs (List.app (map (lift0 nf) (vars prefix total)) (vars nf nf)) |}, st).

Lemma mutual_rule_action_source env r prefix total st cd :
 gwp (mutual_rule_action env r prefix total st cd)
   (okQ (fun p => mutual_rule_source env r prefix total cd (fst p))).
Proof.
 unfold mutual_rule_action. apply owp_mbind.
 destruct (filter _ _) as [|rule rules] eqn:selected;
   cbn [mret mreject owp okQ]; try exact I.
 destruct rules; cbn [mret mreject owp okQ]; try exact I.
 cbv beta iota zeta.
 destruct (negb (Nat.eqb (xru_nfields rule) (List.length (Env.cstr_args cd)))) eqn:count; cbn [mreject owp okQ]; try exact I.
 apply owp_mbind. cbn [translate owp]. split; [exact I|].
 intros [[rhs st']|error|error] translated; cbn [okQ]; try exact I.
 apply owp_mret. cbn [fst]. exists rule, rhs. repeat split; try reflexivity; try exact selected.
 - apply negb_false_iff, Nat.eqb_eq in count. exact count.
 - exact (mutual_translate_graph recursor_syms groups st env (xru_rhs rule) rhs st' translated).
 - eapply mutual_source_pplain. exact (mutual_translate_graph recursor_syms groups st env (xru_rhs rule) rhs st' translated).
Qed.

Theorem mutual_rule_traversal_source env r prefix total st constructors :
 gwp (smap (mutual_rule_action env r prefix total) st constructors)
   (okQ (fun p => Forall2 (mutual_rule_source env r prefix total) constructors (fst p))).
Proof. apply mutual_gwp_smap. intros. apply mutual_rule_action_source. Qed.

Definition mutual_rec_body_source env i st r ty (out : def term) :=
 exists binders result major exposed head args ii iu mb ib motive motive_args branches,
   products ty = (binders,result) /\
   List.length binders = xrec_nparams r + xrec_nmotives r + xrec_nminors r + xrec_nindices r + 1 /\
   nth_i binders (List.length binders - 1) = IOk major /\
   graph (mutual_step recursor_syms groups) (CWhnf (st_globals st) (decl_type major)) (IOk exposed) /\
   deapp exposed = (head,args) /\ head = tInd ii iu /\
   idecl (st_globals st) ii = IOk (mb,ib) /\
   List.length (Env.ind_indices ib) = xrec_nindices r /\
   List.length args = Env.ind_npars mb + List.length (Env.ind_indices ib) /\
   List.length (xrec_rules r) = List.length (Env.ind_ctors ib) /\
   deapp result = (motive,motive_args) /\
   Forall2 (mutual_rule_source env r
     (xrec_nparams r + xrec_nmotives r + xrec_nminors r) (List.length binders))
     (Env.ind_ctors ib) branches /\
   rec_body env (nonrecursive_inductive i) r (kn_rec (xrec_name r) 0) ii mb ib ty binders
     (List.length binders) (xrec_nparams r + xrec_nmotives r + xrec_nminors r)
     (List.length (Env.ind_indices ib))
     {| puinst := iu; pparams := map (lift0 1) (firstn (Env.ind_npars mb) args);
        pcontext := with_relevance (binder []) (Env.ind_relevance ib) :: map decl_name (Env.ind_indices ib);
        preturn := app (lift0 (List.length (Env.ind_indices ib) + 1) motive)
          (List.app (vars (List.length (Env.ind_indices ib)) (List.length (Env.ind_indices ib) + 1)) [rel 0]);
        pinvert := Some (vars (List.length (Env.ind_indices ib)) (List.length (Env.ind_indices ib) + 1)) |}
     branches = IOk (dbody out) /\
   dname out = binder (xrec_name r) /\ dtype out = ty /\ rarg out = List.length binders - 1.

Theorem mutual_nested_rec_body_source env i st r ty :
 gwp (nested_rec_body i env st r ty)
   (okQ (fun p => mutual_rec_body_source env i st r ty (fst p))).
Proof.
 unfold nested_rec_body.
 destruct (products ty) as [binders result] eqn:telescope. cbv beta iota zeta.
 destruct (negb (Nat.eqb (List.length binders)
   (xrec_nparams r + xrec_nmotives r + xrec_nminors r + xrec_nindices r + 1))) eqn:total;
   cbn [mreject owp okQ]; try exact I.
 apply owp_mbind. destruct (nth_i binders (List.length binders - 1)) as [major|error|error] eqn:major_at;
   cbn [mlift owp okQ]; try exact I.
 cbv beta iota zeta. apply owp_mbind. cbn [whnf owp]. split; [exact I|].
 intros [exposed|error|error] whnf_source; cbn [okQ]; try exact I. cbv beta iota zeta.
 destruct (deapp exposed) as [head args] eqn:exposed_at.
 apply owp_mbind. destruct head; cbn [mret mdecline owp okQ]; try exact I.
 cbv beta iota zeta. apply owp_mbind.
 match goal with |- context [idecl ?g ?ii] => destruct (idecl g ii) as [[mb ib]|error|error] eqn:member_at end;
   cbn [mlift owp okQ]; try exact I.
 cbv beta iota zeta.
 match goal with |- context [if ?check then _ else _] => destruct check eqn:counts end;
   cbn [mreject owp okQ]; try exact I.
 destruct (deapp result) as [motive motive_args] eqn:motive_at.
 apply owp_mbind. eapply owp_mono; [|apply mutual_rule_traversal_source].
 intros [[branches st']|error|error] related; cbn [okQ] in related |- *; try exact I.
 cbv beta iota zeta. apply owp_mbind.
 match goal with |- context [rec_body ?a ?b ?c ?d ?e ?f ?g ?h ?j ?k ?l ?m ?n ?o] =>
   destruct (rec_body a b c d e f g h j k l m n o) as [body|error|error] eqn:body_at end;
   cbn [mlift owp okQ]; try exact I.
 cbv beta iota zeta. apply owp_mret. cbn [fst].
 unfold mutual_rec_body_source.
 eexists binders, result, major, exposed, _, args, _, _, mb, ib, motive, motive_args, branches.
 repeat split; try reflexivity; try eassumption.
 - now apply negb_false_iff, Nat.eqb_eq in total.
 - apply orb_false_iff in counts as [both _]. apply orb_false_iff in both as [indices _].
   now apply negb_false_iff, Nat.eqb_eq in indices.
 - apply orb_false_iff in counts as [both _]. apply orb_false_iff in both as [_ arity].
   now apply negb_false_iff, Nat.eqb_eq in arity.
 - apply orb_false_iff in counts as [_ rules]. now apply negb_false_iff, Nat.eqb_eq in rules.
Qed.
End RecursorRules.

(** The native emission phase records exactly which source definitions are
    annotated and which constants are pushed, without a source-state axiom. *)
Section NativeEmission.
Context (ds : list xdecl) (groups : list (list xind)).
Let syms := symbol_table ds.
Local Abbreviation nwp := (@owp (fun _ => True) (graph (mutual_step syms groups))).

Local Definition native_emit_action uctx group (st : istate)
    (entry : nat * (kername * def term)) : M (unit * istate) :=
 let '(j,(key,d)) := entry in
 mlet body := annotate (st_globals st) [] (tFix (mutual_fix_defs group) j) in
 mlet s := sort_of (st_globals st) [] (dtype d) in
 mret (tt, push st key (Env.ConstantDecl
   {| Env.cst_type := dtype d; Env.cst_body := Some body;
      Env.cst_universes := uctx; Env.cst_relevance := relevance_of_sort s;
      Env.cst_quot := None |})).

Inductive native_emission_trace uctx group :
 list (nat * (kername * def term)) -> istate -> istate -> Prop :=
| net_nil st : native_emission_trace uctx group [] st st
| net_cons j key d rest st body inferred s final :
 graph (mutual_step syms groups) (CAnnotate (st_globals st) []
   (tFix (mutual_fix_defs group) j)) (IOk body) ->
 annR (st_globals st) (tFix (mutual_fix_defs group) j) body ->
 graph (mutual_step syms groups) (CInfer (st_globals st) [] (dtype d)) (IOk inferred) ->
 graph (mutual_step syms groups) (CWhnf (st_globals st) inferred) (IOk (tSort s)) ->
 native_emission_trace uctx group rest
   (push st key (Env.ConstantDecl
     {| Env.cst_type := dtype d; Env.cst_body := Some body;
        Env.cst_universes := uctx; Env.cst_relevance := relevance_of_sort s;
        Env.cst_quot := None |})) final ->
 native_emission_trace uctx group ((j,(key,d))::rest) st final.

Lemma mutual_native_action_source uctx group entry st :
 nwp (native_emit_action uctx group st entry)
   (okQ (fun p => native_emission_trace uctx group [entry] st (snd p))).
Proof.
 destruct entry as [j [key d]]. unfold native_emit_action. apply owp_mbind.
 cbn [annotate owp]. split; [exact I|].
 intros [body|error|error] annotated; cbn [okQ]; try exact I.
 cbv beta iota zeta. apply owp_mbind. unfold sort_of. apply owp_mbind.
 cbn [infer owp]. split; [exact I|].
 intros [inferred|error|error] inferred_graph; cbn [okQ]; try exact I.
 cbv beta iota zeta. apply owp_mbind. cbn [whnf owp]. split; [exact I|].
 intros [head|error|error] head_graph; cbn [okQ]; try exact I.
 destruct head; cbn [mret mreject owp okQ]; try exact I.
 econstructor; [exact annotated| |exact inferred_graph|exact head_graph|constructor].
 exact (mutual_annotation_source ds groups _ _ _ _ annotated).
Qed.

Lemma mutual_native_emission_append uctx group first st middle final :
 native_emission_trace uctx group first st middle ->
 forall rest, native_emission_trace uctx group rest middle final ->
 native_emission_trace uctx group (List.app first rest) st final.
Proof.
 intro prefix. induction prefix; intros suffix tail; cbn; [exact tail|].
 econstructor; eauto.
Qed.

Lemma mutual_native_emission_source uctx group entries st :
 nwp (smap (native_emit_action uctx group) st entries)
   (okQ (fun p => native_emission_trace uctx group entries st (snd p))).
Proof.
 revert st. induction entries as [|entry rest IH]; intro st; cbn [smap].
 - apply owp_mret. constructor.
 - eapply mutual_gwp_bind; [apply mutual_native_action_source|].
   intros [unused st1] head. eapply mutual_gwp_bind; [apply IH|].
   intros [values final] tail. apply owp_mret.
   exact (mutual_native_emission_append uctx group [entry] st st1 final head rest tail).
Qed.
Definition native_recursors_emitted env uctx mask (first : xind) (st : istate) :=
 exists rs bodies before after,
   rs = (let main := kn_rec (nested_rec_name (xi_name first) 0) mask in
     List.app (filter (fun r => Kername.eqb (kn_rec (xrec_name r) mask) main) (xi_recs first))
       (filter (fun r => negb (Kername.eqb (kn_rec (xrec_name r) mask) main)) (xi_recs first))) /\
   Forall2 (fun r d => exists origin ty, mutual_rec_body_source ds groups env first origin r ty d) rs bodies /\
   (let group := combine (map (fun r => kn_rec (xrec_name r) mask) rs) bodies in
     native_emission_trace uctx group (combine (seq 0 (List.length group)) group) before after) /\
   st_decls st = st_decls after /\ st_globals st = st_globals after.

Theorem mutual_build_recursors_native_source st env uctx mask first :
 nwp (build_mutual_recursors st env uctx mask first)
   (okQ (native_recursors_emitted env uctx mask first)).
Proof.
 unfold build_mutual_recursors.
 eapply mutual_gwp_bind.
 - apply mutual_gwp_smap with (R := fun (_ : xrec) (_ : term) => True).
   intros state r. eapply owp_mono; [|apply mutual_gwp_true].
   intros [result|error|error] ignored; exact I.
 - intros [types state1] typed.
   eapply mutual_gwp_bind.
   + eapply mutual_gwp_smap2 with
       (R := fun (_ : xrec) (_ : term) => True)
       (S := fun r d => exists origin ty, mutual_rec_body_source ds groups env first origin r ty d).
     * intros state r ty ignored. eapply owp_mono.
       2: { apply mutual_nested_rec_body_source. }
       intros [[d state2]|error|error] source; cbn [okQ]; try exact I.
       exists state, ty. exact source.
     * exact typed.
   + intros [bodies state2] related. cbv beta iota zeta in related |- *.
     apply mutual_gwp_any_then. intro own.
     destruct (existsb _ bodies); [cbn [mdecline owp okQ]; exact I|].
     eapply mutual_gwp_bind; [apply mutual_native_emission_source|].
     intros [values state3] emitted. apply owp_mret.
     eexists. exists bodies, state2, state3. split; [reflexivity|].
     split; [exact related|]. split; [exact emitted|]. split; reflexivity.
Qed.

Definition native_recursor_layout uctx (entry : nat * (kername * def term))
    (decl : kername * Env.global_decl) :=
 fst decl = fst (snd entry) /\
 exists body s, snd decl = Env.ConstantDecl
   {| Env.cst_type := dtype (snd (snd entry)); Env.cst_body := Some body;
      Env.cst_universes := uctx;
      Env.cst_relevance := relevance_of_sort s; Env.cst_quot := None |}.

Lemma mutual_native_emission_declarations uctx group entries before after :
 native_emission_trace uctx group entries before after ->
 exists records,
   st_decls after = List.app (List.rev records) (st_decls before) /\
   Forall2 (native_recursor_layout uctx) entries records.
Proof.
 intro emitted. induction emitted as
   [st|j key d rest st body inferred s final annotated annotation inferred_graph head_graph tail IH].
 - exists []. split; [reflexivity|constructor].
 - destruct IH as [records [decls related]].
   exists ((key,Env.ConstantDecl
     {| Env.cst_type := dtype d; Env.cst_body := Some body;
        Env.cst_universes := uctx; Env.cst_relevance := relevance_of_sort s;
        Env.cst_quot := None |})::records).
   split.
   + cbn [List.rev]. rewrite <- List.app_assoc. exact decls.
   + constructor; [|exact related]. split; [reflexivity|]. exists body,s. reflexivity.
Qed.
End NativeEmission.

Section AnnotatedNativeComputation.
Variable ds : list xdecl.
Variable groups : list (list xind).

Definition native_recursor_equation group uctx (entry : nat * (kername * def term))
    (decl : kername * Env.global_decl) :=
 fst decl = fst (snd entry) /\
 exists definitions unfolded s,
   snd decl = Env.ConstantDecl
     {| Env.cst_type := dtype (snd (snd entry));
        Env.cst_body := Some (tFix definitions (fst entry));
        Env.cst_universes := uctx; Env.cst_relevance := relevance_of_sort s;
        Env.cst_quot := None |} /\
   native_mutual_unfold definitions (fst entry) = Some (rarg (snd (snd entry)), unfolded) /\
   erd unfolded = erd (mutual_expand_refs (native_mutual_refs group)
     (native_mutual_values (native_mutual_definitions group)) 0 (dbody (snd (snd entry)))).

Theorem mutual_native_emission_equations uctx group entries before after :
 Forall (fun entry => rshb (dtype (snd entry)) = true /\ rshb (dbody (snd entry)) = true) group ->
 Forall (fun entry => nth_error group (fst entry) = Some (snd entry)) entries ->
 native_emission_trace ds groups uctx group entries before after ->
 exists records,
   st_decls after = List.app (List.rev records) (st_decls before) /\
   Forall2 (native_recursor_equation group uctx) entries records.
Proof.
 intros supported indexed emitted. revert indexed.
 induction emitted as
   [st|j key d rest st body inferred s final annotated annotation inferred_graph head_graph tail IH];
   intro indexed.
 - exists []. split; [reflexivity|constructor].
 - pose proof (Forall_inv indexed) as selected.
   destruct (IH (Forall_inv_tail indexed)) as [records [decls related]].
   destruct (mutual_annotated_native_unfold (st_globals st) group j key d body
      selected annotation (native_mutual_rshb group j supported))
      as [definitions [unfolded [shape [computation erasure]]]].
   exists ((key, Env.ConstantDecl
     {| Env.cst_type := dtype d; Env.cst_body := Some body;
        Env.cst_universes := uctx; Env.cst_relevance := relevance_of_sort s;
        Env.cst_quot := None |})::records).
   split.
   + cbn [List.rev]. rewrite <- List.app_assoc. exact decls.
   + constructor; [|exact related]. split; [reflexivity|].
     exists definitions,unfolded,s. split; [now rewrite shape|].
     split; assumption.
Qed.

Lemma mutual_indexed_entries {A} (xs : list A) : forall offset,
 Forall (fun entry => offset <= fst entry /\
   nth_error xs (fst entry - offset) = Some (snd entry))
   (combine (seq offset (List.length xs)) xs).
Proof.
 induction xs as [|x xs IH]; intro offset; cbn; [constructor|].
 constructor.
 - change (offset <= offset /\ nth_error (x::xs) (offset-offset) = Some x).
   split; [lia|]. now rewrite Nat.sub_diag.
 - apply Forall_forall. intros [index value] present.
   pose proof (IH (S offset)) as tail.
   apply Forall_forall with (x:=(index,value)) in tail; [|exact present].
   destruct tail as [bound selected]. cbn in *.
   split; [lia|]. replace (index-offset) with (S(index-S offset)) by lia.
   exact selected.
Qed.

Corollary mutual_native_group_emission_equations uctx group before after :
 Forall (fun entry => rshb (dtype (snd entry)) = true /\ rshb (dbody (snd entry)) = true) group ->
 native_emission_trace ds groups uctx group
   (combine (seq 0 (List.length group)) group) before after ->
 exists records,
   st_decls after = List.app (List.rev records) (st_decls before) /\
   Forall2 (native_recursor_equation group uctx)
     (combine (seq 0 (List.length group)) group) records.
Proof.
 intros supported emitted. eapply mutual_native_emission_equations; [exact supported| |exact emitted].
 pose proof (mutual_indexed_entries group 0) as indexed.
 apply Forall_forall. intros entry present.
 apply Forall_forall with (x:=entry) in indexed; [|exact present].
 destruct indexed as [bound selected]. now rewrite Nat.sub_0_r in selected.
Qed.
End AnnotatedNativeComputation.
