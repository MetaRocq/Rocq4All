(* Distributed under the terms of the MIT license. *)
(** Source expression readback from the references actually executed by a
    completed import, rather than a caller-supplied global metadata invariant. *)
From Stdlib Require Import List NArith Bool.
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import LeanAst LeanFormat LeanQuotient LeanTranslate LeanTranslateRun
 LeanNorm LeanNormProps LeanBack LeanBackInj LeanErase LeanReadbackTerm
 LeanMutualTranslate LeanMutualTranslateRun LeanMutualReadbackTerm LeanMutualBack
 LeanMutualDone LeanMutualResolve LeanMutualFamilyMetadata LeanMutualReferenceAvailability.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateNestedKernel
 TemplateMutualImport TemplateMutualRecursorPersistence.
Import ListNotations.

Lemma mutual_graph_prefix_owp ds groups a (operation : orec call cret (cret a)) result
 B (anchor : orec call cret B) :
 orec_graph (mutual_step (symbol_table ds) groups) operation result ->
 (forall target, mutual_call_prefix ds groups target _ operation ->
   mutual_call_prefix ds groups target _ anchor) ->
 forall Q,
 @owp (fun _ => True)
   (fun request response => graph (mutual_step (symbol_table ds) groups) request response /\
     mutual_call_prefix ds groups request _ anchor) _ operation Q -> Q result.
Proof.
 intros executed. induction executed;intros embeds Q ready;cbn [owp] in ready.
 - exact ready.
 - eapply IHexecuted;[|apply ready].
   intros target reached. apply embeds. econstructor;exact reached.
 - eapply IHexecuted2.
   + intros target reached. apply embeds. eapply DonePrefixNext;eassumption.
   + apply (proj2 ready). split;[exact executed1|apply embeds;constructor].
Qed.

Lemma mutual_read_executed_reference ds groups G ns mask env uctx ce name us ss t xs symbol :
 universe_context ns mask = IOk (env,uctx) -> cenv_at ns mask = Some ce ->
 symbol_of (symbol_table ds) name = IOk symbol ->
 imap (level env) us = IOk ss -> omap (ce_level ce) us = Some xs ->
 mutual_source_reference (symbol_table ds) groups env name us = IOk t ->
 mutual_checked_source_specialization groups G symbol (sort_mask ss) ->
 mutual_lean_of_term G (bea ns mask) t = Some (XConst (canon_name name) xs).
Proof.
 intros context canonical found levels source_levels translated metadata.
 destruct (uctx_at _ _ _ _ context) as [cs [header [constraints generated]]].
 subst env. pose proof (symbol_kinds ds name symbol found) as owned.
 unfold mutual_source_reference in translated. rewrite found in translated. cbn [ibind] in translated.
 assert (ordinary : tr (symbol_table ds) (fst (fst (ugen ns mask 0 0))) (XConst name us) = IOk t ->
   (match symbol with SymI source | SymK source _ =>
      mutual_group_for groups (xi_name source) = None | _ => True end) ->
   mutual_lean_of_term G (bea ns mask) t = Some (XConst (canon_name name) xs)).
 { cbn [tr]. rewrite levels. cbn [ibind]. unfold tref. rewrite found. cbn [ibind].
   destruct Nat.ltb;[discriminate|]. destruct (negb _) eqn:arity;[discriminate|].
   apply negb_false_iff,Nat.eqb_eq in arity.
   destruct (instance_of ss) as [u|err|err] eqn:instance;cbn [ibind];try discriminate.
   intros [= <-] ungrouped.
   pose proof (read_instance _ _ _ _ _ _ _ canonical levels instance source_levels) as read_universes.
   pose proof (sort_mask_shiftr ss) as bounded. rewrite arity in bounded.
   destruct symbol as [c|i|i k|i r|q];cbn [mutual_checked_source_specialization] in metadata;
     cbn [symbol_univs] in arity,bounded;
     cbn [ref_term mutual_lean_of_term];try (unfold ind;cbv iota).
   - destruct owned as [member <-]. destruct metadata as [c' [lookup [presence universe]]].
     rewrite decode_kn_kn. unfold reference_of. rewrite decode_kn_kn,universe,bounded.
     cbn [N.eqb]. rewrite <- arity,read_universes. reflexivity.
   - destruct owned as [member <-].
     rewrite (family_reference_target_singleton groups i (sort_mask ss) ungrouped) in metadata. cbn [inductive_mind] in metadata.
     destruct metadata as [universe [named constructors]]. rewrite named.
     unfold reference_of. cbn [inductive_mind]. rewrite decode_kn_kn,universe,bounded.
     cbn [N.eqb]. rewrite <- arity,read_universes. reflexivity.
   - destruct owned as [member [c [selected <-]]].
     rewrite (family_reference_target_singleton groups i (sort_mask ss) ungrouped) in metadata. cbn [inductive_mind] in metadata.
     destruct metadata as [universe [named constructors]]. rewrite (constructors k c selected).
     unfold reference_of. cbn [inductive_mind]. rewrite decode_kn_kn,universe,bounded.
     cbn [N.eqb]. rewrite <- arity,read_universes. reflexivity.
   - destruct owned as [member <-]. rewrite decode_kn_rec. unfold reference_of.
     rewrite decode_kn_rec,metadata,bounded. cbn [N.eqb]. rewrite <- arity,read_universes. reflexivity.
   - destruct owned as [member <-]. destruct metadata as [pc [cc [own [lookup [cert [universe rest]]]]]].
     rewrite decode_kn_kn. unfold reference_of. rewrite decode_kn_kn,universe,bounded.
     cbn [N.eqb]. rewrite <- arity,read_universes. reflexivity. }
 destruct symbol as [c|i|i k|i r|q];try (apply ordinary;[exact translated|exact I]).
 all: destruct (mutual_group_for groups (xi_name i)) as [members|] eqn:group;
   [|apply ordinary;[exact translated|reflexivity]].
 all: destruct (nth_i members 0) as [first|err|err] eqn:head;cbn [ibind] in translated;try discriminate.
 all: destruct (mutual_member_index (xi_name i) members) as [j|] eqn:member;
   cbn [ibind] in translated;try discriminate.
 all: rewrite levels in translated;cbn [ibind] in translated.
 all: match type of translated with context[if ?test then _ else _] =>destruct test eqn:valid end;
   [discriminate|].
 all: apply orb_false_iff in valid as [arity limit];apply negb_false_iff,Nat.eqb_eq in arity.
 all: destruct (instance_of ss) as [u|err|err] eqn:instance;cbn [ibind] in translated;try discriminate.
 all: injection translated as <-.
 all: cbn [mutual_checked_source_specialization] in metadata.
 all: rewrite (family_reference_target_group groups i members first j (sort_mask ss) group head member) in metadata.
 all: cbn [inductive_mind] in metadata.
 all: destruct metadata as [universe [named constructors]].
 all: cbn [symbol_univs] in arity.
 all: pose proof (sort_mask_shiftr ss) as bounded;rewrite arity in bounded.
 - destruct owned as [source <-]. cbn [mutual_lean_of_term]. rewrite named.
   unfold reference_of. cbn [inductive_mind]. rewrite decode_kn_kn,universe,bounded.
   cbn [N.eqb]. rewrite <- arity,(read_instance _ _ _ _ _ _ _ canonical levels instance source_levels).
   reflexivity.
 - destruct owned as [source [c [selected <-]]]. cbn [mutual_lean_of_term]. rewrite (constructors k c selected).
   unfold reference_of. cbn [inductive_mind]. rewrite decode_kn_kn,universe,bounded.
   cbn [N.eqb]. rewrite <- arity,(read_instance _ _ _ _ _ _ _ canonical levels instance source_levels).
   reflexivity.
Qed.

(** This syntactic scope states explicitly that natural-literal synthesis,
    projections and strings take other translation paths. It includes all
    reference expressions, applications and binders. *)
Fixpoint mutual_reference_expr (e : xexpr) : Prop :=
 match e with
 | XApp f a => mutual_reference_expr f /\ mutual_reference_expr a
 | XLam _ a b | XPi _ a b => mutual_reference_expr a /\ mutual_reference_expr b
 | XLet _ a v b => mutual_reference_expr a /\ mutual_reference_expr v /\ mutual_reference_expr b
 | XNat _ | XProj _ _ _ | XStr _ => False
 | _ => True
 end.

Section ExecutedExpression.
Variables (ds : list xdecl) (groups : list (list xind)) (G : benv).
Variables (ns : list lean_name) (mask : N) (env : uenv) (uctx : universes_decl) (ce : cenv).
Variable anchor : orec call cret (ires istate).
Hypothesis context : universe_context ns mask = IOk (env,uctx).
Hypothesis canonical : cenv_at ns mask = Some ce.
Hypothesis references : forall before name us t after xs,
 mutual_call_prefix ds groups (CTranslate before env (XConst name us)) _ anchor ->
 graph (mutual_step (symbol_table ds) groups) (CTranslate before env (XConst name us)) (IOk (t,after)) ->
 omap (ce_level ce) us = Some xs ->
 mutual_lean_of_term G (bea ns mask) t = Some (XConst (canon_name name) xs).
Local Abbreviation epwp := (@owp (fun _ => True)
 (fun request response => graph (mutual_step (symbol_table ds) groups) request response /\
   mutual_call_prefix ds groups request _ anchor)).

Lemma mutual_expression_bind_translate {A} before e (next : term*istate -> M A) Q :
 (forall t after,
   graph (mutual_step (symbol_table ds) groups) (CTranslate before env e) (IOk (t,after)) ->
   mutual_call_prefix ds groups (CTranslate before env e) _ anchor ->
   epwp (next (t,after)) (okQ Q)) ->
 epwp (mbind (translate before env e) next) (okQ Q).
Proof.
 intros proceed. apply owp_mbind. cbn [translate owp]. split;[exact I|].
 intros [[t after]|err|err] [executed reached];cbn [okQ];try exact I.
 now apply proceed.
Qed.

Theorem mutual_read_executed_expression e :
 mutual_reference_expr e -> forall before t after x,
 mutual_call_prefix ds groups (CTranslate before env e) _ anchor ->
 graph (mutual_step (symbol_table ds) groups) (CTranslate before env e) (IOk (t,after)) ->
 canon_expr ce e = Some x ->
 mutual_lean_of_term G (bea ns mask) t = Some x.
Proof.
 induction e as [i|l|name us|f ihf a iha|n a iha b ihb|n a iha b ihb|n a iha v ihv b ihb|n j c ihc|s|s];
  cbn [mutual_reference_expr];intros supported before t after x reached executed normalized;
  try contradiction.
 - pose proof (mutual_translate_graph _ _ _ _ _ _ _ executed) as source.
   cbn [mutual_source_term] in source. injection source as <-.
   cbn [canon_expr] in normalized. injection normalized as <-.
   cbn [mutual_lean_of_term LeanQuotient.rel]. now rewrite N2Nat.id.
 - pose proof (mutual_translate_graph _ _ _ _ _ _ _ executed) as source.
   cbn [mutual_source_term] in source. destruct (level env l) as [sort|err|err] eqn:level;
     cbn [ibind] in source;try discriminate. injection source as <-.
   cbn [canon_expr] in normalized. destruct (ce_level ce l) as [lev|] eqn:lev_source;[|discriminate].
   injection normalized as <-. destruct (uctx_at _ _ _ _ context) as [cs [header [constraints generated]]].
   subst env. cbn [mutual_lean_of_term]. now rewrite (read_level _ _ _ _ _ _ canonical level lev_source).
 - cbn [canon_expr] in normalized. destruct (omap (ce_level ce) us) as [xs|] eqn:levels;[|discriminate].
   injection normalized as <-. eapply references;eassumption.
 - destruct supported as [sf sa]. cbn [canon_expr] in normalized.
   destruct (canon_expr ce f) as [xf|] eqn:nf;[|discriminate].
   destruct (canon_expr ce a) as [xa|] eqn:na;[|discriminate]. injection normalized as <-.
   eapply (mutual_graph_prefix_owp ds groups (CTranslate before env (XApp f a)) _ _ _ anchor executed) with
     (Q:=okQ (fun p => mutual_lean_of_term G (bea ns mask) (fst p) = Some (XApp xf xa))).
   + intros target inside. eapply mutual_call_prefix_descendant;eassumption.
   + cbn [mutual_step step_nested step step_translate].
     apply mutual_expression_bind_translate. intros ta st1 ga ra. cbv beta iota zeta.
     apply mutual_expression_bind_translate. intros tf st2 gf rf. cbv beta iota zeta.
     apply owp_mret. cbn [fst]. change (mutual_lean_of_term G (bea ns mask) (mkApps tf [ta]) = Some (XApp xf xa)).
     rewrite mutual_read_mkApps,(ihf sf _ _ _ _ rf gf eq_refl). cbn [omap].
     now rewrite (iha sa _ _ _ _ ra ga eq_refl).
 - destruct supported as [sa sb]. cbn [canon_expr] in normalized.
   destruct (canon_expr ce a) as [xa|] eqn:na;[|discriminate].
   destruct (canon_expr ce b) as [xb|] eqn:nb;[|discriminate]. injection normalized as <-.
   eapply (mutual_graph_prefix_owp ds groups (CTranslate before env (XLam n a b)) _ _ _ anchor executed) with
     (Q:=okQ (fun p => mutual_lean_of_term G (bea ns mask) (fst p) = Some (XLam (canon_name n) xa xb))).
   + intros target inside. eapply mutual_call_prefix_descendant;eassumption.
   + cbn [mutual_step step_nested step step_translate].
     apply mutual_expression_bind_translate. intros tb st1 gb rb. cbv beta iota zeta.
     apply mutual_expression_bind_translate. intros ta st2 ga ra. cbv beta iota zeta.
     apply owp_mret. cbn [fst mutual_lean_of_term option_map].
     rewrite (iha sa _ _ _ _ ra ga eq_refl),(ihb sb _ _ _ _ rb gb eq_refl).
     now rewrite name_of_binder_binder.
 - destruct supported as [sa sb]. cbn [canon_expr] in normalized.
   destruct (canon_expr ce a) as [xa|] eqn:na;[|discriminate].
   destruct (canon_expr ce b) as [xb|] eqn:nb;[|discriminate]. injection normalized as <-.
   eapply (mutual_graph_prefix_owp ds groups (CTranslate before env (XPi n a b)) _ _ _ anchor executed) with
     (Q:=okQ (fun p => mutual_lean_of_term G (bea ns mask) (fst p) = Some (XPi (canon_name n) xa xb))).
   + intros target inside. eapply mutual_call_prefix_descendant;eassumption.
   + cbn [mutual_step step_nested step step_translate].
     apply mutual_expression_bind_translate. intros tb st1 gb rb. cbv beta iota zeta.
     apply mutual_expression_bind_translate. intros ta st2 ga ra. cbv beta iota zeta.
     apply owp_mret. cbn [fst mutual_lean_of_term option_map].
     rewrite (iha sa _ _ _ _ ra ga eq_refl),(ihb sb _ _ _ _ rb gb eq_refl).
     now rewrite name_of_binder_binder.
 - destruct supported as [sa [sv sb]]. cbn [canon_expr] in normalized.
   destruct (canon_expr ce a) as [xa|] eqn:na;[|discriminate].
   destruct (canon_expr ce v) as [xv|] eqn:nv;[|discriminate].
   destruct (canon_expr ce b) as [xb|] eqn:nb;[|discriminate]. injection normalized as <-.
   eapply (mutual_graph_prefix_owp ds groups (CTranslate before env (XLet n a v b)) _ _ _ anchor executed) with
     (Q:=okQ (fun p => mutual_lean_of_term G (bea ns mask) (fst p) = Some (XLet (canon_name n) xa xv xb))).
   + intros target inside. eapply mutual_call_prefix_descendant;eassumption.
   + cbn [mutual_step step_nested step step_translate].
     apply mutual_expression_bind_translate. intros tb st1 gb rb. cbv beta iota zeta.
     apply mutual_expression_bind_translate. intros ta st2 ga ra. cbv beta iota zeta.
     apply mutual_expression_bind_translate. intros tv st3 gv rv. cbv beta iota zeta.
     apply owp_mret. cbn [fst mutual_lean_of_term option_map].
     rewrite (iha sa _ _ _ _ ra ga eq_refl),(ihv sv _ _ _ _ rv gv eq_refl),(ihb sb _ _ _ _ rb gb eq_refl).
     now rewrite name_of_binder_binder.
Qed.
End ExecutedExpression.

Lemma mutual_reference_expr_core e : mutual_reference_expr e -> core_e e.
Proof. induction e;cbn [mutual_reference_expr core_e] in *;tauto. Qed.

Lemma mutual_read_executed_annotation ds groups G ns mask env uctx ce
 (anchor : orec call cret (ires istate)) e before t after x g ctx T :
 universe_context ns mask = IOk (env,uctx) -> cenv_at ns mask = Some ce ->
 mutual_reference_expr e ->
 (forall before name us t after xs,
   mutual_call_prefix ds groups (CTranslate before env (XConst name us)) _ anchor ->
   graph (mutual_step (symbol_table ds) groups) (CTranslate before env (XConst name us)) (IOk (t,after)) ->
   omap (ce_level ce) us = Some xs ->
   mutual_lean_of_term G (bea ns mask) t = Some (XConst (canon_name name) xs)) ->
 mutual_call_prefix ds groups (CTranslate before env e) _ anchor ->
 graph (mutual_step (symbol_table ds) groups) (CTranslate before env e) (IOk (t,after)) ->
 graph (mutual_step (symbol_table ds) groups) (CAnnotate g ctx t) (IOk T) ->
 canon_expr ce e = Some x ->
 mutual_lean_of_term G (bea ns mask) T = Some x.
Proof.
 intros context canonical supported references reached translated annotated normalized.
 pose proof (mutual_translate_graph _ _ _ _ _ _ _ translated) as source.
 pose proof (mutual_source_plainb ds groups _ _ _ (mutual_reference_expr_core _ supported) source) as plain.
 pose proof (proj1 (mutual_annotation_source ds groups g ctx t T annotated) (plain_rshb t plain)) as preserved.
 rewrite <- (mutual_reader_erasure G (bea ns mask) T),(proj2 preserved),mutual_reader_erasure.
 eapply mutual_read_executed_expression;eassumption.
Qed.

(** The metadata oracle is discharged internally from actual accepted import
    execution. Universe/source canonicalization premises concern only the
    source expression; there is no cache, output-payload or annotation-typing
    certificate to provide. *)
Theorem run_mutual_import_expression_readback {tgc : TemplateGuardChecker}
 sprop input checked :
 (forall f, parse_lean input = Some f -> mutual_source_names_unique f = true) ->
 run_mutual_import sprop input ↦ MutualAccepted checked ->
 exists f resolved groups final raw,
 parse_lean input = Some f /\
 mutual_resolve_lines rs_init nil (lf_lines f) = IOk (resolved,groups) /\
 Env.declarations raw = st_decls final /\
 run_template_nested_kernel_environment sprop raw ↦ Some checked /\
 (forall ns mask env uctx ce e before t after x,
   universe_context ns mask = IOk (env,uctx) -> cenv_at ns mask = Some ce ->
   mutual_reference_expr e ->
   mutual_call_prefix (List.rev (rs_decls resolved)) groups (CTranslate before env e) _
     (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups
       (CImport st_init (List.rev (rs_decls resolved)))) ->
   graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
     (CTranslate before env e) (IOk (t,after)) ->
   canon_expr ce e = Some x ->
   mutual_lean_of_term (benv_of checked) (bea ns mask) t = Some x /\
   (forall g ctx T,
     graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
       (CAnnotate g ctx t) (IOk T) ->
     mutual_lean_of_term (benv_of checked) (bea ns mask) T = Some x)).
Proof.
 intros unique accepted.
 destruct (run_mutual_import_translated_specialization_references sprop input checked unique accepted)
   as [f [resolved [groups [final [raw [parsed [resolution [decls [checked_run metadata]]]]]]]]].
 exists f,resolved,groups,final,raw.
 split;[exact parsed|]. split;[exact resolution|]. split;[exact decls|]. split;[exact checked_run|].
 intros ns mask env uctx ce e before t after x context canonical supported reached translated normalized.
 assert (references : forall before name us t after xs,
   mutual_call_prefix (List.rev (rs_decls resolved)) groups (CTranslate before env (XConst name us)) _
     (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups
       (CImport st_init (List.rev (rs_decls resolved)))) ->
   graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
     (CTranslate before env (XConst name us)) (IOk (t,after)) ->
   omap (ce_level ce) us = Some xs ->
   mutual_lean_of_term (benv_of checked) (bea ns mask) t = Some (XConst (canon_name name) xs)).
 { intros st name us term state xs called executed levels.
   destruct (metadata st env name us term state called executed)
     as [symbol [sorts [found [universes [bounded available]]]]].
   pose proof (mutual_translate_graph _ _ _ _ _ _ _ executed) as source.
   cbn [mutual_source_term] in source. eapply mutual_read_executed_reference;eassumption. }
 split.
 - eapply mutual_read_executed_expression;eassumption.
 - intros g ctx T annotated. eapply mutual_read_executed_annotation;eassumption.
Qed.
