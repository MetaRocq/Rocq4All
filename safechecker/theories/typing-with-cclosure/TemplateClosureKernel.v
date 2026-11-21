(* Distributed under the terms of the MIT license. *)
(** A terminating optimization attempt, not execution fuel for the checker.
    Exhaustion or unsupported syntax declines to the unchanged request machine.
    Closure steps never manufacture a typing or conversion decision. *)
From MetaRocq.Utils Require Import utils PartialFixpoint CertifiedShortcut.
From MetaRocq.Template Require Import Ast AstUtils TemplateSyntaxSharing.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateClosureSyntax TemplateClosureMachine TemplateClosureProjection.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import List ssreflect.
Import ListNotations.

Module TemplateClosureKernel.
Import TemplateClosure.

Definition normalize_application c : option closure :=
 match expose c with
 | happ true fn [] => Some fn
 | happ true fn (arg::rest) =>
   match expose fn with
   | happ true f prefix => Some (applied f (prefix++arg::rest))
   | happ false f prefix => Some (raw_applied f (prefix++arg::rest))
   | redirect next => Some (applied next (arg::rest))
   | boundary value => if Ast.isApp value then None else Some (raw_applied fn (arg::rest))
   | deferred _ => None
   | _ => Some (raw_applied fn (arg::rest))
   end
 | _ => None
 end.
Lemma normalize_application_exact c next :
 normalize_application c = Some next -> readback next = readback c.
Proof.
 unfold normalize_application. pose proof (expose_exact c) as same.
 destruct (expose c); try discriminate. destruct flatten; [|discriminate].
 destruct arguments as [|arg rest]; cbn [head_readback map Ast.mkApps] in same.
 - intro moved. injection moved as <-. exact same.
 - pose proof (expose_exact function) as inner.
   destruct (expose function); try discriminate; try (intro moved;injection moved as <-;
     cbn [readback]; rewrite <- same,<-inner;reflexivity).
   + destruct flatten; intro moved; injection moved as <-; cbn [readback]; rewrite <- same,<-inner;
       cbn [head_readback]; rewrite map_app; [symmetry;exact (mkApps_assoc (readback function0) (map readback arguments) (readback arg::map readback rest))|reflexivity].
   + destruct (Ast.isApp value) eqn:nonapp; [discriminate|].
     intro moved. injection moved as <-. cbn [readback]. rewrite <- same,<-inner.
     cbn [head_readback]. destruct value; try discriminate; reflexivity.
Qed.

(** Inspect only a demanded head; the budget limits this scheduling hint,
    never the reference evaluator. *)
Fixpoint scheduler_constant fuel c : option kername :=
 match fuel with
 |0=>None
 |S fuel=>match expose c with
  |boundary(tConst key _)=>Some key
  |happ _ function _=>scheduler_constant fuel function
  |hcast value _ _=>scheduler_constant fuel value
  |redirect next=>scheduler_constant fuel next
  |_=>None
  end
 end.

Section Reference.
Context (declarations : Ast.Env.global_declarations)
 (universes : template_universe_comparison) (context : Ast.Env.context).
Local Abbreviation reference := (TemplateSplit.step declarations universes).
Local Abbreviation query := (TemplateClosureMachine.query context).

Definition atomic c : option closure :=
 match TemplateClosureProjection.select c with
 | Some field => Some field
 | None =>
   match TemplateClosureMachine.advance c with
   | Some next => Some next
   | None =>
     match normalize_application c with
     | Some next => Some next
     | None =>
       match expose c with
       | hrel index =>
         match nth_error context index with
         | Some d => option_map (fun body=>shifted (S index) 0 (raw body)) d.(TemplateBasicAst.decl_body)
         | None => None end
       | boundary (tConst key instance) =>
         match template_lookup declarations key with
         | Some (Ast.Env.ConstantDecl d) => option_map (fun body=>
             raw (shared_instance instance body)) d.(Ast.Env.cst_body)
         | _ => None end
       | boundary (tNat ind value) => Some (raw (Ast.native_nat_constructor ind value))
       | _ => None
       end
     end
   end
 end.

Lemma atomic_reference c next (result : option term) :
 atomic c = Some next -> graph reference (query next) result -> graph reference (query c) result.
Proof.
 unfold atomic. destruct (TemplateClosureProjection.select c) as [field|] eqn:selected.
 - intro moved. injection moved as <-. now apply TemplateClosureProjection.select_reference.
 - destruct (TemplateClosureMachine.advance c) as [value|] eqn:advanced.
   + intro moved. injection moved as <-. now apply TemplateClosureMachine.advance_reference.
   + destruct (normalize_application c) as [value|] eqn:normalized.
     * intro moved. injection moved as <-. unfold query,TemplateClosureMachine.query.
       now rewrite (normalize_application_exact _ _ normalized).
     * pose proof (expose_exact c) as same. destruct (expose c); try discriminate.
       -- destruct (nth_error context index) as [d|] eqn:found; [|discriminate].
          destruct d.(TemplateBasicAst.decl_body) as [body|] eqn:defined; [|discriminate].
          intros moved execution. injection moved as <-. unfold query,TemplateClosureMachine.query in *.
          rewrite <- same. cbn [head_readback]. unfold graph.
          cbn [TemplateSplit.step TemplatePartial.step TemplatePartial.whnf_step].
          rewrite found defined. cbn [template_split_import TemplatePartial.call_whnf].
          rewrite shared_lift_exact.
          econstructor; [exact execution|constructor].
       -- destruct value; try discriminate.
          ++ match goal with |- context [template_lookup declarations ?key] =>
             destruct (template_lookup declarations key) as [[d|d]|] eqn:found end; try discriminate.
             destruct d.(Ast.Env.cst_body) as [body|] eqn:defined; [|discriminate].
             intros moved execution. injection moved as <-. unfold query,TemplateClosureMachine.query in *.
             rewrite <- same. cbn [head_readback]. unfold graph.
             cbn [TemplateSplit.step TemplatePartial.step TemplatePartial.whnf_step].
             rewrite found. cbn [TemplatePartial.lift_option TemplatePartial.action_bind orec_bind].
             rewrite defined. cbn [template_split_import TemplatePartial.call_whnf].
             econstructor; [exact execution|constructor].
          ++ intros moved execution. injection moved as <-. unfold query,TemplateClosureMachine.query in *.
             rewrite <- same. cbn [head_readback]. unfold graph.
             cbn [TemplateSplit.step TemplatePartial.step TemplatePartial.whnf_step
               template_split_import TemplatePartial.call_whnf].
             econstructor; [exact execution|constructor].
Qed.

(** Congruence of full reference WHNF in a raw application function position.
    The continuation is identical, even for empty/malformed applications. *)
Lemma under_application f next args (result : option term) :
 (forall value, graph reference (query next) value -> graph reference (query f) value) ->
 graph reference (split_local (request_whnf context (tApp (readback next) (map readback args)))) result ->
 graph reference (split_local (request_whnf context (tApp (readback f) (map readback args)))) result.
Proof.
 intros replay execution. apply orec_graph_returns in execution.
 change (orec_returns reference
   (o_rec (query next) (fun answer=>template_split_import
     (TemplatePartial.action_bind (o_ret answer) (fun f'=>
       let '(head,prefix):=AstUtils.decompose_app f' in
       TemplatePartial.p_application_step declarations universes context head (prefix++map readback args))))) result) in execution.
 apply orec_returns_call_inv in execution as [value [first rest]].
 apply orec_returns_graph. change (orec_returns reference
   (o_rec (query f) (fun answer=>template_split_import
     (TemplatePartial.action_bind (o_ret answer) (fun f'=>
       let '(head,prefix):=AstUtils.decompose_app f' in
       TemplatePartial.p_application_step declarations universes context head (prefix++map readback args))))) result).
 econstructor; [now apply replay|exact rest].
Qed.

Lemma under_projection p c next (result : option term) :
 (forall value, graph reference (query next) value -> graph reference (query c) value) ->
 graph reference (split_local (request_whnf context (tProj p (readback next)))) result ->
 graph reference (split_local (request_whnf context (tProj p (readback c)))) result.
Proof.
 intros replay execution. apply orec_graph_returns in execution.
 change (orec_returns reference
   (o_rec (query next) (fun answer=>template_split_import
     (TemplatePartial.action_bind (o_ret answer) (TemplatePartial.p_projection_step context p)))) result) in execution.
 apply orec_returns_call_inv in execution as [value [first rest]].
 apply orec_returns_graph. change (orec_returns reference
   (o_rec (query c) (fun answer=>template_split_import
     (TemplatePartial.action_bind (o_ret answer) (TemplatePartial.p_projection_step context p)))) result).
 econstructor; [now apply replay|exact rest].
Qed.

Fixpoint advance depth c :=
 match atomic c with
 | Some next => Some next
 | None =>
   match depth with
   | 0 => None
   | S depth =>
     match expose c with
     | happ false fn args => option_map (fun next=>raw_applied next args) (advance depth fn)
     | hproj field value => option_map (projected field) (advance depth value)
     | _ => None
     end
   end
 end.
Theorem advance_reference depth c next (result : option term) :
 advance depth c = Some next -> graph reference (query next) result -> graph reference (query c) result.
Proof.
 induction depth as [|depth IH] in c,next,result |- *; cbn [advance];
 destruct (atomic c) as [value|] eqn:advanced.
 all: try (intro moved;injection moved as <-;now apply atomic_reference).
 - discriminate.
 - pose proof (expose_exact c) as same. destruct (expose c); try discriminate.
   + destruct flatten; [discriminate|]. destruct (advance depth function) as [value|] eqn:computed; [|discriminate].
     intros moved execution. injection moved as <-. unfold query,TemplateClosureMachine.query in *.
     rewrite <- same. cbn [head_readback].
     eapply (@under_application function value arguments result).
     * intros answer returned. exact (IH function value answer computed returned).
     * exact execution.
   + destruct (advance depth value) as [next_field|] eqn:computed; [|discriminate].
     intros moved execution. injection moved as <-. unfold query,TemplateClosureMachine.query in *.
     rewrite <- same. cbn [head_readback].
     eapply (@under_projection projection value next_field result).
     * intros answer returned. exact (IH value next_field answer computed returned).
     * exact execution.
Qed.

Definition terminal c : option term :=
 match TemplateClosureProjection.constructor_view c with
 | Some h => Some (Ast.mkApps (tConstruct h.(TemplateClosureProjection.family)
     h.(TemplateClosureProjection.ordinal) h.(TemplateClosureProjection.instance))
     (map readback h.(TemplateClosureProjection.fields)))
 | None =>
   match expose c with
   | hlambda _ _ _ | hprod _ _ _ => Some (readback c)
   | hrel index =>
     match nth_error context index with Some d=>
       match d.(TemplateBasicAst.decl_body) with None=>Some(tRel index)|_=>None end
     | _=>None end
   | boundary value =>
     match value with
     | tConst key u => match template_lookup declarations key with
       | Some (Ast.Env.ConstantDecl d) => match d.(Ast.Env.cst_body) with None=>Some value|_=>None end
       | _=>None end
     | tVar _ | tEvar _ _ | tSort _ | tProd _ _ _ | tLambda _ _ _
     | tInd _ _ | tConstruct _ _ _ | tFix _ _ | tCoFix _ _
     | tInt _ | tFloat _ | tString _ | tArray _ _ _ _ => Some value
     | _ => None end
   | _=>None
   end
 end.
Lemma terminal_reference c answer : terminal c = Some answer -> graph reference (query c) (Some answer).
Proof.
 unfold terminal. destruct (TemplateClosureProjection.constructor_view c) as [head|] eqn:constructor.
 - intro same. injection same as <-. now apply TemplateClosureProjection.constructor_view_reference.
 - pose proof (expose_exact c) as same. destruct (expose c); try discriminate.
   + destruct (nth_error context index) as [d|] eqn:found; [|discriminate].
     destruct d.(TemplateBasicAst.decl_body) eqn:defined; [discriminate|].
     intro equal. injection equal as <-. unfold query,TemplateClosureMachine.query. rewrite <- same.
     cbn [head_readback]. unfold graph. cbn [TemplateSplit.step TemplatePartial.step TemplatePartial.whnf_step].
     rewrite found defined. constructor.
   + intro equal. injection equal as <-. unfold query,TemplateClosureMachine.query. rewrite <- same.
     cbn [head_readback]. unfold graph. constructor.
   + intro equal. injection equal as <-. unfold query,TemplateClosureMachine.query. rewrite <- same.
     cbn [head_readback]. unfold graph. constructor.
   + destruct value; try (intro equal;injection equal as <-;unfold query,TemplateClosureMachine.query;
       rewrite <- same;cbn [head_readback];unfold graph;constructor); try discriminate.
     match goal with |- context [template_lookup declarations ?key] =>
             destruct (template_lookup declarations key) as [[d|d]|] eqn:found end; try discriminate.
     destruct d.(Ast.Env.cst_body) eqn:defined; [discriminate|].
     intro equal. injection equal as <-. unfold query,TemplateClosureMachine.query. rewrite <- same.
     cbn [head_readback]. unfold graph. cbn [TemplateSplit.step TemplatePartial.step TemplatePartial.whnf_step].
     rewrite found. cbn [TemplatePartial.lift_option TemplatePartial.action_bind orec_bind].
     rewrite defined. cbn [template_split_import]. constructor.
Qed.

Fixpoint evaluate budget c :=
 match terminal c with
 | Some value => Some value
 | None => match budget with
   | 0=>None
   | S budget=>match advance budget c with Some next=>evaluate budget next|None=>None end
   end
 end.
Theorem evaluate_reference budget c value :
 evaluate budget c = Some value -> graph reference (query c) (Some value).
Proof.
 induction budget as [|budget IH] in c |- *; cbn [evaluate];destruct (terminal c) as [answer|] eqn:done.
 all: try (intro same;injection same as <-;now apply terminal_reference).
 - discriminate.
 - destruct (advance budget c) as [next|] eqn:moved;[|discriminate].
   intro execution. eapply advance_reference;[exact moved|now apply IH].
Qed.
End Reference.
End TemplateClosureKernel.
