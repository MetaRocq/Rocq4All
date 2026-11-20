(* Distributed under the terms of the MIT license. *)
(** The partial checker's order, graph, simulation and progress.

    Each module below was a file of its own; the file was produced by
    [tools/consolidate_template_conversion.py]. *)

(** * [TemplateConversionPartialOrder] *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes.
From MetaRocq.PCUIC Require PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate PCUICNormalSound PCUICErasureDeterminism PCUICNormalComplete PCUICComputationalNormalSound.
From MetaRocq.PCUIC Require PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp.
From MetaRocq.SafeChecker Require PCUICCertifiedComparisonOrder PCUICSafeConversionComplete PCUICConversionCongruence TemplateConversionHeadRanks TemplateConversionOrigins TemplateConversionComparisonRanks.
From Stdlib Require ssreflect Lia.
Module TemplateConversionPartialOrder.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Head evaluation and comparisons use one accessibility order. Comparisons
    retain their operands' independent contexts and sorts. Evaluation retains
    its reduction and stopping certificates; syntax breaks ties when a frame
    forces a subterm without decreasing certificate size. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedTypingBoundary.
Import PCUICNormalCertificate PCUICNormalSound.
Import PCUICContextConversionTyp.
Import PCUICCertifiedComparisonOrder PCUICSafeConversionComplete PCUICConversionCongruence TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionComparisonRanks.TemplateConversionComparisonProgress.
Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Order.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}.

Inductive template_partial_obligation :=
| partial_comparison (p : template_simulation_request (Σ := Σ))
| partial_evaluation (p : template_task (Σ := Σ))
| partial_neutral (Γ : context) (t u : term)
| partial_neutral_between (Γ Δ : context) (t u : term).

(** Neutral congruence can compare scrutinees with different inferred types.
    No common-type premise is required by the executable neutral request. *)
Definition template_partial_neutral_between_represents Γ Δ t u certificates : Prop :=
 exists n m A B s r
   (left : C.deep_neutral Σ Γ t n A s) (right : C.deep_neutral Σ Δ u m B r),
   certificates = [pack_comparison_certificate left; pack_comparison_certificate right].

Definition template_partial_neutral_represents Γ t u certificates : Prop :=
 template_partial_neutral_between_represents Γ Γ t u certificates.

Definition template_task_forest (p : template_task (Σ := Σ)) :=
 match p with
 | task_head _ _ h => [pack_comparison_certificate h.(head_task_red);
                        pack_comparison_certificate h.(head_task_stop)]
 | task_types _ _ _ _ h => [pack_comparison_certificate h.(type_task_left);
                             pack_comparison_certificate h.(type_task_right)]
 | task_values _ _ _ _ _ h => [pack_comparison_certificate h.(value_task_left);
                                pack_comparison_certificate h.(value_task_right)]
 end.

(** The evidence order measures a head judgment by its head rank [hsize]
    and every other certificate by [certified_derivation_size] (note 201.28).
    Comparison forests carry no head judgment, so on them the two measures
    agree. *)
Definition template_certificate_size (c : @comparison_certificate cf gc Σ) : nat :=
 if head_judgment (projT1 c) then hsize (Σ := Σ) (projT1 c) (projT2 c)
 else comparison_certificate_size c.

Fixpoint template_forest_size (f : list (@comparison_certificate cf gc Σ)) : nat :=
 match f with
 | [] => 0
 | c :: f => template_certificate_size c + template_forest_size f
 end.

Lemma template_certificate_size_le c : template_certificate_size c <= comparison_certificate_size c.
Proof.
 unfold template_certificate_size, comparison_certificate_size.
 destruct (head_judgment (projT1 c)); [apply hsize_le_csize|lia].
Qed.

Lemma template_forest_size_le f : template_forest_size f <= comparison_forest_size f.
Proof.
 induction f as [|c f IH]; cbn; [lia|].
 pose proof (template_certificate_size_le c). lia.
Qed.

Lemma template_view_problem_size p c : view_problem_represents p c ->
 template_certificate_size c = comparison_certificate_size c.
Proof.
 unfold view_problem_represents. destruct (problem_kind p).
 - intros [[ns [n [nA [normal [_ ->]]]]]|[S [_ [n [normal ->]]]]]; reflexivity.
 - intros [n [A [s [normal ->]]]]. reflexivity.
Qed.

Lemma template_simulation_forest_size p f : template_simulation_represents p f ->
 template_forest_size f = comparison_forest_size f.
Proof.
 intros [l [r [-> [hl hr]]]]. cbn.
 rw (template_view_problem_size _ _ hl) (template_view_problem_size _ _ hr). reflexivity.
Qed.

Lemma template_task_forest_size p :
 template_forest_size (template_task_forest p) = template_task_certificate p.
Proof.
 destruct p; cbv beta iota zeta delta [template_task_forest template_forest_size
   template_certificate_size comparison_certificate_size pack_comparison_certificate
   template_task_certificate template_head_task_size template_type_task_size
   template_value_task_size head_task_red head_task_stop type_task_left type_task_right
   value_task_left value_task_right projT1 projT2 head_judgment]; lia.
Qed.

Definition template_partial_evidence := (list (@comparison_certificate cf gc Σ) * nat)%type.
Definition template_partial_evidence_lt (child parent : template_partial_evidence) :=
 template_forest_size child.1 < template_forest_size parent.1 \/
 (template_forest_size child.1 = template_forest_size parent.1 /\ child.2 < parent.2).

Lemma template_partial_evidence_well_founded : well_founded template_partial_evidence_lt.
Proof.
 assert (ranked : forall certificate syntax evidence,
   template_forest_size evidence.1 = certificate -> evidence.2 = syntax ->
   Acc template_partial_evidence_lt evidence).
 { intro certificate. induction certificate as [certificate before_certificate] using lt_wf_ind.
   intro syntax. induction syntax as [syntax before_syntax] using lt_wf_ind.
   intros evidence same_certificate same_syntax. constructor.
   intros child [less|[equal less]].
   - exact (before_certificate (template_forest_size child.1) ltac:(lia) child.2 child eq_refl eq_refl).
   - exact (before_syntax child.2 ltac:(lia) child ltac:(lia) eq_refl). }
 intro evidence. exact (ranked _ _ evidence eq_refl eq_refl).
Qed.

Definition template_partial_represents p (evidence : template_partial_evidence) : Prop :=
 match p with
 | partial_comparison q => template_simulation_represents q evidence.1 /\ evidence.2 = 0
 | partial_evaluation q => evidence = (template_task_forest q, template_task_syntax q)
 | partial_neutral Γ t u => template_partial_neutral_represents Γ t u evidence.1 /\ evidence.2 = 0
 | partial_neutral_between Γ Δ t u => template_partial_neutral_between_represents Γ Δ t u evidence.1 /\ evidence.2 = 0
 end.
Definition template_partial_obligation_lt :=
 supported_measured_request_lt template_partial_represents template_partial_evidence_lt.

Lemma template_partial_problem_head (p : view_problem (Σ := Σ)) certificate
 (kind : p.(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop p.(problem_sort) = false)
 (represented : view_problem_represents p certificate) :
 exists head : template_head_task (Σ := Σ) p.(problem_context) p.(problem_left),
   template_head_task_size head < comparison_certificate_size certificate.
Proof.
 unfold view_problem_represents in represented. rw kind in represented.
 destruct represented as [[ns [n [nA [normal [relevance ->]]]]]|[S [shape [n [normal ->]]]]].
 - destruct (template_retained_value_heads _ normal (eq_trans relevance nonproof))
     as [_ [head lower]]. exists head. exact lower.
 - destruct (template_retained_type_head _ normal) as [head lower]. exists head. exact lower.
Qed.

Lemma template_partial_evaluation_lower child parent : template_task_lt child parent ->
 template_partial_obligation_lt (partial_evaluation child) (partial_evaluation parent).
Proof.
 intro lower. split.
 - exact (sq (existT _ (template_task_forest parent, template_task_syntax parent) eq_refl)).
 - intros evidence ->. exists (template_task_forest child, template_task_syntax child).
   split; [reflexivity|]. unfold template_partial_evidence_lt. cbn.
   rw !template_task_forest_size. exact lower.
Qed.

Lemma template_partial_comparison_lower child parent : template_simulation_lt child parent ->
 template_partial_obligation_lt (partial_comparison child) (partial_comparison parent).
Proof.
 intros [supported selected]. split.
 - destruct supported as [[forest represented]].
   exact (sq (existT _ (forest, 0) (conj represented eq_refl))).
 - intros [forest syntax] represented.
   change (template_simulation_represents parent forest /\ syntax = 0) in represented.
   destruct represented as [represented ->].
   destruct (selected forest represented) as [residual [represented' lower]].
   exists (residual, 0). split; [exact (conj represented' eq_refl)|].
   left. cbn [fst].
   rw (template_simulation_forest_size _ _ represented') (template_simulation_forest_size _ _ represented).
   exact lower.
Qed.
Lemma template_partial_neutral_between_projection_lower Γ Δ p u pars s c q v args r d
 (supported : ∥ {certificates & template_partial_neutral_between_represents Γ Δ
   (tProj p u pars s c) (tProj q v args r d) certificates} ∥) :
 template_partial_obligation_lt (partial_neutral_between Γ Δ c d)
   (partial_neutral_between Γ Δ (tProj p u pars s c) (tProj q v args r d)).
Proof.
 split.
 - destruct supported as [[certificates represented]].
   exact (sq (existT _ (certificates, 0) (conj represented eq_refl))).
 - intros [certificates syntax] represented.
   change (template_partial_neutral_between_represents Γ Δ (tProj p u pars s c)
     (tProj q v args r d) certificates /\ syntax = 0) in represented.
   destruct represented as [represented ->].
   destruct represented as [n [m [A [B [sc [sd [left [right ->]]]]]]]].
   destruct (template_retained_projection _ left p u pars s c eq_refl)
     as [nc [Tc [src [left_child smaller_left]]]].
   destruct (template_retained_projection _ right q v args r d eq_refl)
     as [nd [Td [srd [right_child smaller_right]]]].
   exists ([pack_comparison_certificate left_child; pack_comparison_certificate right_child], 0).
   split.
   + split; [|reflexivity]. exists nc, nd, Tc, Td, src, srd, left_child, right_child.
     reflexivity.
   + left. change (certified_derivation_size _ left_child +
       (certified_derivation_size _ right_child + 0) <
       certified_derivation_size _ left + (certified_derivation_size _ right + 0)). lia.
Qed.
End Order.

Section Guards.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

(** A guard compares two independently sorted types. The common context does
    not require their sorts to agree before the comparison has accepted. *)
Definition template_partial_guard_origin Γ A B s r
 (left : ∥ typing Σ Γ A (tSort s) ∥) (right : ∥ typing Σ Γ B (tSort r) ∥) :
 template_type_origin (Σ := Σ).
Proof.
 refine {| types_left := template_type_self wfΣ Γ A s left;
   types_right := template_type_self wfΣ Γ B r right;
   types_left_sort := s; types_right_sort := r;
   types_left_kind := eq_refl; types_right_kind := eq_refl;
   types_left_shape := eq_refl; types_right_shape := eq_refl;
   types_contexts := _ |}.
 destruct left as [typed]. exact (sq (PCUICSafeConversionElChains.ctx_moves_refl (typing_wf_local typed))).
Defined.

Lemma template_partial_guard_represents Γ A B n m s r
 (left : C.deep_type Σ Γ A n s) (right : C.deep_type Σ Γ B m r) :
 template_simulation_represents
   (simulation_types (template_partial_guard_origin Γ A B s r
     (sq (C.deep_type_has_type Σ Γ A n s left)) (sq (C.deep_type_has_type Σ Γ B m r right))))
   [pack_comparison_certificate left; pack_comparison_certificate right].
Proof.
 exists (pack_comparison_certificate left), (pack_comparison_certificate right).
 split; [reflexivity|]. split.
 - right. exists s. split; [reflexivity|]. exists n, left. reflexivity.
 - right. exists r. split; [reflexivity|]. exists m, right. reflexivity.
Qed.

Lemma template_partial_guard_lower Γ A B n m s r
 (left : C.deep_type Σ Γ A n s) (right : C.deep_type Σ Γ B m r)
 (parent : template_task (Σ := Σ))
 (lower : certified_derivation_size _ left + certified_derivation_size _ right <
   template_task_certificate parent) :
 template_partial_obligation_lt
   (partial_comparison (simulation_types (template_partial_guard_origin Γ A B s r
     (sq (C.deep_type_has_type Σ Γ A n s left)) (sq (C.deep_type_has_type Σ Γ B m r right)))))
   (partial_evaluation parent).
Proof.
 split.
 - exact (sq (existT _ (template_task_forest parent, template_task_syntax parent) eq_refl)).
 - intros evidence ->.
   exists ([pack_comparison_certificate left; pack_comparison_certificate right], 0).
   split.
   + split; [apply template_partial_guard_represents|reflexivity].
   + left. cbn [fst]. rw template_task_forest_size.
     change (certified_derivation_size _ left +
       (certified_derivation_size _ right + 0) < template_task_certificate parent). lia.
Qed.

(** Both outcomes of singleton reduction call the comparison part of this
    same order. Its operands are selected from the retained step or stop. *)
Lemma template_partial_step_guard_lower Γ ci p c brs
 (d : C.irrelevant_case_data Σ Γ ci p c brs) nl nr
 (left : C.deep_type Σ (C.ic_context d) (C.ic_left d) nl d.(C.ic_sort))
 (right : C.deep_type Σ (C.ic_context d) (C.ic_right d) nr d.(C.ic_sort))
 (equal : normal_case_guard Σ d.(C.ic_cdecl) nl nr = true)
 nparams (params : C.deep_args Σ Γ (p.(pparams) ++ p.(pindices))
   (List.rev (ind_telescope d.(C.ic_mdecl) d.(C.ic_idecl) p.(puinst))) nparams)
 w (rest : C.whred Σ Γ (C.ic_reduct d) w)
 (stop : C.whnf Σ Γ w) :
 template_partial_obligation_lt
   (partial_comparison (simulation_types (template_partial_guard_origin
     (C.ic_context d) (C.ic_left d) (C.ic_right d) d.(C.ic_sort) d.(C.ic_sort)
     (sq (C.deep_type_has_type Σ _ _ _ _ left)) (sq (C.deep_type_has_type Σ _ _ _ _ right)))))
   (partial_evaluation (task_head Γ (tCase ci p c brs)
     {| head_task_end := w; head_task_red := C.dn_red_step Σ Γ _ _ w
       (C.dn_iota_irrel Σ Γ ci p c brs d nl nr nparams left right equal params) rest; head_task_stop := stop |})).
Proof.
 apply template_partial_guard_lower.
 change (certified_derivation_size _ left + certified_derivation_size _ right <
   S (S (certified_derivation_size _ left + certified_derivation_size _ right +
     certified_derivation_size _ params) +
     hsize _ rest) + hsize _ stop). lia.
Qed.

Lemma template_partial_stuck_guard_lower Γ ci p c brs
 (d : C.irrelevant_case_data Σ Γ ci p c brs) nl nr
 (left : C.deep_type Σ (C.ic_context d) (C.ic_left d) nl d.(C.ic_sort))
 (right : C.deep_type Σ (C.ic_context d) (C.ic_right d) nr d.(C.ic_sort))
 (different : normal_case_guard Σ d.(C.ic_cdecl) nl nr = false)
 nparams (params : C.deep_args Σ Γ (p.(pparams) ++ p.(pindices))
   (List.rev (ind_telescope d.(C.ic_mdecl) d.(C.ic_idecl) p.(puinst))) nparams)
 (red : C.whred Σ Γ (tCase ci p c brs) (tCase ci p c brs)) :
 template_partial_obligation_lt
   (partial_comparison (simulation_types (template_partial_guard_origin
     (C.ic_context d) (C.ic_left d) (C.ic_right d) d.(C.ic_sort) d.(C.ic_sort)
     (sq (C.deep_type_has_type Σ _ _ _ _ left)) (sq (C.deep_type_has_type Σ _ _ _ _ right)))))
   (partial_evaluation (task_head Γ (tCase ci p c brs)
     {| head_task_end := tCase ci p c brs; head_task_red := red;
        head_task_stop := C.dn_whnf_ne Σ Γ _
          (C.dn_whne_case_irrel Σ Γ ci p c brs d nl nr nparams left right different params) |})).
Proof.
 apply template_partial_guard_lower.
 change (certified_derivation_size _ left + certified_derivation_size _ right <
   hsize _ red +
     S (S (certified_derivation_size _ left + certified_derivation_size _ right
       + certified_derivation_size _ params))). lia.
Qed.
End Guards.
End TemplateConversionPartialOrder.

(** * [TemplateConversionPartialGraph] *)
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionPartial.
From MetaRocq.Utils Require PartialFixpoint.
From MetaRocq.SafeChecker Require TemplateConversionVerdicts.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From Partial Require Partial PFix.
From Equations Require Equations.
Module TemplateConversionPartialGraph.
Arguments existT {A P}.
(** Compositional execution rules for the direct partial Template checker. *)
Import TemplateConversion TemplateConversionPartial PartialFixpoint TemplateConversionVerdicts.TemplateConversionLocalModel.
Import utils.
Import BasicAst Universes.
Import Ast AstUtils TemplateBasicAst.
Import Partial PFix.
Import Equations.
Import ssreflect.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Section Graph.
Context (Σ : Ast.Env.global_declarations) (universes : template_universe_comparison).
Context `{model : template_local_model Σ universes}.
Local Abbreviation exec := (template_local_exec).

Lemma template_generic_call q result :
 template_local_call q result -> exec (o_rec q o_ret) result.
Proof. intro called. eapply template_local_rec; [exact called|template_local_constructor]. Qed.

Lemma template_generic_call_inv q result :
 exec (o_rec q o_ret) result -> template_local_call q result.
Proof.
 intro execution.
 destruct (template_local_rec_inv q o_ret result execution) as [value [called returned]].
 apply (template_local_ret_inv) in returned. subst result. exact called.
Qed.

Lemma template_generic_head Γ t result :
 template_local_call (request_whnf Γ t) result ->
 exec (TemplatePartial.call_whnf Γ t) result.
Proof. exact (template_generic_call (request_whnf Γ t) result). Qed.

Lemma template_generic_head_inv Γ t result :
 exec (TemplatePartial.call_whnf Γ t) result -> template_local_call (request_whnf Γ t) result.
Proof. exact (template_generic_call_inv (request_whnf Γ t) result). Qed.

Lemma template_generic_infer Γ t result :
 template_local_call (request_infer Γ t) result -> exec (TemplatePartial.infer Γ t) result.
Proof. exact (template_generic_call (request_infer Γ t) result). Qed.

Lemma template_generic_compare Γ A s t u result :
 template_local_call (request_compare Γ A s t u) result -> exec (TemplatePartial.compare Γ A s t u) result.
Proof. exact (template_generic_call (request_compare Γ A s t u) result). Qed.

Lemma template_generic_bind {X Y} (tree : TemplatePartial.action X)
 (k : X -> TemplatePartial.action Y) x result :
 exec tree (Some x) -> exec (k x) result ->
 exec (TemplatePartial.action_bind tree k) result.
Proof.
 intros first last. unfold TemplatePartial.action_bind.
 eapply template_local_bind; [exact first|exact last].
Qed.

Lemma template_generic_bind_none {X Y} (tree : TemplatePartial.action X)
 (k : X -> TemplatePartial.action Y) :
 exec tree None -> exec (TemplatePartial.action_bind tree k) None.
Proof.
 intro first. unfold TemplatePartial.action_bind.
 eapply template_local_bind; [exact first|template_local_constructor].
Qed.

Lemma template_generic_bind_inv {X Y} (tree : TemplatePartial.action X)
 (k : X -> TemplatePartial.action Y) result :
 exec (TemplatePartial.action_bind tree k) result ->
 (exec tree None /\ result = None) \/
 exists x, exec tree (Some x) /\ exec (k x) result.
Proof.
 intro execution.
 destruct (template_local_bind_inv tree _ result execution) as [[x|] [first last]].
 - right. exists x. exact (conj first last).
 - left. split; [exact first|].
   symmetry. exact (template_local_ret_inv None result last).
Qed.

Lemma template_generic_whnf_let Γ na value A t result :
 template_local_call (request_whnf Γ (Ast.subst0 [value] t)) result ->
 template_local_call (request_whnf Γ (Ast.tLetIn na value A t)) result.
Proof.
 intro child. template_local_execution.
 change (exec (TemplatePartial.call_whnf Γ (Ast.subst0 [value] t)) result).
 apply template_generic_head. exact child.
Qed.

Lemma template_generic_whnf_application Γ f args head prefix h result :
 template_local_call (request_whnf Γ f) (Some h) ->
 AstUtils.decompose_app h = (head, prefix) ->
 exec (TemplatePartial.p_application_step Σ universes Γ head (prefix ++ args)) result ->
 template_local_call (request_whnf Γ (Ast.tApp f args)) result.
Proof.
 intros exposed decomposed continued. template_local_execution.
 change (exec (TemplatePartial.whnf_step Σ universes Γ (Ast.tApp f args)) result).
 cbn [TemplatePartial.whnf_step].
 eapply template_generic_bind; [apply template_generic_head; exact exposed|].
 rw decomposed. exact continued.
Qed.

Lemma template_generic_whnf_projection Γ pr c c' result :
 template_local_call (request_whnf Γ c) (Some c') ->
 exec (TemplatePartial.p_projection_step Γ pr c') result ->
 template_local_call (request_whnf Γ (Ast.tProj pr c)) result.
Proof.
 intros exposed continued. template_local_execution.
 change (exec (TemplatePartial.whnf_step Σ universes Γ (Ast.tProj pr c)) result).
 cbn [TemplatePartial.whnf_step].
 eapply template_generic_bind; [apply template_generic_head; exact exposed|exact continued].
Qed.

Lemma template_generic_application_beta Γ na A t a args result :
 template_local_call (request_whnf Γ (Ast.mkApps (Ast.subst0 [a] t) args)) result ->
 exec (TemplatePartial.p_application_step Σ universes Γ (Ast.tLambda na A t) (a :: args)) result.
Proof. apply template_generic_head. Qed.

Lemma template_generic_projection_constructor Γ pr ind k inst args c result :
 eqb ind pr.(proj_ind) = true ->
 nth_error args (pr.(proj_npars) + pr.(proj_arg)) = Some c ->
 template_local_call (request_whnf Γ c) result ->
 exec (TemplatePartial.p_projection_step Γ pr (Ast.mkApps (Ast.tConstruct ind k inst) args)) result.
Proof.
 intros same field child. unfold TemplatePartial.p_projection_step.
 rw decompose_app_mkApps //= same field.
 apply template_generic_head. exact child.
Qed.

(** * Lifts inside spines: an answer of the head is stable under a longer spine.
    The proof is by induction on calls, through the induction principle of the
    model contract. *)

(** ** Head reduction commutes with a trailing spine

    A call that exposes a head keeps its answer when both sides receive
    further arguments. The proof is by induction on calls, through the
    induction principle of the local model. *)
Local Abbreviation exec_with P := (template_exec_with template_local_call P).

Lemma template_exec_with_inv P X (tree : orec template_request template_response X) y :
 exec_with P tree y ->
 match tree with
 | o_ret x => x = y
 | o_grd G k => exists h, exec_with P (k h) y
 | o_rec q k => exists x, template_local_call q x /\ P q x /\ exec_with P (k x) y
 end.
Proof. intro execution. destruct execution; eauto. Qed.

Lemma template_exec_with_exec P X (tree : orec template_request template_response X) y :
 exec_with P tree y -> exec tree y.
Proof.
 intro execution. induction execution.
 - apply template_local_ret.
 - eapply template_local_grd. exact IHexecution.
 - eapply template_local_rec; eassumption.
Qed.

Lemma template_exec_with_bind_inv P X Y (tree : orec template_request template_response X)
 (k : X -> orec template_request template_response Y) y :
 exec_with P (orec_bind tree k) y ->
 exists x, exec_with P tree x /\ exec_with P (k x) y.
Proof.
 induction tree as [x | G next ih | q next ih]; cbn; intro execution.
 - exists x. split; [constructor|exact execution].
 - destruct (template_exec_with_inv P _ _ _ execution) as [h rest].
   destruct (ih h rest) as [x [first last]]. exists x. split; [|exact last].
   econstructor. exact first.
 - destruct (template_exec_with_inv P _ _ _ execution) as [v [called [holds rest]]].
   destruct (ih v rest) as [x [first last]]. exists x. split; [|exact last].
   econstructor; eassumption.
Qed.

Lemma template_exec_with_action_inv P X Y (tree : TemplatePartial.action X)
 (k : X -> TemplatePartial.action Y) y :
 exec_with P (TemplatePartial.action_bind tree k) y ->
 (exec_with P tree None /\ y = None) \/
 exists x, exec_with P tree (Some x) /\ exec_with P (k x) y.
Proof.
 intro execution.
 destruct (template_exec_with_bind_inv P _ _ tree _ y execution) as [[x|] [first last]].
 - right. exists x. exact (conj first last).
 - left. split; [exact first|]. symmetry. exact (template_exec_with_inv P _ _ _ last).
Qed.

Lemma template_exec_with_head_inv P Γ t y :
 exec_with P (TemplatePartial.call_whnf Γ t) y ->
 template_local_call (request_whnf Γ t) y /\ P (request_whnf Γ t) y.
Proof.
 intro execution.
 destruct (template_exec_with_inv P _ _ _ execution) as [v [called [holds rest]]].
 pose proof (same := template_exec_with_inv P _ _ _ rest). cbn in same. subst y.
 exact (conj called holds).
Qed.

Definition template_whnf_property (P : Ast.Env.context -> term -> term -> Prop) :
 forall q, template_response q -> Prop :=
 fun q => match q return template_response q -> Prop with
 | request_whnf Γ t => fun result => match result with Some u => P Γ t u | None => True end
 | _ => fun _ => True
 end.

(** A head value is a spine over a head that is not an application, and
    both the head and the value answer themselves. *)
Definition template_head_value Γ R :=
 exists H P, R = mkApps H P /\ isApp H = false /\
  template_local_call (request_whnf Γ H) (Some H) /\
  template_local_call (request_whnf Γ R) (Some R).

Definition template_spine_stable Γ X R :=
 forall l r, l <> [] ->
  template_local_call (request_whnf Γ (mkApps R l)) r ->
  template_local_call (request_whnf Γ (mkApps X l)) r.

Definition template_whnf_invariant Γ X R :=
 template_head_value Γ R /\ template_spine_stable Γ X R.

Lemma template_mkApps_atom H L : isApp H = false -> L <> [] -> mkApps H L = tApp H L.
Proof. intros atom nonempty. destruct L; [contradiction|]. destruct H; try reflexivity. discriminate atom. Qed.

Lemma template_decompose_atom H : isApp H = false -> decompose_app H = (H, []).
Proof. destruct H; try reflexivity. discriminate. Qed.

Lemma template_decompose_spine H L : isApp H = false -> decompose_app (mkApps H L) = (H, L).
Proof. intro atom. apply decompose_app_mkApps. now rw atom. Qed.

Lemma template_generic_value_application Γ H L r :
 isApp H = false -> template_local_call (request_whnf Γ H) (Some H) -> L <> [] ->
 (template_local_call (request_whnf Γ (mkApps H L)) r <->
  exec (TemplatePartial.p_application_step Σ universes Γ H L) r).
Proof.
 intros atom self nonempty. rw (template_mkApps_atom H L atom nonempty). split.
 - intro ready. template_local_unfold ready.
   change (exec (TemplatePartial.whnf_step Σ universes Γ (tApp H L)) r) in ready.
   cbn [TemplatePartial.whnf_step] in ready.
   destruct (template_generic_bind_inv _ _ _ ready) as [[failed _]|[x [first rest]]].
   + apply template_generic_head_inv in failed.
     discriminate (template_local_functional _ _ _ self failed).
   + apply template_generic_head_inv in first.
     pose proof (same := template_local_functional _ _ _ self first).
     injection same as <-. rw (template_decompose_atom H atom) in rest. exact rest.
 - intro continued.
   exact (template_generic_whnf_application Γ H L H [] H r self (template_decompose_atom H atom) continued).
Qed.

Lemma template_head_value_atom Γ X :
 isApp X = false -> template_local_call (request_whnf Γ X) (Some X) -> template_head_value Γ X.
Proof. intros atom self. exists X, []. repeat split; assumption. Qed.

Lemma template_spine_stable_atom Γ X R :
 isApp X = false -> template_local_call (request_whnf Γ X) (Some R) ->
 template_head_value Γ R -> template_spine_stable Γ X R.
Proof.
 intros atom called [H [P [-> [head [self _]]]]] l r nonempty ready.
 rw mkApps_app in ready.
 assert (longer : P ++ l <> []) by (destruct P; [exact nonempty|discriminate]).
 apply (template_generic_value_application Γ H (P ++ l) r head self longer) in ready.
 rw (template_mkApps_atom X l atom nonempty).
 exact (template_generic_whnf_application Γ X l H P _ r called (template_decompose_spine H P head) ready).
Qed.

Lemma template_application_unchanged Γ H L :
 isApp H = false -> template_local_call (request_whnf Γ H) (Some H) ->
 exec (TemplatePartial.p_application_step Σ universes Γ H L) (Some (mkApps H L)) ->
 template_head_value Γ (mkApps H L) /\
 forall l r, l <> [] -> template_local_call (request_whnf Γ (mkApps (mkApps H L) l)) r ->
  exec (TemplatePartial.p_application_step Σ universes Γ H (L ++ l)) r.
Proof.
 intros atom self same. split.
 - exists H, L. repeat split; try assumption.
   destruct L as [|a L]; [exact self|].
   apply (template_generic_value_application Γ H (a :: L) _ atom self); [discriminate|exact same].
 - intros l r nonempty ready. rw mkApps_app in ready.
   apply (template_generic_value_application Γ H (L ++ l) r atom self); [|exact ready].
   destruct L; [exact nonempty|discriminate].
Qed.

Lemma template_replace_append {X} n (L l : list X) a' :
 n < List.length L ->
 firstn n (L ++ l) ++ a' :: skipn (S n) (L ++ l) = (firstn n L ++ a' :: skipn (S n) L) ++ l.
Proof.
 intro bound. rw firstn_app skipn_app.
 replace (n - List.length L) with 0 by Lia.lia.
 replace (S n - List.length L) with 0 by Lia.lia.
 cbn [firstn skipn]. rw app_nil_r -app_assoc. reflexivity.
Qed.

Lemma template_replace_nth {X} n (L : list X) a' :
 n < List.length L -> nth_error (firstn n L ++ a' :: skipn (S n) L) n = Some a'.
Proof.
 intro bound. rw nth_error_app2; rw firstn_length_le; try Lia.lia.
 now rw Nat.sub_diag.
Qed.

Lemma template_replace_length {X} n (L : list X) a' :
 n < List.length L -> List.length (firstn n L ++ a' :: skipn (S n) L) = List.length L.
Proof.
 intro bound. rw length_app firstn_length_le; [Lia.lia|]. cbn [List.length].
 rw length_skipn. Lia.lia.
Qed.

Lemma template_replace_idem {X} n (L : list X) a' :
 n < List.length L ->
 let L' := firstn n L ++ a' :: skipn (S n) L in
 firstn n L' ++ a' :: skipn (S n) L' = L'.
Proof.
 intro bound. cbn zeta.
 rw firstn_app firstn_length_le; [Lia.lia|]. rw Nat.sub_diag. cbn [firstn].
 rw app_nil_r firstn_firstn Nat.min_id.
 rw skipn_app firstn_length_le; [Lia.lia|].
 replace (S n - n) with 1 by Lia.lia. cbn [skipn].
 rw (skipn_all2 (n := S n)); [rw firstn_length_le; Lia.lia|]. reflexivity.
Qed.

(** A step that stops after reducing one argument stops in the same way
    on a longer spine. *)
Lemma template_application_blocked Γ H L n arg arg'
 (block : forall M a, nth_error M n = Some a ->
   template_local_call (request_whnf Γ a) (Some arg') ->
   exec (TemplatePartial.p_application_step Σ universes Γ H M)
     (Some (mkApps H (firstn n M ++ arg' :: skipn (S n) M)))) :
 isApp H = false -> template_local_call (request_whnf Γ H) (Some H) ->
 nth_error L n = Some arg ->
 template_local_call (request_whnf Γ arg) (Some arg') ->
 template_local_call (request_whnf Γ arg') (Some arg') ->
 template_head_value Γ (mkApps H (firstn n L ++ arg' :: skipn (S n) L)) /\
 forall l r, l <> [] ->
  template_local_call (request_whnf Γ (mkApps (mkApps H (firstn n L ++ arg' :: skipn (S n) L)) l)) r ->
  exec (TemplatePartial.p_application_step Σ universes Γ H (L ++ l)) r.
Proof.
 intros atom self nth called value.
 assert (bound : n < List.length L) by (apply nth_error_Some; rw nth; discriminate).
 set (L' := firstn n L ++ arg' :: skipn (S n) L).
 assert (nth' : nth_error L' n = Some arg') by exact (template_replace_nth n L arg' bound).
 assert (nonempty : forall l, L' ++ l <> []).
 { intros l empty. apply (f_equal (@List.length _)) in empty.
   rw length_app (template_replace_length n L arg' bound) in empty. cbn in empty. Lia.lia. }
 split.
 - exists H, L'. repeat split; try assumption.
   apply (template_generic_value_application Γ H L' _ atom self).
   { rw -(app_nil_r L'). apply nonempty. }
   pose proof (again := block L' arg' nth' value).
   rw (template_replace_idem n L arg' bound) in again. exact again.
 - intros l r _ ready. rw mkApps_app in ready.
   assert (nthl : nth_error (L' ++ l) n = Some arg').
   { rw nth_error_app1; [rw (template_replace_length n L arg' bound); exact bound|exact nth']. }
   pose proof (again := block (L' ++ l) arg' nthl value).
   rw (template_replace_append n L' l arg') in again.
   { rw (template_replace_length n L arg' bound). exact bound. }
   rw (template_replace_idem n L arg' bound) in again.
   apply (template_generic_value_application Γ H (L' ++ l) _ atom self (nonempty l)) in again.
   rw -(template_local_functional _ _ _ again ready).
   assert (nthL : nth_error (L ++ l) n = Some arg) by (rw nth_error_app1; assumption).
   pose proof (first := block (L ++ l) arg nthL called).
   rw (template_replace_append n L l arg' bound) in first. exact first.
Qed.

Local Abbreviation whnf_inv := (template_whnf_property template_whnf_invariant).

Lemma template_exec_with_ret_inv P X (x y : X) : exec_with P (o_ret x) y -> x = y.
Proof. exact (template_exec_with_inv P X (o_ret x) y). Qed.

Lemma template_exec_with_option_inv P X Y (o : option X) (k : X -> TemplatePartial.action Y) y :
 exec_with P (TemplatePartial.action_bind (TemplatePartial.lift_option o) k) y ->
 match o with Some x => exec_with P (k x) y | None => y = None end.
Proof.
 destruct o; intro e; [exact e|]. symmetry. exact (template_exec_with_ret_inv P _ _ _ e).
Qed.

Lemma template_generic_bind_option {X Y} (k : X -> TemplatePartial.action Y) x result :
 exec (k x) result ->
 exec (TemplatePartial.action_bind (TemplatePartial.lift_option (Some x)) k) result.
Proof. intro e. exact e. Qed.

Ltac template_stable_leaf e :=
 apply template_exec_with_ret_inv in e;
 first [discriminate e |
  lazymatch goal with
  | ex : template_local_exec (TemplatePartial.p_application_step _ _ _ ?H ?L) (Some ?R) |- _ =>
    let same := fresh "same" in
    assert (same : R = mkApps H L) by (injection e as e; symmetry; exact e);
    subst R; apply (template_application_unchanged _ H L); assumption
  end].

Lemma template_quot_step_stable Γ f cb inst m L R
 (step_eq : forall M, TemplatePartial.p_application_step Σ universes Γ f M =
   TemplatePartial.p_quot_step Σ Γ f cb inst M m) :
 3 < m -> isApp f = false -> template_local_call (request_whnf Γ f) (Some f) ->
 exec_with whnf_inv (TemplatePartial.p_quot_step Σ Γ f cb inst L m) (Some R) ->
 template_head_value Γ R /\
 forall l r, l <> [] -> template_local_call (request_whnf Γ (mkApps R l)) r ->
  exec (TemplatePartial.p_application_step Σ universes Γ f (L ++ l)) r.
Proof.
 intros big atom self e.
 pose proof (ex := template_exec_with_exec _ _ _ _ e). rw -step_eq in ex.
 unfold TemplatePartial.p_quot_step in e.
 destruct (nth_error L m) as [arg|] eqn:nth; [|template_stable_leaf e].
 assert (bound : m < List.length L) by (apply nth_error_Some; rw nth; discriminate).
 apply template_exec_with_option_inv in e.
 destruct (TemplatePartial.template_quot_relevance cb inst m) as [[]|] eqn:rel;
   [|template_stable_leaf e|discriminate e].
 destruct (template_exec_with_action_inv _ _ _ _ _ _ e) as [[_ bad]|[arg' [first rest]]];
   [discriminate bad|].
 destruct (template_exec_with_head_inv _ _ _ _ first) as [called [[H' [P' [eq' [atom' [self' value]]]]] _]].
 assert (block : forall M a, nth_error M m = Some a ->
   template_local_call (request_whnf Γ a) (Some arg') ->
   TemplatePartial.p_quot_mk_spine Σ arg' = None ->
   exec (TemplatePartial.p_application_step Σ universes Γ f M)
     (Some (mkApps f (firstn m M ++ arg' :: skipn (S m) M)))).
 { intros M a nthM calla none. rw step_eq. unfold TemplatePartial.p_quot_step.
   rw nthM rel. apply template_generic_bind_option.
   eapply template_generic_bind; [apply template_generic_head; exact calla|].
   rw none. template_local_constructor. }
 destruct (TemplatePartial.p_quot_mk_spine Σ arg') as [m3|] eqn:spine.
 - destruct (nth_error L 3) as [fn|] eqn:third.
   + destruct (template_exec_with_head_inv _ _ _ _ rest) as [tail [value' stable]].
     split; [exact value'|]. intros l r nonempty ready.
     rw step_eq. unfold TemplatePartial.p_quot_step.
     rw (nth_error_app1 L l bound) nth rel. apply template_generic_bind_option.
     eapply template_generic_bind; [apply template_generic_head; exact called|].
     rw spine. rw nth_error_app1; [Lia.lia|]. rw third.
     apply template_generic_head.
     rw skipn_app. replace (S m - List.length L) with 0 by Lia.lia. cbn [skipn].
     rw app_comm_cons -mkApps_app. apply stable; assumption.
   + exfalso. apply nth_error_None in third. Lia.lia.
 - apply template_exec_with_ret_inv in rest. injection rest as <-.
   apply (template_application_blocked Γ f L m arg arg'); try assumption.
   intros M a nthM calla. exact (block M a nthM calla eq_refl).
Qed.

Lemma template_application_step_stable Γ H L R :
 isApp H = false -> template_local_call (request_whnf Γ H) (Some H) ->
 exec_with whnf_inv (TemplatePartial.p_application_step Σ universes Γ H L) (Some R) ->
 template_head_value Γ R /\
 forall l r, l <> [] -> template_local_call (request_whnf Γ (mkApps R l)) r ->
  exec (TemplatePartial.p_application_step Σ universes Γ H (L ++ l)) r.
Proof.
 intros atom self e.
 pose proof (ex := template_exec_with_exec _ _ _ _ e).
 destruct H; try discriminate atom; try (template_stable_leaf e).
 - (* lambda *)
   destruct L as [|a rest]; [template_stable_leaf e|].
   destruct (template_exec_with_head_inv _ _ _ _ e) as [tail [value stable]].
   split; [exact value|]. intros l r nonempty ready.
   lazymatch goal with |- context [tLambda _ _ ?body] =>
     change (exec (TemplatePartial.call_whnf Γ (mkApps (subst0 [a] body) (rest ++ l))) r) end.
   apply template_generic_head. rw -mkApps_app. apply stable; assumption.
 - (* constant *)
   lazymatch type of self with context [tConst ?c ?i] => rename c into k, i into ui end.
   unfold TemplatePartial.p_application_step in e.
   destruct (template_quot_registered universes k) eqn:reg; [|template_stable_leaf e].
   destruct (template_lookup Σ k) as [[cb|?]|] eqn:look;
     [|template_stable_leaf e|template_stable_leaf e].
   destruct (Ast.Env.cst_quot cb) as [[]|] eqn:quot; try (template_stable_leaf e).
   + apply (template_quot_step_stable Γ _ cb ui 5 L R); try assumption; [|Lia.lia].
     intro M. unfold TemplatePartial.p_application_step. rw reg look quot. reflexivity.
   + apply (template_quot_step_stable Γ _ cb ui 4 L R); try assumption; [|Lia.lia].
     intro M. unfold TemplatePartial.p_application_step. rw reg look quot. reflexivity.
 - (* fixpoint *)
   lazymatch type of self with context [tFix ?m ?i] => rename m into mfix, i into idx end.
   unfold TemplatePartial.p_application_step in e.
   apply template_exec_with_option_inv in e.
   destruct (template_unfold false mfix idx) as [[rarg body]|] eqn:unf; [|discriminate e].
   cbn beta iota in e.
   destruct (nth_error L rarg) as [arg|] eqn:nth; [|template_stable_leaf e].
   assert (bound : rarg < List.length L) by (apply nth_error_Some; rw nth; discriminate).
   apply template_exec_with_option_inv in e.
   destruct (template_fix_relevance mfix idx) as [[]|] eqn:rel;
     [|template_stable_leaf e|discriminate e].
   destruct (template_exec_with_action_inv _ _ _ _ _ _ e) as [[_ bad]|[arg' [first rest]]];
     [discriminate bad|].
   destruct (template_exec_with_head_inv _ _ _ _ first) as [called [[H' [P' [eq' [atom' [self' value]]]]] _]].
   destruct (decompose_app arg') as [head sp] eqn:dec. cbn beta iota in rest.
   destruct head.
   all: try (apply template_exec_with_ret_inv in rest; injection rest as <-;
     apply (template_application_blocked Γ (tFix mfix idx) L rarg arg arg'); try assumption;
     intros M a nthM calla; unfold TemplatePartial.p_application_step; rw unf;
     apply template_generic_bind_option; cbn beta iota; rw nthM rel;
     apply template_generic_bind_option;
     (eapply template_generic_bind; [apply template_generic_head; exact calla|]);
     cbn beta iota; rw dec; template_local_constructor).
   destruct (template_exec_with_head_inv _ _ _ _ rest) as [tail [value' stable]].
   split; [exact value'|]. intros l r nonempty ready.
   unfold TemplatePartial.p_application_step. rw unf.
   apply template_generic_bind_option. cbn beta iota.
   rw (nth_error_app1 L l bound) nth rel. apply template_generic_bind_option.
   eapply template_generic_bind; [apply template_generic_head; exact called|].
   cbn beta iota. rw dec. apply template_generic_head.
   rw (template_replace_append rarg L l arg' bound) -mkApps_app. apply stable; assumption.
Qed.

(** Reads a tree whose answers are either the term itself or the answer
    of a head call in tail position. *)
Ltac template_tail_value e called :=
 repeat first
 [ lazymatch type of e with
   | template_exec_with _ _ (TemplatePartial.call_whnf _ _) (Some _) =>
     let tail := fresh "tail" in let value := fresh "value" in
     destruct (template_exec_with_head_inv _ _ _ _ e) as [tail [value _]]; exact value
   | template_exec_with _ _ (TemplatePartial.action_bind (TemplatePartial.lift_option _) _) _ =>
     apply template_exec_with_option_inv in e
   | template_exec_with _ _ (TemplatePartial.action_bind _ _) _ =>
     let bad := fresh "bad" in let e' := fresh "e" in
     destruct (template_exec_with_action_inv _ _ _ _ _ _ e) as [[_ bad]|[? [_ e']]];
       [discriminate bad|]; clear e; rename e' into e
   | template_exec_with _ _ (TemplatePartial.p_singleton_finish _ _ _ _ _ _ _ _ _) _ =>
     unfold TemplatePartial.p_singleton_finish in e
   | template_exec_with _ _ (TemplatePartial.lift_option None) (Some _) =>
     apply template_exec_with_ret_inv in e; discriminate e
   | template_exec_with _ _ (o_ret None) (Some _) =>
     apply template_exec_with_ret_inv in e; discriminate e
   | template_exec_with _ _ (TemplatePartial.lift_option (Some _)) (Some _) =>
     apply template_exec_with_ret_inv in e; injection e as <-;
     apply template_head_value_atom; [reflexivity|exact called]
   | template_exec_with _ _ (o_ret (Some _)) (Some _) =>
     apply template_exec_with_ret_inv in e; injection e as <-;
     apply template_head_value_atom; [reflexivity|exact called]
   | None = Some _ => discriminate e
   | Some _ = None => discriminate e
   | template_exec_with _ _ (match ?x with _ => _ end) _ => destruct x eqn:?
   | match ?x with _ => _ end => destruct x eqn:?
   end
 | progress cbn beta iota zeta in e ].

Theorem template_whnf_invariant_holds Γ X R :
 template_local_call (request_whnf Γ X) (Some R) -> template_whnf_invariant Γ X R.
Proof.
 intro ready.
 refine (template_local_call_ind whnf_inv _ _ (request_whnf Γ X) (Some R) ready); clear Γ X R ready.
 - intros q result local called e. destruct q as [Γ X| | | |]; try exact I.
   destruct result as [R|]; [|exact I].
   change (template_whnf_invariant Γ X R).
   change (exec_with whnf_inv (TemplatePartial.whnf_step Σ universes Γ X) (Some R)) in e.
   destruct (isApp X) eqn:atom.
   + destruct X; try discriminate atom. cbn [TemplatePartial.whnf_step] in e.
     destruct (template_exec_with_action_inv _ _ _ _ _ _ e) as [[_ bad]|[f' [first rest]]];
       [discriminate bad|].
     destruct (template_exec_with_head_inv _ _ _ _ first)
       as [exposed [[H [P [-> [head [self _]]]]] _]].
     rw (template_decompose_spine H P head) in rest.
     destruct (template_application_step_stable Γ H _ R head self rest) as [value longer].
     split; [exact value|]. intros l r nonempty continued.
     lazymatch goal with |- template_local_call (request_whnf _ (mkApps (tApp ?f ?args) l)) _ =>
       replace (mkApps (tApp f args) l) with (tApp f (args ++ l))
         by (destruct l; [contradiction|reflexivity]);
       apply (template_generic_whnf_application Γ f (args ++ l) H P _ r exposed
         (template_decompose_spine H P head)) end.
     rw app_assoc. apply longer; assumption.
   + assert (value : template_head_value Γ R); [|split; [exact value|];
       exact (template_spine_stable_atom Γ X R atom called value)].
     clear local. destruct X; try discriminate atom; cbn [TemplatePartial.whnf_step] in e.
     all: try solve [template_tail_value e called].
     * (* case *)
       lazymatch type of called with context [tCase ?a ?b ?c ?d] =>
         rename a into ci0, b into p0, c into c0, d into brs0 end.
       unfold TemplatePartial.p_case_step in e.
       apply template_exec_with_option_inv in e.
       destruct (template_inductive Σ (ci_ind ci0)) as [[md id]|] eqn:ind; [|discriminate e].
       cbn beta iota in e.
       destruct (Ast.Env.ind_relevance id) eqn:rel; [|solve [template_tail_value e called]].
       destruct (template_exec_with_action_inv _ _ _ _ _ _ e) as [[_ bad]|[c' [first rest]]];
         [discriminate bad|].
       destruct (template_exec_with_head_inv _ _ _ _ first)
         as [exposed [[H [P [eq [head [self value]]]]] _]].
       destruct (decompose_app c') as [h sp] eqn:dec. cbn beta iota in rest.
       destruct h; try solve [template_tail_value rest called].
       all: apply template_exec_with_ret_inv in rest; injection rest as <-.
       all: apply template_head_value_atom; [reflexivity|].
       all: template_local_execution.
       all: change (exec (TemplatePartial.whnf_step Σ universes Γ (tCase ci0 p0 c' brs0))
         (Some (tCase ci0 p0 c' brs0))).
       all: cbn [TemplatePartial.whnf_step]; unfold TemplatePartial.p_case_step; rw ind.
       all: apply template_generic_bind_option; cbn beta iota; rw rel.
       all: (eapply template_generic_bind; [apply template_generic_head; exact value|]).
       all: cbn beta iota; rw dec; template_local_constructor.
     * (* projection *)
       lazymatch type of called with context [tProj ?a ?b] => rename a into pr0, b into c0 end.
       destruct (template_exec_with_action_inv _ _ _ _ _ _ e) as [[_ bad]|[c' [first rest]]];
         [discriminate bad|].
       destruct (template_exec_with_head_inv _ _ _ _ first)
         as [exposed [[H [P [eq [head [self value]]]]] _]].
       unfold TemplatePartial.p_projection_step in rest.
       destruct (decompose_app c') as [h sp] eqn:dec. cbn beta iota in rest.
       destruct h; try solve [template_tail_value rest called].
       all: apply template_exec_with_ret_inv in rest; injection rest as <-.
       all: apply template_head_value_atom; [reflexivity|].
       all: apply (template_generic_whnf_projection Γ pr0 c' c' _ value).
       all: unfold TemplatePartial.p_projection_step; rw dec; template_local_constructor.
 - intros q result foreign called. destruct q; try exact I. discriminate foreign.
Qed.

(** The exported forms. *)
Lemma template_generic_whnf_value Γ X R :
 template_local_call (request_whnf Γ X) (Some R) ->
 template_local_call (request_whnf Γ R) (Some R).
Proof.
 intro ready. destruct (template_whnf_invariant_holds Γ X R ready) as [[H [P [_ [_ [_ value]]]]] _].
 exact value.
Qed.

Lemma template_generic_whnf_spine Γ X R l r :
 template_local_call (request_whnf Γ X) (Some R) ->
 template_local_call (request_whnf Γ (mkApps R l)) r ->
 template_local_call (request_whnf Γ (mkApps X l)) r.
Proof.
 intros ready continued.
 destruct (template_whnf_invariant_holds Γ X R ready) as [[H [P [_ [_ [_ value]]]]] stable].
 destruct l as [|a l]; [|apply stable; [discriminate|exact continued]].
 change (template_local_call (request_whnf Γ R) r) in continued.
 change (template_local_call (request_whnf Γ X) r).
 rw -(template_local_functional _ _ _ value continued). exact ready.
Qed.

End Graph.

(** The original checker instantiates the same local execution rules. *)
Section Graph.
Context (Σ : Ast.Env.global_declarations) (universes : template_universe_comparison).
Let body := TemplatePartial.step Σ universes.
Local Abbreviation exec := (orec_returns body).

End Graph.
End TemplateConversionPartialGraph.

(** * [TemplateConversionPartialInference] *)
Module TemplateConversionPartialInference.
Arguments existT {A P}.
(** Type reading over flattened applications. Successful prefixes retain
    their actual intermediate type, and concatenate without shared fuel. *)
Import TemplateConversion TemplateConversionPartial PartialFixpoint TemplateConversionPartialGraph
  TemplateConversionVerdicts.TemplateConversionLocalModel.
Import utils.
Import BasicAst Universes.
Import Ast AstUtils TemplateBasicAst.
Import Partial PFix.
Import ssreflect.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Module T := Ast.
Module E := Ast.Env.

Section Inference.
Context (Σ : E.global_declarations) (universes : template_universe_comparison).
Context `{model : template_local_model Σ universes}.
Local Abbreviation exec := (template_local_exec).
Local Abbreviation apply_type := (TemplatePartial.p_apply_type TemplatePartial.call_whnf).

Lemma template_generic_apply_type_cons Γ A na dom cod arg args (result : option T.term) :
 template_local_call (request_whnf Γ A) (Some (T.tProd na dom cod)) ->
 exec (apply_type Γ (T.subst0 [arg] cod) args) result ->
 exec (apply_type Γ A (arg :: args)) result.
Proof.
 intros exposed rest. cbn [TemplatePartial.p_apply_type].
 eapply template_generic_bind; [apply template_generic_head; exact exposed|exact rest].
Qed.

Lemma template_generic_apply_type_append Γ A args rest U V :
 exec (apply_type Γ A args) (Some U) ->
 exec (apply_type Γ U rest) (Some V) ->
 exec (apply_type Γ A (args ++ rest)) (Some V).
Proof.
 induction args as [|arg args ih] in A, U |- *; intros prefix suffix.
 - apply (template_local_ret_inv) in prefix. injection prefix as ->. exact suffix.
 - cbn [TemplatePartial.p_apply_type] in prefix |- *.
   destruct (template_generic_bind_inv Σ universes _ _ _ prefix)
     as [[failed impossible]|[head [exposed tail]]]; [discriminate impossible|].
   destruct head; try (apply (template_local_ret_inv) in tail; discriminate tail).
   eapply template_generic_bind; [exact exposed|].
   eapply ih; eassumption.
Qed.

Lemma template_generic_infer_application Γ f args A (result : option T.term) :
 template_local_call (request_infer Γ f) (Some A) ->
 exec (apply_type Γ A args) result ->
 template_local_call (request_infer Γ (T.tApp f args)) result.
Proof.
 intros inferred applied.
 apply (template_local_returns_graph (request_infer Γ (T.tApp f args)) eq_refl).
 change (exec (TemplatePartial.p_infer_step Σ universes TemplatePartial.call_whnf TemplatePartial.sort_of
   TemplatePartial.infer Γ (T.tApp f args)) result).
 cbn [TemplatePartial.p_infer_step].
 eapply template_generic_bind; [apply template_generic_infer; exact inferred|exact applied].
Qed.

Lemma template_generic_infer_application_inv Γ f args T :
 template_local_call (request_infer Γ (Ast.tApp f args)) (Some T) ->
 exists A, template_local_call (request_infer Γ f) (Some A) /\ exec (apply_type Γ A args) (Some T).
Proof.
 intro execution. template_local_unfold execution.
 change (exec (TemplatePartial.p_infer_step Σ universes TemplatePartial.call_whnf TemplatePartial.sort_of
   TemplatePartial.infer Γ (Ast.tApp f args)) (Some T)) in execution.
 cbn [TemplatePartial.p_infer_step] in execution.
 destruct (template_generic_bind_inv Σ universes _ _ _ execution)
   as [[failed impossible]|[A [inferred rest]]]; [discriminate impossible|].
 exists A. split; [|exact rest].
 exact (template_generic_call_inv Σ universes (request_infer Γ f) _ inferred).
Qed.

(** The input may already be an application. In that case its stored spine
    is extended, while the reader reuses the inferred incoming head type. *)
Lemma template_generic_infer_mkApp Γ f arg A na dom cod :
 template_local_call (request_infer Γ f) (Some A) ->
 template_local_call (request_whnf Γ A) (Some (T.tProd na dom cod)) ->
 template_local_call (request_infer Γ (T.mkApps f [arg])) (Some (T.subst0 [arg] cod)).
Proof.
 intros inferred exposed.
 assert (last : exec (apply_type Γ A [arg]) (Some (T.subst0 [arg] cod))).
 { apply template_generic_apply_type_cons with (na := na) (dom := dom) (cod := cod); [exact exposed|template_local_constructor]. }
 destruct f; try solve [eapply template_generic_infer_application; eassumption].
 destruct (template_generic_infer_application_inv _ _ _ _ inferred) as [initial [head prefix]].
 eapply template_generic_infer_application; [exact head|].
 eapply template_generic_apply_type_append; [exact prefix|exact last].
Qed.

(** Flattening a pending spine preserves its principal intermediate type. *)
Lemma template_generic_infer_mkApps Γ f args A R :
 template_local_call (request_infer Γ f) (Some A) ->
 exec (apply_type Γ A args) (Some R) ->
 template_local_call (request_infer Γ (T.mkApps f args)) (Some R).
Proof.
 intros inferred applied. destruct args as [|arg args].
 - apply (template_local_ret_inv) in applied. injection applied as <-.
   now rw AstUtils.mkApps_nil.
 - destruct f; try solve [eapply template_generic_infer_application; eassumption].
   destruct (template_generic_infer_application_inv _ _ _ _ inferred)
     as [initial [head prefix]].
   eapply template_generic_infer_application; [exact head|].
   eapply template_generic_apply_type_append; [exact prefix|exact applied].
Qed.
End Inference.

End TemplateConversionPartialInference.

(** * [TemplateConversionPartialReduction] *)
From MetaRocq.TemplatePCUIC Require TemplateSyntaxEquality.
Module TemplateConversionPartialReduction.
Arguments existT {A P}.
(** Operational graph rules for weak-head reduction. A rule carries only
    the recursive executions it actually uses; rejected guards and blocked
    eliminations require no execution of their continuations. *)
Import TemplateConversion TemplateConversionPartial TemplateSyntaxEquality PartialFixpoint TemplateConversionPartialGraph.
Import utils.
Import BasicAst Universes.
Import Ast AstUtils TemplateBasicAst.
Import TemplateConversionVerdicts.TemplateConversionLocalModel.
Import Partial PFix.
Import ssreflect.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Module T := Ast.
Module E := Ast.Env.
Module B := TemplateBasicAst.
Local Ltac partial_execution := template_local_execution.

Section Reduction.
Context (Σ : E.global_declarations) (universes : template_universe_comparison).
Context `{model : template_local_model Σ universes}.
Local Abbreviation exec := (template_local_exec).

Lemma template_generic_whnf_leaf Γ t :
 (match t with
  | T.tRel _ | T.tConst _ _ | T.tApp _ _ | T.tCase _ _ _ _ | T.tProj _ _
  | T.tLetIn _ _ _ _ | T.tCast _ _ _ => False
  | _ => True end) ->
 template_local_call (request_whnf Γ t) (Some t).
Proof.
 intro leaf. partial_execution.
 destruct t; try contradiction; template_local_constructor.
Qed.

Lemma template_generic_whnf_atomic_spine Γ head args :
 (match head with T.tInd _ _ | T.tConstruct _ _ _ | T.tCoFix _ _ => True | _ => False end) ->
 template_local_call (request_whnf Γ (T.mkApps head args)) (Some (T.mkApps head args)).
Proof.
 intro atom. destruct head; try contradiction; destruct args as [|arg args];
   try (apply template_generic_whnf_leaf; exact I).
 all: partial_execution; cbn [TemplatePartial.step TemplatePartial.whnf_step T.mkApps].
 all: eapply template_generic_bind;
   [apply template_generic_head, template_generic_whnf_leaf; exact I|template_local_constructor].
Qed.

Lemma template_generic_whnf_assumption Γ k d :
 nth_error Γ k = Some d -> d.(B.decl_body) = None ->
 template_local_call (request_whnf Γ (T.tRel k)) (Some (T.tRel k)).
Proof.
 intros selected assumption. partial_execution.
 change (exec (TemplatePartial.whnf_step Σ universes Γ (T.tRel k)) (Some (T.tRel k))).
 cbn [TemplatePartial.whnf_step]. rw selected assumption. template_local_constructor.
Qed.

Lemma template_generic_whnf_definition Γ k d value (result : option T.term) :
 nth_error Γ k = Some d -> d.(B.decl_body) = Some value ->
 template_local_call (request_whnf Γ (T.lift (S k) 0 value)) result ->
 template_local_call (request_whnf Γ (T.tRel k)) result.
Proof.
 intros selected defined child. partial_execution.
 change (exec (TemplatePartial.whnf_step Σ universes Γ (T.tRel k)) result).
 cbn [TemplatePartial.whnf_step]. rw selected defined.
 apply template_generic_head. exact child.
Qed.

Lemma template_generic_whnf_constant Γ kn inst cb value (result : option T.term) :
 template_lookup Σ kn = Some (E.ConstantDecl cb) -> cb.(E.cst_body) = Some value ->
 template_local_call (request_whnf Γ (subst_instance inst value)) result ->
 template_local_call (request_whnf Γ (T.tConst kn inst)) result.
Proof.
 intros declared defined child. partial_execution.
 change (exec (TemplatePartial.whnf_step Σ universes Γ (T.tConst kn inst)) result).
 cbn [TemplatePartial.whnf_step TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw declared defined. apply template_generic_head. exact child.
Qed.

Lemma template_generic_whnf_axiom Γ kn inst cb :
 template_lookup Σ kn = Some (E.ConstantDecl cb) -> cb.(E.cst_body) = None ->
 template_local_call (request_whnf Γ (T.tConst kn inst)) (Some (T.tConst kn inst)).
Proof.
 intros declared axiom. partial_execution.
 change (exec (TemplatePartial.whnf_step Σ universes Γ (T.tConst kn inst)) (Some (T.tConst kn inst))).
 cbn [TemplatePartial.whnf_step TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw declared axiom. template_local_constructor.
Qed.

Lemma template_generic_application_blocked Γ f args :
 (match f,args with
  | T.tLambda _ _ _,_ :: _ | T.tFix _ _,_ | T.tConst _ _,_ => False
  | _,_ => True end) ->
 exec (TemplatePartial.p_application_step Σ universes Γ f args) (Some (T.mkApps f args)).
Proof.
 intro blocked. destruct f; try contradiction; try template_local_constructor.
 destruct args; [template_local_constructor|contradiction].
Qed.

(** A constant head consults its declaration: only the two quotient
    eliminators can consume arguments. *)
Lemma template_generic_application_constant_plain Γ kn inst args cb :
 template_lookup Σ kn = Some (E.ConstantDecl cb) ->
 (match cb.(E.cst_quot) with
  | Some MetaRocq.Common.Environment.QuotLift | Some MetaRocq.Common.Environment.QuotInd => False
  | _ => True end) ->
 exec (TemplatePartial.p_application_step Σ universes Γ (T.tConst kn inst) args)
   (Some (T.mkApps (T.tConst kn inst) args)).
Proof.
 intros lookup plain.
 cbn [TemplatePartial.p_application_step].
 destruct (template_quot_registered universes kn); [|template_local_constructor].
 rw lookup.
 destruct cb.(E.cst_quot) as [[]|]; try contradiction; template_local_constructor.
Qed.

Lemma template_generic_application_constant_missing Γ kn inst args :
 (match template_lookup Σ kn with Some (E.ConstantDecl _) => False | _ => True end) ->
 exec (TemplatePartial.p_application_step Σ universes Γ (T.tConst kn inst) args)
   (Some (T.mkApps (T.tConst kn inst) args)).
Proof.
 intro missing. cbn [TemplatePartial.p_application_step].
 destruct (template_quot_registered universes kn); [|template_local_constructor].
 destruct (template_lookup Σ kn) as [[]|]; try contradiction; template_local_constructor.
Qed.

(** The matched argument index of a quotient eliminator. *)
Definition template_quot_matched (cb : E.constant_body) matched : Prop :=
 match cb.(E.cst_quot) with
 | Some MetaRocq.Common.Environment.QuotLift => matched = 5
 | Some MetaRocq.Common.Environment.QuotInd => matched = 4
 | _ => False end.

Local Ltac quot_dispatch lookup kind :=
 cbn [TemplatePartial.p_application_step];
 lazymatch goal with
 | r : template_quot_registered _ _ = true |- _ => rw r
 | |- template_quot_registered _ _ = true -> _ =>
   let r := fresh "registered" in intro r; rw r
 end; rw lookup;
 unfold template_quot_matched in kind;
 let shape := fresh "shape" in
 destruct (E.cst_quot _) as [[]|] eqn:shape; try contradiction; subst;
 unfold TemplatePartial.p_quot_step;
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].

Lemma template_generic_application_quot_short Γ kn inst args cb matched :
 template_lookup Σ kn = Some (E.ConstantDecl cb) -> template_quot_matched cb matched ->
 nth_error args matched = None ->
 template_quot_registered universes kn = true ->
 exec (TemplatePartial.p_application_step Σ universes Γ (T.tConst kn inst) args)
   (Some (T.mkApps (T.tConst kn inst) args)).
Proof.
 intros lookup kind short. quot_dispatch lookup kind.
 all: rw short; template_local_constructor.
Qed.

Lemma template_generic_application_quot_irrelevant Γ kn inst args cb matched arg :
 template_lookup Σ kn = Some (E.ConstantDecl cb) -> template_quot_matched cb matched ->
 nth_error args matched = Some arg ->
 TemplatePartial.template_quot_relevance cb inst matched = Some Irrelevant ->
 template_quot_registered universes kn = true ->
 exec (TemplatePartial.p_application_step Σ universes Γ (T.tConst kn inst) args)
   (Some (T.mkApps (T.tConst kn inst) args)).
Proof.
 intros lookup kind selected relevance. quot_dispatch lookup kind.
 all: rw selected relevance; template_local_constructor.
Qed.

Lemma template_generic_application_quot Γ kn inst args cb matched arg arg' m3 fn (result : option T.term) :
 template_lookup Σ kn = Some (E.ConstantDecl cb) -> template_quot_matched cb matched ->
 nth_error args matched = Some arg ->
 TemplatePartial.template_quot_relevance cb inst matched = Some Relevant ->
 template_local_call (request_whnf Γ arg) (Some arg') ->
 TemplatePartial.p_quot_mk_spine Σ arg' = Some m3 -> nth_error args 3 = Some fn ->
 template_local_call (request_whnf Γ (T.mkApps fn (m3 :: skipn (S matched) args))) result ->
 template_quot_registered universes kn = true ->
 exec (TemplatePartial.p_application_step Σ universes Γ (T.tConst kn inst) args) result.
Proof.
 intros lookup kind selected relevance argument spine function child. quot_dispatch lookup kind.
 all: rw selected relevance.
 all: eapply template_generic_bind; [apply template_generic_head; exact argument|].
 all: rw spine function; apply template_generic_head; exact child.
Qed.

Lemma template_generic_application_quot_stuck Γ kn inst args cb matched arg arg' args' :
 template_lookup Σ kn = Some (E.ConstantDecl cb) -> template_quot_matched cb matched ->
 nth_error args matched = Some arg ->
 TemplatePartial.template_quot_relevance cb inst matched = Some Relevant ->
 template_local_call (request_whnf Γ arg) (Some arg') ->
 TemplatePartial.p_quot_mk_spine Σ arg' = None ->
 args' = firstn matched args ++ arg' :: skipn (S matched) args ->
 template_quot_registered universes kn = true ->
 exec (TemplatePartial.p_application_step Σ universes Γ (T.tConst kn inst) args)
   (Some (T.mkApps (T.tConst kn inst) args')).
Proof.
 intros lookup kind selected relevance argument stuck split. subst args'. quot_dispatch lookup kind.
 all: rw selected relevance.
 all: eapply template_generic_bind; [apply template_generic_head; exact argument|].
 all: rw stuck; destruct (nth_error args 3); template_local_constructor.
Qed.

Lemma template_generic_application_fix_irrelevant Γ ds idx args rarg value arg :
 template_unfold false ds idx = Some (rarg,value) ->
 nth_error args rarg = Some arg ->
 template_fix_relevance ds idx = Some Irrelevant ->
 exec (TemplatePartial.p_application_step Σ universes Γ (T.tFix ds idx) args)
   (Some (T.mkApps (T.tFix ds idx) args)).
Proof.
 intros unfolded selected relevance.
 cbn [TemplatePartial.p_application_step TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw unfolded selected relevance. template_local_constructor.
Qed.

Lemma template_generic_application_fix_short Γ ds idx args rarg value :
 template_unfold false ds idx = Some (rarg,value) -> nth_error args rarg = None ->
 exec (TemplatePartial.p_application_step Σ universes Γ (T.tFix ds idx) args)
   (Some (T.mkApps (T.tFix ds idx) args)).
Proof.
 intros unfolded short.
 cbn [TemplatePartial.p_application_step TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw unfolded short. template_local_constructor.
Qed.

Lemma template_generic_application_fix Γ ds idx args rarg value arg arg' ind k inst fields (result : option T.term) :
 template_unfold false ds idx = Some (rarg,value) ->
 nth_error args rarg = Some arg -> template_fix_relevance ds idx = Some Relevant ->
 template_local_call (request_whnf Γ arg) (Some arg') ->
 AstUtils.decompose_app arg' = (T.tConstruct ind k inst,fields) ->
 template_local_call (request_whnf Γ
   (T.mkApps value (firstn rarg args ++ arg' :: skipn (S rarg) args))) result ->
 exec (TemplatePartial.p_application_step Σ universes Γ (T.tFix ds idx) args) result.
Proof.
 intros unfolded selected relevance argument constructor child.
 cbn [TemplatePartial.p_application_step TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw unfolded selected relevance.
 eapply template_generic_bind; [apply template_generic_head; exact argument|].
 rw constructor. apply template_generic_head. exact child.
Qed.

Lemma template_generic_application_fix_stuck Γ ds idx args rarg value arg arg' head fields :
 template_unfold false ds idx = Some (rarg,value) ->
 nth_error args rarg = Some arg -> template_fix_relevance ds idx = Some Relevant ->
 template_local_call (request_whnf Γ arg) (Some arg') ->
 AstUtils.decompose_app arg' = (head,fields) ->
 (match head with T.tConstruct _ _ _ => False | _ => True end) ->
 exec (TemplatePartial.p_application_step Σ universes Γ (T.tFix ds idx) args)
   (Some (T.mkApps (T.tFix ds idx) (firstn rarg args ++ arg' :: skipn (S rarg) args))).
Proof.
 intros unfolded selected relevance argument decomposed stuck.
 cbn [TemplatePartial.p_application_step TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw unfolded selected relevance.
 eapply template_generic_bind; [apply template_generic_head; exact argument|].
 rw decomposed. destruct head; try contradiction; template_local_constructor.
Qed.

Lemma template_generic_projection_cofix Γ pr ds idx args rarg value (result : option T.term) :
 template_unfold true ds idx = Some (rarg,value) ->
 template_local_call (request_whnf Γ (T.tProj pr (T.mkApps value args))) result ->
 exec (TemplatePartial.p_projection_step Γ pr (T.mkApps (T.tCoFix ds idx) args)) result.
Proof.
 intros unfolded child. unfold TemplatePartial.p_projection_step.
 rw decompose_app_mkApps //=.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw unfolded. apply template_generic_head. exact child.
Qed.

Lemma template_generic_projection_stuck Γ pr c head args :
 AstUtils.decompose_app c = (head,args) ->
 (match head with T.tConstruct _ _ _ | T.tCoFix _ _ => False | _ => True end) ->
 exec (TemplatePartial.p_projection_step Γ pr c) (Some (T.tProj pr c)).
Proof.
 intros decomposed stuck. unfold TemplatePartial.p_projection_step. rw decomposed.
 destruct head; try contradiction; template_local_constructor.
Qed.
Local Abbreviation case_step :=
 (TemplatePartial.p_case_step Σ universes TemplatePartial.call_whnf
   TemplatePartial.sort_of TemplatePartial.compare).

Lemma template_generic_whnf_case Γ ci p c brs (result : option T.term) :
 exec (case_step Γ ci p c brs) result ->
 template_local_call (request_whnf Γ (T.tCase ci p c brs)) result.
Proof. intro execution. partial_execution. exact execution. Qed.

Lemma template_generic_case_stuck Γ ci p c brs md id c' head args :
 template_inductive Σ ci.(ci_ind) = Some (md,id) -> id.(E.ind_relevance) = Relevant ->
 template_local_call (request_whnf Γ c) (Some c') ->
 AstUtils.decompose_app c' = (head,args) ->
 (match head with T.tConstruct _ _ _ | T.tCoFix _ _ => False | _ => True end) ->
 exec (case_step Γ ci p c brs) (Some (T.tCase ci p c' brs)).
Proof.
 intros declared relevance scrutinee decomposed stuck.
 unfold TemplatePartial.p_case_step.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw declared relevance.
 eapply template_generic_bind; [apply template_generic_head; exact scrutinee|].
 rw decomposed. destruct head; try contradiction; template_local_constructor.
Qed.

(** Relevant iota on Template terms, from the exposed constructor spine. *)
Lemma template_generic_iota Γ ci p c brs md id k inst args br cd fields values result :
 template_inductive Σ ci.(ci_ind) = Some (md,id) -> id.(E.ind_relevance) = Relevant ->
 template_local_call (request_whnf Γ c) (Some (T.mkApps (T.tConstruct ci.(ci_ind) k inst) args)) ->
 template_masked_leq universes ci.(ci_ind) inst p.(T.puinst) = Some true ->
 nth_error brs k = Some br -> nth_error id.(E.ind_ctors) k = Some cd ->
 template_fields_context ci.(ci_ind) p.(T.puinst) md cd p.(T.pparams) br.(T.bcontext) = Some fields ->
 template_context_values fields (skipn ci.(ci_npar) args) = Some values ->
 template_local_call (request_whnf Γ (T.subst0 values br.(T.bbody))) result ->
 template_local_call (request_whnf Γ (T.tCase ci p c brs)) result.
Proof.
 intros lookup relevant exposed instances branch constructor fs vs reduced.
 apply template_generic_whnf_case. unfold TemplatePartial.p_case_step.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw lookup relevant.
 eapply template_generic_bind; [apply template_generic_head; exact exposed|].
 rw (AstUtils.decompose_app_mkApps (T.tConstruct _ _ _) _ eq_refl) ReflectEq.eqb_refl.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw instances branch /= constructor /= fs /= vs /=.
 apply template_generic_head. exact reduced.
Qed.
End Reduction.

End TemplateConversionPartialReduction.

(** * [TemplateConversionPartialPrefixes] *)
Module TemplateConversionPartialPrefixes.
Arguments existT {A P}.
(** Weak-head execution prefixes compose through pending continuations.
    These statements concern actual partial call graphs, including defined
    failures, and require no simultaneous bounds for their executions. *)
Import TemplateConversion TemplateConversionPartial PartialFixpoint TemplateConversionPartialGraph TemplateConversionPartialReduction.
Import utils.
Import BasicAst Universes.
Import Ast AstUtils TemplateBasicAst.
Import TemplateConversionVerdicts.TemplateConversionLocalModel.
Import Partial PFix.
Import ssreflect.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Section Prefixes.
Context (Σ : Ast.Env.global_declarations) (universes : template_universe_comparison).
Context `{model : template_local_model Σ universes}.
Local Abbreviation exec := (template_local_exec).

Definition template_generic_prefix Γ t u : Prop :=
 forall result, template_local_call (request_whnf Γ u) result -> template_local_call (request_whnf Γ t) result.

Lemma template_generic_prefix_refl Γ t : template_generic_prefix Γ t t.
Proof. intros result execution. exact execution. Qed.

Lemma template_generic_prefix_trans Γ t u v :
 template_generic_prefix Γ t u -> template_generic_prefix Γ u v -> template_generic_prefix Γ t v.
Proof. intros first second result execution. apply first, second. exact execution. Qed.

Lemma template_generic_prefix_bind {X} Γ t u
 (k : Ast.term -> TemplatePartial.action X) result :
 template_generic_prefix Γ t u ->
 exec (TemplatePartial.action_bind (TemplatePartial.call_whnf Γ u) k) result ->
 exec (TemplatePartial.action_bind (TemplatePartial.call_whnf Γ t) k) result.
Proof.
 intros prefix execution.
 destruct (template_generic_bind_inv Σ universes _ _ _ execution) as [[failed ->]|[value [first last]]].
 - apply template_generic_bind_none, template_generic_head, prefix.
   apply template_generic_head_inv. exact failed.
 - eapply template_generic_bind; [apply template_generic_head, prefix|exact last].
   apply template_generic_head_inv. exact first.
Qed.

Lemma template_generic_prefix_beta Γ na A t arg args :
 template_generic_prefix Γ
   (Ast.mkApps (Ast.mkApps (Ast.tLambda na A t) [arg]) args)
   (Ast.mkApps (Ast.subst0 [arg] t) args).
Proof.
 intros result child. rw AstUtils.mkApps_app /=.
 eapply template_generic_whnf_application
   with (h := Ast.tLambda na A t) (head := Ast.tLambda na A t) (prefix := []).
 - apply template_generic_whnf_leaf. exact I.
 - reflexivity.
 - apply template_generic_application_beta. exact child.
Qed.

Lemma template_generic_prefix_let Γ na value A t :
 template_generic_prefix Γ (Ast.tLetIn na value A t) (Ast.subst0 [value] t).
Proof. intros result child. apply template_generic_whnf_let. exact child. Qed.

Lemma template_generic_prefix_projection Γ p t u :
 template_generic_prefix Γ t u ->
 template_generic_prefix Γ (Ast.tProj p t) (Ast.tProj p u).
Proof.
 intros prefix result execution.
 template_local_unfold execution.
 apply (template_local_returns_graph (request_whnf Γ (Ast.tProj p t)) eq_refl).
 change (exec (TemplatePartial.whnf_step Σ universes Γ (Ast.tProj p t)) result).
 change (exec (TemplatePartial.whnf_step Σ universes Γ (Ast.tProj p u)) result) in execution.
 cbn [TemplatePartial.whnf_step] in execution |- *.
 eapply template_generic_prefix_bind; [exact prefix|exact execution].
Qed.

Lemma template_generic_prefix_relevant_case Γ ci p t u brs md id :
 template_inductive Σ ci.(ci_ind) = Some (md,id) -> id.(Ast.Env.ind_relevance) = Relevant ->
 template_generic_prefix Γ t u ->
 template_generic_prefix Γ (Ast.tCase ci p t brs) (Ast.tCase ci p u brs).
Proof.
 intros declared relevant prefix result execution.
 template_local_unfold execution.
 apply (template_local_returns_graph (request_whnf Γ (Ast.tCase ci p t brs)) eq_refl).
 change (exec (TemplatePartial.p_case_step Σ universes TemplatePartial.call_whnf
   TemplatePartial.sort_of TemplatePartial.compare Γ ci p t brs) result).
 change (exec (TemplatePartial.p_case_step Σ universes TemplatePartial.call_whnf
   TemplatePartial.sort_of TemplatePartial.compare Γ ci p u brs) result) in execution.
 unfold TemplatePartial.p_case_step in execution |- *.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution |- *.
 rw declared relevant in execution |- *.
 eapply template_generic_prefix_bind; [exact prefix|exact execution].
Qed.

(** Prefixes up to a relation on the results (note 201.36). The exact
    prefix above is the instance [R = eq]. *)
Definition template_generic_prefix_up_to (R : Ast.term -> Ast.term -> Prop) Γ t u : Prop :=
 forall r, template_local_call (request_whnf Γ u) (Some r) ->
 exists r', template_local_call (request_whnf Γ t) (Some r') /\ R r' r.

Lemma template_generic_prefix_up_to_of_prefix (R : Ast.term -> Ast.term -> Prop)
 (R_refl : forall x, R x x) Γ t u :
 template_generic_prefix Γ t u -> template_generic_prefix_up_to R Γ t u.
Proof. intros prefix r execution. exists r. split; [exact (prefix _ execution)|apply R_refl]. Qed.

Lemma template_generic_prefix_up_to_eq Γ t u :
 template_generic_prefix_up_to eq Γ t u ->
 forall r, template_local_call (request_whnf Γ u) (Some r) ->
 template_local_call (request_whnf Γ t) (Some r).
Proof. intros prefix r execution. destruct (prefix r execution) as [r' [call ->]]. exact call. Qed.

Lemma template_generic_prefix_up_to_refl (R : Ast.term -> Ast.term -> Prop)
 (R_refl : forall x, R x x) Γ t : template_generic_prefix_up_to R Γ t t.
Proof. apply template_generic_prefix_up_to_of_prefix; [exact R_refl|apply template_generic_prefix_refl]. Qed.

Lemma template_generic_prefix_up_to_trans (R : Ast.term -> Ast.term -> Prop)
 (R_trans : forall x y z, R x y -> R y z -> R x z) Γ t u v :
 template_generic_prefix_up_to R Γ t u -> template_generic_prefix_up_to R Γ u v ->
 template_generic_prefix_up_to R Γ t v.
Proof.
 intros first second r execution.
 destruct (second r execution) as [m [middle related]].
 destruct (first m middle) as [r' [call related']].
 exists r'. split; [exact call|exact (R_trans _ _ _ related' related)].
Qed.

Lemma template_generic_prefix_up_to_value (R : Ast.term -> Ast.term -> Prop) Γ t u v w :
 template_local_call (request_whnf Γ t) (Some v) ->
 template_local_call (request_whnf Γ u) (Some w) -> R v w ->
 template_generic_prefix_up_to R Γ t u.
Proof.
 intros left right related r execution.
 pose proof (template_local_functional _ _ _ right execution) as same. injection same as <-.
 exists v. split; [exact left|exact related].
Qed.

(** The endpoint relation of note 201.35 (e): equality after erasing, at a
    block with a covariance mask, the instance and parameters of a
    constructor application, and the instance, parameters and inverted
    indices of a match. *)
Definition template_cov_block ind : bool :=
 match universes.(template_cov_mask) ind with Some _ => true | None => false end.

Definition template_cov_npars ind : nat :=
 match template_inductive Σ ind with Some (md,_) => md.(Ast.Env.ind_npars) | None => 0 end.

(** A match of a covariant block is related up to its parameters, inverted
    indices and instance only at a relevant block: only [dn_upI_case]
    changes them, and it pushes at relevant blocks (note 201.41). *)
Definition template_cov_case_block ind : bool :=
 template_cov_block ind &&
 match template_inductive Σ ind with
 | Some (_, id) => match id.(Ast.Env.ind_relevance) with Irrelevant => false | _ => true end
 | None => true
 end.

Definition template_cov_erase_params (n : nat) (args : list Ast.term) : list Ast.term :=
 List.map (fun _ => Ast.tRel 0) (firstn n args) ++ skipn n args.

Fixpoint template_cov_erase (t : Ast.term) : Ast.term :=
 match t with
 | Ast.tEvar ev args => Ast.tEvar ev (List.map template_cov_erase args)
 | Ast.tCast c kind ty => Ast.tCast (template_cov_erase c) kind (template_cov_erase ty)
 | Ast.tProd na A B => Ast.tProd na (template_cov_erase A) (template_cov_erase B)
 | Ast.tLambda na A B => Ast.tLambda na (template_cov_erase A) (template_cov_erase B)
 | Ast.tLetIn na b ty b' =>
   Ast.tLetIn na (template_cov_erase b) (template_cov_erase ty) (template_cov_erase b')
 | Ast.tConstruct ind k u => if template_cov_block ind then Ast.tConstruct ind k [] else t
 | Ast.tApp f args =>
   let args' := List.map template_cov_erase args in
   match f with
   | Ast.tConstruct ind k u =>
     if template_cov_block ind
     then Ast.tApp (Ast.tConstruct ind k []) (template_cov_erase_params (template_cov_npars ind) args')
     else Ast.tApp f args'
   | _ => Ast.tApp (template_cov_erase f) args'
   end
 | Ast.tCase ci p c brs =>
   let p' := Ast.map_predicate id template_cov_erase template_cov_erase p in
   let p'' := if template_cov_block ci.(ci_ind)
     then {| Ast.puinst := []; Ast.pparams := List.map (fun _ => Ast.tRel 0) p.(Ast.pparams);
             Ast.pcontext := p.(Ast.pcontext); Ast.preturn := p'.(Ast.preturn); Ast.pinvert := None |}
     else p' in
   Ast.tCase ci p'' (template_cov_erase c) (Ast.map_branches template_cov_erase brs)
 | Ast.tProj pr c => Ast.tProj pr (template_cov_erase c)
 | Ast.tFix mfix idx => Ast.tFix (List.map (map_def template_cov_erase template_cov_erase) mfix) idx
 | Ast.tCoFix mfix idx => Ast.tCoFix (List.map (map_def template_cov_erase template_cov_erase) mfix) idx
 | Ast.tArray u arr def ty =>
   Ast.tArray u (List.map template_cov_erase arr) (template_cov_erase def) (template_cov_erase ty)
 | _ => t
 end.

Definition cov_masked_eq (t u : Ast.term) : Prop := template_cov_erase t = template_cov_erase u.

Lemma cov_masked_eq_refl t : cov_masked_eq t t.
Proof. reflexivity. Qed.
Lemma cov_masked_eq_sym t u : cov_masked_eq t u -> cov_masked_eq u t.
Proof. unfold cov_masked_eq. now intros ->. Qed.
Lemma cov_masked_eq_trans t u v : cov_masked_eq t u -> cov_masked_eq u v -> cov_masked_eq t v.
Proof. unfold cov_masked_eq. now intros -> ->. Qed.
Lemma cov_masked_eq_of_eq t u : t = u -> cov_masked_eq t u.
Proof. now intros ->. Qed.

(** The oriented relation of note 201.38, item 2: [template_cov_below w v]
    relates a Template term [w] reached by evaluation to the translation [v]
    of a typed term. It is a congruence, except at a block with a
    covariance mask: a constructor of [w] sits at an instance below [v]'s
    and its parameters are free; a match of [w] sits at an instance above
    [v]'s and its parameters and inverted indices are free. It is stated
    as an inductive relation (the fixpoint form of 201.38 is not used). *)
Definition template_cov_head (f : Ast.term) : option inductive :=
 match f with
 | Ast.tConstruct ind _ _ => if template_cov_block ind then Some ind else None
 | _ => None
 end.

(** Arguments of a constructor of a covariant block: the first [n]
    (the parameters) are free, the others related. *)
Inductive template_cov_fields (R : Ast.term -> Ast.term -> Prop) : nat -> list Ast.term -> list Ast.term -> Prop :=
| template_cov_fields_nil n : template_cov_fields R n [] []
| template_cov_fields_param n x y xs ys :
  template_cov_fields R n xs ys -> template_cov_fields R (S n) (x :: xs) (y :: ys)
| template_cov_fields_field x y xs ys :
  R x y -> template_cov_fields R 0 xs ys -> template_cov_fields R 0 (x :: xs) (y :: ys).

Definition template_cov_atom (t : Ast.term) : bool :=
 match t with
 | Ast.tRel _ | Ast.tVar _ | Ast.tSort _ | Ast.tConst _ _ | Ast.tInd _ _
 | Ast.tInt _ | Ast.tFloat _ | Ast.tString _ => true
 | _ => false
 end.

Definition template_cov_instance ind (u u' : Instance.t) : Prop :=
 if template_cov_block ind then template_masked_leq universes ind u u' = Some true else u = u'.

(** Predicates of a match: at a relevant covariant block the instance of
    [w] is above, the parameters and inverted indices are free (same
    shape); elsewhere, including an irrelevant covariant block, the
    predicate is related by the congruence (note 201.41). *)
Inductive template_cov_inverted (R : Ast.term -> Ast.term -> Prop) : option (list Ast.term) -> option (list Ast.term) -> Prop :=
| template_cov_inverted_some xs ys : Forall2 R xs ys -> template_cov_inverted R (Some xs) (Some ys)
| template_cov_inverted_none : template_cov_inverted R None None.

Inductive template_cov_predicate (R : Ast.term -> Ast.term -> Prop) (ind : inductive) :
  Ast.predicate Ast.term -> Ast.predicate Ast.term -> Prop :=
| template_cov_predicate_block p p' :
  template_cov_case_block ind = true ->
  template_masked_leq universes ind p'.(Ast.puinst) p.(Ast.puinst) = Some true ->
  #|p.(Ast.pparams)| = #|p'.(Ast.pparams)| ->
  template_cov_inverted (fun _ _ => True) p.(Ast.pinvert) p'.(Ast.pinvert) ->
  p.(Ast.pcontext) = p'.(Ast.pcontext) -> R p.(Ast.preturn) p'.(Ast.preturn) ->
  template_cov_predicate R ind p p'
| template_cov_predicate_plain p p' :
  template_cov_case_block ind = false ->
  p.(Ast.puinst) = p'.(Ast.puinst) -> Forall2 R p.(Ast.pparams) p'.(Ast.pparams) ->
  template_cov_inverted R p.(Ast.pinvert) p'.(Ast.pinvert) ->
  p.(Ast.pcontext) = p'.(Ast.pcontext) -> R p.(Ast.preturn) p'.(Ast.preturn) ->
  template_cov_predicate R ind p p'.

Inductive template_cov_below : Ast.term -> Ast.term -> Prop :=
| template_cov_below_evar n xs ys :
  Forall2 template_cov_below xs ys -> template_cov_below (Ast.tEvar n xs) (Ast.tEvar n ys)
| template_cov_below_cast c k t c' t' :
  template_cov_below c c' -> template_cov_below t t' ->
  template_cov_below (Ast.tCast c k t) (Ast.tCast c' k t')
| template_cov_below_prod na A B A' B' :
  template_cov_below A A' -> template_cov_below B B' ->
  template_cov_below (Ast.tProd na A B) (Ast.tProd na A' B')
| template_cov_below_lambda na A B A' B' :
  template_cov_below A A' -> template_cov_below B B' ->
  template_cov_below (Ast.tLambda na A B) (Ast.tLambda na A' B')
| template_cov_below_letin na b A t b' A' t' :
  template_cov_below b b' -> template_cov_below A A' -> template_cov_below t t' ->
  template_cov_below (Ast.tLetIn na b A t) (Ast.tLetIn na b' A' t')
| template_cov_below_construct ind k u u' :
  template_cov_instance ind u u' ->
  template_cov_below (Ast.tConstruct ind k u) (Ast.tConstruct ind k u')
| template_cov_below_app f f' args args' :
  template_cov_below f f' -> template_cov_head f = None ->
  Forall2 template_cov_below args args' ->
  template_cov_below (Ast.tApp f args) (Ast.tApp f' args')
| template_cov_below_app_cov f f' ind args args' :
  template_cov_below f f' -> template_cov_head f = Some ind ->
  template_cov_fields template_cov_below (template_cov_npars ind) args args' ->
  template_cov_below (Ast.tApp f args) (Ast.tApp f' args')
| template_cov_below_case ci p p' c c' brs brs' :
  template_cov_predicate template_cov_below ci.(ci_ind) p p' ->
  template_cov_below c c' ->
  Forall2 (fun b b' => b.(Ast.bcontext) = b'.(Ast.bcontext) /\ template_cov_below b.(Ast.bbody) b'.(Ast.bbody)) brs brs' ->
  template_cov_below (Ast.tCase ci p c brs) (Ast.tCase ci p' c' brs')
| template_cov_below_proj pr c c' :
  template_cov_below c c' -> template_cov_below (Ast.tProj pr c) (Ast.tProj pr c')
| template_cov_below_fix ds es k :
  Forall2 (fun d e => d.(dname) = e.(dname) /\ d.(rarg) = e.(rarg) /\
    template_cov_below d.(dtype) e.(dtype) /\ template_cov_below d.(dbody) e.(dbody)) ds es ->
  template_cov_below (Ast.tFix ds k) (Ast.tFix es k)
| template_cov_below_cofix ds es k :
  Forall2 (fun d e => d.(dname) = e.(dname) /\ d.(rarg) = e.(rarg) /\
    template_cov_below d.(dtype) e.(dtype) /\ template_cov_below d.(dbody) e.(dbody)) ds es ->
  template_cov_below (Ast.tCoFix ds k) (Ast.tCoFix es k)
| template_cov_below_array u xs ys d d' A A' :
  Forall2 template_cov_below xs ys -> template_cov_below d d' -> template_cov_below A A' ->
  template_cov_below (Ast.tArray u xs d A) (Ast.tArray u ys d' A')
| template_cov_below_atom t : template_cov_atom t = true -> template_cov_below t t.

(** A nested induction principle for the relation. *)
Section CovInduction.
Context (P : Ast.term -> Ast.term -> Prop).
Local Abbreviation BP := (fun x y => template_cov_below x y /\ P x y).
Context
  (h_evar : forall n xs ys, Forall2 BP xs ys -> P (Ast.tEvar n xs) (Ast.tEvar n ys))
  (h_cast : forall c k t c' t', BP c c' -> BP t t' -> P (Ast.tCast c k t) (Ast.tCast c' k t'))
  (h_prod : forall na A B A' B', BP A A' -> BP B B' -> P (Ast.tProd na A B) (Ast.tProd na A' B'))
  (h_lambda : forall na A B A' B', BP A A' -> BP B B' -> P (Ast.tLambda na A B) (Ast.tLambda na A' B'))
  (h_letin : forall na b A t b' A' t', BP b b' -> BP A A' -> BP t t' ->
    P (Ast.tLetIn na b A t) (Ast.tLetIn na b' A' t'))
  (h_construct : forall ind k u u', template_cov_instance ind u u' ->
    P (Ast.tConstruct ind k u) (Ast.tConstruct ind k u'))
  (h_app : forall f f' args args', BP f f' -> template_cov_head f = None -> Forall2 BP args args' ->
    P (Ast.tApp f args) (Ast.tApp f' args'))
  (h_app_cov : forall f f' ind args args', BP f f' -> template_cov_head f = Some ind ->
    template_cov_fields BP (template_cov_npars ind) args args' -> P (Ast.tApp f args) (Ast.tApp f' args'))
  (h_case : forall ci p p' c c' brs brs', template_cov_predicate BP ci.(ci_ind) p p' -> BP c c' ->
    Forall2 (fun b b' => b.(Ast.bcontext) = b'.(Ast.bcontext) /\ BP b.(Ast.bbody) b'.(Ast.bbody)) brs brs' ->
    P (Ast.tCase ci p c brs) (Ast.tCase ci p' c' brs'))
  (h_proj : forall pr c c', BP c c' -> P (Ast.tProj pr c) (Ast.tProj pr c'))
  (h_fix : forall ds es k, Forall2 (fun d e => d.(dname) = e.(dname) /\ d.(rarg) = e.(rarg) /\
      BP d.(dtype) e.(dtype) /\ BP d.(dbody) e.(dbody)) ds es -> P (Ast.tFix ds k) (Ast.tFix es k))
  (h_cofix : forall ds es k, Forall2 (fun d e => d.(dname) = e.(dname) /\ d.(rarg) = e.(rarg) /\
      BP d.(dtype) e.(dtype) /\ BP d.(dbody) e.(dbody)) ds es -> P (Ast.tCoFix ds k) (Ast.tCoFix es k))
  (h_array : forall u xs ys d d' A A', Forall2 BP xs ys -> BP d d' -> BP A A' ->
    P (Ast.tArray u xs d A) (Ast.tArray u ys d' A'))
  (h_atom : forall t, template_cov_atom t = true -> P t t).

Lemma template_cov_below_nested_ind : forall w v, template_cov_below w v -> P w v.
Proof.
  fix IH 3. intros w v rel.
  assert (both : forall x y, template_cov_below x y -> BP x y) by (intros x y r; split; [exact r|exact (IH _ _ r)]).
  destruct rel.
  - apply h_evar. induction H; constructor; [split; [exact H|exact (IH _ _ H)]|exact IHForall2].
  - apply h_cast; split; [assumption|apply IH; assumption|assumption|apply IH; assumption].
  - apply h_prod; split; [assumption|apply IH; assumption|assumption|apply IH; assumption].
  - apply h_lambda; split; [assumption|apply IH; assumption|assumption|apply IH; assumption].
  - apply h_letin; split; [assumption|apply IH; assumption|assumption|apply IH; assumption|assumption|apply IH; assumption].
  - now apply h_construct.
  - apply h_app; [split; [assumption|apply IH; assumption]|assumption|].
    induction H0; constructor; [split; [exact H0|exact (IH _ _ H0)]|exact IHForall2].
  - eapply h_app_cov; [split; [assumption|apply IH; assumption]|eassumption|].
    lazymatch goal with fl : template_cov_fields _ _ _ _ |- _ => induction fl end.
    + constructor.
    + constructor. assumption.
    + constructor; [split; [assumption|apply IH; assumption]|assumption].
  - apply h_case; [|split; [assumption|apply IH; assumption]|].
    + lazymatch goal with pr : template_cov_predicate _ _ _ _ |- _ => destruct pr as [p p' block leq len inv ctx ret|p p' block inst params inv ctx ret] end.
      * eapply template_cov_predicate_block; try eassumption.
        split; [exact ret|exact (IH _ _ ret)].
      * eapply template_cov_predicate_plain; try eassumption.
        -- clear inv. induction params; constructor; [split; [exact H|exact (IH _ _ H)]|exact IHparams].
        -- destruct inv; constructor. induction H; constructor; [split; [exact H|exact (IH _ _ H)]|exact IHForall2].
        -- split; [exact ret|exact (IH _ _ ret)].
    + induction H0; constructor; [|exact IHForall2].
      destruct H0 as [ctx body]. split; [exact ctx|split; [exact body|exact (IH _ _ body)]].
  - apply h_proj. split; [assumption|apply IH; assumption].
  - apply h_fix. induction H; constructor; [|exact IHForall2].
    destruct H as (n & r & ty & bo). repeat split; try assumption; apply IH; assumption.
  - apply h_cofix. induction H; constructor; [|exact IHForall2].
    destruct H as (n & r & ty & bo). repeat split; try assumption; apply IH; assumption.
  - apply h_array; [|split; [assumption|apply IH; assumption]|split; [assumption|apply IH; assumption]].
    induction H; constructor; [split; [exact H|exact (IH _ _ H)]|exact IHForall2].
  - now apply h_atom.
Qed.
End CovInduction.

Lemma template_cov_fields_of_all2 (R : Ast.term -> Ast.term -> Prop) n xs ys :
  Forall2 R xs ys -> template_cov_fields R n xs ys.
Proof.
  induction 1 in n |- *; [constructor|].
  destruct n; constructor; auto.
Qed.

Lemma template_cov_fields_app (R : Ast.term -> Ast.term -> Prop) n xs ys as_ bs :
  template_cov_fields R n xs ys -> Forall2 R as_ bs ->
  template_cov_fields R n (xs ++ as_) (ys ++ bs).
Proof.
  induction 1; cbn; intro rest; try (constructor; auto).
  now apply template_cov_fields_of_all2.
Qed.

Lemma template_cov_fields_map (R S : Ast.term -> Ast.term -> Prop) (f g : Ast.term -> Ast.term) n xs ys :
  (forall x y, R x y -> S (f x) (g y)) ->
  template_cov_fields R n xs ys -> template_cov_fields S n (List.map f xs) (List.map g ys).
Proof. intros h. induction 1; cbn; constructor; auto. Qed.

Lemma template_cov_fields_length (R : Ast.term -> Ast.term -> Prop) n xs ys :
  template_cov_fields R n xs ys -> #|xs| = #|ys|.
Proof. induction 1; cbn; congruence. Qed.

Lemma template_forall2_map_impl {A B} (R : A -> A -> Prop) (S : B -> B -> Prop) (f g : A -> B) xs ys :
  (forall x y, R x y -> S (f x) (g y)) -> Forall2 R xs ys -> Forall2 S (List.map f xs) (List.map g ys).
Proof. intros h. induction 1; cbn; constructor; auto. Qed.

Lemma template_cov_head_lift n k f : template_cov_head (Ast.lift n k f) = template_cov_head f.
Proof. destruct f; reflexivity. Qed.

Lemma template_cov_inverted_map (R S : Ast.term -> Ast.term -> Prop) (f g : Ast.term -> Ast.term) x y :
  (forall a b, R a b -> S (f a) (g b)) -> template_cov_inverted R x y ->
  template_cov_inverted S (option_map (List.map f) x) (option_map (List.map g) y).
Proof.
  intros h inv. destruct inv; cbn; constructor.
  eapply template_forall2_map_impl; [exact h|assumption].
Qed.

(** Lifting is monotone. *)
Lemma template_cov_below_lift : forall w v, template_cov_below w v ->
  forall n k, template_cov_below (Ast.lift n k w) (Ast.lift n k v).
Proof.
  apply (template_cov_below_nested_ind (fun w v => forall n k, template_cov_below (Ast.lift n k w) (Ast.lift n k v))); intros; cbn.
  - constructor. eapply template_forall2_map_impl; [|eassumption]. intros x y [_ h]. apply h.
  - constructor; [apply (proj2 H)|apply (proj2 H0)].
  - constructor; [apply (proj2 H)|apply (proj2 H0)].
  - constructor; [apply (proj2 H)|apply (proj2 H0)].
  - constructor; [apply (proj2 H)|apply (proj2 H0)|apply (proj2 H1)].
  - constructor. assumption.
  - apply template_cov_below_app; [apply (proj2 H)|now rewrite template_cov_head_lift|].
    eapply template_forall2_map_impl; [|eassumption]. intros x y [_ h]. apply h.
  - eapply template_cov_below_app_cov; [apply (proj2 H)|now rewrite template_cov_head_lift|].
    eapply template_cov_fields_map; [|eassumption]. intros x y [_ h]. apply h.
  - constructor.
    + destruct H as [p p' block leq len inv ctx ret|p p' block inst params inv ctx ret].
      * apply template_cov_predicate_block; cbn; try assumption.
        -- now rewrite !map_length.
        -- eapply template_cov_inverted_map; [|exact inv]. now intros.
        -- rewrite ctx. apply (proj2 ret).
      * apply template_cov_predicate_plain; cbn; try assumption.
        -- eapply template_forall2_map_impl; [|eassumption]. intros x y [_ h]. apply h.
        -- eapply template_cov_inverted_map; [|exact inv]. intros x y [_ h]. apply h.
        -- rewrite ctx. apply (proj2 ret).
    + apply (proj2 H0).
    + eapply template_forall2_map_impl; [|eassumption]. intros b b' [ctx [_ h]].
      cbn. split; [exact ctx|]. rewrite ctx. apply h.
  - constructor. apply (proj2 H).
  - rewrite (Forall2_length H). constructor.
    eapply template_forall2_map_impl; [|eassumption]. intros d e (nm & ra & [_ ty] & [_ bo]).
    cbn. repeat split; auto.
  - rewrite (Forall2_length H). constructor.
    eapply template_forall2_map_impl; [|eassumption]. intros d e (nm & ra & [_ ty] & [_ bo]).
    cbn. repeat split; auto.
  - constructor; [|apply (proj2 H0)|apply (proj2 H1)].
    eapply template_forall2_map_impl; [|eassumption]. intros x y [_ h]. apply h.
  - destruct t; cbn in H |- *; try discriminate; apply template_cov_below_atom; reflexivity.
Qed.

Lemma template_cov_head_app f : template_cov_head (Ast.tApp f []) = None.
Proof. reflexivity. Qed.

Lemma template_cov_below_app_inv g xs v :
  template_cov_below (Ast.tApp g xs) v ->
  exists g' ys, v = Ast.tApp g' ys /\ template_cov_below g g' /\
    ((template_cov_head g = None /\ Forall2 template_cov_below xs ys) \/
     (exists ind, template_cov_head g = Some ind /\
       template_cov_fields template_cov_below (template_cov_npars ind) xs ys)).
Proof.
  intros rel. inversion rel; subst.
  - exists f', args'. split; [reflexivity|split; [assumption|left; split; assumption]].
  - exists f', args'. split; [reflexivity|split; [assumption|right; exists ind; split; assumption]].
  - discriminate.
Qed.

(** Building an application is monotone. *)
Lemma template_cov_below_mkApps f f' xs ys :
  template_cov_below f f' ->
  match template_cov_head f with
  | Some ind => template_cov_fields template_cov_below (template_cov_npars ind) xs ys
  | None => Forall2 template_cov_below xs ys
  end ->
  template_cov_below (Ast.mkApps f xs) (Ast.mkApps f' ys).
Proof.
  intros rel args.
  assert (empty : xs = [] <-> ys = []).
  { destruct (template_cov_head f); [apply template_cov_fields_length in args|apply Forall2_length in args];
      destruct xs, ys; cbn in args; split; congruence. }
  destruct xs as [|x xs].
  { rewrite (proj1 empty eq_refl). exact rel. }
  destruct ys as [|y ys]; [discriminate (proj2 empty eq_refl)|].
  cbn [Ast.mkApps].
  destruct f; try solve [inversion rel; subst; cbn in *;
    first [ apply template_cov_below_app; [assumption|reflexivity|assumption]
          | discriminate ]].
  - (* application *)
    destruct (template_cov_below_app_inv _ _ _ rel) as (g' & zs & -> & hrel & [[none all]|(ind & some & fl)]).
    + apply template_cov_below_app; [assumption|assumption|]. apply Forall2_app; [assumption|].
      exact args.
    + eapply template_cov_below_app_cov; [assumption|eassumption|]. apply template_cov_fields_app; [assumption|].
      exact args.
  - (* constructor *)
    inversion rel; subst; try discriminate.
    destruct (template_cov_head (Ast.tConstruct ind idx u)) as [ind'|] eqn:head.
    + eapply template_cov_below_app_cov; [assumption|eassumption|assumption].
    + apply template_cov_below_app; [assumption|assumption|assumption].
Qed.

Lemma template_forall2_nth_error {A} {R : A -> A -> Prop} {xs ys} (rel : Forall2 R xs ys) i :
  (nth_error xs i = None /\ nth_error ys i = None) \/
  exists a b, nth_error xs i = Some a /\ nth_error ys i = Some b /\ R a b.
Proof.
  induction rel in i |- *; destruct i; cbn; auto.
  right. now exists x, y.
Qed.

(** Substitution is monotone. *)
Lemma template_cov_below_subst : forall w v, template_cov_below w v ->
  forall s s' k, Forall2 template_cov_below s s' ->
  template_cov_below (Ast.subst s k w) (Ast.subst s' k v).
Proof.
  apply (template_cov_below_nested_ind (fun w v => forall s s' k, Forall2 template_cov_below s s' ->
    template_cov_below (Ast.subst s k w) (Ast.subst s' k v))); intros; cbn.
  - constructor. eapply template_forall2_map_impl; [|eassumption]. intros x y [_ h]. now apply h.
  - constructor; [apply (proj2 H)|apply (proj2 H0)]; assumption.
  - constructor; [apply (proj2 H)|apply (proj2 H0)]; assumption.
  - constructor; [apply (proj2 H)|apply (proj2 H0)]; assumption.
  - constructor; [apply (proj2 H)|apply (proj2 H0)|apply (proj2 H1)]; assumption.
  - constructor. assumption.
  - (* application: substitution may flatten the head *)
    assert (all : Forall2 template_cov_below (List.map (Ast.subst s k) args) (List.map (Ast.subst s' k) args')).
    { eapply template_forall2_map_impl; [|eassumption]. intros x y [_ h]. now apply h. }
    pose proof (proj2 H s s' k H2) as hf.
    apply template_cov_below_mkApps; [exact hf|].
    destruct (template_cov_head (Ast.subst s k f)); [now apply template_cov_fields_of_all2|exact all].
  - destruct f; cbn in H0; try discriminate.
    destruct (template_cov_block ind0) eqn:block; [|discriminate]. injection H0 as <-.
    apply template_cov_below_mkApps; [apply (proj2 H); assumption|].
    cbn [template_cov_head Ast.subst]. rewrite block.
    eapply template_cov_fields_map; [|eassumption]. intros x y [_ h]. now apply h.
  - constructor.
    + destruct H as [p p' block leq len inv ctx ret|p p' block inst params inv ctx ret].
      * apply template_cov_predicate_block; cbn; try assumption.
        -- now rewrite !map_length.
        -- eapply template_cov_inverted_map; [|exact inv]. now intros.
        -- rewrite ctx. now apply (proj2 ret).
      * apply template_cov_predicate_plain; cbn; try assumption.
        -- eapply template_forall2_map_impl; [|eassumption]. intros x y [_ h]. now apply h.
        -- eapply template_cov_inverted_map; [|exact inv]. intros x y [_ h]. now apply h.
        -- rewrite ctx. now apply (proj2 ret).
    + now apply (proj2 H0).
    + eapply template_forall2_map_impl; [|eassumption]. intros b b' [ctx [_ h]].
      cbn. split; [exact ctx|]. rewrite ctx. now apply h.
  - constructor. now apply (proj2 H).
  - rewrite (Forall2_length H). constructor.
    eapply template_forall2_map_impl; [|eassumption]. intros d e (nm & ra & [_ ty] & [_ bo]).
    cbn. repeat split; auto.
  - rewrite (Forall2_length H). constructor.
    eapply template_forall2_map_impl; [|eassumption]. intros d e (nm & ra & [_ ty] & [_ bo]).
    cbn. repeat split; auto.
  - constructor; [|now apply (proj2 H0)|now apply (proj2 H1)].
    eapply template_forall2_map_impl; [|eassumption]. intros x y [_ h]. now apply h.
  - destruct t; cbn in H |- *; try discriminate; try (apply template_cov_below_atom; reflexivity).
    destruct (Nat.leb k n); [|apply template_cov_below_atom; reflexivity].
    clear H. rewrite (Forall2_length H0).
    destruct (template_forall2_nth_error H0 (n - k)) as [[-> ->]|(a & b & -> & -> & r)].
    + apply template_cov_below_atom; reflexivity.
    + now apply template_cov_below_lift.
Qed.

(** Reflexivity, given the reflexivity of the masked test. *)
Section Refl.
Context (masked_refl : forall ind u, template_masked_leq universes ind u u = Some true).

Lemma template_cov_instance_refl ind u : template_cov_instance ind u u.
Proof. unfold template_cov_instance. now destruct template_cov_block. Qed.

Lemma template_cov_below_refl : forall t, template_cov_below t t.
Proof.
  fix IH 1. intros t. destruct t.
  all: try (apply template_cov_below_atom; reflexivity).
  all: try (constructor; apply IH).
  - constructor. induction args as [|a args IHa]; constructor; [apply IH|exact IHa].
  - assert (all : Forall2 template_cov_below args args).
    { induction args as [|a args IHa]; constructor; [apply IH|exact IHa]. }
    destruct (template_cov_head t) eqn:head.
    + eapply template_cov_below_app_cov; [apply IH|exact head|now apply template_cov_fields_of_all2].
    + apply template_cov_below_app; [apply IH|exact head|exact all].
  - constructor. apply template_cov_instance_refl.
  - constructor; [|apply IH|].
    + destruct (template_cov_case_block (ci_ind ci)) eqn:block.
      * apply template_cov_predicate_block; [exact block|apply masked_refl|reflexivity| |reflexivity|apply IH].
        destruct (Ast.pinvert type_info); constructor. induction l; constructor; auto.
      * apply template_cov_predicate_plain; [exact block|reflexivity| | |reflexivity|apply IH].
        { induction (Ast.pparams type_info) as [|a l IHa]; constructor; [apply IH|exact IHa]. }
        destruct (Ast.pinvert type_info) as [l|]; constructor.
        induction l as [|a l IHa]; constructor; [apply IH|exact IHa].
    + induction branches as [|b l IHb]; constructor; [split; [reflexivity|apply IH]|exact IHb].
  - constructor. induction mfix as [|d l IHd]; constructor; [repeat split; apply IH|exact IHd].
  - constructor. induction mfix as [|d l IHd]; constructor; [repeat split; apply IH|exact IHd].
  - constructor; [|apply IH|apply IH]. induction arr as [|a l IHa]; constructor; [apply IH|exact IHa].
Qed.

(** Contexts related on their let-bodies (types are not read by the
    evaluation of a context against arguments). *)
Definition template_ctx_rel (R : Ast.term -> Ast.term -> Prop) (G D : Ast.Env.context) : Prop :=
 Forall2 (fun d e => match d.(decl_body), e.(decl_body) with
   | Some b, Some b' => R b b' | None, None => True | _, _ => False end) G D.

Lemma template_ctx_rel_outer (R V : Ast.term -> Ast.term -> Prop)
 (subst_ok : forall b b' s s', R b b' -> Forall2 V s s' -> V (Ast.subst0 s b) (Ast.subst0 s' b')) :
 forall ctx ctx', template_ctx_rel R ctx ctx' ->
 forall vals vals' args args' r' rest', Forall2 V vals vals' -> Forall2 V args args' ->
 template_context_values_outer ctx' vals' args' = Some (r', rest') ->
 exists r rest, template_context_values_outer ctx vals args = Some (r, rest) /\
   Forall2 V r r' /\ Forall2 V rest rest'.
Proof.
 intros ctx ctx' rel. induction rel as [|d e ctx ctx' here rel IH];
   intros vals vals' args args' r' rest' hv ha run; cbn in run |- *.
 - injection run as <- <-. exists vals, args. now split.
 - destruct (decl_body d) as [b|], (decl_body e) as [b'|]; try contradiction.
   + eapply IH; [constructor; [now apply subst_ok|exact hv]|exact ha|exact run].
   + destruct ha as [|a a' args args' ha hrest]; [discriminate|].
     eapply IH; [constructor; [exact ha|exact hv]|exact hrest|exact run].
Qed.

Lemma template_ctx_rel_values (R V : Ast.term -> Ast.term -> Prop)
 (subst_ok : forall b b' s s', R b b' -> Forall2 V s s' -> V (Ast.subst0 s b) (Ast.subst0 s' b'))
 ctx ctx' args args' vs' :
 template_ctx_rel R ctx ctx' -> Forall2 V args args' -> template_context_values ctx' args' = Some vs' ->
 exists vs, template_context_values ctx args = Some vs /\ Forall2 V vs vs'.
Proof.
 intros rel ha run. unfold template_context_values in run |- *.
 destruct (template_context_values_outer (List.rev ctx') [] args') as [[r' rest']|] eqn:outer; [|discriminate].
 cbn in run. destruct rest'; [|discriminate]. injection run as <-.
 destruct (template_ctx_rel_outer R V subst_ok _ _ (Forall2_rev _ _ _ _ _ rel) [] [] args args' r' []
   (Forall2_nil _) ha outer) as (r & rest & run' & hr & hrest).
 inversion hrest; subst. rewrite run'. cbn. now exists r.
Qed.

Lemma template_ctx_rel_subst (R R' : Ast.term -> Ast.term -> Prop) s s'
 (h : forall b b' k, R b b' -> R' (Ast.subst s k b) (Ast.subst s' k b')) k :
 forall ctx ctx', template_ctx_rel R ctx ctx' ->
 template_ctx_rel R' (template_subst_context s k ctx) (template_subst_context s' k ctx').
Proof.
 intros ctx ctx' rel. induction rel as [|d e ctx ctx' here rel IH]; cbn; constructor; [|exact IH].
 rewrite (Forall2_length rel). cbn.
 destruct (decl_body d) as [b|], (decl_body e) as [b'|]; cbn; try contradiction; auto.
Qed.

Lemma template_ctx_rel_map (R R' : Ast.term -> Ast.term -> Prop) f g
 (h : forall b b', R b b' -> R' (f b) (g b')) :
 forall ctx ctx', template_ctx_rel R ctx ctx' ->
 template_ctx_rel R' (map_context f ctx) (map_context g ctx').
Proof.
 intros ctx ctx' rel. induction rel as [|d e ctx ctx' here rel IH]; cbn; constructor; [|exact IH].
 cbn. destruct (decl_body d) as [b|], (decl_body e) as [b'|]; cbn; try contradiction; auto.
Qed.

Lemma template_ctx_rel_refl (R : Ast.term -> Ast.term -> Prop) (h : forall b, R b b) ctx :
 template_ctx_rel R ctx ctx.
Proof. induction ctx as [|d ctx IH]; constructor; [|exact IH]. destruct (decl_body d); auto. Qed.

Lemma template_ctx_rel_names (R : Ast.term -> Ast.term -> Prop) :
 forall ctx ctx', template_ctx_rel R ctx ctx' ->
 forall names c', template_context_names names ctx' = Some c' ->
 exists c, template_context_names names ctx = Some c /\ template_ctx_rel R c c'.
Proof.
 intros ctx ctx' rel. induction rel as [|d e ctx ctx' here rel IH]; intros [|n names] c' run; cbn in run |- *;
   try discriminate.
 - injection run as <-. exists []. split; [reflexivity|constructor].
 - destruct (template_context_names names ctx') as [c0'|] eqn:found; [|discriminate].
   cbn in run. injection run as <-.
   destruct (IH names c0' found) as (c & -> & hc). eexists. split; [reflexivity|].
   constructor; [exact here|exact hc].
Qed.

Lemma template_forall2_true_of_length {A} (xs ys : list A) :
 #|xs| = #|ys| -> Forall2 (fun _ _ => True) xs ys.
Proof. induction xs in ys |- *; destruct ys; cbn; intros e; try discriminate; constructor; auto. Qed.

Lemma template_ctx_rel_none (R : Ast.term -> Ast.term -> Prop) ctx ctx' :
 template_ctx_rel (fun _ _ => True) ctx ctx' -> Forall (fun d => decl_body d = None) ctx' ->
 template_ctx_rel R ctx ctx'.
Proof.
 intros rel. induction rel as [|d e ctx ctx' here rel IH]; intros none; constructor.
 - inversion none; subst. destruct (decl_body d), (decl_body e); try contradiction; try discriminate; exact I.
 - apply IH. now inversion none.
Qed.

Lemma template_cov_below_subst0 b b' s s' :
 template_cov_below b b' -> Forall2 template_cov_below s s' ->
 template_cov_below (Ast.subst0 s b) (Ast.subst0 s' b').
Proof. intros; now apply template_cov_below_subst. Qed.

(** The fields of a constructor, with the parameters of [w] below those of [v]. *)
Lemma template_fields_context_plain ind u md cd ps ps' names c' :
 Forall2 template_cov_below ps ps' ->
 template_fields_context ind u md cd ps' names = Some c' ->
 exists c, template_fields_context ind u md cd ps names = Some c /\ template_ctx_rel template_cov_below c c'.
Proof.
 intros rel run. unfold template_fields_context, template_parameter_values in run |- *.
 destruct (template_context_values _ ps') as [vs'|] eqn:pv; [|discriminate]. cbn in run.
 destruct (template_ctx_rel_values template_cov_below template_cov_below template_cov_below_subst0 _ _ _ _ _
   (template_ctx_rel_refl _ template_cov_below_refl _) rel pv) as (vs & -> & hv).
 cbn. eapply template_ctx_rel_names; [|exact run].
 apply template_ctx_rel_subst with (R := template_cov_below).
 - intros b b' k rb. now apply template_cov_below_subst.
 - apply template_ctx_rel_refl, template_cov_below_refl.
Qed.

(** At a block without let-bound fields, only the number of parameters matters. *)
Lemma template_fields_context_assumptions ind u u' md cd ps ps' names c' :
 #|ps| = #|ps'| -> Forall (fun d => decl_body d = None) c' ->
 template_fields_context ind u' md cd ps' names = Some c' ->
 exists c, template_fields_context ind u md cd ps names = Some c /\ template_ctx_rel template_cov_below c c'.
Proof.
 intros len none run. unfold template_fields_context, template_parameter_values in run |- *.
 destruct (template_context_values _ ps') as [vs'|] eqn:pv; [|discriminate]. cbn in run.
 assert (shape : forall (G : Ast.Env.context),
   template_ctx_rel (fun _ _ => True) (map_context (subst_instance u) G) (map_context (subst_instance u') G)).
 { intro G. apply (template_ctx_rel_map (fun _ _ => True)); [intros; exact I|].
   apply template_ctx_rel_refl. intros; exact I. }
 destruct (template_ctx_rel_values (fun _ _ => True) (fun _ _ => True) (fun _ _ _ _ _ _ => I) _ _ _ _ _
   (shape _) (template_forall2_true_of_length _ _ len) pv) as (vs & -> & hv).
 cbn. destruct (template_ctx_rel_names (fun _ _ => True) _ _
   (template_ctx_rel_subst (fun _ _ => True) (fun _ _ => True) vs vs' (fun _ _ _ _ => I) 0 _ _
     (template_ctx_rel_subst (fun _ _ => True) (fun _ _ => True) (template_inductive_subst ind u md)
       (template_inductive_subst ind u' md) (fun _ _ _ _ => I) _ _ _
       (shape _))) _ _ run) as (c & found & hc).
 exists c. split; [exact found|]. now apply template_ctx_rel_none.
Qed.

(** Contexts related on names, types and let-bodies (note 201.41): the
    guard of a match on an irrelevant covariant block runs in the fields
    context computed from the input's own predicate. *)
Definition template_ctx_full (G D : Ast.Env.context) : Prop :=
 Forall2 (fun d e => d.(decl_name) = e.(decl_name) /\ template_cov_below d.(decl_type) e.(decl_type) /\
   match d.(decl_body), e.(decl_body) with
   | Some b, Some b' => template_cov_below b b' | None, None => True | _, _ => False end) G D.

Lemma template_ctx_full_rel G D : template_ctx_full G D -> template_ctx_rel template_cov_below G D.
Proof. intros rel. induction rel as [|d e G D [_ [_ h]] _ IH]; constructor; assumption. Qed.

Lemma template_ctx_full_refl G : template_ctx_full G G.
Proof.
 induction G as [|d G IH]; constructor; [|exact IH].
 split; [reflexivity|]. split; [apply template_cov_below_refl|].
 destruct (decl_body d); [apply template_cov_below_refl|exact I].
Qed.

Lemma template_ctx_full_app G D G' D' : template_ctx_full G D -> template_ctx_full G' D' ->
 template_ctx_full (G ++ G') (D ++ D').
Proof. intros; now apply Forall2_app. Qed.

Lemma template_ctx_full_subst s s' k : Forall2 template_cov_below s s' ->
 forall G D, template_ctx_full G D ->
 template_ctx_full (template_subst_context s k G) (template_subst_context s' k D).
Proof.
 intros hs G D rel. induction rel as [|d e G D [hn [ht hb]] rel IH]; cbn; constructor; [|exact IH].
 rewrite (Forall2_length rel). cbn. split; [exact hn|]. split; [eapply template_cov_below_subst; eassumption|].
 destruct (decl_body d) as [b|], (decl_body e) as [b'|]; cbn; try contradiction; auto.
 eapply template_cov_below_subst; eassumption.
Qed.

Lemma template_ctx_full_names G D : template_ctx_full G D ->
 forall names c', template_context_names names D = Some c' ->
 exists c, template_context_names names G = Some c /\ template_ctx_full c c'.
Proof.
 intros rel. induction rel as [|d e G D here rel IH]; intros [|n names] c' run; cbn in run |- *; try discriminate.
 - injection run as <-. exists []. split; [reflexivity|constructor].
 - destruct (template_context_names names D) as [c0'|] eqn:found; [|discriminate].
   cbn in run. injection run as <-.
   destruct (IH names c0' found) as (c & -> & hc). eexists. split; [reflexivity|].
   constructor; [|exact hc]. destruct here as [_ [ht hb]]. cbn. split; [reflexivity|]. split; [exact ht|exact hb].
Qed.

Lemma template_ctx_full_arguments G D : template_ctx_full G D ->
 forall k, template_context_arguments G k = template_context_arguments D k.
Proof.
 intros rel. induction rel as [|d e G D [_ [_ hb]] rel IH]; intros k; cbn; [reflexivity|].
 destruct (decl_body d), (decl_body e); try contradiction; rewrite IH; reflexivity.
Qed.

Lemma template_cov_below_lift_all n k xs ys : Forall2 template_cov_below xs ys ->
 Forall2 template_cov_below (map (Ast.lift n k) xs) (map (Ast.lift n k) ys).
Proof. induction 1; constructor; [now apply template_cov_below_lift|assumption]. Qed.

Lemma template_cov_below_refl_all xs : Forall2 template_cov_below xs xs.
Proof. induction xs; constructor; [apply template_cov_below_refl|assumption]. Qed.

Lemma template_cov_below_spine_all f f' xs ys : template_cov_below f f' -> Forall2 template_cov_below xs ys ->
 template_cov_below (Ast.mkApps f xs) (Ast.mkApps f' ys).
Proof.
 intros hf hx. apply template_cov_below_mkApps; [exact hf|].
 destruct (template_cov_head f); [now apply template_cov_fields_of_all2|exact hx].
Qed.

Lemma template_cov_below_map_same {A} (f g : A -> Ast.term) l :
 (forall x, template_cov_below (f x) (g x)) -> Forall2 template_cov_below (map f l) (map g l).
Proof. intros h. induction l; constructor; auto. Qed.

Lemma template_parameter_values_below md u ps ps' vs' :
 Forall2 template_cov_below ps ps' -> template_parameter_values md u ps' = Some vs' ->
 exists vs, template_parameter_values md u ps = Some vs /\ Forall2 template_cov_below vs vs'.
Proof.
 intros rel run. unfold template_parameter_values in run |- *.
 exact (template_ctx_rel_values template_cov_below template_cov_below template_cov_below_subst0 _ _ _ _ _
   (template_ctx_rel_refl _ template_cov_below_refl _) rel run).
Qed.

Lemma template_fields_context_full ind u md cd ps ps' names c' :
 Forall2 template_cov_below ps ps' ->
 template_fields_context ind u md cd ps' names = Some c' ->
 exists c, template_fields_context ind u md cd ps names = Some c /\ template_ctx_full c c'.
Proof.
 intros rel run. unfold template_fields_context in run |- *.
 destruct (template_parameter_values md u ps') as [vs'|] eqn:pv; [|discriminate]. cbn in run.
 destruct (template_parameter_values_below _ _ _ _ _ rel pv) as (vs & -> & hv).
 cbn. eapply template_ctx_full_names; [|exact run].
 apply template_ctx_full_subst; [exact hv|]. apply template_ctx_full_refl.
Qed.

Lemma template_indices_context_full u md id ps ps' c' :
 Forall2 template_cov_below ps ps' ->
 template_indices_context u md id ps' = Some c' ->
 exists c, template_indices_context u md id ps = Some c /\ template_ctx_full c c'.
Proof.
 intros rel run. unfold template_indices_context in run |- *.
 destruct (template_parameter_values md u ps') as [vs'|] eqn:pv; [|discriminate]. cbn in run.
 destruct (template_parameter_values_below _ _ _ _ _ rel pv) as (vs & -> & hv).
 cbn. injection run as <-. eexists. split; [reflexivity|].
 apply template_ctx_full_subst; [exact hv|]. apply template_ctx_full_refl.
Qed.

Lemma template_predicate_context_full ci md id p p' c' :
 p.(Ast.puinst) = p'.(Ast.puinst) -> Forall2 template_cov_below p.(Ast.pparams) p'.(Ast.pparams) ->
 p.(Ast.pcontext) = p'.(Ast.pcontext) ->
 template_predicate_context ci md id p' = Some c' ->
 exists c, template_predicate_context ci md id p = Some c /\ template_ctx_full c c'.
Proof.
 intros eu ep ec run. unfold template_predicate_context in run |- *. rewrite eu ec.
 destruct (template_indices_context _ md id p'.(Ast.pparams)) as [ix'|] eqn:found'; [|discriminate]. cbn in run.
 destruct (template_indices_context_full _ _ _ _ _ _ ep found') as (ix & -> & hix). cbn.
 destruct (Ast.pcontext p') as [|selfName names]; [discriminate|].
 destruct (template_context_names names ix') as [nx'|] eqn:nf'; [|discriminate]. cbn in run. injection run as <-.
 destruct (template_ctx_full_names _ _ hix names nx' nf') as (nx & -> & hnx). cbn.
 eexists. split; [reflexivity|]. constructor; [|exact hnx].
 cbn. split; [reflexivity|]. split; [|exact I].
 rewrite (Forall2_length hnx) (template_ctx_full_arguments _ _ hnx 0).
 apply template_cov_below_spine_all; [apply template_cov_below_refl|].
 apply Forall2_app; [now apply template_cov_below_lift_all|apply template_cov_below_refl_all].
Qed.

Lemma template_abstract_full G D : template_ctx_full G D -> forall t t', template_cov_below t t' ->
 template_cov_below (template_abstract G t) (template_abstract D t').
Proof.
 intros rel. induction rel as [|d e G D [hn [ht hb]] rel IH]; intros t t' h; cbn; [exact h|].
 apply IH. rewrite hn. destruct (decl_body d) as [b|], (decl_body e) as [b'|]; try contradiction.
 - apply template_cov_below_letin; assumption.
 - apply template_cov_below_lambda; assumption.
Qed.

Lemma template_motive_full ci md id p p' m' :
 p.(Ast.puinst) = p'.(Ast.puinst) -> Forall2 template_cov_below p.(Ast.pparams) p'.(Ast.pparams) ->
 p.(Ast.pcontext) = p'.(Ast.pcontext) -> template_cov_below p.(Ast.preturn) p'.(Ast.preturn) ->
 template_motive ci md id p' = Some m' ->
 exists m, template_motive ci md id p = Some m /\ template_cov_below m m'.
Proof.
 intros eu ep ec er run. unfold template_motive in run |- *.
 destruct (template_predicate_context ci md id p') as [x'|] eqn:found'; [|discriminate]. cbn in run. injection run as <-.
 destruct (template_predicate_context_full _ _ _ _ _ _ eu ep ec found') as (x & -> & hx). cbn.
 eexists. split; [reflexivity|]. now apply template_abstract_full.
Qed.

Lemma template_motive_application_full ci md id p p' ix ix' c c' r' :
 p.(Ast.puinst) = p'.(Ast.puinst) -> Forall2 template_cov_below p.(Ast.pparams) p'.(Ast.pparams) ->
 p.(Ast.pcontext) = p'.(Ast.pcontext) -> template_cov_below p.(Ast.preturn) p'.(Ast.preturn) ->
 Forall2 template_cov_below ix ix' -> template_cov_below c c' ->
 template_motive_application ci md id p' ix' c' = Some r' ->
 exists r, template_motive_application ci md id p ix c = Some r /\ template_cov_below r r'.
Proof.
 intros eu ep ec er hix hc run. unfold template_motive_application in run |- *.
 destruct (template_motive ci md id p') as [m'|] eqn:f'; [|discriminate]. cbn in run. injection run as <-.
 destruct (template_motive_full _ _ _ _ _ _ eu ep ec er f') as (m & -> & hm). cbn.
 eexists. split; [reflexivity|].
 apply template_cov_below_spine_all; [exact hm|]. apply Forall2_app; [exact hix|constructor; [exact hc|constructor]].
Qed.

Lemma template_branch_application_full ci md id p p' cd k names f' b' :
 p.(Ast.puinst) = p'.(Ast.puinst) -> Forall2 template_cov_below p.(Ast.pparams) p'.(Ast.pparams) ->
 p.(Ast.pcontext) = p'.(Ast.pcontext) -> template_cov_below p.(Ast.preturn) p'.(Ast.preturn) ->
 template_branch_application ci md id p' cd k names = Some (f', b') ->
 exists f b, template_branch_application ci md id p cd k names = Some (f, b) /\
   template_ctx_full f f' /\ template_cov_below b b'.
Proof.
 intros eu ep ec er run. unfold template_branch_application in run |- *.
 destruct (template_fields_context _ p'.(Ast.puinst) md cd p'.(Ast.pparams) names) as [f0'|] eqn:ff'; [|discriminate].
 cbn in run. rewrite eu.
 destruct (template_fields_context_full _ _ _ _ _ _ _ _ ep ff') as (f0 & -> & hf). cbn.
 destruct (template_parameter_values md p'.(Ast.puinst) p'.(Ast.pparams)) as [vs'|] eqn:pv'; [|discriminate]. cbn in run.
 destruct (template_parameter_values_below _ _ _ _ _ ep pv') as (vs & -> & hv). cbn.
 destruct (template_motive ci md id p') as [m'|] eqn:fm'; [|discriminate]. cbn in run. injection run as <- <-.
 destruct (template_motive_full _ _ _ _ _ _ eu ep ec er fm') as (m & -> & hm). cbn.
 do 2 eexists. split; [reflexivity|]. split; [exact hf|].
 rewrite (Forall2_length hf) (template_ctx_full_arguments _ _ hf 0).
 apply template_cov_below_spine_all; [now apply template_cov_below_lift|].
 apply Forall2_app.
 - apply template_cov_below_map_same. intros x. eapply template_cov_below_subst; [apply template_cov_below_refl|exact hv].
 - constructor; [|constructor].
   apply template_cov_below_spine_all; [apply template_cov_below_construct, template_cov_instance_refl|].
   apply Forall2_app; [now apply template_cov_below_lift_all|apply template_cov_below_refl_all].
Qed.

Lemma template_ctx_rel_assumptions (R : Ast.term -> Ast.term -> Prop) G D :
 template_ctx_rel R G D -> template_assumptions G = template_assumptions D.
Proof.
 induction 1 as [|d e G D h _ IH]; cbn; [reflexivity|].
 destruct (decl_body d), (decl_body e); try contradiction; now rewrite IH.
Qed.

Lemma template_extended_subst_below G D : template_ctx_rel template_cov_below G D -> forall n,
 Forall2 template_cov_below (template_extended_subst G n) (template_extended_subst D n).
Proof.
 induction 1 as [|d e G D h rel IH]; intros n; cbn; [constructor|].
 destruct (decl_body d) as [b|], (decl_body e) as [b'|]; try contradiction.
 - constructor; [|apply IH].
   rewrite (template_ctx_rel_assumptions _ _ _ rel) (Forall2_length (IH n)).
   eapply template_cov_below_subst; [apply template_cov_below_lift; exact h|apply IH].
 - constructor; [apply template_cov_below_atom; reflexivity|apply IH].
Qed.

Lemma template_expand_lets_below G D t t' : template_ctx_rel template_cov_below G D -> template_cov_below t t' ->
 template_cov_below (template_expand_lets G t) (template_expand_lets D t').
Proof.
 intros rel h. unfold template_expand_lets.
 rewrite (template_ctx_rel_assumptions _ _ _ rel) (Forall2_length rel).
 eapply template_cov_below_subst; [now apply template_cov_below_lift|apply template_extended_subst_below, rel].
Qed.

Lemma template_make_projections_full ci p p' c c' names count G D :
 p.(Ast.puinst) = p'.(Ast.puinst) -> Forall2 template_cov_below p.(Ast.pparams) p'.(Ast.pparams) ->
 p.(Ast.pcontext) = p'.(Ast.pcontext) -> template_cov_inverted template_cov_below p.(Ast.pinvert) p'.(Ast.pinvert) ->
 template_cov_case_block ci.(ci_ind) = false -> template_cov_below c c' -> template_ctx_full G D ->
 Forall2 template_cov_below (template_make_projections ci p c names count G)
   (template_make_projections ci p' c' names count D).
Proof.
 intros eu ep ec ei cb hc rel. induction rel as [|d e G D [hn [ht hb]] rel IH]; cbn; [constructor|].
 destruct (decl_body d) as [b|], (decl_body e) as [b'|]; try contradiction; [exact IH|].
 constructor; [|exact IH].
 apply template_cov_below_case.
 - apply template_cov_predicate_plain; cbn; try assumption.
   rewrite ec. apply template_cov_below_lift. eapply template_cov_below_subst; [|exact IH].
   apply template_expand_lets_below; [exact (template_ctx_full_rel _ _ rel)|exact ht].
 - exact hc.
 - constructor; [|constructor]. cbn. split; [reflexivity|]. rewrite (Forall2_length rel).
   apply template_cov_below_atom; reflexivity.
Qed.
End Refl.
End Prefixes.

(** The original checker instantiates the same local execution rules. *)
Section Prefixes.
Context (Σ : Ast.Env.global_declarations) (universes : template_universe_comparison).
Let body := TemplatePartial.step Σ universes.
Local Abbreviation exec := (orec_returns body).

End Prefixes.
End TemplateConversionPartialPrefixes.

(** * [TemplateConversionPartialSimulation] *)
From MetaRocq.PCUIC Require PCUICAstUtils PCUICLiftSubst PCUICAnnotatedProjection.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversionFoundations.
Module TemplateConversionPartialSimulation.
Arguments existT {A P}.
(** Certified source reductions supply execution prefixes of the direct
    partial checker. All annotations occur only in these proof statements. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICLiftSubst.
Import PCUICNormalCertificate.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation PartialFixpoint TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionCase TemplateConversionPartial TemplateConversionPartialGraph TemplateConversionPartialReduction TemplateConversionPartialPrefixes TemplateConversionFoundations.TemplateConversionHeadReduction.
Import TemplateConversionVerdicts.TemplateConversionLocalModel.
Import Partial PFix.
Import ssreflect.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Section LocalSimulation.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Context `{model : template_local_model declarations universes}.

Lemma template_partial_simulate_beta Γ na sa sb A B na' sa' sb' A' B' t arg args :
 template_generic_prefix declarations universes (trans_local Γ)
   (trans (mkApps (tApp na sa sb A B (tLambda na' sa' sb' A' B' t) arg) args))
   (trans (mkApps (subst0 [arg] t) args)).
Proof.
 rw !trans_mkApps trans_subst /=.
 apply template_generic_prefix_beta.
Qed.

Lemma template_partial_simulate_zeta Γ na sa value A t B :
 template_generic_prefix declarations universes (trans_local Γ)
   (trans (tLetIn na sa value A t B)) (trans (subst0 [value] t)).
Proof. rw trans_subst /=. apply template_generic_prefix_let. Qed.

Lemma template_partial_simulate_rel Γ i value :
 option_map decl_body (nth_error Γ i) = Some (Some value) ->
 template_generic_prefix declarations universes (trans_local Γ)
   (trans (tRel i)) (trans (lift (S i) 0 value)).
Proof.
 intro found. destruct (nth_error Γ i) as [d|] eqn:selected; [|discriminate].
 cbn in found. injection found as defined.
 intros result execution. rw trans_lift in execution.
 eapply template_generic_whnf_definition with (d := trans_decl d).
 - unfold trans_local. rw nth_error_map selected. reflexivity.
 - unfold trans_decl. cbn. rw defined. reflexivity.
 - exact execution.
Qed.

Lemma template_partial_simulate_ind Γ ind inst args :
 template_local_call
   (request_whnf (trans_local Γ) (trans (tInd ind inst args)))
   (Some (trans (tInd ind inst args))).
Proof. apply template_generic_whnf_atomic_spine. exact I. Qed.

Lemma template_partial_simulate_constructor Γ ind k inst args :
 template_local_call
   (request_whnf (trans_local Γ) (trans (tConstruct ind k inst args)))
   (Some (trans (tConstruct ind k inst args))).
Proof. apply template_generic_whnf_atomic_spine. exact I. Qed.

Lemma template_partial_simulate_cofix Γ ds idx args :
 template_local_call
   (request_whnf (trans_local Γ) (trans (mkApps (tCoFix ds idx) args)))
   (Some (trans (mkApps (tCoFix ds idx) args))).
Proof. rw !trans_mkApps /=. apply template_generic_whnf_atomic_spine. exact I. Qed.
Lemma template_partial_simulate_projection Γ p u pars s args inst arg :
 nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
 template_generic_prefix declarations universes (trans_local Γ)
   (trans (tProj p u pars s (tConstruct p.(proj_ind) 0 inst args))) (trans arg).
Proof.
 intros field result child.
 eapply template_generic_whnf_projection
   with (c' := trans (tConstruct p.(proj_ind) 0 inst args)).
 - apply template_partial_simulate_constructor.
 - apply template_generic_projection_constructor with (c := trans arg).
   + apply ReflectEq.eqb_refl.
   + rw nth_error_map field. reflexivity.
   + exact child.
Qed.

Lemma template_partial_simulate_cofix_projection Γ p u pars s ds idx args rarg value :
 unfold_cofix ds idx = Some (rarg,value) ->
 template_generic_prefix declarations universes (trans_local Γ)
   (trans (tProj p u pars s (mkApps (tCoFix ds idx) args)))
   (trans (tProj p u pars s (mkApps value args))).
Proof.
 intros unfolded result child.
 eapply template_generic_whnf_projection
   with (c' := trans (mkApps (tCoFix ds idx) args)).
 - apply template_partial_simulate_cofix.
 - rw trans_mkApps /=.
   eapply template_generic_projection_cofix with (value := trans value).
   + rw trans_unfold_cofix unfolded. reflexivity.
   + rw /= trans_mkApps in child. exact child.
Qed.

(** Reading a neutral declaration returns its actual type, including the
    lift associated with its de Bruijn index; it needs no normalization. *)
Lemma template_partial_infer_source_rel Γ i d :
 nth_error Γ i = Some d ->
 template_local_call
   (request_infer (trans_local Γ) (trans (tRel i)))
   (Some (trans (lift (S i) 0 d.(decl_type)))).
Proof.
 intro found. apply (template_local_returns_graph (request_infer (trans_local Γ) (trans (tRel i))) eq_refl).
 change (template_local_exec
   (TemplatePartial.p_infer_step declarations universes TemplatePartial.call_whnf TemplatePartial.sort_of
     TemplatePartial.infer (trans_local Γ) (trans (tRel i)))
   (Some (trans (lift (S i) 0 d.(decl_type))))).
 cbn [TemplatePartial.p_infer_step trans].
 rw /trans_local nth_error_map found /= /trans_decl /= trans_lift.
 template_local_constructor.
Qed.
End LocalSimulation.

Section Delta.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations} (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison)
 (quots : template_quot_complete declarations universes).
Context `{model : template_local_model declarations universes}.

Lemma template_partial_simulate_delta Γ kn cb value inst :
 declared_constant Σ kn cb -> cb.(cst_body) = Some value ->
 template_generic_prefix declarations universes (trans_local Γ)
   (trans (tConst kn inst)) (trans (subst_instance inst value)).
Proof.
 intros declared defined result execution. rw trans_subst_instance in execution.
 eapply template_generic_whnf_constant with (cb := trans_constant_body cb).
 - exact (template_declared_constant wfΣ translated kn cb declared).
 - unfold trans_constant_body. cbn. rw defined. reflexivity.
 - exact execution.
Qed.

(** Compose the primitive contractions without allocating a common fuel
    budget. Congruence and singleton steps use their own retained requests. *)
Theorem template_partial_contraction_prefix Γ t u
 (step : template_head_contraction Σ Γ t u) :
 template_generic_prefix declarations universes (trans_local Γ) (trans t) (trans u).
Proof.
 destruct step.
 - apply template_partial_simulate_rel.
   rw e. cbn. now rw e0.
 - exact (template_partial_simulate_delta Γ _ _ _ _ d e).
 - apply template_partial_simulate_zeta.
 - exact (template_partial_simulate_beta declarations universes Γ
     na sa sb A B na' sa' sb' A' B' body a []).
 - eapply template_partial_simulate_cofix_projection. exact e.
 - apply template_partial_simulate_projection. exact e.
Qed.
End Delta.

(** ** Contractions up to the relation of note 201.38

    A Template term below the translation of a contracted redex is itself a
    redex whose contractum is below the translated contractum, and its
    evaluation passes through that contractum. *)
Section CovContraction.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations} (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison)
 (quots : template_quot_complete declarations universes).
Context `{model : template_local_model declarations universes}.
Context (masked_refl : forall ind u, template_masked_leq universes ind u u = Some true).
Local Notation below := (template_cov_below declarations universes).

Definition template_cov_prefix Γ v v' : Prop :=
 forall w, below w v -> exists w', below w' v' /\ template_generic_prefix declarations universes Γ w w'.

Lemma template_cov_prefix_atom Γ v v' :
 template_cov_atom v = true -> template_generic_prefix declarations universes Γ v v' ->
 template_cov_prefix Γ v v'.
Proof.
 intros atom prefix w rel. exists v'. split; [apply template_cov_below_refl, masked_refl|].
 inversion rel; subst; cbn in atom; try discriminate. exact prefix.
Qed.

Lemma template_cov_recursive_subst b (ds es : TemplateConversion.B.mfixpoint TemplateConversion.T.term) :
 Forall2 (fun d e => d.(TemplateBasicAst.dname) = e.(TemplateBasicAst.dname) /\ d.(TemplateBasicAst.rarg) = e.(TemplateBasicAst.rarg) /\
   below d.(TemplateBasicAst.dtype) e.(TemplateBasicAst.dtype) /\ below d.(TemplateBasicAst.dbody) e.(TemplateBasicAst.dbody)) ds es ->
 Forall2 below (template_recursive_subst b ds) (template_recursive_subst b es).
Proof.
 intros rel. unfold template_recursive_subst. rewrite (Forall2_length rel).
 induction #|es| as [|n IH]; constructor; [|exact IH].
 destruct b; [apply template_cov_below_cofix|apply template_cov_below_fix]; exact rel.
Qed.

Lemma template_cov_unfold b (ds es : TemplateConversion.B.mfixpoint TemplateConversion.T.term) idx rarg value :
 Forall2 (fun d e => d.(TemplateBasicAst.dname) = e.(TemplateBasicAst.dname) /\ d.(TemplateBasicAst.rarg) = e.(TemplateBasicAst.rarg) /\
   below d.(TemplateBasicAst.dtype) e.(TemplateBasicAst.dtype) /\ below d.(TemplateBasicAst.dbody) e.(TemplateBasicAst.dbody)) ds es ->
 template_unfold b es idx = Some (rarg, value) ->
 exists value', template_unfold b ds idx = Some (rarg, value') /\ below value' value.
Proof.
 intros rel unfolded. unfold template_unfold in *.
 destruct (template_forall2_nth_error rel idx) as [[none none']|(d & e & found0 & found & _ & same & _ & body)].
 { rewrite none' in unfolded. discriminate. }
 rewrite found0. rewrite found in unfolded. cbn in unfolded. injection unfolded as <- <-.
 eexists. split; [cbn; rewrite same; reflexivity|].
 apply template_cov_below_subst; [exact body|apply template_cov_recursive_subst, rel].
Qed.

Lemma template_cov_prefix_let Γ na b A t :
 template_cov_prefix Γ (Ast.tLetIn na b A t) (Ast.subst0 [b] t).
Proof.
 intros w rel. inversion rel; subst; try (cbn in *; discriminate).
 eexists. split; [|apply template_generic_prefix_let].
 apply template_cov_below_subst; [assumption|constructor; [assumption|constructor]].
Qed.

Lemma template_cov_below_app_inv_r w f' args' :
 below w (Ast.tApp f' args') ->
 exists f args, w = Ast.tApp f args /\ below f f' /\
   ((template_cov_head universes f = None /\ Forall2 below args args') \/
    (exists ind, template_cov_head universes f = Some ind /\
      template_cov_fields below (template_cov_npars declarations ind) args args')).
Proof.
 intros rel. inversion rel; subst; try (cbn in *; discriminate).
 - exists f, args. split; [reflexivity|split; [assumption|left; split; assumption]].
 - exists f, args. split; [reflexivity|split; [assumption|right; exists ind; split; assumption]].
Qed.

Lemma template_cov_head_not_construct f :
 (forall ind k u, f <> Ast.tConstruct ind k u) -> template_cov_head universes f = None.
Proof. intros not. destruct f; try reflexivity. exfalso. eapply not. reflexivity. Qed.

Lemma template_cov_prefix_beta Γ na A t a :
 template_cov_prefix Γ (Ast.tApp (Ast.tLambda na A t) [a]) (Ast.subst0 [a] t).
Proof.
 intros w rel. destruct (template_cov_below_app_inv_r _ _ _ rel) as (f & xs & -> & head & args).
 assert (lam : exists A' body, f = Ast.tLambda na A' body).
 { inversion head; subst; try (cbn in *; discriminate). now do 2 eexists. }
 destruct lam as (A1 & body1 & ->).
 destruct args as [[_ args]|(ind & some & _)]; [|discriminate].
 assert (rel_body : below body1 t) by (inversion head; subst; try (cbn in *; discriminate); assumption).
 inversion args as [|x y xs' ys' rel_a rest]; subst. inversion rest; subst.
 eexists. split; [|exact (template_generic_prefix_beta declarations universes Γ na A1 body1 x [])].
 apply template_cov_below_subst; [exact rel_body|constructor; [exact rel_a|constructor]].
Qed.

Lemma template_cov_below_mkApps_all f f' xs ys :
 below f f' -> Forall2 below xs ys -> below (Ast.mkApps f xs) (Ast.mkApps f' ys).
Proof.
 intros r a. apply template_cov_below_mkApps; [exact r|].
 match goal with |- match ?h with _ => _ end => destruct h end; [apply template_cov_fields_of_all2|]; exact a.
Qed.

Lemma template_cov_prefix_beta_spine Γ na A t a args :
 template_cov_prefix Γ (Ast.mkApps (Ast.mkApps (Ast.tLambda na A t) [a]) args) (Ast.mkApps (Ast.subst0 [a] t) args).
Proof.
 intros w rel.
 assert (e : Ast.mkApps (Ast.mkApps (Ast.tLambda na A t) [a]) args = Ast.tApp (Ast.tLambda na A t) (a :: args))
   by (destruct args; reflexivity).
 rewrite e in rel. clear e.
 destruct (template_cov_below_app_inv_r _ _ _ rel) as (f & xs & -> & head & args_rel).
 assert (lam : exists A' body, f = Ast.tLambda na A' body).
 { inversion head; subst; try (cbn in *; discriminate). now do 2 eexists. }
 destruct lam as (A1 & body1 & ->).
 destruct args_rel as [[_ args_rel]|(ind & some & _)]; [|discriminate].
 assert (rel_body : below body1 t) by (inversion head; subst; try (cbn in *; discriminate); assumption).
 inversion args_rel as [|x y xs' ys' rel_a rest]; subst.
 exists (Ast.mkApps (Ast.subst0 [x] body1) xs'). split.
 - apply template_cov_below_mkApps_all; [|exact rest].
   apply template_cov_below_subst; [exact rel_body|constructor; [exact rel_a|constructor]].
 - assert (e' : Ast.tApp (Ast.tLambda na A1 body1) (x :: xs') = Ast.mkApps (Ast.mkApps (Ast.tLambda na A1 body1) [x]) xs')
     by (destruct xs'; reflexivity).
   rewrite e'. exact (template_generic_prefix_beta declarations universes Γ na A1 body1 x xs').
Qed.

(** An application of a cofixpoint, or a cofixpoint, below its image. *)
Lemma template_cov_below_cofix_spine w ds idx args :
 below w (Ast.mkApps (Ast.tCoFix ds idx) args) ->
 exists es xs, w = Ast.mkApps (Ast.tCoFix es idx) xs /\ Forall2 below xs args /\
   Forall2 (fun d e => d.(TemplateBasicAst.dname) = e.(TemplateBasicAst.dname) /\ d.(TemplateBasicAst.rarg) = e.(TemplateBasicAst.rarg) /\
     below d.(TemplateBasicAst.dtype) e.(TemplateBasicAst.dtype) /\ below d.(TemplateBasicAst.dbody) e.(TemplateBasicAst.dbody)) es ds.
Proof.
 intros rel. destruct args as [|a args]; cbn in rel.
 - inversion rel; subst; try (cbn in *; discriminate). exists ds0, []. now split; [|split; [constructor|]].
 - destruct (template_cov_below_app_inv_r _ _ _ rel) as (f & xs & -> & head & spine).
   inversion head; subst; try (cbn in *; discriminate).
   destruct spine as [[_ spine]|(ind & some & _)]; [|discriminate].
   exists ds0, xs. split; [|split; assumption].
   destruct xs; [inversion spine|reflexivity].
Qed.

Lemma template_cov_prefix_cofix_projection Γ p ds idx args rarg value :
 template_unfold true ds idx = Some (rarg, value) ->
 template_cov_prefix Γ (Ast.tProj p (Ast.mkApps (Ast.tCoFix ds idx) args))
   (Ast.tProj p (Ast.mkApps value args)).
Proof.
 intros unfolded w rel. inversion rel; subst; try (cbn in *; discriminate).
 destruct (template_cov_below_cofix_spine _ _ _ _ H1) as (es & xs & -> & spine & defs).
 destruct (template_cov_unfold _ _ _ _ _ _ defs unfolded) as (value' & unfolded' & body).
 exists (Ast.tProj p (Ast.mkApps value' xs)). split.
 - apply template_cov_below_proj. apply template_cov_below_mkApps; [exact body|].
   (* the function is below a cofixpoint body; no covariant head is known *)
   destruct (template_cov_head universes value') eqn:head; [|exact spine].
   apply template_cov_fields_of_all2. exact spine.
 - intros result execution.
   eapply template_generic_whnf_projection with (c' := Ast.mkApps (Ast.tCoFix es idx) xs).
   + exact (template_generic_whnf_atomic_spine declarations universes Γ (Ast.tCoFix es idx) xs I).
   + eapply template_generic_projection_cofix; [exact unfolded'|exact execution].
Qed.

Lemma template_cov_fields_nth (R : Ast.term -> Ast.term -> Prop) n xs ys i y :
 template_cov_fields R n xs ys -> n <= i -> nth_error ys i = Some y ->
 exists x, nth_error xs i = Some x /\ R x y.
Proof.
 intros rel. induction rel in i |- *; intros le found.
 - destruct i; discriminate.
 - destruct i; [lia|]. cbn in found |- *. apply IHrel; [lia|exact found].
 - destruct i; cbn in found |- *.
   + injection found as <-. now exists x.
   + apply IHrel; [lia|exact found].
Qed.

Lemma template_cov_prefix_constructor_projection Γ p inst args arg :
 nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
 (template_cov_block universes p.(proj_ind) = true ->
   template_cov_npars declarations p.(proj_ind) <= p.(proj_npars)) ->
 template_cov_prefix Γ (Ast.tProj p (Ast.mkApps (Ast.tConstruct p.(proj_ind) 0 inst) args)) arg.
Proof.
 intros field npars w rel. inversion rel; subst; try (cbn in *; discriminate).
 destruct args as [|a args]; [rewrite nth_error_nil in field; discriminate|].
 cbn in H1. destruct (template_cov_below_app_inv_r _ _ _ H1) as (f & xs & -> & head & spine).
 inversion head; subst; try (cbn in *; discriminate).
 assert (found_x : exists x, nth_error xs (p.(proj_npars) + p.(proj_arg)) = Some x /\ below x arg).
 { destruct spine as [[_ spine]|(ind & some & spine)].
   - destruct (template_forall2_nth_error spine (p.(proj_npars) + p.(proj_arg)))
       as [[_ none]|(x & y & found & found' & related)]; [congruence|].
     rewrite field in found'. injection found' as <-. now exists x.
   - cbn in some. destruct (template_cov_block universes p.(proj_ind)) eqn:block; [|discriminate].
     injection some as <-.
     specialize (npars eq_refl).
     refine (template_cov_fields_nth _ _ _ _ _ _ spine _ field). lia. }
 destruct found_x as (x & found & related).
 assert (nonempty : xs <> []) by (intros ->; rewrite nth_error_nil in found; discriminate).
 exists x. split; [exact related|].
 intros result execution.
 eapply template_generic_whnf_projection with (c' := Ast.mkApps (Ast.tConstruct p.(proj_ind) 0 u) xs).
 - destruct xs as [|y ys]; [contradiction|].
   exact (template_generic_whnf_atomic_spine declarations universes Γ (Ast.tConstruct p.(proj_ind) 0 u) (y :: ys) I).
 - apply template_generic_projection_constructor with (c := x); [apply ReflectEq.eqb_refl|exact found|exact execution].
Qed.
Lemma template_cov_npars_declared {ind md id} (declared : declared_inductive Σ ind md id) :
 template_cov_npars declarations ind = md.(ind_npars).
Proof.
 destruct (template_declared_inductive wfΣ translated declared) as [rmd [rid [[tr _] lookup]]].
 unfold template_cov_npars. rewrite lookup.
 unfold trans_minductive_body in tr.
 destruct map_option_out; cbn in tr; [|discriminate]. injection tr as <-. reflexivity.
Qed.

(** Every head contraction of a typed term, up to the relation. *)
Theorem template_cov_contraction_prefix Γ t u (step : template_head_contraction Σ Γ t u)
 A (typed : typing Σ Γ t A) Γ' (ctx : template_ctx_full declarations universes Γ' (trans_local Γ)) :
 template_cov_prefix Γ' (trans t) (trans u).
Proof.
 destruct step.
 - rename e into selected, e0 into defined.
   intros w rel. cbn [trans] in rel. inversion rel; subst; cbn in *; try discriminate.
   assert (selected' : nth_error (trans_local Γ) i = Some (trans_decl d)) by (unfold trans_local; rw nth_error_map selected; reflexivity).
   destruct (Forall2_nth_error_Some_r _ _ _ _ _ _ _ selected' ctx) as [d' [found' [_ [_ hb]]]].
   cbn in hb. rewrite defined in hb. destruct (TemplateBasicAst.decl_body d') as [b'|] eqn:body'; cbn in hb; [|contradiction].
   exists (Ast.lift (S i) 0 b'). split.
   + rw trans_lift. now apply template_cov_below_lift.
   + intros result execution. eapply template_generic_whnf_definition; [exact found'|exact body'|exact execution].
 - rename d into declared, e into defined.
   apply template_cov_prefix_atom; [reflexivity|].
   intros result execution. rw trans_subst_instance in execution.
   eapply template_generic_whnf_constant with (cb := trans_constant_body cb).
   + exact (template_declared_constant wfΣ translated _ _ declared).
   + unfold trans_constant_body. cbn. rw defined. reflexivity.
   + exact execution.
 - rewrite trans_subst. apply template_cov_prefix_let.
 - rewrite trans_subst. apply template_cov_prefix_beta.
 - cbn [trans]. rw !trans_mkApps /=.
   eapply template_cov_prefix_cofix_projection.
   rw trans_unfold_cofix e. reflexivity.
 - cbn [trans]. apply template_cov_prefix_constructor_projection.
   + rewrite nth_error_map e. reflexivity.
   + intros _. destruct (PCUICAnnotatedProjection.annotated_projection_inversion typed) as [md [id [cd [pd [declared _]]]]].
     destruct declared as [[declared_ind _] [_ npars]].
     rewrite (template_cov_npars_declared declared_ind) npars. reflexivity.
Qed.
End CovContraction.
End TemplateConversionPartialSimulation.

(** * [TemplateConversionPartialReader] *)
From MetaRocq.PCUIC Require PCUICGlobalEnv.
Module TemplateConversionPartialReader.
Arguments existT {A P}.
(** A declaration-headed neutral spine reads its actual inferred type.
    Every product exposure is a smaller retained head task. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICGlobalEnv.
Import PCUICNormalCertificate.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation PCUICCertifiedComparisonOrder TemplateConversionComparisonRanks.TemplateConversionApplicationProgress TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionPartial TemplateConversionPartialInference TemplateConversionPartialSimulation.
Import TemplateConversionVerdicts.TemplateConversionLocalModel.
Import Partial PFix.
Import ssreflect Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Reader.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations} (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).
Local Abbreviation csize c := (certified_derivation_size _ c).
Let body := TemplatePartial.step declarations universes.

End Reader.
End TemplateConversionPartialReader.

(** * [TemplateConversionPartialReaderProgress] *)
From MetaRocq.PCUIC Require PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICConversionBoundary PCUICWfUniverses PCUICClosedTyp PCUICCases PCUICInduction PCUICSize PCUICAnnotatedProjection PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require PCUICNormalInjectivity PCUICNormalComplete PCUICComputationalNormalSound.
From MetaRocq.SafeChecker Require TemplateConversionSimulations TemplateConversionEnvironmentModel.
From Stdlib Require ssrbool.
Module TemplateConversionPartialReaderProgress.
Arguments existT {A P}.
(** Primitive inference graph rules. Projection inference uses the actual
    scrutinee instance and parameters rather than the stored annotations. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICConversionBoundary PCUICWfUniverses PCUICClosedTyp PCUICCases PCUICGlobalEnv PCUICInduction PCUICSize PCUICAnnotatedProjection PCUICAlphaAdmissible.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComplete PCUICComputationalNormalSound.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionCase TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionPartial TemplateConversionPartialGraph TemplateConversionPartialInference TemplateConversionPartialSimulation PartialFixpoint
 TemplateConversionVerdicts.TemplateConversionLocalModel TemplateConversionEnvironmentModel.
Import Partial PFix.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

(** These forms read only syntax and declarations. In particular translated
    cases retain their indices and never infer the type of their scrutinee. *)
Definition template_partial_immediate_reader (t : Ast.term) : Prop :=
 match t with
 | Ast.tRel _ | Ast.tSort _ | Ast.tCast _ _ _ | Ast.tConst _ _ | Ast.tInd _ _
 | Ast.tConstruct _ _ _ | Ast.tFix _ _ | Ast.tCoFix _ _ => True
 | Ast.tCase _ p _ _ => exists indices, p.(Ast.pinvert) = Some indices
 | _ => False
 end.

Section Specifications.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext)
 (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Let body := TemplatePartial.step declarations universes.
End Specifications.

Section SourceOperations.
Context {cf : checker_flags} {Σ : global_env_ext}
 {declarations : Ast.Env.global_declarations}
 (translated : template_environment_view Σ declarations)
 (universes : template_universe_comparison).
Context `{model : template_local_model declarations universes}.
Local Abbreviation exec := (template_local_exec).

Lemma template_generic_infer_projection Γ p u pars s c X md id cd pd v args
 (declared : declared_projection Σ p md id cd pd)
 (count : #|args| = md.(ind_npars))
 (read : template_local_call (request_infer (trans_local Γ) (trans c)) (Some (trans X)))
 (exposed : template_local_call (request_whnf (trans_local Γ) (trans X))
   (Some (trans (tInd p.(proj_ind) v args)))) :
 template_local_call (request_infer (trans_local Γ) (trans (tProj p u pars s c)))
   (Some (trans (subst0 (c :: List.rev args) pd.(proj_type)@[v]))).
Proof.
 apply (template_local_returns_graph (request_infer (trans_local Γ) (trans (tProj p u pars s c))) eq_refl).
 change (exec
   (TemplatePartial.p_infer_step declarations universes TemplatePartial.call_whnf
     TemplatePartial.sort_of TemplatePartial.infer (trans_local Γ) (Ast.tProj p (trans c)))
   (Some (trans (subst0 (c :: List.rev args) pd.(proj_type)@[v])))).
 cbn [TemplatePartial.p_infer_step].
 eapply template_generic_bind; [apply template_generic_infer; exact read|].
 eapply template_generic_bind; [apply template_generic_head; exact exposed|].
 destruct (template_view_constructor _ _ translated _ _ _ _ _ (proj1 declared))
   as [rawmd [rawid [[block metadata] lookup]]].
 change (exec
   (let '(head,arguments) := AstUtils.decompose_app
      (Ast.mkApps (Ast.tInd p.(proj_ind) v) (map trans args)) in
    match head with
    | Ast.tInd ind inst => if eqb ind p.(proj_ind) then
        TemplatePartial.action_bind (TemplatePartial.lift_option (template_inductive declarations ind))
          (fun pair => let '(md,id) := pair in
          TemplatePartial.action_bind
            (TemplatePartial.lift_option (nth_error id.(Ast.Env.ind_projs) p.(proj_arg)))
            (fun pd => TemplatePartial.lift_option
              (Some (template_projection_type inst pd (trans c) (firstn p.(proj_npars) arguments)))))
      else TemplatePartial.lift_option None
    | _ => TemplatePartial.lift_option None end)
   (Some (trans (subst0 (c :: List.rev args) pd.(proj_type)@[v])))).
 rw (AstUtils.decompose_app_mkApps (Ast.tInd p.(proj_ind) v) _ eq_refl)
   ReflectEq.eqb_refl lookup.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw (template_translated_projections _ _ _ _ _ _ metadata)
   nth_error_map (proj1 (proj2 declared)).
 cbn [option_map TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw firstn_map -(proj2 (proj2 declared)) -count firstn_all.
 unfold template_projection_type. cbn [trans_projection_body Ast.Env.proj_type].
 rw -trans_subst_instance trans_subst /= map_rev. template_local_constructor.
Qed.
End SourceOperations.
End TemplateConversionPartialReaderProgress.

(** * [TemplateConversionPartialCongruence] *)
Module TemplateConversionPartialCongruence.
Arguments existT {A P}.
(** Weak-head execution agreement through the frames that force a subterm. *)
Import utils.
Import BasicAst Universes.

Import TemplateConversion TemplateConversionPartial TemplateConversionPartialGraph TemplateConversionPartialPrefixes TemplateConversionPartialReduction PartialFixpoint TemplateConversionVerdicts.TemplateConversionLocalModel.
Import Partial PFix.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Congruence.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Context `{model : template_local_model declarations universes}.
Local Abbreviation exec := (template_local_exec).

Definition template_generic_head_equal Γ t u : Prop :=
 template_generic_prefix declarations universes Γ t u /\
 template_generic_prefix declarations universes Γ u t.

Lemma template_generic_head_equal_value Γ t u value
 (left : template_local_call (request_whnf Γ t) (Some value))
 (right : template_local_call (request_whnf Γ u) (Some value)) :
 template_generic_head_equal Γ t u.
Proof.
 split; intros result execution.
 - pose proof (same := template_local_functional _ _ _ right execution). subst result. exact left.
 - pose proof (same := template_local_functional _ _ _ left execution). subst result. exact right.
Qed.

Lemma template_generic_head_equal_progress Γ t u value :
 template_generic_head_equal Γ t u ->
 template_local_call (request_whnf Γ u) (Some value) ->
 template_local_call (request_whnf Γ t) (Some value).
Proof. intros [forward _] ready. exact (forward _ ready). Qed.

Lemma template_generic_head_equal_projection Γ pr t u :
 template_generic_head_equal Γ t u ->
 template_generic_head_equal Γ (Ast.tProj pr t) (Ast.tProj pr u).
Proof.
 intros [left right]. split; apply template_generic_prefix_projection; assumption.
Qed.

Lemma template_generic_head_equal_case Γ ci p t u brs md id
 (declared : template_inductive declarations ci.(ci_ind) = Some (md,id))
 (relevant : id.(Ast.Env.ind_relevance) = Relevant) :
 template_generic_head_equal Γ t u ->
 template_generic_head_equal Γ (Ast.tCase ci p t brs) (Ast.tCase ci p u brs).
Proof.
 intros [left right]. split; eapply template_generic_prefix_relevant_case; eassumption.
Qed.

(** Invert a finite application execution at an independently established
    head result. Functionality identifies the head used by its dispatch. *)
Lemma template_generic_application_dispatch Γ f args h head prefix result
 (exposed : template_local_call (request_whnf Γ f) (Some h))
 (parts : AstUtils.decompose_app h = (head,prefix))
 (execution : template_local_call (request_whnf Γ (Ast.tApp f args)) result) :
 exec (TemplatePartial.p_application_step declarations universes Γ head (prefix ++ args)) result.
Proof.
 template_local_unfold execution.
 change (exec (TemplatePartial.action_bind (TemplatePartial.call_whnf Γ f)
   (fun h => let '(head,prefix) := AstUtils.decompose_app h in
     TemplatePartial.p_application_step declarations universes Γ head (prefix ++ args))) result) in execution.
 destruct (template_generic_bind_inv declarations universes _ _ _ execution)
   as [[failed same]|[h' [called continued]]].
 - apply template_generic_head_inv in failed.
   pose proof (impossible := template_local_functional _ _ _ exposed failed). discriminate.
 - apply template_generic_head_inv in called.
   pose proof (same := template_local_functional _ _ _ exposed called).
   injection same as <-. now rw parts in continued.
Qed.

Lemma template_generic_flat_application Γ source h prefix args result
 (source_atom : Ast.isApp source = false) (head_atom : Ast.isApp h = false)
 (nonempty : args <> [])
 (source_ready : template_local_call (request_whnf Γ source) (Some (Ast.mkApps h prefix)))
 (atom_ready : template_local_call (request_whnf Γ h) (Some h))
 (continued : template_local_call (request_whnf Γ (Ast.mkApps h (prefix ++ args))) result) :
 template_local_call (request_whnf Γ (Ast.mkApps source args)) result.
Proof.
 destruct args as [|a args]; [contradiction|].
 replace (Ast.mkApps source (a :: args)) with (Ast.tApp source (a :: args))
   by (destruct source; reflexivity || discriminate source_atom).
 assert (target : Ast.mkApps h (prefix ++ a :: args) = Ast.tApp h (prefix ++ a :: args)).
 { destruct prefix; destruct h; reflexivity || discriminate head_atom. }
 rw target in continued.
 eapply template_generic_whnf_application with (head := h) (prefix := prefix)
   (h := Ast.mkApps h prefix).
 - exact source_ready.
 - apply AstUtils.decompose_app_mkApps. now rw head_atom.
 - exact (template_generic_application_dispatch Γ h (prefix ++ a :: args) h h [] result
     atom_ready (AstUtils.atom_decompose_app h ltac:(now rw head_atom)) continued).
Qed.

Local Lemma recursive_argument_parts {X} (pre : list X) arg suffix :
 nth_error (pre ++ arg :: suffix) #|pre| = Some arg /\
 firstn #|pre| (pre ++ arg :: suffix) = pre /\
 skipn (S #|pre|) (pre ++ arg :: suffix) = suffix.
Proof.
 induction pre as [|x pre ih]; cbn; [auto|]. destruct ih as [selected [first last]].
 repeat split; congruence.
Qed.

Lemma template_generic_fix_argument_prefix Γ ds idx pre arg suffix arg' fn
 (unfolded : template_unfold false ds idx = Some (#|pre|,fn))
 (relevant : template_fix_relevance ds idx = Some Relevant)
 (equal : template_generic_prefix declarations universes Γ arg arg') :
 template_generic_prefix declarations universes Γ
   (Ast.mkApps (Ast.tFix ds idx) (pre ++ arg :: suffix))
   (Ast.mkApps (Ast.tFix ds idx) (pre ++ arg' :: suffix)).
Proof.
 intros result execution.
 assert (left_app : Ast.mkApps (Ast.tFix ds idx) (pre ++ arg :: suffix) =
   Ast.tApp (Ast.tFix ds idx) (pre ++ arg :: suffix)) by (destruct pre; reflexivity).
 assert (right_app : Ast.mkApps (Ast.tFix ds idx) (pre ++ arg' :: suffix) =
   Ast.tApp (Ast.tFix ds idx) (pre ++ arg' :: suffix)) by (destruct pre; reflexivity).
 rw left_app. rw right_app in execution.
 assert (atom : template_local_call (request_whnf Γ (Ast.tFix ds idx)) (Some (Ast.tFix ds idx)))
   by (apply template_generic_whnf_leaf; exact I).
 pose proof (continued := template_generic_application_dispatch Γ _ _ _ _ [] _ atom eq_refl execution).
 eapply template_generic_whnf_application with (prefix := []); [exact atom|reflexivity|].
 destruct (recursive_argument_parts pre arg suffix) as [selected [first last]].
 destruct (recursive_argument_parts pre arg' suffix) as [selected' [first' last']].
 cbn [TemplatePartial.p_application_step TemplatePartial.action_bind TemplatePartial.lift_option orec_bind]
   in continued |- *.
 rw unfolded selected relevant first last.
 rw unfolded selected' relevant first' last' in continued.
 eapply template_generic_prefix_bind; [exact equal|exact continued].
Qed.

Lemma template_generic_head_equal_fix_argument Γ ds idx pre arg suffix arg' fn
 (unfolded : template_unfold false ds idx = Some (#|pre|,fn))
 (relevant : template_fix_relevance ds idx = Some Relevant) :
 template_generic_head_equal Γ arg arg' ->
 template_generic_head_equal Γ
   (Ast.mkApps (Ast.tFix ds idx) (pre ++ arg :: suffix))
   (Ast.mkApps (Ast.tFix ds idx) (pre ++ arg' :: suffix)).
Proof.
 intros [left right]. split; eapply template_generic_fix_argument_prefix; eassumption.
Qed.

(** The matched node of a quotient eliminator is reduced the same way. *)
Lemma template_generic_quot_argument_prefix Γ kn inst cb pre arg suffix arg'
 (lookup : template_lookup declarations kn = Some (Ast.Env.ConstantDecl cb))
 (registered : template_quot_registered universes kn = true)
 (axiom : cb.(Ast.Env.cst_body) = None)
 (matched : template_quot_matched cb #|pre|)
 (relevant : TemplatePartial.template_quot_relevance cb inst #|pre| = Some Relevant)
 (equal : template_generic_prefix declarations universes Γ arg arg') :
 template_generic_prefix declarations universes Γ
   (Ast.mkApps (Ast.tConst kn inst) (pre ++ arg :: suffix))
   (Ast.mkApps (Ast.tConst kn inst) (pre ++ arg' :: suffix)).
Proof.
 intros result execution.
 assert (left_app : Ast.mkApps (Ast.tConst kn inst) (pre ++ arg :: suffix) =
   Ast.tApp (Ast.tConst kn inst) (pre ++ arg :: suffix)) by (destruct pre; reflexivity).
 assert (right_app : Ast.mkApps (Ast.tConst kn inst) (pre ++ arg' :: suffix) =
   Ast.tApp (Ast.tConst kn inst) (pre ++ arg' :: suffix)) by (destruct pre; reflexivity).
 rw left_app. rw right_app in execution.
 assert (atom : template_local_call (request_whnf Γ (Ast.tConst kn inst)) (Some (Ast.tConst kn inst)))
   by (apply template_generic_whnf_axiom with (cb := cb); assumption).
 pose proof (continued := template_generic_application_dispatch Γ _ _ _ _ [] _ atom eq_refl execution).
 eapply template_generic_whnf_application with (prefix := []); [exact atom|reflexivity|].
 destruct (recursive_argument_parts pre arg suffix) as [selected [first last]].
 destruct (recursive_argument_parts pre arg' suffix) as [selected' [first' last']].
 unfold template_quot_matched in matched.
 assert (function : nth_error (pre ++ arg' :: suffix) 3 = nth_error (pre ++ arg :: suffix) 3).
 { destruct cb.(Ast.Env.cst_quot) as [[]|]; try contradiction.
   all: rw nth_error_app1; [lia|]; rw nth_error_app1; [lia|]; reflexivity. }
 cbn [TemplatePartial.p_application_step] in continued |- *.
 rw registered in continued |- *. rw lookup in continued |- *.
 destruct cb.(Ast.Env.cst_quot) as [[]|] eqn:shape; try contradiction.
 all: rw matched in selected selected' first first' last last' relevant.
 all: unfold TemplatePartial.p_quot_step in continued |- *;
   cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in continued |- *.
 all: rw selected relevant first last.
 all: rw selected' relevant first' last' in continued.
 all: eapply template_generic_prefix_bind; [exact equal|].
 all: rw function in continued; exact continued.
Qed.

Lemma template_generic_head_equal_quot_argument Γ kn inst cb pre arg suffix arg'
 (lookup : template_lookup declarations kn = Some (Ast.Env.ConstantDecl cb))
 (registered : template_quot_registered universes kn = true)
 (axiom : cb.(Ast.Env.cst_body) = None)
 (matched : template_quot_matched cb #|pre|)
 (relevant : TemplatePartial.template_quot_relevance cb inst #|pre| = Some Relevant) :
 template_generic_head_equal Γ arg arg' ->
 template_generic_head_equal Γ
   (Ast.mkApps (Ast.tConst kn inst) (pre ++ arg :: suffix))
   (Ast.mkApps (Ast.tConst kn inst) (pre ++ arg' :: suffix)).
Proof.
 intros [left right]. split; eapply template_generic_quot_argument_prefix; eassumption.
Qed.
End Congruence.

(** The original checker instantiates the same local execution rules. *)
Section Congruence.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Let body := TemplatePartial.step declarations universes.
Local Abbreviation exec := (orec_returns body).

End Congruence.
End TemplateConversionPartialCongruence.

(** * [TemplateConversionPartialTypes] *)
From MetaRocq.PCUIC Require PCUICEquality.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonInduction.
Module TemplateConversionPartialTypes.
Arguments existT {A P}.
(** Dependent product progress for the partial checker, using the annotated
    checker's retained-certificate order and independently sorted operands. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICWfUniverses PCUICEquality.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete.
Import PCUICContextConversionTyp.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionContexts TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionOrigins.TemplateConversionOriginProgress TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionPartialOrder TemplateConversionComparisonRanks.TemplateConversionSingletonProgress TemplateConversionPartial PartialFixpoint TemplateConversionPartialGraph PCUICSafeConversionComplete PCUICConversionCongruence PCUICCertifiedComparisonOrder.
Import Partial PFix.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Products.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ) (hUp : PCUICUpInjectivityStatement.UpInjectivity Σ)
 (declarations : Ast.Env.global_declarations).
Local Abbreviation universes := (template_universes Σ).
Let body := TemplatePartial.step declarations universes.

Definition template_partial_type_request (p : template_type_origin (Σ := Σ)) :=
 request_compare (trans_local p.(types_left).(problem_context))
   (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (trans p.(types_left).(problem_left)) (trans p.(types_right).(problem_left)).

(** The proof-side decision and the retained normal forms give exactly the
    same guard answer. This connects comparison agreement to head evaluation,
    where the singleton certificate records that answer. *)
Lemma template_partial_guard_answer Γ A B n m s r
 (left : C.deep_type Σ Γ A n s) (right : C.deep_type Σ Γ B m r) :
 conversion_answer (template_type_origin_decide wfΣ hInj hHeads hNorm hComparison hUp
   (template_partial_guard_origin wfΣ Γ A B s r
     (sq (C.deep_type_has_type Σ _ _ _ _ left))
     (sq (C.deep_type_has_type Σ _ _ _ _ right)))) = normal_form_eqb Σ n m.
Proof.
 pose proof (template_type_forms_verdict wfΣ hInj hNorm hComparison hUp
   Γ A B n m s r left right) as verdict.
 destruct (template_type_origin_decide wfΣ hInj hHeads hNorm hComparison hUp
   (template_partial_guard_origin wfΣ Γ A B s r
     (sq (C.deep_type_has_type Σ _ _ _ _ left))
     (sq (C.deep_type_has_type Σ _ _ _ _ right)))) as [yes|error no]; cbn.
 - symmetry. apply verdict. exact yes.
 - destruct (normal_form_eqb Σ n m) eqn:forms; [|reflexivity].
   exfalso. apply no, verdict. reflexivity.
Qed.

End Products.
End TemplateConversionPartialTypes.

(** * [TemplateConversionPartialSingleton] *)
From MetaRocq.PCUIC.Conversion Require PCUICDeepNormal PCUICComputationalNormalCertification.
From MetaRocq.SafeChecker Require TemplateConversionAgreements PCUICCertifiedHeadComputation.
Module TemplateConversionPartialSingleton.
Arguments existT {A P}.
(** Singleton reduction follows the same retained comparison as the annotated
    rule. Rejection never evaluates the scrutinee or the branch reduct. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec.
Import PCUICDeepNormal PCUICNormalCertificate PCUICComputationalNormalCertification PCUICNormalInjectivity PCUICNormalComparisonInduction.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation PCUICSafeConversionComplete TemplateSyntaxEquality TemplateConversionFoundations.TemplateConversionCase TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionAgreements.TemplateConversionSingleton TemplateConversionPartial PartialFixpoint TemplateConversionPartialGraph TemplateConversionPartialReduction TemplateConversionPartialOrder TemplateConversionPartialTypes TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionOrigins.TemplateConversionTypeOrigins PCUICCertifiedComparisonOrder PCUICCertifiedHeadComputation TemplateConversionHeadRanks.TemplateConversionHeadOrder.
Import TemplateConversionVerdicts.TemplateConversionLocalModel.
Import Partial PFix.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module D := PCUICDeepNormal.
Module C := TypingCertificates.

Section Simulation.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_universes Σ).
Context `{model : template_local_model declarations universes}.

Theorem template_partial_singleton_simulation Γ ci p c brs T
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (typed : typing Σ Γ (tCase ci p c brs) T) guard result
 (compared : template_local_call (request_compare (trans_local (D.ic_context d))
   (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (trans (D.ic_left d)) (trans (D.ic_right d))) (Some guard))
 (continued : constructor_fields_are_proofs d.(D.ic_cdecl) && guard = true -> template_local_call
   (request_whnf (trans_local Γ) (trans (D.ic_reduct d))) (Some result)) :
 template_local_call (request_whnf (trans_local Γ) (trans (tCase ci p c brs)))
   (if constructor_fields_are_proofs d.(D.ic_cdecl) && guard then Some result else Some (trans (tCase ci p c brs))).
Proof.
 destruct (constructor_fields_are_proofs d.(D.ic_cdecl) && guard) eqn:answer.
 - apply Bool.andb_true_iff in answer as [fields accepted].
   subst guard.
   destruct (eqb_template_term (trans (D.ic_reduct d)) (trans (tCase ci p c brs))) eqn:same.
   + change (eqb (trans (D.ic_reduct d)) (trans (tCase ci p c brs)) = true) in same.
     apply ReflectEq.eqb_eq in same. rw -same. exact (continued eq_refl).
   +
     apply template_generic_whnf_case.
     destruct (template_declared_inductive wfΣ translated d.(D.ic_declared))
       as [rawmd [rawid [[block metadata] lookup]]].
     pose proof (raw_branches := f_equal (map template_erased_branch) d.(D.ic_one_branch)).
     unfold TemplatePartial.p_case_step.
     cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
     rw lookup (template_translated_relevance _ _ _ _ _ _ metadata) d.(D.ic_relevance)
       (template_translated_inductive_constructors _ _ _ _ _ _ metadata)
       d.(D.ic_one_constructor) raw_branches (template_singleton_permission d rawid metadata).
     cbn [map Ast.pinvert TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
     rw (template_singleton_motive_application wfΣ d typed block metadata).
     cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind template_erased_branch].
     rw (template_singleton_branch_application wfΣ d typed block metadata).
     cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
     eapply template_generic_bind.
     * apply template_generic_compare.
       rw -(template_singleton_context_trans d) trans_local_length -trans_lift.
       exact compared.
     * rw template_constructor_proof_fields fields. cbn.
       unfold TemplatePartial.p_singleton_finish.
       cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
       destruct (template_singleton_reduct_trans d) as [values [computed reduct]].
       rw trans_local_length in computed.
       rw trans_local_length computed reduct.
       change (eqb_template_term (trans (D.ic_reduct d))
         (Ast.tCase ci (template_erased_predicate p) (trans c)
           (map template_erased_branch brs)) = false) in same.
       rw raw_branches in same.
       rw same. apply template_generic_head. exact (continued eq_refl).
 - apply template_generic_whnf_case.
   destruct (template_declared_inductive wfΣ translated d.(D.ic_declared))
     as [rawmd [rawid [[block metadata] lookup]]].
   pose proof (raw_branches := f_equal (map template_erased_branch) d.(D.ic_one_branch)).
   unfold TemplatePartial.p_case_step.
   cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
   rw lookup (template_translated_relevance _ _ _ _ _ _ metadata) d.(D.ic_relevance)
     (template_translated_inductive_constructors _ _ _ _ _ _ metadata)
     d.(D.ic_one_constructor) raw_branches (template_singleton_permission d rawid metadata).
   cbn [map Ast.pinvert TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
   rw (template_singleton_motive_application wfΣ d typed block metadata).
   cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind template_erased_branch].
   rw (template_singleton_branch_application wfΣ d typed block metadata).
   cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
   eapply template_generic_bind.
   + apply template_generic_compare.
     rw -(template_singleton_context_trans d) trans_local_length -trans_lift.
     exact compared.
   + rw template_constructor_proof_fields answer.
     pose proof (shape := f_equal trans
       (f_equal (fun branches => tCase ci p c branches) d.(D.ic_one_branch))).
     rw shape. template_local_constructor.
Qed.

Corollary template_partial_certified_singleton Γ ci p c brs
 (d : C.irrelevant_case_data Σ Γ ci p c brs) guard result
 (compared : template_local_call (request_compare (trans_local (C.ic_context d))
   (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (trans (C.ic_left d)) (trans (C.ic_right d))) (Some guard))
 (continued : constructor_fields_are_proofs d.(C.ic_cdecl) && guard = true -> template_local_call
   (request_whnf (trans_local Γ) (trans (C.ic_reduct d))) (Some result)) :
 template_local_call (request_whnf (trans_local Γ) (trans (tCase ci p c brs)))
   (if constructor_fields_are_proofs d.(C.ic_cdecl) && guard then Some result else Some (trans (tCase ci p c brs))).
Proof.
 exact (template_partial_singleton_simulation Γ ci p c brs _
   (computational_case_data wfΣ Γ ci p c brs d) d.(C.ic_case_typing)
   guard result compared continued).
Qed.
End Simulation.
End TemplateConversionPartialSingleton.

(** * [TemplateConversionPartialEndpoint] *)
From MetaRocq.PCUIC.Conversion Require PCUICErasureMismatch PCUICErasureNormalDeterminism.
From MetaRocq.PCUIC Require PCUICAnnotatedSpine.
From MetaRocq.PCUIC.Conversion Require PCUICFixArgumentRelevance.
From MetaRocq.PCUIC Require PCUICAnnotatedTypingUnique PCUICUnivSubst PCUICConversionBoundary.
Module TemplateConversionPartialEndpoint.
Arguments existT {A P}.
(** Certified weak-head endpoints execute directly in the partial checker.
    Singleton guards use smaller retained comparison certificates. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedSpine PCUICAnnotatedProjection PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICUnivSubst.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICComputationalNormalSound PCUICNormalSound PCUICNormalComplete PCUICNormalComparisonInduction PCUICFixArgumentRelevance.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionSimulations.TemplateConversionApplication TemplateConversionFoundations.TemplateConversionCase TemplateConversionHeadRanks.TemplateConversionHeadProgress TemplateConversionHeadRanks.TemplateConversionTypeHeadShape TemplateConversionPartial TemplateConversionPartialGraph TemplateConversionPartialReduction TemplateConversionPartialSingleton TemplateConversionPartialOrder TemplateConversionPartialTypes TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionPartialSimulation TemplateConversionPartialPrefixes TemplateConversionFoundations.TemplateConversionHeadReduction TemplateConversionHeadRanks.TemplateConversionRank PCUICCertifiedComparisonOrder PartialFixpoint TemplateConversionVerdicts.TemplateConversionLocalModel.
Import Partial PFix.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Raw.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Context `{model : template_local_model declarations universes}.

Lemma template_partial_ordinary_spine Γ h args
 (ordinary : match h with Ast.tApp _ _ | Ast.tLambda _ _ _ | Ast.tFix _ _ | Ast.tConst _ _ => False | _ => True end)
 (bare : template_local_call (request_whnf Γ h) (Some h)) :
 template_local_call (request_whnf Γ (Ast.mkApps h args)) (Some (Ast.mkApps h args)).
Proof.
 destruct args as [|a args]; [exact bare|].
 destruct h; try contradiction.
 all: eapply template_generic_whnf_application with (prefix := []);
   [exact bare|reflexivity|apply template_generic_application_blocked; exact I].
Qed.

Lemma template_partial_fix_spine_stop Γ ds idx args
 (continued : template_local_exec (TemplatePartial.p_application_step declarations universes Γ (Ast.tFix ds idx) args)
   (Some (Ast.mkApps (Ast.tFix ds idx) args))) :
 template_local_call (request_whnf Γ (Ast.mkApps (Ast.tFix ds idx) args))
   (Some (Ast.mkApps (Ast.tFix ds idx) args)).
Proof.
 destruct args as [|a args]; [apply template_generic_whnf_leaf; exact I|].
 eapply template_generic_whnf_application with (prefix := []).
 - apply template_generic_whnf_leaf. exact I.
 - reflexivity.
 - exact continued.
Qed.

(** A constant spine stops when its application step stops. *)
Lemma template_partial_constant_spine_stop Γ kn inst args
 (bare : template_local_call (request_whnf Γ (Ast.tConst kn inst)) (Some (Ast.tConst kn inst)))
 (continued : template_local_exec (TemplatePartial.p_application_step declarations universes Γ (Ast.tConst kn inst) args)
   (Some (Ast.mkApps (Ast.tConst kn inst) args))) :
 template_local_call (request_whnf Γ (Ast.mkApps (Ast.tConst kn inst) args))
   (Some (Ast.mkApps (Ast.tConst kn inst) args)).
Proof.
 destruct args as [|a args]; [exact bare|].
 eapply template_generic_whnf_application with (prefix := []).
 - exact bare.
 - reflexivity.
 - exact continued.
Qed.
End Raw.

(** * The quotient eliminators seen from the Template checker *)
Section QuotSpines.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (constants : template_constants_translated Σ declarations).

(** The matched binder of an eliminator schema is the relevant [q]. *)
Lemma quot_schema_matched_binder q m e k matched u :
 (match k with QuotLift => matched = 5 | QuotInd => matched = 4 | _ => False end) ->
 telescope_binder matched (subst_instance u (PCUICEnvironment.quot_type q m e k)) =
   Some {| binder_name := nNamed "q"; binder_relevance := Relevant |}.
Proof.
 destruct k; try contradiction; intros ->; reflexivity.
Qed.

(** The relevance the Template step reads off the eliminator's type is the
    relevance of the matched node's type, as for fixpoints. *)
Lemma template_quot_relevance_typed {Γ c u decl args T matched a Targ s} k :
 declared_constant Σ c decl -> decl.(cst_quot) = Some k ->
 (match k with QuotLift => matched = 5 | QuotInd => matched = 4 | _ => False end) ->
 typing Σ Γ (mkApps (tConst c u) args) T -> nth_error args matched = Some a ->
 typing Σ Γ a.(aa_arg) Targ -> typing Σ Γ Targ (tSort s) ->
 TemplatePartial.template_quot_relevance (trans_constant_body decl) u matched = Some (relevance_of_sort s).
Proof.
 intros declared kind index typed selected argument sorted.
 unfold TemplatePartial.template_quot_relevance. cbn [trans_constant_body Ast.Env.cst_type].
 rw -trans_subst_instance.
 destruct (quot_eliminator_schema wfΣ declared kind ltac:(destruct k; try contradiction; exact I))
   as [q [m [e [declq [_ [_ schema]]]]]].
 rw schema (trans_telescope_binder _ _ _ (quot_schema_matched_binder q m e k matched u index)).
 cbn [option_map binder_relevance].
 destruct (annotated_mkApps_head typed) as [U head].
 destruct (ComputationalSoundness.typing_principal head) as [A [principal [typedA _]]].
 depelim principal.
 match goal with H : declared_constant _ _ _ |- _ =>
   rw (PCUICNormalComplete.declared_constant_unique wfΣ declared H) in typedA end.
 destruct (annotated_typing_boundary typedA) as [S sortedA].
 destruct (PCUICFixArgumentRelevance.spine_binder_relevance wfΣ hInj hNorm args Γ (tConst c u) _ _ S matched _ a Targ T
   typed typedA sortedA (PCUICConversionChain.chain_nil _ _ _)
   ltac:(rw schema; exact (quot_schema_matched_binder q m e k matched u index)) selected argument)
   as [s' [sorted' relevant]].
 f_equal. rw -(PCUICFixArgumentRelevance.sort_relevance_unique wfΣ hInj hNorm sorted' sorted). exact (eq_sym relevant).
Qed.

Lemma template_typed_quot_relevance {Γ c u decl args T matched a Targ r} k
 (declared : declared_constant Σ c decl) (kind : decl.(cst_quot) = Some k)
 (index : match k with QuotLift => matched = 5 | QuotInd => matched = 4 | _ => False end)
 (typed : typing Σ Γ (mkApps (tConst c u) args) T) (selected : nth_error args matched = Some a)
 (argument : typing Σ Γ a.(aa_arg) Targ) (sorted : ∑ s, typing Σ Γ Targ (tSort s) × Box (isSortRel s r)) :
 TemplatePartial.template_quot_relevance (trans_constant_body decl) u matched = Some r.
Proof.
 destruct sorted as [s [sorted [relevance]]].
 rw (template_quot_relevance_typed k declared kind index typed selected argument sorted).
 now rw relevance.
Qed.

(** The Template view of a [Quot.mk] spine agrees with the certificate's test. *)
(** A neutral term has no lift in function position, so its head is read
    alike by both views. *)
Definition template_suf_property (j : C.normalization_judgment) : Type :=
 match j with
 | C.nj_whne _ t => PCUICErasureDeterminism.spine_up_free t = true
 | _ => unit
 end.

Lemma template_certified_suf j (cert : C.certified_derivation Σ j) : template_suf_property j.
Proof.
 induction cert; cbn [template_suf_property] in *; try exact tt;
   rw ?PCUICErasureDeterminism.spine_up_free_mkApps; try reflexivity.
 all: cbn; try assumption; reflexivity.
Qed.

Lemma template_quot_mk_spine_none t (free : PCUICErasureDeterminism.spine_up_free t = true) :
 quot_mk_spineb Σ t = false -> TemplatePartial.p_quot_mk_spine declarations (trans t) = None.
Proof.
 unfold quot_mk_spineb, TemplatePartial.p_quot_mk_spine.
 destruct (decompose_app t) as [h args] eqn:dec.
 pose proof (nonapp := decompose_app_notApp _ _ _ dec).
 rw (TemplateConversionSimulations.TemplateConversionSpine.template_decompose_trans dec).
 intro blocked. destruct h; try discriminate nonapp; try reflexivity.
 all: cbn [TemplateConversionSimulations.TemplateConversionSpine.template_origin_head TemplateConversionSimulations.TemplateConversionSpine.template_origin_prefix map app trans].
 all: try (lazymatch goal with |- context [?l1 ++ ?l2] => destruct (l1 ++ l2) as [|? [|? [|? [|? ?]]]]; reflexivity end).
 all: try solve [match goal with |- context [trans_prim _ ?p] => destruct p as [? []]; reflexivity end].
 all: try solve [rw (decompose_app_inv dec) PCUICErasureDeterminism.spine_up_free_mkApps in free; discriminate free].
 destruct args as [|a1 [|a2 [|a3 [|a4 args]]]]; try reflexivity.
 destruct (template_lookup declarations k) as [[cb|m]|] eqn:found; try reflexivity.
 destruct (constants.2 _ _ found) as [decl [declared ->]].
 rw (PCUICNormalComplete.quot_kind_of_declared wfΣ declared) in blocked.
 cbn [trans_constant_body Ast.Env.cst_quot]. destruct (cst_quot decl) as [[]|]; try reflexivity.
 cbn in blocked. discriminate blocked.
Qed.

Lemma template_quot_mk_spine_some mk u' decl' mk1 mk2 mk3 :
 declared_constant Σ mk decl' -> decl'.(cst_quot) = Some QuotMk ->
 TemplatePartial.p_quot_mk_spine declarations (trans (mkApps (tConst mk u') [mk1; mk2; mk3])) =
   Some (trans mk3.(aa_arg)).
Proof.
 intros declared kind. rw trans_mkApps. cbn [map].
 change (trans (tConst mk u')) with (Ast.tConst mk u').
 unfold TemplatePartial.p_quot_mk_spine. rw AstUtils.decompose_app_mkApps; [reflexivity|].
 rw (constants.1 mk decl' declared).
 cbn [trans_constant_body Ast.Env.cst_quot]. rw kind. reflexivity.
Qed.
End QuotSpines.

Section Endpoints.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hComparison : PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ) (hUp : PCUICUpInjectivityStatement.UpInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation csize c := (certified_derivation_size _ c).
Context `{model : template_local_model declarations universes}.
Context (quots : template_quot_complete declarations universes).

Definition template_partial_endpoint_guards bound : Prop :=
 forall Γ A B n m s
   (left : C.deep_type Σ Γ A n s) (right : C.deep_type Σ Γ B m s),
   csize left + csize right < bound ->
   template_local_call (request_compare (trans_local Γ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
     (trans A) (trans B)) (Some (normal_form_eqb Σ n m)).

Lemma template_partial_endpoint_guards_weaken small large : small <= large ->
 template_partial_endpoint_guards large -> template_partial_endpoint_guards small.
Proof. intros bounded ready Γ A B n m s left right lower.
 apply (ready Γ A B n m s left right). lia. Qed.

(** Further Template arguments complete a quotient eliminator when they bring
    its spine to the matched node: the Template step then reduces, so a
    neutral endpoint is only promised for spines that do not complete. *)
Definition template_spine_completes (t : term) (args : list Ast.term) : Prop :=
 match quot_kind_of Σ (decompose_app t).1 with
 | Some QuotLift => #|(decompose_app t).2| < 6 /\ 6 <= #|(decompose_app t).2| + #|args|
 | Some QuotInd => #|(decompose_app t).2| < 5 /\ 5 <= #|(decompose_app t).2| + #|args|
 | _ => False end.

Definition template_partial_neutral_endpoint Γ t : Prop :=
 template_local_call (request_whnf (trans_local Γ) (trans t)) (Some (trans t)) /\
 (PCUICNormalSyntax.isFixApp t = false -> forall args, ~ template_spine_completes t args ->
   template_local_call (request_whnf (trans_local Γ) (Ast.mkApps (trans t) args))
     (Some (Ast.mkApps (trans t) args))).

Lemma template_spine_completes_app na sA sB A B f a args :
 quot_eliminator_headb Σ f = false ->
 template_spine_completes f (trans a :: args) ->
 template_spine_completes (tApp na sA sB A B f a) args.
Proof.
 unfold template_spine_completes, quot_eliminator_headb.
 pose proof (shape := mkApps_decompose_app f).
 destruct (decompose_app f) as [h l] eqn:dec. cbn [fst snd] in shape |- *.
 pose proof (nonapp := decompose_app_notApp _ _ _ dec).
 change (tApp na sA sB A B f a) with (mkApps f [mk_app_annot na sA sB A B a]).
 rw shape -mkApps_app decompose_app_mkApps; [by rw nonapp|]. cbn [fst snd]. rw length_app. cbn [length].
 destruct (quot_kind_of Σ h) as [[]|]; try contradiction; intro plain; apply Nat.eqb_neq in plain; lia.
Qed.

Lemma template_partial_endpoint_ordinary Γ t
 (ordinary : match trans t with Ast.tApp _ _ | Ast.tLambda _ _ _ | Ast.tFix _ _ | Ast.tConst _ _ => False | _ => True end)
 (bare : template_local_call (request_whnf (trans_local Γ) (trans t)) (Some (trans t))) :
 template_partial_neutral_endpoint Γ t.
Proof.
 split; [exact bare|]. intros nonfix args _.
 exact (template_partial_ordinary_spine declarations universes _ _ _ ordinary bare).
Qed.

(** A bodyless constant is an endpoint; a quotient eliminator only until its
    spine completes. *)
Lemma template_partial_endpoint_constant_in G c u decl
 (lookup : template_lookup declarations c = Some (Ast.Env.ConstantDecl (trans_constant_body decl)))
 (declared : declared_constant Σ c decl) (axiom : decl.(cst_body) = None) :
 template_local_call (request_whnf G (Ast.tConst c u)) (Some (Ast.tConst c u)) /\
 (PCUICNormalSyntax.isFixApp (tConst c u) = false -> forall args, ~ template_spine_completes (tConst c u) args ->
   template_local_call (request_whnf G (Ast.mkApps (Ast.tConst c u) args))
     (Some (Ast.mkApps (Ast.tConst c u) args))).
Proof.
 assert (bare : template_local_call (request_whnf G (Ast.tConst c u)) (Some (Ast.tConst c u))).
 { apply template_generic_whnf_axiom with (cb := trans_constant_body decl); [exact lookup|].
   change (option_map trans decl.(cst_body) = None). now rw axiom. }
 split; [exact bare|]. intros _ args incomplete.
 change (trans (tConst c u)) with (Ast.tConst c u).
 destruct args as [|a args]; [exact bare|].
 eapply template_generic_whnf_application with (prefix := []); [exact bare|reflexivity|].
 unfold template_spine_completes in incomplete. cbn [decompose_app decompose_app_rec fst snd length] in incomplete.
 rw (PCUICNormalComplete.quot_kind_of_declared wfΣ declared) in incomplete.
 destruct decl.(cst_quot) as [[]|] eqn:kind.
 1,2,5: apply template_generic_application_constant_plain with (cb := trans_constant_body decl);
   [exact lookup|cbn [trans_constant_body Ast.Env.cst_quot]; rw kind; exact I].
 - destruct (nth_error (a :: args) 5) as [arg|] eqn:selected.
   + exfalso. apply incomplete. split; [lia|].
     assert (5 < S #|args|) by (change (5 < #|a :: args|); apply nth_error_Some; rw selected; discriminate). lia.
   + eapply template_generic_application_quot_short with (cb := trans_constant_body decl);
       [exact lookup|unfold template_quot_matched; cbn [trans_constant_body Ast.Env.cst_quot]; rw kind; reflexivity|exact selected|exact (quots _ _ lookup ltac:(cbn [trans_constant_body Ast.Env.cst_quot]; rw kind; discriminate))].
 - destruct (nth_error (a :: args) 4) as [arg|] eqn:selected.
   + exfalso. apply incomplete. split; [lia|].
     assert (4 < S #|args|) by (change (4 < #|a :: args|); apply nth_error_Some; rw selected; discriminate). lia.
   + eapply template_generic_application_quot_short with (cb := trans_constant_body decl);
       [exact lookup|unfold template_quot_matched; cbn [trans_constant_body Ast.Env.cst_quot]; rw kind; reflexivity|exact selected|exact (quots _ _ lookup ltac:(cbn [trans_constant_body Ast.Env.cst_quot]; rw kind; discriminate))].
Qed.

Lemma template_partial_endpoint_constant Γ c u decl
 (lookup : template_lookup declarations c = Some (Ast.Env.ConstantDecl (trans_constant_body decl)))
 (declared : declared_constant Σ c decl) (axiom : decl.(cst_body) = None) :
 template_partial_neutral_endpoint Γ (tConst c u).
Proof. exact (template_partial_endpoint_constant_in (trans_local Γ) c u decl lookup declared axiom). Qed.

(** An eliminator whose application step stops on every extension of its
    spine is an endpoint. *)
Lemma template_partial_endpoint_quot Γ c u decl k nodes
 (lookup : template_lookup declarations c = Some (Ast.Env.ConstantDecl (trans_constant_body decl)))
 (declared : declared_constant Σ c decl) (kind : decl.(cst_quot) = Some k)
 (stuck : forall extra, template_local_exec
   (TemplatePartial.p_application_step declarations universes (trans_local Γ) (Ast.tConst c u)
     (map (fun a => trans a.(aa_arg)) nodes ++ extra))
   (Some (Ast.mkApps (Ast.tConst c u) (map (fun a => trans a.(aa_arg)) nodes ++ extra)))) :
 template_partial_neutral_endpoint Γ (mkApps (tConst c u) nodes).
Proof.
 assert (bare : template_local_call (request_whnf (trans_local Γ) (Ast.tConst c u)) (Some (Ast.tConst c u))).
 { apply template_generic_whnf_axiom with (cb := trans_constant_body decl).
   - exact lookup.
   - change (option_map trans decl.(cst_body) = None).
     now rw (PCUICNormalComplete.quot_constant_body wfΣ declared kind). }
 split.
 - rw trans_mkApps. change (trans (tConst c u)) with (Ast.tConst c u).
   apply template_partial_constant_spine_stop; [exact bare|].
   specialize (stuck []). rw app_nil_r in stuck. exact stuck.
 - intros _ extra _. rw trans_mkApps AstUtils.mkApps_app. change (trans (tConst c u)) with (Ast.tConst c u).
   apply template_partial_constant_spine_stop; [exact bare|exact (stuck extra)].
Qed.

Lemma template_partial_endpoint_fix Γ ds idx args
 (bare : template_local_call (request_whnf (trans_local Γ) (trans (mkApps (tFix ds idx) args)))
   (Some (trans (mkApps (tFix ds idx) args)))) :
 template_partial_neutral_endpoint Γ (mkApps (tFix ds idx) args).
Proof.
 split; [exact bare|]. unfold PCUICNormalSyntax.isFixApp. rw head_mkApps. discriminate.
Qed.

(** A spine of one node on a value cannot be an eliminator completed by it:
    the eliminators are stuck on the matched node, whose extension is
    excluded by the certificate's head test. *)
Lemma template_spine_completes_nil t : ~ template_spine_completes t [].
Proof.
 unfold template_spine_completes. destruct (quot_kind_of Σ _) as [[]|]; cbn [length]; lia.
Qed.

(** The stuck eliminator cases of the endpoint theorem: the Template step
    reduces the matched node to itself and finds no [Quot.mk] spine, or the
    node is irrelevant and the step stops at once. Both lemmas and the
    tactics applying them serve the partial and the staged endpoint
    theorems, so the tactics take the lemma, applied to the environment
    facts of the caller, as an argument. *)
Lemma template_partial_endpoint_quot_stuck (constants : template_constants_translated Σ declarations)
  Γ c u decl k nodes node matched T
  (declared : declared_constant Σ c decl) (kind : decl.(cst_quot) = Some k)
  (index : match k with QuotLift => matched = 5 | QuotInd => matched = 4 | _ => False end)
  (selected : nth_error nodes matched = Some node)
  (typed : typing Σ Γ (mkApps (tConst c u) nodes) T)
  (blocked : quot_mk_spineb Σ node.(aa_arg) = false)
  (free : PCUICErasureDeterminism.spine_up_free node.(aa_arg) = true)
  (bare : template_local_call (request_whnf (trans_local Γ) (trans node.(aa_arg))) (Some (trans node.(aa_arg)))) :
  template_partial_neutral_endpoint Γ (mkApps (tConst c u) nodes).
Proof.
  destruct (ComputationalSoundness.annotated_mkApps_argument typed selected) as [argument sorted].
  pose proof (relevance := template_quot_relevance_typed wfΣ hInj hNorm k declared kind index typed selected argument sorted).
  pose proof (lookup := constants.1 c decl declared).
  assert (raw_selected : nth_error (map (fun a => trans a.(aa_arg)) nodes) matched = Some (trans node.(aa_arg))).
  { now rw nth_error_map selected. }
  apply (template_partial_endpoint_quot Γ c u decl k nodes lookup declared kind).
  intros extra.
  assert (selected' : nth_error (map (fun a => trans a.(aa_arg)) nodes ++ extra) matched = Some (trans node.(aa_arg))).
  { rw nth_error_app1; [apply nth_error_Some; rw raw_selected; discriminate|exact raw_selected]. }
  destruct (relevance_of_sort node.(aa_sdom)) eqn:rel.
  - eapply template_generic_application_quot_stuck with (cb := trans_constant_body decl) (matched := matched).
    + exact lookup.
    + unfold template_quot_matched. cbn [trans_constant_body Ast.Env.cst_quot]. rw kind. exact index.
    + exact selected'.
    + exact relevance.
    + exact bare.
    + exact (template_quot_mk_spine_none wfΣ constants _ free blocked).
    + exact (template_spine_selected_split _ _ _ selected').
    + exact (quots _ _ lookup ltac:(cbn [trans_constant_body Ast.Env.cst_quot]; rw kind; discriminate)).
  - eapply template_generic_application_quot_irrelevant with (cb := trans_constant_body decl) (matched := matched).
    + exact lookup.
    + unfold template_quot_matched. cbn [trans_constant_body Ast.Env.cst_quot]. rw kind. exact index.
    + exact selected'.
    + exact relevance.
    + exact (quots _ _ lookup ltac:(cbn [trans_constant_body Ast.Env.cst_quot]; rw kind; discriminate)).
Qed.

Lemma template_partial_endpoint_quot_irrelevant (constants : template_constants_translated Σ declarations)
  Γ c u decl k nodes node matched T Tq
  (declared : declared_constant Σ c decl) (kind : decl.(cst_quot) = Some k)
  (index : match k with QuotLift => matched = 5 | QuotInd => matched = 4 | _ => False end)
  (selected : nth_error nodes matched = Some node)
  (typed : typing Σ Γ (mkApps (tConst c u) nodes) T)
  (argument : typing Σ Γ node.(aa_arg) Tq) (irrelevant : is_irrelevant typing Σ Γ Tq) :
  template_partial_neutral_endpoint Γ (mkApps (tConst c u) nodes).
Proof.
  pose proof (relevance := template_typed_quot_relevance wfΣ hInj hNorm k declared kind index typed selected argument irrelevant).
  pose proof (lookup := constants.1 c decl declared).
  apply (template_partial_endpoint_quot Γ c u decl k nodes lookup declared kind).
  intros extra.
  eapply template_generic_application_quot_irrelevant with (cb := trans_constant_body decl) (matched := matched).
  - exact lookup.
  - unfold template_quot_matched. cbn [trans_constant_body Ast.Env.cst_quot]. rw kind. exact index.
  - rw nth_error_app1; [rw length_map; apply nth_error_Some; rw selected; discriminate|].
    now rw nth_error_map selected.
  - exact relevance.
  - exact (quots _ _ lookup ltac:(cbn [trans_constant_body Ast.Env.cst_quot]; rw kind; discriminate)).
Qed.

Lemma template_sorted_relevant {Γ A s} :
 typing Σ Γ A (tSort s) -> isSortRel s Relevant -> is_relevant typing Σ Γ A.
Proof. intros h r. exists s. split; [exact h|constructor; exact r]. Qed.

(** Relevance is a property of the term, not of the type chosen for it. *)
Lemma template_relevant_transfer {Γ t A B} :
 typing Σ Γ t A -> typing Σ Γ t B -> is_relevant typing Σ Γ A -> is_relevant typing Σ Γ B.
Proof.
 intros hA hB rA. destruct (annotated_typing_boundary (wfΣ := wfΣ) hB) as [s hs].
 destruct (relevance_of_sort s) eqn:er.
 - exact (template_sorted_relevant hs er).
 - exfalso. refine (PCUICNormalComplete.term_relevance_unique wfΣ hNorm hInj hA hB rA _).
   exists s. split; [exact hs|constructor; exact er].
Qed.

(** The head of a relevant application spine is relevant. *)
Lemma template_mkApps_head_relevant {Γ f args T F} :
 typing Σ Γ (mkApps f args) T -> is_relevant typing Σ Γ T ->
 typing Σ Γ f F -> is_relevant typing Σ Γ F.
Proof.
 induction args as [|a args ih] in f, T, F |- *; intros typed rel hf.
 - exact (template_relevant_transfer typed hf rel).
 - cbn [mkApps] in typed.
   destruct (TemplateConversionSimulations.TemplateConversionSpine.template_mkApps_components_typed typed) as [[G prefix] _].
   pose proof (ih _ _ _ typed rel prefix) as relG.
   exact (template_relevant_transfer (annotated_app_head prefix) hf
     (PCUICErasureNormalDeterminism.app_function_relevant wfΣ hNorm hInj prefix relG)).
Qed.

(** The scrutinee of a relevant projection is relevant. *)
Lemma template_projection_scrutinee_relevant {Γ p u pars s c A T} :
 typing Σ Γ (tProj p u pars s c) A -> is_relevant typing Σ Γ A ->
 typing Σ Γ c T -> is_relevant typing Σ Γ T.
Proof.
 intros typed rel hc.
 destruct (annotated_projection_inversion typed) as [md [id [cd [pd [_ [_ [scrutinee _]]]]]]].
 exact (template_relevant_transfer scrutinee hc
   (PCUICErasureNormalDeterminism.projection_record_relevant wfΣ hNorm hInj typed rel)).
Qed.

(** The scrutinee of a neutral match on a relevant inductive is relevant. *)
Lemma template_case_scrutinee_relevant {Γ ci p c brs U T mdecl idecl} :
 declared_inductive Σ ci.(ci_ind) mdecl idecl -> idecl.(ind_relevance) = Relevant ->
 typing Σ Γ (tCase ci p c brs) U -> typing Σ Γ c T -> is_relevant typing Σ Γ T.
Proof.
 intros d hrel ht hc.
 destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hdi [hp [hc' _]]]]]].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) hc') as [rI hI].
 pose proof d as dg. pose proof hdi as dg'.
 unshelve eapply declared_inductive_to_gen in dg, dg'; tea.
 destruct (PCUICGlobalEnv.declared_inductive_inj dg dg') as [-> ->].
 exact (template_relevant_transfer hc' hc (ComputationalSoundness.annotated_ind_is_relevant wfΣ hdi hrel hI)).
Qed.

Local Ltac quot_stuck_endpoint stuck typed cert IH ready :=
 lazymatch goal with
 | d : declared_constant _ ?c ?decl, e : cst_quot ?decl = Some ?k,
   blocked : quot_mk_spineb _ (aa_arg ?node) = false
   |- template_partial_neutral_endpoint ?Γ (mkApps (tConst ?c ?ui) ?nodes) =>
   let m := lazymatch k with QuotLift => constr:(5) | QuotInd => constr:(4) end in
   let bound := lazymatch k with QuotLift => constr:(7) | QuotInd => constr:(6) end in
   let child_ready := fresh "child_ready" in
   assert (child_ready : template_partial_endpoint_guards (certified_derivation_size _ cert));
   [eapply template_partial_endpoint_guards_weaken; [|exact ready];
    change (certified_derivation_size _ cert <= S (bound + certified_derivation_size _ cert)); lia|];
   let argument := fresh "argument" in
   let sorted := fresh "sorted" in
   destruct (ComputationalSoundness.annotated_mkApps_argument typed (n := m) (a := node) eq_refl)
     as [argument sorted];
   exact (stuck Γ c ui decl k nodes node m _ d e eq_refl eq_refl typed blocked
     (template_certified_suf _ cert) (proj1 (IH child_ready _ argument
       (template_sorted_relevant sorted
         (PCUICErasureMismatch.quot_lift_argument_relevant wfΣ hNorm hInj d e typed)))))
 end.

Local Ltac quot_irrelevant_endpoint irrelevant typed :=
 lazymatch goal with
 | d : declared_constant _ ?c ?decl, e : cst_quot ?decl = Some ?k,
   argument : typing _ _ (aa_arg ?node) ?Tq, proof : is_irrelevant _ _ _ ?Tq
   |- template_partial_neutral_endpoint ?Γ (mkApps (tConst ?c ?ui) ?nodes) =>
   let m := lazymatch k with QuotLift => constr:(5) | QuotInd => constr:(4) end in
   exact (irrelevant Γ c ui decl k nodes node m _ _ d e eq_refl eq_refl typed argument proof)
 end.

(** A neutral at a relevant type. Relevance excludes the [Quot.ind] spine
    stuck on a non-principal [Quot.mk] node, which the Template step, blind
    to annotations, reduces: such a spine is a proof
    ([quot_ind_relevant_absurd]). *)
Definition template_partial_neutral_endpoint_statement j (cert : C.certified_derivation Σ j) : Prop :=
 match j as j0 return C.certified_derivation Σ j0 -> Prop with
 | C.nj_whne Γ t => fun cert => template_partial_endpoint_guards (csize cert) ->
     forall T, typing Σ Γ t T -> is_relevant typing Σ Γ T -> template_partial_neutral_endpoint Γ t
 | _ => fun _ => True
 end cert.

Theorem template_partial_certified_neutral_endpoint j (cert : C.certified_derivation Σ j) :
 template_partial_neutral_endpoint_statement j cert.
Proof.
 induction cert; cbn [template_partial_neutral_endpoint_statement] in *; try exact I.
 - intros ready T typed hr. clear ready. apply template_partial_endpoint_ordinary; [exact I|].
   destruct (nth_error Γ i) as [decl|] eqn:selected; [|discriminate e].
   cbn in e. injection e as empty.
   apply template_generic_whnf_assumption with (d := trans_decl decl).
   + unfold trans_local. now rw nth_error_map selected.
   + change (option_map trans decl.(decl_body) = None). now rw empty.
 - intros ready T typed hr. exact (template_partial_endpoint_constant Γ c u decl (template_declared_constant wfΣ translated c decl d) d e).
 - intros ready T typed hr.
   destruct (inversion_App_parts typed) as [domain [codomain [function argument]]].
   assert (child_ready : template_partial_endpoint_guards (csize cert)).
   { eapply template_partial_endpoint_guards_weaken; [|exact ready].
     change (csize cert <= S (csize cert)). lia. }
   destruct (IHcert child_ready _ (annotated_app_head typed)
     (PCUICErasureNormalDeterminism.app_function_relevant wfΣ hNorm hInj typed hr)) as [bare spine].
   change (template_partial_neutral_endpoint Γ (mkApps f [mk_app_annot na sA sB A B a])).
   unfold template_partial_neutral_endpoint. rw trans_mkApps. cbn [map aa_arg]. split.
   + apply (spine e [trans a]). intro completes.
     match goal with plain : quot_eliminator_headb _ _ = false |- _ =>
       exact (template_spine_completes_nil _ (template_spine_completes_app na sA sB A B f a [] plain completes)) end.
   + intros nonfix args incomplete. rw AstUtils.mkApps_app. apply (spine e (trans a :: args)).
     intro completes. apply incomplete.
     match goal with plain : quot_eliminator_headb _ _ = false |- _ =>
       exact (template_spine_completes_app na sA sB A B f a args plain completes) end.
 - intros ready U typed hr. apply template_partial_endpoint_ordinary; [exact I|].
   assert (child_ready : template_partial_endpoint_guards (csize cert)).
   { eapply template_partial_endpoint_guards_weaken; [|exact ready].
     change (csize cert <= S (csize cert)). lia. }
   pose proof (bare := proj1 (IHcert child_ready T t (template_case_scrutinee_relevant d e typed t))).
   destruct (template_declared_inductive wfΣ translated d)
     as [rawmd [rawid [[block raw] lookup]]].
   apply template_generic_whnf_case.
   pose proof (shape := template_certified_neutral_type_head _ _ cert).
   unfold template_supported_type_head in shape.
   destruct (AstUtils.decompose_app (trans c)) as [h args] eqn:parts.
   eapply template_generic_case_stuck; [exact lookup| |exact bare|exact parts|].
   + rw (template_translated_relevance _ _ _ _ _ _ raw). exact e.
   + destruct h; try contradiction; exact I.
 - intros ready T typed hr. apply template_partial_endpoint_ordinary; [exact I|].
   pose proof (compared := ready _ _ _ _ _ _ cert1 cert2
     ltac:(change (csize cert1 + csize cert2 < S (csize cert1 + csize cert2 + csize cert3)); lia)).
   pose proof (run := template_partial_certified_singleton wfΣ translated Γ ci p c brs d _
     (trans (tCase ci p c brs)) compared
     ltac:(intro accepted; unfold normal_case_guard in e; congruence)).
   unfold normal_case_guard in e. now rw e in run.
 - intros ready T typed hr. subst brs. apply template_partial_endpoint_ordinary; [exact I|].
   destruct (template_declared_inductive wfΣ translated d)
     as [rawmd [rawid [[block raw] lookup]]].
   apply template_generic_whnf_case.
   unfold TemplatePartial.p_case_step.
   cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
   rw lookup (template_translated_relevance _ _ _ _ _ _ raw) e.
   assert (empty : rawid.(Ast.Env.ind_ctors) = []).
   { rw (template_translated_inductive_constructors _ _ _ _ _ _ raw) e0. reflexivity. }
   rw empty. template_local_constructor.
 - intros ready T typed hr. apply template_partial_endpoint_ordinary; [exact I|].
   destruct (annotated_projection_inversion typed)
     as [md [id [cd [pd [declared [cu [scrutinee rest]]]]]]].
   assert (child_ready : template_partial_endpoint_guards (csize cert)).
   { eapply template_partial_endpoint_guards_weaken; [|exact ready].
     change (csize cert <= S (csize cert)). lia. }
   pose proof (bare := proj1 (IHcert child_ready _ scrutinee
     (PCUICErasureNormalDeterminism.projection_record_relevant wfΣ hNorm hInj typed hr))).
   eapply template_generic_whnf_projection; [exact bare|].
   pose proof (shape := template_certified_neutral_type_head _ _ cert).
   unfold template_supported_type_head in shape.
   destruct (AstUtils.decompose_app (trans c)) as [h args] eqn:parts.
   eapply template_generic_projection_stuck; [exact parts|].
   destruct h; try contradiction; exact I.
 - intros ready T typed hr.
   change (template_partial_neutral_endpoint Γ (mkApps (tFix mfix idx) [])).
   apply template_partial_endpoint_fix. apply template_generic_whnf_leaf. exact I.
 - intros ready T typed hr. apply template_partial_endpoint_fix. rw trans_mkApps.
   apply template_partial_fix_spine_stop.
   apply template_generic_application_fix_short with (rarg := narg) (value := trans fn).
   + rw trans_unfold_fix e. reflexivity.
   + rw -map_map nth_error_map e0. reflexivity.
 - intros ready T typed hr.
   change (template_partial_endpoint_guards (S (csize cert))) in ready.
   destruct (nth_error args narg) as [annot|] eqn:selected.
   2: { rw nth_error_map selected in e0. discriminate e0. }
   rw nth_error_map selected in e0. injection e0 as <-.
   destruct (ComputationalSoundness.annotated_mkApps_argument typed selected) as [argument sorted].
   pose proof (relevance := template_fix_relevance_typed wfΣ hInj hNorm typed e selected argument sorted).
   assert (child_ready : template_partial_endpoint_guards (csize cert)).
   { eapply template_partial_endpoint_guards_weaken; [|exact ready].
     change (csize cert <= S (csize cert)). lia. }
   apply template_partial_endpoint_fix. rw trans_mkApps. apply template_partial_fix_spine_stop.
   assert (raw_selected : nth_error (map (fun a => trans a.(aa_arg)) args) narg = Some (trans annot.(aa_arg))).
   { now rw nth_error_map selected. }
   destruct (relevance_of_sort annot.(aa_sdom)) eqn:sort_rel.
   + pose proof (bare := proj1 (IHcert child_ready _ argument (template_sorted_relevant sorted sort_rel))).
     pose proof (shape := template_certified_neutral_type_head _ _ cert).
     unfold template_supported_type_head in shape.
     destruct (AstUtils.decompose_app (trans annot.(aa_arg))) as [h fields] eqn:parts.
     rw parts in shape. cbn [fst] in shape.
     assert (blocked : template_local_exec
       (TemplatePartial.p_application_step declarations universes (trans_local Γ)
         (Ast.tFix (map template_erased_definition mfix) idx)
         (map (fun a => trans a.(aa_arg)) args))
       (Some (Ast.mkApps (Ast.tFix (map template_erased_definition mfix) idx)
         (firstn narg (map (fun a => trans a.(aa_arg)) args) ++ trans annot.(aa_arg) ::
           skipn (S narg) (map (fun a => trans a.(aa_arg)) args))))).
     { eapply template_generic_application_fix_stuck.
       - rw trans_unfold_fix e. reflexivity.
       - exact raw_selected.
       - exact relevance.
       - exact bare.
       - exact parts.
       - destruct h; try contradiction; exact I. }
     rw -(template_spine_selected_split _ _ _ raw_selected) in blocked. exact blocked.
   + eapply template_generic_application_fix_irrelevant; [|exact raw_selected|exact relevance].
     rw trans_unfold_fix e. reflexivity.
 - intros ready T typed hr. apply template_partial_endpoint_fix. rw trans_mkApps.
   apply template_partial_fix_spine_stop.
   eapply template_generic_application_fix_irrelevant.
   + rw trans_unfold_fix e. reflexivity.
   + now rw nth_error_map e0.
   + exact (template_typed_fix_relevance wfΣ hInj hNorm typed e e0 t i).
 (** The eliminators stuck on their matched node: the Template step reduces
     that node to itself and finds no [Quot.mk] spine, or finds it irrelevant. *)
 - intros ready T typed hr. quot_stuck_endpoint (template_partial_endpoint_quot_stuck (template_constants_of_translation wfΣ translated)) typed cert IHcert ready.
 - intros ready T typed hr. quot_irrelevant_endpoint (template_partial_endpoint_quot_irrelevant (template_constants_of_translation wfΣ translated)) typed.
 - intros ready T typed hr. exfalso.
   refine (PCUICErasureNormalDeterminism.quot_ind_relevant_absurd wfΣ hNorm hInj _ _ typed hr); eassumption.
 - intros ready T typed hr. quot_irrelevant_endpoint (template_partial_endpoint_quot_irrelevant (template_constants_of_translation wfΣ translated)) typed.
Qed.

(** A typed arity is a relevant type (the sorted twin of
    [PCUICErasureNormalDeterminism.arity_relevant], which needs no head
    injectivity). *)
Lemma template_arity_relevant B : forall Γ s sT, arity_concl B = Some s ->
 typing Σ Γ B (tSort sT) -> is_relevant typing Σ Γ B.
Proof.
 induction B; intros Γ s0 sT hc hT; try discriminate hc.
 - match goal with |- is_relevant _ _ _ (tSort ?u) =>
     exists (Sort.super u); split;
     [exact (type_Sort _ _ _ (typing_wf_local hT) (PCUICWfUniverses.typing_sort_wf wfΣ hT))
     |constructor; destruct u; reflexivity] end.
 - cbn [arity_concl] in hc.
   pose proof (hB := PCUICTelescopeWf.inversion_Prod_codom hT).
   pose proof (hj := ComputationalSoundness.inversion_Prod_dom hT).
   destruct (IHB2 _ _ _ hc hB) as [S [hS [rS]]].
   match goal with |- is_relevant _ _ _ (tProd _ ?u ?v _ _) =>
     exists (Sort.sort_of_product u v) end. split.
   + eapply type_Prod; eassumption.
   + constructor. cbn in rS |- *.
     rw PCUICErasureNormalDeterminism.relevance_sort_of_product. rw -rS. symmetry.
     exact (PCUICChainCollapse.chain_sort_relevance wfΣ hNorm hInj
       (PCUICConversionChain.chain_nil _ _ _) hS hB).
Qed.

Theorem template_partial_certified_whnf_endpoint Γ t (normal : C.whnf Σ Γ t)
 (ready : template_partial_endpoint_guards (S (csize normal))) T
 (typed : typing Σ Γ t T) (relevant : is_relevant typing Σ Γ T) :
 template_local_call (request_whnf (trans_local Γ) (trans t)) (Some (trans t)).
Proof.
 (* An arity lift erases to its function, whose certificate is the premise
    of the lift's (TO_REVIEW notes 89 and 94): induction on the size. *)
 pose proof (le_n (csize normal)) as bound. revert bound.
 generalize (csize normal) at 2. intros n bound.
 revert Γ t normal bound ready T typed relevant.
 induction n as [n later] using lt_wf_ind. intros Γ t normal bound ready T typed relevant.
 depelim normal.
 all: try solve [apply template_generic_whnf_leaf; exact I].
 all: try solve [match goal with |- context [trans (tPrim ?q)] => destruct q as [? []] end; apply template_generic_whnf_leaf; exact I].
 - assert (child_ready : template_partial_endpoint_guards (csize normal)).
   { eapply template_partial_endpoint_guards_weaken; [|exact ready].
     change (csize normal <= S (S (csize normal))). lia. }
   exact (proj1 (template_partial_certified_neutral_endpoint _ normal child_ready T typed relevant)).
 - apply template_generic_whnf_atomic_spine. exact I.
 - apply template_generic_whnf_atomic_spine. exact I.
 - rw trans_mkApps. apply template_generic_whnf_atomic_spine. exact I.
 (** A lift translates to its code, which is typed at a sort and so relevant. *)
 - change (trans (tUp s s' A)) with (trans A).
   assert (child_ready : template_partial_endpoint_guards (csize normal)).
   { eapply template_partial_endpoint_guards_weaken; [|exact ready].
     change (csize normal <= S (S (csize normal))). lia. }
   pose proof (code := PCUICErasureNormalDeterminism.up_code_typing typed).
   exact (proj1 (template_partial_certified_neutral_endpoint _ normal child_ready _ code
     (PCUICErasureNormalDeterminism.sort_relevant wfΣ code))).
 - change (trans (tUp s s' (tInd i u args))) with (trans (tInd i u args)).
   cbn [trans]. rw ?trans_mkApps. apply template_generic_whnf_atomic_spine. exact I.
 - change (trans (tUpA T s' f)) with (trans f).
   destruct (ComputationalSoundness.inversion_tUpA_parts typed)
     as (na & sA & sB & A & B & s & sT & sU & -> & hf & hT & hc & _).
   refine (later (csize normal) _ Γ f normal (le_n _) _ _ hf
     (template_arity_relevant (tProd na sA sB A B) _ _ _ hc hT)).
   + change (S (csize normal) <= n) in bound. lia.
   + eapply template_partial_endpoint_guards_weaken; [|exact ready].
     change (S (csize normal) <= S (S (csize normal))). lia.
 (** An inductive coercion translates to its body, typed at the inductive,
     which is relevant since the coercion is (note 201.29). *)
 - match goal with |- template_local_call (request_whnf _ (trans (tUpI ?i ?u ?u' ?a ?b))) _ =>
     change (trans (tUpI i u u' a b)) with (trans b) end.
   destruct (PCUICAlphaAdmissible.inversion_tUpI typed)
     as (md0 & id0 & cv & s0 & hd0 & hv0 & cu & cu' & hcv & hb & hargs & hT & hU).
   assert (rel' : is_relevant typing Σ Γ (tInd i u args)).
   { destruct (ind_relevance id0) eqn:er.
     - destruct (annotated_typing_boundary (wfΣ := wfΣ) hb) as [sb tb].
       exact (PCUICComputationalNormalSound.ComputationalSoundness.annotated_ind_is_relevant wfΣ hd0 er tb).
     - exfalso. exact (PCUICNormalComplete.term_relevance_unique wfΣ hNorm hInj typed hU relevant
         (PCUICComputationalNormalSound.ComputationalSoundness.annotated_ind_is_irrelevant wfΣ hd0 er hT)). }
   refine (later (csize normal) _ Γ _ normal (le_n _) _ _ hb rel').
   + change (S (csize normal) <= n) in bound. lia.
   + eapply template_partial_endpoint_guards_weaken; [|exact ready].
     change (S (csize normal) <= S (S (csize normal))). lia.
Qed.

End Endpoints.

(** The same tactics, for the staged endpoint theorem. *)
Ltac quot_stuck_endpoint stuck typed cert IH ready wf norm inj :=
 lazymatch goal with
 | d : declared_constant _ ?c ?decl, e : cst_quot ?decl = Some ?k,
   blocked : quot_mk_spineb _ (aa_arg ?node) = false
   |- template_partial_neutral_endpoint ?Γ (mkApps (tConst ?c ?ui) ?nodes) =>
   let m := lazymatch k with QuotLift => constr:(5) | QuotInd => constr:(4) end in
   let bound := lazymatch k with QuotLift => constr:(7) | QuotInd => constr:(6) end in
   let child_ready := fresh "child_ready" in
   assert (child_ready : template_partial_endpoint_guards (certified_derivation_size _ cert));
   [eapply template_partial_endpoint_guards_weaken; [|exact ready];
    change (certified_derivation_size _ cert <= S (bound + certified_derivation_size _ cert)); lia|];
   let argument := fresh "argument" in
   let sorted := fresh "sorted" in
   destruct (ComputationalSoundness.annotated_mkApps_argument typed (n := m) (a := node) eq_refl)
     as [argument sorted];
   exact (stuck Γ c ui decl k nodes node m _ d e eq_refl eq_refl typed blocked
     (template_certified_suf _ cert) (proj1 (IH child_ready _ argument
       (template_sorted_relevant sorted
         (PCUICErasureMismatch.quot_lift_argument_relevant wf norm inj d e typed)))))
 end.

Ltac quot_irrelevant_endpoint irrelevant typed :=
 lazymatch goal with
 | d : declared_constant _ ?c ?decl, e : cst_quot ?decl = Some ?k,
   argument : typing _ _ (aa_arg ?node) ?Tq, proof : is_irrelevant _ _ _ ?Tq
   |- template_partial_neutral_endpoint ?Γ (mkApps (tConst ?c ?ui) ?nodes) =>
   let m := lazymatch k with QuotLift => constr:(5) | QuotInd => constr:(4) end in
   exact (irrelevant Γ c ui decl k nodes node m _ _ d e eq_refl eq_refl typed argument proof)
 end.


End TemplateConversionPartialEndpoint.

(** * [TemplateConversionPartialIota] *)
From MetaRocq.PCUIC Require PCUICCtxInst PCUICUnivSubst PCUICBranchInstantiation.
From MetaRocq.SafeChecker Require TemplateCheckCompleteness.
Module TemplateConversionPartialIota.
Arguments existT {A P}.
(** Relevant iota follows translated constructor and branch metadata. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCases PCUICGlobalEnv PCUICAnnotatedSpine PCUICAlphaAdmissible PCUICEquality PCUICCtxInst PCUICUnivSubst PCUICBranchInstantiation.
Import PCUICNormalInjectivity PCUICComputationalNormalSound PCUICNormalSound.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionCase TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionPartial TemplateConversionPartialGraph TemplateConversionPartialReduction TemplateConversionPartialSimulation TemplateConversionFoundations.TemplateConversionTranslation TemplateCheckCompleteness PartialFixpoint TemplateConversionVerdicts.TemplateConversionLocalModel.
Import Partial PFix.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Iota.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations} (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).
Context `{model : template_local_model declarations universes}.

Lemma template_partial_iota Γ ci p c brs md id cd br k inst args result
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (relevant : id.(ind_relevance) = Relevant)
 (constructor : nth_error id.(ind_ctors) k = Some cd)
 (branch : nth_error brs k = Some br)
 (shape : eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd))
 (consistent : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
 (parameters : ctx_inst (typing Σ) Γ p.(pparams) (List.rev (subst_instance p.(puinst) md.(ind_params))))
 (arity : #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat)
 (instances : template_masked_leq universes ci.(ci_ind) inst p.(puinst) = Some true)
 (exposed : template_local_call (request_whnf (trans_local Γ) (trans c))
   (Some (trans (tConstruct ci.(ci_ind) k inst args))))
 (reduced : template_local_call (request_whnf (trans_local Γ) (trans (iota_red ci.(ci_npar) p args br))) result) :
 template_local_call (request_whnf (trans_local Γ) (trans (tCase ci p c brs))) result.
Proof.
 destruct (template_declared_inductive wfΣ translated declared) as [rawmd [rawid [[block raw] lookup]]].
 apply template_generic_whnf_case.
 unfold TemplatePartial.p_case_step.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw lookup (template_translated_relevance _ _ _ _ _ _ raw) relevant.
 eapply template_generic_bind; [apply template_generic_head; exact exposed|].
 cbn [trans]. rw (AstUtils.decompose_app_mkApps (Ast.tConstruct _ _ _) _ eq_refl).
 cbn [template_erased_predicate]. rw ReflectEq.eqb_refl.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw instances nth_error_map branch /=.
 rw (template_translated_inductive_constructors _ _ _ _ _ _ raw) nth_error_map constructor /=.
 rw (template_fields_context_branch _ _ _ _ _ _ block consistent parameters shape) -map_skipn.
 destruct (template_iota_substitution ci.(ci_npar) p br args arity) as [values [computed reduct]].
 rw computed /= reduct. apply template_generic_head. exact reduced.
Qed.

Theorem template_partial_typed_iota
 {Γ ci p brs md id br k inst args T} result
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (relevant : id.(ind_relevance) = Relevant)
 (branch : nth_error brs k = Some br)
 (arity : #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat)
 (typed : typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k inst args) brs) T)
 (instances : template_masked_leq universes ci.(ci_ind) inst p.(puinst) = Some true)
 (reduced : template_local_call (request_whnf (trans_local Γ) (trans (iota_red ci.(ci_npar) p args br))) result) :
 template_local_call (request_whnf (trans_local Γ)
   (trans (tCase ci p (tConstruct ci.(ci_ind) k inst args) brs))) result.
Proof.
 destruct (ComputationalSoundness.annotated_case_parts typed)
   as [ps [md0 [id0 [actual [returned [scrutinee [side branches]]]]]]].
 assert (same : md0 = md /\ id0 = id).
 { pose proof actual as left. pose proof declared as right.
   unshelve eapply declared_inductive_to_gen in left; tea.
   unshelve eapply declared_inductive_to_gen in right; tea.
   exact (declared_inductive_inj right left). }
 destruct same as [-> ->].
 destruct (inversion_tConstruct_decl scrutinee) as [md0 [id0 [cd [constructor consistent0]]]].
 assert (same : md0 = md /\ id0 = id).
 { pose proof (proj1 constructor) as left. pose proof declared as right.
   unshelve eapply declared_inductive_to_gen in left; tea.
   unshelve eapply declared_inductive_to_gen in right; tea.
   exact (declared_inductive_inj right left). }
 destruct same as [-> ->].
 pose proof (parameters := template_case_parameters wfΣ declared side).
 assert (consistent : consistent_instance_ext Σ md.(ind_universes) p.(puinst)).
 { destruct side. assumption. }
 destruct branches as [size branches].
 pose proof (shape := (All2i_nth_error branches (proj2 constructor) branch).1).
 eapply template_partial_iota; [exact declared|exact relevant|exact (proj2 constructor)|exact branch|
   exact shape|exact consistent|exact parameters|exact arity|exact instances| |exact reduced].
 apply template_partial_simulate_constructor.
Qed.
End Iota.
End TemplateConversionPartialIota.

(** * [TemplateConversionPartialHeadProgress] *)
From MetaRocq.SafeChecker Require TemplateCheckCompleteness.
From MetaRocq.PCUIC.Conversion Require PCUICFixArgumentRelevance.
From MetaRocq.PCUIC.Conversion Require PCUICCovariantPushCore PCUICUpInjectivityCasePush PCUICErasureSimulation.
From MetaRocq.SafeChecker Require PCUICCertifiedHeadComputation TemplateConversionDeltaHeightSoundness.
Module TemplateConversionPartialHeadProgress.
Arguments existT {A P}.
(** Runtime progress rules for the shared certificate order.

    The premise [earlier] is the induction hypothesis for strictly smaller
    tasks, not a global termination assumption. In particular singleton
    guards use exactly the two certificates retained by their caller. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICAstUtils PCUICAnnotatedSpine PCUICAnnotatedProjection PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICWfUniverses.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalSound PCUICComputationalNormalSound PCUICNormalComplete.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionContexts PCUICCertifiedComparisonOrder TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionHeadRanks.TemplateConversionHeadOrder TemplateConversionComparisonRanks.TemplateConversionSingletonProgress TemplateConversionHeadRanks.TemplateConversionReaderPlan TemplateConversionHeadRanks.TemplateConversionHeadProgress TemplateConversionHeadRanks.TemplateConversionFixProgress TemplateConversionFoundations.TemplateConversionHeadReduction TemplateConversionFoundations.TemplateConversionEnvironment PCUICFixArgumentRelevance TemplateConversionSimulations.TemplateConversionSpine TemplateConversionVerdicts.TemplateConversionWhnfApplication TemplateConversionHeadRanks.TemplateConversionCongruenceProgress TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionApplication TemplateCheckCompleteness TemplateConversionComparisonRanks.TemplateConversionRankProgress TemplateConversionPartial TemplateConversionPartialGraph TemplateConversionPartialCongruence TemplateConversionPartialEndpoint TemplateConversionPartialOrder TemplateConversionPartialReduction TemplateConversionPartialPrefixes TemplateConversionPartialSimulation TemplateConversionPartialIota TemplateConversionPartialSingleton PartialFixpoint TemplateConversionVerdicts.TemplateConversionLocalModel.
Import Partial PFix.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Progress.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ) (hUp : PCUICUpInjectivityStatement.UpInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation csize c := (certified_derivation_size _ c).
Local Abbreviation universes := (template_universes Σ).
Context `{model : template_local_model declarations universes}.
Context (quots : template_quot_complete declarations universes).

Local Notation below := (template_cov_below declarations universes).

Lemma template_universes_masked_refl ind u : template_masked_leq universes ind u u = Some true.
Proof.
  assert (cmp : universes.(template_instance_compare) u u = Some true).
  { unfold template_universes, template_environment_universes, template_prepared_universes.
    cbn [template_instance_compare]. f_equal. clear. induction u as [|l u IH]; [reflexivity|].
    cbn [forallb2]. rewrite IH andb_true_r.
    destruct (UniversesDec.prepared_universe_eq_dec _ _ _) as [|n]; [reflexivity|].
    exfalso. apply n. reflexivity. }
  unfold template_masked_leq. destruct template_cov_mask.
  - apply template_prepared_variance_leq_of_eq. exact cmp.
  - unfold template_masked_compare. destruct template_instance_mask as [v|]; [|exact cmp].
    replace (template_blend_instance v u u) with u; [exact cmp|].
    clear. induction u as [|l u ih] in v |- *; [now destruct v as [|[] v]|].
    destruct v as [|[] v]; cbn; try reflexivity; now rewrite <- ih.
Qed.

(** A context below a translated one (note 201.39): same names, types and
    let-bodies below. The irrelevant singleton guard of an input runs in
    the fields context computed from the input's own predicate. *)
Definition template_ctx_below (G D : Ast.Env.context) : Prop :=
 Forall2 (fun d e : Ast.Env.context_decl => d.(TemplateBasicAst.decl_name) = e.(TemplateBasicAst.decl_name) /\
   template_cov_below declarations universes d.(TemplateBasicAst.decl_type) e.(TemplateBasicAst.decl_type) /\
   match d.(TemplateBasicAst.decl_body), e.(TemplateBasicAst.decl_body) with
   | Some b, Some b' => template_cov_below declarations universes b b'
   | None, None => True | _, _ => False end) G D.

Lemma template_ctx_below_refl G : template_ctx_below G G.
Proof.
 induction G as [|d G IH]; constructor; [|exact IH].
 split; [reflexivity|]. split; [apply template_cov_below_refl, template_universes_masked_refl|].
 destruct (TemplateBasicAst.decl_body d); [apply template_cov_below_refl, template_universes_masked_refl|exact I].
Qed.

(** The head evaluator makes head tasks and singleton type comparisons.
    Value comparison requests belong to the comparison part of the induction.
    The Template input of a task is any term below the translation of the
    task's subject (note 201.38, items 1 and 5), and it runs in any context
    below the translation of the task's context (note 201.51, option a). *)
Definition template_partial_head_call_progress (task : template_task (Σ := Σ)) : Prop :=
 match task with
 | task_head Γ t h => forall Γ', template_ctx_below Γ' (trans_local Γ) ->
   forall A w, typing Σ Γ t A -> is_relevant typing Σ Γ A ->
   template_cov_below declarations universes w (trans t) ->
   exists r, template_local_call (request_whnf Γ' w) (Some r) /\
     template_cov_below declarations universes r (trans h.(head_task_end))
 | task_types Γ A B s h => forall Γ' wA wB,
   template_ctx_below Γ' (trans_local Γ) ->
   template_cov_below declarations universes wA (trans A) ->
   template_cov_below declarations universes wB (trans B) ->
   template_local_call (request_compare Γ' (Ast.tSort Sort.type0) (Sort.super Sort.type0) wA wB)
     (Some (normal_form_eqb Σ h.(type_task_left_form) h.(type_task_right_form)))
 | task_values _ _ _ _ _ _ => True
 end.

(** Every input below [v] evaluates to a result below [e]. *)
Definition template_cov_ready Γ' v e : Prop :=
 forall w, below w v -> exists r, template_local_call (request_whnf Γ' w) (Some r) /\ below r e.

(** Ready in every context below the translation of [Γ] (note 201.51). *)
Definition template_cov_ready_at Γ v e : Prop :=
 forall Γ', template_ctx_below Γ' (trans_local Γ) -> template_cov_ready Γ' v e.

Lemma template_cov_ready_at_here Γ v e :
 template_cov_ready_at Γ v e -> template_cov_ready (trans_local Γ) v e.
Proof. intro ready. apply ready, template_ctx_below_refl. Qed.

Lemma template_head_progress_ready Γ t h :
 template_partial_head_call_progress (task_head Γ t h) ->
 forall A, typing Σ Γ t A -> is_relevant typing Σ Γ A ->
 template_cov_ready_at Γ (trans t) (trans h.(head_task_end)).
Proof. intros ready A typed rel Γ' hΓ w related. exact (ready Γ' hΓ A w typed rel related). Qed.

Lemma template_head_progress_of_ready Γ t h :
 (forall A, typing Σ Γ t A -> is_relevant typing Σ Γ A ->
  template_cov_ready_at Γ (trans t) (trans h.(head_task_end))) ->
 template_partial_head_call_progress (task_head Γ t h).
Proof. intros ready Γ' hΓ A w typed rel related. exact (ready A typed rel Γ' hΓ w related). Qed.

(** The translation itself is an input. *)
Lemma template_cov_ready_exact Γ' v e :
 template_cov_ready Γ' v e ->
 exists r, template_local_call (request_whnf Γ' v) (Some r) /\ below r e.
Proof. intro ready. apply ready, template_cov_below_refl, template_universes_masked_refl. Qed.

Lemma template_types_progress_exact Γ A B s h :
 template_partial_head_call_progress (task_types Γ A B s h) ->
 template_local_call (request_compare (trans_local Γ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (trans A) (trans B))
   (Some (normal_form_eqb Σ h.(type_task_left_form) h.(type_task_right_form))).
Proof.
 intro ready. apply ready; [apply template_ctx_below_refl|..];
   apply template_cov_below_refl, template_universes_masked_refl.
Qed.

Ltac singleton_path lookup metadata d rawid eiw hmotw hbrw guard_w :=
 apply template_generic_whnf_case;
 unfold TemplatePartial.p_case_step;
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind];
 rw lookup (template_translated_relevance _ _ _ _ _ _ metadata) d.(PCUICDeepNormal.ic_relevance)
   (template_translated_inductive_constructors _ _ _ _ _ _ metadata)
   d.(PCUICDeepNormal.ic_one_constructor) (TemplateConversionAgreements.TemplateConversionSingleton.template_singleton_permission d rawid metadata);
 rewrite -eiw;
 cbn [map TemplatePartial.action_bind TemplatePartial.lift_option orec_bind];
 rewrite hmotw;
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind];
 rewrite hbrw;
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind];
 eapply template_generic_bind; [apply template_generic_compare; exact guard_w|];
 rw TemplateConversionAgreements.TemplateConversionSingleton.template_constructor_proof_fields.

(** The irrelevant singleton guard of an input below the translation of a
    match (note 201.41): the block is irrelevant, so the input's predicate
    is related by the congruence and the guard runs on operands below the
    translated ones, with a fields context related to the translated one. *)
Lemma template_cov_singleton_ready Γ ci p c brs T
 (d : PCUICDeepNormal.irrelevant_case_data Σ Γ ci p c brs)
 (typed : typing Σ Γ (tCase ci p c brs) T) guard e
 (compared : forall Γ' wA wB, template_ctx_below Γ' (trans_local (PCUICDeepNormal.ic_context d)) ->
   below wA (trans (PCUICDeepNormal.ic_left d)) -> below wB (trans (PCUICDeepNormal.ic_right d)) ->
   template_local_call (request_compare Γ' (Ast.tSort Sort.type0) (Sort.super Sort.type0) wA wB) (Some guard))
 (continued : constructor_fields_are_proofs d.(PCUICDeepNormal.ic_cdecl) && guard = true ->
   template_cov_ready_at Γ (trans (PCUICDeepNormal.ic_reduct d)) e) :
 template_cov_ready_at Γ (trans (tCase ci p c brs))
   (if constructor_fields_are_proofs d.(PCUICDeepNormal.ic_cdecl) && guard then e else trans (tCase ci p c brs)).
Proof.
 intros Γ' hΓ w rel.
 destruct (template_declared_inductive wfΣ translated d.(PCUICDeepNormal.ic_declared))
   as [rawmd [rawid [[block metadata] lookup]]].
 pose proof (raw_branches := f_equal (map template_erased_branch) d.(PCUICDeepNormal.ic_one_branch)).
 assert (plain : template_cov_case_block declarations universes ci.(ci_ind) = false).
 { unfold template_cov_case_block. rewrite lookup (template_translated_relevance _ _ _ _ _ _ metadata)
     d.(PCUICDeepNormal.ic_relevance). apply andb_false_r. }
 change (trans (tCase ci p c brs)) with
   (Ast.tCase ci (template_erased_predicate p) (trans c) (map template_erased_branch brs)) in rel |- *.
 inversion rel as [| | | | | | | | ci0 pw pt cw ct brsw brst hp hc hb | | | | | ha]; subst; [|discriminate].
 inversion hp as [pw0 pt0 cb|pw0 pt0 _ hu hpp hi hctx hret]; subst; [congruence|].
 cbn [template_erased_predicate Ast.pinvert Ast.pparams Ast.puinst Ast.pcontext Ast.preturn] in *.
 inversion hi as [ixw ixt hix eiw eit|]; subst.
 rewrite raw_branches in hb.
 inversion hb as [|brw brt brsw' brst' [ebr hbr] hnil]; subst.
 inversion hnil; subst.
 cbn [template_erased_branch Ast.bcontext Ast.bbody] in ebr.
 cbn [template_erased_branch Ast.bcontext Ast.bbody] in hbr.
 pose proof (hmot := TemplateConversionAgreements.TemplateConversionSingleton.template_singleton_motive_application wfΣ d typed block metadata).
 pose proof (hbt := TemplateConversionAgreements.TemplateConversionSingleton.template_singleton_branch_application wfΣ d typed block metadata).
 rewrite -ebr in hbt.
 destruct (template_motive_application_full declarations universes template_universes_masked_refl _ _ _ pw (template_erased_predicate p)
   ixw _ cw (trans c) _ hu hpp hctx hret hix hc hmot) as (rw & hmotw & hrw).
 destruct (template_branch_application_full declarations universes template_universes_masked_refl _ _ _ pw (template_erased_predicate p)
   _ _ _ _ _ hu hpp hctx hret hbt) as (fw & bw & hbrw & hfw & hbw).
 assert (guard_w : template_local_call (request_compare (fw ++ Γ') (Ast.tSort Sort.type0)
   (Sort.super Sort.type0) (Ast.lift #|fw| 0 rw) bw) (Some guard)).
 { apply compared; [|clear -hrw hfw|exact hbw].
   - rewrite (TemplateConversionAgreements.TemplateConversionSingleton.template_singleton_context_trans d). apply Forall2_app; [exact hfw|exact hΓ].
   - rewrite (Forall2_length hfw) trans_local_length.
     pose proof (h := template_cov_below_lift _ _ _ _ hrw #|fw| 0).
     lazymatch type of hfw with template_ctx_full _ _ _ (trans_local ?X) =>
       rewrite (Forall2_length hfw) trans_local_length in h |- *;
       lazymatch type of h with below _ (Ast.lift _ _ (trans ?R)) =>
         rewrite -(TemplateConversionFoundations.TemplateConversionTranslation.trans_lift R) in h end end.
     exact h. }
 destruct (constructor_fields_are_proofs d.(PCUICDeepNormal.ic_cdecl) && guard) eqn:answer.
 - destruct (TemplateConversionAgreements.TemplateConversionSingleton.template_singleton_reduct_trans d) as [values [computed reduct]].
   destruct (template_ctx_rel_values _ _ (template_cov_below_subst0 declarations universes) _ _ _ _ _
     (template_ctx_full_rel _ _ _ _ hfw)
     (Forall2_rev _ _ _ _ _ (template_make_projections_full declarations universes ci pw (template_erased_predicate p) cw (trans c) _ _ _ _
       hu hpp hctx hi plain hc hfw))
     computed) as (vw & hvw & hvrel).
   assert (hred : below (Ast.subst0 vw (Ast.bbody brw)) (trans (PCUICDeepNormal.ic_reduct d))).
   { rewrite -reduct. apply template_cov_below_subst0; [exact hbr|exact hvrel]. }
   destruct (continued eq_refl Γ' hΓ _ hred) as (r & hr & hre).
   destruct (TemplateSyntaxEquality.eqb_template_term (Ast.subst0 vw (Ast.bbody brw)) (Ast.tCase ci pw cw [brw])) eqn:same.
   + change (eqb (Ast.subst0 vw (Ast.bbody brw)) (Ast.tCase ci pw cw [brw]) = true) in same.
     apply ReflectEq.eqb_eq in same. exists r. split; [rewrite -same; exact hr|exact hre].
   + exists r. split; [|exact hre].
     singleton_path lookup metadata d rawid eiw hmotw hbrw guard_w.
     rw answer.
     unfold TemplatePartial.p_singleton_finish.
     cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
     rewrite (Forall2_length hfw) hvw.
     cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
     rewrite same. apply template_generic_head. exact hr.
 - exists (Ast.tCase ci pw cw [brw]). split; [|exact rel].
   singleton_path lookup metadata d rawid eiw hmotw hbrw guard_w.
   rw answer. template_local_constructor.
Qed.

(** An evaluation context of Template terms around an input below [v]: the
    input splits into a part below [c] and a context, and plugging in a
    result below [c'] gives a term below [v'] with the same head. *)
Definition template_cov_frame Γ' v v' c c' : Prop :=
 forall w, below w v -> exists wc (G : Ast.term -> Ast.term), w = G wc /\ below wc c /\
   forall rc, below rc c' -> below (G rc) v' /\
     (template_generic_head_equal declarations universes Γ' wc rc ->
      template_generic_head_equal declarations universes Γ' (G wc) (G rc)).

(** A prefix of the input up to the relation. *)
Lemma template_cov_ready_prefix Γ' v v' e :
 template_cov_prefix (declarations := declarations) universes Γ' v v' ->
 template_cov_ready Γ' v' e -> template_cov_ready Γ' v e.
Proof.
 intros prefix ready w related.
 destruct (prefix w related) as [w' [related' first]].
 destruct (ready w' related') as [r [call result]].
 exists r. split; [exact (first _ call)|exact result].
Qed.

(** A prefix in every context. *)
Lemma template_cov_ready_at_prefix Γ v v' e :
 (forall Γ', template_cov_prefix (declarations := declarations) universes Γ' v v') ->
 template_cov_ready_at Γ v' e -> template_cov_ready_at Γ v e.
Proof. intros prefix ready Γ' hΓ. exact (template_cov_ready_prefix Γ' v v' e (prefix Γ') (ready Γ' hΓ)). Qed.

Lemma template_partial_head_context_progress Γ t T (F : term -> term)
  (typed_child : typing Σ Γ t T)
  (parent : template_head_task (Σ := Σ) Γ (F t))
  (inner : template_head_task (Σ := Σ) Γ t)
  (inner_smaller : template_task_lt (task_head Γ t inner) (task_head Γ (F t) parent))
  (prefix : C.whred Σ Γ (F t) (F inner.(head_task_end)))
  (reduces : 0 < template_red_length prefix)
  (frame : forall Γ', template_ctx_below Γ' (trans_local Γ) -> template_cov_frame Γ' (trans (F t)) (trans (F inner.(head_task_end)))
    (trans t) (trans inner.(head_task_end)))
  (relevant_child : forall A, typing Σ Γ (F t) A -> is_relevant typing Σ Γ A -> is_relevant typing Σ Γ T)
  (earlier : forall child, template_task_lt child (task_head Γ (F t) parent) ->
    template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ (F t) parent).
Proof.
  intros Γ' hΓ A w typed relevant related.
  pose proof (relevant_T := relevant_child A typed relevant).
  destruct (frame Γ' hΓ w related) as [wc [G [-> [related_child plug]]]].
  destruct (earlier _ inner_smaller Γ' hΓ T wc typed_child relevant_T related_child)
    as [rc [child_call child_result]].
  pose proof (same := template_generic_head_equal_value declarations universes Γ'
    wc rc rc child_call (template_generic_whnf_value declarations universes _ _ _ child_call)).
  destruct (plug rc child_result) as [plugged context_equal].
  destruct (template_head_after_nonempty_prefix wfΣ hNorm hInj Γ _ _ prefix reduces parent)
    as [residual [endpoint residual_smaller]].
  pose proof (residual_typed := template_retained_red_typing wfΣ hInj hNorm hComparison hUp _ prefix A typed).
  destruct (earlier _ residual_smaller Γ' hΓ A (G rc) residual_typed relevant plugged) as [r [call result]].
  rewrite endpoint in result.
  exists r. split; [|exact result].
  exact (template_generic_head_equal_progress declarations universes Γ'
    _ _ r (context_equal same) call).
Qed.

(** ** Spines of inputs

    A typed function, or a typed code, translates to a term whose spine
    head is no constructor of a block with a covariance mask, so an input
    below the translation of an application splits along it. *)
Definition template_cov_spine_head (v : Ast.term) : option inductive :=
 match v with
 | Ast.tApp f _ => template_cov_head universes f
 | _ => template_cov_head universes v
 end.

Lemma template_cov_spine_head_mkApps v l :
 template_cov_spine_head (Ast.mkApps v l) = template_cov_spine_head v.
Proof. destruct l; [reflexivity|]. destruct v; reflexivity. Qed.

Lemma template_function_spine_head Γ h T (typed : typing Σ Γ h T) :
 (∑ na sA sB A B, T = tProd na sA sB A B) + (∑ s, T = tSort s) ->
 template_cov_spine_head (trans h) = None.
Proof.
 induction h in T, typed |- *; intros shape; cbn [trans];
   try (etransitivity; [apply template_cov_spine_head_mkApps|]; reflexivity); try reflexivity.
 - (* sort lift *)
   destruct (PCUICConversionBoundary.inversion_tUp typed) as [code _].
   exact (IHh _ code (inr (_; eq_refl))).
 - (* application *)
   etransitivity; [apply template_cov_spine_head_mkApps|].
   exact (IHh3 _ (annotated_app_head typed) (inl (_; _; _; _; _; eq_refl))).
 - (* constructor *)
   exfalso.
   destruct (PCUICAlphaAdmissible.inversion_tConstruct typed) as (md & id & cd & wl & hd & cu & ca).
   pose proof (tL := type_Construct Σ Γ ind n ui args md id cd wl hd cu ca).
   destruct (PCUICAnnotatedTypingBoundary.annotated_typing_boundary tL) as [sL hL].
   pose proof (ch := PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ tL typed).
   destruct shape as [(na & sA & sB & A & B & ->)|(s & ->)].
   + exact (PCUICChainCollapse.chain_ind_prod_absurd wfΣ hNorm hInj hL ch).
   + exact (PCUICChainCollapse.chain_ind_sort_absurd wfΣ hNorm hInj hL ch).
 - (* primitive *)
   destruct prim as [? []]; reflexivity.
 - (* arity lift *)
   destruct (PCUICAlphaAdmissible.inversion_tUpA typed)
     as (na & sA & sB & A & B & s & sT & sU & -> & code & _).
   exact (IHh2 _ code (inl (_; _; _; _; _; eq_refl))).
 - (* covariant coercion *)
   exfalso.
   destruct (PCUICErasureNormalDeterminism.upI_typing_ind typed) as [args' tL].
   destruct (PCUICAnnotatedTypingBoundary.annotated_typing_boundary tL) as [sL hL].
   pose proof (ch := PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ tL typed).
   destruct shape as [(na & sA & sB & A & B & ->)|(s & ->)].
   + exact (PCUICChainCollapse.chain_ind_prod_absurd wfΣ hNorm hInj hL ch).
   + exact (PCUICChainCollapse.chain_ind_sort_absurd wfΣ hNorm hInj hL ch).
Qed.

Lemma template_applied_spine_head Γ h (args : list app_annot) A :
 args <> [] -> typing Σ Γ (mkApps h args) A -> template_cov_spine_head (trans h) = None.
Proof.
 intros nonempty typed. destruct args as [|a args]; [contradiction|].
 destruct (annotated_mkApps_head (f := tApp a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod) h a.(aa_arg))
   typed) as [U applied].
 exact (template_function_spine_head Γ h _ (annotated_app_head applied) (inl (_; _; _; _; _; eq_refl))).
Qed.

Lemma template_cov_head_below wf f ind :
 below wf f -> template_cov_head universes wf = Some ind -> template_cov_head universes f = Some ind.
Proof.
 intros rel head. destruct wf; try discriminate head.
 inversion rel; subst; cbn in *; first [exact head|discriminate|congruence].
Qed.

Lemma template_cov_below_not_app wf v :
 below wf v -> (forall g ys, v <> Ast.tApp g ys) -> forall g ys, wf <> Ast.tApp g ys.
Proof.
 intros rel not g ys ->. inversion rel; subst; try (eapply not; reflexivity); cbn in *; discriminate.
Qed.

Lemma template_mkApps_not_app v us :
 (forall g ys, v <> Ast.tApp g ys) -> us <> [] -> Ast.mkApps v us = Ast.tApp v us.
Proof.
 intros not nonempty. destruct us; [contradiction|].
 destruct v; try reflexivity. exfalso. eapply not. reflexivity.
Qed.

Lemma template_cov_below_mkApps_inv w v ys :
 ys <> [] -> template_cov_spine_head v = None -> below w (Ast.mkApps v ys) ->
 exists wv ws, w = Ast.mkApps wv ws /\ below wv v /\ Forall2 below ws ys.
Proof.
 intros nonempty head rel.
 assert (shape : (exists f vs, v = Ast.tApp f vs) \/ (forall f vs, v <> Ast.tApp f vs)).
 { destruct v; try (right; discriminate). left. do 2 eexists. reflexivity. }
 destruct shape as [(f & vs & ->)|not].
 - destruct ys as [|y ys]; [contradiction|]. cbn [Ast.mkApps] in rel.
   destruct (template_cov_below_app_inv_r _ _ _ _ rel) as (wf & xs & -> & rel_f & [[none spine]|(ind & some & _)]).
   + destruct (Forall2_app_inv_r _ _ spine) as (xs1 & xs2 & first & second & ->).
     exists (Ast.tApp wf xs1), xs2. split; [|split; [|exact second]].
     * destruct xs2 as [|x xs2]; [inversion second|reflexivity].
     * apply template_cov_below_app; assumption.
   + cbn in head. rewrite (template_cov_head_below _ _ _ rel_f some) in head. discriminate.
 - rewrite (template_mkApps_not_app v ys not nonempty) in rel.
   destruct (template_cov_below_app_inv_r _ _ _ _ rel) as (wf & xs & -> & rel_f & [[none spine]|(ind & some & _)]).
   + exists wf, xs. split; [|split; assumption].
     symmetry. apply template_mkApps_not_app; [exact (template_cov_below_not_app _ _ rel_f not)|].
     intros ->. inversion spine; subst. contradiction.
   + assert (vhead : template_cov_spine_head v = template_cov_head universes v) by (destruct v; try reflexivity; exfalso; eapply not; reflexivity).
     rewrite vhead (template_cov_head_below _ _ _ rel_f some) in head. discriminate.
Qed.

(** When the function of a flattened application reduces, evaluate it and
    continue with the caller's retained tail. The normalized function may
    itself have a spine, including a short or blocked fixpoint spine. *)
Theorem template_partial_reducing_application_head Γ h args
  (not_app : isApp h = false) (nonempty : args <> [])
  (parent : template_head_task (Σ := Σ) Γ (mkApps h args))
  (inner : template_head_task (Σ := Σ) Γ h)
  (inner_smaller : template_task_lt (task_head Γ h inner) (task_head Γ (mkApps h args) parent))
  (reduces : 0 < template_red_length inner.(head_task_red))
  (earlier : forall child, template_task_lt child (task_head Γ (mkApps h args) parent) ->
    template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ (mkApps h args) parent).
Proof.
  intros Γ' hΓ A w typed relevant below_w.
  destruct (template_mkApps_components_typed typed) as [[F head_typed] arguments_typed].
  pose proof (head_ready := earlier _ inner_smaller Γ' hΓ F).
  destruct (template_map_head_reduction _ inner.(head_task_red)
    (fun f => mkApps f args) (fun f g step => template_head_step_mkApps Γ f g args step))
    as [prefix same_length].
  destruct (template_head_after_prefix wfΣ hNorm hInj _ prefix parent)
    as [residual [[endpoint bounded] strict]].
  assert (smaller : template_head_task_size residual < template_head_task_size parent).
  { apply strict. now rw same_length. }
  pose proof (residual_typed := template_retained_red_typing wfΣ hInj hNorm hComparison hUp _ prefix A typed).
  assert (residual_lower : template_task_lt
    (task_head Γ _ residual) (task_head Γ (mkApps h args) parent)) by (now left).
  pose proof (continued := earlier _ residual_lower Γ' hΓ A).
  cbn [template_partial_head_call_progress] in head_ready.
  rw endpoint in continued.
  change (below w (trans (mkApps h args))) in below_w.
  rw trans_mkApps in below_w.
  destruct (template_cov_below_mkApps_inv w (trans h) (map (fun a => trans (P.aa_arg a)) args)
    ltac:(destruct args; [contradiction|discriminate])
    (template_applied_spine_head Γ h args A nonempty typed) below_w)
    as (wv & ws & -> & below_h & below_args).
  destruct (head_ready wv head_typed
    (template_mkApps_head_relevant wfΣ hInj hNorm typed relevant head_typed) below_h)
    as (rv & call_h & below_rv).
  assert (end_head : template_cov_spine_head (trans inner.(head_task_end)) = None).
  { exact (template_applied_spine_head Γ _ args A nonempty residual_typed). }
  assert (below_next : below (Ast.mkApps rv ws) (trans (mkApps inner.(head_task_end) args))).
  { rw trans_mkApps. apply template_cov_below_mkApps; [exact below_rv|].
    destruct (template_cov_head universes rv) as [ind|] eqn:rv_head; [|exact below_args].
    exfalso. pose proof (template_cov_head_below _ _ _ below_rv rv_head) as end_cov.
    destruct (trans inner.(head_task_end)); cbn in end_head, end_cov; congruence. }
  destruct (continued (Ast.mkApps rv ws) residual_typed relevant below_next) as (r & call & below_r).
  exists r. split; [|exact below_r].
  exact (template_generic_whnf_spine declarations universes Γ' wv rv _ _ call_h call).
Qed.

Theorem template_partial_reducing_projection Γ p u pars s c T
  (typed_child : typing Σ Γ c T)
  (parent : template_head_task (Σ := Σ) Γ (tProj p u pars s c))
  (inner : template_head_task (Σ := Σ) Γ c)
  (inner_smaller : template_task_lt (task_head Γ c inner) (task_head Γ _ parent))
  (reduces : 0 < template_red_length inner.(head_task_red))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ _ parent).
Proof.
  destruct (template_map_head_reduction _ inner.(head_task_red)
    (fun c => tProj p u pars s c) (fun x y step => C.dn_step_proj Σ Γ p u pars s x y step))
    as [prefix same_length].
  eapply (template_partial_head_context_progress Γ c T (fun c => tProj p u pars s c)
    typed_child parent inner inner_smaller prefix).
  - now rw same_length.
  - intros Γ' hΓ w rel. cbn [trans] in rel |- *.
    inversion rel as [| | | | | | | | |pr wc c' rel_c| | | |]; subst;
      try (cbn in *; discriminate).
    exists wc, (Ast.tProj p). split; [reflexivity|split; [exact rel_c|]].
    intros rc rel_rc. split; [exact (template_cov_below_proj _ _ p rc _ rel_rc)|].
    intro equal.
    exact (template_generic_head_equal_projection declarations universes Γ'
      p wc rc equal).
  - intros X typed relevant.
    exact (template_projection_scrutinee_relevant wfΣ hInj hNorm typed relevant typed_child).
  - exact earlier.
Qed.

(** ** Pushing coercions out of a matched scrutinee (note 201.30) *)
Lemma template_prepared_masked_leq_trans prepared retro summary ind u v w :
  let U := template_prepared_universes prepared retro summary in
  template_masked_leq U ind u v = Some true ->
  template_masked_leq U ind v w = Some true ->
  template_masked_leq U ind u w = Some true.
Proof.
  intro U.
  assert (eqt : forall a b c, (if UniversesDec.prepared_universe_eq_dec prepared a b then true else false) ->
     (if UniversesDec.prepared_universe_eq_dec prepared b c then true else false) ->
     (if UniversesDec.prepared_universe_eq_dec prepared a c then true else false)).
  { intros a b c h1 h2. destruct (UniversesDec.prepared_universe_eq_dec prepared a b) as [e1|]; [|discriminate].
    destruct (UniversesDec.prepared_universe_eq_dec prepared b c) as [e2|]; [|discriminate].
    destruct (UniversesDec.prepared_universe_eq_dec prepared a c) as [|n]; [reflexivity|].
    exfalso. apply n. etransitivity; eassumption. }
  assert (inst : forall a b c, U.(template_instance_compare) a b = Some true ->
     U.(template_instance_compare) b c = Some true -> U.(template_instance_compare) a c = Some true).
  { cbn. intros a b c h1 h2. injection h1 as h1. injection h2 as h2. f_equal.
    induction a as [|x a IH] in b, c, h1, h2 |- *; destruct b as [|y b]; try discriminate;
      destruct c as [|z c]; try discriminate; [reflexivity|].
    cbn in h1, h2 |- *. move/andP: h1 => [h1 h1']. move/andP: h2 => [h2 h2'].
    apply/andP. split; [exact (eqt _ _ _ h1 h2)|exact (IH _ _ h1' h2')]. }
  assert (sortt : forall a b c, U.(template_sort_leq) a b = Some true ->
     U.(template_sort_leq) b c = Some true -> U.(template_sort_leq) a c = Some true).
  { cbn. intros a b c h1 h2.
    destruct (template_prepared_leq_sort_dec prepared a b) as [l1|]; [|discriminate].
    destruct (template_prepared_leq_sort_dec prepared b c) as [l2|]; [|discriminate].
    destruct (template_prepared_leq_sort_dec prepared a c) as [|n]; [reflexivity|].
    exfalso. apply n. eapply Universes.leq_sort_trans; eassumption. }
  set (F := fun x y => if UniversesDec.prepared_universe_eq_dec prepared x y then true else false).
  assert (plain : forall a b c, forallb2 F a b -> forallb2 F b c -> forallb2 F a c).
  { intros a b c h1 h2. pose proof (inst a b c) as t. cbn in t.
    specialize (t (f_equal Some h1) (f_equal Some h2)). injection t as t. exact t. }
  assert (blend_nil : forall m c, template_blend_instance m [] c = c) by (intros [|? ?] [|]; reflexivity).
  assert (mcmp : forall a b c, template_masked_compare U ind a b = Some true ->
     template_masked_compare U ind b c = Some true -> template_masked_compare U ind a c = Some true).
  { unfold template_masked_compare. destruct (template_instance_mask U ind) as [m|]; [|exact inst].
    cbn -[template_blend_instance]. intros a b c h1 h2. injection h1 as h1. injection h2 as h2. f_equal.
    change (forallb2 F a (template_blend_instance m a b) = true) in h1.
    change (forallb2 F b (template_blend_instance m b c) = true) in h2.
    change (forallb2 F a (template_blend_instance m a c) = true).
    induction a as [|x a IH] in m, b, c, h1, h2 |- *.
    - rewrite blend_nil in h1, h2 |- *. destruct b; [exact h2|discriminate h1].
    - destruct b as [|y b]; [destruct m as [|[] m]; discriminate h1|].
      destruct c as [|z c]; [destruct m as [|[] m]; discriminate h2|].
      destruct m as [|vv m]; [exact (plain _ _ _ h1 h2)|].
      destruct vv; cbn [template_blend_instance forallb2] in h1, h2 |- *;
        apply andb_prop in h1 as [e1 r1]; apply andb_prop in h2 as [e2 r2];
        apply andb_true_intro; (split; [first [exact e1|exact (eqt _ _ _ e1 e2)]|exact (IH _ _ _ r1 r2)]). }
  unfold template_masked_leq. destruct (template_cov_mask U ind) as [var|]; [|exact (mcmp u v w)].
  induction u as [|x u IH] in var, v, w |- *; destruct v as [|y v]; try discriminate;
    destruct w as [|z w]; try discriminate; [reflexivity|].
  cbn [template_variance_leq].
  set (h := fun x y => match var with
      | Variance.Irrelevant :: _ => Some true
      | Variance.Covariant :: _ => template_sort_leq U (sType x) (sType y)
      | _ => template_instance_compare U [x] [y] end).
  change (match h x y, template_variance_leq U (tl var) u v with Some b, Some b' => Some (b && b') | _, _ => None end = Some true ->
    match h y z, template_variance_leq U (tl var) v w with Some b, Some b' => Some (b && b') | _, _ => None end = Some true ->
    match h x z, template_variance_leq U (tl var) u w with Some b, Some b' => Some (b && b') | _, _ => None end = Some true).
  assert (split : forall o o', match o, o' with Some b, Some b' => Some (b && b') | _, _ => None end = Some true -> o = Some true /\ o' = Some true).
  { intros [[]|] [[]|]; cbn; intro e; try discriminate; split; reflexivity. }
  intros [h1 r1]%split [h2 r2]%split. rewrite (IH _ _ _ r1 r2).
  assert (hh : h x z = Some true).
  { unfold h in *. destruct var as [|[] var]; try exact (inst _ _ _ h1 h2); [reflexivity|exact (sortt _ _ _ h1 h2)]. }
  now rewrite hh.
Qed.

Lemma template_universes_masked_trans ind u v w :
  template_masked_leq universes ind u v = Some true -> template_masked_leq universes ind v w = Some true ->
  template_masked_leq universes ind u w = Some true.
Proof. apply template_prepared_masked_leq_trans. Qed.

Lemma template_universes_masked_of_iota ind md id u u' :
  declared_inductive Σ ind md id -> PCUICDeepNormal.iota_instance_eqb Σ ind md id u u' = true ->
  template_masked_leq universes ind u u' = Some true.
Proof.
  intros declared eqb.
  refine (template_prepared_masked_leq_of_compare _ _ _ _ _ _ _
    (eq_trans (template_universes_masked_eqb wfΣ ind md id u u' declared) (f_equal Some eqb))).
  intros v w. cbn [pcuic_summary_of summary_masks summary_cov_masks].
  rw (TemplateInstanceMasks.pcuic_masks_lookup Σ wfΣ _ _ _ declared).
  rw (TemplateInstanceMasks.pcuic_cov_masks_lookup Σ wfΣ _ _ _ declared).
  intros var cov. pose proof (PCUICCovariantPushCore.ind_var_cov_at _ _ _ _ _ cov var) as cov'.
  rw cov in cov'. now injection cov'.
Qed.

Lemma template_universes_masked_of_cov ind md id v u u' :
  declared_inductive Σ ind md id -> PCUICCumulativitySpec.ind_cov ind md id = Some v ->
  PCUICCumulativitySpec.cmp_universe_instance_cov Σ v u u' -> template_masked_leq universes ind u u' = Some true.
Proof.
  intros declared cov cmp. unfold template_masked_leq.
  change (template_cov_mask universes ind) with (PCUICToTemplateMovable.mask_lookup (pcuic_cov_masks_of Σ.1.(PCUICEnvironment.declarations)) ind).
  rw (TemplateInstanceMasks.pcuic_cov_masks_lookup Σ wfΣ _ _ _ declared) cov.
  clear cov. induction cmp as [|x y z v u u' here rest IH]; [reflexivity|].
  cbn [template_variance_leq tl]. rw IH.
  destruct x; cbn in here |- *; [reflexivity| |];
    (match goal with |- context[is_left ?d] => destruct d as [|n]; [reflexivity|exfalso; exact (n here)] end).
Qed.
Lemma template_assumption_context_of_count (G : context) :
  context_assumptions G = #|G| -> is_assumption_context G.
Proof.
  induction G as [|[na [b|] ty] G IH]; cbn; [reflexivity| |].
  - intro e. pose proof (context_assumptions_length_bound G). lia.
  - intro e. apply IH. lia.
Qed.


Lemma template_cov_case_branches {Γ ci p c brs T md id v} :
  declared_inductive Σ ci.(ci_ind) md id -> ind_cov ci.(ci_ind) md id = Some v ->
  typing Σ Γ (tCase ci p c brs) T ->
  (#|brs| = #|id.(ind_ctors)|) * (forallb (fun b => is_assumption_context b.(bcontext)) brs = true).
Proof.
  intros hd hv typed.
  destruct (ComputationalSoundness.annotated_case_parts typed) as [ps [md0 [id0 [d0 [_ [_ [_ hbrs]]]]]]].
  destruct (PCUICGlobalEnv.declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d0)) as [e0 e1]. subst md0 id0.
  destruct hbrs as [_ hall]. split; [exact (eq_sym (All2i_length _ _ _ _ hall))|].
  apply forallb_forall. intros br inb. destruct (In_nth_error _ _ inb) as [n nth].
  destruct (All2i_nth_error_r _ _ _ _ _ _ hall nth) as [cd [ncd [alpha _]]].
  assert (hdc : declared_constructor Σ (ci.(ci_ind), n) md id cd) by (split; [exact hd|exact ncd]).
  destruct (PCUICCovariantPushCore.cov_facts hdc hv) as [_ [_ hca]].
  apply template_assumption_context_of_count.
  rw (eq_context_upto_names_context_assumptions _ _ alpha) cstr_branch_context_assumptions hca.
  rw (All2_length alpha) cstr_branch_context_length. reflexivity.
Qed.


Lemma template_ind_args_count Γ X i w args md id :
  declared_inductive Σ i md id -> typing Σ Γ X (tInd i w args) ->
  #|args| = context_assumptions (md.(ind_params) ,,, id.(ind_indices)).
Proof.
  intros d t. destruct (annotated_typing_boundary t) as [r s].
  destruct (PCUICAlphaAdmissible.inversion_tInd s) as (md0 & id0 & _ & d0 & _ & hi).
  destruct (PCUICGlobalEnv.declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d0)) as [e0 e1]. subst md0 id0.
  pose proof (ctx_inst_length hi) as l. rw context_assumptions_rev in l. unfold ind_telescope in l.
  rw context_assumptions_subst_instance in l. lia.
Qed.

Lemma template_cov_fields_skipn (R : Ast.term -> Ast.term -> Prop) n xs ys :
  template_cov_fields R n xs ys -> Forall2 R (skipn n xs) (skipn n ys).
Proof.
  induction 1 as [n|n x y xs ys rel IH|x y xs ys here rel IH].
  - rewrite !skipn_nil. constructor.
  - exact IH.
  - rewrite !skipn_0 in IH |- *. constructor; assumption.
Qed.

Lemma template_cov_below_construct_spine ind k u ys cw :
  below cw (Ast.mkApps (Ast.tConstruct ind k u) ys) ->
  exists uw xs, cw = Ast.mkApps (Ast.tConstruct ind k uw) xs /\
    template_cov_instance universes ind uw u /\
    (if template_cov_block universes ind
     then template_cov_fields below (template_cov_npars declarations ind) xs ys
     else Forall2 below xs ys).
Proof.
  intros rel. destruct ys as [|y ys].
  - cbn in rel. inversion rel; subst; try (cbn in *; discriminate).
    eexists _, []. split; [reflexivity|]. split; [eassumption|].
    destruct template_cov_block; constructor.
  - cbn in rel. destruct (template_cov_below_app_inv_r (declarations := declarations) universes _ _ _ rel) as (f & xs & -> & head & spine).
    inversion head; subst; try (cbn in *; discriminate).
    assert (nonempty : xs <> []).
    { intros ->. destruct spine as [[_ s]|(i & _ & s)]; inversion s. }
    destruct xs as [|x xs]; [contradiction|].
    eexists _, (x :: xs). split; [reflexivity|]. split; [eassumption|].
    cbn [template_cov_head] in spine.
    destruct (template_cov_block universes ind) eqn:block.
    + destruct spine as [[d _]|(i & e & s)]; [discriminate|]. injection e as <-. exact s.
    + destruct spine as [[_ s]|(i & e & _)]; [exact s|discriminate].
Qed.

Lemma template_cov_fields_params (R : Ast.term -> Ast.term -> Prop) ps : forall n xs fs ps',
  template_cov_fields R n xs (ps ++ fs) -> #|ps| = n -> #|ps'| = n ->
  template_cov_fields R n xs (ps' ++ fs).
Proof.
  induction ps as [|p ps IH]; intros n xs fs ps' h l l'.
  - cbn in l. subst n. destruct ps'; [exact h|cbn in l'; lia].
  - destruct ps' as [|p' ps']; [cbn in l, l'; lia|]. cbn in l, l'. subst n.
    inversion h; subst. constructor. apply IH; [assumption|reflexivity|lia].
Qed.

Lemma template_trans_ctor_up_fields i md cd u u' pars fields :
  map trans (ctor_up_fields i md cd u u' pars fields) = map trans fields.
Proof.
  unfold ctor_up_fields, mapi. generalize 0 as k.
  induction fields as [|y fields IH]; intros k; [reflexivity|].
  cbn [mapi_rec map]. f_equal; [|apply IH].
  unfold cov_coerce. lazymatch goal with |- trans (match ?e with _ => _ end) = _ => destruct e end;
    cbn; try (lazymatch goal with |- trans (if ?b then _ else _) = _ => destruct b end); reflexivity.
Qed.

(** The push of a coercion into a constructor (rule [dn_upI_construct]) is
    seen by Template as the same constructor at an instance above: an input
    below the coerced constructor is below the pushed one. *)
Lemma template_cov_below_upI_construct Γ i k u u' a u0 cargs T md id cd cv :
  typing Σ Γ (tUpI i u u' a (tConstruct i k u0 cargs)) T ->
  declared_constructor Σ (i, k) md id cd -> ind_cov i md id = Some cv ->
  md.(ind_npars) <= #|cargs| -> md.(ind_npars) <= #|a| ->
  forall cw, below cw (trans (tConstruct i k u0 cargs)) ->
  below cw (trans (tConstruct i k u'
    (ind_up_pars md id u u' (firstn md.(ind_npars) a)
     ++ ctor_up_fields i md cd u u' (firstn md.(ind_npars) a) (skipn md.(ind_npars) cargs)))).
Proof.
  intros ty hdc hcv hn ha cw rel.
  destruct (PCUICAlphaAdmissible.inversion_tUpI ty)
    as (md0 & id0 & cv0 & s & hd0 & hv0 & _ & _ & hcmp & hb & hargs & _).
  destruct (PCUICGlobalEnv.declared_inductive_inj
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hdc.p1)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1].
  subst md0 id0.
  pose proof (PCUICCertifiedHeadComputation.certified_constructor_instance wfΣ hNorm hInj
    _ _ _ _ _ _ _ _ _ hdc.p1 hb) as iota.
  pose proof (template_universes_masked_trans _ _ _ _
    (template_universes_masked_of_iota _ _ _ _ _ hdc.p1 iota)
    (template_universes_masked_of_cov _ _ _ _ _ _ hdc.p1 hv0 hcmp)) as leq.
  assert (block : template_cov_block universes i = true).
  { unfold template_cov_block.
    change (template_cov_mask universes i) with
      (PCUICToTemplateMovable.mask_lookup (pcuic_cov_masks_of Σ.1.(PCUICEnvironment.declarations)) i).
    rewrite (TemplateInstanceMasks.pcuic_cov_masks_lookup Σ wfΣ _ _ _ hdc.p1) hv0. reflexivity. }
  cbn [trans] in rel |- *.
  destruct (template_cov_below_construct_spine _ _ _ _ _ rel) as (uw & xs & -> & inst & spine).
  rewrite block in spine. unfold template_cov_instance in inst. rewrite block in inst.
  apply template_cov_below_mkApps.
  - constructor. unfold template_cov_instance. rewrite block.
    exact (template_universes_masked_trans _ _ _ _ inst leq).
  - cbn [template_cov_head]. rewrite block.
    rewrite (template_cov_npars_declared wfΣ translated hdc.p1) in spine |- *.
    rewrite <- (firstn_skipn md.(ind_npars) cargs) in spine.
    rewrite map_app in spine. rewrite map_app template_trans_ctor_up_fields.
    refine (template_cov_fields_params _ _ _ _ _ _ spine _ _).
    + rewrite length_map length_firstn. lia.
    + rewrite length_map. unfold ind_up_pars, ind_up_args.
      rewrite PCUICCovariantPushCore.up_tel_length length_firstn. lia.
Qed.


Local Abbreviation hsz c := (hsize (Σ := Σ) _ c).

Local Ltac hlia2 := intros;
  repeat match goal with
  | H : context [hsize ?j1 ?x] |- context [hsize ?j2 ?x] =>
      assert_fails (constr_eq j1 j2); change (hsize j1 x) with (hsize j2 x) in H
  | |- context [hsize ?j1 ?x] =>
      match goal with |- context [hsize ?j2 ?x] =>
        assert_fails (constr_eq j1 j2); change (hsize j1 x) with (hsize j2 x) end
  end; lia.

(** The target of two merged coercions agrees with the outer target outside
    the irrelevant positions. *)
Lemma template_cov_join_cmp cv x y : #|x| = #|cv| ->
  cmp_universe_instance_cov Σ cv x (cov_join cv y x) *
  cmp_universe_instance_cov Σ cv (cov_join cv y x) x.
Proof.
  assert (refl : forall cv0 x0, #|x0| = #|cv0| -> cmp_universe_instance_cov Σ cv0 x0 x0).
  { intros cv0. induction cv0 as [|c cv0 IH]; intros [|l x0] e; cbn in e; try discriminate.
    - constructor.
    - constructor; [destruct c; cbn; first [exact I|reflexivity]|apply IH; lia]. }
  induction cv as [|c cv IH] in x, y |- *; intros e.
  - destruct x; [|cbn in e; discriminate]. destruct y; cbn; split; constructor.
  - destruct x as [|l x]; [cbn in e; discriminate|]. cbn in e.
    destruct y as [|m y].
    + destruct c; cbn; split; apply refl; cbn; lia.
    + destruct (IH x y ltac:(lia)) as [h1 h2].
      destruct c; cbn; split; constructor; first [exact I|reflexivity|exact h1|exact h2].
Qed.

Lemma template_upI_cov_length Γ i v v' c t T md id cv :
  declared_inductive Σ i md id -> ind_cov i md id = Some cv ->
  typing Σ Γ (tUpI i v v' c t) T -> #|v'| = #|cv|.
Proof.
  intros d cov ty.
  destruct (PCUICAlphaAdmissible.inversion_tUpI ty)
    as (md0 & id0 & cv0 & s & hd0 & hv0 & _ & _ & hcmp & _).
  destruct (PCUICGlobalEnv.declared_inductive_inj
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1].
  subst md0 id0. rewrite cov in hv0. injection hv0 as <-.
  symmetry. exact (proj2 (cmp_universe_instance_cov_length _ _ _ _ hcmp)).
Qed.

Lemma template_upI_target_masked i md id u0 v2 v1 cv :
  declared_inductive Σ i md id -> ind_cov i md id = Some cv -> #|v2| = #|cv| -> #|v1| = #|cv| ->
  template_masked_leq universes i v2 v1 = Some true ->
  template_masked_leq universes i (upI_upI_target (ind_var i md id) u0 v2)
    (upI_upI_target (ind_var i md id) u0 v1) = Some true.
Proof.
  intros d cov l2 l1 m. unfold upI_upI_target.
  destruct (ind_var i md id) as [cv'|] eqn:ev; [|exact m].
  assert (cov' : ind_cov i md id = Some cv') by (eapply PCUICCovariantPushCore.ind_var_cov_at; [exact cov|exact ev]).
  rewrite cov in cov'. injection cov' as <-.
  destruct (template_cov_join_cmp cv v2 u0 l2) as [_ a].
  destruct (template_cov_join_cmp cv v1 u0 l1) as [b _].
  exact (template_universes_masked_trans _ _ _ _ (template_universes_masked_trans _ _ _ _
    (template_universes_masked_of_cov _ _ _ _ _ _ d cov a) m)
    (template_universes_masked_of_cov _ _ _ _ _ _ d cov b)).
Qed.

(** Two pushes of coercions into the same constructor, at instances related
    by the mask, give Template constructors related by the mask. *)
Lemma template_cov_below_construct_retarget i k md id cd cv v v1 v2 P1 P2 q1 q2 fields :
  declared_constructor Σ (i, k) md id cd -> ind_cov i md id = Some cv ->
  template_masked_leq universes i v2 v1 = Some true ->
  #|P1| = md.(ind_npars) -> #|P2| = md.(ind_npars) ->
  forall cw, below cw (trans (tConstruct i k v2 (P2 ++ ctor_up_fields i md cd v v2 q2 fields))) ->
  below cw (trans (tConstruct i k v1 (P1 ++ ctor_up_fields i md cd v v1 q1 fields))).
Proof.
  intros hdc hv m l1 l2 cw rel.
  assert (block : template_cov_block universes i = true).
  { unfold template_cov_block.
    change (template_cov_mask universes i) with
      (PCUICToTemplateMovable.mask_lookup (pcuic_cov_masks_of Σ.1.(PCUICEnvironment.declarations)) i).
    rewrite (TemplateInstanceMasks.pcuic_cov_masks_lookup Σ wfΣ _ _ _ hdc.p1) hv. reflexivity. }
  cbn [trans] in rel |- *.
  destruct (template_cov_below_construct_spine _ _ _ _ _ rel) as (uw & xs & -> & inst & spine).
  rewrite block in spine. unfold template_cov_instance in inst. rewrite block in inst.
  apply template_cov_below_mkApps.
  - constructor. unfold template_cov_instance. rewrite block.
    exact (template_universes_masked_trans _ _ _ _ inst m).
  - cbn [template_cov_head]. rewrite block.
    rewrite (template_cov_npars_declared wfΣ translated hdc.p1) in spine |- *.
    rewrite map_app template_trans_ctor_up_fields in spine.
    rewrite map_app template_trans_ctor_up_fields.
    refine (template_cov_fields_params _ _ _ _ _ _ spine _ _); rewrite length_map; lia.
Qed.

Lemma template_upI_retarget j (red : C.certified_derivation Σ j) :
  forall Γ i v v1 c t2 E v2 T, j = C.nj_red Γ (tUpI i v v1 c t2) E ->
  typing Σ Γ (tUpI i v v2 c t2) T ->
  template_masked_leq universes i v2 v1 = Some true ->
  forall Hstop : C.whnf Σ Γ E,
  ∑ h : template_head_task (Σ := Σ) Γ (tUpI i v v2 c t2),
    (template_head_task_size h <= S (hsize j red + hsz Hstop)) *
    (forall cw, below cw (trans h.(head_task_end)) -> below cw (trans E)).
Proof.
  induction red; intros Γz iz vz v1z cz tz Ez v2z Tz Ej Hty m Hstop;
    try discriminate Ej; noconf Ej.
  - depelim Hstop. all: try solve [exfalso; spine_absurd].
    + exfalso. depelim Hstop; spine_absurd.
    + destruct (iota_instance_eqb Σ iz mdecl idecl vz v2z) eqn:iota.
      * unshelve eexists {| head_task_end := tz;
          head_task_red := C.dn_red_step Σ Γ _ tz tz
            (C.dn_upI_refl Σ Γ _ vz v2z cz tz mdecl idecl Tz Hty
               ltac:(eapply template_upI_refl_body_typed; eassumption) d iota Hstop e0)
            (C.dn_red_refl Σ Γ tz);
          head_task_stop := Hstop |}.
        split; [unfold template_head_task_size; cbn; hlia2|intros cw r; exact r].
      * unshelve eexists {| head_task_end := tUpI iz vz v2z cz tz;
          head_task_red := C.dn_red_refl Σ Γ _;
          head_task_stop := C.dn_whnf_upI Σ Γ iz vz v2z cz tz mdecl idecl d iota Hstop e0 |}.
        split; [unfold template_head_task_size; cbn; hlia2|intros cw r; exact r].
  - match goal with s : C.certified_derivation Σ (C.nj_step _ _ _) |- _ => rename s into step end.
    match goal with r : C.certified_derivation Σ (C.nj_red _ _ _) |- _ => rename r into rest end.
    match goal with IH : context [hsize _ rest] |- _ => rename IH into IHrest end.
    pose proof (hsize_positive _ rest). pose proof (hsize_positive _ Hstop).
    depelim step. all: try solve [exfalso; spine_absurd].
    + (* the body steps under the coercion *)
      destruct (IHrest _ _ _ _ _ _ _ _ _ eq_refl
        ltac:(eapply template_upI_body_step_typed; eassumption) m Hstop) as [[e' r' s'] [le' tr']].
      unshelve eexists {| head_task_end := e';
        head_task_red := C.dn_red_step Σ Γ _ _ _ (C.dn_step_upI Σ Γ _ _ _ _ _ _ e step) r';
        head_task_stop := s' |}.
      split; [revert le'; unfold template_head_task_size; simpl; unfold pick; cbn [head_judgment]; hlia2|exact tr'].
    + (* the push into a constructor, at the new target *)
      destruct (template_upI_construct_typed wfΣ hNorm hInj hComparison hUp _ _ _ _ _ _ _ _ _ Hty)
        as (mdz & idz & cdz & cvz & dc & covz & le2 & le3 & Hty').
      destruct (PCUICGlobalEnv.declared_inductive_inj
        (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d.p1)
        (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) dc.p1)) as [e0 e1].
      subst mdz idz.
      assert (cdz = cdecl) by (pose proof (d.p2) as h1; pose proof (dc.p2) as h2; cbn in h1, h2; congruence).
      subst cdz. assert (cvz = cv) by congruence. subst cvz.
      depelim rest; [|exfalso; match goal with s : C.certified_derivation Σ (C.nj_step _ _ _) |- _ =>
        exact (PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj (C.dn_whnf_construct Σ Γ _ _ _ _) s) end].
      unshelve eexists {| head_task_end := _;
        head_task_red := C.dn_red_step Σ Γ _ _ _
          (C.dn_upI_construct Σ Γ _ _ _ _ _ _ _ _ _ _ _ _ Hty Hty' d e l le3) (C.dn_red_refl Σ Γ _);
        head_task_stop := C.dn_whnf_construct Σ Γ _ _ _ _ |}.
      split.
      * unfold template_head_task_size; cbn [head_task_red head_task_stop].
        rw !size_red_step. simpl; unfold pick; cbn [head_judgment]; hlia2.
      * intros cw r.
        refine (template_cov_below_construct_retarget _ _ _ _ _ _ _ _ _ _ _ _ _ _ d e m _ _ cw r);
          unfold ind_up_pars, ind_up_args; rewrite PCUICCovariantPushCore.up_tel_length length_firstn; lia.
    + (* the coercion is the identity at the compared positions *)
      depelim rest; [|exfalso; match goal with w : C.certified_derivation Σ (C.nj_whnf _ ?x),
          s : C.certified_derivation Σ (C.nj_step _ ?x _) |- _ =>
        exact (PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj w s) end].
      match goal with st : upI_stuck_body _ = true |- _ => rename st into stz end.
      destruct (iota_instance_eqb Σ iz mdecl idecl vz v2z) eqn:iota.
      * unshelve eexists {| head_task_end := tz;
          head_task_red := C.dn_red_step Σ Γ _ tz tz
            (C.dn_upI_refl Σ Γ _ vz v2z cz tz mdecl idecl Tz Hty
               ltac:(eapply template_upI_refl_body_typed; eassumption) d iota Hstop stz)
            (C.dn_red_refl Σ Γ tz);
          head_task_stop := Hstop |}.
        split; [unfold template_head_task_size; cbn [head_task_red head_task_stop]; rw !size_red_step; simpl; unfold pick; cbn [head_judgment]; hlia2|intros cw r; exact r].
      * unshelve eexists {| head_task_end := tUpI iz vz v2z cz tz;
          head_task_red := C.dn_red_refl Σ Γ _;
          head_task_stop := C.dn_whnf_upI Σ Γ iz vz v2z cz tz mdecl idecl d iota Hstop stz |}.
        split; [unfold template_head_task_size; cbn [head_task_red head_task_stop]; rw !size_red_step; simpl; unfold pick; cbn [head_judgment]; hlia2|intros cw r; exact r].
    + (* two coercions merge, at the new target *)
      match goal with c : ind_cov _ _ _ = Some _ |- _ => rename c into cov end.
      match goal with t : Σ ;;; _ |- tUpI _ _ v1z _ _ : _ |- _ => rename t into Hpar end.
      pose proof (template_upI_upI_typed wfΣ hNorm hInj hUp _ _ _ _ _ _ _ _ _ _ _ _ d Hty) as Hty'.
      epose proof (template_upI_target_masked _ _ _ _ _ _ _ d cov
        (template_upI_cov_length _ _ _ _ _ _ _ _ _ _ d cov Hty)
        (template_upI_cov_length _ _ _ _ _ _ _ _ _ _ d cov Hpar) m) as m'.
      destruct (IHrest _ _ _ _ _ _ _ _ _ eq_refl Hty' m' Hstop) as [[e' r' s'] [le' tr']].
      unshelve eexists {| head_task_end := e';
        head_task_red := C.dn_red_step Σ Γ _ _ _
          (C.dn_upI_upI Σ Γ _ _ _ _ _ _ _ _ _ _ _ _ Hty Hty' d cov) r';
        head_task_stop := s' |}.
      split; [revert le'; unfold template_head_task_size; simpl; unfold pick; cbn [head_judgment]; hlia2|exact tr'].
Qed.


Lemma template_upI_instance Γ i u u' a b w args md id :
  declared_inductive Σ i md id -> typing Σ Γ (tUpI i u u' a b) (tInd i w args) ->
  PCUICDeepNormal.iota_instance_eqb Σ i md id u' w = true.
Proof.
  intros declared typed.
  destruct (ComputationalSoundness.typing_principal typed) as [A [head [principal chain]]].
  depelim head.
  destruct (annotated_typing_boundary principal) as [r sorted].
  destruct (annotated_typing_boundary typed) as [r' sortedTarget].
  exact (PCUICCertifiedHeadComputation.chain_nodes_iota_instance wfΣ hNorm hInj _ _ _ _ _ _ _ _ _ _ declared sorted sortedTarget chain).
Qed.

(** A head task of a coercion over a stuck body gives a head task of the
    body, no larger, whose end is below the coercion's end up to the
    relation: [trans] erases the coercion, and the pushes at the end
    (into a constructor, or merging two coercions) are absorbed by the
    relation (lemma R above). *)
Lemma template_upI_body_task j (red : C.certified_derivation Σ j) :
  forall Γ i v v1 c t2 E T, j = C.nj_red Γ (tUpI i v v1 c t2) E ->
  typing Σ Γ (tUpI i v v1 c t2) T -> upI_stuck_body t2 = true ->
  forall Hstop : C.whnf Σ Γ E,
  ∑ h : template_head_task (Σ := Σ) Γ t2,
    (template_head_task_size h <= hsize j red + hsz Hstop) *
    (forall cw, below cw (trans h.(head_task_end)) -> below cw (trans E)).
Proof.
  induction red; intros Γz iz vz v1z cz tz Ez Tz Ej Hty stb Hstop;
    try discriminate Ej; noconf Ej.
  - depelim Hstop. all: try solve [exfalso; spine_absurd].
    + exfalso. depelim Hstop; spine_absurd.
    + unshelve eexists {| head_task_end := tz; head_task_red := C.dn_red_refl Σ Γ tz;
        head_task_stop := Hstop |}.
      split; [unfold template_head_task_size; cbn; hlia2|intros cw r; exact r].
  - match goal with s : C.certified_derivation Σ (C.nj_step _ _ _) |- _ => rename s into step end.
    match goal with r : C.certified_derivation Σ (C.nj_red _ _ _) |- _ => rename r into rest end.
    match goal with IH : context [hsize _ rest] |- _ => rename IH into IHrest end.
    pose proof (hsize_positive _ rest). pose proof (hsize_positive _ Hstop).
    depelim step. all: try solve [exfalso; spine_absurd]; try discriminate.
    + (* the body steps under the coercion *)
      match goal with s : C.certified_derivation Σ (C.nj_step _ tz ?y) |- _ =>
        rename s into bstep; rename y into tz' end.
      assert (Hty1 : typing Σ Γ (tUpI iz vz v1z cz tz') Tz) by (eapply template_upI_body_step_typed; eassumption).
      destruct (upI_stuck_body tz') eqn:st'.
      * destruct (IHrest _ _ _ _ _ _ _ _ eq_refl Hty1 st' Hstop) as [[e' r' s'] [le' tr']].
        unshelve eexists {| head_task_end := e';
          head_task_red := C.dn_red_step Σ Γ _ _ _ bstep r'; head_task_stop := s' |}.
        split; [revert le'; unfold template_head_task_size; simpl; unfold pick; cbn [head_judgment]; hlia2|exact tr'].
      * destruct tz';
          try discriminate st'.
        all: depelim rest;
          [exfalso; depelim Hstop; try spine_absurd; try discriminate; match goal with h : C.certified_derivation Σ (C.nj_whne _ _) |- _ => depelim h; spine_absurd end|].
        all: match goal with s : C.certified_derivation Σ (C.nj_step _ _ _) |- _ => depelim s end;
          try solve [exfalso; spine_absurd]; try discriminate.
        -- (* the body reached a constructor: the coercion pushes into it *)
           match goal with r : C.certified_derivation Σ (C.nj_red _ _ _) |- _ => depelim r end; [|exfalso; match goal with s : C.certified_derivation Σ (C.nj_step _ _ _) |- _ =>
             exact (PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj (C.dn_whnf_construct Σ Γ _ _ _ _) s) end].
           unshelve eexists {| head_task_end := _;
             head_task_red := C.dn_red_step Σ Γ _ _ _ bstep (C.dn_red_refl Σ Γ _);
             head_task_stop := C.dn_whnf_construct Σ Γ _ _ _ _ |}.
           split.
           ++ unfold template_head_task_size; cbn [head_task_red head_task_stop].
              rw !size_red_step. simpl; unfold pick; cbn [head_judgment]; hlia2.
           ++ intros cw r. cbn [head_task_end] in r |- *.
              eapply template_cov_below_upI_construct; eassumption.
        -- (* the body reached a coercion: the two merge, at a target above
              the inner one *)
           match goal with c : ind_cov _ _ _ = Some _ |- _ => rename c into cov end.
           match goal with r : C.certified_derivation Σ (C.nj_red _ _ _) |- _ => rename r into rest2 end.
           destruct (PCUICAlphaAdmissible.inversion_tUpI Hty1) as
             (md & id & cv0 & s0 & hd & hcov & _ & _ & hcmp & hbody & _ & _ & _).
           assert (m1 : template_masked_leq universes iz u' vz = Some true).
           { eapply template_universes_masked_of_iota; [exact hd|].
             eapply template_upI_instance; [exact hd|exact hbody]. }
           assert (m2 : template_masked_leq universes iz vz v1z = Some true)
             by exact (template_universes_masked_of_cov _ _ _ _ _ _ hd hcov hcmp).
           assert (m3 : template_masked_leq universes iz v1z
               (upI_upI_target (ind_var iz mdecl idecl) u v1z) = Some true).
           { pose proof (fun v' => PCUICCovariantPushCore.ind_var_cov_at iz mdecl idecl v' _ cov) as vc.
             revert vc. generalize (ind_var iz mdecl idecl). intros o vc.
             destruct o as [cv'|]; cbn [upI_upI_target]; [|apply template_universes_masked_refl].
             pose proof (vc _ eq_refl) as cov'.
             rewrite cov in cov'. noconf cov'.
             pose proof (template_upI_cov_length _ _ _ _ _ _ _ _ _ _ d cov Hty1) as len.
             exact (template_universes_masked_of_cov _ _ _ _ _ _ d cov (fst (template_cov_join_cmp cv v1z u len))). }
           destruct (template_upI_retarget _ rest2 _ _ _ _ _ _ _ u' _ eq_refl hbody
             (template_universes_masked_trans _ _ _ _ m1 (template_universes_masked_trans _ _ _ _ m2 m3)) Hstop)
             as [[e' r' s'] [le' tr']].
           unshelve eexists {| head_task_end := e';
             head_task_red := C.dn_red_step Σ Γ _ _ _ bstep r'; head_task_stop := s' |}.
           split; [|exact tr'].
           revert le'; unfold template_head_task_size; cbn [head_task_red head_task_stop].
           rw !size_red_step. simpl; unfold pick; cbn [head_judgment]; hlia2.
    + (* the coercion is the identity: the body is the reduct *)
      exists {| head_task_end := _; head_task_red := rest; head_task_stop := Hstop |}.
      split; [|intros cw r; exact r].
      unfold template_head_task_size; cbn [head_task_red head_task_stop].
      rw !size_red_step. simpl; unfold pick; cbn [head_judgment]; hlia2.
Qed.

Lemma template_trans_case_context_assumptions params u ctx :
  is_assumption_context ctx = true ->
  Forall (fun d => d.(B.decl_body) = None) (trans_local (inst_case_context params u ctx)).
Proof.
  unfold inst_case_context. generalize (List.rev params) as s. intros s.
  induction ctx as [|[na [b|] ty] ctx IH]; cbn [is_assumption_context decl_body]; intros h.
  - constructor.
  - discriminate.
  - rewrite PCUICUnivSubst.subst_instance_cons PCUICEnvironment.subst_context_snoc. constructor; [reflexivity|exact (IH h)].
Qed.

(** Iota, up to the relation: the input's scrutinee exposes a constructor
    below the scrutinee, its instance is below the match's, and its fields
    are related, so the input contracts to a term below the reduct. *)
Theorem template_cov_prefix_iota Γ ci p brs md id br k inst args T
  (declared : declared_inductive Σ ci.(ci_ind) md id)
  (relevant : id.(ind_relevance) = Relevant)
  (branch : nth_error brs k = Some br)
  (arity : #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat)
  (typed : typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k inst args) brs) T) Γ' :
  template_cov_prefix (declarations := declarations) universes Γ'
    (trans (tCase ci p (tConstruct ci.(ci_ind) k inst args) brs))
    (trans (iota_red ci.(ci_npar) p args br)).
Proof.
  pose proof (instances := template_iota_instance_leq wfΣ hInj hNorm typed).
  destruct (ComputationalSoundness.annotated_case_parts typed)
    as [ps [md0 [id0 [actual [returned [scrutinee [side branches]]]]]]].
  assert (same : md0 = md /\ id0 = id).
  { pose proof actual as left. pose proof declared as right.
    unshelve eapply declared_inductive_to_gen in left; tea.
    unshelve eapply declared_inductive_to_gen in right; tea.
    exact (PCUICGlobalEnv.declared_inductive_inj right left). }
  destruct same as [-> ->].
  destruct (PCUICBranchInstantiation.inversion_tConstruct_decl scrutinee) as [md0 [id0 [cd [constructor consistent0]]]].
  assert (same : md0 = md /\ id0 = id).
  { pose proof (proj1 constructor) as left. pose proof declared as right.
    unshelve eapply declared_inductive_to_gen in left; tea.
    unshelve eapply declared_inductive_to_gen in right; tea.
    exact (PCUICGlobalEnv.declared_inductive_inj right left). }
  destruct same as [-> ->].
  pose proof (parameters := template_case_parameters wfΣ declared side).
  assert (consistent : consistent_instance_ext Σ md.(ind_universes) p.(puinst)).
  { destruct side. assumption. }
  assert (npars : md.(ind_npars) = ci.(ci_npar)).
  { destruct side. assumption. }
  destruct branches as [size branches_typed].
  pose proof (shape := (All_Forall.All2i_nth_error branches_typed (proj2 constructor) branch).1).
  destruct (template_declared_inductive wfΣ translated declared) as [rawmd [rawid [[block raw] lookup]]].
  pose proof (fields := template_fields_context_branch _ _ _ _ _ _ block consistent parameters shape).
  destruct (template_iota_substitution ci.(ci_npar) p br args arity) as [values [computed reduct]].
  rewrite -reduct.
  intros w rel. cbn [trans] in rel.
  inversion rel as [| | | | | | | |ci0 pw p' cw c' brsw brs' predicate scrut branches_rel| | | | |];
    subst; try (cbn in *; discriminate).
  rewrite ?trans_mkApps in scrut. cbn [trans] in scrut.
  destruct (template_cov_below_construct_spine _ _ _ _ _ scrut) as (uw & xs & -> & instance & spine).
  destruct (template_forall2_nth_error branches_rel k) as [[_ none]|(bw & b' & foundw & found' & [names body])].
  { rewrite nth_error_map branch in none. discriminate. }
  rewrite nth_error_map branch in found'. injection found' as <-. cbn in names, body.
  rewrite (template_cov_npars_declared wfΣ translated declared) npars in spine.
  (* The fields of the input's branch, below those of the branch. *)
  assert (related : exists fw, template_fields_context ci.(ci_ind) pw.(Ast.puinst) rawmd
      (trans_constructor_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
        (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd)
      pw.(Ast.pparams) bw.(Ast.bcontext) = Some fw /\
      template_ctx_rel below fw (trans_local (inst_case_branch_context p br)) /\
      template_masked_leq universes ci.(ci_ind) uw pw.(Ast.puinst) = Some true /\
      Forall2 below (skipn ci.(ci_npar) xs) (skipn ci.(ci_npar) (map trans args))).
  { rewrite names. unfold template_cov_instance in instance.
    inversion predicate as [? ? cov upper count _ _ _|? ? plain uinst params _ _ _]; subst; cbn in *.
    - assert (cov' : template_cov_block universes ci.(ci_ind) = true).
      { unfold template_cov_case_block in cov. now apply andb_prop in cov as [cov _]. }
      clear cov. rename cov' into cov.
      rewrite cov in instance spine.
      destruct (PCUICCumulativitySpec.ind_cov ci.(ci_ind) md id) as [v|] eqn:hcov.
      2:{ exfalso. unfold template_cov_block in cov.
          change (template_cov_mask universes ci.(ci_ind)) with
            (PCUICToTemplateMovable.mask_lookup (pcuic_cov_masks_of Σ.1.(PCUICEnvironment.declarations)) ci.(ci_ind)) in cov.
          rewrite (TemplateInstanceMasks.pcuic_cov_masks_lookup Σ wfΣ _ _ _ declared) hcov in cov. discriminate. }
      destruct (template_cov_case_branches declared hcov typed) as [_ assumptions].
      pose proof (forallb_nth_error _ _ k assumptions) as here. rewrite branch in here. cbn in here.
      destruct (template_fields_context_assumptions declarations universes _ pw.(Ast.puinst) _ _ _ _ (map trans p.(pparams)) _ _
        count (template_trans_case_context_assumptions _ _ _ here) fields)
        as [fw [fw_found fw_rel]].
      exists fw. repeat split; [exact fw_found|exact fw_rel| |exact (template_cov_fields_skipn _ _ _ _ spine)].
      exact (template_universes_masked_trans _ _ _ _ instance (template_universes_masked_trans _ _ _ _ instances upper)).
    - assert (plain' : template_cov_block universes ci.(ci_ind) = false).
      { unfold template_cov_case_block in plain. rewrite lookup in plain.
        rewrite (template_translated_relevance _ _ _ _ _ _ raw) relevant andb_true_r in plain. exact plain. }
      rewrite plain' in instance spine. subst uw. rewrite uinst.
      destruct (template_fields_context_plain declarations universes template_universes_masked_refl _ _ _ _ _ _ _ _ params fields) as [fw [fw_found fw_rel]].
      exists fw. repeat split; [exact fw_found|exact fw_rel|exact instances|].
      now apply Forall2_skipn. }
  destruct related as [fw [fw_found [fw_rel [leq args_rel]]]].
  destruct (template_ctx_rel_values below below (template_cov_below_subst0 declarations universes) _ _ _ _ _ fw_rel args_rel
    ltac:(rewrite -map_skipn; exact computed)) as [vw [vw_found vw_rel]].
  exists (Ast.subst0 vw bw.(Ast.bbody)). split.
  - exact (template_cov_below_subst0 declarations universes _ _ _ _ body vw_rel).
  - intros result execution.
    eapply template_generic_iota; [exact lookup| | | |
      exact foundw| |exact fw_found|exact vw_found|exact execution].
    + now rw (template_translated_relevance _ _ _ _ _ _ raw) relevant.
    + apply (template_generic_whnf_atomic_spine declarations universes _ (Ast.tConstruct _ _ _) _ I).
    + exact leq.
    + rewrite (template_translated_inductive_constructors _ _ _ _ _ _ raw) nth_error_map (proj2 constructor). reflexivity.
Qed.

Lemma template_case_push_data Γ ci P u u' a b B A md id :
  declared_inductive Σ ci.(ci_ind) md id -> id.(ind_relevance) = Relevant ->
  typing Σ Γ (tCase ci P (tUpI ci.(ci_ind) u u' a b) B) A ->
  ∑ cv, (ind_cov ci.(ci_ind) md id = Some cv) ×
   TypingCertificates.whred1 Σ Γ (tCase ci P (tUpI ci.(ci_ind) u u' a b) B)
     (tCase ci (case_down_predicate ci md u u' a P) b (case_down_branches ci md id u u' a B)) ×
   typing Σ Γ (tCase ci (case_down_predicate ci md u u' a P) b (case_down_branches ci md id u u' a B)) A ×
   cmp_universe_instance_cov Σ cv u u' ×
   (PCUICDeepNormal.iota_instance_eqb Σ ci.(ci_ind) md id u' P.(puinst) = true) ×
   (#|P.(pparams)| = ind_npars md) × (ind_npars md <= #|a|) ×
   (#|a| = #|P.(pparams) ++ P.(pindices)|) × (#|B| = #|id.(ind_ctors)|).
Proof.
  intros hd relevant typed.
  destruct (ComputationalSoundness.annotated_case_parts typed) as [ps [md0 [id0 [d0 [_ [hscr [hside _]]]]]]].
  destruct (PCUICGlobalEnv.declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d0)) as [e0 e1]. subst md0 id0.
  destruct (PCUICAlphaAdmissible.inversion_tUpI hscr) as (md1 & id1 & cv & s & hd1 & hv1 & cu & cu' & hcv & hb & hargs & hT & hU).
  destruct (PCUICGlobalEnv.declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd1)) as [e0 e1]. subst md1 id1.
  pose proof (pushed := PCUICUpInjectivityCasePush.case_push_typed_up wfΣ hNorm hInj hUp hd hv1 typed).
  destruct (template_cov_case_branches hd hv1 typed) as [len assum].
  pose proof hside as [enp wpred].
  pose proof (wf_predicate_length_pars wpred) as hlp.
  pose proof (template_ind_args_count _ _ _ _ _ _ _ hd hb) as ca.
  pose proof (template_ind_args_count _ _ _ _ _ _ _ hd hscr) as cp.
  assert (hnp := PCUICGlobalEnv.declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 hd)).
  exists cv. split; [exact hv1|]. split.
  { exact (TypingCertificates.dn_upI_case Σ Γ ci P b B u u' a md id cv A typed pushed hd relevant hv1 len assum). }
  split; [exact pushed|]. split; [exact hcv|]. split.
  { exact (template_upI_instance _ _ _ _ _ _ _ _ _ _ hd hscr). }
  split; [exact hlp|]. split.
  { rw ca /app_context context_assumptions_app. lia. }
  split; [lia|exact len].
Qed.


(** The push of a coercion out of a matched scrutinee (rule [dn_upI_case])
    is seen by Template as the same match at an instance below, with other
    parameters and indices: an input below the match is below the pushed
    one (note 201.30). *)
Lemma template_trans_case_down_return ci md u u' a P :
  trans (case_down_predicate ci md u u' a P).(preturn) = trans P.(preturn).
Proof.
  unfold case_down_predicate; cbn [preturn pcontext].
  destruct #|pcontext P| as [|m]; [reflexivity|].
  rewrite TemplateConversionFoundations.TemplateConversionTranslation.trans_subst. cbn [map].
  change (trans (tUpI ci.(ci_ind) u u' (map (lift0 (S m)) (firstn (ind_npars md) a) ++ List.rev (map tRel (seq 1 m))) (tRel 0)))
    with (trans (tRel 0)).
  change [trans (tRel 0)] with (map trans (map tRel (seq 0 1))).
  rewrite <- TemplateConversionFoundations.TemplateConversionTranslation.trans_subst. f_equal. exact (PCUICErasureSimulation.subst_rels_lift_id _ 1 0).
Qed.

Lemma template_trans_case_down_branches ci md id u u' a B :
  #|B| = #|id.(ind_ctors)| ->
  map template_erased_branch (case_down_branches ci md id u u' a B) = map template_erased_branch B.
Proof.
  unfold case_down_branches. generalize (ind_ctors id).
  induction B as [|br B IH]; intros [|cd ctors] hl; cbn in hl; try lia; cbn; auto.
  f_equal; [|apply IH; lia].
  unfold template_erased_branch, case_down_branch; cbn [bcontext bbody]. f_equal.
  rewrite TemplateConversionFoundations.TemplateConversionTranslation.trans_subst map_rev template_trans_ctor_up_fields map_rev rev_involutive.
  rewrite <- TemplateConversionFoundations.TemplateConversionTranslation.trans_subst. f_equal.
  pose proof (PCUICErasureSimulation.subst_rels_lift_id (bbody br) #|bcontext br| 0) as e.
  rewrite Nat.add_0_r in e. exact e.
Qed.

(** Stripping the coercions at the matched block off a scrutinee. *)
Fixpoint template_strip_upI (i : inductive) (t : term) : term :=
  match t with
  | tUpI j u u' a b => if eqb i j then template_strip_upI i b else t
  | _ => t
  end.

Lemma template_strip_trans i t : trans (template_strip_upI i t) = trans t.
Proof.
  induction t; cbn [template_strip_upI]; try reflexivity.
  destruct (eqb i ind); [|reflexivity]. etransitivity; [eassumption|reflexivity].
Qed.

Lemma template_strip_not_at i t : upI_at i t = false -> template_strip_upI i t = t.
Proof. destruct t; cbn; try reflexivity. intro e. now rewrite e. Qed.

(** How the pushes move the predicate and branches of a match, as seen by
    an input below. *)
Definition template_case_moved ci P P' B B' : Prop :=
  (forall pw, template_cov_predicate declarations universes below ci.(ci_ind) pw (template_erased_predicate P) ->
     template_cov_predicate declarations universes below ci.(ci_ind) pw (template_erased_predicate P')) /\
  map template_erased_branch B' = map template_erased_branch B.

Lemma template_case_moved_refl ci P B : template_case_moved ci P P B B.
Proof. split; [now intros|reflexivity]. Qed.

Lemma template_case_moved_trans ci P1 P2 P3 B1 B2 B3 :
  template_case_moved ci P1 P2 B1 B2 -> template_case_moved ci P2 P3 B2 B3 -> template_case_moved ci P1 P3 B1 B3.
Proof. intros [f e] [g e']. split; [auto|congruence]. Qed.

Lemma template_cov_predicate_puinst ind pw P :
  template_cov_predicate declarations universes below ind pw (template_erased_predicate P) ->
  template_masked_leq universes ind P.(puinst) pw.(Ast.puinst) = Some true.
Proof.
  intro hp. inversion hp as [? ? _ upper _ _ _ _|? ? _ same _ _ _ _]; subst; [exact upper|].
  cbn in same. rewrite same. apply template_universes_masked_refl.
Qed.

Lemma template_case_push_moved Γ ci P u u' a b B A md id :
  declared_inductive Σ ci.(ci_ind) md id -> id.(ind_relevance) = Relevant ->
  typing Σ Γ (tCase ci P (tUpI ci.(ci_ind) u u' a b) B) A ->
  template_case_moved ci P (case_down_predicate ci md u u' a P) B (case_down_branches ci md id u u' a B).
Proof.
  intros hd relevant typed.
  destruct (template_case_push_data Γ ci P u u' a b B A md id hd relevant typed)
    as (cv & hcov & _ & _ & hcmp & hiota & hpars & hnp & hlen & hbr).
  destruct (template_declared_inductive wfΣ translated hd)
    as [rawmd [rawid [[block metadata] lookup]]].
  assert (cblock : template_cov_case_block declarations universes ci.(ci_ind) = true).
  { unfold template_cov_case_block. rewrite lookup (template_translated_relevance _ _ _ _ _ _ metadata) relevant.
    unfold template_cov_block.
    change (template_cov_mask universes ci.(ci_ind)) with
      (PCUICToTemplateMovable.mask_lookup (pcuic_cov_masks_of Σ.1.(PCUICEnvironment.declarations)) ci.(ci_ind)).
    rewrite (TemplateInstanceMasks.pcuic_cov_masks_lookup Σ wfΣ _ _ _ hd) hcov. reflexivity. }
  split; [|exact (template_trans_case_down_branches _ _ _ _ _ _ _ hbr)].
  intros pw hp.
  inversion hp as [pw0 pt0 cb upper count inv ctx ret|pw0 pt0 plain _ _ _ _ _]; subst; [|congruence].
  apply template_cov_predicate_block; [exact cblock| | | | |].
  - cbn [template_erased_predicate case_down_predicate Ast.puinst puinst] in *.
    refine (template_universes_masked_trans _ _ _ _ (template_universes_masked_of_cov _ _ _ _ _ _ hd hcov hcmp) _).
    exact (template_universes_masked_trans _ _ _ _ (template_universes_masked_of_iota _ _ _ _ _ hd hiota) upper).
  - cbn [template_erased_predicate case_down_predicate Ast.pparams pparams] in *.
    rewrite count length_map length_map length_firstn. lia.
  - cbn [template_erased_predicate case_down_predicate Ast.pinvert] in *.
    assert (ft : forall (xs ys : list Ast.term), #|xs| = #|ys| -> Forall2 (fun _ _ => True) xs ys).
    { clear. induction xs as [|x xs IH]; intros [|y ys]; cbn; intros e; try lia; constructor; auto. }
    inversion inv as [xs ys f e1 e2|]. constructor. apply ft.
    rewrite (Forall2_length f) length_map length_map length_skipn hlen length_app hpars. lia.
  - exact ctx.
  - cbn [template_erased_predicate Ast.preturn] in *. rewrite template_trans_case_down_return. exact ret.
Qed.

Lemma template_red_concat j (r1 : C.certified_derivation Σ j) :
  forall Γ t u v, j = C.nj_red Γ t u -> C.whred Σ Γ u v -> C.whred Σ Γ t v.
Proof.
  induction r1; intros ΓX tX uX vX ej r2; try discriminate ej; noconf ej.
  - exact r2.
  - match goal with s : C.certified_derivation Σ (C.nj_step _ _ _),
      IH : context [C.nj_red _ _ _ = C.nj_red _ _ _ -> _] |- _ =>
      exact (C.dn_red_step Σ _ _ _ _ s (IH _ _ _ _ eq_refl r2)) end.
Qed.

Lemma template_red_first Γ c e (r : C.whred Σ Γ c e) :
  0 < template_red_length r -> ∑ c1, C.whred1 Σ Γ c c1 × C.whred Σ Γ c1 e.
Proof.
  intro h. depelim r.
  - unfold template_red_length in h. cbn in h. lia.
  - eexists; split; eassumption.
Qed.

(** Pushing every coercion at the matched block out of a scrutinee. *)
Lemma template_case_push_all Γ ci md id (hd : declared_inductive Σ ci.(ci_ind) md id)
  (relevant : id.(ind_relevance) = Relevant) w
  (ready : forall P x B, template_wrap_ready (Σ := Σ) w (tCase ci P x B)) x :
  forall P B A, typing Σ Γ (tCase ci P x B) A ->
  ∑ P' B', C.whred Σ Γ (template_wrap w (tCase ci P x B))
      (template_wrap w (tCase ci P' (template_strip_upI ci.(ci_ind) x) B')) ×
    template_case_moved ci P P' B B' × typing Σ Γ (tCase ci P' (template_strip_upI ci.(ci_ind) x) B') A.
Proof.
  induction x; intros P B A typed;
    try (exists P, B; split; [exact (C.dn_red_refl Σ Γ _)|split; [apply template_case_moved_refl|exact typed]]).
  cbn [template_strip_upI]. destruct (eqb ci.(ci_ind) ind) eqn:e.
  2:{ exists P, B. split; [exact (C.dn_red_refl Σ Γ _)|split; [apply template_case_moved_refl|exact typed]]. }
  apply eqb_eq in e. subst ind.
  destruct (template_case_push_data Γ ci P _ _ _ x B A md id hd relevant typed)
    as (cv & _ & step & typed' & _).
  pose proof (moved := template_case_push_moved Γ ci P _ _ _ x B A md id hd relevant typed).
  destruct (IHx _ _ _ typed') as (P' & B' & red & moved' & typed'').
  exists P', B'. split; [exact (C.dn_red_step Σ Γ _ _ _ (template_wrap_step Γ w _ _ (ready _ _ _) step) red)|].
  split; [exact (template_case_moved_trans _ _ _ _ _ _ _ moved moved')|exact typed''].
Qed.

Lemma template_cov_below_upI_case Γ ci P u u' a b B A md id :
  declared_inductive Σ ci.(ci_ind) md id -> id.(ind_relevance) = Relevant ->
  typing Σ Γ (tCase ci P (tUpI ci.(ci_ind) u u' a b) B) A ->
  forall cw, below cw (trans (tCase ci P (tUpI ci.(ci_ind) u u' a b) B)) ->
  below cw (trans (tCase ci (case_down_predicate ci md u u' a P) b (case_down_branches ci md id u u' a B))).
Proof.
  intros hd relevant typed cw rel.
  destruct (template_case_push_data Γ ci P u u' a b B A md id hd relevant typed)
    as (cv & hcov & _ & _ & hcmp & hiota & hpars & hnp & hlen & hbr).
  destruct (template_declared_inductive wfΣ translated hd)
    as [rawmd [rawid [[block metadata] lookup]]].
  assert (cblock : template_cov_case_block declarations universes ci.(ci_ind) = true).
  { unfold template_cov_case_block. rewrite lookup (template_translated_relevance _ _ _ _ _ _ metadata) relevant.
    unfold template_cov_block.
    change (template_cov_mask universes ci.(ci_ind)) with
      (PCUICToTemplateMovable.mask_lookup (pcuic_cov_masks_of Σ.1.(PCUICEnvironment.declarations)) ci.(ci_ind)).
    rewrite (TemplateInstanceMasks.pcuic_cov_masks_lookup Σ wfΣ _ _ _ hd) hcov. reflexivity. }
  change (trans (tCase ci P (tUpI ci.(ci_ind) u u' a b) B)) with
    (Ast.tCase ci (template_erased_predicate P) (trans b) (map template_erased_branch B)) in rel.
  change (trans (tCase ci (case_down_predicate ci md u u' a P) b (case_down_branches ci md id u u' a B))) with
    (Ast.tCase ci (template_erased_predicate (case_down_predicate ci md u u' a P)) (trans b)
      (map template_erased_branch (case_down_branches ci md id u u' a B))).
  rewrite (template_trans_case_down_branches _ _ _ _ _ _ _ hbr).
  inversion rel as [| | | | | | | | ci0 pw pt cw0 ct brsw brst hp hc hb | | | | | ha]; subst; [|discriminate].
  constructor; [|exact hc|exact hb].
  inversion hp as [pw0 pt0 cb upper count inv ctx ret|pw0 pt0 plain _ _ _ _ _]; subst; [|congruence].
  apply template_cov_predicate_block; [exact cblock| | | | |].
  - cbn [template_erased_predicate case_down_predicate Ast.puinst puinst] in *.
    refine (template_universes_masked_trans _ _ _ _ (template_universes_masked_of_cov _ _ _ _ _ _ hd hcov hcmp) _).
    exact (template_universes_masked_trans _ _ _ _ (template_universes_masked_of_iota _ _ _ _ _ hd hiota) upper).
  - cbn [template_erased_predicate case_down_predicate Ast.pparams pparams] in *.
    rewrite count length_map length_map length_firstn. lia.
  - cbn [template_erased_predicate case_down_predicate Ast.pinvert] in *.
    assert (ft : forall (xs ys : list Ast.term), #|xs| = #|ys| -> Forall2 (fun _ _ => True) xs ys).
    { clear. induction xs as [|x xs IH]; intros [|y ys]; cbn; intros e; try lia; constructor; auto. }
    inversion inv as [xs ys f e1 e2|]. constructor. apply ft.
    rewrite (Forall2_length f) length_map length_map length_skipn hlen length_app hpars. lia.
  - exact ctx.
  - cbn [template_erased_predicate Ast.preturn] in *. rewrite template_trans_case_down_return. exact ret.
Qed.

(** A match of a constructor application runs the same branch hat any
    instance of the constructor that passes the masked test (note 201.30). *)
Lemma template_case_ctor_instance_prefix Γ' ci pw k ur u0 xs bw md id :
  template_inductive declarations ci.(ci_ind) = Some (md,id) -> id.(Ast.Env.ind_relevance) = Relevant ->
  template_masked_leq universes ci.(ci_ind) ur pw.(Ast.puinst) = Some true ->
  template_masked_leq universes ci.(ci_ind) u0 pw.(Ast.puinst) = Some true ->
  template_generic_prefix declarations universes Γ'
    (Ast.tCase ci pw (Ast.mkApps (Ast.tConstruct ci.(ci_ind) k ur) xs) bw)
    (Ast.tCase ci pw (Ast.mkApps (Ast.tConstruct ci.(ci_ind) k u0) xs) bw).
Proof.
  intros declared relevant l1 l2 result execution.
  template_local_unfold execution.
  apply (template_local_returns_graph (request_whnf Γ' (Ast.tCase ci pw (Ast.mkApps (Ast.tConstruct ci.(ci_ind) k ur) xs) bw)) eq_refl).
  change (template_local_exec (TemplatePartial.p_case_step declarations universes TemplatePartial.call_whnf
    TemplatePartial.sort_of TemplatePartial.compare Γ' ci pw (Ast.mkApps (Ast.tConstruct ci.(ci_ind) k ur) xs) bw) result).
  change (template_local_exec (TemplatePartial.p_case_step declarations universes TemplatePartial.call_whnf
    TemplatePartial.sort_of TemplatePartial.compare Γ' ci pw (Ast.mkApps (Ast.tConstruct ci.(ci_ind) k u0) xs) bw) result) in execution.
  unfold TemplatePartial.p_case_step in execution |- *.
  cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution |- *.
  rewrite declared relevant in execution |- *.
  pose proof (w0 := template_generic_whnf_atomic_spine declarations universes Γ' (Ast.tConstruct ci.(ci_ind) k u0) xs I).
  destruct (template_generic_bind_inv declarations universes _ _ _ execution) as [[failed ->]|[value [first last]]].
  - exfalso. pose proof (template_local_functional _ _ _ w0 (template_generic_head_inv declarations universes _ _ _ failed)). discriminate.
  - pose proof (template_local_functional _ _ _ w0 (template_generic_head_inv declarations universes _ _ _ first)) as e.
    injection e as <-.
    eapply template_generic_bind;
      [apply template_generic_head, (template_generic_whnf_atomic_spine declarations universes Γ' (Ast.tConstruct ci.(ci_ind) k ur) xs I)|].
    destruct xs as [|x xs]; cbn [Ast.mkApps AstUtils.decompose_app] in last |- *;
      rewrite eqb_refl l1 in |- *; rewrite eqb_refl l2 in last; exact last.
Qed.

Lemma template_stuck_not_at i t : upI_stuck_body t = true -> upI_at i t = false.
Proof. destruct t; cbn; congruence. Qed.

(** The instance a coercion at the matched block targets, against the
    predicate instance of an input below. *)
Definition template_case_target ci (pw : Ast.predicate Ast.term) c : Prop :=
  forall u u' a b, c = tUpI ci.(ci_ind) u u' a b ->
  template_masked_leq universes ci.(ci_ind) u' pw.(Ast.puinst) = Some true.

(** A scrutinee [x] reached by the pushed match, against the endpoint [e]
    of the scrutinee: a result below [e] gives one below [x] that the
    Template match runs no later, in any context (note 201.51). *)
Definition template_case_reached (Γ : context) ci (pw : Ast.predicate Ast.term) e x : Prop :=
  forall Γ' bw rc, below rc (trans e) -> exists rc', below rc' (trans x) /\
    template_generic_prefix declarations universes Γ'
      (Ast.tCase ci pw rc bw) (Ast.tCase ci pw rc' bw).

Lemma template_case_reached_upI_construct Γ ci pw k u u' a u0 cargs T md id cd cv :
  typing Σ Γ (tUpI ci.(ci_ind) u u' a (tConstruct ci.(ci_ind) k u0 cargs)) T ->
  declared_constructor Σ (ci.(ci_ind), k) md id cd -> ind_cov ci.(ci_ind) md id = Some cv ->
  md.(ind_npars) <= #|cargs| -> md.(ind_npars) <= #|a| -> id.(ind_relevance) = Relevant ->
  template_masked_leq universes ci.(ci_ind) u' pw.(Ast.puinst) = Some true ->
  template_case_reached Γ ci pw (tConstruct ci.(ci_ind) k u'
    (ind_up_pars md id u u' (firstn md.(ind_npars) a)
     ++ ctor_up_fields ci.(ci_ind) md cd u u' (firstn md.(ind_npars) a) (skipn md.(ind_npars) cargs)))
    (tConstruct ci.(ci_ind) k u0 cargs).
Proof.
  intros ty hdc hcv hn ha relevant upper Γ' bw rc rel.
  destruct (PCUICAlphaAdmissible.inversion_tUpI ty)
    as (md0 & id0 & cv0 & s & hd0 & hv0 & _ & _ & hcmp & hb & hargs & _).
  destruct (PCUICGlobalEnv.declared_inductive_inj
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hdc.p1)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1].
  subst md0 id0.
  pose proof (PCUICCertifiedHeadComputation.certified_constructor_instance wfΣ hNorm hInj
    _ _ _ _ _ _ _ _ _ hdc.p1 hb) as iota.
  pose proof (template_universes_masked_trans _ _ _ _
    (template_universes_masked_of_iota _ _ _ _ _ hdc.p1 iota)
    (template_universes_masked_of_cov _ _ _ _ _ _ hdc.p1 hv0 hcmp)) as leq.
  assert (block : template_cov_block universes ci.(ci_ind) = true).
  { unfold template_cov_block.
    change (template_cov_mask universes ci.(ci_ind)) with
      (PCUICToTemplateMovable.mask_lookup (pcuic_cov_masks_of Σ.1.(PCUICEnvironment.declarations)) ci.(ci_ind)).
    rewrite (TemplateInstanceMasks.pcuic_cov_masks_lookup Σ wfΣ _ _ _ hdc.p1) hv0. reflexivity. }
  destruct (template_declared_inductive wfΣ translated hdc.p1)
    as [rawmd [rawid [[rblock metadata] lookup]]].
  assert (raw_relevant : rawid.(Ast.Env.ind_relevance) = Relevant).
  { now rw (template_translated_relevance _ _ _ _ _ _ metadata). }
  cbn [trans] in rel |- *.
  destruct (template_cov_below_construct_spine _ _ _ _ _ rel) as (uw & xs & -> & inst & spine).
  rewrite block in spine. unfold template_cov_instance in inst. rewrite block in inst.
  exists (Ast.mkApps (Ast.tConstruct ci.(ci_ind) k u0) xs). split.
  - apply template_cov_below_mkApps.
    + constructor. unfold template_cov_instance. rewrite block.
      apply template_universes_masked_refl.
    + cbn [template_cov_head]. rewrite block.
      rewrite (template_cov_npars_declared wfΣ translated hdc.p1) in spine |- *.
      rewrite map_app template_trans_ctor_up_fields in spine.
      rewrite <- (firstn_skipn md.(ind_npars) cargs). rewrite map_app.
      refine (template_cov_fields_params _ _ _ _ _ _ spine _ _).
      * rewrite length_map. unfold ind_up_pars, ind_up_args.
        rewrite PCUICCovariantPushCore.up_tel_length length_firstn. lia.
      * rewrite length_map length_firstn. lia.
  - exact (template_case_ctor_instance_prefix _ ci pw k uw u0 xs bw rawmd rawid lookup raw_relevant
      (template_universes_masked_trans _ _ _ _ inst upper)
      (template_universes_masked_trans _ _ _ _ leq upper)).
Qed.

(** Following the reduction of a scrutinee with the match pushed down to
    the stripped scrutinee at every step. *)
Lemma template_case_follow Γ ci md id w (hd : declared_inductive Σ ci.(ci_ind) md id)
  (relevant : id.(ind_relevance) = Relevant)
  (ready : forall P x B, template_wrap_ready (Σ := Σ) w (tCase ci P x B))
  j (red : C.certified_derivation Σ j) :
  forall c e, j = C.nj_red Γ c e -> forall T P B A pw, typing Σ Γ c T ->
  typing Σ Γ (tCase ci P (template_strip_upI ci.(ci_ind) c) B) A ->
  template_cov_predicate declarations universes below ci.(ci_ind) pw (template_erased_predicate P) ->
  template_case_target ci pw c ->
  ∑ P' x B', C.whred Σ Γ (template_wrap w (tCase ci P (template_strip_upI ci.(ci_ind) c) B))
      (template_wrap w (tCase ci P' x B')) ×
    (template_cov_predicate declarations universes below ci.(ci_ind) pw (template_erased_predicate P') /\
     map template_erased_branch B' = map template_erased_branch B /\
     template_case_reached Γ ci pw e x).
Proof.
  induction red; intros cX eX ej TX PX BX AX pw tc tp hp tg; try discriminate ej; noconf ej;
    match type of tc with typing _ _ ?c _ => rename c into cX end.
  - exists PX, (template_strip_upI ci.(ci_ind) cX), BX. split; [exact (C.dn_red_refl Σ Γ _)|].
    split; [exact hp|split; [reflexivity|]].
    intros Γ' bw rc hrc. exists rc. split; [now rewrite template_strip_trans|intros ? h; exact h].
  - match goal with s : C.certified_derivation Σ (C.nj_step _ _ _) |- _ => rename s into step end.
    match goal with r : C.certified_derivation Σ (C.nj_red _ _ _) |- _ => rename r into rest end.
    match goal with IH : context [C.nj_red _ _ _ = C.nj_red _ _ _ -> _] |- _ => rename IH into IHrest end.
    destruct (upI_at ci.(ci_ind) cX) eqn:hat.
    2:{ (* a step away from the matched block: the match follows it *)
      rewrite (template_strip_not_at _ _ hat) in tp |- *.
      pose proof (s' := C.dn_step_case Σ Γ ci PX cX _ BX TX md id hd relevant hat tc step).
      pose proof (tu := template_head_step_preserves_typing wfΣ hInj hNorm hComparison hUp tc step).
      pose proof (tp' := template_head_step_preserves_typing wfΣ hInj hNorm hComparison hUp tp s').
      destruct (template_case_push_all Γ ci md id hd relevant w ready _ _ _ _ tp')
        as (P1 & B1 & red1 & [moved_p moved_b] & typed1).
      assert (tg' : template_case_target ci pw u).
      { intros vq vq' aq bq ->.
        destruct (template_case_push_data _ _ _ _ _ _ _ _ _ _ _ hd relevant tp')
          as (cv & _ & _ & _ & _ & iota & _).
        exact (template_universes_masked_trans _ _ _ _
          (template_universes_masked_of_iota _ _ _ _ _ hd iota) (template_cov_predicate_puinst _ _ _ hp)). }
      destruct (IHrest _ _ eq_refl _ _ _ _ pw tu typed1 (moved_p pw hp) tg') as (P' & x & B' & red2 & hp' & hb' & reached).
      exists P', x, B'. split.
      + exact (C.dn_red_step Σ Γ _ _ _ (template_wrap_step Γ w _ _ (ready _ _ _) s')
          (template_red_concat _ red1 _ _ _ _ eq_refl red2)).
      + split; [exact hp'|split; [congruence|exact reached]]. }
    destruct cX; try discriminate hat. cbn [upI_at] in hat. apply eqb_eq in hat. subst ind.
    assert (es : forall u u' a b, template_strip_upI ci.(ci_ind) (tUpI ci.(ci_ind) u u' a b) =
      template_strip_upI ci.(ci_ind) b) by (intros; cbn [template_strip_upI]; now rewrite eqb_refl).
    depelim step. all: try solve [exfalso; spine_absurd].
    + (* the body steps under the coercion *)
      pose proof (nb := template_stuck_not_at ci.(ci_ind) _ e).
      rewrite es (template_strip_not_at _ _ nb) in tp |- *.
      destruct (PCUICAlphaAdmissible.inversion_tUpI tc) as (md0 & id0 & cv0 & s0 & hd0 & _ & _ & _ & _ & hbody & _).
      pose proof (s' := C.dn_step_case Σ Γ ci PX cX t' BX _ md id hd relevant nb hbody step).
      pose proof (tp' := template_head_step_preserves_typing wfΣ hInj hNorm hComparison hUp tp s').
      destruct (template_case_push_all Γ ci md id hd relevant w ready _ _ _ _ tp')
        as (P1 & B1 & red1 & [moved_p moved_b] & typed1).
      assert (tc' : typing Σ Γ (tUpI ci.(ci_ind) u0 u' args t') TX)
        by (eapply template_upI_body_step_typed; eassumption).
      rewrite <- (es u0 u' args t') in typed1.
      destruct (IHrest _ _ eq_refl _ _ _ _ pw tc' typed1 (moved_p pw hp)
        (fun vq vq' aq bq eq => ltac:(noconf eq; exact (tg _ _ _ _ eq_refl))))
        as (P' & x & B' & red2 & hp' & hb' & reached).
      rewrite es in red2.
      exists P', x, B'. split.
      * exact (C.dn_red_step Σ Γ _ _ _ (template_wrap_step Γ w _ _ (ready _ _ _) s')
          (template_red_concat _ red1 _ _ _ _ eq_refl red2)).
      * split; [exact hp'|split; [congruence|exact reached]].
    + (* the coercion pushes into a constructor *)
      match goal with r : C.certified_derivation Σ (C.nj_red _ _ _) |- _ => depelim r end;
        [|exfalso; match goal with s : C.certified_derivation Σ (C.nj_step _ _ _) |- _ =>
          exact (PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj (C.dn_whnf_construct Σ Γ _ _ _ _) s) end].
      match goal with dc : declared_constructor _ _ ?m ?i _ |- _ =>
        destruct (PCUICGlobalEnv.declared_inductive_inj
          (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
          (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) dc.p1)) as [em ei]; subst m i end.
      rewrite es. cbn [template_strip_upI].
      eexists PX, _, BX. split; [exact (C.dn_red_refl Σ Γ _)|].
      split; [exact hp|split; [reflexivity|]].
      eapply template_case_reached_upI_construct; try eassumption. exact (tg _ _ _ _ eq_refl).
    + (* the coercion is the identity *)
      rewrite es in tp |- *.
      destruct (PCUICAlphaAdmissible.inversion_tUpI tc) as (md0 & id0 & cv0 & s0 & hd0 & _ & _ & _ & _ & hbody & _).
      rename e into hiota; rename d into hdd.
      exact (IHrest _ _ eq_refl _ _ _ _ pw hbody tp hp (fun vq vq' aq bq eq => ltac:(subst;
        exact (template_universes_masked_trans _ _ _ _
          (template_universes_masked_of_iota _ _ _ _ _ hdd (template_upI_instance _ _ _ _ _ _ _ _ _ _ hdd hbody))
          (template_universes_masked_trans _ _ _ _ (template_universes_masked_of_iota _ _ _ _ _ hdd hiota)
            (tg _ _ _ _ eq_refl)))))).
    + (* two coercions merge *)
      rename e into cov. rename t1 into tc'.
      rewrite !es in tp |- *.
      assert (m3 : template_masked_leq universes ci.(ci_ind)
          (upI_upI_target (ind_var ci.(ci_ind) mdecl idecl) u1 u') u' = Some true).
      { pose proof (fun v' => PCUICCovariantPushCore.ind_var_cov_at ci.(ci_ind) mdecl idecl v' _ cov) as vc.
        revert vc. generalize (ind_var ci.(ci_ind) mdecl idecl). intros o vc.
        destruct o as [cv'|]; cbn [upI_upI_target]; [|apply template_universes_masked_refl].
        pose proof (vc _ eq_refl) as cov'.
        rewrite cov in cov'. noconf cov'.
        pose proof (template_upI_cov_length _ _ _ _ _ _ _ _ _ _ d cov tc) as len.
        exact (template_universes_masked_of_cov _ _ _ _ _ _ d cov (snd (template_cov_join_cmp cv u' u1 len))). }
      rewrite <- (es u1 (upI_upI_target (ind_var ci.(ci_ind) mdecl idecl) u1 u') cargs0 t) in tp.
      destruct (IHrest _ _ eq_refl _ _ _ _ pw tc' tp hp
        (fun vq vq' aq bq eq => ltac:(noconf eq;
          exact (template_universes_masked_trans _ _ _ _ m3 (tg _ _ _ _ eq_refl)))))
        as (P' & x & B' & red2 & hp' & hb' & reached).
      rewrite es in red2.
      exists P', x, B'. split; [exact red2|split; [exact hp'|split; [exact hb'|exact reached]]].
Qed.
(** Frames at an argument of a spine whose head is no covariant constructor. *)
Lemma template_cov_argument_frame Γ' v pre x suffix x'
  (not_app : forall g ys, v <> Ast.tApp g ys) (head : template_cov_head universes v = None)
  (equal : forall wv, below wv v -> forall wpre wx wsuf rc, #|wpre| = #|pre| ->
     template_generic_head_equal declarations universes Γ' wx rc ->
     template_generic_head_equal declarations universes Γ'
       (Ast.mkApps wv (wpre ++ wx :: wsuf)) (Ast.mkApps wv (wpre ++ rc :: wsuf))) :
  template_cov_frame Γ' (Ast.mkApps v (pre ++ x :: suffix)) (Ast.mkApps v (pre ++ x' :: suffix)) x x'.
Proof.
  intros w rel.
  assert (spine : template_cov_spine_head v = None).
  { destruct v; try exact head. exfalso. eapply not_app. reflexivity. }
  destruct (template_cov_below_mkApps_inv w v (pre ++ x :: suffix)
    ltac:(destruct pre; discriminate) spine rel) as (wv & ws & -> & rel_v & rel_args).
  destruct (Forall2_app_inv_r _ _ rel_args) as (ws1 & ws2 & rel1 & rel2 & ->).
  inversion rel2 as [|wx ? wsuf ? rel_x rel_suf]; subst.
  assert (wv_head : template_cov_head universes wv = None).
  { destruct (template_cov_head universes wv) as [ind|] eqn:E; [|reflexivity].
    rewrite (template_cov_head_below _ _ _ rel_v E) in head. discriminate. }
  exists wx, (fun r => Ast.mkApps wv (ws1 ++ r :: wsuf)). split; [reflexivity|split; [exact rel_x|]].
  intros rc rel_rc. split.
  - apply template_cov_below_mkApps; [exact rel_v|]. rewrite wv_head.
    apply Forall2_app; [exact rel1|constructor; assumption].
  - apply equal; [exact rel_v|exact (Forall2_length rel1)].
Qed.

Lemma template_telescope_binder_below k w v :
  below w v -> template_telescope_binder k w = template_telescope_binder k v.
Proof.
  intro rel. induction rel in k |- *; cbn; try reflexivity.
  all: first [(destruct k; [reflexivity|eauto]) | eauto].
Qed.

Lemma template_fix_below_unfold (es ds : TemplateConversion.B.mfixpoint TemplateConversion.T.term) idx narg fn :
  Forall2 (fun d e => d.(TemplateConversion.B.dname) = e.(TemplateConversion.B.dname) /\
    d.(TemplateConversion.B.rarg) = e.(TemplateConversion.B.rarg) /\
    below d.(TemplateConversion.B.dtype) e.(TemplateConversion.B.dtype) /\
    below d.(TemplateConversion.B.dbody) e.(TemplateConversion.B.dbody)) es ds ->
  template_unfold false ds idx = Some (narg, fn) ->
  (exists fn', template_unfold false es idx = Some (narg, fn')) /\
  template_fix_relevance es idx = template_fix_relevance ds idx.
Proof.
  intro rel.
  assert (pick : forall i d, nth_error ds i = Some d -> exists e, nth_error es i = Some e /\
     e.(TemplateConversion.B.rarg) = d.(TemplateConversion.B.rarg) /\
     below e.(TemplateConversion.B.dtype) d.(TemplateConversion.B.dtype)).
  { clear -rel. induction rel as [|e0 d0 es0 ds0 h0 _ IH]; intros [|i] d' nd'; cbn in nd'; try discriminate.
    - injection nd' as <-. exists e0. split; [reflexivity|]. destruct h0 as (_ & r & t & _). split; assumption.
    - exact (IH _ _ nd'). }
  unfold template_unfold, template_fix_relevance. intro E.
  destruct (nth_error ds idx) as [d|] eqn:nd; [|discriminate]. cbn in E. injection E as <- _.
  destruct (pick _ _ nd) as (e & ne & r & t). rewrite ne. cbn. split.
  - eexists. rewrite r. reflexivity.
  - rewrite r. now rewrite (template_telescope_binder_below _ _ _ t).
Qed.

Lemma template_fix_argument_frame Γ' ds idx pre x suffix x' fn
  (unfolded : template_unfold false ds idx = Some (#|pre|, fn))
  (relevant : template_fix_relevance ds idx = Some Relevant) :
  template_cov_frame Γ' (Ast.mkApps (Ast.tFix ds idx) (pre ++ x :: suffix))
    (Ast.mkApps (Ast.tFix ds idx) (pre ++ x' :: suffix)) x x'.
Proof.
  apply template_cov_argument_frame; [discriminate|reflexivity|].
  intros wv rel wpre wx wsuf rc len equal.
  inversion rel; subst; try (cbn in *; discriminate).
  match goal with h : Forall2 _ ?es ds |- _ => rename h into rel_ds end.
  destruct (template_fix_below_unfold _ _ _ _ _ rel_ds unfolded) as [[fn' unfolded'] same].
  eapply template_generic_head_equal_fix_argument; [|rewrite same; exact relevant|exact equal].
  rewrite len. exact unfolded'.
Qed.

Lemma template_quot_argument_frame Γ' kn inst cb pre x suffix x'
  (lookup : template_lookup declarations kn = Some (Ast.Env.ConstantDecl cb))
  (registered : template_quot_registered universes kn = true)
  (axiom : cb.(Ast.Env.cst_body) = None)
  (matched : template_quot_matched cb #|pre|)
  (relevant : TemplatePartial.template_quot_relevance cb inst #|pre| = Some Relevant) :
  template_cov_frame Γ' (Ast.mkApps (Ast.tConst kn inst) (pre ++ x :: suffix))
    (Ast.mkApps (Ast.tConst kn inst) (pre ++ x' :: suffix)) x x'.
Proof.
  apply template_cov_argument_frame; [discriminate|reflexivity|].
  intros wv rel wpre wx wsuf rc len equal.
  inversion rel; subst.
  eapply template_generic_head_equal_quot_argument; try eassumption; rewrite len; eassumption.
Qed.

Lemma template_partial_fix_argument_equal Γ ds idx pre a suffix a' fn T Targ
 (typed : typing Σ Γ (mkApps (tFix ds idx) (pre ++ a :: suffix)) T)
 (unfolded : unfold_fix ds idx = Some (#|pre|,fn))
 (left : typing Σ Γ a.(aa_arg) Targ) (relevant : is_relevant typing Σ Γ Targ) :
 template_generic_head_equal declarations universes (trans_local Γ) (trans a.(aa_arg)) (trans a') ->
 template_generic_head_equal declarations universes (trans_local Γ)
   (trans (mkApps (tFix ds idx) (pre ++ a :: suffix)))
   (trans (mkApps (tFix ds idx) (pre ++ template_replace_argument a a' :: suffix))).
Proof.
 intro equal.
 assert (selected : nth_error (pre ++ a :: suffix) #|pre| = Some a).
 { clear. induction pre; cbn; auto. }
 pose proof (relevance := template_typed_fix_relevance wfΣ hInj hNorm typed unfolded selected left relevant).
 rw !trans_mkApps !map_app.
 change (template_generic_head_equal declarations universes (trans_local Γ)
   (Ast.mkApps (Ast.tFix (map template_erased_definition ds) idx)
     (map (fun a => trans a.(aa_arg)) pre ++ trans a.(aa_arg) :: map (fun a => trans a.(aa_arg)) suffix))
   (Ast.mkApps (Ast.tFix (map template_erased_definition ds) idx)
     (map (fun a => trans a.(aa_arg)) pre ++ trans a' :: map (fun a => trans a.(aa_arg)) suffix))).
 eapply template_generic_head_equal_fix_argument; [|exact relevance|exact equal].
 now rw trans_unfold_fix unfolded /= length_map.
Qed.

Theorem template_partial_reducing_fix_argument Γ ds idx pre a suffix fn Targ
  (unfolded : unfold_fix ds idx = Some (#|pre|, fn))
  (typed_child : typing Σ Γ a.(aa_arg) Targ) (relevant : is_relevant typing Σ Γ Targ)
  (parent : template_head_task (Σ := Σ) Γ (mkApps (tFix ds idx) (pre ++ a :: suffix)))
  (inner : template_head_task (Σ := Σ) Γ a.(aa_arg))
  (inner_smaller : template_task_lt (task_head Γ a.(aa_arg) inner) (task_head Γ _ parent))
  (reduces : 0 < template_red_length inner.(head_task_red))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ _ parent).
Proof.
  pose (F := fun x => mkApps (tFix ds idx) (pre ++ template_replace_argument a x :: suffix)).
  destruct a as [na sa sb dom cod arg]. cbn in typed_child, inner, inner_smaller, reduces.
  change (typing Σ Γ arg Targ) in typed_child.
  destruct (template_map_invariant_head_reduction _ inner.(head_task_red)
    (fun x => typing Σ Γ x Targ) F typed_child
    (fun x y typed step => template_head_step_preserves_typing wfΣ hInj hNorm hComparison hUp typed step)
    (fun x y typed step => C.dn_fix_arg Σ Γ ds idx pre
      (mk_app_annot na sa sb dom cod x) suffix y #|pre| fn Targ
      unfolded eq_refl typed relevant step)) as [prefix same_length].
  intros Γ' hΓ A w typed rel.
  assert (frame : forall Γ'', template_ctx_below Γ'' (trans_local Γ) -> template_cov_frame Γ'' (trans (F arg)) (trans (F inner.(head_task_end)))
    (trans arg) (trans inner.(head_task_end))).
  { intros Γ'' _. assert (selected : nth_error (pre ++ mk_app_annot na sa sb dom cod arg :: suffix) #|pre| =
      Some (mk_app_annot na sa sb dom cod arg)) by (clear; induction pre; cbn; auto).
    pose proof (relevance := template_typed_fix_relevance wfΣ hInj hNorm typed unfolded selected typed_child relevant).
    unfold F. rw !trans_mkApps !map_app.
    change (template_cov_frame Γ''
      (Ast.mkApps (Ast.tFix (map template_erased_definition ds) idx)
        (map (fun a => trans a.(aa_arg)) pre ++ trans arg :: map (fun a => trans a.(aa_arg)) suffix))
      (Ast.mkApps (Ast.tFix (map template_erased_definition ds) idx)
        (map (fun a => trans a.(aa_arg)) pre ++ trans inner.(head_task_end) :: map (fun a => trans a.(aa_arg)) suffix))
      (trans arg) (trans inner.(head_task_end))).
    eapply template_fix_argument_frame; [|exact relevance].
    now rw trans_unfold_fix unfolded /= length_map. }
  assert (prefix_reduces : 0 < template_red_length prefix) by (now rw same_length).
  exact (template_partial_head_context_progress Γ arg Targ F typed_child parent inner
    inner_smaller prefix prefix_reduces frame (fun _ _ _ => relevant) earlier Γ' hΓ A w typed rel).
Qed.

(** The same congruence for the matched node of a quotient eliminator: the
    Template step reduces that node before testing it for a [Quot.mk]
    spine, so a head equal reduct of the node yields a head equal reduct of
    the spine. *)
Lemma template_partial_quot_argument_equal (constants : template_constants_translated Σ declarations) Γ c u decl k pre a suffix a' T Targ
 (declared : declared_constant Σ c decl) (kind : decl.(cst_quot) = Some k)
 (index : match k with QuotLift => #|pre| = 5 | QuotInd => #|pre| = 4 | _ => False end)
 (typed : typing Σ Γ (mkApps (tConst c u) (pre ++ a :: suffix)) T)
 (left : typing Σ Γ a.(aa_arg) Targ) (relevant : is_relevant typing Σ Γ Targ) :
 template_generic_head_equal declarations universes (trans_local Γ) (trans a.(aa_arg)) (trans a') ->
 template_generic_head_equal declarations universes (trans_local Γ)
   (trans (mkApps (tConst c u) (pre ++ a :: suffix)))
   (trans (mkApps (tConst c u) (pre ++ template_replace_argument a a' :: suffix))).
Proof.
 intro equal.
 assert (selected : nth_error (pre ++ a :: suffix) #|pre| = Some a).
 { clear. induction pre; cbn; auto. }
 pose proof (relevance := template_typed_quot_relevance wfΣ hInj hNorm k declared kind index typed selected left relevant).
 rw !trans_mkApps !map_app.
 change (template_generic_head_equal declarations universes (trans_local Γ)
   (Ast.mkApps (Ast.tConst c u)
     (map (fun a => trans a.(aa_arg)) pre ++ trans a.(aa_arg) :: map (fun a => trans a.(aa_arg)) suffix))
   (Ast.mkApps (Ast.tConst c u)
     (map (fun a => trans a.(aa_arg)) pre ++ trans a' :: map (fun a => trans a.(aa_arg)) suffix))).
 eapply template_generic_head_equal_quot_argument with (cb := trans_constant_body decl); [| | | | |exact equal].
 - exact (constants.1 c decl declared).
 - exact (quots _ _ (constants.1 c decl declared)
     ltac:(cbn [trans_constant_body Ast.Env.cst_quot]; rw kind; discriminate)).
 - change (option_map trans decl.(cst_body) = None).
   now rw (PCUICNormalComplete.quot_constant_body wfΣ declared kind).
 - unfold template_quot_matched. cbn. rw kind length_map. exact index.
 - rw length_map. exact relevance.
Qed.

Theorem template_partial_reducing_quot_argument (constants : template_constants_translated Σ declarations) Γ c u decl k pre a suffix Targ
  (declared : declared_constant Σ c decl) (kind : decl.(cst_quot) = Some k)
  (index : match k with QuotLift => #|pre| = 5 | QuotInd => #|pre| = 4 | _ => False end)
  (typed_child : typing Σ Γ a.(aa_arg) Targ) (relevant : is_relevant typing Σ Γ Targ)
  (steps : forall x y, typing Σ Γ x Targ -> C.whred1 Σ Γ x y ->
    C.whred1 Σ Γ (mkApps (tConst c u) (pre ++ template_replace_argument a x :: suffix))
      (mkApps (tConst c u) (pre ++ template_replace_argument a y :: suffix)))
  (parent : template_head_task (Σ := Σ) Γ (mkApps (tConst c u) (pre ++ a :: suffix)))
  (inner : template_head_task (Σ := Σ) Γ a.(aa_arg))
  (inner_smaller : template_task_lt (task_head Γ a.(aa_arg) inner) (task_head Γ _ parent))
  (reduces : 0 < template_red_length inner.(head_task_red))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ _ parent).
Proof.
  pose (F := fun x => mkApps (tConst c u) (pre ++ template_replace_argument a x :: suffix)).
  destruct a as [na sa sb dom cod arg]. cbn in typed_child, inner, inner_smaller, reduces.
  change (typing Σ Γ arg Targ) in typed_child.
  destruct (template_map_invariant_head_reduction _ inner.(head_task_red)
    (fun x => typing Σ Γ x Targ) F typed_child
    (fun x y typed step => template_head_step_preserves_typing wfΣ hInj hNorm hComparison hUp typed step)
    (fun x y typed step => steps x y typed step)) as [prefix same_length].
  intros Γ' hΓ A w typed rel.
  assert (frame : forall Γ'', template_ctx_below Γ'' (trans_local Γ) -> template_cov_frame Γ'' (trans (F arg)) (trans (F inner.(head_task_end)))
    (trans arg) (trans inner.(head_task_end))).
  { intros Γ'' _. assert (selected : nth_error (pre ++ mk_app_annot na sa sb dom cod arg :: suffix) #|pre| =
      Some (mk_app_annot na sa sb dom cod arg)) by (clear; induction pre; cbn; auto).
    pose proof (relevance := template_typed_quot_relevance wfΣ hInj hNorm k declared kind index typed selected typed_child relevant).
    unfold F. rw !trans_mkApps !map_app.
    change (template_cov_frame Γ''
      (Ast.mkApps (Ast.tConst c u)
        (map (fun a => trans a.(aa_arg)) pre ++ trans arg :: map (fun a => trans a.(aa_arg)) suffix))
      (Ast.mkApps (Ast.tConst c u)
        (map (fun a => trans a.(aa_arg)) pre ++ trans inner.(head_task_end) :: map (fun a => trans a.(aa_arg)) suffix))
      (trans arg) (trans inner.(head_task_end))).
    eapply template_quot_argument_frame with (cb := trans_constant_body decl).
    - exact (constants.1 c decl declared).
    - exact (quots _ _ (constants.1 c decl declared)
        ltac:(cbn [trans_constant_body Ast.Env.cst_quot]; rw kind; discriminate)).
    - change (option_map trans decl.(cst_body) = None).
      now rw (PCUICNormalComplete.quot_constant_body wfΣ declared kind).
    - unfold template_quot_matched. cbn. rw kind length_map. exact index.
    - rw length_map. exact relevance. }
  assert (prefix_reduces : 0 < template_red_length prefix) by (now rw same_length).
  exact (template_partial_head_context_progress Γ arg Targ F typed_child parent inner
    inner_smaller prefix prefix_reduces frame (fun _ _ _ => relevant) earlier Γ' hΓ A w typed rel).
Qed.

Lemma template_partial_step_continuation Γ t u (step : C.whred1 Σ Γ t u)
  (parent : template_head_task (Σ := Σ) Γ t)
  (earlier : forall child, template_task_lt child (task_head Γ t parent) -> template_partial_head_call_progress child)
  A (typed : typing Σ Γ t A) (rel : is_relevant typing Σ Γ A) :
  template_cov_ready_at Γ (trans u) (trans parent.(head_task_end)).
Proof.
  pose (prefix := C.dn_red_step Σ Γ t u u step (C.dn_red_refl Σ Γ u)).
  assert (reduces : 0 < template_red_length prefix) by (change (0 < 1); lia).
  destruct (template_head_after_nonempty_prefix wfΣ hNorm hInj Γ t u prefix reduces parent)
    as [residual [endpoint smaller]].
  pose proof (reduct_typed := template_head_step_preserves_typing wfΣ hInj hNorm hComparison hUp typed step).
  pose proof (ready := template_head_progress_ready _ _ _ (earlier _ smaller) A reduct_typed rel).
  now rw endpoint in ready.
Qed.

Lemma template_partial_primitive_step Γ t u (step : C.whred1 Σ Γ t u)
  (contraction : template_head_contraction Σ Γ t u)
  (parent : template_head_task (Σ := Σ) Γ t)
  (earlier : forall child, template_task_lt child (task_head Γ t parent) -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ t parent).
Proof.
  apply template_head_progress_of_ready. intros A typed rel Γ' hΓ.
  eapply template_cov_ready_prefix;
    [|exact (template_partial_step_continuation Γ t u step parent earlier A typed rel Γ' hΓ)].
  eapply template_cov_contraction_prefix; try eassumption. exact template_universes_masked_refl.
Qed.

Lemma template_partial_atom_step_spine Γ t u (step : C.whred1 Σ Γ t u) args
  (atom : isApp t = false) (nonempty : args <> [])
  (parent : template_head_task (Σ := Σ) Γ (mkApps t args))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ _ parent).
Proof.
  destruct (template_spine_head_smaller wfΣ Γ t args nonempty parent) as [inner smaller].
  exact (template_partial_reducing_application_head Γ t args atom nonempty parent inner smaller
    (template_head_task_reduces wfΣ hNorm hInj Γ t u step inner) earlier).
Qed.

Lemma template_partial_head_transport Γ t u (same : t = u)
  (parent : template_head_task (Σ := Σ) Γ t)
  (earlier : forall child, template_task_lt child (task_head Γ t parent) -> template_partial_head_call_progress child) :
  (forall child, template_task_lt child (task_head Γ u (template_head_task_transport same parent)) ->
    template_partial_head_call_progress child) *
  (template_partial_head_call_progress (task_head Γ u (template_head_task_transport same parent)) ->
    template_partial_head_call_progress (task_head Γ t parent)).
Proof. destruct same. split; [exact earlier|exact (fun ready => ready)]. Qed.

Lemma template_partial_atom_primitive_spine Γ t u (step : C.whred1 Σ Γ t u)
  (contraction : template_head_contraction Σ Γ t u) (atom : isApp t = false) outer
  (parent : template_head_task (Σ := Σ) Γ (mkApps t outer))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ _ parent).
Proof.
  destruct outer as [|a outer].
  - exact (template_partial_primitive_step Γ t u step contraction parent earlier).
  - exact (template_partial_atom_step_spine Γ t u step (a :: outer) atom
      ltac:(discriminate) parent earlier).
Qed.

(** ** Progress under a lift frame

    A task for [tUp s s' x] whose sorts differ and whose code [x] is no lift
    steps by stepping [x]. Template erases the lift, so the same simulation
    serves the framed task, which keeps the induction on the step
    certificate inside the frame. *)
Lemma template_wrap_trans w x : trans (template_wrap w x) = trans x.
Proof. destruct w as [[s s']|]; reflexivity. Qed.

Lemma template_wrap_typed Γ w x A (typed : typing Σ Γ (template_wrap w x) A)
  (rel : is_relevant typing Σ Γ A) :
  ∑ B, typing Σ Γ x B * is_relevant typing Σ Γ B.
Proof.
  destruct w as [[s s']|]; cbn in typed.
  - pose proof (code := PCUICErasureNormalDeterminism.up_code_typing typed).
    exists (tSort s). split; [exact code|exact (PCUICErasureNormalDeterminism.sort_relevant wfΣ code)].
  - exists A. split; assumption.
Qed.

Lemma template_not_up_mkApps f args : args <> [] -> template_not_up (mkApps f args).
Proof.
  intro nonempty. destruct args as [|b args _] using rev_ind; [contradiction|].
  rewrite mkApps_app. exact I.
Qed.

Lemma template_not_up_spine f pre (a : app_annot) suffix :
  template_not_up (mkApps f (pre ++ a :: suffix)).
Proof. apply template_not_up_mkApps. now destruct pre. Qed.

Lemma template_partial_wrap_progress Γ w x
  (parent : template_head_task (Σ := Σ) Γ (template_wrap w x))
  (simulated : forall A, typing Σ Γ (template_wrap w x) A -> is_relevant typing Σ Γ A ->
    template_cov_ready_at Γ (trans x) (trans parent.(head_task_end))) :
  template_partial_head_call_progress (task_head Γ _ parent).
Proof.
  apply template_head_progress_of_ready. intros A typed rel. rewrite template_wrap_trans. exact (simulated A typed rel).
Qed.

Lemma template_partial_wrap_continuation Γ w t u (step : C.whred1 Σ Γ t u)
  (ready : template_wrap_ready (Σ := Σ) w t)
  (parent : template_head_task (Σ := Σ) Γ (template_wrap w t))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_partial_head_call_progress child)
  A (typed : typing Σ Γ (template_wrap w t) A) (rel : is_relevant typing Σ Γ A) :
  template_cov_ready_at Γ (trans u) (trans parent.(head_task_end)).
Proof.
  pose (wstep := template_wrap_step Γ w t u ready step).
  pose (prefix := C.dn_red_step Σ Γ _ _ _ wstep (C.dn_red_refl Σ Γ (template_wrap w u))).
  assert (reduces : 0 < template_red_length prefix) by (change (0 < 1); lia).
  destruct (template_head_after_nonempty_prefix wfΣ hNorm hInj Γ _ _ prefix reduces parent)
    as [residual [endpoint smaller]].
  pose proof (reduct_typed := template_head_step_preserves_typing wfΣ hInj hNorm hComparison hUp typed wstep).
  pose proof (next := template_head_progress_ready _ _ _ (earlier _ smaller) A reduct_typed rel).
  rewrite endpoint template_wrap_trans in next. exact next.
Qed.

Lemma template_partial_wrap_primitive_step Γ w t u (step : C.whred1 Σ Γ t u)
  (contraction : template_head_contraction Σ Γ t u)
  (ready : template_wrap_ready (Σ := Σ) w t)
  (parent : template_head_task (Σ := Σ) Γ (template_wrap w t))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ _ parent).
Proof.
  apply template_partial_wrap_progress. intros A typed rel Γ' hΓ.
  eapply template_cov_ready_prefix;
    [|exact (template_partial_wrap_continuation Γ w t u step ready parent earlier A typed rel Γ' hΓ)].
  destruct (template_wrap_typed Γ w t A typed rel) as [B [typed_t _]].
  eapply template_cov_contraction_prefix; try eassumption. exact template_universes_masked_refl.
Qed.

Lemma template_cov_below_mkApps_inv' w v ys :
  (ys <> [] -> template_cov_spine_head v = None) -> below w (Ast.mkApps v ys) ->
  exists wv ws, w = Ast.mkApps wv ws /\ below wv v /\ Forall2 below ws ys.
Proof.
  destruct ys as [|y ys]; intros head rel.
  - exists w, []. split; [reflexivity|split; [exact rel|constructor]].
  - exact (template_cov_below_mkApps_inv w v (y :: ys) ltac:(discriminate) (head ltac:(discriminate)) rel).
Qed.

Lemma template_cov_below_mkApps_next rv v ws ys :
  (ys <> [] -> template_cov_spine_head v = None) -> below rv v -> Forall2 below ws ys ->
  below (Ast.mkApps rv ws) (Ast.mkApps v ys).
Proof.
  destruct ys as [|y ys]; intros head below_rv below_args.
  - inversion below_args; subst. exact below_rv.
  - pose proof (end_head := head ltac:(discriminate)).
    apply template_cov_below_mkApps; [exact below_rv|].
    destruct (template_cov_head universes rv) as [ind|] eqn:rv_head; [|exact below_args].
    exfalso. pose proof (template_cov_head_below _ _ _ below_rv rv_head) as end_cov.
    destruct v; cbn in end_head, end_cov; congruence.
Qed.

Theorem template_partial_wrap_reducing_application_head Γ w h args
  (not_app : isApp h = false) (nonempty : args <> [])
  (ready : template_wrap_ready (Σ := Σ) w (mkApps h args))
  (parent : template_head_task (Σ := Σ) Γ (template_wrap w (mkApps h args)))
  (inner : template_head_task (Σ := Σ) Γ h)
  (inner_smaller : template_task_lt (task_head Γ h inner) (task_head Γ _ parent))
  (reduces : 0 < template_red_length inner.(head_task_red))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) ->
    template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ _ parent).
Proof.
  apply template_partial_wrap_progress. intros A0 wtyped wrel Γ' hΓ wi below_w.
  destruct (template_wrap_typed Γ w _ A0 wtyped wrel) as [A [typed relevant]].
  destruct (template_mkApps_components_typed typed) as [[F head_typed] arguments_typed].
  pose proof (head_ready := fun wv => earlier _ inner_smaller Γ' hΓ F wv head_typed
    (template_mkApps_head_relevant wfΣ hInj hNorm typed relevant head_typed)).
  change (below wi (trans (mkApps h args))) in below_w.
  rw trans_mkApps in below_w.
  destruct (template_cov_below_mkApps_inv wi (trans h) (map (fun a => trans (P.aa_arg a)) args)
    ltac:(destruct args; [contradiction|discriminate])
    (template_applied_spine_head Γ h args A nonempty typed) below_w)
    as (wv & ws & -> & below_h & below_args).
  destruct (head_ready wv below_h) as (rv & call_h & below_rv).
  destruct (template_map_head_reduction _ inner.(head_task_red)
    (fun f => template_wrap w (mkApps f args))
    (fun f g step => template_wrap_step Γ w _ _
      (template_wrap_ready_other w _ (mkApps f args) (template_not_up_mkApps f args nonempty) ready)
      (template_head_step_mkApps Γ f g args step)))
    as [prefix same_length].
  destruct (template_head_after_prefix wfΣ hNorm hInj _ prefix parent)
    as [residual [[endpoint bounded] strict]].
  assert (smaller : template_head_task_size residual < template_head_task_size parent).
  { apply strict. now rw same_length. }
  pose proof (residual_typed := template_retained_red_typing wfΣ hInj hNorm hComparison hUp _ prefix A0 wtyped).
  assert (residual_lower : template_task_lt
    (task_head Γ _ residual) (task_head Γ _ parent)) by (now left).
  pose proof (continued := earlier _ residual_lower Γ' hΓ A0).
  rewrite endpoint in continued.
  destruct (template_wrap_typed Γ w _ A0 residual_typed wrel) as [B [end_typed _]].
  assert (below_next : below (Ast.mkApps rv ws) (trans (template_wrap w (mkApps inner.(head_task_end) args)))).
  { rw template_wrap_trans trans_mkApps. apply template_cov_below_mkApps_next; [|exact below_rv|exact below_args].
    intro ne. exact (template_applied_spine_head Γ inner.(head_task_end) args B (fun e => ne (f_equal (map _) e)) end_typed). }
  destruct (continued (Ast.mkApps rv ws) residual_typed wrel below_next) as (r & call & below_r).
  exists r. split; [|exact below_r].
  exact (template_generic_whnf_spine declarations universes Γ' wv rv _ _ call_h call).
Qed.

(** When the function under an arity lift at the head of a spine reduces,
    evaluate it and continue with the caller's retained spine. The lift is
    erased, so Template sees a spine whose head reduces. *)
Theorem template_partial_wrap_reducing_lift_head Γ w T s' h args
  (ready : template_wrap_ready (Σ := Σ) w (mkApps (tUpA T s' h) args))
  (parent : template_head_task (Σ := Σ) Γ (template_wrap w (mkApps (tUpA T s' h) args)))
  (inner : template_head_task (Σ := Σ) Γ h)
  (inner_smaller : template_task_lt (task_head Γ h inner) (task_head Γ _ parent))
  (reduces : 0 < template_red_length inner.(head_task_red))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) ->
    template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ _ parent).
Proof.
  apply template_partial_wrap_progress. intros A0 wtyped wrel Γ' hΓ wi below_w.
  destruct (template_wrap_typed Γ w _ A0 wtyped wrel) as [A [typed relevant]].
  pose proof (spine_head := fun ne => template_applied_spine_head Γ (tUpA T s' h) args A ne typed).
  destruct (template_mkApps_components_typed typed) as [[F head_typed] arguments_typed].
  destruct (ComputationalSoundness.inversion_tUpA_parts head_typed)
    as (na & sA & sB & A1 & B1 & s & sT & sU & -> & hf & hT & hc & _).
  change (below wi (trans (mkApps (tUpA (tProd na sA sB A1 B1) s' h) args))) in below_w.
  rw trans_mkApps in below_w.
  destruct (template_cov_below_mkApps_inv' wi (trans h) (map (fun a => trans (P.aa_arg a)) args)
    (fun ne => spine_head (fun e => ne (f_equal (map _) e))) below_w)
    as (wv & ws & -> & below_h & below_args).
  destruct (earlier _ inner_smaller Γ' hΓ _ wv hf
    ltac:(eapply (template_arity_relevant wfΣ); eassumption) below_h) as (rv & call_h & below_rv).
  assert (lift_ready : forall f,
    template_wrap_ready (Σ := Σ) w (mkApps (tUpA (tProd na sA sB A1 B1) s' f) args)).
  { intro f. refine (template_wrap_ready_other w _ _ _ ready).
    destruct args as [|b args]; [exact I|apply template_not_up_mkApps; discriminate]. }
  destruct (template_map_head_reduction _ inner.(head_task_red)
    (fun f => template_wrap w (mkApps (tUpA (tProd na sA sB A1 B1) s' f) args))
    (fun f g step => template_wrap_step Γ w _ _ (lift_ready f)
      (template_head_step_mkApps Γ _ _ args
        (C.dn_step_upA Σ Γ (tProd na sA sB A1 B1) s' f g step))))
    as [prefix same_length].
  destruct (template_head_after_prefix wfΣ hNorm hInj _ prefix parent)
    as [residual [[endpoint bounded] strict]].
  assert (smaller : template_head_task_size residual < template_head_task_size parent).
  { apply strict. now rw same_length. }
  pose proof (residual_typed := template_retained_red_typing wfΣ hInj hNorm hComparison hUp _ prefix A0 wtyped).
  assert (residual_lower : template_task_lt
    (task_head Γ _ residual) (task_head Γ _ parent)) by (now left).
  pose proof (continued := earlier _ residual_lower Γ' hΓ A0).
  rewrite endpoint in continued.
  destruct (template_wrap_typed Γ w _ A0 residual_typed wrel) as [B [end_typed _]].
  assert (below_next : below (Ast.mkApps rv ws) (trans (template_wrap w (mkApps (tUpA (tProd na sA sB A1 B1) s' inner.(head_task_end)) args)))).
  { rw template_wrap_trans trans_mkApps. apply template_cov_below_mkApps_next; [|exact below_rv|exact below_args].
    intro ne. exact (template_applied_spine_head Γ (tUpA (tProd na sA sB A1 B1) s' inner.(head_task_end)) args B (fun e => ne (f_equal (map _) e)) end_typed). }
  destruct (continued (Ast.mkApps rv ws) residual_typed wrel below_next) as (r & call & below_r).
  exists r. split; [|exact below_r].
  exact (template_generic_whnf_spine declarations universes Γ' wv rv _ _ call_h call).
Qed.

Theorem template_partial_wrap_reducing_projection Γ w p u pars s c T
  (typed_child : typing Σ Γ c T)
  (ready : template_wrap_ready (Σ := Σ) w (tProj p u pars s c))
  (parent : template_head_task (Σ := Σ) Γ (template_wrap w (tProj p u pars s c)))
  (inner : template_head_task (Σ := Σ) Γ c)
  (inner_smaller : template_task_lt (task_head Γ c inner) (task_head Γ _ parent))
  (reduces : 0 < template_red_length inner.(head_task_red))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ _ parent).
Proof.
  destruct (template_map_head_reduction _ inner.(head_task_red)
    (fun c => template_wrap w (tProj p u pars s c))
    (fun x y step => template_wrap_step Γ w _ _
      (template_wrap_ready_other w _ (tProj p u pars s x) I ready)
      (C.dn_step_proj Σ Γ p u pars s x y step)))
    as [prefix same_length].
  eapply (template_partial_head_context_progress Γ c T (fun c => template_wrap w (tProj p u pars s c))
    typed_child parent inner inner_smaller prefix).
  - now rw same_length.
  - intros Γ' hΓ wi rel. cbv beta in rel |- *. rewrite !template_wrap_trans in rel |- *. cbn [trans] in rel |- *.
    inversion rel as [| | | | | | | | |pr wc c' rel_c| | | |]; subst;
      try (cbn in *; discriminate).
    exists wc, (Ast.tProj p). split; [reflexivity|split; [exact rel_c|]].
    intros rc rel_rc. split; [exact (template_cov_below_proj _ _ p rc _ rel_rc)|].
    intro equal.
    exact (template_generic_head_equal_projection declarations universes Γ'
      p wc rc equal).
  - intros X typed relevant.
    destruct (template_wrap_typed Γ w _ X typed relevant) as [Y [typed' relevant']].
    exact (template_projection_scrutinee_relevant wfΣ hInj hNorm typed' relevant' typed_child).
  - exact earlier.
Qed.

Theorem template_partial_wrap_reducing_case Γ w ci p c brs T md id
  (declared : declared_inductive Σ ci.(ci_ind) md id)
  (relevant : id.(ind_relevance) = Relevant) (not_at : upI_at ci.(ci_ind) c = false)
  (typed_child : typing Σ Γ c T)
  (ready : template_wrap_ready (Σ := Σ) w (tCase ci p c brs))
  (parent : template_head_task (Σ := Σ) Γ (template_wrap w (tCase ci p c brs)))
  (inner : template_head_task (Σ := Σ) Γ c)
  (inner_smaller : template_task_lt (task_head Γ c inner) (task_head Γ _ parent))
  (reduces : 0 < template_red_length inner.(head_task_red))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ _ parent).
Proof.
  intros Γ' hΓ A0 wi wtyped wrel related.
  pose proof (rdy := fun P x B => template_wrap_ready_other w _ (tCase ci P x B) I ready).
  destruct (template_wrap_typed Γ w _ A0 wtyped wrel) as [B0 [typed0 rel0]].
  pose proof (relevant_T := template_case_scrutinee_relevant wfΣ hInj hNorm declared relevant typed0 typed_child).
  destruct (template_declared_inductive wfΣ translated declared)
    as [rawmd [rawid [[block body] lookup]]].
  assert (raw_relevant : rawid.(Ast.Env.ind_relevance) = Relevant).
  { now rw (template_translated_relevance _ _ _ _ _ _ body). }
  rewrite template_wrap_trans in related.
  change (trans (tCase ci p c brs)) with
    (Ast.tCase ci (template_erased_predicate p) (trans c) (map template_erased_branch brs)) in related.
  inversion related as [| | | | | | | | ci0 pw pt cw ct brsw brst hp hc hb | | | | | ha]; subst; [|discriminate].
  destruct (earlier _ inner_smaller Γ' hΓ T cw typed_child relevant_T hc) as [rc [child_call child_result]].
  pose proof (same := template_generic_head_equal_value declarations universes Γ'
    cw rc rc child_call (template_generic_whnf_value declarations universes _ _ _ child_call)).
  destruct (template_red_first _ _ _ inner.(head_task_red) reduces) as (c1 & s & rest).
  pose proof (s' := C.dn_step_case Σ Γ ci p c c1 brs T md id declared relevant not_at typed_child s).
  pose proof (tc1 := template_head_step_preserves_typing wfΣ hInj hNorm hComparison hUp typed_child s).
  pose proof (tp1 := template_head_step_preserves_typing wfΣ hInj hNorm hComparison hUp typed0 s').
  destruct (template_case_push_all Γ ci md id declared relevant w rdy _ _ _ _ tp1)
    as (P1 & B1 & red1 & [moved_p moved_b] & typed1).
  assert (tg1 : template_case_target ci pw c1).
  { intros vq vq' aq bq ->.
    destruct (template_case_push_data _ _ _ _ _ _ _ _ _ _ _ declared relevant tp1)
      as (cv & _ & _ & _ & _ & iota & _).
    exact (template_universes_masked_trans _ _ _ _
      (template_universes_masked_of_iota _ _ _ _ _ declared iota) (template_cov_predicate_puinst _ _ _ hp)). }
  destruct (template_case_follow Γ ci md id w declared relevant rdy _ rest _ _ eq_refl
    T P1 B1 B0 pw tc1 typed1 (moved_p pw hp) tg1) as (P' & x & B' & red2 & hp' & hb' & reached).
  pose (prefix := C.dn_red_step Σ Γ _ _ _ (template_wrap_step Γ w _ _ (rdy _ _ _) s')
    (template_red_concat _ red1 _ _ _ _ eq_refl red2)).
  destruct (template_head_after_nonempty_prefix wfΣ hNorm hInj Γ _ _ prefix
    ltac:(unfold template_red_length; cbn; lia) parent) as [residual [endpoint residual_smaller]].
  pose proof (residual_typed := template_retained_red_typing wfΣ hInj hNorm hComparison hUp _ prefix A0 wtyped).
  destruct (reached Γ' brsw rc child_result) as [rc' [below_rc' first]].
  assert (below_next : below (Ast.tCase ci pw rc' brsw) (trans (template_wrap w (tCase ci P' x B')))).
  { rewrite template_wrap_trans.
    change (trans (tCase ci P' x B')) with
      (Ast.tCase ci (template_erased_predicate P') (trans x) (map template_erased_branch B')).
    apply template_cov_below_case; [exact hp'|exact below_rc'|rewrite hb' moved_b; exact hb]. }
  destruct (earlier _ residual_smaller Γ' hΓ A0 _ residual_typed wrel below_next) as [r [call result]].
  rewrite endpoint in result.
  exists r. split; [|exact result].
  exact (template_generic_head_equal_progress declarations universes Γ' _ _ r
    (template_generic_head_equal_case declarations universes Γ' ci pw cw rc brsw
      rawmd rawid lookup raw_relevant same) (first _ call)).
Qed.

Corollary template_partial_reducing_case Γ ci p c brs T md id
  (declared : declared_inductive Σ ci.(ci_ind) md id)
  (relevant : id.(ind_relevance) = Relevant) (not_at : upI_at ci.(ci_ind) c = false)
  (typed_child : typing Σ Γ c T)
  (parent : template_head_task (Σ := Σ) Γ (tCase ci p c brs))
  (inner : template_head_task (Σ := Σ) Γ c)
  (inner_smaller : template_task_lt (task_head Γ c inner) (task_head Γ _ parent))
  (reduces : 0 < template_red_length inner.(head_task_red))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ _ parent).
Proof.
  exact (template_partial_wrap_reducing_case Γ None ci p c brs T md id declared relevant not_at
    typed_child I parent inner inner_smaller reduces earlier).
Qed.

Theorem template_partial_wrap_reducing_fix_argument Γ w ds idx pre a suffix fn Targ
  (unfolded : unfold_fix ds idx = Some (#|pre|, fn))
  (typed_child : typing Σ Γ a.(aa_arg) Targ) (relevant : is_relevant typing Σ Γ Targ)
  (ready : template_wrap_ready (Σ := Σ) w (mkApps (tFix ds idx) (pre ++ a :: suffix)))
  (parent : template_head_task (Σ := Σ) Γ (template_wrap w (mkApps (tFix ds idx) (pre ++ a :: suffix))))
  (inner : template_head_task (Σ := Σ) Γ a.(aa_arg))
  (inner_smaller : template_task_lt (task_head Γ a.(aa_arg) inner) (task_head Γ _ parent))
  (reduces : 0 < template_red_length inner.(head_task_red))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ _ parent).
Proof.
  pose (F := fun x => mkApps (tFix ds idx) (pre ++ template_replace_argument a x :: suffix)).
  destruct a as [na sa sb dom cod arg]. cbn in typed_child, inner, inner_smaller, reduces.
  change (typing Σ Γ arg Targ) in typed_child.
  destruct (template_map_invariant_head_reduction _ inner.(head_task_red)
    (fun x => typing Σ Γ x Targ) (fun x => template_wrap w (F x)) typed_child
    (fun x y typed step => template_head_step_preserves_typing wfΣ hInj hNorm hComparison hUp typed step)
    (fun x y typed step => template_wrap_step Γ w _ _
      (template_wrap_ready_other w _ (F x) (template_not_up_spine _ _ _ _) ready)
      (C.dn_fix_arg Σ Γ ds idx pre
        (mk_app_annot na sa sb dom cod x) suffix y #|pre| fn Targ
        unfolded eq_refl typed relevant step))) as [prefix same_length].
  intros Γ' hΓ A0 wi wtyped wrel.
  destruct (template_wrap_typed Γ w _ A0 wtyped wrel) as [A [typed rel]].
  assert (frame : forall Γ'', template_ctx_below Γ'' (trans_local Γ) -> template_cov_frame Γ'' (trans (F arg)) (trans (F inner.(head_task_end)))
    (trans arg) (trans inner.(head_task_end))).
  { intros Γ'' _. assert (selected : nth_error (pre ++ mk_app_annot na sa sb dom cod arg :: suffix) #|pre| =
      Some (mk_app_annot na sa sb dom cod arg)) by (clear; induction pre; cbn; auto).
    pose proof (relevance := template_typed_fix_relevance wfΣ hInj hNorm typed unfolded selected typed_child relevant).
    unfold F. rw !trans_mkApps !map_app.
    change (template_cov_frame Γ''
      (Ast.mkApps (Ast.tFix (map template_erased_definition ds) idx)
        (map (fun a => trans a.(aa_arg)) pre ++ trans arg :: map (fun a => trans a.(aa_arg)) suffix))
      (Ast.mkApps (Ast.tFix (map template_erased_definition ds) idx)
        (map (fun a => trans a.(aa_arg)) pre ++ trans inner.(head_task_end) :: map (fun a => trans a.(aa_arg)) suffix))
      (trans arg) (trans inner.(head_task_end))).
    eapply template_fix_argument_frame; [|exact relevance].
    now rw trans_unfold_fix unfolded /= length_map. }
  assert (wframe : forall Γ'', template_ctx_below Γ'' (trans_local Γ) -> template_cov_frame Γ'' (trans (template_wrap w (F arg)))
    (trans (template_wrap w (F inner.(head_task_end)))) (trans arg) (trans inner.(head_task_end)))
    by (intros Γ'' h; rewrite !template_wrap_trans; exact (frame Γ'' h)).
  assert (prefix_reduces : 0 < template_red_length prefix) by (now rw same_length).
  exact (template_partial_head_context_progress Γ arg Targ (fun x => template_wrap w (F x)) typed_child parent inner
    inner_smaller prefix prefix_reduces wframe (fun _ _ _ => relevant) earlier Γ' hΓ A0 wi wtyped wrel).
Qed.

Theorem template_partial_wrap_reducing_quot_argument (constants : template_constants_translated Σ declarations) Γ w c u decl k pre a suffix Targ
  (declared : declared_constant Σ c decl) (kind : decl.(cst_quot) = Some k)
  (index : match k with QuotLift => #|pre| = 5 | QuotInd => #|pre| = 4 | _ => False end)
  (typed_child : typing Σ Γ a.(aa_arg) Targ) (relevant : is_relevant typing Σ Γ Targ)
  (steps : forall x y, typing Σ Γ x Targ -> C.whred1 Σ Γ x y ->
    C.whred1 Σ Γ (mkApps (tConst c u) (pre ++ template_replace_argument a x :: suffix))
      (mkApps (tConst c u) (pre ++ template_replace_argument a y :: suffix)))
  (ready : template_wrap_ready (Σ := Σ) w (mkApps (tConst c u) (pre ++ a :: suffix)))
  (parent : template_head_task (Σ := Σ) Γ (template_wrap w (mkApps (tConst c u) (pre ++ a :: suffix))))
  (inner : template_head_task (Σ := Σ) Γ a.(aa_arg))
  (inner_smaller : template_task_lt (task_head Γ a.(aa_arg) inner) (task_head Γ _ parent))
  (reduces : 0 < template_red_length inner.(head_task_red))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ _ parent).
Proof.
  pose (F := fun x => mkApps (tConst c u) (pre ++ template_replace_argument a x :: suffix)).
  destruct a as [na sa sb dom cod arg]. cbn in typed_child, inner, inner_smaller, reduces.
  change (typing Σ Γ arg Targ) in typed_child.
  destruct (template_map_invariant_head_reduction _ inner.(head_task_red)
    (fun x => typing Σ Γ x Targ) (fun x => template_wrap w (F x)) typed_child
    (fun x y typed step => template_head_step_preserves_typing wfΣ hInj hNorm hComparison hUp typed step)
    (fun x y typed step => template_wrap_step Γ w _ _
      (template_wrap_ready_other w _ (F x) (template_not_up_spine _ _ _ _) ready)
      (steps x y typed step))) as [prefix same_length].
  intros Γ' hΓ A0 wi wtyped wrel.
  destruct (template_wrap_typed Γ w _ A0 wtyped wrel) as [A [typed rel]].
  assert (frame : forall Γ'', template_ctx_below Γ'' (trans_local Γ) -> template_cov_frame Γ'' (trans (F arg)) (trans (F inner.(head_task_end)))
    (trans arg) (trans inner.(head_task_end))).
  { intros Γ'' _. assert (selected : nth_error (pre ++ mk_app_annot na sa sb dom cod arg :: suffix) #|pre| =
      Some (mk_app_annot na sa sb dom cod arg)) by (clear; induction pre; cbn; auto).
    pose proof (relevance := template_typed_quot_relevance wfΣ hInj hNorm k declared kind index typed selected typed_child relevant).
    unfold F. rw !trans_mkApps !map_app.
    change (template_cov_frame Γ''
      (Ast.mkApps (Ast.tConst c u)
        (map (fun a => trans a.(aa_arg)) pre ++ trans arg :: map (fun a => trans a.(aa_arg)) suffix))
      (Ast.mkApps (Ast.tConst c u)
        (map (fun a => trans a.(aa_arg)) pre ++ trans inner.(head_task_end) :: map (fun a => trans a.(aa_arg)) suffix))
      (trans arg) (trans inner.(head_task_end))).
    eapply template_quot_argument_frame with (cb := trans_constant_body decl).
    - exact (constants.1 c decl declared).
    - exact (quots _ _ (constants.1 c decl declared)
        ltac:(cbn [trans_constant_body Ast.Env.cst_quot]; rw kind; discriminate)).
    - change (option_map trans decl.(cst_body) = None).
      now rw (PCUICNormalComplete.quot_constant_body wfΣ declared kind).
    - unfold template_quot_matched. cbn. rw kind length_map. exact index.
    - rw length_map. exact relevance. }
  assert (wframe : forall Γ'', template_ctx_below Γ'' (trans_local Γ) -> template_cov_frame Γ'' (trans (template_wrap w (F arg)))
    (trans (template_wrap w (F inner.(head_task_end)))) (trans arg) (trans inner.(head_task_end)))
    by (intros Γ'' h; rewrite !template_wrap_trans; exact (frame Γ'' h)).
  assert (prefix_reduces : 0 < template_red_length prefix) by (now rw same_length).
  exact (template_partial_head_context_progress Γ arg Targ (fun x => template_wrap w (F x)) typed_child parent inner
    inner_smaller prefix prefix_reduces wframe (fun _ _ _ => relevant) earlier Γ' hΓ A0 wi wtyped wrel).
Qed.

Lemma template_partial_wrap_atom_step_spine Γ w t u (step : C.whred1 Σ Γ t u) args
  (atom : isApp t = false) (nonempty : args <> [])
  (ready : template_wrap_ready (Σ := Σ) w (mkApps t args))
  (parent : template_head_task (Σ := Σ) Γ (template_wrap w (mkApps t args)))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ _ parent).
Proof.
  destruct (template_wrap_spine_head_smaller wfΣ Γ w t args nonempty ready parent) as [inner smaller].
  exact (template_partial_wrap_reducing_application_head Γ w t args atom nonempty ready parent inner smaller
    (template_head_task_reduces wfΣ hNorm hInj Γ t u step inner) earlier).
Qed.

Lemma template_partial_wrap_atom_primitive_spine Γ w t u (step : C.whred1 Σ Γ t u)
  (contraction : template_head_contraction Σ Γ t u) (atom : isApp t = false) outer
  (ready : template_wrap_ready (Σ := Σ) w (mkApps t outer))
  (parent : template_head_task (Σ := Σ) Γ (template_wrap w (mkApps t outer)))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ _ parent).
Proof.
  destruct outer as [|a outer].
  - exact (template_partial_wrap_primitive_step Γ w t u step contraction ready parent earlier).
  - exact (template_partial_wrap_atom_step_spine Γ w t u step (a :: outer) atom
      ltac:(discriminate) ready parent earlier).
Qed.

Definition template_partial_step_statement j (step : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_step Γ t u => fun step => forall w outer
      (parent : template_head_task (Σ := Σ) Γ (template_wrap w (mkApps t outer))),
      template_wrap_ready (Σ := Σ) w (mkApps t outer) ->
      hsize (Σ := Σ) _ step < template_head_task_size parent ->
      (forall child, template_task_lt child (task_head Γ _ parent) -> template_partial_head_call_progress child) ->
      template_partial_head_call_progress (task_head Γ _ parent)
  | _ => fun _ => unit
  end step.

Local Ltac partial_primitive_spine source_step w outer ready parent earlier :=
  lazymatch type of source_step with
  | C.certified_derivation ?env (C.nj_step ?ctx ?src ?dst) =>
      let primitive := fresh "primitive" in
      assert (primitive : template_head_contraction env ctx src dst) by (econstructor; eassumption);
      exact (template_partial_wrap_atom_primitive_spine ctx w src dst source_step primitive eq_refl outer ready parent earlier)
  end.

Local Ltac wrap_intro w parent :=
  apply (template_partial_wrap_progress _ w _ parent);
  let X0 := fresh "X0" in let wtyped := fresh "wtyped" in let wrel := fresh "wrel" in
  intros X0 wtyped wrel;
  let X := fresh "X" in let typed := fresh "typed" in let rel := fresh "rel" in
  destruct (template_wrap_typed _ w _ X0 wtyped wrel) as [X [typed rel]].

(** An application of a fixpoint below its image. *)
Lemma template_cov_below_fix_spine w ds idx args :
 below w (Ast.mkApps (Ast.tFix ds idx) args) ->
 exists es xs, w = Ast.mkApps (Ast.tFix es idx) xs /\ Forall2 below xs args /\
   Forall2 (fun d e => d.(TemplateBasicAst.dname) = e.(TemplateBasicAst.dname) /\ d.(TemplateBasicAst.rarg) = e.(TemplateBasicAst.rarg) /\
     below d.(TemplateBasicAst.dtype) e.(TemplateBasicAst.dtype) /\ below d.(TemplateBasicAst.dbody) e.(TemplateBasicAst.dbody)) es ds.
Proof.
 intros rel. destruct args as [|a args]; cbn in rel.
 - inversion rel; subst; try (cbn in *; discriminate). exists ds0, []. now split; [|split; [constructor|]].
 - destruct (template_cov_below_app_inv_r (declarations := declarations) universes _ _ _ rel) as (f & xs & -> & head & spine).
   inversion head; subst; try (cbn in *; discriminate).
   destruct spine as [[_ spine]|(ind & some & _)]; [|discriminate].
   exists ds0, xs. split; [|split; assumption].
   destruct xs; [inversion spine|reflexivity].
Qed.

(** The telescope binders of a type below another are the same. *)
Lemma template_cov_telescope_binder k t t' :
 below t t' -> template_telescope_binder k t = template_telescope_binder k t'.
Proof.
 induction t' in k, t |- *; intros rel; inversion rel; subst; cbn; try reflexivity.
 - destruct k; [reflexivity|]. now apply IHt'2.
 - now apply IHt'3.
Qed.

Lemma template_cov_fix_relevance (ds es : TemplateConversion.B.mfixpoint TemplateConversion.T.term) idx :
 Forall2 (fun d e => d.(TemplateBasicAst.dname) = e.(TemplateBasicAst.dname) /\ d.(TemplateBasicAst.rarg) = e.(TemplateBasicAst.rarg) /\
   below d.(TemplateBasicAst.dtype) e.(TemplateBasicAst.dtype) /\ below d.(TemplateBasicAst.dbody) e.(TemplateBasicAst.dbody)) ds es ->
 template_fix_relevance ds idx = template_fix_relevance es idx.
Proof.
 intros rel. unfold template_fix_relevance.
 destruct (template_forall2_nth_error rel idx) as [[-> ->]|(d & e & -> & -> & _ & same & ty & _)]; [reflexivity|].
 cbn. rewrite same (template_cov_telescope_binder _ _ _ ty). reflexivity.
Qed.

(** A fixpoint applied to a constructor in its recursive position: every
    input below it unfolds to an input below the unfolding. *)
Lemma template_cov_prefix_fix Γ ds idx args X narg fn a Targ
 (typed : typing Σ Γ (mkApps (tFix ds idx) args) X)
 (unfolded : unfold_fix ds idx = Some (narg,fn))
 (selected : nth_error args narg = Some a)
 (constructor : isConstruct_app a.(aa_arg) = true)
 (argument : typing Σ Γ a.(aa_arg) Targ) (relevant : is_relevant typing Σ Γ Targ) Γ' :
 template_cov_prefix (declarations := declarations) universes Γ'
   (trans (mkApps (tFix ds idx) args)) (trans (mkApps fn args)).
Proof.
 pose proof (relevance := template_typed_fix_relevance wfΣ hInj hNorm typed unfolded selected argument relevant).
 assert (shape : ∑ ind k inst fields, a.(aa_arg) = tConstruct ind k inst fields).
 { clear -constructor. destruct a.(aa_arg); cbn in constructor; try discriminate.
   do 4 eexists. reflexivity. }
 destruct shape as [ind [k [inst [fields shape]]]].
 assert (raw_selected : nth_error (map (fun a => trans a.(aa_arg)) args) narg = Some (trans a.(aa_arg))).
 { now rw nth_error_map selected. }
 assert (raw_unfold : template_unfold false (map template_erased_definition ds) idx = Some (narg, trans fn)).
 { now rw trans_unfold_fix unfolded. }
 rw !trans_mkApps. intros w rel.
 destruct (template_cov_below_fix_spine _ _ _ _ rel) as (es & xs & -> & spine & defs).
 destruct (template_cov_unfold (declarations := declarations) universes _ _ _ _ _ _ defs raw_unfold)
   as (value' & unfolded' & body).
 destruct (template_forall2_nth_error spine narg) as [[_ none]|(x & y & here & there & below_x)].
 { rewrite raw_selected in none. discriminate. }
 rewrite raw_selected in there. injection there as <-.
 rewrite shape in below_x. cbn [trans] in below_x.
 destruct (template_cov_below_construct_spine _ _ _ _ _ below_x) as (uw & xs0 & -> & _ & _).
 exists (Ast.mkApps value' xs). split.
 - apply template_cov_below_mkApps; [exact body|].
   destruct (template_cov_head universes value'); [apply template_cov_fields_of_all2|]; exact spine.
 - intros result next.
   destruct xs as [|x0 xs]; [destruct narg; discriminate here|].
   cbn [Ast.mkApps].
   eapply template_generic_whnf_application with (prefix := []).
   + apply template_generic_whnf_leaf. exact I.
   + reflexivity.
   + eapply template_generic_application_fix with (arg := Ast.mkApps (Ast.tConstruct ind k uw) xs0)
       (arg' := Ast.mkApps (Ast.tConstruct ind k uw) xs0) (ind := ind) (k := k) (inst := uw) (fields := xs0).
     * exact unfolded'.
     * exact here.
     * rewrite (template_cov_fix_relevance _ _ _ defs). exact relevance.
     * apply (template_generic_whnf_atomic_spine declarations universes _ (Ast.tConstruct _ _ _) _ I).
     * apply AstUtils.decompose_app_mkApps. reflexivity.
     * rewrite -(template_spine_selected_split _ _ _ here). exact next.
Qed.

Lemma template_partial_constructor_fix Γ ds idx args X narg fn a Targ result
 (typed : typing Σ Γ (mkApps (tFix ds idx) args) X)
 (unfolded : unfold_fix ds idx = Some (narg,fn))
 (selected : nth_error args narg = Some a)
 (constructor : isConstruct_app a.(aa_arg) = true)
 (argument : typing Σ Γ a.(aa_arg) Targ) (relevant : is_relevant typing Σ Γ Targ)
 (continued : template_local_call (request_whnf (trans_local Γ) (trans (mkApps fn args))) result) :
 template_local_call (request_whnf (trans_local Γ) (trans (mkApps (tFix ds idx) args))) result.
Proof.
 pose proof (relevance := template_typed_fix_relevance wfΣ hInj hNorm typed unfolded selected argument relevant).
 assert (shape : ∑ ind k inst fields, a.(aa_arg) = tConstruct ind k inst fields).
 { clear -constructor. destruct a.(aa_arg); cbn in constructor; try discriminate.
   do 4 eexists. reflexivity. }
 destruct shape as [ind [k [inst [fields shape]]]].
 assert (raw_selected : nth_error (map (fun a => trans a.(aa_arg)) args) narg = Some (trans a.(aa_arg))).
 { now rw nth_error_map selected. }
 pose proof (split_args := template_spine_selected_split _ _ _ raw_selected).
 rw trans_mkApps. rw trans_mkApps in continued.
 assert (nonempty : args <> []).
 { intro empty. subst args. destruct narg; discriminate selected. }
 destruct args as [|first args]; [contradiction|].
 eapply template_generic_whnf_application with (prefix := []).
 - apply template_generic_whnf_leaf. exact I.
 - reflexivity.
 - eapply template_generic_application_fix with (arg := trans a.(aa_arg))
     (arg' := trans a.(aa_arg)) (ind := ind) (k := k) (inst := inst)
     (fields := map trans fields).
   + now rw trans_unfold_fix unfolded.
   + exact raw_selected.
   + exact relevance.
   + rw shape. apply template_partial_simulate_constructor.
   + rw shape. cbn [trans]. apply AstUtils.decompose_app_mkApps. reflexivity.
   + rw -split_args. exact continued.
Qed.

(** A [Quot.mk] spine is its own Template weak head normal form. *)
Lemma template_partial_quot_mk_stop (constants : template_constants_translated Σ declarations) Γ mk u' decl' nodes
 (declared : declared_constant Σ mk decl') (kind : decl'.(cst_quot) = Some QuotMk) :
 template_local_call (request_whnf (trans_local Γ) (trans (mkApps (tConst mk u') nodes)))
   (Some (trans (mkApps (tConst mk u') nodes))).
Proof.
 destruct (template_partial_endpoint_constant wfΣ quots Γ mk u' decl' (constants.1 mk decl' declared) declared
   (PCUICNormalComplete.quot_constant_body wfΣ declared kind)) as [_ spine].
 rw trans_mkApps. apply (spine eq_refl).
 unfold template_spine_completes. cbn [decompose_app decompose_app_rec fst].
 rw (PCUICNormalComplete.quot_kind_of_declared wfΣ declared) kind. exact (fun h => h).
Qed.

(** The Template step contracts an eliminator whose matched node is a
    [Quot.mk] spine, following the certificate. *)
Lemma template_partial_constructor_quot (constants : template_constants_translated Σ declarations) Γ c u decl k args X matched a mk3 fn Targ result
 (declared : declared_constant Σ c decl) (kind : decl.(cst_quot) = Some k)
 (index : match k with QuotLift => matched = 5 | QuotInd => matched = 4 | _ => False end)
 (typed : typing Σ Γ (mkApps (tConst c u) args) X)
 (selected : nth_error args matched = Some a) (function : nth_error args 3 = Some fn)
 (stopped : template_local_call (request_whnf (trans_local Γ) (trans a.(aa_arg))) (Some (trans a.(aa_arg))))
 (spine : TemplatePartial.p_quot_mk_spine declarations (trans a.(aa_arg)) = Some (trans mk3.(aa_arg)))
 (argument : typing Σ Γ a.(aa_arg) Targ) (relevant : is_relevant typing Σ Γ Targ)
 (continued : template_local_call (request_whnf (trans_local Γ)
   (Ast.mkApps (trans fn.(aa_arg)) (trans mk3.(aa_arg) :: skipn (S matched) (map (fun a => trans a.(aa_arg)) args)))) result) :
 template_local_call (request_whnf (trans_local Γ) (trans (mkApps (tConst c u) args))) result.
Proof.
 pose proof (relevance := template_typed_quot_relevance wfΣ hInj hNorm k declared kind index typed selected argument relevant).
 assert (raw_selected : nth_error (map (fun a => trans a.(aa_arg)) args) matched = Some (trans a.(aa_arg))).
 { now rw nth_error_map selected. }
 assert (raw_function : nth_error (map (fun a => trans a.(aa_arg)) args) 3 = Some (trans fn.(aa_arg))).
 { now rw nth_error_map function. }
 rw trans_mkApps.
 destruct args as [|first args]; [destruct matched; discriminate selected|].
 eapply template_generic_whnf_application with (prefix := []).
 - eapply template_generic_whnf_axiom with (cb := trans_constant_body decl).
   + exact (constants.1 c decl declared).
   + change (option_map trans decl.(cst_body) = None).
     now rw (PCUICNormalComplete.quot_constant_body wfΣ declared kind).
 - reflexivity.
 - eapply template_generic_application_quot with (cb := trans_constant_body decl)
     (arg := trans a.(aa_arg)) (arg' := trans a.(aa_arg)) (m3 := trans mk3.(aa_arg)) (fn := trans fn.(aa_arg)).
   + exact (constants.1 c decl declared).
   + unfold template_quot_matched. cbn. rw kind. exact index.
   + exact raw_selected.
   + exact relevance.
   + exact stopped.
   + exact spine.
   + exact raw_function.
   + exact continued.
   + exact (quots _ _ (constants.1 c decl declared) ltac:(cbn [trans_constant_body Ast.Env.cst_quot]; rw kind; discriminate)).
Qed.

(** A constant applied to arguments, below its image. *)
Lemma template_cov_below_const_app w c u ys :
 below w (Ast.tApp (Ast.tConst c u) ys) ->
 exists xs, w = Ast.tApp (Ast.tConst c u) xs /\ Forall2 below xs ys.
Proof.
 intros rel.
 destruct (template_cov_below_app_inv_r (declarations := declarations) universes _ _ _ rel) as (f & xs & -> & head & spine).
 inversion head; subst; try (cbn in *; discriminate).
 destruct spine as [[_ spine]|(ind & some & _)]; [|discriminate].
 now exists xs.
Qed.

(** A quotient eliminator whose matched node is a [Quot.mk] spine: every
    input below it contracts to an input below the contraction. *)
Lemma template_cov_prefix_quot (constants : template_constants_translated Σ declarations) Γ c u decl k args X matched a mk u' decl' mk1 mk2 mk3 fn Targ
 (declared : declared_constant Σ c decl) (kind : decl.(cst_quot) = Some k)
 (index : match k with QuotLift => matched = 5 | QuotInd => matched = 4 | _ => False end)
 (typed : typing Σ Γ (mkApps (tConst c u) args) X)
 (selected : nth_error args matched = Some a) (function : nth_error args 3 = Some fn)
 (spine : a.(aa_arg) = mkApps (tConst mk u') [mk1; mk2; mk3])
 (dmk : declared_constant Σ mk decl') (kmk : decl'.(cst_quot) = Some QuotMk)
 (argument : typing Σ Γ a.(aa_arg) Targ) (relevant : is_relevant typing Σ Γ Targ) Γ' :
 template_cov_prefix (declarations := declarations) universes Γ'
   (trans (mkApps (tConst c u) args))
   (Ast.mkApps (trans fn.(aa_arg)) (trans mk3.(aa_arg) :: skipn (S matched) (map (fun a => trans a.(aa_arg)) args))).
Proof.
 pose proof (relevance := template_typed_quot_relevance wfΣ hInj hNorm k declared kind index typed selected argument relevant).
 assert (raw_selected : nth_error (map (fun a => trans a.(aa_arg)) args) matched = Some (trans a.(aa_arg))).
 { now rw nth_error_map selected. }
 assert (raw_function : nth_error (map (fun a => trans a.(aa_arg)) args) 3 = Some (trans fn.(aa_arg))).
 { now rw nth_error_map function. }
 rw trans_mkApps. intros w rel.
 destruct args as [|first args]; [destruct matched; discriminate selected|].
 revert raw_selected raw_function rel.
 set (ys := map (fun a => trans a.(aa_arg)) (first :: args)).
 intros raw_selected raw_function rel.
 change (below w (Ast.tApp (Ast.tConst c u) ys)) in rel.
 destruct (template_cov_below_const_app _ _ _ _ rel) as (xs & -> & args_rel).
 destruct (template_forall2_nth_error args_rel matched) as [[_ none]|(x & y & here & there & below_x)].
 { rewrite raw_selected in none. discriminate. }
 rewrite raw_selected in there. injection there as <-.
 destruct (template_forall2_nth_error args_rel 3) as [[_ none]|(fw & fy & fhere & fthere & below_fn)].
 { rewrite raw_function in none. discriminate. }
 rewrite raw_function in fthere. injection fthere as <-.
 rewrite spine trans_mkApps in below_x. cbn [map Ast.mkApps] in below_x.
 change (trans (tConst mk u')) with (Ast.tConst mk u') in below_x.
 destruct (template_cov_below_const_app _ _ _ _ below_x) as (zs & -> & zs_rel).
 pose proof (Forall2_length zs_rel) as len.
 destruct zs as [|z1 [|z2 [|z3 [|z4 zs]]]]; cbn in len; try discriminate len.
 destruct (template_forall2_nth_error zs_rel 2) as [[none _]|(z & m & zhere & mthere & below_z)];
   [discriminate none|].
 cbn in zhere, mthere. injection zhere as <-. injection mthere as <-.
 exists (Ast.mkApps fw (z3 :: skipn (S matched) xs)). split.
 - apply template_cov_below_mkApps_all; [exact below_fn|].
   constructor; [exact below_z|]. now apply Forall2_skipn.
 - intros result next.
   assert (nonempty : xs <> []) by (intros ->; destruct matched; discriminate here).
   destruct xs as [|x0 xs]; [contradiction|].
   eapply template_generic_whnf_application with (prefix := []).
   + eapply template_generic_whnf_axiom with (cb := trans_constant_body decl).
     * exact (constants.1 c decl declared).
     * change (option_map trans decl.(cst_body) = None).
       now rw (PCUICNormalComplete.quot_constant_body wfΣ declared kind).
   + reflexivity.
   + eapply template_generic_application_quot with (cb := trans_constant_body decl)
       (arg := Ast.tApp (Ast.tConst mk u') [z1; z2; z3]) (arg' := Ast.tApp (Ast.tConst mk u') [z1; z2; z3])
       (m3 := z3) (fn := fw).
     * exact (constants.1 c decl declared).
     * unfold template_quot_matched. cbn. rw kind. exact index.
     * exact here.
     * exact relevance.
     * eapply template_generic_whnf_application with (prefix := []).
       -- eapply template_generic_whnf_axiom with (cb := trans_constant_body decl').
          ++ exact (constants.1 mk decl' dmk).
          ++ change (option_map trans decl'.(cst_body) = None).
             now rw (PCUICNormalComplete.quot_constant_body wfΣ dmk kmk).
       -- reflexivity.
       -- apply (template_generic_application_constant_plain declarations universes) with (cb := trans_constant_body decl').
          ++ exact (constants.1 mk decl' dmk).
          ++ cbn [trans_constant_body Ast.Env.cst_quot]. rw kmk. exact I.
     * unfold TemplatePartial.p_quot_mk_spine. cbn [AstUtils.decompose_app].
       rw (constants.1 mk decl' dmk). cbn [trans_constant_body Ast.Env.cst_quot]. rw kmk. reflexivity.
     * exact fhere.
     * exact next.
     * exact (quots _ _ (constants.1 c decl declared) ltac:(cbn [trans_constant_body Ast.Env.cst_quot]; rw kind; discriminate)).
Qed.

Theorem template_partial_head_step j (cert : C.certified_derivation Σ j) :
  template_partial_step_statement j cert.
Proof.
  induction cert; cbn [template_partial_step_statement] in *; try exact tt.
  all: intros w outer parent ready bounded earlier.
  all: lazymatch type of bounded with
    | hsize _ ?step < _ => pose (source_step := step)
    end.
  - wrap_intro w parent.
    pose proof (next := template_partial_wrap_continuation Γ w _ _
      (template_head_step_mkApps Γ _ _ outer source_step) ready parent earlier X0 wtyped wrel).
    eapply template_cov_ready_at_prefix; [|exact next].
    rw !trans_mkApps TemplateConversionFoundations.TemplateConversionTranslation.trans_subst /=. intros Γ'. apply template_cov_prefix_beta_spine.
  - partial_primitive_spine source_step w outer ready parent earlier.
  - assert (selected : ∑ decl, (nth_error Γ i = Some decl) * (decl.(decl_body) = Some body)).
    { clear -e. destruct (nth_error Γ i) as [decl|] eqn:found; [|discriminate e].
      cbn in e. injection e as defined. exists decl. exact (eq_refl, defined). }
    destruct selected as [decl [found defined]]. partial_primitive_spine source_step w outer ready parent earlier.
  - partial_primitive_spine source_step w outer ready parent earlier.
  - destruct outer as [|a outer].
    + wrap_intro w parent.
      eapply template_cov_ready_at_prefix; [exact (template_cov_prefix_iota Γ ci p brs _ _ _ _ _ _ _ d e e0 e1 typed)|].
      exact (template_partial_wrap_continuation Γ w _ _ source_step ready parent earlier X0 wtyped wrel).
    + exact (template_partial_wrap_atom_step_spine Γ w _ _ source_step (a :: outer) eq_refl
        ltac:(discriminate) ready parent earlier).
  - destruct outer as [|a outer].
    + wrap_intro w parent.
      pose (guard_task := ({| type_task_left := cert1; type_task_right := cert2 |} :
        template_type_task (Σ := Σ) (C.ic_context d) (C.ic_left d) (C.ic_right d) d.(C.ic_sort))).
      assert (guard_lower : template_task_lt (task_types _ _ _ _ guard_task)
        (task_head Γ _ parent)).
      { left. change (csize cert1 + csize cert2 < template_head_task_size parent).
        change (S (csize cert1 + csize cert2 + csize cert3) < template_head_task_size parent) in bounded. lia. }
      replace (trans parent.(head_task_end)) with
        (if constructor_fields_are_proofs d.(C.ic_cdecl) && true
         then trans parent.(head_task_end) else trans (tCase ci p c brs))
        by (rw (normal_case_guard_fields _ _ _ _ e); reflexivity).
      apply (template_cov_singleton_ready Γ ci p c brs _ (PCUICCertifiedHeadComputation.computational_case_data wfΣ Γ ci p c brs d)
        d.(C.ic_case_typing) true).
      * intros Γ' wA wB hΓ hA hB.
        pose proof (compared := earlier _ guard_lower Γ' wA wB hΓ hA hB).
        change (template_local_call (request_compare Γ'
          (Ast.tSort Sort.type0) (Sort.super Sort.type0) wA wB) (Some (normal_form_eqb Σ nl nr))) in compared.
        now rw (normal_case_guard_comparison _ _ _ _ e) in compared.
      * intro accepted. exact (template_partial_wrap_continuation Γ w _ _ source_step ready parent earlier X0 wtyped wrel).
    + exact (template_partial_wrap_atom_step_spine Γ w _ _ source_step (a :: outer) eq_refl
        ltac:(discriminate) ready parent earlier).
  - partial_primitive_spine source_step w outer ready parent earlier.
  - partial_primitive_spine source_step w outer ready parent earlier.
  - wrap_intro w parent.
    pose proof (next := template_partial_wrap_continuation Γ w _ _
      (template_head_step_mkApps Γ _ _ outer source_step) ready parent earlier X0 wtyped wrel).
    eapply template_cov_ready_at_prefix; [|exact next].
    rewrite <- (mkApps_app fn args outer).
    rewrite <- (mkApps_app (tFix mfix idx) args outer).
    assert (typed_flat : typing Σ Γ (mkApps (tFix mfix idx) (args ++ outer)) X).
    { rw mkApps_app. exact typed. }
    assert (inside : narg < #|args|) by (apply nth_error_Some; rw e1; discriminate).
    assert (selected : nth_error (args ++ outer) narg = Some a).
    { rw nth_error_app1; assumption. }
    assert (constructor : isConstruct_app a.(aa_arg) = true).
    { pose proof e0 as selected_constructor. unfold is_constructor in selected_constructor.
      now rw nth_error_map e1 in selected_constructor. }
    exact (template_cov_prefix_fix Γ mfix idx (args ++ outer)
      X narg fn a Targ typed_flat e selected constructor t0 i).
  - subst narg.
    assert (flattened : mkApps (mkApps (tFix mfix idx) (pre ++ a :: suffix)) outer =
      mkApps (tFix mfix idx) (pre ++ a :: (suffix ++ outer))).
    { rw -mkApps_app -app_assoc. reflexivity. }
    pose (wflattened := f_equal (template_wrap w) flattened).
    assert (flat_ready : template_wrap_ready (Σ := Σ) w (mkApps (tFix mfix idx) (pre ++ a :: (suffix ++ outer))))
      by (rewrite -flattened; exact ready).
    pose (flat_parent := template_head_task_transport wflattened parent).
    destruct (template_partial_head_transport Γ _ _ wflattened parent earlier) as [flat_earlier readback].
    apply readback.
    destruct (template_wrap_fix_argument_smaller wfΣ hInj hHeads hNorm hComparison hUp w a e eq_refl
      (Targ; (t, i)) flat_ready flat_parent) as [inner smaller].
    exact (template_partial_wrap_reducing_fix_argument Γ w mfix idx pre a (suffix ++ outer) fn Targ
      e t i flat_ready flat_parent inner smaller
      (template_head_task_reduces wfΣ hNorm hInj Γ _ _ cert inner) flat_earlier).
  (** The quotient steps follow the Template step: the eliminator's matched
      node is a [Quot.mk] spine, which the Template step recognizes after
      reducing it to itself, or that node reduces first. *)
  - wrap_intro w parent.
    lazymatch type of source_step with
    | C.certified_derivation _ (C.nj_step _ (mkApps (tConst ?c ?u) [?n1; ?n2; ?n3; ?n4; ?n5; ?n6])
        (tApp ?na ?sA ?sB ?A ?B (aa_arg ?n4') (aa_arg ?mk3))) =>
      pose proof (next := template_partial_wrap_continuation Γ w _ _
        (template_head_step_mkApps Γ _ _ outer source_step) ready parent earlier X0 wtyped wrel);
      eapply template_cov_ready_at_prefix; [|exact next];
      rewrite <- (mkApps_app (tConst c u) [n1; n2; n3; n4; n5; n6] outer);
      change (trans (mkApps (tApp na sA sB A B (aa_arg n4') (aa_arg mk3)) outer)) with
        (trans (mkApps n4.(aa_arg) (mk_app_annot na sA sB A B mk3.(aa_arg) :: outer)));
      assert (typed_flat : typing Σ Γ (mkApps (tConst c u) ([n1; n2; n3; n4; n5; n6] ++ outer)) X)
        by (rw mkApps_app; exact typed);
      lazymatch goal with
      | spine : aa_arg n6 = mkApps (tConst ?mk ?u') [?mk1; ?mk2; ?mk3'],
        dmk : declared_constant _ ?mk ?decl', kmk : cst_quot ?decl' = Some QuotMk,
        d : declared_constant _ c ?decl, kd : cst_quot ?decl = Some QuotLift,
        targ : typing _ _ (aa_arg n6) ?Tq, rel : is_relevant _ _ _ ?Tq |- _ =>
        pose proof (template_cov_prefix_quot (template_constants_of_translation wfΣ translated) Γ c u decl QuotLift ([n1; n2; n3; n4; n5; n6] ++ outer)
          X 5 n6 mk u' decl' mk1 mk2 mk3' n4 Tq d kd eq_refl typed_flat eq_refl eq_refl spine dmk kmk targ rel) as prefix;
        rw !trans_mkApps in prefix |- *; cbn [map aa_arg app skipn] in prefix |- *; exact prefix
      end
    end.
  - lazymatch goal with
    | d : declared_constant _ ?c ?decl, kd : cst_quot ?decl = Some QuotLift,
      targ : typing _ _ (aa_arg ?n6) ?Tq, rel : is_relevant _ _ _ ?Tq,
      cert : C.certified_derivation _ (C.nj_step _ (aa_arg ?n6) ?q') |- context [mkApps (tConst ?c ?u) [?n1; ?n2; ?n3; ?n4; ?n5; ?n6]] =>
      assert (flattened : mkApps (mkApps (tConst c u) [n1; n2; n3; n4; n5; n6]) outer =
        mkApps (tConst c u) ([n1; n2; n3; n4; n5] ++ n6 :: outer)) by (rw -mkApps_app; reflexivity);
      pose (wflattened := f_equal (template_wrap w) flattened);
      assert (flat_ready : template_wrap_ready (Σ := Σ) w (mkApps (tConst c u) ([n1; n2; n3; n4; n5] ++ n6 :: outer)))
        by (rewrite -flattened; exact ready);
      pose (flat_parent := template_head_task_transport wflattened parent);
      destruct (template_partial_head_transport Γ _ _ wflattened parent earlier) as [flat_earlier readback];
      apply readback;
      destruct (template_wrap_quot_argument_smaller wfΣ hInj hHeads hNorm hComparison hUp (pre := [n1; n2; n3; n4; n5]) (suffix := outer) w n6 d kd eq_refl
        (Tq; (targ, rel)) flat_ready flat_parent) as [inner smaller];
      exact (template_partial_wrap_reducing_quot_argument (template_constants_of_translation wfΣ translated) Γ w c u decl QuotLift [n1; n2; n3; n4; n5] n6 outer Tq
        d kd eq_refl targ rel
        (fun x y typed step => template_head_step_mkApps Γ _ _ outer
          (C.dn_quot_lift_arg Σ Γ c u decl n1 n2 n3 n4 n5 (template_replace_argument n6 x) y Tq d kd typed rel step))
        flat_ready flat_parent inner smaller
        (template_head_task_reduces wfΣ hNorm hInj Γ _ _ cert inner) flat_earlier)
    end.
  - wrap_intro w parent.
    lazymatch type of source_step with
    | C.certified_derivation _ (C.nj_step _ (mkApps (tConst ?c ?u) [?n1; ?n2; ?n3; ?n4; ?n5])
        (tApp ?na ?sA ?sB ?A ?B (aa_arg ?n4') (aa_arg ?mk3))) =>
      pose proof (next := template_partial_wrap_continuation Γ w _ _
        (template_head_step_mkApps Γ _ _ outer source_step) ready parent earlier X0 wtyped wrel);
      eapply template_cov_ready_at_prefix; [|exact next];
      rewrite <- (mkApps_app (tConst c u) [n1; n2; n3; n4; n5] outer);
      change (trans (mkApps (tApp na sA sB A B (aa_arg n4') (aa_arg mk3)) outer)) with
        (trans (mkApps n4.(aa_arg) (mk_app_annot na sA sB A B mk3.(aa_arg) :: outer)));
      assert (typed_flat : typing Σ Γ (mkApps (tConst c u) ([n1; n2; n3; n4; n5] ++ outer)) X)
        by (rw mkApps_app; exact typed);
      lazymatch goal with
      | spine : aa_arg n5 = mkApps (tConst ?mk ?u') [?mk1; ?mk2; ?mk3'],
        dmk : declared_constant _ ?mk ?decl', kmk : cst_quot ?decl' = Some QuotMk,
        d : declared_constant _ c ?decl, kd : cst_quot ?decl = Some QuotInd,
        targ : typing _ _ (aa_arg n5) ?Tq, rel : is_relevant _ _ _ ?Tq |- _ =>
        pose proof (template_cov_prefix_quot (template_constants_of_translation wfΣ translated) Γ c u decl QuotInd ([n1; n2; n3; n4; n5] ++ outer)
          X 4 n5 mk u' decl' mk1 mk2 mk3' n4 Tq d kd eq_refl typed_flat eq_refl eq_refl spine dmk kmk targ rel) as prefix;
        rw !trans_mkApps in prefix |- *; cbn [map aa_arg app skipn] in prefix |- *; exact prefix
      end
    end.
  - lazymatch goal with
    | d : declared_constant _ ?c ?decl, kd : cst_quot ?decl = Some QuotInd,
      targ : typing _ _ (aa_arg ?n5) ?Tq, rel : is_relevant _ _ _ ?Tq,
      cert : C.certified_derivation _ (C.nj_step _ (aa_arg ?n5) ?q') |- context [mkApps (tConst ?c ?u) [?n1; ?n2; ?n3; ?n4; ?n5]] =>
      assert (flattened : mkApps (mkApps (tConst c u) [n1; n2; n3; n4; n5]) outer =
        mkApps (tConst c u) ([n1; n2; n3; n4] ++ n5 :: outer)) by (rw -mkApps_app; reflexivity);
      pose (wflattened := f_equal (template_wrap w) flattened);
      assert (flat_ready : template_wrap_ready (Σ := Σ) w (mkApps (tConst c u) ([n1; n2; n3; n4] ++ n5 :: outer)))
        by (rewrite -flattened; exact ready);
      pose (flat_parent := template_head_task_transport wflattened parent);
      destruct (template_partial_head_transport Γ _ _ wflattened parent earlier) as [flat_earlier readback];
      apply readback;
      destruct (template_wrap_quot_argument_smaller wfΣ hInj hHeads hNorm hComparison hUp (pre := [n1; n2; n3; n4]) (suffix := outer) w n5 d kd eq_refl
        (Tq; (targ, rel)) flat_ready flat_parent) as [inner smaller];
      exact (template_partial_wrap_reducing_quot_argument (template_constants_of_translation wfΣ translated) Γ w c u decl QuotInd [n1; n2; n3; n4] n5 outer Tq
        d kd eq_refl targ rel
        (fun x y typed step => template_head_step_mkApps Γ _ _ outer
          (C.dn_quot_ind_arg Σ Γ c u decl n1 n2 n3 n4 (template_replace_argument n5 x) y Tq d kd typed rel step))
        flat_ready flat_parent inner smaller
        (template_head_task_reduces wfΣ hNorm hInj Γ _ _ cert inner) flat_earlier)
    end.
  - apply (IHcert w (mk_app_annot na sA sB A B a :: outer) parent ready).
    + change (S (hsize (Σ := Σ) _ cert) < template_head_task_size parent) in bounded.
      change (hsize (Σ := Σ) _ cert < template_head_task_size parent). lia.
    + exact earlier.
  - destruct outer as [|a outer].
    + destruct (template_wrap_case_scrutinee_smaller wfΣ hNorm hInj hComparison hUp w d e ready parent) as [inner smaller].
      exact (template_partial_wrap_reducing_case Γ w ci p c brs T mdecl idecl d e e0 t ready parent inner smaller
        (template_head_task_reduces wfΣ hNorm hInj Γ _ _ cert inner) earlier).
    + exact (template_partial_wrap_atom_step_spine Γ w _ _ source_step (a :: outer) eq_refl
        ltac:(discriminate) ready parent earlier).
  - destruct outer as [|a outer].
    + intros Γ' hΓ X0 wi wtyped wrel.
      destruct (template_wrap_typed Γ w _ X0 wtyped wrel) as [X [typed rel]].
      destruct (annotated_projection_inversion typed)
        as [md [id [cd [pd [declared [cu [scrutinee rest]]]]]]].
      destruct (template_wrap_projection_scrutinee_smaller w ready parent) as [inner smaller].
      exact (template_partial_wrap_reducing_projection Γ w p u pars s c _ scrutinee ready parent inner smaller
        (template_head_task_reduces wfΣ hNorm hInj Γ _ _ cert inner) earlier Γ' hΓ X0 wi wtyped wrel).
    + exact (template_partial_wrap_atom_step_spine Γ w _ _ source_step (a :: outer) eq_refl
        ltac:(discriminate) ready parent earlier).
  (* The lift steps [dn_up_refl], [dn_up_up], [dn_up_prod] are invisible to
     [trans], which erases [tUp]: Template continues with the same term. A
     lift is a type, so it is never applied. *)
  - destruct outer as [|a outer].
    + wrap_intro w parent.
      exact (template_partial_wrap_continuation Γ w _ _ source_step ready parent earlier X0 wtyped wrel).
    + exact (template_partial_wrap_atom_step_spine Γ w _ _ source_step (a :: outer) eq_refl
        ltac:(discriminate) ready parent earlier).
  - destruct outer as [|a outer].
    + wrap_intro w parent.
      exact (template_partial_wrap_continuation Γ w _ _ source_step ready parent earlier X0 wtyped wrel).
    + exact (template_partial_wrap_atom_step_spine Γ w _ _ source_step (a :: outer) eq_refl
        ltac:(discriminate) ready parent earlier).
  - destruct outer as [|a outer].
    + wrap_intro w parent.
      exact (template_partial_wrap_continuation Γ w _ _ source_step ready parent earlier X0 wtyped wrel).
    + exact (template_partial_wrap_atom_step_spine Γ w _ _ source_step (a :: outer) eq_refl
        ltac:(discriminate) ready parent earlier).
  (* A step under a lift with distinct sorts steps the lift's code: the
     code's own step certificate runs inside the lift frame. *)
  - destruct outer as [|a outer].
    + destruct w as [[s0 s0']|]; [destruct ready as [_ []]|].
      refine (IHcert (Some (s, s')) [] parent _ _ earlier).
      * split; [assumption|cbn [mkApps template_not_up]; assumption].
      * change (S (hsize (Σ := Σ) _ cert) < template_head_task_size parent) in bounded.
        change (hsize (Σ := Σ) _ cert < template_head_task_size parent). lia.
    + exact (template_partial_wrap_atom_step_spine Γ w _ _ source_step (a :: outer) eq_refl
        ltac:(discriminate) ready parent earlier).
  (* The lazy push of an arity lift is invisible to [trans], which erases
     the lift: Template continues with the same term. *)
  - wrap_intro w parent.
    pose proof (next := template_partial_wrap_continuation Γ w _ _
      (template_head_step_mkApps Γ _ _ outer source_step) ready parent earlier X0 wtyped wrel).
    rw trans_mkApps. rw trans_mkApps TemplateConversionSimulations.TemplateConversionReduction.trans_up_at in next. exact next.
  (* A step under an arity lift steps the lifted function, which Template
     sees as the head of the spine. *)
  - destruct (template_wrap_lift_smaller wfΣ Γ w T s' f outer ready parent) as [inner smaller].
    exact (template_partial_wrap_reducing_lift_head Γ w T s' f outer ready parent inner smaller
      (template_head_task_reduces wfΣ hNorm hInj Γ _ _ cert inner) earlier).
  (* A step of a coercion's stuck body: [trans] erases the coercion, so
     Template evaluates the body, a smaller task whose end is below the
     coercion's (lemma B, [template_upI_body_task]). A coercion is never
     a code, so it is never under a lift. *)
  - destruct outer as [|a0 outer].
    + destruct w as [[s0 s0']|].
      * cbn [template_partial_head_call_progress]. intros Γ' hΓ A w' typed. exfalso.
        pose proof (PCUICConversionBoundary.inversion_tUp typed) as code.
        repeat match type of code with prod _ _ => destruct code as [code _] end.
        destruct (PCUICAlphaAdmissible.inversion_tUpI code) as
          (md & id & cv & s1 & hd & hcov & _ & _ & _ & _ & _ & hT & hU).
        exact (PCUICChainCollapse.chain_ind_sort_absurd wfΣ hNorm hInj hT
          (PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ hU code)).
      * cbn [template_partial_head_call_progress]. intros Γ' hΓ A w' typed rel related.
        destruct (template_upI_body_task _ (head_task_red parent) _ _ _ _ _ _ _ _ eq_refl typed e
          (head_task_stop parent)) as [h [le tr]].
        destruct (PCUICAlphaAdmissible.inversion_tUpI typed) as
          (md & id & cv & s1 & hd & hcov & _ & _ & _ & hbody & _ & hT & hU).
        assert (relb : is_relevant typing Σ Γ (tInd i u args)).
        { destruct (ind_relevance id) eqn:r.
          - destruct (annotated_typing_boundary hbody) as [? sorted].
            exact (ComputationalSoundness.annotated_ind_is_relevant wfΣ hd r sorted).
          - exfalso. exact (PCUICNormalComplete.term_relevance_unique wfΣ hNorm hInj typed hU rel (ComputationalSoundness.annotated_ind_is_irrelevant wfΣ hd r hT)). }
        assert (lt : template_task_lt (task_head Γ t h) (task_head Γ _ parent)).
        { unfold template_task_lt, template_task_certificate, template_task_syntax.
          assert (template_head_task_size parent = hsize _ (head_task_red parent) + hsz (head_task_stop parent))%nat
            as eqp by reflexivity.
          destruct (Nat.eq_dec (template_head_task_size h) (template_head_task_size parent)).
          - right. split; [assumption|cbn [mkApps template_wrap PCUICSize.size]; lia].
          - left. lia. }
        destruct (earlier _ lt Γ' hΓ _ w' hbody relb related) as [r [call below]].
        exists r. split; [exact call|exact (tr r below)].
    + exact (template_partial_wrap_atom_step_spine Γ w _ _ source_step (a0 :: outer) eq_refl
        ltac:(discriminate) ready parent earlier).
  (* The push of a coercion into a constructor coerces the constructor's
     instance upwards and its fields in place; [trans] erases the field
     coercions, so a Template value below the source stays below. *)
  - destruct outer as [|a0 outer].
    + wrap_intro w parent.
      eapply template_cov_ready_at_prefix;
        [|exact (template_partial_wrap_continuation Γ w _ _ source_step ready parent earlier X0 wtyped wrel)].
      intros Γ' cw below. exists cw. split; [|apply template_generic_prefix_refl].
      cbn [mkApps] in below |- *.
      eapply template_cov_below_upI_construct; eassumption.
    + exact (template_partial_wrap_atom_step_spine Γ w _ _ source_step (a0 :: outer) eq_refl
        ltac:(discriminate) ready parent earlier).
  (* A coercion between instances equal at the compared positions, and two
     composed coercions, are invisible to [trans]: Template continues with
     the same term. *)
  - wrap_intro w parent.
    pose proof (next := template_partial_wrap_continuation Γ w _ _
      (template_head_step_mkApps Γ _ _ outer source_step) ready parent earlier X0 wtyped wrel).
    rw trans_mkApps. rw trans_mkApps in next. exact next.
  - wrap_intro w parent.
    pose proof (next := template_partial_wrap_continuation Γ w _ _
      (template_head_step_mkApps Γ _ _ outer source_step) ready parent earlier X0 wtyped wrel).
    rw trans_mkApps. rw trans_mkApps in next. exact next.
  (* The push of a coercion out of a matched scrutinee: [trans] erases the
     coercion, and the pushed match sits at an instance below with other
     parameters and indices (note 201.30). *)
  - destruct outer as [|a0 outer].
    + wrap_intro w parent.
      eapply template_cov_ready_at_prefix;
        [|exact (template_partial_wrap_continuation Γ w _ _ source_step ready parent earlier X0 wtyped wrel)].
      intros Γ' cw below. exists cw. split; [|apply template_generic_prefix_refl].
      cbn [mkApps] in below |- *.
      eapply template_cov_below_upI_case; eassumption.
    + exact (template_partial_wrap_atom_step_spine Γ w _ _ source_step (a0 :: outer) eq_refl
        ltac:(discriminate) ready parent earlier).
Qed.

(** The rejecting irrelevant singleton guard leaves every input below the
    translated match in place. *)
Lemma template_cov_singleton_stuck Γ ci p c brs T
 (d : PCUICDeepNormal.irrelevant_case_data Σ Γ ci p c brs)
 (typed : typing Σ Γ (tCase ci p c brs) T) guard
 (compared : forall Γ' wA wB, template_ctx_below Γ' (trans_local (PCUICDeepNormal.ic_context d)) ->
   below wA (trans (PCUICDeepNormal.ic_left d)) -> below wB (trans (PCUICDeepNormal.ic_right d)) ->
   template_local_call (request_compare Γ' (Ast.tSort Sort.type0) (Sort.super Sort.type0) wA wB) (Some guard))
 (rejected : constructor_fields_are_proofs d.(PCUICDeepNormal.ic_cdecl) && guard = false)
 G (hG : template_ctx_below G (trans_local Γ)) w :
 below w (trans (tCase ci p c brs)) ->
 template_local_call (request_whnf G w) (Some w).
Proof.
 intros rel.
 destruct (template_declared_inductive wfΣ translated d.(PCUICDeepNormal.ic_declared))
   as [rawmd [rawid [[block metadata] lookup]]].
 pose proof (raw_branches := f_equal (map template_erased_branch) d.(PCUICDeepNormal.ic_one_branch)).
 assert (plain : template_cov_case_block declarations universes ci.(ci_ind) = false).
 { unfold template_cov_case_block. rewrite lookup (template_translated_relevance _ _ _ _ _ _ metadata)
     d.(PCUICDeepNormal.ic_relevance). apply andb_false_r. }
 change (trans (tCase ci p c brs)) with
   (Ast.tCase ci (template_erased_predicate p) (trans c) (map template_erased_branch brs)) in rel |- *.
 inversion rel as [| | | | | | | | ci0 pw pt cw ct brsw brst hp hc hb | | | | | ha]; subst; [|discriminate].
 inversion hp as [pw0 pt0 cb|pw0 pt0 _ hu hpp hi hctx hret]; subst; [congruence|].
 cbn [template_erased_predicate Ast.pinvert Ast.pparams Ast.puinst Ast.pcontext Ast.preturn] in *.
 inversion hi as [ixw ixt hix eiw eit|]; subst.
 rewrite raw_branches in hb.
 inversion hb as [|brw brt brsw' brst' [ebr hbr] hnil]; subst.
 inversion hnil; subst.
 cbn [template_erased_branch Ast.bcontext Ast.bbody] in ebr.
 cbn [template_erased_branch Ast.bcontext Ast.bbody] in hbr.
 pose proof (hmot := TemplateConversionAgreements.TemplateConversionSingleton.template_singleton_motive_application wfΣ d typed block metadata).
 pose proof (hbt := TemplateConversionAgreements.TemplateConversionSingleton.template_singleton_branch_application wfΣ d typed block metadata).
 rewrite -ebr in hbt.
 destruct (template_motive_application_full declarations universes template_universes_masked_refl _ _ _ pw (template_erased_predicate p)
   ixw _ cw (trans c) _ hu hpp hctx hret hix hc hmot) as (rw & hmotw & hrw).
 destruct (template_branch_application_full declarations universes template_universes_masked_refl _ _ _ pw (template_erased_predicate p)
   _ _ _ _ _ hu hpp hctx hret hbt) as (fw & bw & hbrw & hfw & hbw).
 assert (guard_w : template_local_call (request_compare (fw ++ G) (Ast.tSort Sort.type0)
   (Sort.super Sort.type0) (Ast.lift #|fw| 0 rw) bw) (Some guard)).
 { apply compared; [|clear -hrw hfw|exact hbw].
   - rewrite (TemplateConversionAgreements.TemplateConversionSingleton.template_singleton_context_trans d). apply Forall2_app; [exact hfw|exact hG].
   - rewrite (Forall2_length hfw) trans_local_length.
     pose proof (h := template_cov_below_lift _ _ _ _ hrw #|fw| 0).
     lazymatch type of hfw with template_ctx_full _ _ _ (trans_local ?X) =>
       rewrite (Forall2_length hfw) trans_local_length in h |- *;
       lazymatch type of h with below _ (Ast.lift _ _ (trans ?R)) =>
         rewrite -(TemplateConversionFoundations.TemplateConversionTranslation.trans_lift R) in h end end.
     exact h. }
 singleton_path lookup metadata d rawid eiw hmotw hbrw guard_w.
 rw rejected. template_local_constructor.
Qed.
(** Endpoints of the inputs below the translation of a weak-head normal
    form ([P82] item 4, note 201.42): every input below the translation of
    a certified weak-head normal form is its own weak-head normal form. The
    staged checker keeps the exact theorems of [TemplateConversionPartialEndpoint]. *)
Lemma template_below_stuck_head w v : below w v ->
 (match v with Ast.tConstruct _ _ _ | Ast.tCoFix _ _ => False | _ => True end) ->
 (match w with Ast.tConstruct _ _ _ | Ast.tCoFix _ _ => False | _ => True end).
Proof. intros rel. inversion rel; subst; cbn; auto. Qed.

Lemma template_below_decompose_stuck w v : below w v ->
 (match fst (AstUtils.decompose_app v) with Ast.tConstruct _ _ _ | Ast.tCoFix _ _ => False | _ => True end) ->
 (match fst (AstUtils.decompose_app w) with Ast.tConstruct _ _ _ | Ast.tCoFix _ _ => False | _ => True end).
Proof.
 intros rel. destruct w as [] eqn:ew; try (intros; exact I); subst.
 all: try solve [inversion rel; subst; cbn [AstUtils.decompose_app fst]; auto].
 destruct (template_cov_below_app_inv _ _ _ _ _ rel) as (g' & ys & -> & hg & _).
 cbn [AstUtils.decompose_app fst]. exact (template_below_stuck_head _ _ hg).
Qed.

Lemma template_below_ordinary w v : below w v ->
 (match v with Ast.tApp _ _ | Ast.tLambda _ _ _ | Ast.tFix _ _ | Ast.tConst _ _ => False | _ => True end) ->
 (match w with Ast.tApp _ _ | Ast.tLambda _ _ _ | Ast.tFix _ _ | Ast.tConst _ _ => False | _ => True end).
Proof. intros rel. inversion rel; subst; cbn; auto. Qed.

Lemma template_below_leaf w v : below w v ->
 (match v with
  | Ast.tRel _ | Ast.tConst _ _ | Ast.tApp _ _ | Ast.tCase _ _ _ _ | Ast.tProj _ _
  | Ast.tLetIn _ _ _ _ | Ast.tCast _ _ _ => False
  | _ => True end) ->
 (match w with
  | Ast.tRel _ | Ast.tConst _ _ | Ast.tApp _ _ | Ast.tCase _ _ _ _ | Ast.tProj _ _
  | Ast.tLetIn _ _ _ _ | Ast.tCast _ _ _ => False
  | _ => True end).
Proof. intros rel. inversion rel; subst; cbn; auto. Qed.

Lemma template_below_quot_mk_spine_none w v : below w v ->
 TemplatePartial.p_quot_mk_spine declarations v = None ->
 TemplatePartial.p_quot_mk_spine declarations w = None.
Proof.
 intros rel. destruct w as [] eqn:ew; subst; try (intros; reflexivity).
 match type of rel with below (Ast.tApp ?g ?zs) _ =>
   destruct (template_cov_below_app_inv _ _ _ _ _ rel) as (g' & ys & -> & hg & spine);
   unfold TemplatePartial.p_quot_mk_spine; cbn [AstUtils.decompose_app];
   destruct g; try (intros; reflexivity) end.
 inversion hg; subst.
 destruct spine as [[_ all]|(ind & some & _)]; [|discriminate some].
 apply Forall2_length in all.
 match type of all with #|?zs| = #|?ys| =>
   destruct zs as [|z1 [|z2 [|z3 [|z4 zs]]]]; destruct ys as [|y1 [|y2 [|y3 [|y4 ys]]]];
   cbn in all; try discriminate all; try (intros; reflexivity) end.
 destruct (template_lookup declarations _) as [[cb|]|]; try (intros; reflexivity).
 destruct (Ast.Env.cst_quot cb) as [[]|]; intros h; try reflexivity; discriminate h.
Qed.

Lemma template_spine_completes_length t args args' : #|args| = #|args'| ->
 template_spine_completes (Σ := Σ) t args -> template_spine_completes (Σ := Σ) t args'.
Proof. unfold template_spine_completes. intros e. rewrite e. exact id. Qed.

(** The guards met on inputs below the translations. *)
Definition template_endpoint_guards_below bound : Prop :=
 forall Γ A B n m s (left : C.deep_type Σ Γ A n s) (right : C.deep_type Σ Γ B m s),
   csize left + csize right < bound ->
   forall Γ' wA wB, template_ctx_below Γ' (trans_local Γ) -> below wA (trans A) -> below wB (trans B) ->
   template_local_call (request_compare Γ' (Ast.tSort Sort.type0) (Sort.super Sort.type0) wA wB)
     (Some (normal_form_eqb Σ n m)).

Lemma template_endpoint_guards_below_weaken small large : small <= large ->
 template_endpoint_guards_below large -> template_endpoint_guards_below small.
Proof. intros bounded ready Γ A B n m s left right lower.
 apply (ready Γ A B n m s left right). lia. Qed.

Definition template_neutral_below Γ t : Prop :=
 forall G, template_ctx_below G (trans_local Γ) -> forall w, below w (trans t) ->
 template_local_call (request_whnf G w) (Some w) /\
 (PCUICNormalSyntax.isFixApp t = false -> forall args, ~ template_spine_completes (Σ := Σ) t args ->
   template_local_call (request_whnf G (Ast.mkApps w args)) (Some (Ast.mkApps w args))).

Lemma template_neutral_below_ordinary Γ t
 (ordinary : match trans t with Ast.tApp _ _ | Ast.tLambda _ _ _ | Ast.tFix _ _ | Ast.tConst _ _ => False | _ => True end)
 (bare : forall G, template_ctx_below G (trans_local Γ) -> forall w, below w (trans t) -> template_local_call (request_whnf G w) (Some w)) :
 template_neutral_below Γ t.
Proof.
 intros G hG w rel. split; [exact (bare G hG w rel)|]. intros _ args _.
 exact (template_partial_ordinary_spine declarations universes _ _ _
   (template_below_ordinary _ _ rel ordinary) (bare G hG w rel)).
Qed.

Lemma template_neutral_below_fix Γ ds idx args
 (bare : forall G, template_ctx_below G (trans_local Γ) -> forall w, below w (trans (mkApps (tFix ds idx) args)) ->
   template_local_call (request_whnf G w) (Some w)) :
 template_neutral_below Γ (mkApps (tFix ds idx) args).
Proof.
 intros G hG w rel. split; [exact (bare G hG w rel)|]. unfold PCUICNormalSyntax.isFixApp. rw head_mkApps. discriminate.
Qed.

Lemma template_below_fix_spine w ds idx args :
 below w (trans (mkApps (tFix ds idx) args)) ->
 exists es ws, w = Ast.mkApps (Ast.tFix es idx) ws /\
  Forall2 (fun d e => d.(TemplateConversion.B.dname) = e.(TemplateConversion.B.dname) /\
    d.(TemplateConversion.B.rarg) = e.(TemplateConversion.B.rarg) /\
    below d.(TemplateConversion.B.dtype) e.(TemplateConversion.B.dtype) /\
    below d.(TemplateConversion.B.dbody) e.(TemplateConversion.B.dbody)) es (map template_erased_definition ds) /\
  Forall2 below ws (map (fun a => trans a.(aa_arg)) args).
Proof.
 rw trans_mkApps. change (trans (tFix ds idx)) with (Ast.tFix (map template_erased_definition ds) idx).
 intros rel. destruct (template_cov_below_mkApps_inv' w (Ast.tFix (map template_erased_definition ds) idx) _ (fun _ => eq_refl) rel) as (wv & ws & -> & hv & hs).
 inversion hv; subst; try discriminate.
 eexists _, _. split; [reflexivity|]. split; eassumption.
Qed.

Lemma template_neutral_below_quot Γ c u decl k nodes
 (lookup : template_lookup declarations c = Some (Ast.Env.ConstantDecl (trans_constant_body decl)))
 (declared : declared_constant Σ c decl) (kind : decl.(cst_quot) = Some k)
 (stuck : forall G, template_ctx_below G (trans_local Γ) -> forall ws, Forall2 below ws (map (fun a => trans a.(aa_arg)) nodes) -> forall extra, template_local_exec
   (TemplatePartial.p_application_step declarations universes G (Ast.tConst c u) (ws ++ extra))
   (Some (Ast.mkApps (Ast.tConst c u) (ws ++ extra)))) :
 template_neutral_below Γ (mkApps (tConst c u) nodes).
Proof.
 intros G hG.
 assert (bare : template_local_call (request_whnf G (Ast.tConst c u)) (Some (Ast.tConst c u))).
 { apply template_generic_whnf_axiom with (cb := trans_constant_body decl).
   - exact lookup.
   - change (option_map trans decl.(cst_body) = None).
     now rw (PCUICNormalComplete.quot_constant_body wfΣ declared kind). }
 intros w rel. rw trans_mkApps in rel. change (trans (tConst c u)) with (Ast.tConst c u) in rel.
 destruct (template_cov_below_mkApps_inv' w (Ast.tConst c u) _ (fun _ => eq_refl) rel) as (wv & ws & -> & hv & hs).
 inversion hv; subst; try discriminate.
 split.
 - apply template_partial_constant_spine_stop; [exact bare|].
   specialize (stuck G hG ws hs []). rw app_nil_r in stuck. exact stuck.
 - intros _ extra _. rw AstUtils.mkApps_app.
   apply template_partial_constant_spine_stop; [exact bare|exact (stuck G hG ws hs extra)].
Qed.

Lemma template_neutral_below_quot_stuck Γ c u decl k nodes node matched T
  (declared : declared_constant Σ c decl) (kind : decl.(cst_quot) = Some k)
  (index : match k with QuotLift => matched = 5 | QuotInd => matched = 4 | _ => False end)
  (selected : nth_error nodes matched = Some node)
  (typed : typing Σ Γ (mkApps (tConst c u) nodes) T)
  (blocked : quot_mk_spineb Σ node.(aa_arg) = false)
  (free : PCUICErasureDeterminism.spine_up_free node.(aa_arg) = true)
  (bare : forall G, template_ctx_below G (trans_local Γ) -> forall w, below w (trans node.(aa_arg)) -> template_local_call (request_whnf G w) (Some w)) :
  template_neutral_below Γ (mkApps (tConst c u) nodes).
Proof.
  destruct (ComputationalSoundness.annotated_mkApps_argument typed selected) as [argument sorted].
  pose proof (relevance := template_quot_relevance_typed wfΣ hInj hNorm k declared kind index typed selected argument sorted).
  pose proof (constants := template_constants_of_translation wfΣ translated).
  pose proof (lookup := constants.1 c decl declared).
  apply (template_neutral_below_quot Γ c u decl k nodes lookup declared kind).
  intros G hG ws hs extra.
  assert (raw_selected : nth_error (map (fun a => trans a.(aa_arg)) nodes) matched = Some (trans node.(aa_arg))).
  { now rw nth_error_map selected. }
  destruct (Forall2_nth_error_Some_r _ _ _ _ _ _ _ raw_selected hs) as (wn & wsel & hwn).
  assert (selected' : nth_error (ws ++ extra) matched = Some wn).
  { rw nth_error_app1; [apply nth_error_Some; rw wsel; discriminate|exact wsel]. }
  destruct (relevance_of_sort node.(aa_sdom)) eqn:rel.
  - eapply template_generic_application_quot_stuck with (cb := trans_constant_body decl) (matched := matched).
    + exact lookup.
    + unfold template_quot_matched. cbn [trans_constant_body Ast.Env.cst_quot]. rw kind. exact index.
    + exact selected'.
    + exact relevance.
    + exact (bare G hG wn hwn).
    + exact (template_below_quot_mk_spine_none _ _ hwn (template_quot_mk_spine_none wfΣ constants _ free blocked)).
    + exact (template_spine_selected_split _ _ _ selected').
    + exact (quots _ _ lookup ltac:(cbn [trans_constant_body Ast.Env.cst_quot]; rw kind; discriminate)).
  - eapply template_generic_application_quot_irrelevant with (cb := trans_constant_body decl) (matched := matched).
    + exact lookup.
    + unfold template_quot_matched. cbn [trans_constant_body Ast.Env.cst_quot]. rw kind. exact index.
    + exact selected'.
    + exact relevance.
    + exact (quots _ _ lookup ltac:(cbn [trans_constant_body Ast.Env.cst_quot]; rw kind; discriminate)).
Qed.

Lemma template_neutral_below_quot_irrelevant Γ c u decl k nodes node matched T Tq
  (declared : declared_constant Σ c decl) (kind : decl.(cst_quot) = Some k)
  (index : match k with QuotLift => matched = 5 | QuotInd => matched = 4 | _ => False end)
  (selected : nth_error nodes matched = Some node)
  (typed : typing Σ Γ (mkApps (tConst c u) nodes) T)
  (argument : typing Σ Γ node.(aa_arg) Tq) (irrelevant : is_irrelevant typing Σ Γ Tq) :
  template_neutral_below Γ (mkApps (tConst c u) nodes).
Proof.
  pose proof (relevance := template_typed_quot_relevance wfΣ hInj hNorm k declared kind index typed selected argument irrelevant).
  pose proof (lookup := (template_constants_of_translation wfΣ translated).1 c decl declared).
  apply (template_neutral_below_quot Γ c u decl k nodes lookup declared kind).
  intros G hG ws hs extra.
  assert (raw_selected : nth_error (map (fun a => trans a.(aa_arg)) nodes) matched = Some (trans node.(aa_arg))).
  { now rw nth_error_map selected. }
  destruct (Forall2_nth_error_Some_r _ _ _ _ _ _ _ raw_selected hs) as (wn & wsel & hwn).
  eapply template_generic_application_quot_irrelevant with (cb := trans_constant_body decl) (matched := matched).
  - exact lookup.
  - unfold template_quot_matched. cbn [trans_constant_body Ast.Env.cst_quot]. rw kind. exact index.
  - rw nth_error_app1; [apply nth_error_Some; rw wsel; discriminate|exact wsel].
  - exact relevance.
  - exact (quots _ _ lookup ltac:(cbn [trans_constant_body Ast.Env.cst_quot]; rw kind; discriminate)).
Qed.

Definition template_neutral_below_statement j (cert : C.certified_derivation Σ j) : Prop :=
 match j as j0 return C.certified_derivation Σ j0 -> Prop with
 | C.nj_whne Γ t => fun cert => template_endpoint_guards_below (hsize (Σ := Σ) _ cert) ->
     forall T, typing Σ Γ t T -> is_relevant typing Σ Γ T -> template_neutral_below Γ t
 | _ => fun _ => True
 end cert.

Ltac below_child_ready ready cert :=
 let child_ready := fresh "child_ready" in
 assert (child_ready : template_endpoint_guards_below (hsize (Σ := Σ) _ cert));
 [eapply template_endpoint_guards_below_weaken; [|exact ready]; simpl; unfold pick; simpl; lia|].

Lemma template_supported_stuck v :
 TemplateConversionHeadRanks.TemplateConversionTypeHeadShape.template_supported_type_head v ->
 (match fst (AstUtils.decompose_app v) with Ast.tConstruct _ _ _ | Ast.tCoFix _ _ => False | _ => True end).
Proof.
 unfold TemplateConversionHeadRanks.TemplateConversionTypeHeadShape.template_supported_type_head. destruct (AstUtils.decompose_app v) as [h args].
 cbn [fst]. destruct h; first [contradiction|exact I|intros; exact I].
Qed.

Theorem template_certified_neutral_below j (cert : C.certified_derivation Σ j) :
 template_neutral_below_statement j cert.
Proof.
 induction cert; cbn [template_neutral_below_statement] in *; try exact I.
 - intros ready T typed hr. clear ready. apply template_neutral_below_ordinary; [exact I|].
   intros G hG w rel. change (trans (tRel i)) with (Ast.tRel i) in rel. inversion rel; subst.
   destruct (nth_error Γ i) as [decl|] eqn:selected; [|discriminate e].
   cbn in e. injection e as empty.
   assert (selected' : nth_error (trans_local Γ) i = Some (trans_decl decl))
     by (unfold trans_local; now rw nth_error_map selected).
   destruct (Forall2_nth_error_Some_r _ _ _ _ _ _ _ selected' hG) as (d' & found' & _ & _ & hb).
   apply template_generic_whnf_assumption with (d := d'); [exact found'|].
   destruct (TemplateBasicAst.decl_body d') eqn:bd; [|reflexivity].
   exfalso. revert hb. unfold trans_decl. cbn. rewrite empty. intro hb. exact hb.
 - intros ready T typed hr. intros G hG w rel. change (trans (tConst c u)) with (Ast.tConst c u) in rel.
   inversion rel; subst.
   exact (template_partial_endpoint_constant_in wfΣ quots G c u decl
     (template_declared_constant wfΣ translated c decl d) d e).
 - intros ready T typed hr.
   destruct (inversion_App_parts typed) as [domain [codomain [function argument]]].
   below_child_ready ready cert.
   pose proof (IH := IHcert child_ready _ (annotated_app_head typed)
     (PCUICErasureNormalDeterminism.app_function_relevant wfΣ hNorm hInj typed hr)).
   pose proof (head := template_function_spine_head Γ f _ (annotated_app_head typed) (inl (_; _; _; _; _; eq_refl))).
   change (template_neutral_below Γ (mkApps f [mk_app_annot na sA sB A B a])).
   intros G hG w rel. rw trans_mkApps in rel. cbn [map aa_arg] in rel.
   destruct (template_cov_below_mkApps_inv w _ [trans a] ltac:(discriminate) head rel) as (wv & ws & -> & hv & hs).
   inversion hs as [|wa ? ws' ? ha hnil]; subst. inversion hnil; subst.
   destruct (IH G hG wv hv) as [bare spine].
   match goal with plain : quot_eliminator_headb _ _ = false |- _ => split end.
   + apply (spine e [wa]). intro completes.
     match goal with plain : quot_eliminator_headb _ _ = false |- _ =>
       exact (template_spine_completes_nil _ (template_spine_completes_app na sA sB A B f a [] plain
         (template_spine_completes_length _ _ _ eq_refl completes))) end.
   + intros nonfix args incomplete. rw AstUtils.mkApps_app. apply (spine e (wa :: args)).
     intro completes. apply incomplete.
     match goal with plain : quot_eliminator_headb _ _ = false |- _ =>
       exact (template_spine_completes_app na sA sB A B f a args plain
         (template_spine_completes_length _ _ _ eq_refl completes)) end.
 - intros ready U typed hr. apply template_neutral_below_ordinary; [exact I|].
   below_child_ready ready cert.
   pose proof (IH := IHcert child_ready T t (template_case_scrutinee_relevant wfΣ hInj hNorm d e typed t)).
   destruct (template_declared_inductive wfΣ translated d)
     as [rawmd [rawid [[block raw] lookup]]].
   pose proof (shape := template_supported_stuck _ (TemplateConversionHeadRanks.TemplateConversionTypeHeadShape.template_certified_neutral_type_head _ _ cert)).
   intros G hG w rel.
   change (trans (tCase ci p c brs)) with
     (Ast.tCase ci (template_erased_predicate p) (trans c) (map template_erased_branch brs)) in rel.
   inversion rel; subst; try discriminate.
   match goal with h : below ?cw (trans c) |- _ =>
     pose proof (bare := proj1 (IH G hG cw h));
     pose proof (sw := template_below_decompose_stuck _ _ h shape) end.
   apply template_generic_whnf_case.
   destruct (AstUtils.decompose_app _) as [hw argsw] eqn:parts in sw. cbn [fst] in sw.
   eapply template_generic_case_stuck; [exact lookup| |exact bare|exact parts|exact sw].
   rw (template_translated_relevance _ _ _ _ _ _ raw). exact e.
 - intros ready T typed hr. apply template_neutral_below_ordinary; [exact I|].
   pose proof (compared := ready _ _ _ _ _ _ cert1 cert2
     ltac:(change (csize cert1 + csize cert2 < S (csize cert1 + csize cert2 + csize cert3)); lia)).
   intros G hG. exact (template_cov_singleton_stuck Γ ci p c brs T (PCUICCertifiedHeadComputation.computational_case_data wfΣ Γ ci p c brs d) typed _ compared
     ltac:(unfold normal_case_guard in e; exact e) G hG).
 - intros ready T typed hr. subst brs. apply template_neutral_below_ordinary; [exact I|].
   destruct (template_declared_inductive wfΣ translated d)
     as [rawmd [rawid [[block raw] lookup]]].
   intros G hG w rel.
   change (trans (tCase ci p c [])) with
     (Ast.tCase ci (template_erased_predicate p) (trans c) []) in rel.
   inversion rel; subst; try discriminate.
   match goal with h : Forall2 _ ?bw [] |- _ => inversion h; subst end.
   apply template_generic_whnf_case.
   unfold TemplatePartial.p_case_step.
   cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
   rw lookup (template_translated_relevance _ _ _ _ _ _ raw) e.
   assert (empty : rawid.(Ast.Env.ind_ctors) = []).
   { rw (template_translated_inductive_constructors _ _ _ _ _ _ raw) e0. reflexivity. }
   rw empty. template_local_constructor.
 - intros ready T typed hr. apply template_neutral_below_ordinary; [exact I|].
   destruct (annotated_projection_inversion typed)
     as [md [id [cd [pd [declared [cu [scrutinee rest]]]]]]].
   below_child_ready ready cert.
   pose proof (IH := IHcert child_ready _ scrutinee
     (PCUICErasureNormalDeterminism.projection_record_relevant wfΣ hNorm hInj typed hr)).
   pose proof (shape := template_supported_stuck _ (TemplateConversionHeadRanks.TemplateConversionTypeHeadShape.template_certified_neutral_type_head _ _ cert)).
   intros G hG w rel. change (trans (tProj p u pars s c)) with (Ast.tProj p (trans c)) in rel.
   inversion rel; subst; try discriminate.
   match goal with h : below ?cw (trans c) |- _ =>
     pose proof (bare := proj1 (IH G hG cw h));
     pose proof (sw := template_below_decompose_stuck _ _ h shape) end.
   eapply template_generic_whnf_projection; [exact bare|].
   destruct (AstUtils.decompose_app _) as [hw argsw] eqn:parts in sw. cbn [fst] in sw.
   eapply template_generic_projection_stuck; [exact parts|].
   destruct hw; first [contradiction|exact I].
 - intros ready T typed hr.
   change (template_neutral_below Γ (mkApps (tFix mfix idx) [])).
   apply template_neutral_below_fix. intros G hG w rel.
   destruct (template_below_fix_spine _ _ _ _ rel) as (es & ws & -> & hes & hws).
   inversion hws; subst. apply template_generic_whnf_leaf. exact I.
 - intros ready T typed hr. apply template_neutral_below_fix. intros G hG w rel.
   destruct (template_below_fix_spine _ _ _ _ rel) as (es & ws & -> & hes & hws).
   destruct (template_fix_below_unfold es _ idx narg (trans fn) hes ltac:(rw trans_unfold_fix e; reflexivity))
     as [[fn' unfolded] _].
   apply template_partial_fix_spine_stop.
   apply template_generic_application_fix_short with (rarg := narg) (value := fn'); [exact unfolded|].
   apply nth_error_None. rw (Forall2_length hws) length_map.
   destruct (nth_error_None (map aa_arg args) narg) as [hn _]. specialize (hn e0). rw length_map in hn. exact hn.
 - intros ready T typed hr.
   change (template_endpoint_guards_below (S (hsize (Σ := Σ) _ cert))) in ready.
   destruct (nth_error args narg) as [annot|] eqn:selected.
   2: { rw nth_error_map selected in e0. discriminate e0. }
   rw nth_error_map selected in e0. injection e0 as <-.
   destruct (ComputationalSoundness.annotated_mkApps_argument typed selected) as [argument sorted].
   pose proof (relevance := template_fix_relevance_typed wfΣ hInj hNorm typed e selected argument sorted).
   below_child_ready ready cert.
   apply template_neutral_below_fix. intros G hG w rel.
   destruct (template_below_fix_spine _ _ _ _ rel) as (es & ws & -> & hes & hws).
   destruct (template_fix_below_unfold es _ idx narg (trans fn) hes ltac:(rw trans_unfold_fix e; reflexivity))
     as [[fn' unfolded] same_relevance].
   apply template_partial_fix_spine_stop.
   assert (raw_selected : nth_error (map (fun a => trans a.(aa_arg)) args) narg = Some (trans annot.(aa_arg))).
   { now rw nth_error_map selected. }
   destruct (Forall2_nth_error_Some_r _ _ _ _ _ _ _ raw_selected hws) as (wn & wsel & hwn).
   destruct (relevance_of_sort annot.(aa_sdom)) eqn:sort_rel.
   + pose proof (bare := proj1 (IHcert child_ready _ argument (template_sorted_relevant sorted sort_rel) G hG wn hwn)).
     pose proof (shape := template_below_decompose_stuck _ _ hwn
       (template_supported_stuck _ (TemplateConversionHeadRanks.TemplateConversionTypeHeadShape.template_certified_neutral_type_head _ _ cert))).
     destruct (AstUtils.decompose_app wn) as [h fields] eqn:parts in shape. cbn [fst] in shape.
     assert (blocked : template_local_exec
       (TemplatePartial.p_application_step declarations universes G (Ast.tFix es idx) ws)
       (Some (Ast.mkApps (Ast.tFix es idx) (firstn narg ws ++ wn :: skipn (S narg) ws)))).
     { eapply template_generic_application_fix_stuck.
       - exact unfolded.
       - exact wsel.
       - rw same_relevance. exact relevance.
       - exact bare.
       - exact parts.
       - destruct h; first [contradiction|exact I]. }
     rw -(template_spine_selected_split _ _ _ wsel) in blocked. exact blocked.
   + eapply template_generic_application_fix_irrelevant; [exact unfolded|exact wsel|].
     rw same_relevance. exact relevance.
 - intros ready T typed hr. apply template_neutral_below_fix. intros G hG w rel.
   destruct (template_below_fix_spine _ _ _ _ rel) as (es & ws & -> & hes & hws).
   destruct (template_fix_below_unfold es _ idx narg (trans fn) hes ltac:(rw trans_unfold_fix e; reflexivity))
     as [[fn' unfolded] same_relevance].
   apply template_partial_fix_spine_stop.
   assert (raw_selected : nth_error (map (fun a => trans a.(aa_arg)) args) narg = Some (trans a.(aa_arg))).
   { now rw nth_error_map e0. }
   destruct (Forall2_nth_error_Some_r _ _ _ _ _ _ _ raw_selected hws) as (wn & wsel & hwn).
   eapply template_generic_application_fix_irrelevant; [exact unfolded|exact wsel|].
   rw same_relevance. exact (template_typed_fix_relevance wfΣ hInj hNorm typed e e0 t i).
 - intros ready T typed hr.
   below_child_ready ready cert.
   destruct (ComputationalSoundness.annotated_mkApps_argument typed (n := 5) (a := n6) (eq_refl : nth_error [n1; n2; n3; n4; n5; n6] 5 = Some n6))
     as [argument sorted].
   exact (template_neutral_below_quot_stuck Γ lift u decl _ [n1; n2; n3; n4; n5; n6] n6 5 _ d e eq_refl eq_refl typed e0
     (template_certified_suf _ cert) (fun G hG w rel => proj1 (IHcert child_ready _ argument
       (template_sorted_relevant sorted
         (PCUICErasureMismatch.quot_lift_argument_relevant wfΣ hNorm hInj d e typed)) G hG w rel))).
 - intros ready T typed hr.
   exact (template_neutral_below_quot_irrelevant Γ lift u decl _ [n1; n2; n3; n4; n5; n6] n6 5 _ _ d e eq_refl eq_refl typed t i).
 - intros ready T typed hr. exfalso.
   refine (PCUICErasureNormalDeterminism.quot_ind_relevant_absurd wfΣ hNorm hInj _ _ typed hr); eassumption.
 - intros ready T typed hr.
   exact (template_neutral_below_quot_irrelevant Γ ind u decl _ [n1; n2; n3; n4; n5] n5 4 _ _ d e eq_refl eq_refl typed t i).
Qed.

Lemma template_below_atomic_spine w head args :
 (match head with Ast.tInd _ _ | Ast.tConstruct _ _ _ | Ast.tCoFix _ _ => True | _ => False end) ->
 below w (Ast.mkApps head args) ->
 exists head' ws, w = Ast.mkApps head' ws /\
   (match head' with Ast.tInd _ _ | Ast.tConstruct _ _ _ | Ast.tCoFix _ _ => True | _ => False end).
Proof.
 intros atom rel. destruct args as [|a args].
 - exists w, []. split; [reflexivity|]. cbn in rel.
   destruct head; try contradiction; inversion rel; subst; exact I.
 - assert (eapp : Ast.mkApps head (a :: args) = Ast.tApp head (a :: args))
     by (destruct head; try contradiction; reflexivity).
   rw eapp in rel.
   destruct (template_cov_below_app_inv_r _ _ _ _ rel) as (wf & xs & -> & hf & spine).
   exists wf, xs. split.
   + destruct xs as [|x xs].
     * exfalso. destruct spine as [[_ all]|(ind & _ & fl)];
         [apply Forall2_length in all|apply template_cov_fields_length in fl]; discriminate.
     * destruct head; try contradiction; inversion hf; subst; reflexivity.
   + destruct head; try contradiction; inversion hf; subst; exact I.
Qed.

Theorem template_certified_whnf_below Γ t (normal : C.whnf Σ Γ t)
 (ready : template_endpoint_guards_below (S (hsize (Σ := Σ) _ normal))) T
 (typed : typing Σ Γ t T) (relevant : is_relevant typing Σ Γ T) G (hG : template_ctx_below G (trans_local Γ)) w :
 below w (trans t) -> template_local_call (request_whnf G w) (Some w).
Proof.
 pose proof (le_n (hsize (Σ := Σ) _ normal)) as bound. revert bound.
 generalize (hsize (Σ := Σ) _ normal) at 2. intros n bound.
 revert Γ t normal bound ready T typed relevant G hG w.
 induction n as [n later] using lt_wf_ind. intros Γ t normal bound ready T typed relevant G hG w rel.
 depelim normal.
 all: try solve [apply template_generic_whnf_leaf; exact (template_below_leaf _ _ rel I)].
 all: try solve [match goal with _ : context [trans (tPrim ?q)] |- _ => destruct q as [? []] end;
   apply template_generic_whnf_leaf; exact (template_below_leaf _ _ rel I)].
 all: try solve [rw ?trans_mkApps in rel; eapply template_below_atomic_spine in rel;
   [destruct rel as (h' & ws & -> & atom); apply template_generic_whnf_atomic_spine; exact atom|exact I]].
 - below_child_ready ready normal.
   exact (proj1 (template_certified_neutral_below _ normal child_ready T typed relevant G hG w rel)).
 - match type of rel with below _ (trans (tUp ?s ?s' ?A)) =>
     change (trans (tUp s s' A)) with (trans A) in rel end.
   below_child_ready ready normal.
   pose proof (code := PCUICErasureNormalDeterminism.up_code_typing typed).
   exact (proj1 (template_certified_neutral_below _ normal child_ready _ code
     (PCUICErasureNormalDeterminism.sort_relevant wfΣ code) G hG w rel)).
 - match type of rel with below _ (trans (tUpA ?T ?s' ?f)) =>
     change (trans (tUpA T s' f)) with (trans f) in rel end.
   destruct (ComputationalSoundness.inversion_tUpA_parts typed)
     as (na & sA & sB & A & B & s & sT & sU & -> & hf & hT & hc & _).
   refine (later (hsize (Σ := Σ) _ normal) _ Γ f normal (le_n _) _ _ hf
     (template_arity_relevant wfΣ hInj hNorm (tProd na sA sB A B) _ _ _ hc hT) G hG w rel).
   + change (S (hsize (Σ := Σ) _ normal) <= n) in bound. lia.
   + eapply template_endpoint_guards_below_weaken; [|exact ready].
     change (S (hsize (Σ := Σ) _ normal) <= S (S (hsize (Σ := Σ) _ normal))). lia.
 - match type of rel with below _ (trans (tUpI ?i ?u ?u' ?a ?b)) =>
     change (trans (tUpI i u u' a b)) with (trans b) in rel end.
   destruct (PCUICAlphaAdmissible.inversion_tUpI typed)
     as (md0 & id0 & cv & s0 & hd0 & hv0 & cu & cu' & hcv & hb & hargs & hT & hU).
   assert (rel' : is_relevant typing Σ Γ (tInd i u args)).
   { destruct (ind_relevance id0) eqn:er.
     - destruct (annotated_typing_boundary (wfΣ := wfΣ) hb) as [sb tb].
       exact (PCUICComputationalNormalSound.ComputationalSoundness.annotated_ind_is_relevant wfΣ hd0 er tb).
     - exfalso. exact (PCUICNormalComplete.term_relevance_unique wfΣ hNorm hInj typed hU relevant
         (PCUICComputationalNormalSound.ComputationalSoundness.annotated_ind_is_irrelevant wfΣ hd0 er hT)). }
   refine (later (hsize (Σ := Σ) _ normal) _ Γ _ normal (le_n _) _ _ hb rel' G hG w rel).
   + change (S (hsize (Σ := Σ) _ normal) <= n) in bound. lia.
   + eapply template_endpoint_guards_below_weaken; [|exact ready].
     change (S (hsize (Σ := Σ) _ normal) <= S (S (hsize (Σ := Σ) _ normal))). lia.
Qed.

Lemma template_partial_whnf_endpoint Γ t (normal : C.whnf Σ Γ t)
 (earlier : forall child, template_task_lt child
   (task_head Γ t {| head_task_end := t; head_task_red := C.dn_red_refl Σ Γ t;
     head_task_stop := normal |}) -> template_partial_head_call_progress child) :
 template_partial_head_call_progress
   (task_head Γ t {| head_task_end := t; head_task_red := C.dn_red_refl Σ Γ t;
     head_task_stop := normal |}).
Proof.
 intros G hG T w typed rel related. exists w. split; [|exact related].
 refine (template_certified_whnf_below Γ t normal _ T typed rel G hG w related).
 intros Δ A B n m r left right lower Γ' wA wB hc ha hb.
 pose (guard_task := ({| type_task_left := left; type_task_right := right |} :
   template_type_task (Σ := Σ) Δ A B r)).
 pose proof (g := earlier (task_types Δ A B r guard_task) ltac:(left; exact lower)).
 exact (g Γ' wA wB hc ha hb).
Qed.

Theorem template_partial_head_body Γ t (parent : template_head_task (Σ := Σ) Γ t)
  (earlier : forall child, template_task_lt child (task_head Γ t parent) -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ t parent).
Proof.
  destruct parent as [w red stop]. unfold C.whred in red. depelim red.
  - exact (template_partial_whnf_endpoint Γ t stop earlier).
  - pose proof (step_progress := template_partial_head_step _ red1).
    cbn [template_partial_step_statement] in step_progress.
    apply (step_progress None [] {| head_task_end := w;
      head_task_red := C.dn_red_step Σ Γ t u w red1 red2; head_task_stop := stop |} I); [|exact earlier].
    change (hsize (Σ := Σ) _ red1 < S (hsize (Σ := Σ) _ red1 + hsize (Σ := Σ) _ red2) + hsize (Σ := Σ) _ stop). lia.
Qed.

End Progress.
End TemplateConversionPartialHeadProgress.

Export TemplateConversionPartialOrder TemplateConversionPartialGraph TemplateConversionPartialInference TemplateConversionPartialReduction TemplateConversionPartialPrefixes TemplateConversionPartialSimulation TemplateConversionPartialReader TemplateConversionPartialReaderProgress TemplateConversionPartialCongruence TemplateConversionPartialTypes TemplateConversionPartialSingleton TemplateConversionPartialEndpoint TemplateConversionPartialIota TemplateConversionPartialHeadProgress.
