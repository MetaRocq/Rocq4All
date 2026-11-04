(* Distributed under the terms of the MIT license. *)
(** Forward translation of declarative container openings, including parameter
    lets, instantiated index domains and definitions, source order, and the
    worker-selected fresh marker. The normal-source execution theorem retains
    inspection accessibility and recursive-field completeness as hypotheses. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateDirectPositivity TemplateNestedPositivityFresh.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICClosed PCUICGuardSpecification PCUICNestedPositivity.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations TemplateConversionEnvironmentModel TemplateNestedPositivity TemplateNestedPositivityAbstraction TemplateNestedPositivityTotal TemplateNestedPositivityRawSoundness TemplateNestedPositivityProperties TemplateNestedPositivityOrdinaryCompleteness TemplateNestedPositivityInstantiation TemplateNestedPositivityOpeningReflection TemplateNestedPositivityAbstractionSimulation TemplateNestedPositivityDeclared PartialFixpointGraph PCUICNestedPositivitySourceTyping TemplateNestedPositivityAbstractionReflection.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityCaptureBridge.
Import TemplateConversionTranslation TemplateConversionEnvironment TemplateConversionBlock.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Lemma nested_prefix_app_absent kn xs ys
 (absent:forallb(template_no_ind_occ kn) ys) :
 nested_template_prefix kn(xs++ys)=nested_template_prefix kn xs.
Proof.
 assert(zero:nested_template_prefix kn ys=0).
 { pose proof(nested_template_prefix_minimal kn ys 0 absent). lia. }
 induction xs as [|x xs ih]; [exact zero|].
 change ((match nested_template_prefix kn(xs++ys) with 0=>if template_no_ind_occ kn x then 0 else 1 | S n=>S(S n) end) = (match nested_template_prefix kn xs with 0=>if template_no_ind_occ kn x then 0 else 1 | S n=>S(S n) end)). now rw ih.
Qed.

Lemma nested_prefix_suffix_complete kn depth args npars chosen
 (within:chosen<=npars)
 (closed:forallb(Ast.closedn depth) args)
 (absent:forallb(nested_template_absent kn depth)(skipn chosen args)) :
 forallb(nested_template_absent kn depth)
  (skipn(nested_template_prefix kn(firstn npars args)) args).
Proof.
 assert(tail:forallb(template_no_ind_occ kn)(skipn npars args)).
 { pose proof(nested_template_prefix_suffix_monotone kn depth args chosen npars within absent) as later.
   apply All_forallb. eapply All_impl; [exact(forallb_All _ _ later)|].
   intros arg free. unfold nested_template_absent in free. now apply andb_and in free as [_ free]. }
 assert(prefix:nested_template_prefix kn args=nested_template_prefix kn(firstn npars args)).
 { pose proof(nested_prefix_app_absent kn (firstn npars args) (skipn npars args) tail) as equal. now rw firstn_skipn in equal. }
 pose proof(nested_template_prefix_suffix kn args) as free. rw prefix in free.
 pose proof(forallb_skipn (Ast.closedn depth) (nested_template_prefix kn(firstn npars args)) args closed) as scoped.
 apply All_forallb. eapply All_impl; [exact(All_mix(forallb_All _ _ scoped)(forallb_All _ _ free))|].
 intros arg [scope absent_arg]. unfold nested_template_absent. now apply andb_and.
Qed.

Section Metadata.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).

Lemma nested_opening_metadata_trans kn Γ ind u args container body nrec
 (declared:declared_inductive Σ ind container body)
 (single:container.(ind_bodies)=[body])
 (indices:nested_indices_nonrecursive kn u container.(ind_params)(firstn container.(ind_npars) args) body)
 (index:ind.(inductive_ind)=0)(foreign:ind.(inductive_mind)<>kn)
 (parameters:container.(ind_npars)=context_assumptions container.(ind_params))
 (bounded:nrec<=container.(ind_npars))
 (recorded:nrec<=container.(ind_npars_rec))
 (arity:#|args|=ind_realargs body)
 (absent:All(fun occurrence_term => Box(no_block_occ kn Γ occurrence_term))(skipn nrec args))
 (closed:closedn #|Γ| (tInd ind u args)) :
 ∑ rawmd rawbody,
 (trans_minductive_body ind.(inductive_mind) container=Some rawmd) *
 (trans_one_ind_body ind.(inductive_mind) #|container.(ind_bodies)| #|container.(ind_params)|
   (abstract_ind_instance container) body=Some rawbody) *
 (template_inductive declarations ind=Some(rawmd,rawbody)) *
 nested_raw_open_valid kn #|Γ| ind u (map trans args) rawmd rawbody *
 In nrec(seq(nested_template_prefix kn(firstn rawmd.(Ast.Env.ind_npars)(map trans args)))
   (S (nested_template_uniform_bound rawmd)-nested_template_prefix kn(firstn rawmd.(Ast.Env.ind_npars)(map trans args)))) *
 (map(nested_template_source ind rawmd) rawbody.(Ast.Env.ind_ctors)=
   map(fun cd=>trans(nested_constructor_source ind.(inductive_mind) container body cd)) body.(ind_ctors)).
Proof.
 destruct(template_declared_inductive wfΣ translated declared) as [rawmd [rawbody [[block metadata] lookup]]].
 destruct(nested_translated_block_data _ _ _ block) as [params [instance npars]].
 assert(raw_single:#|rawmd.(Ast.Env.ind_bodies)|=1).
 { rw (template_translated_block_length _ _ _ block) single. reflexivity. }
 assert(raw_closed:forallb(Ast.closedn #|Γ|)(map trans args)).
 { apply All_forallb, All_map. eapply All_impl; [exact(forallb_All _ _ closed)|].
   intros arg scoped. now apply nested_trans_closed. }
 assert(raw_absent:forallb(nested_template_absent kn #|Γ|)(skipn nrec(map trans args))).
 { rw skipn_map. now apply nested_free_arguments. }
 assert(raw_valid:nested_raw_open_valid kn #|Γ| ind u (map trans args) rawmd rawbody).
 { unfold nested_raw_open_valid. cbn zeta. rw npars params.
   rw (template_translated_indices _ _ _ _ _ _ metadata) !trans_context_assumptions.
   rw firstn_map -(nested_indices_nonrecursive_trans kn u container.(ind_params)(firstn container.(ind_npars) args) body).
   rw indices index length_map arity (nested_declared_inductive_arity (wfΣ:=wfΣ) _ _ _ _ declared) -parameters.
   assert(apart:negb(eqb ind.(inductive_mind) kn)=true) by now apply ReflectEq.neqb.
   rw apart Nat.eqb_refl Nat.add_comm Nat.eqb_refl.
   rw -firstn_map.
   rw (nested_prefix_suffix_complete kn #|Γ| (map trans args) container.(ind_npars) nrec bounded raw_closed raw_absent).
   pose proof(nested_trans_closed (tInd ind u args) #|Γ| closed) as root_closed. cbn[trans] in root_closed. rw root_closed.
   destruct rawmd.(Ast.Env.ind_bodies) as [|a [|b rest]]; cbn in raw_single |- *; try lia; now rw Nat.eqb_refl. }
 assert(candidate:In nrec(seq(nested_template_prefix kn(firstn rawmd.(Ast.Env.ind_npars)(map trans args)))
   (S (nested_template_uniform_bound rawmd)-nested_template_prefix kn(firstn rawmd.(Ast.Env.ind_npars)(map trans args))))).
 { assert(recorded_raw:rawmd.(Ast.Env.ind_npars_rec)=container.(ind_npars_rec)).
   { unfold trans_minductive_body in block.
     destruct(map_option_out _)eqn:bs;cbn in block;inversion block;reflexivity. }
   assert(larger:In nrec(seq(nested_template_prefix kn(firstn rawmd.(Ast.Env.ind_npars)(map trans args)))
     (S rawmd.(Ast.Env.ind_npars)-nested_template_prefix kn(firstn rawmd.(Ast.Env.ind_npars)(map trans args))))).
   { rw npars. apply nested_template_prefix_cover;[exact bounded|].
     apply All_forallb. eapply All_impl;[exact(forallb_All _ _ raw_absent)|].
     intros arg free. unfold nested_template_absent in free. now apply andb_and in free as[_ free]. }
   apply in_seq in larger. rw npars in larger. apply in_seq. unfold nested_template_uniform_bound. rw npars recorded_raw.
   destruct(Nat.le_ge_cases container.(ind_npars) container.(ind_npars_rec))as[le|le];
   [rw (Nat.min_l _ _ le)|rw (Nat.min_r _ _ le)];lia. }

 assert(sources:map(nested_template_source ind rawmd) rawbody.(Ast.Env.ind_ctors)=
   map(fun cd=>trans(nested_constructor_source ind.(inductive_mind) container body cd)) body.(ind_ctors)).
 { rw(template_translated_inductive_constructors _ _ _ _ _ _ metadata) map_map single.
   destruct ind as [name idx]. cbn in index. subst idx. apply map_ext. intro cd.
   exact(nested_constructor_source_trans _ _ body _ _ block). }
 exists rawmd,rawbody. repeat split; assumption.
Qed.
End Metadata.

Section Execution.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)
 (hInj:forall universes, ∥ Property1(Σ.1,universes) ∥)
 (hHeads:forall universes, ∥ DeclarativeNeutralInjectivity(Σ.1,universes) ∥)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations)
 (kn:kername)(md:mutual_inductive_body).

Lemma nested_selected_constructor_sources_fresh selected heads args name container body rawmd rawbody
 (sources:map(nested_template_source (mkInd name 0) rawmd) rawbody.(Ast.Env.ind_ctors)=
   map(fun cd=>trans(nested_constructor_source name container body cd)) body.(ind_ctors))
 (fresh:nested_template_freshb declarations kn selected heads(map trans args)
   (map(nested_template_source (mkInd name 0) rawmd) rawbody.(Ast.Env.ind_ctors))) :
 All(fun cd=>no_ind_occ selected(nested_constructor_source name container body cd)) body.(ind_ctors).
Proof.
 unfold nested_template_freshb in fresh. apply andb_and in fresh as [_ fresh].
 rw sources forallb_map in fresh. apply forallb_All in fresh.
 eapply All_impl; [exact fresh|]. intros cd absent. now rw no_ind_occ_trans in absent.
Qed.

End Execution.
