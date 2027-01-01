(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCases PCUICInstDef
  PCUICLiftSubst PCUICPrimitiveFree PCUICEraseAnnotations.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateAnnotationSearch TemplateBidirectional
  TemplateConversionSimulations TemplateDirectCheckEliminations TemplateDirectConversionModel
  TemplateDirectCheckApplication TemplateDirectCheckTrace TemplateDirectCheckApplicationTrace.

Local Open Scope type_scope.
Arguments existT {A P}.

Section Derivation.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
  {declarations : Ast.Env.global_declarations}
  {signature_backend : direct_signature_backend declarations}
  (valid_instance : universes_decl -> Instance.t -> bool).

Local Abbreviation view := (direct_cast_view declarations valid_instance).

(** Reconstruction records the source of each annotation. A checker uses
    its own execution evidence to construct this derivation. *)
(** The cached product or inductive application comes from the inferred
    type, either directly or after head reduction. Erasure also strips
    any universe lifts around the exposed head. *)
Definition head_exposure Γ F P :=
  ∑ H, TypingCertificates.whred Σ Γ F H *
       (TemplateConversionSimulations.TemplateConversionReduction.source_surface_core H = P).

Lemma product_exposure_refl Γ na sa sb A B :
  head_exposure Γ (tProd na sa sb A B) (tProd na sa sb A B).
Proof. exists (tProd na sa sb A B). split; [constructor|reflexivity]. Qed.

Inductive annotation_derivation : elaboration_judgment -> Type :=
| global Γ src t T :
    trans t = view src ->
    Σ ⨾ Γ ⊢ t : T ->
    (direct_global_eta_trace (Σ := Σ) src t T +
      direct_global_application_trace (Σ := Σ) (fun _ _ _ => unit) src [] t T) ->
    annotation_derivation (ej_infer Γ src t T)
| leaf Γ src t T :
    direct_leaf_origin (Σ := Σ) src t T ->
    annotation_derivation (ej_infer Γ src t T)
| relative Γ n d :
    nth_error Γ n = Some d ->
    annotation_derivation (ej_infer Γ (Ast.tRel n) (tRel n) (lift0 (S n) d.(decl_type)))
| universe Γ s :
    annotation_derivation (ej_infer Γ (Ast.tSort s) (tSort s) (tSort (Sort.super s)))
| projection Γ p raw c F u pars s T :
    annotation_derivation (ej_infer Γ raw c F) ->
    head_exposure Γ F (tInd p.(proj_ind) u pars) ->
    Σ ⨾ Γ ⊢ tProj p u pars s c : T ->
    TemplateAnnotationSearch.principal_type Σ Γ (tProj p u pars s c) = Some T ->
    annotation_derivation (ej_infer Γ (Ast.tProj p raw) (tProj p u pars s c) T)
| array Γ u raw_values raw_default raw_type xs d A T :
    annotation_derivation (ej_check Γ raw_type A (tSort (sType u))) ->
    annotation_derivation (ej_check Γ raw_default d A) ->
    All2 (fun r x => annotation_derivation (ej_check Γ r x A)) raw_values xs ->
    Σ ⨾ Γ ⊢ array_node u A d xs : T ->
    TemplateAnnotationSearch.principal_type Σ Γ (array_node u A d xs) = Some T ->
    annotation_derivation (ej_infer Γ (Ast.tArray u raw_values raw_default raw_type)
      (array_node u A d xs) T)
| string Γ n p raw x T :
    annotation_derivation (ej_infer Γ
      (Ast.tCast raw Cast (Ast.tInd n.(sn_string) [])) x T) ->
    view (Ast.tInd n.(sn_string) []) = Ast.tInd n.(sn_string) [] ->
    Σ ⨾ Γ ⊢ tStr n p x : PCUICEraseAnnotations.string_type n ->
    annotation_derivation (ej_infer Γ (Ast.tStr n p raw)
      (tStr n p x) (PCUICEraseAnnotations.string_type n))
| product Γ na X Y A B sa sb :
    annotation_derivation (ej_sort Γ X A sa) ->
    annotation_derivation (ej_sort (Γ ,, vass na sa A) Y B sb) ->
    annotation_derivation (ej_infer Γ (Ast.tProd na X Y)
      (tProd na sa sb A B) (tSort (Sort.sort_of_product sa sb)))
| abstraction Γ na X y A b B sa sb :
    annotation_derivation (ej_sort Γ X A sa) ->
    annotation_derivation (ej_infer (Γ ,, vass na sa A) y b B) ->
    annotation_derivation (ej_infer Γ (Ast.tLambda na X y)
      (tLambda na sa sb A B b) (tProd na sa sb A B))
| binding Γ na x X y a A b B sa :
    annotation_derivation (ej_sort Γ X A sa) ->
    annotation_derivation (ej_check Γ x a A) ->
    annotation_derivation (ej_infer (Γ ,, vdef na sa a A) y b B) ->
    annotation_derivation (ej_infer Γ (Ast.tLetIn na x X y)
      (tLetIn na sa a A b B) (subst0 [a] B))
| cast Γ x k X a A s :
    annotation_derivation (ej_sort Γ X A s) ->
    trans A = view X ->
    annotation_derivation (ej_check Γ x a A) ->
    annotation_derivation (ej_infer Γ (Ast.tCast x k X) a A)
| application Γ x y f a F na sa sb A B :
    annotation_derivation (ej_infer Γ x f F) ->
    annotation_derivation (ej_check Γ y a A) ->
    head_exposure Γ F (tProd na sa sb A B) ->
    annotation_derivation (ej_infer Γ (Ast.mkApps x [y])
      (tApp na sa sb A B f a) (subst0 [a] B))
| saturated Γ x ys t T :
    direct_saturated declarations x #|ys| = true ->
    direct_global_application_trace (Σ := Σ)
      (fun r a A => annotation_derivation (ej_check Γ r a A)) x ys t T ->
    annotation_derivation (ej_infer Γ (Ast.tApp x ys) t T)
| branches_nil Γ ci p ps md id ptm n :
    annotation_derivation (ej_branches Γ ci p ps md id ptm n [] [] [])
| branches_cons Γ ci p ps md id ptm n cd cds rb raw br brs :
    Ast.bcontext rb = forget_types br.(bcontext) ->
    let cbty := case_branch_type ci.(ci_ind) md id p br ptm n cd in
    annotation_derivation (ej_check (Γ ,,, cbty.1) (Ast.bbody rb) br.(bbody) cbty.2) ->
    annotation_derivation (ej_branches Γ ci p ps md id ptm (S n) cds raw brs) ->
    annotation_derivation (ej_branches Γ ci p ps md id ptm n (cd :: cds) (rb :: raw) (br :: brs))
| elimination Γ ci rawp rawc rawbrs p c brs md id :
    declared_inductive Σ ci.(ci_ind) md id ->
    rawp.(Ast.pcontext) = forget_types p.(pcontext) ->
    let Δ := case_predicate_context ci.(ci_ind) md id p in
    annotation_derivation (ej_sort (Γ ,,, Δ) rawp.(Ast.preturn) p.(preturn) p.(psort)) ->
    annotation_derivation (ej_check Γ rawc c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))) ->
    annotation_derivation (ej_branches Γ ci p p.(psort) md id (case_motive Δ p)
      0 id.(ind_ctors) rawbrs brs) ->
    direct_argument_trace (fun r a A => annotation_derivation (ej_check Γ r a A))
      (rawp.(Ast.pparams) ++ option_default (fun xs => xs) rawp.(Ast.pinvert) [])
      (p.(pparams) ++ p.(pindices)) (List.rev (ind_telescope md id p.(puinst))) ->
    annotation_derivation (ej_infer Γ (Ast.tCase ci rawp rawc rawbrs) (tCase ci p c brs)
      (case_type Δ p p.(pindices) c))
| sorting Γ x t T s :
    annotation_derivation (ej_infer Γ x t T) ->
    Σ ⨾ Γ ⊢ t : tSort s ->
    annotation_derivation (ej_sort Γ x t s)
| checking Γ x t T t' A :
    annotation_derivation (ej_infer Γ x t T) ->
    ((t' = t) + (∑ P b, t' = up_at P b t)) ->
    Σ ⨾ Γ ⊢ t' : A ->
    annotation_derivation (ej_check Γ x t' A)
| block_nil Γ Ξ : annotation_derivation (ej_mfix Γ Ξ [] [])
| block_cons Γ Ξ r rs d ds :
    TemplateBasicAst.dname r = d.(dname) ->
    TemplateBasicAst.rarg r = d.(rarg) ->
    annotation_derivation (ej_sort Γ (TemplateBasicAst.dtype r) d.(dtype) d.(dsort)) ->
    annotation_derivation (ej_check (Γ ,,, Ξ) (TemplateBasicAst.dbody r) d.(dbody)
      (lift0 #|Ξ| d.(dtype))) ->
    annotation_derivation (ej_mfix Γ Ξ rs ds) ->
    annotation_derivation (ej_mfix Γ Ξ (r :: rs) (d :: ds))
| recursive Γ (co : bool) rs ds n d :
    annotation_derivation (ej_mfix Γ (fix_context ds) rs ds) ->
    nth_error ds n = Some d ->
    Σ ⨾ Γ ⊢ (if co then tCoFix ds n else tFix ds n) : d.(dtype) ->
    annotation_derivation (ej_infer Γ (if co then Ast.tCoFix rs n else Ast.tFix rs n)
      (if co then tCoFix ds n else tFix ds n) d.(dtype)).

End Derivation.
