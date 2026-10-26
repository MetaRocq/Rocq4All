(* Distributed under the terms of the MIT license. *)
(** Check uniform-prefix order, capture avoidance through two binders, retained
    lambda caches, and restoration justified by a nontrivial zeta uniformity
    witness. The final conversion test uses the theorem's actual typing inputs. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICPositivityReduction.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivityMarkerRestoration PCUICNestedPositivityRestorationSubstitution.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Definition restoration_marker:=mkInd (MPfile [],"restoration_marker"%bs)0.
Definition restoration_owner:=mkInd (MPfile [],"restoration_owner"%bs)0.
Definition restoration_name:aname:= {|binder_name:=nAnon;binder_relevance:=Relevant|}.
Definition restoration_cached:=tInd restoration_marker [] [tRel 0].
Example restoration_parameter_order:
 nested_restore_marker restoration_marker restoration_owner [tRel 2;tRel 1]
   (tInd restoration_marker [] [tRel 0])=tInd restoration_owner [] [tRel 2;tRel 1;tRel 0].
Proof. reflexivity. Qed.
Example restoration_avoids_capture:
 nested_restore_marker restoration_marker restoration_owner [tRel 0]
  (tProd restoration_name Sort.type0 Sort.type0 (tSort Sort.type0)
    (tLambda restoration_name Sort.type0 Sort.type0 (tSort Sort.type0) restoration_cached
      (tInd restoration_marker [] [tRel 0])))=
 tProd restoration_name Sort.type0 Sort.type0 (tSort Sort.type0)
  (tLambda restoration_name Sort.type0 Sort.type0 (tSort Sort.type0) restoration_cached
    (tInd restoration_owner [] [tRel 2;tRel 0])).
Proof. reflexivity. Qed.
Definition restoration_uniform_argument:=tLetIn restoration_name Sort.type1
 (tSort Sort.type0)(tSort Sort.type1)(tRel 1)(tSort Sort.type0).
Lemma restoration_nontrivial_uniform {cf:checker_flags}(Σ:global_env_ext)Γ:
 abstract_nested_constructor Σ restoration_owner restoration_marker [] 1 [tRel 0] Γ
   (tInd restoration_owner [] [restoration_uniform_argument])(tInd restoration_marker [] []).
Proof.
 eapply anc_recursive with(args:=[restoration_uniform_argument]);[|constructor;[reflexivity|constructor]].
 constructor;[|constructor]. eapply pos_red_step;[apply pos_zeta|]. cbn. apply pos_red_refl.
Qed.
Lemma restoration_nontrivial_uniform_conversion {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(hInj:Property1 Σ)Γ T
 (fresh:lookup_env Σ restoration_marker.(inductive_mind)=None)
 (typed:typing Σ Γ(tInd restoration_owner [] [restoration_uniform_argument])T):
 cumulSpec0 typing Σ Γ Conv(tInd restoration_owner [] [restoration_uniform_argument])
   (tInd restoration_owner [] [tRel 0])T.
Proof.
 change(cumulSpec0 typing Σ Γ Conv(tInd restoration_owner [] [restoration_uniform_argument])
  (nested_restore_marker restoration_marker restoration_owner [tRel 0](tInd restoration_marker [] []))T).
 eapply nested_fresh_abstraction_restoration;
   [exact wfΣ|exact hInj|exact fresh|apply restoration_nontrivial_uniform|exact typed].
Qed.

Definition restoration_parameters_with_let : context :=
 [vass restoration_name Sort.type1 (tSort Sort.type0);
  vdef restoration_name Sort.type1 (tRel 0) (tSort Sort.type0);
  vass restoration_name Sort.type1 (tSort Sort.type0)].
Example restoration_parameter_let_prefix:
 map(nested_constructor_instance [] [tRel 0;tRel 1])
   (firstn 1(to_extended_list(smash_context [] restoration_parameters_with_let)))=[tRel 0].
Proof. reflexivity. Qed.
Example restoration_actual_parameter_under_binder:
 nested_restore_marker restoration_marker restoration_owner [tRel 0]
  (nested_constructor_instance [] [tRel 0;tRel 1]
    (tProd restoration_name Sort.type0 Sort.type0 (tSort Sort.type0)
      (tInd restoration_marker [] [tRel 0])))=
 tProd restoration_name Sort.type0 Sort.type0 (tSort Sort.type0)
   (tInd restoration_owner [] [tRel 1;tRel 0]).
Proof. apply eqb_eq. vm_compute. reflexivity. Qed.
