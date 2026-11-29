(* Distributed under the terms of the MIT license. *)
(** Raw syntax regressions; these fixtures assert no typing preservation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require NatLit.
From MetaRocq.Common Require Import BasicAst Universes Environment Primitive.
From MetaRocq.Recursion.Translation Require Import PElimToPCUIC.

Definition test_ind : inductive := mkInd (MPfile ["TranslationTests"], "I") 0.
Definition test_name : aname := mkBindAnn (nNamed "x") Relevant.

(** A successful callback supplies target syntax directly. *)
Definition expand_test_eliminator (Σ : PCUICAst.PCUICEnvironment.global_env_ext)
    (ind : inductive) (u : Instance.t) (s : sort) : option PCUICAst.term :=
  Some (PCUICAst.tSort s).

(** Failure remains distinguishable from a successful arbitrary expansion. *)
Definition fail_test_eliminator (Σ : PCUICAst.PCUICEnvironment.global_env_ext)
    (ind : inductive) (u : Instance.t) (s : sort) : option PCUICAst.term := None.

Definition empty_target : PCUICAst.PCUICEnvironment.global_env_ext :=
  PCUICAst.PCUICEnvironment.empty_ext PCUICAst.PCUICEnvironment.empty_global_env.

Check (eq_refl :
  translate_term expand_test_eliminator empty_target
    (PElimAst.tElim test_ind [] Sort.type0) = Some (PCUICAst.tSort Sort.type0)).
Check (eq_refl :
  translate_term fail_test_eliminator empty_target
    (PElimAst.tElim test_ind [] Sort.type0) = None).

(** Ordinary nodes retain all caches; failure inside a cache propagates. *)
Definition annotated_application : PElimAst.term :=
  PElimAst.tApp test_name Sort.type0 Sort.type0
    (PElimAst.tSort Sort.type0) (PElimAst.tRel 0)
    (PElimAst.tConst (MPfile ["TranslationTests"], "f") []) (PElimAst.tRel 1).
Check (eq_refl :
  translate_term expand_test_eliminator empty_target annotated_application =
  Some (PCUICAst.tApp test_name Sort.type0 Sort.type0
    (PCUICAst.tSort Sort.type0) (PCUICAst.tRel 0)
    (PCUICAst.tConst (MPfile ["TranslationTests"], "f") []) (PCUICAst.tRel 1))).
Check (eq_refl :
  translate_term fail_test_eliminator empty_target
    (PElimAst.tLambda test_name Sort.type0 Sort.type0
      (PElimAst.tSort Sort.type0) (PElimAst.tElim test_ind [] Sort.type0)
      (PElimAst.tRel 0)) = None).

(** Local definitions preserve the binder, sort and optional value. *)
Definition local_definition : PElimAst.PElimEnvironment.context :=
  [PElimAst.PElimEnvironment.vdef test_name Sort.type0 (PElimAst.tRel 1)
    (PElimAst.tSort Sort.type0)].
Check (eq_refl :
  translate_context expand_test_eliminator empty_target local_definition =
  Some [PCUICAst.PCUICEnvironment.vdef test_name Sort.type0 (PCUICAst.tRel 1)
    (PCUICAst.tSort Sort.type0)]).

Check (eq_refl :
  translate_environment expand_test_eliminator
    (PElimAst.PElimEnvironment.empty_ext PElimAst.PElimEnvironment.empty_global_env) = Some empty_target).

Definition previous_name : kername := (MPfile ["TranslationTests"], "previous").
Definition later_name : kername := (MPfile ["TranslationTests"], "later").
Definition source_constant (ty : PElimAst.term) : PElimAst.PElimEnvironment.constant_body :=
  {| PElimAst.PElimEnvironment.cst_type := ty;
     PElimAst.PElimEnvironment.cst_body := None;
     PElimAst.PElimEnvironment.cst_universes := Monomorphic_ctx;
     PElimAst.PElimEnvironment.cst_relevance := Relevant;
     PElimAst.PElimEnvironment.cst_quot := None;
     PElimAst.PElimEnvironment.cst_height := 3;
     PElimAst.PElimEnvironment.cst_abbrev := true |}.
Definition target_constant (ty : PCUICAst.term) : PCUICAst.PCUICEnvironment.constant_body :=
  {| PCUICAst.PCUICEnvironment.cst_type := ty;
     PCUICAst.PCUICEnvironment.cst_body := None;
     PCUICAst.PCUICEnvironment.cst_universes := Monomorphic_ctx;
     PCUICAst.PCUICEnvironment.cst_relevance := Relevant;
     PCUICAst.PCUICEnvironment.cst_quot := None;
     PCUICAst.PCUICEnvironment.cst_height := 3;
     PCUICAst.PCUICEnvironment.cst_abbrev := true |}.

(** The later declaration expands only if its earlier dependency is present. *)
Definition expand_after_previous (Σ : PCUICAst.PCUICEnvironment.global_env_ext)
    (ind : inductive) (u : Instance.t) (s : sort) : option PCUICAst.term :=
  match PCUICAst.PCUICEnvironment.lookup_env Σ.1 previous_name with
  | Some (PCUICAst.PCUICEnvironment.ConstantDecl _) => Some (PCUICAst.tSort s)
  | _ => None
  end.
Definition ordered_source : PElimAst.PElimEnvironment.global_env_ext :=
  PElimAst.PElimEnvironment.empty_ext
    (PElimAst.PElimEnvironment.add_global_decl
      (PElimAst.PElimEnvironment.add_global_decl PElimAst.PElimEnvironment.empty_global_env
        (previous_name, PElimAst.PElimEnvironment.ConstantDecl (source_constant (PElimAst.tSort Sort.type0))))
      (later_name, PElimAst.PElimEnvironment.ConstantDecl (source_constant (PElimAst.tElim test_ind [] Sort.type0)))).
Definition ordered_target : PCUICAst.PCUICEnvironment.global_env_ext :=
  PCUICAst.PCUICEnvironment.empty_ext
    (PCUICAst.PCUICEnvironment.add_global_decl
      (PCUICAst.PCUICEnvironment.add_global_decl PCUICAst.PCUICEnvironment.empty_global_env
        (previous_name, PCUICAst.PCUICEnvironment.ConstantDecl (target_constant (PCUICAst.tSort Sort.type0))))
      (later_name, PCUICAst.PCUICEnvironment.ConstantDecl (target_constant (PCUICAst.tSort Sort.type0)))).
Check (eq_refl :
  translate_environment expand_after_previous ordered_source = Some ordered_target).
Check (eq_refl :
  translate_term expand_after_previous empty_target (PElimAst.tElim test_ind [] Sort.type0) = None).

(** A completed empty inductive is distinct from an unfinished arity view. *)
Definition empty_source_component : PElimAst.PElimEnvironment.one_inductive_body :=
  {| PElimAst.PElimEnvironment.ind_name := "Empty";
     PElimAst.PElimEnvironment.ind_indices := [];
     PElimAst.PElimEnvironment.ind_sort := Sort.type0;
     PElimAst.PElimEnvironment.ind_type := PElimAst.tSort Sort.type0;
     PElimAst.PElimEnvironment.ind_type_sort := Sort.super Sort.type0;
     PElimAst.PElimEnvironment.ind_kelim := Some IntoAny;
     PElimAst.PElimEnvironment.ind_ctors := [];
     PElimAst.PElimEnvironment.ind_projs := [];
     PElimAst.PElimEnvironment.ind_relevance := Relevant |}.
Definition empty_target_component : PCUICAst.PCUICEnvironment.one_inductive_body :=
  {| PCUICAst.PCUICEnvironment.ind_name := "Empty";
     PCUICAst.PCUICEnvironment.ind_indices := [];
     PCUICAst.PCUICEnvironment.ind_sort := Sort.type0;
     PCUICAst.PCUICEnvironment.ind_type := PCUICAst.tSort Sort.type0;
     PCUICAst.PCUICEnvironment.ind_type_sort := Sort.super Sort.type0;
     PCUICAst.PCUICEnvironment.ind_kelim := Some IntoAny;
     PCUICAst.PCUICEnvironment.ind_ctors := [];
     PCUICAst.PCUICEnvironment.ind_projs := [];
     PCUICAst.PCUICEnvironment.ind_relevance := Relevant |}.
Definition empty_source_block : PElimAst.PElimEnvironment.mutual_inductive_body :=
  {| PElimAst.PElimEnvironment.ind_finite := Finite; PElimAst.PElimEnvironment.ind_npars := 0;
     PElimAst.PElimEnvironment.ind_npars_rec := 0; PElimAst.PElimEnvironment.ind_params := [];
     PElimAst.PElimEnvironment.ind_bodies := [empty_source_component];
     PElimAst.PElimEnvironment.ind_universes := Monomorphic_ctx;
     PElimAst.PElimEnvironment.ind_variance := None |}.
Definition empty_target_block : PCUICAst.PCUICEnvironment.mutual_inductive_body :=
  {| PCUICAst.PCUICEnvironment.ind_finite := Finite; PCUICAst.PCUICEnvironment.ind_npars := 0;
     PCUICAst.PCUICEnvironment.ind_npars_rec := 0; PCUICAst.PCUICEnvironment.ind_params := [];
     PCUICAst.PCUICEnvironment.ind_bodies := [empty_target_component];
     PCUICAst.PCUICEnvironment.ind_universes := Monomorphic_ctx;
     PCUICAst.PCUICEnvironment.ind_variance := None |}.
Check (eq_refl :
  translate_environment expand_test_eliminator
    (PElimAst.PElimEnvironment.empty_ext
      (PElimAst.PElimEnvironment.add_global_decl PElimAst.PElimEnvironment.empty_global_env
        (test_ind.(inductive_mind), PElimAst.PElimEnvironment.InductiveDecl empty_source_block))) =
  Some (PCUICAst.PCUICEnvironment.empty_ext
      (PCUICAst.PCUICEnvironment.add_global_decl PCUICAst.PCUICEnvironment.empty_global_env
        (test_ind.(inductive_mind), PCUICAst.PCUICEnvironment.InductiveDecl empty_target_block)))).

Example translate_lifts_and_literal :
  translate_term expand_test_eliminator empty_target
    (PElimAst.tUpA (PElimAst.tUp Sort.type0 Sort.type1 (PElimAst.tRel 0))
      Sort.type1 (PElimAst.tNat test_ind (NatLit.NatLit 5%N))) =
  Some (PCUICAst.tUpA (PCUICAst.tUp Sort.type0 Sort.type1 (PCUICAst.tRel 0))
    Sort.type1 (PCUICAst.tNat test_ind (NatLit.NatLit 5%N))).
Proof. reflexivity. Qed.

Example translate_lift_annotation_failure :
  translate_term fail_test_eliminator empty_target
    (PElimAst.tUpA (PElimAst.tElim test_ind [] Sort.type0)
      Sort.type1 (PElimAst.tRel 0)) = None.
Proof. reflexivity. Qed.

Example translate_staged_block :
  translate_mutual_inductive_body expand_test_eliminator empty_target test_ind.(inductive_mind)
    (PElimAst.PElimEnvironment.arities_decl empty_source_block) =
  Some (PCUICAst.PCUICEnvironment.arities_decl empty_target_block).
Proof. reflexivity. Qed.
