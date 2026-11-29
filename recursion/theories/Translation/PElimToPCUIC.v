(* Distributed under the terms of the MIT license. *)
(** Expand primitive PElim eliminators in an already translated PCUIC environment.
    These are partial syntax operations, independent of typing and guards. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Primitive Environment EnvironmentTranslation.
From MetaRocq.PCUIC Require Import PCUICPrimitive.
From MetaRocq.PCUIC Require PCUICAst.
From MetaRocq.PElim Require PElimAst.
From MetaRocq.Utils Require Import monad_utils.
Import MRMonadNotation.
Local Open Scope monad_scope.

Module DeclarationTranslation := EnvironmentTranslation
  PElimAst.PElimTerm PElimAst.PElimEnvironment
  PCUICAst.PCUICTerm PCUICAst.PCUICEnvironment.

Section Translation.
Context (translate_eliminator : PCUICAst.PCUICEnvironment.global_env_ext ->
  inductive -> Instance.t -> sort -> option PCUICAst.term).

(** Preserve all ordinary syntax and its caches. Only [tElim] invokes the
    callback; its result already belongs to PCUIC and is returned unchanged. *)
Fixpoint translate_term (Σ : PCUICAst.PCUICEnvironment.global_env_ext)
    (t : PElimAst.term) : option PCUICAst.term :=
  match t with
  | PElimAst.tRel n => Some (PCUICAst.tRel n)
  | PElimAst.tVar name => Some (PCUICAst.tVar name)
  | PElimAst.tEvar n args =>
      mlet args <- map_option_out (map (translate_term Σ) args) ;;
      Some (PCUICAst.tEvar n args)
  | PElimAst.tSort s => Some (PCUICAst.tSort s)
  | PElimAst.tUp s s' A =>
      mlet A <- translate_term Σ A ;;
      Some (PCUICAst.tUp s s' A)
  | PElimAst.tUpA T s' f =>
      mlet T <- translate_term Σ T ;;
      mlet f <- translate_term Σ f ;;
      Some (PCUICAst.tUpA T s' f)
  | PElimAst.tNat ind value => Some (PCUICAst.tNat ind value)
  | PElimAst.tProd na sA sB A B =>
      mlet A <- translate_term Σ A ;;
      mlet B <- translate_term Σ B ;;
      Some (PCUICAst.tProd na sA sB A B)
  | PElimAst.tLambda na sA sB A B body =>
      mlet A <- translate_term Σ A ;;
      mlet B <- translate_term Σ B ;;
      mlet body <- translate_term Σ body ;;
      Some (PCUICAst.tLambda na sA sB A B body)
  | PElimAst.tLetIn na s value A body B =>
      mlet value <- translate_term Σ value ;;
      mlet A <- translate_term Σ A ;;
      mlet body <- translate_term Σ body ;;
      mlet B <- translate_term Σ B ;;
      Some (PCUICAst.tLetIn na s value A body B)
  | PElimAst.tApp na sA sB A B f arg =>
      mlet A <- translate_term Σ A ;;
      mlet B <- translate_term Σ B ;;
      mlet f <- translate_term Σ f ;;
      mlet arg <- translate_term Σ arg ;;
      Some (PCUICAst.tApp na sA sB A B f arg)
  | PElimAst.tConst kn u => Some (PCUICAst.tConst kn u)
  | PElimAst.tInd ind u args =>
      mlet args <- map_option_out (map (translate_term Σ) args) ;;
      Some (PCUICAst.tInd ind u args)
  | PElimAst.tConstruct ind constructor u args =>
      mlet args <- map_option_out (map (translate_term Σ) args) ;;
      Some (PCUICAst.tConstruct ind constructor u args)
  | PElimAst.tProj projection u params s value =>
      mlet params <- map_option_out (map (translate_term Σ) params) ;;
      mlet value <- translate_term Σ value ;;
      Some (PCUICAst.tProj projection u params s value)
  | PElimAst.tElim ind u s => translate_eliminator Σ ind u s
  | PElimAst.tPrim primitive =>
      match primitive.π2 with
      | primIntModel value => Some (PCUICAst.tPrim (primInt; primIntModel value))
      | primFloatModel value => Some (PCUICAst.tPrim (primFloat; primFloatModel value))
      | primStringModel value => Some (PCUICAst.tPrim (primString; primStringModel value))
      | primArrayModel array =>
          mlet values <- map_option_out (map (translate_term Σ) array.(array_value)) ;;
          mlet default <- translate_term Σ array.(array_default) ;;
          mlet ty <- translate_term Σ array.(array_type) ;;
          Some (PCUICAst.tPrim (primArray; primArrayModel
            {| array_universe := array.(array_universe); array_type := ty;
               array_default := default; array_value := values |}))
      end
  end.

(** Translate a context without changing its binders. Expansions are independent
    of local depth; any required closedness belongs to the correctness contract. *)
Definition translate_context (Σ : PCUICAst.PCUICEnvironment.global_env_ext)
    (Γ : PElimAst.PElimEnvironment.context)
    : option PCUICAst.PCUICEnvironment.context :=
  DeclarationTranslation.translate_context (fun _ => translate_term Σ) 0 Γ.

(** Complete one translated arity with its constructors and projections, using
    the provisional environment where the whole mutual block has only arities. *)
Definition complete_inductive_body
    (Σ : PCUICAst.PCUICEnvironment.global_env_ext) (params : PElimAst.PElimEnvironment.context)
    (idecl : PElimAst.PElimEnvironment.one_inductive_body)
    (arity : PCUICAst.PCUICEnvironment.one_inductive_body)
    : option PCUICAst.PCUICEnvironment.one_inductive_body :=
  mlet ctors <- map_option_out (map
    (DeclarationTranslation.translate_constructor_body (fun _ => translate_term Σ) #|params|)
    idecl.(PElimAst.PElimEnvironment.ind_ctors)) ;;
  mlet projections <- map_option_out (map
    (DeclarationTranslation.translate_projection_body (fun _ => translate_term Σ)
      (PElimAst.PElimEnvironment.context_assumptions params)) idecl.(PElimAst.PElimEnvironment.ind_projs)) ;;
  Some {| PCUICAst.PCUICEnvironment.ind_name := arity.(PCUICAst.PCUICEnvironment.ind_name);
          PCUICAst.PCUICEnvironment.ind_indices := arity.(PCUICAst.PCUICEnvironment.ind_indices);
          PCUICAst.PCUICEnvironment.ind_sort := arity.(PCUICAst.PCUICEnvironment.ind_sort);
          PCUICAst.PCUICEnvironment.ind_type := arity.(PCUICAst.PCUICEnvironment.ind_type);
          PCUICAst.PCUICEnvironment.ind_type_sort := arity.(PCUICAst.PCUICEnvironment.ind_type_sort);
          PCUICAst.PCUICEnvironment.ind_kelim := idecl.(PElimAst.PElimEnvironment.ind_kelim);
          PCUICAst.PCUICEnvironment.ind_ctors := ctors;
          PCUICAst.PCUICEnvironment.ind_projs := projections;
          PCUICAst.PCUICEnvironment.ind_relevance := arity.(PCUICAst.PCUICEnvironment.ind_relevance) |}.

(** Translate signatures first, expose their arities, then finish constructors
    and projections. The provisional block never exposes its own eliminators. *)
Definition translate_mutual_inductive_body
    (Σ : PCUICAst.PCUICEnvironment.global_env_ext) (kn : kername)
    (mib : PElimAst.PElimEnvironment.mutual_inductive_body)
    : option PCUICAst.PCUICEnvironment.mutual_inductive_body :=
  mlet arities <- DeclarationTranslation.translate_mutual_inductive_body
    (fun _ => translate_term Σ) (PElimAst.PElimEnvironment.arities_decl mib) ;;
  let staged := (PCUICAst.PCUICEnvironment.add_global_decl Σ.1
    (kn, PCUICAst.PCUICEnvironment.InductiveDecl arities), Σ.2) in
  mlet bodies <- map_option_out (map2i (fun _ =>
    complete_inductive_body staged mib.(PElimAst.PElimEnvironment.ind_params))
    mib.(PElimAst.PElimEnvironment.ind_bodies) arities.(PCUICAst.PCUICEnvironment.ind_bodies)) ;;
  Some {| PCUICAst.PCUICEnvironment.ind_finite := arities.(PCUICAst.PCUICEnvironment.ind_finite);
          PCUICAst.PCUICEnvironment.ind_npars := arities.(PCUICAst.PCUICEnvironment.ind_npars);
          PCUICAst.PCUICEnvironment.ind_npars_rec := arities.(PCUICAst.PCUICEnvironment.ind_npars_rec);
          PCUICAst.PCUICEnvironment.ind_params := arities.(PCUICAst.PCUICEnvironment.ind_params);
          PCUICAst.PCUICEnvironment.ind_bodies := bodies;
          PCUICAst.PCUICEnvironment.ind_universes := arities.(PCUICAst.PCUICEnvironment.ind_universes);
          PCUICAst.PCUICEnvironment.ind_variance := mib.(PElimAst.PElimEnvironment.ind_variance) |}.

(** Translate one declaration against the earlier target prefix. The shared
    traversal supplies this declaration's universe extension. *)
Definition translate_global_decl (Σ : PCUICAst.PCUICEnvironment.global_env_ext)
    (kn : kername) (declaration : PElimAst.PElimEnvironment.global_decl)
    : option PCUICAst.PCUICEnvironment.global_decl :=
  match declaration with
  | PElimAst.PElimEnvironment.ConstantDecl cb =>
      mlet cb <- DeclarationTranslation.translate_constant_body (fun _ => translate_term Σ) cb ;;
      Some (PCUICAst.PCUICEnvironment.ConstantDecl cb)
  | PElimAst.PElimEnvironment.InductiveDecl mib =>
      mlet mib <- translate_mutual_inductive_body Σ kn mib ;;
      Some (PCUICAst.PCUICEnvironment.InductiveDecl mib)
  end.

(** Process older declarations before newer ones, preserving global universe
    data and the final universe extension. Failure propagates unchanged. *)
Definition translate_environment (Σ : PElimAst.PElimEnvironment.global_env_ext)
    : option PCUICAst.PCUICEnvironment.global_env_ext :=
  DeclarationTranslation.translate_environment translate_global_decl Σ.

End Translation.
