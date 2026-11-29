(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils MROption.
From MetaRocq.Common Require Import BasicAst Universes Primitive Environment EnvironmentTranslation.
From MetaRocq.PCUIC Require Import PCUICPrimitive.
From MetaRocq.PCUIC Require PCUICAst.
From MetaRocq.PElim Require PElimAst.

From MetaRocq.Utils Require Import monad_utils.
Import MRMonadNotation.
Local Open Scope monad_scope.

Module DeclarationTranslation := EnvironmentTranslation
  PCUICAst.PCUICTerm PCUICAst.PCUICEnvironment
  PElimAst.PElimTerm PElimAst.PElimEnvironment.

(** Predicate data for a case handler. The handler can recover binder types
    from the target declaration and retain the source binder names. *)
Record translated_predicate := {
  case_instance : Instance.t;
  case_sort : sort;
  predicate_names : list aname;
  case_parameters : list PElimAst.term;
  case_indices : list PElimAst.term;
  case_return : PElimAst.term
}.

Section Translation.
Context (translate_case : PElimAst.PElimEnvironment.global_env_ext ->
  case_info -> translated_predicate -> PElimAst.term ->
  list (list aname * PElimAst.term) -> option PElimAst.term).
Context (translate_fix translate_cofix : PElimAst.PElimEnvironment.global_env_ext ->
  mfixpoint sort PCUICAst.term -> nat -> option PElimAst.term).

(** Translate ordinary syntax and its annotations, delegating elimination. *)
Fixpoint translate_term (Σ : PElimAst.PElimEnvironment.global_env_ext)
    (t : PCUICAst.term) : option PElimAst.term :=
  match t with
  | PCUICAst.tRel n => Some (PElimAst.tRel n)
  | PCUICAst.tVar name => Some (PElimAst.tVar name)
  | PCUICAst.tEvar n args =>
      mlet args <- map_option_out (map (translate_term Σ) args) ;;
      Some (PElimAst.tEvar n args)
  | PCUICAst.tSort s => Some (PElimAst.tSort s)
  | PCUICAst.tUp s s' A =>
      mlet A <- translate_term Σ A ;;
      Some (PElimAst.tUp s s' A)
  | PCUICAst.tUpA T s' f =>
      mlet T <- translate_term Σ T ;;
      mlet f <- translate_term Σ f ;;
      Some (PElimAst.tUpA T s' f)
  | PCUICAst.tNat ind value => Some (PElimAst.tNat ind value)
  | PCUICAst.tProd na sA sB A B =>
      mlet A <- translate_term Σ A ;;
      mlet B <- translate_term Σ B ;;
      Some (PElimAst.tProd na sA sB A B)
  | PCUICAst.tLambda na sA sB A B body =>
      mlet A <- translate_term Σ A ;;
      mlet B <- translate_term Σ B ;;
      mlet body <- translate_term Σ body ;;
      Some (PElimAst.tLambda na sA sB A B body)
  | PCUICAst.tLetIn na s value A body B =>
      mlet value <- translate_term Σ value ;;
      mlet A <- translate_term Σ A ;;
      mlet body <- translate_term Σ body ;;
      mlet B <- translate_term Σ B ;;
      Some (PElimAst.tLetIn na s value A body B)
  | PCUICAst.tApp na sA sB A B f arg =>
      mlet A <- translate_term Σ A ;;
      mlet B <- translate_term Σ B ;;
      mlet f <- translate_term Σ f ;;
      mlet arg <- translate_term Σ arg ;;
      Some (PElimAst.tApp na sA sB A B f arg)
  | PCUICAst.tConst kn u => Some (PElimAst.tConst kn u)
  | PCUICAst.tInd ind u args =>
      mlet args <- map_option_out (map (translate_term Σ) args) ;;
      Some (PElimAst.tInd ind u args)
  | PCUICAst.tConstruct ind constructor u args =>
      mlet args <- map_option_out (map (translate_term Σ) args) ;;
      Some (PElimAst.tConstruct ind constructor u args)
  | PCUICAst.tProj projection u params s value =>
      mlet params <- map_option_out (map (translate_term Σ) params) ;;
      mlet value <- translate_term Σ value ;;
      Some (PElimAst.tProj projection u params s value)
  | PCUICAst.tFix defs focus => translate_fix Σ defs focus
  | PCUICAst.tCoFix defs focus => translate_cofix Σ defs focus
  | PCUICAst.tCase ci p scrutinee branches =>
      mlet params <- map_option_out (map (translate_term Σ) p.(PCUICAst.pparams)) ;;
      mlet indices <- map_option_out (map (translate_term Σ) p.(PCUICAst.pindices)) ;;
      mlet result <- translate_term Σ p.(PCUICAst.preturn) ;;
      mlet scrutinee <- translate_term Σ scrutinee ;;
      mlet branches <- map_option_out (map (fun br =>
        mlet body <- translate_term Σ br.(PCUICAst.bbody) ;;
        Some (map decl_name br.(PCUICAst.bcontext), body)) branches) ;;
      translate_case Σ ci
        {| case_instance := p.(PCUICAst.puinst); case_sort := p.(PCUICAst.psort);
           predicate_names := map decl_name p.(PCUICAst.pcontext);
           case_parameters := params; case_indices := indices; case_return := result |}
        scrutinee branches
  | PCUICAst.tPrim primitive =>
      match primitive.π2 with
      | primIntModel value => Some (PElimAst.tPrim (primInt; primIntModel value))
      | primFloatModel value => Some (PElimAst.tPrim (primFloat; primFloatModel value))
      | primStringModel value => Some (PElimAst.tPrim (primString; primStringModel value))
      | primArrayModel array =>
          mlet values <- map_option_out (map (translate_term Σ) array.(array_value)) ;;
          mlet default <- translate_term Σ array.(array_default) ;;
          mlet ty <- translate_term Σ array.(array_type) ;;
          Some (PElimAst.tPrim (primArray; primArrayModel
            {| array_universe := array.(array_universe); array_type := ty;
               array_default := default; array_value := values |}))
      end
  end.

(** Context declarations use the same term translation as the judgment. *)
Definition translate_context (Σ : PElimAst.PElimEnvironment.global_env_ext)
    (Γ : PCUICAst.PCUICEnvironment.context) : option PElimAst.PElimEnvironment.context :=
  DeclarationTranslation.translate_context (fun _ => translate_term Σ) 0 Γ.

Context (admit_inductive : PCUICAst.PCUICEnvironment.mutual_inductive_body -> bool).
Context (translate_inductive_metadata : PElimAst.PElimEnvironment.mutual_inductive_body ->
  PElimAst.PElimEnvironment.mutual_inductive_body).

(** Apply the instance's admission policy before translating an inductive. *)
Definition translate_global_decl (Σ : PElimAst.PElimEnvironment.global_env_ext)
    (_ : kername) (decl : PCUICAst.PCUICEnvironment.global_decl)
    : option PElimAst.PElimEnvironment.global_decl :=
  match decl with
  | PCUICAst.PCUICEnvironment.InductiveDecl mib =>
      if admit_inductive mib
      then option_map
        (fun mib => PElimAst.PElimEnvironment.InductiveDecl (translate_inductive_metadata mib))
        (DeclarationTranslation.translate_mutual_inductive_body (fun _ => translate_term Σ) mib)
      else None
  | PCUICAst.PCUICEnvironment.ConstantDecl _ =>
      DeclarationTranslation.translate_global_decl (fun _ => translate_term Σ) decl
  end.

(** Supply the translated prefix to the handlers, oldest declaration first. *)
Definition translate_environment (Σ : PCUICAst.PCUICEnvironment.global_env_ext)
    : option PElimAst.PElimEnvironment.global_env_ext :=
  DeclarationTranslation.translate_environment translate_global_decl Σ.

End Translation.
