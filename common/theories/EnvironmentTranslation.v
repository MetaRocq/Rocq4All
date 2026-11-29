(* Distributed under the terms of the MIT license. *)
(** Partial translations between instances of the common environment syntax.
    The supplied term operation is indexed by the number of enclosing binders.
    No typing, positivity or guard judgments are selected here. *)
From MetaRocq.Utils Require Import utils MROption.
From MetaRocq.Common Require Import BasicAst Universes Environment.
From MetaRocq.Utils Require Import monad_utils.
Import MRMonadNotation.
Local Open Scope monad_scope.

Module EnvironmentTranslation (S : Term) (SE : EnvironmentSig S)
    (T : Term) (TE : EnvironmentSig T).

(** Translate the type and optional value of a local declaration. *)
Definition translate_decl (f : nat -> S.term -> option T.term) (depth : nat)
    (decl : SE.context_decl) : option TE.context_decl :=
  mlet ty <- f depth decl.(decl_type) ;;
  mlet body <- match decl.(decl_body) with
               | Some value => option_map (@Some T.term) (f depth value)
               | None => Some None
               end ;;
  Some {| decl_name := decl.(decl_name); decl_sort := decl.(decl_sort);
          decl_type := ty; decl_body := body |}.

(** Contexts are innermost first. A declaration is scoped over its tail;
    [depth] accounts for any additional outer binders. *)
Fixpoint translate_context (f : nat -> S.term -> option T.term) (depth : nat)
    (ctx : SE.context) : option TE.context :=
  match ctx with
  | [] => Some []
  | decl :: ctx =>
      mlet translated_ctx <- translate_context f depth ctx ;;
      mlet translated_decl <- translate_decl f (depth + #|ctx|) decl ;;
      Some (translated_decl :: translated_ctx)
  end.

(** Constructor arguments are scoped over parameters, while the full type
    is closed. Result indices additionally bind all constructor declarations. *)
Definition translate_constructor_body (f : nat -> S.term -> option T.term)
    (nparams : nat) (ctor : SE.constructor_body) : option TE.constructor_body :=
  mlet args <- translate_context f nparams ctor.(SE.cstr_args) ;;
  mlet indices <- map_option_out (map (f (nparams + #|ctor.(SE.cstr_args)|)) ctor.(SE.cstr_indices)) ;;
  mlet ty <- f 0 ctor.(SE.cstr_type) ;;
  Some {| TE.cstr_name := ctor.(SE.cstr_name); TE.cstr_args := args;
          TE.cstr_indices := indices; TE.cstr_type := ty;
          TE.cstr_arity := ctor.(SE.cstr_arity) |}.

(** Projection schemas bind the record value above the smashed parameters. *)
Definition translate_projection_body (f : nat -> S.term -> option T.term)
    (nparams : nat) (proj : SE.projection_body) : option TE.projection_body :=
  mlet ty <- f (S nparams) proj.(SE.proj_type) ;;
  Some {| TE.proj_name := proj.(SE.proj_name);
          TE.proj_relevance := proj.(SE.proj_relevance);
          TE.proj_type := ty; TE.proj_sort := proj.(SE.proj_sort) |}.

(** Translate component signatures and payloads, retaining all metadata. *)
Definition translate_one_inductive_body (f : nat -> S.term -> option T.term)
    (nparams nprojectionparams : nat) (idecl : SE.one_inductive_body) : option TE.one_inductive_body :=
  mlet indices <- translate_context f nparams idecl.(SE.ind_indices) ;;
  mlet ty <- f 0 idecl.(SE.ind_type) ;;
  mlet ctors <- map_option_out (map (translate_constructor_body f nparams) idecl.(SE.ind_ctors)) ;;
  mlet projs <- map_option_out (map (translate_projection_body f nprojectionparams) idecl.(SE.ind_projs)) ;;
  Some {| TE.ind_name := idecl.(SE.ind_name); TE.ind_indices := indices;
          TE.ind_sort := idecl.(SE.ind_sort); TE.ind_type := ty;
          TE.ind_type_sort := idecl.(SE.ind_type_sort); TE.ind_kelim := idecl.(SE.ind_kelim);
          TE.ind_ctors := ctors; TE.ind_projs := projs;
          TE.ind_relevance := idecl.(SE.ind_relevance) |}.

(** Translate a block without imposing a declaration-staging policy.
    Context depths count let declarations as well as assumptions. *)
Definition translate_mutual_inductive_body (f : nat -> S.term -> option T.term)
    (mib : SE.mutual_inductive_body) : option TE.mutual_inductive_body :=
  mlet params <- translate_context f 0 mib.(SE.ind_params) ;;
  mlet bodies <- map_option_out
    (map (translate_one_inductive_body f #|mib.(SE.ind_params)|
      (SE.context_assumptions mib.(SE.ind_params))) mib.(SE.ind_bodies)) ;;
  Some {| TE.ind_finite := mib.(SE.ind_finite); TE.ind_npars := mib.(SE.ind_npars);
          TE.ind_npars_rec := mib.(SE.ind_npars_rec); TE.ind_params := params;
          TE.ind_bodies := bodies; TE.ind_universes := mib.(SE.ind_universes);
          TE.ind_variance := mib.(SE.ind_variance) |}.

(** Constants retain their universe declaration, relevance and quotient tag. *)
Definition translate_constant_body (f : nat -> S.term -> option T.term)
    (decl : SE.constant_body) : option TE.constant_body :=
  mlet ty <- f 0 decl.(SE.cst_type) ;;
  mlet body <- match decl.(SE.cst_body) with
               | Some value => option_map (@Some T.term) (f 0 value)
               | None => Some None
               end ;;
  Some {| TE.cst_type := ty; TE.cst_body := body;
          TE.cst_universes := decl.(SE.cst_universes);
          TE.cst_relevance := decl.(SE.cst_relevance); TE.cst_quot := decl.(SE.cst_quot);
          TE.cst_height := decl.(SE.cst_height); TE.cst_abbrev := decl.(SE.cst_abbrev) |}.

(** Structural declaration translation with a fixed term operation. *)
Definition translate_global_decl (f : nat -> S.term -> option T.term)
    (decl : SE.global_decl) : option TE.global_decl :=
  match decl with
  | SE.ConstantDecl constant => option_map TE.ConstantDecl (translate_constant_body f constant)
  | SE.InductiveDecl mib => option_map TE.InductiveDecl (translate_mutual_inductive_body f mib)
  end.

(** Read the universe extension used when checking a declaration. *)
Definition declaration_universes (decl : SE.global_decl) : universes_decl :=
  match decl with
  | SE.ConstantDecl constant => constant.(SE.cst_universes)
  | SE.InductiveDecl mib => mib.(SE.ind_universes)
  end.

(** Process older declarations first. Each callback receives exactly the
    translated earlier prefix with the current declaration's universe extension. *)
Fixpoint translate_global_declarations
    (translate_declaration : TE.global_env_ext -> kername -> SE.global_decl -> option TE.global_decl)
    (univs : ContextSet.t) (retro : Retroknowledge.t) (decls : SE.global_declarations)
    : option TE.global_declarations :=
  match decls with
  | [] => Some []
  | (kn, decl) :: decls =>
      mlet translated_decls <- translate_global_declarations translate_declaration univs retro decls ;;
      let target := TE.mk_global_env univs translated_decls retro in
      mlet translated_decl <- translate_declaration (target, declaration_universes decl) kn decl ;;
      Some ((kn, translated_decl) :: translated_decls)
  end.

(** Translate declarations while retaining global universe and retroknowledge data. *)
Definition translate_global_env
    (translate_declaration : TE.global_env_ext -> kername -> SE.global_decl -> option TE.global_decl)
    (env : SE.global_env) : option TE.global_env :=
  mlet decls <- translate_global_declarations translate_declaration
    env.(SE.universes) env.(SE.retroknowledge) env.(SE.declarations) ;;
  Some (TE.mk_global_env env.(SE.universes) decls env.(SE.retroknowledge)).

(** Retain the external universe declaration around the translated environment. *)
Definition translate_environment
    (translate_declaration : TE.global_env_ext -> kername -> SE.global_decl -> option TE.global_decl)
    (env : SE.global_env_ext) : option TE.global_env_ext :=
  mlet translated_env <- translate_global_env translate_declaration env.1 ;;
  Some (translated_env, env.2).

End EnvironmentTranslation.
