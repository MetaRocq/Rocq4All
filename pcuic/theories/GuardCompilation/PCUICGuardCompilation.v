(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils MROption.
From MetaRocq.PCUIC Require Import PCUICAst PCUICCases PCUICInduction PCUICRecursionSyntax.
Import PCUICEnvironment OptionMonadNotation.

(** A compiler can consult inductives in the translated environment.
    All structural extensions take the resulting operation on open terms. *)
Definition guard_compiler := global_env_ext -> term -> option term.

Definition translate_list {A B} (f : A -> option B) (xs : list A) :=
  map_option_out (map f xs).

Section Syntax.
Context (f : term -> option term).

Definition translate_optional (body : option term) : option (option term) :=
  match body with
  | None => Some None
  | Some t => option_map (@Some term) (f t)
  end.

Definition translate_decl (d : context_decl) : option context_decl :=
  let* ty := f d.(decl_type) in
  let* body := translate_optional d.(decl_body) in
  Some {| decl_name := d.(decl_name); decl_sort := d.(decl_sort);
          decl_type := ty; decl_body := body |}.

Definition translate_context (Γ : context) := translate_list translate_decl Γ.

Definition translate_def (d : def sort term) : option (def sort term) :=
  let* ty := f d.(dtype) in
  let* body := f d.(dbody) in
  Some {| dname := d.(dname); dsort := d.(dsort); rarg := d.(rarg);
          dtype := ty; dbody := body |}.

Definition translate_mfixpoint (defs : mfixpoint) := translate_list translate_def defs.

Definition translate_annot (a : app_annot) :=
  let* dom := f a.(aa_dom) in
  let* cod := f a.(aa_cod) in
  let* arg := f a.(aa_arg) in
  Some (mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod) dom cod arg).

Definition translate_spine (args : list app_annot) := translate_list translate_annot args.

Definition translate_predicate (p : predicate term) : option (predicate term) :=
  let* params := translate_list f p.(pparams) in
  let* indices := translate_list f p.(pindices) in
  let* ctx := translate_context p.(pcontext) in
  let* ret := f p.(preturn) in
  Some (mk_predicate params indices p.(psort) p.(puinst) ctx ret).

Definition translate_branch (b : branch term) : option (branch term) :=
  let* ctx := translate_context b.(bcontext) in
  let* body := f b.(bbody) in
  Some {| bcontext := ctx; bbody := body |}.

Definition translate_branches (bs : list (branch term)) := translate_list translate_branch bs.

End Syntax.

(** * Fixpoint translation *)

(** Rewrite a fixpoint after translating the types and bodies of its block.
    The replacement is returned directly, so the callback can emit target
    fixpoints. Co-fixpoints keep their outer constructor. *)
Section FixpointTranslation.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term).
Context (Σ : global_env_ext).

(** Translation proceeds from the inside out. The recursive term translator
    [translate_term] translates every signature and body via [translate_mfixpoint]
    before the callback [translate_tFix] handles the enclosing block. A nested
    fixpoint may therefore have disappeared by the time the callback sees its
    parent. Encoders that recognize a particular nested recursion pattern may
    need access to the original block in a future version of this interface. *)
Fixpoint translate_term (t : term) : option term :=
  match t with
  | tRel _ | tVar _ | tSort _ | tConst _ _ | tNat _ _ => Some t
  | tEvar ev args => option_map (tEvar ev) (translate_list translate_term args)
  | tUp s s' ty => option_map (tUp s s') (translate_term ty)
  | tUpA ty s f =>
      let* ty' := translate_term ty in
      option_map (tUpA ty' s) (translate_term f)
  | tProd na sA sB A B =>
      let* A' := translate_term A in
      option_map (tProd na sA sB A') (translate_term B)
  | tLambda na sA sB A B body =>
      let* A' := translate_term A in
      let* B' := translate_term B in
      option_map (tLambda na sA sB A' B') (translate_term body)
  | tLetIn na s value A body B =>
      let* value' := translate_term value in
      let* A' := translate_term A in
      let* body' := translate_term body in
      option_map (tLetIn na s value' A' body') (translate_term B)
  | tApp na sA sB A B f arg =>
      let* A' := translate_term A in
      let* B' := translate_term B in
      let* f' := translate_term f in
      option_map (tApp na sA sB A' B' f') (translate_term arg)
  | tInd ind u args => option_map (tInd ind u) (translate_list translate_term args)
  | tConstruct ind i u args =>
      option_map (tConstruct ind i u) (translate_list translate_term args)
  | tCase ci p scrutinee branches =>
      let* p' := translate_predicate translate_term p in
      let* scrutinee' := translate_term scrutinee in
      option_map (tCase ci p' scrutinee') (translate_branches translate_term branches)
  | tProj proj u params s record =>
      let* params' := translate_list translate_term params in
      option_map (tProj proj u params' s) (translate_term record)
  | tFix mfix focus =>
      let* translated_mfix := translate_mfixpoint translate_term mfix in
      translate_tFix Σ translated_mfix focus
  | tCoFix defs i =>
      option_map (fun defs' => tCoFix defs' i) (translate_mfixpoint translate_term defs)
  | tPrim p => option_map tPrim (RecursionSyntax.prim_mapo translate_term p)
  | tStr names payload expansion =>
      option_map (tStr names payload) (translate_term expansion)
  end.

End FixpointTranslation.

(** * Declaration and environment translation *)

Section Declarations.
Context (f : term -> option term).

Definition translate_constructor_body (ctor : constructor_body) : option constructor_body :=
  let* args := translate_context f ctor.(cstr_args) in
  let* indices := translate_list f ctor.(cstr_indices) in
  let* ty := f ctor.(cstr_type) in
  Some {| cstr_name := ctor.(cstr_name); cstr_args := args;
          cstr_indices := indices; cstr_type := ty;
          cstr_arity := ctor.(cstr_arity) |}.

(** Projection schemas bind the record value above the smashed parameters. *)
Definition translate_projection_body (proj : projection_body) : option projection_body :=
  let* ty := f proj.(proj_type) in
  Some {| proj_name := proj.(proj_name);
          proj_relevance := proj.(proj_relevance);
          proj_type := ty; proj_sort := proj.(proj_sort) |}.

(** Translate component signatures and payloads, retaining all metadata. *)
Definition translate_one_inductive_body (idecl : one_inductive_body) : option one_inductive_body :=
  let* indices := translate_context f idecl.(ind_indices) in
  let* ty := f idecl.(ind_type) in
  let* ctors := translate_list translate_constructor_body idecl.(ind_ctors) in
  let* projs := translate_list translate_projection_body idecl.(ind_projs) in
  Some {| ind_name := idecl.(ind_name); ind_indices := indices;
          ind_sort := idecl.(ind_sort); ind_type := ty;
          ind_type_sort := idecl.(ind_type_sort); ind_kelim := idecl.(ind_kelim);
          ind_ctors := ctors; ind_projs := projs;
          ind_relevance := idecl.(ind_relevance) |}.

(** Translate parameters and every component of the mutual block. *)
Definition translate_mutual_inductive_body (mib : mutual_inductive_body) : option mutual_inductive_body :=
  let* params := translate_context f mib.(ind_params) in
  let* bodies := translate_list translate_one_inductive_body mib.(ind_bodies) in
  Some {| ind_finite := mib.(ind_finite); ind_npars := mib.(ind_npars);
          ind_npars_rec := mib.(ind_npars_rec); ind_params := params;
          ind_bodies := bodies; ind_universes := mib.(ind_universes);
          ind_variance := mib.(ind_variance) |}.

(** Constants retain their universe declaration, relevance and quotient tag. *)
Definition translate_constant_body (decl : constant_body) : option constant_body :=
  let* ty := f decl.(cst_type) in
  let* body := translate_optional f decl.(cst_body) in
  Some {| cst_type := ty; cst_body := body;
          cst_universes := decl.(cst_universes);
          cst_relevance := decl.(cst_relevance); cst_quot := decl.(cst_quot);
          cst_height := decl.(cst_height); cst_abbrev := decl.(cst_abbrev);
          cst_opaque := decl.(cst_opaque) |}.

(** Structural declaration translation with a fixed term operation. *)
Definition translate_global_decl (decl : global_decl) : option global_decl :=
  match decl with
  | ConstantDecl constant => option_map ConstantDecl (translate_constant_body constant)
  | InductiveDecl mib => option_map InductiveDecl (translate_mutual_inductive_body mib)
  end.

End Declarations.

(** Read the universe extension used when checking a declaration. *)
Definition declaration_universes (decl : global_decl) : universes_decl :=
  match decl with
  | ConstantDecl constant => constant.(cst_universes)
  | InductiveDecl mib => mib.(ind_universes)
  end.

Section Compilation.
Context (compile : guard_compiler).

(** Declarations are stored newest first. Translate the tail before
    compiling the head in its own universe extension. *)
Fixpoint translate_global_declarations (univs : ContextSet.t) (retro : Retroknowledge.t)
    (decls : global_declarations) : option global_declarations :=
  match decls with
  | [] => Some []
  | (kn, decl) :: older =>
      let* prefix := translate_global_declarations univs retro older in
      let Σ := (mk_global_env univs prefix retro, declaration_universes decl) in
      let* translated := translate_global_decl (compile Σ) decl in
      Some ((kn, translated) :: prefix)
  end.

Definition translate_global_env (Σ : global_env) : option global_env :=
  let* decls := translate_global_declarations Σ.(universes) Σ.(retroknowledge) Σ.(declarations) in
  Some (mk_global_env Σ.(universes) decls Σ.(retroknowledge)).

Definition translate_environment (Σ : global_env_ext) : option global_env_ext :=
  let* env := translate_global_env Σ.1 in
  Some (env, Σ.2).

Definition translate_program (p : program) : option program :=
  let* env := translate_global_env p.1 in
  let* t := compile (empty_ext env) p.2 in
  Some (env, t).

End Compilation.
