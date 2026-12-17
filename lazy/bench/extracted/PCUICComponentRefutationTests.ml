open BasicAst
open Byte
open Datatypes
open Kernames
open PCUICAst
open PCUICToTemplate
open Universes0
open Bytestring

(** val component_name : aname **)

let component_name =
  { binder_name = Rocq_nAnon; binder_relevance = Relevant }

(** val component_bool : inductive **)

let component_bool =
  { inductive_mind = ((MPfile []), (String.String (Rocq_x43, (String.String
    (Rocq_x6f, (String.String (Rocq_x6d, (String.String (Rocq_x70,
    (String.String (Rocq_x6f, (String.String (Rocq_x6e, (String.String
    (Rocq_x65, (String.String (Rocq_x6e, (String.String (Rocq_x74,
    (String.String (Rocq_x42, (String.String (Rocq_x6f, (String.String
    (Rocq_x6f, (String.String (Rocq_x6c,
    String.EmptyString))))))))))))))))))))))))))); inductive_ind = 0 }

(** val component_indexed : inductive **)

let component_indexed =
  { inductive_mind = ((MPfile []), (String.String (Rocq_x43, (String.String
    (Rocq_x6f, (String.String (Rocq_x6d, (String.String (Rocq_x70,
    (String.String (Rocq_x6f, (String.String (Rocq_x6e, (String.String
    (Rocq_x65, (String.String (Rocq_x6e, (String.String (Rocq_x74,
    (String.String (Rocq_x49, (String.String (Rocq_x6e, (String.String
    (Rocq_x64, (String.String (Rocq_x65, (String.String (Rocq_x78,
    (String.String (Rocq_x65, (String.String (Rocq_x64,
    String.EmptyString))))))))))))))))))))))))))))))))); inductive_ind = 0 }

(** val component_B : term **)

let component_B =
  Rocq_tInd (component_bool, [], [])

(** val component_false : term **)

let component_false =
  Rocq_tConstruct (component_bool, 0, [], [])

(** val component_true : term **)

let component_true =
  Rocq_tConstruct (component_bool, (Stdlib.Int.succ 0), [], [])

(** val component_bool_ctor : ident -> PCUICEnvironment.constructor_body **)

let component_bool_ctor name =
  Obj.magic { PE.cstr_name = name; PE.cstr_args = []; PE.cstr_indices = [];
    PE.cstr_type = component_B; PE.cstr_arity = 0 }

(** val component_block :
    PE.one_inductive_body -> PCUICEnvironment.mutual_inductive_body **)

let component_block body =
  Obj.magic { PE.ind_finite = Finite; PE.ind_npars = 0; PE.ind_params = [];
    PE.ind_bodies = (body :: []); PE.ind_universes = Monomorphic_ctx;
    PE.ind_variance = None }

(** val component_param : inductive **)

let component_param =
  { inductive_mind = ((MPfile []), (String.String (Rocq_x43, (String.String
    (Rocq_x6f, (String.String (Rocq_x6d, (String.String (Rocq_x70,
    (String.String (Rocq_x6f, (String.String (Rocq_x6e, (String.String
    (Rocq_x65, (String.String (Rocq_x6e, (String.String (Rocq_x74,
    (String.String (Rocq_x50, (String.String (Rocq_x61, (String.String
    (Rocq_x72, (String.String (Rocq_x61, (String.String (Rocq_x6d,
    String.EmptyString))))))))))))))))))))))))))))); inductive_ind = 0 }

(** val component_P : term -> term **)

let component_P a =
  Rocq_tInd (component_param, [], (a :: []))

(** val component_param_ctor : ident -> PCUICEnvironment.constructor_body **)

let component_param_ctor name =
  Obj.magic { PE.cstr_name = name; PE.cstr_args =
    ((PCUICEnvironment.vass component_name Sort.type0 (Rocq_tRel 0)) :: []);
    PE.cstr_indices = []; PE.cstr_type = (Rocq_tProd (component_name,
    Sort.type1, Sort.type1, (Rocq_tSort Sort.type0), (Rocq_tProd
    (component_name, Sort.type0, Sort.type1, (Rocq_tRel 0),
    (component_P (Rocq_tRel (Stdlib.Int.succ 0))))))); PE.cstr_arity =
    (Stdlib.Int.succ 0) }

(** val component_param_block : PCUICEnvironment.mutual_inductive_body **)

let component_param_block =
  Obj.magic { PE.ind_finite = Finite; PE.ind_npars = (Stdlib.Int.succ 0);
    PE.ind_params =
    ((PCUICEnvironment.vass component_name Sort.type1 (Rocq_tSort Sort.type0)) :: []);
    PE.ind_bodies = ({ PE.ind_name = (String.String (Rocq_x43, (String.String
    (Rocq_x6f, (String.String (Rocq_x6d, (String.String (Rocq_x70,
    (String.String (Rocq_x6f, (String.String (Rocq_x6e, (String.String
    (Rocq_x65, (String.String (Rocq_x6e, (String.String (Rocq_x74,
    (String.String (Rocq_x50, (String.String (Rocq_x61, (String.String
    (Rocq_x72, (String.String (Rocq_x61, (String.String (Rocq_x6d,
    String.EmptyString)))))))))))))))))))))))))))); PE.ind_indices = [];
    PE.ind_sort = Sort.type1; PE.ind_type = (Rocq_tProd (component_name,
    Sort.type1, (Sort.super Sort.type1), (Rocq_tSort Sort.type0), (Rocq_tSort
    Sort.type1))); PE.ind_type_sort = (Sort.super Sort.type1); PE.ind_kelim =
    (Some IntoAny); PE.ind_ctors =
    ((Obj.magic component_param_ctor (String.String (Rocq_x6c, (String.String
       (Rocq_x65, (String.String (Rocq_x66, (String.String (Rocq_x74,
       String.EmptyString))))))))) :: ((Obj.magic component_param_ctor
                                         (String.String (Rocq_x72,
                                         (String.String (Rocq_x69,
                                         (String.String (Rocq_x67,
                                         (String.String (Rocq_x68,
                                         (String.String (Rocq_x74,
                                         String.EmptyString))))))))))) :: []));
    PE.ind_projs = []; PE.ind_relevance = Relevant } :: []);
    PE.ind_universes = Monomorphic_ctx; PE.ind_variance = None }

(** val component_env : PCUICEnvironment.global_env_ext **)

let component_env =
  PCUICEnvironment.empty_ext
    (Obj.magic { PE.universes = ContextSet.empty; PE.declarations =
      ((component_param.inductive_mind,
      (Obj.magic (PCUICEnvironment.InductiveDecl component_param_block))) :: ((component_indexed.inductive_mind,
      (Obj.magic (PCUICEnvironment.InductiveDecl
        (component_block { PE.ind_name = (String.String (Rocq_x43,
          (String.String (Rocq_x6f, (String.String (Rocq_x6d, (String.String
          (Rocq_x70, (String.String (Rocq_x6f, (String.String (Rocq_x6e,
          (String.String (Rocq_x65, (String.String (Rocq_x6e, (String.String
          (Rocq_x74, (String.String (Rocq_x49, (String.String (Rocq_x6e,
          (String.String (Rocq_x64, (String.String (Rocq_x65, (String.String
          (Rocq_x78, (String.String (Rocq_x65, (String.String (Rocq_x64,
          String.EmptyString))))))))))))))))))))))))))))))));
          PE.ind_indices =
          ((PCUICEnvironment.vass component_name Sort.type0 component_B) :: []);
          PE.ind_sort = Sort.type0; PE.ind_type = (Rocq_tProd
          (component_name, Sort.type0, Sort.type1, component_B, (Rocq_tSort
          Sort.type0))); PE.ind_type_sort = Sort.type1; PE.ind_kelim = (Some
          IntoAny); PE.ind_ctors = []; PE.ind_projs = []; PE.ind_relevance =
          Relevant })))) :: ((component_bool.inductive_mind,
      (Obj.magic (PCUICEnvironment.InductiveDecl
        (component_block { PE.ind_name = (String.String (Rocq_x43,
          (String.String (Rocq_x6f, (String.String (Rocq_x6d, (String.String
          (Rocq_x70, (String.String (Rocq_x6f, (String.String (Rocq_x6e,
          (String.String (Rocq_x65, (String.String (Rocq_x6e, (String.String
          (Rocq_x74, (String.String (Rocq_x42, (String.String (Rocq_x6f,
          (String.String (Rocq_x6f, (String.String (Rocq_x6c,
          String.EmptyString)))))))))))))))))))))))))); PE.ind_indices = [];
          PE.ind_sort = Sort.type0; PE.ind_type = (Rocq_tSort Sort.type0);
          PE.ind_type_sort = Sort.type1; PE.ind_kelim = (Some IntoAny);
          PE.ind_ctors =
          ((Obj.magic component_bool_ctor (String.String (Rocq_x66,
             (String.String (Rocq_x61, (String.String (Rocq_x6c,
             (String.String (Rocq_x73, (String.String (Rocq_x65,
             String.EmptyString))))))))))) :: ((Obj.magic component_bool_ctor
                                                 (String.String (Rocq_x74,
                                                 (String.String (Rocq_x72,
                                                 (String.String (Rocq_x75,
                                                 (String.String (Rocq_x65,
                                                 String.EmptyString))))))))) :: []));
          PE.ind_projs = []; PE.ind_relevance = Relevant })))) :: [])));
      PE.retroknowledge = Environment.Retroknowledge.empty })

(** val component_branch : term -> term branch **)

let component_branch b =
  Obj.magic { P.bcontext = []; P.bbody = b }

(** val component_function_type : term **)

let component_function_type =
  Rocq_tProd (component_name, Sort.type0, Sort.type0, component_B,
    component_B)

(** val component_recursive_def : term -> term -> (Sort.t, term) def **)

let component_recursive_def ty body =
  { dname = component_name; dtype = ty; dbody = body; rarg = 0; dsort =
    Sort.type0 }

(** val component_fix_def : term -> (Sort.t, term) def **)

let component_fix_def b =
  component_recursive_def component_function_type (Rocq_tLambda
    (component_name, Sort.type0, Sort.type0, component_B, component_B, b))

(** val component_fix_block : term -> (Sort.t, term) def list **)

let component_fix_block b =
  (component_fix_def b) :: []

(** val component_fix_apply : (Sort.t, term) mfixpoint -> term -> term **)

let component_fix_apply ds a =
  Rocq_tApp (component_name, Sort.type0, Sort.type0, component_B,
    component_B, (Rocq_tFix (ds, 0)), a)

(** val component_observed : inductive **)

let component_observed =
  { inductive_mind = ((MPfile []), (String.String (Rocq_x43, (String.String
    (Rocq_x6f, (String.String (Rocq_x6d, (String.String (Rocq_x70,
    (String.String (Rocq_x6f, (String.String (Rocq_x6e, (String.String
    (Rocq_x65, (String.String (Rocq_x6e, (String.String (Rocq_x74,
    (String.String (Rocq_x4f, (String.String (Rocq_x62, (String.String
    (Rocq_x73, (String.String (Rocq_x65, (String.String (Rocq_x72,
    (String.String (Rocq_x76, (String.String (Rocq_x65, (String.String
    (Rocq_x64, String.EmptyString)))))))))))))))))))))))))))))))))));
    inductive_ind = 0 }

(** val component_O : term **)

let component_O =
  Rocq_tInd (component_observed, [], [])

(** val component_observed_block : PCUICEnvironment.mutual_inductive_body **)

let component_observed_block =
  Obj.magic { PE.ind_finite = CoFinite; PE.ind_npars = 0; PE.ind_params = [];
    PE.ind_bodies = ({ PE.ind_name = (String.String (Rocq_x43, (String.String
    (Rocq_x6f, (String.String (Rocq_x6d, (String.String (Rocq_x70,
    (String.String (Rocq_x6f, (String.String (Rocq_x6e, (String.String
    (Rocq_x65, (String.String (Rocq_x6e, (String.String (Rocq_x74,
    (String.String (Rocq_x4f, (String.String (Rocq_x62, (String.String
    (Rocq_x73, (String.String (Rocq_x65, (String.String (Rocq_x72,
    (String.String (Rocq_x76, (String.String (Rocq_x65, (String.String
    (Rocq_x64, String.EmptyString))))))))))))))))))))))))))))))))));
    PE.ind_indices = []; PE.ind_sort = Sort.type0; PE.ind_type = (Rocq_tSort
    Sort.type0); PE.ind_type_sort = Sort.type1; PE.ind_kelim = (Some
    IntoAny); PE.ind_ctors = ({ PE.cstr_name = (String.String (Rocq_x6e,
    (String.String (Rocq_x65, (String.String (Rocq_x78, (String.String
    (Rocq_x74, String.EmptyString)))))))); PE.cstr_args =
    ((PCUICEnvironment.vass component_name Sort.type0 component_O) :: (
    (PCUICEnvironment.vass component_name Sort.type0 component_B) :: []));
    PE.cstr_indices = []; PE.cstr_type = (Rocq_tProd (component_name,
    Sort.type0, Sort.type0, component_B, (Rocq_tProd (component_name,
    Sort.type0, Sort.type0, component_O, component_O)))); PE.cstr_arity =
    (Stdlib.Int.succ (Stdlib.Int.succ 0)) } :: []); PE.ind_projs =
    ({ PE.proj_name = (String.String (Rocq_x68, (String.String (Rocq_x65,
    (String.String (Rocq_x61, (String.String (Rocq_x64,
    String.EmptyString)))))))); PE.proj_relevance = Relevant; PE.proj_type =
    component_B; PE.proj_sort = Sort.type0 } :: ({ PE.proj_name =
    (String.String (Rocq_x74, (String.String (Rocq_x61, (String.String
    (Rocq_x69, (String.String (Rocq_x6c, String.EmptyString))))))));
    PE.proj_relevance = Relevant; PE.proj_type = component_O; PE.proj_sort =
    Sort.type0 } :: [])); PE.ind_relevance = Relevant } :: []);
    PE.ind_universes = Monomorphic_ctx; PE.ind_variance = None }

(** val component_observed_env : PCUICEnvironment.global_env_ext **)

let component_observed_env =
  PCUICEnvironment.empty_ext
    (Obj.magic { PE.universes = ContextSet.empty; PE.declarations =
      ((component_observed.inductive_mind,
      (Obj.magic (PCUICEnvironment.InductiveDecl component_observed_block))) :: 
      (Obj.magic PCUICEnvironment.declarations
        (PCUICEnvironment.fst_ctx component_env)));
      PE.retroknowledge = Environment.Retroknowledge.empty })

(** val component_observed_cofix : term -> (Sort.t, term) def list **)

let component_observed_cofix b =
  (component_recursive_def component_O (Rocq_tConstruct (component_observed,
    0, [], (b :: ((Rocq_tRel 0) :: []))))) :: []

(** val component_observe : term -> term **)

let component_observe c =
  Rocq_tProj ({ proj_ind = component_observed; proj_npars = 0; proj_arg =
    0 }, [], [], Sort.type0, c)

(** val component_irrelevant_name : aname **)

let component_irrelevant_name =
  { binder_name = Rocq_nAnon; binder_relevance = Irrelevant }

(** val component_sunit : inductive **)

let component_sunit =
  { inductive_mind = ((MPfile []), (String.String (Rocq_x43, (String.String
    (Rocq_x6f, (String.String (Rocq_x6d, (String.String (Rocq_x70,
    (String.String (Rocq_x6f, (String.String (Rocq_x6e, (String.String
    (Rocq_x65, (String.String (Rocq_x6e, (String.String (Rocq_x74,
    (String.String (Rocq_x53, (String.String (Rocq_x55, (String.String
    (Rocq_x6e, (String.String (Rocq_x69, (String.String (Rocq_x74,
    String.EmptyString))))))))))))))))))))))))))))); inductive_ind = 0 }

(** val component_U : term **)

let component_U =
  Rocq_tInd (component_sunit, [], [])

(** val component_byproof : inductive **)

let component_byproof =
  { inductive_mind = ((MPfile []), (String.String (Rocq_x43, (String.String
    (Rocq_x6f, (String.String (Rocq_x6d, (String.String (Rocq_x70,
    (String.String (Rocq_x6f, (String.String (Rocq_x6e, (String.String
    (Rocq_x65, (String.String (Rocq_x6e, (String.String (Rocq_x74,
    (String.String (Rocq_x42, (String.String (Rocq_x79, (String.String
    (Rocq_x50, (String.String (Rocq_x72, (String.String (Rocq_x6f,
    (String.String (Rocq_x6f, (String.String (Rocq_x66,
    String.EmptyString))))))))))))))))))))))))))))))))); inductive_ind = 0 }

(** val component_singleton_env : PCUICEnvironment.global_env_ext **)

let component_singleton_env =
  PCUICEnvironment.empty_ext
    (Obj.magic { PE.universes = ContextSet.empty; PE.declarations =
      (app ((component_byproof.inductive_mind,
        (Obj.magic (PCUICEnvironment.InductiveDecl
          (component_block { PE.ind_name = (String.String (Rocq_x43,
            (String.String (Rocq_x6f, (String.String (Rocq_x6d,
            (String.String (Rocq_x70, (String.String (Rocq_x6f,
            (String.String (Rocq_x6e, (String.String (Rocq_x65,
            (String.String (Rocq_x6e, (String.String (Rocq_x74,
            (String.String (Rocq_x42, (String.String (Rocq_x79,
            (String.String (Rocq_x50, (String.String (Rocq_x72,
            (String.String (Rocq_x6f, (String.String (Rocq_x6f,
            (String.String (Rocq_x66,
            String.EmptyString))))))))))))))))))))))))))))))));
            PE.ind_indices =
            ((PCUICEnvironment.vass component_irrelevant_name
               Sort.Rocq_sSProp component_U) :: []);
            PE.ind_sort = Sort.type0; PE.ind_type = (Rocq_tProd
            (component_irrelevant_name, Sort.Rocq_sSProp, Sort.type1,
            component_U, (Rocq_tSort Sort.type0))); PE.ind_type_sort =
            Sort.type1; PE.ind_kelim = (Some IntoAny); PE.ind_ctors = [];
            PE.ind_projs = []; PE.ind_relevance = Relevant })))) :: ((component_sunit.inductive_mind,
        (Obj.magic (PCUICEnvironment.InductiveDecl
          (component_block { PE.ind_name = (String.String (Rocq_x43,
            (String.String (Rocq_x6f, (String.String (Rocq_x6d,
            (String.String (Rocq_x70, (String.String (Rocq_x6f,
            (String.String (Rocq_x6e, (String.String (Rocq_x65,
            (String.String (Rocq_x6e, (String.String (Rocq_x74,
            (String.String (Rocq_x53, (String.String (Rocq_x55,
            (String.String (Rocq_x6e, (String.String (Rocq_x69,
            (String.String (Rocq_x74,
            String.EmptyString)))))))))))))))))))))))))))); PE.ind_indices =
            []; PE.ind_sort = Sort.Rocq_sSProp; PE.ind_type = (Rocq_tSort
            Sort.Rocq_sSProp); PE.ind_type_sort =
            (Sort.super Sort.Rocq_sSProp); PE.ind_kelim = (Some IntoAny);
            PE.ind_ctors = ({ PE.cstr_name = (String.String (Rocq_x75,
            (String.String (Rocq_x6e, (String.String (Rocq_x69,
            (String.String (Rocq_x74, String.EmptyString))))))));
            PE.cstr_args = []; PE.cstr_indices = []; PE.cstr_type =
            component_U; PE.cstr_arity = 0 } :: []); PE.ind_projs = [];
            PE.ind_relevance = Irrelevant })))) :: []))
        (Obj.magic PCUICEnvironment.declarations
          (PCUICEnvironment.fst_ctx component_env)));
      PE.retroknowledge = Environment.Retroknowledge.empty })

(** val component_singleton_case : term -> term -> term **)

let component_singleton_case result body =
  Rocq_tCase ({ ci_ind = component_sunit; ci_npar = 0; ci_relevance =
    Relevant },
    (Obj.magic { P.pparams = []; P.pindices = []; P.psort = Sort.type0;
      P.puinst = []; P.pcontext =
      ((PCUICEnvironment.vass component_irrelevant_name Sort.Rocq_sSProp
         component_U) :: []);
      P.preturn = result }),
    (Rocq_tRel 0), ((component_branch body) :: []))

(** val component_singleton_context : (Sort.t, term) context_decl list **)

let component_singleton_context =
  (PCUICEnvironment.vass component_irrelevant_name Sort.Rocq_sSProp
    component_U) :: []
