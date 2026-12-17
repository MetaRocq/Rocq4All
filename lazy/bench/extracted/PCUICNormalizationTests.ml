open BasicAst
open Byte
open Kernames
open PCUICAst
open PCUICAstUtils
open PCUICToTemplate
open Universes0
open Bytestring

(** val norm_name : aname **)

let norm_name =
  { binder_name = Rocq_nAnon; binder_relevance = Relevant }

(** val norm_bool : inductive **)

let norm_bool =
  { inductive_mind = ((MPfile []), (String.String (Rocq_x4e, (String.String
    (Rocq_x6f, (String.String (Rocq_x72, (String.String (Rocq_x6d,
    (String.String (Rocq_x42, (String.String (Rocq_x6f, (String.String
    (Rocq_x6f, (String.String (Rocq_x6c, String.EmptyString)))))))))))))))));
    inductive_ind = 0 }

(** val norm_pair : inductive **)

let norm_pair =
  { inductive_mind = ((MPfile []), (String.String (Rocq_x4e, (String.String
    (Rocq_x6f, (String.String (Rocq_x72, (String.String (Rocq_x6d,
    (String.String (Rocq_x50, (String.String (Rocq_x61, (String.String
    (Rocq_x69, (String.String (Rocq_x72, String.EmptyString)))))))))))))))));
    inductive_ind = 0 }

(** val norm_stream : inductive **)

let norm_stream =
  { inductive_mind = ((MPfile []), (String.String (Rocq_x4e, (String.String
    (Rocq_x6f, (String.String (Rocq_x72, (String.String (Rocq_x6d,
    (String.String (Rocq_x53, (String.String (Rocq_x74, (String.String
    (Rocq_x72, (String.String (Rocq_x65, (String.String (Rocq_x61,
    (String.String (Rocq_x6d, String.EmptyString)))))))))))))))))))));
    inductive_ind = 0 }

(** val norm_B : term **)

let norm_B =
  Rocq_tInd (norm_bool, [], [])

(** val norm_P : term **)

let norm_P =
  Rocq_tInd (norm_pair, [], [])

(** val norm_S : term **)

let norm_S =
  Rocq_tInd (norm_stream, [], [])

(** val norm_true : term **)

let norm_true =
  Rocq_tConstruct (norm_bool, (Stdlib.Int.succ 0), [], [])

(** val norm_bool_constructor : ident -> PCUICEnvironment.constructor_body **)

let norm_bool_constructor name =
  Obj.magic { PE.cstr_name = name; PE.cstr_args = []; PE.cstr_indices = [];
    PE.cstr_type = norm_B; PE.cstr_arity = 0 }

(** val norm_pair_constructor : PCUICEnvironment.constructor_body **)

let norm_pair_constructor =
  Obj.magic { PE.cstr_name = (String.String (Rocq_x70, (String.String
    (Rocq_x61, (String.String (Rocq_x69, (String.String (Rocq_x72,
    String.EmptyString)))))))); PE.cstr_args =
    ((PCUICEnvironment.vass norm_name Sort.type0 norm_B) :: []);
    PE.cstr_indices = []; PE.cstr_type = (Rocq_tProd (norm_name, Sort.type0,
    Sort.type0, norm_B, norm_P)); PE.cstr_arity = (Stdlib.Int.succ 0) }

(** val norm_stream_constructor : PCUICEnvironment.constructor_body **)

let norm_stream_constructor =
  Obj.magic { PE.cstr_name = (String.String (Rocq_x6e, (String.String
    (Rocq_x65, (String.String (Rocq_x78, (String.String (Rocq_x74,
    String.EmptyString)))))))); PE.cstr_args =
    ((PCUICEnvironment.vass norm_name Sort.type0 norm_S) :: []);
    PE.cstr_indices = []; PE.cstr_type = (Rocq_tProd (norm_name, Sort.type0,
    Sort.type0, norm_S, norm_S)); PE.cstr_arity = (Stdlib.Int.succ 0) }

(** val norm_projection_body : PCUICEnvironment.projection_body **)

let norm_projection_body =
  Obj.magic { PE.proj_name = (String.String (Rocq_x66, (String.String
    (Rocq_x69, (String.String (Rocq_x65, (String.String (Rocq_x6c,
    (String.String (Rocq_x64, String.EmptyString))))))))));
    PE.proj_relevance = Relevant; PE.proj_type = norm_B; PE.proj_sort =
    Sort.type0 }

(** val norm_ind_body :
    ident -> PE.constructor_body list -> PE.projection_body list ->
    PCUICEnvironment.one_inductive_body **)

let norm_ind_body name ctors projections =
  Obj.magic { PE.ind_name = name; PE.ind_indices = []; PE.ind_sort =
    Sort.type0; PE.ind_type = (Rocq_tSort Sort.type0); PE.ind_type_sort =
    Sort.type1; PE.ind_kelim = (Some IntoAny); PE.ind_ctors = ctors;
    PE.ind_projs = projections; PE.ind_relevance = Relevant }

(** val norm_block :
    recursivity_kind -> PE.one_inductive_body ->
    PCUICEnvironment.mutual_inductive_body **)

let norm_block finite body =
  Obj.magic { PE.ind_finite = finite; PE.ind_npars = 0; PE.ind_params = [];
    PE.ind_bodies = (body :: []); PE.ind_universes = Monomorphic_ctx;
    PE.ind_variance = None }

(** val norm_environment : PCUICEnvironment.global_env_ext **)

let norm_environment =
  empty_ext
    (Obj.magic { PE.universes = ContextSet.empty; PE.declarations =
      ((norm_pair.inductive_mind,
      (Obj.magic (PCUICEnvironment.InductiveDecl
        (norm_block BiFinite
          (Obj.magic norm_ind_body (String.String (Rocq_x4e, (String.String
            (Rocq_x6f, (String.String (Rocq_x72, (String.String (Rocq_x6d,
            (String.String (Rocq_x50, (String.String (Rocq_x61,
            (String.String (Rocq_x69, (String.String (Rocq_x72,
            String.EmptyString))))))))))))))))
            ((Obj.magic norm_pair_constructor) :: [])
            ((Obj.magic norm_projection_body) :: [])))))) :: ((norm_bool.inductive_mind,
      (Obj.magic (PCUICEnvironment.InductiveDecl
        (norm_block Finite
          (Obj.magic norm_ind_body (String.String (Rocq_x4e, (String.String
            (Rocq_x6f, (String.String (Rocq_x72, (String.String (Rocq_x6d,
            (String.String (Rocq_x42, (String.String (Rocq_x6f,
            (String.String (Rocq_x6f, (String.String (Rocq_x6c,
            String.EmptyString))))))))))))))))
            ((Obj.magic norm_bool_constructor (String.String (Rocq_x66,
               (String.String (Rocq_x61, (String.String (Rocq_x6c,
               (String.String (Rocq_x73, (String.String (Rocq_x65,
               String.EmptyString))))))))))) :: ((Obj.magic
                                                   norm_bool_constructor
                                                   (String.String (Rocq_x74,
                                                   (String.String (Rocq_x72,
                                                   (String.String (Rocq_x75,
                                                   (String.String (Rocq_x65,
                                                   String.EmptyString))))))))) :: []))
            []))))) :: ((norm_stream.inductive_mind,
      (Obj.magic (PCUICEnvironment.InductiveDecl
        (norm_block CoFinite
          (Obj.magic norm_ind_body (String.String (Rocq_x4e, (String.String
            (Rocq_x6f, (String.String (Rocq_x72, (String.String (Rocq_x6d,
            (String.String (Rocq_x53, (String.String (Rocq_x74,
            (String.String (Rocq_x72, (String.String (Rocq_x65,
            (String.String (Rocq_x61, (String.String (Rocq_x6d,
            String.EmptyString))))))))))))))))))))
            ((Obj.magic norm_stream_constructor) :: []) []))))) :: [])));
      PE.retroknowledge = Environment.Retroknowledge.empty })

(** val norm_identity : term **)

let norm_identity =
  Rocq_tLambda (norm_name, Sort.type0, Sort.type0, norm_B, norm_B, (Rocq_tRel
    0))
