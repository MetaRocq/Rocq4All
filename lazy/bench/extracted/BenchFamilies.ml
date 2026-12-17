open BasicAst
open BenchProblems
open Byte
open Datatypes
open Kernames
open PCUICAst
open PCUICComponentRefutationTests
open PCUICNormalizationTests
open PCUICToTemplate
open Universes0
open Bytestring

(** val benchmark_other_name : aname **)

let benchmark_other_name =
  { binder_name = (Rocq_nNamed (String.String (Rocq_x61, (String.String
    (Rocq_x72, (String.String (Rocq_x67, (String.String (Rocq_x75,
    (String.String (Rocq_x6d, (String.String (Rocq_x65, (String.String
    (Rocq_x6e, (String.String (Rocq_x74, String.EmptyString)))))))))))))))));
    binder_relevance = Relevant }

(** val benchmark_function_type : int -> term **)

let rec benchmark_function_type n =
  (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
    (fun _ -> component_B)
    (fun n0 -> Rocq_tProd (component_name, Sort.type0, Sort.type0,
    component_B, (benchmark_function_type n0)))
    n

(** val benchmark_applications : int -> aname -> term -> term **)

let rec benchmark_applications n na f =
  (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
    (fun _ -> f)
    (fun n0 ->
    benchmark_applications n0 na (Rocq_tApp (na, Sort.type0, Sort.type0,
      component_B, (benchmark_function_type n0), f, component_false)))
    n

(** val benchmark_products : int -> term -> term **)

let rec benchmark_products n leaf =
  (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
    (fun _ -> leaf)
    (fun n0 -> Rocq_tProd (component_name, Sort.type0, Sort.type0,
    component_B, (benchmark_products n0 leaf)))
    n

(** val benchmark_guarded_fix : int -> term **)

let rec benchmark_guarded_fix n =
  (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
    (fun _ -> component_singleton_case component_B component_true)
    (fun n0 ->
    component_fix_apply (component_fix_block component_true)
      (benchmark_guarded_fix n0))
    n

(** val benchmark_tail : int -> term -> term **)

let rec benchmark_tail n t0 =
  (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
    (fun _ -> t0)
    (fun n0 -> Rocq_tProj ({ proj_ind = component_observed; proj_npars = 0;
    proj_arg = (Stdlib.Int.succ 0) }, [], [], Sort.type0,
    (benchmark_tail n0 t0)))
    n

(** val benchmark_beta : int -> term **)

let rec benchmark_beta n =
  (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
    (fun _ -> norm_true)
    (fun n0 -> Rocq_tApp (norm_name, Sort.type0, Sort.type0, norm_B, norm_B,
    norm_identity, (benchmark_beta n0)))
    n

(** val decls : PCUICEnvironment.global_env_ext -> E.global_declarations **)

let decls _UU03a3_ =
  match trans_global_decls
          (Obj.magic PCUICEnvironment.declarations (fst _UU03a3_)) with
  | Some d -> Obj.magic d
  | None -> []

(** val family_problem :
    PCUICEnvironment.global_env_ext -> PE.context -> P.term -> Sort.t ->
    P.term -> P.term -> bool -> problem **)

let family_problem _UU03a3_ _UU0393_ a s t0 u expect =
  { pb_env = (decls _UU03a3_); pb_ctx = (trans_local _UU0393_); pb_type =
    (Obj.magic trans a); pb_sort = s; pb_left = (Obj.magic trans t0);
    pb_right = (Obj.magic trans u); pb_expect = (Some expect); pb_fuel =
    None }

(** val applications : int -> problem **)

let applications n =
  family_problem component_env
    ((PCUICEnvironment.vass component_name Sort.type0
       (benchmark_function_type n)) :: [])
    (Obj.magic component_B) Sort.type0
    (Obj.magic benchmark_applications n component_name (Rocq_tRel 0))
    (Obj.magic benchmark_applications n benchmark_other_name (Rocq_tRel 0))
    true

(** val product_refutation : int -> problem **)

let product_refutation n =
  family_problem component_env [] (Obj.magic (Rocq_tSort Sort.type0))
    (Sort.super Sort.type0) (Obj.magic benchmark_products n component_B)
    (Obj.magic benchmark_products n component_function_type) false

(** val guarded_fix : int -> problem **)

let guarded_fix n =
  family_problem component_singleton_env component_singleton_context
    (Obj.magic component_B) Sort.type0 (Obj.magic benchmark_guarded_fix n)
    (Obj.magic component_true) true

(** val cofix_observations : int -> problem **)

let cofix_observations n =
  family_problem component_observed_env [] (Obj.magic component_B) Sort.type0
    (Obj.magic component_observe
      (benchmark_tail n (Rocq_tCoFix
        ((component_observed_cofix component_true), 0))))
    (Obj.magic component_true) true

(** val beta_chain : int -> problem **)

let beta_chain n =
  family_problem norm_environment [] (Obj.magic norm_B) Sort.type0
    (Obj.magic benchmark_beta n) (Obj.magic norm_true) true

(** val family_rows : (String.t * problem) list **)

let family_rows =
  ((String.String (Rocq_x61, (String.String (Rocq_x70, (String.String
    (Rocq_x70, (String.String (Rocq_x6c, (String.String (Rocq_x69,
    (String.String (Rocq_x63, (String.String (Rocq_x61, (String.String
    (Rocq_x74, (String.String (Rocq_x69, (String.String (Rocq_x6f,
    (String.String (Rocq_x6e, (String.String (Rocq_x73, (String.String
    (Rocq_x5f, (String.String (Rocq_x38,
    String.EmptyString)))))))))))))))))))))))))))),
    (applications (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ 0)))))))))) :: (((String.String
    (Rocq_x61, (String.String (Rocq_x70, (String.String (Rocq_x70,
    (String.String (Rocq_x6c, (String.String (Rocq_x69, (String.String
    (Rocq_x63, (String.String (Rocq_x61, (String.String (Rocq_x74,
    (String.String (Rocq_x69, (String.String (Rocq_x6f, (String.String
    (Rocq_x6e, (String.String (Rocq_x73, (String.String (Rocq_x5f,
    (String.String (Rocq_x31, (String.String (Rocq_x36,
    String.EmptyString)))))))))))))))))))))))))))))),
    (applications (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ 0)))))))))))))))))) :: (((String.String
    (Rocq_x61, (String.String (Rocq_x70, (String.String (Rocq_x70,
    (String.String (Rocq_x6c, (String.String (Rocq_x69, (String.String
    (Rocq_x63, (String.String (Rocq_x61, (String.String (Rocq_x74,
    (String.String (Rocq_x69, (String.String (Rocq_x6f, (String.String
    (Rocq_x6e, (String.String (Rocq_x73, (String.String (Rocq_x5f,
    (String.String (Rocq_x33, (String.String (Rocq_x32,
    String.EmptyString)))))))))))))))))))))))))))))),
    (applications (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ 0)))))))))))))))))))))))))))))))))) :: (((String.String
    (Rocq_x61, (String.String (Rocq_x70, (String.String (Rocq_x70,
    (String.String (Rocq_x6c, (String.String (Rocq_x69, (String.String
    (Rocq_x63, (String.String (Rocq_x61, (String.String (Rocq_x74,
    (String.String (Rocq_x69, (String.String (Rocq_x6f, (String.String
    (Rocq_x6e, (String.String (Rocq_x73, (String.String (Rocq_x5f,
    (String.String (Rocq_x36, (String.String (Rocq_x34,
    String.EmptyString)))))))))))))))))))))))))))))),
    (applications (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ
      0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) :: (((String.String
    (Rocq_x70, (String.String (Rocq_x72, (String.String (Rocq_x6f,
    (String.String (Rocq_x64, (String.String (Rocq_x75, (String.String
    (Rocq_x63, (String.String (Rocq_x74, (String.String (Rocq_x5f,
    (String.String (Rocq_x72, (String.String (Rocq_x65, (String.String
    (Rocq_x66, (String.String (Rocq_x75, (String.String (Rocq_x74,
    (String.String (Rocq_x61, (String.String (Rocq_x74, (String.String
    (Rocq_x69, (String.String (Rocq_x6f, (String.String (Rocq_x6e,
    (String.String (Rocq_x5f, (String.String (Rocq_x31, (String.String
    (Rocq_x36, String.EmptyString)))))))))))))))))))))))))))))))))))))))))),
    (product_refutation (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ 0)))))))))))))))))) :: (((String.String
    (Rocq_x70, (String.String (Rocq_x72, (String.String (Rocq_x6f,
    (String.String (Rocq_x64, (String.String (Rocq_x75, (String.String
    (Rocq_x63, (String.String (Rocq_x74, (String.String (Rocq_x5f,
    (String.String (Rocq_x72, (String.String (Rocq_x65, (String.String
    (Rocq_x66, (String.String (Rocq_x75, (String.String (Rocq_x74,
    (String.String (Rocq_x61, (String.String (Rocq_x74, (String.String
    (Rocq_x69, (String.String (Rocq_x6f, (String.String (Rocq_x6e,
    (String.String (Rocq_x5f, (String.String (Rocq_x33, (String.String
    (Rocq_x32, String.EmptyString)))))))))))))))))))))))))))))))))))))))))),
    (product_refutation (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ 0)))))))))))))))))))))))))))))))))) :: (((String.String
    (Rocq_x70, (String.String (Rocq_x72, (String.String (Rocq_x6f,
    (String.String (Rocq_x64, (String.String (Rocq_x75, (String.String
    (Rocq_x63, (String.String (Rocq_x74, (String.String (Rocq_x5f,
    (String.String (Rocq_x72, (String.String (Rocq_x65, (String.String
    (Rocq_x66, (String.String (Rocq_x75, (String.String (Rocq_x74,
    (String.String (Rocq_x61, (String.String (Rocq_x74, (String.String
    (Rocq_x69, (String.String (Rocq_x6f, (String.String (Rocq_x6e,
    (String.String (Rocq_x5f, (String.String (Rocq_x36, (String.String
    (Rocq_x34, String.EmptyString)))))))))))))))))))))))))))))))))))))))))),
    (product_refutation (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ
      0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) :: (((String.String
    (Rocq_x67, (String.String (Rocq_x75, (String.String (Rocq_x61,
    (String.String (Rocq_x72, (String.String (Rocq_x64, (String.String
    (Rocq_x65, (String.String (Rocq_x64, (String.String (Rocq_x5f,
    (String.String (Rocq_x66, (String.String (Rocq_x69, (String.String
    (Rocq_x78, (String.String (Rocq_x5f, (String.String (Rocq_x38,
    String.EmptyString)))))))))))))))))))))))))),
    (guarded_fix (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ 0)))))))))) :: (((String.String
    (Rocq_x67, (String.String (Rocq_x75, (String.String (Rocq_x61,
    (String.String (Rocq_x72, (String.String (Rocq_x64, (String.String
    (Rocq_x65, (String.String (Rocq_x64, (String.String (Rocq_x5f,
    (String.String (Rocq_x66, (String.String (Rocq_x69, (String.String
    (Rocq_x78, (String.String (Rocq_x5f, (String.String (Rocq_x31,
    (String.String (Rocq_x36, String.EmptyString)))))))))))))))))))))))))))),
    (guarded_fix (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ 0)))))))))))))))))) :: (((String.String
    (Rocq_x67, (String.String (Rocq_x75, (String.String (Rocq_x61,
    (String.String (Rocq_x72, (String.String (Rocq_x64, (String.String
    (Rocq_x65, (String.String (Rocq_x64, (String.String (Rocq_x5f,
    (String.String (Rocq_x66, (String.String (Rocq_x69, (String.String
    (Rocq_x78, (String.String (Rocq_x5f, (String.String (Rocq_x33,
    (String.String (Rocq_x32, String.EmptyString)))))))))))))))))))))))))))),
    (guarded_fix (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ 0)))))))))))))))))))))))))))))))))) :: (((String.String
    (Rocq_x63, (String.String (Rocq_x6f, (String.String (Rocq_x66,
    (String.String (Rocq_x69, (String.String (Rocq_x78, (String.String
    (Rocq_x5f, (String.String (Rocq_x6f, (String.String (Rocq_x62,
    (String.String (Rocq_x73, (String.String (Rocq_x65, (String.String
    (Rocq_x72, (String.String (Rocq_x76, (String.String (Rocq_x61,
    (String.String (Rocq_x74, (String.String (Rocq_x69, (String.String
    (Rocq_x6f, (String.String (Rocq_x6e, (String.String (Rocq_x73,
    (String.String (Rocq_x5f, (String.String (Rocq_x38,
    String.EmptyString)))))))))))))))))))))))))))))))))))))))),
    (cofix_observations (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ 0)))))))))) :: (((String.String
    (Rocq_x63, (String.String (Rocq_x6f, (String.String (Rocq_x66,
    (String.String (Rocq_x69, (String.String (Rocq_x78, (String.String
    (Rocq_x5f, (String.String (Rocq_x6f, (String.String (Rocq_x62,
    (String.String (Rocq_x73, (String.String (Rocq_x65, (String.String
    (Rocq_x72, (String.String (Rocq_x76, (String.String (Rocq_x61,
    (String.String (Rocq_x74, (String.String (Rocq_x69, (String.String
    (Rocq_x6f, (String.String (Rocq_x6e, (String.String (Rocq_x73,
    (String.String (Rocq_x5f, (String.String (Rocq_x31, (String.String
    (Rocq_x36, String.EmptyString)))))))))))))))))))))))))))))))))))))))))),
    (cofix_observations (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ 0)))))))))))))))))) :: (((String.String
    (Rocq_x63, (String.String (Rocq_x6f, (String.String (Rocq_x66,
    (String.String (Rocq_x69, (String.String (Rocq_x78, (String.String
    (Rocq_x5f, (String.String (Rocq_x6f, (String.String (Rocq_x62,
    (String.String (Rocq_x73, (String.String (Rocq_x65, (String.String
    (Rocq_x72, (String.String (Rocq_x76, (String.String (Rocq_x61,
    (String.String (Rocq_x74, (String.String (Rocq_x69, (String.String
    (Rocq_x6f, (String.String (Rocq_x6e, (String.String (Rocq_x73,
    (String.String (Rocq_x5f, (String.String (Rocq_x33, (String.String
    (Rocq_x32, String.EmptyString)))))))))))))))))))))))))))))))))))))))))),
    (cofix_observations (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ 0)))))))))))))))))))))))))))))))))) :: (((String.String
    (Rocq_x62, (String.String (Rocq_x65, (String.String (Rocq_x74,
    (String.String (Rocq_x61, (String.String (Rocq_x5f, (String.String
    (Rocq_x38, String.EmptyString)))))))))))),
    (beta_chain (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ 0)))))))))) :: (((String.String
    (Rocq_x62, (String.String (Rocq_x65, (String.String (Rocq_x74,
    (String.String (Rocq_x61, (String.String (Rocq_x5f, (String.String
    (Rocq_x31, (String.String (Rocq_x36, String.EmptyString)))))))))))))),
    (beta_chain (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ 0)))))))))))))))))) :: (((String.String
    (Rocq_x62, (String.String (Rocq_x65, (String.String (Rocq_x74,
    (String.String (Rocq_x61, (String.String (Rocq_x5f, (String.String
    (Rocq_x33, (String.String (Rocq_x32, String.EmptyString)))))))))))))),
    (beta_chain (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ 0)))))))))))))))))))))))))))))))))) :: (((String.String
    (Rocq_x62, (String.String (Rocq_x65, (String.String (Rocq_x74,
    (String.String (Rocq_x61, (String.String (Rocq_x5f, (String.String
    (Rocq_x36, (String.String (Rocq_x34, String.EmptyString)))))))))))))),
    (beta_chain (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ
      0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) :: []))))))))))))))))
