open Ast0
open AstUtils
open BenchFamilies
open BenchProblems
open BenchRows
open BenchV4Block
open Byte
open Datatypes
open ILLazyMachine
open LazyEngine
open List0
open TemplateBasicAst
open TemplateConversion
open TemplateConversionEngine
open Universes0
open ValueDriver
open ValueDriverEager
open ValueDriverLazy
open ValueEager
open ValueElaboration
open ValueEngine
open ValueEngineView
open ValueLazy
open Bytestring

(** val universes : template_universe_comparison **)

let universes =
  template_exact_universes

(** val lazy_engine :
    int -> BenchProblems.E.global_declarations -> BenchProblems.E.context ->
    BenchProblems.T.term -> BenchProblems.T.term option **)

let lazy_engine n _UU03a3_ _UU0393_ t0 =
  Obj.magic reduce n _UU03a3_ _UU0393_ t0

(** val old_engine :
    int -> BenchProblems.E.global_declarations -> BenchProblems.E.context ->
    BenchProblems.T.term -> BenchProblems.T.term option **)

let old_engine n _UU03a3_ =
  Obj.magic template_whnf _UU03a3_ universes n

(** val run_old : problem -> int -> bool option **)

let run_old p fuel =
  template_compare (Obj.magic p.pb_env) universes fuel p.pb_ctx
    (Obj.magic p.pb_type) p.pb_sort (Obj.magic p.pb_left)
    (Obj.magic p.pb_right)

(** val run_engine :
    (int -> BenchProblems.E.global_declarations -> BenchProblems.E.context ->
    BenchProblems.T.term -> BenchProblems.T.term option) -> problem -> int ->
    bool option **)

let run_engine engine p fuel =
  engine_compare (Obj.magic engine) (Obj.magic p.pb_env) universes fuel
    p.pb_ctx (Obj.magic p.pb_type) p.pb_sort (Obj.magic p.pb_left)
    (Obj.magic p.pb_right)

(** val run_value : bool -> problem -> int -> bool option **)

let run_value eager p fuel =
  value_compare eager (Obj.magic p.pb_env) universes fuel p.pb_ctx
    (Obj.magic p.pb_type) p.pb_sort (Obj.magic p.pb_left)
    (Obj.magic p.pb_right)

(** val run_v4 : int -> problem -> int -> bool option **)

let run_v4 mode p fuel =
  (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
    (fun _ ->
    Obj.magic VL.value_compare p.pb_env universes v4_kernel_oracle fuel
      p.pb_ctx p.pb_type p.pb_sort p.pb_left p.pb_right)
    (fun n ->
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ ->
      Obj.magic VE.value_compare p.pb_env universes v4_kernel_oracle fuel
        p.pb_ctx p.pb_type p.pb_sort p.pb_left p.pb_right)
      (fun n0 ->
      (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
        (fun _ ->
        Obj.magic VO.value_compare p.pb_env universes v4_kernel_oracle fuel
          p.pb_ctx p.pb_type p.pb_sort p.pb_left p.pb_right)
        (fun n1 ->
        (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
          (fun _ ->
          Obj.magic VOL.value_compare p.pb_env universes v4_kernel_oracle
            fuel p.pb_ctx p.pb_type p.pb_sort p.pb_left p.pb_right)
          (fun n2 ->
          (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
            (fun _ ->
            Obj.magic VOZ.value_compare p.pb_env universes v4_kernel_oracle
              fuel p.pb_ctx p.pb_type p.pb_sort p.pb_left p.pb_right)
            (fun _ ->
            Obj.magic VNL.value_compare p.pb_env universes v4_kernel_oracle
              fuel p.pb_ctx p.pb_type p.pb_sort p.pb_left p.pb_right)
            n2)
          n1)
        n0)
      n)
    mode

(** val v4_load_p : int -> problem -> int -> (vprog * tvalue list) option **)

let v4_load_p mode p fuel =
  (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
    (fun _ ->
    Obj.magic LazyValueOps.load fuel p.pb_env p.pb_ctx
      (VL.value_goals p.pb_ctx (Obj.magic p.pb_type) (Obj.magic p.pb_left)
        (Obj.magic p.pb_right)))
    (fun n ->
    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
      (fun _ ->
      Obj.magic EagerValueOps.load fuel p.pb_env p.pb_ctx
        (VL.value_goals p.pb_ctx (Obj.magic p.pb_type) (Obj.magic p.pb_left)
          (Obj.magic p.pb_right)))
      (fun _ ->
      Obj.magic LazyValueOps.load fuel p.pb_env p.pb_ctx
        (VL.value_goals p.pb_ctx (Obj.magic p.pb_type) (Obj.magic p.pb_left)
          (Obj.magic p.pb_right)))
      n)
    mode

(** val v4_run_p :
    int -> problem -> int -> (vprog * tvalue list) -> bool option **)

let v4_run_p mode p fuel = function
| (p0, l0) ->
  (match l0 with
   | [] -> None
   | vA :: l1 ->
     (match l1 with
      | [] -> None
      | vt :: l2 ->
        (match l2 with
         | [] -> None
         | vu :: hyps ->
           ((fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
              (fun _ ->
              Obj.magic VL.vcompare p.pb_env universes v4_kernel_oracle p0
                fuel hyps vA p.pb_sort vt vu)
              (fun n ->
              (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
                (fun _ ->
                Obj.magic VE.vcompare p.pb_env universes v4_kernel_oracle p0
                  fuel hyps vA p.pb_sort vt vu)
                (fun n0 ->
                (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
                  (fun _ ->
                  Obj.magic VO.vcompare p.pb_env universes v4_kernel_oracle
                    p0 fuel hyps vA p.pb_sort vt vu)
                  (fun n1 ->
                  (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
                    (fun _ ->
                    Obj.magic VOL.vcompare p.pb_env universes
                      v4_kernel_oracle p0 fuel hyps vA p.pb_sort vt vu)
                    (fun n2 ->
                    (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
                      (fun _ ->
                      Obj.magic VOZ.vcompare p.pb_env universes
                        v4_kernel_oracle p0 fuel hyps vA p.pb_sort vt vu)
                      (fun _ ->
                      Obj.magic VNL.vcompare p.pb_env universes
                        v4_kernel_oracle p0 fuel hyps vA p.pb_sort vt vu)
                      n2)
                    n1)
                  n0)
                n)
              mode))))

(** val run_vb : int -> problem -> int -> bool option **)

let run_vb mode p fuel =
  (fun fO fS n -> if n=0 then (fO[@inlined]) () else (fS[@inlined]) (n-1))
    (fun _ ->
    Obj.magic BL.value_compare p.pb_env universes kernel_oracle fuel p.pb_ctx
      p.pb_type p.pb_sort p.pb_left p.pb_right)
    (fun _ ->
    Obj.magic BE.value_compare p.pb_env universes kernel_oracle fuel p.pb_ctx
      p.pb_type p.pb_sort p.pb_left p.pb_right)
    mode

(** val vb_goals : problem -> BenchProblems.T.term list **)

let vb_goals p =
  Obj.magic BL.value_goals p.pb_ctx p.pb_type p.pb_left p.pb_right

(** val vb_load_lazy :
    problem -> int -> (LazyValueOperations.prog * LazyValueOperations.value
    list) option **)

let vb_load_lazy p fuel =
  LazyValueOperations.load fuel (Obj.magic p.pb_env) p.pb_ctx
    (Obj.magic vb_goals p)

(** val vb_run_lazy :
    problem -> int -> (LazyValueOperations.prog * LazyValueOperations.value
    list) -> bool option **)

let vb_run_lazy p fuel = function
| (p0, y) ->
  (match y with
   | [] -> None
   | vA :: l0 ->
     (match l0 with
      | [] -> None
      | vt :: l1 ->
        (match l1 with
         | [] -> None
         | vu :: hyps ->
           BL.vcompare (Obj.magic p.pb_env) universes kernel_oracle p0 fuel
             hyps vA p.pb_sort vt vu)))

(** val vb_load_eager :
    problem -> int -> (EagerValueOperations.prog * EagerValueOperations.value
    list) option **)

let vb_load_eager p fuel =
  EagerValueOperations.load fuel (Obj.magic p.pb_env) p.pb_ctx
    (Obj.magic vb_goals p)

(** val vb_run_eager :
    problem -> int -> (EagerValueOperations.prog * EagerValueOperations.value
    list) -> bool option **)

let vb_run_eager p fuel = function
| (p0, y) ->
  (match y with
   | [] -> None
   | vA :: l0 ->
     (match l0 with
      | [] -> None
      | vt :: l1 ->
        (match l1 with
         | [] -> None
         | vu :: hyps ->
           BE.vcompare (Obj.magic p.pb_env) universes kernel_oracle p0 fuel
             hyps vA p.pb_sort vt vu)))

(** val value_pre : problem -> int -> bool option **)

let value_pre p fuel =
  if TemplateSyntacticComparison.template_syntax_equal fuel
       (Obj.magic p.pb_left) (Obj.magic p.pb_right)
  then Some true
  else if Sort.is_sprop p.pb_sort then Some true else None

(** val value_load_p :
    bool -> problem -> int -> (vprog * tvalue list) option **)

let value_load_p eager p fuel =
  value_load eager fuel (Obj.magic p.pb_env) p.pb_ctx (Obj.magic p.pb_type)
    (Obj.magic p.pb_left) (Obj.magic p.pb_right)

(** val value_run_p :
    problem -> int -> (vprog * tvalue list) -> bool option **)

let value_run_p p fuel l =
  value_run universes fuel p.pb_sort l

(** val whnf_shape :
    BenchProblems.E.context -> BenchProblems.T.term -> bool **)

let whnf_shape _UU0393_ t0 =
  let (h, args) = decompose_app (Obj.magic t0) in
  (match h with
   | Rocq_tRel k ->
     (match nth_error _UU0393_ k with
      | Some d -> (match d.decl_body with
                   | Some _ -> false
                   | None -> true)
      | None -> false)
   | Rocq_tSort _ -> true
   | Rocq_tProd (_, _, _) -> (match args with
                              | [] -> true
                              | _ :: _ -> false)
   | Rocq_tLambda (_, _, _) -> (match args with
                                | [] -> true
                                | _ :: _ -> false)
   | Rocq_tInd (_, _) -> true
   | Rocq_tConstruct (_, _, _) -> true
   | _ -> false)

(** val skip_engine :
    (int -> BenchProblems.E.global_declarations -> BenchProblems.E.context ->
    BenchProblems.T.term -> BenchProblems.T.term option) -> int ->
    BenchProblems.E.global_declarations -> BenchProblems.E.context ->
    BenchProblems.T.term -> BenchProblems.T.term option **)

let skip_engine engine n _UU03a3_ _UU0393_ t0 =
  if whnf_shape _UU0393_ t0 then Some t0 else engine n _UU03a3_ _UU0393_ t0

(** val var_pair : problem **)

let var_pair =
  { pb_env = row_mul30.pb_env; pb_ctx = []; pb_type = row_mul30.pb_type;
    pb_sort = Sort.type0; pb_left = (BenchProblems.T.Rocq_tVar (String.String
    (Rocq_x78, String.EmptyString))); pb_right = (BenchProblems.T.Rocq_tVar
    (String.String (Rocq_x79, String.EmptyString))); pb_expect = None;
    pb_fuel = None }

(** val fuel_exhausted : problem **)

let fuel_exhausted =
  { pb_env = row_mul100.pb_env; pb_ctx = []; pb_type = row_mul100.pb_type;
    pb_sort = Sort.type0; pb_left = row_mul100.pb_left; pb_right =
    row_mul100.pb_right; pb_expect = None; pb_fuel = (Some (Stdlib.Int.succ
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
    (Stdlib.Int.succ 0))))))))))))))))))))))))))))))))))))))))))))))))))) }

(** val all_rows : (String.t * problem) list **)

let all_rows =
  app family_rows
    (app quoted_rows (((String.String (Rocq_x75, (String.String (Rocq_x6e,
      (String.String (Rocq_x64, (String.String (Rocq_x65, (String.String
      (Rocq_x63, (String.String (Rocq_x69, (String.String (Rocq_x64,
      (String.String (Rocq_x65, (String.String (Rocq_x64, (String.String
      (Rocq_x5f, (String.String (Rocq_x76, (String.String (Rocq_x61,
      (String.String (Rocq_x72, String.EmptyString)))))))))))))))))))))))))),
      var_pair) :: (((String.String (Rocq_x75, (String.String (Rocq_x6e,
      (String.String (Rocq_x64, (String.String (Rocq_x65, (String.String
      (Rocq_x63, (String.String (Rocq_x69, (String.String (Rocq_x64,
      (String.String (Rocq_x65, (String.String (Rocq_x64, (String.String
      (Rocq_x5f, (String.String (Rocq_x66, (String.String (Rocq_x75,
      (String.String (Rocq_x65, (String.String (Rocq_x6c,
      String.EmptyString)))))))))))))))))))))))))))), fuel_exhausted) :: [])))
