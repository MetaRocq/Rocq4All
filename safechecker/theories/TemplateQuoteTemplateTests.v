(** Quoting Rocq template-polymorphic inductives by translation.

    The quoter emits a Rocq template inductive as a universe-polymorphic
    cumulative block with one universe variable per template level, marked
    [Variance.Irrelevant] (or [Variance.Invariant] when the level occurs in a
    constructor argument, a constructor index or a projection type, which the
    irrelevant variance condition forbids), and gives every occurrence the
    instance Rocq's kernel computes from the sorts of the parameter arguments.
    These tests quote Rocq's [prod], [list], [option], [sum], [sigT], [eq] and
    local template inductives, check the variances and the decision
    [template_variance_okb], run the Template direct kernel checker on the
    quoted declarations, and show that an occurrence Rocq lowers to [Prop] is
    rejected by the quoter. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Environment.
From MetaRocq.Template Require Import Loader Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplateVariance.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateDirectInductiveCheck
  TemplateDirectKernelEnvironment TemplateDirectEnvCheck TemplateDirectDeclarationCheck
  TemplateDirectBlockConstructors TemplateConstructorReadback TemplateStagedEnvironment
  TemplateConversion TemplateConversionTwoContexts TemplateConversionBackend
  TemplateDirectPositivity TemplateDirectCheck TemplateDirectDeclarationTests
  TemplateDirectInductiveTests TemplateConversionTestFixtures PartialFixpointGraph
  TemplateDirectConversionModel TemplateDirectQuotTests.
From Partial Require Import Util Partial.

Set Default Goal Selector "!".

(** * The fixture *)

#[universes(template)] Inductive wrap (A : Type) : Type := mkw : A -> wrap A.
(** [wrap A] in a constructor argument carries the template level of [nest]
    in its instance, so that level is [Invariant]. *)
#[universes(template)] Inductive nest (A : Type) : Type := mkn : wrap A -> nest A.
#[universes(template), projections(primitive)] Record box (A : Type) : Type := { unbox : A }.
(** Two occurrences of [wrap] with different instances. *)
Definition both (A : Type) (x : wrap A) (y : wrap nat) : wrap A := x.

MetaRocq Quote Recursively Definition quoted :=
  (both, nest, box, list (list nat), sigT (fun n : nat => n = n), sum nat bool, option nat).

Definition quoted_decls := Eval vm_compute in Ast.Env.declarations (fst quoted).
Definition quoted_univs := Eval vm_compute in Ast.Env.universes (fst quoted).
Definition quoted_retro := Eval vm_compute in Ast.Env.retroknowledge (fst quoted).

Definition here name : kername := (MPfile ["TemplateQuoteTemplateTests"; "SafeChecker"; "MetaRocq"], name).
Definition corelib file name : kername := (MPfile [file; "Init"; "Corelib"], name).

Fixpoint decl_and_before (kn : kername) (l : Ast.Env.global_declarations)
  : option (Ast.Env.global_decl × Ast.Env.global_declarations) :=
  match l with
  | [] => None
  | (k, d) :: l => if eqb k kn then Some (d, l) else decl_and_before kn l
  end.

Definition block_variance (kn : kername) : option (option (list Variance.t) × bool) :=
  match decl_and_before kn quoted_decls with
  | Some (Ast.Env.InductiveDecl m, _) => Some (m.(Ast.Env.ind_variance), template_variance_okb m)
  | _ => None
  end.

(** * Variances, and the irrelevant variance condition *)

Example wrap_variance : block_variance (here "wrap") = Some (Some [Variance.Irrelevant], true).
Proof. vm_compute. reflexivity. Qed.
Example nest_variance : block_variance (here "nest") = Some (Some [Variance.Invariant], true).
Proof. vm_compute. reflexivity. Qed.
Example box_variance : block_variance (here "box") = Some (Some [Variance.Irrelevant], true).
Proof. vm_compute. reflexivity. Qed.
Example prod_variance :
  block_variance (corelib "Datatypes" "prod") = Some (Some [Variance.Irrelevant; Variance.Irrelevant], true).
Proof. vm_compute. reflexivity. Qed.
Example list_variance : block_variance (corelib "Datatypes" "list") = Some (Some [Variance.Irrelevant], true).
Proof. vm_compute. reflexivity. Qed.
Example option_variance : block_variance (corelib "Datatypes" "option") = Some (Some [Variance.Irrelevant], true).
Proof. vm_compute. reflexivity. Qed.
Example sum_variance :
  block_variance (corelib "Datatypes" "sum") = Some (Some [Variance.Irrelevant; Variance.Irrelevant], true).
Proof. vm_compute. reflexivity. Qed.
Example sigT_variance :
  block_variance (corelib "Specif" "sigT") = Some (Some [Variance.Irrelevant; Variance.Irrelevant], true).
Proof. vm_compute. reflexivity. Qed.
(** [eq] is template in its type parameter and concludes in [Prop]. *)
Example eq_variance : block_variance (corelib "Logic" "eq") = Some (Some [Variance.Irrelevant], true).
Proof. vm_compute. reflexivity. Qed.
(** A non-template block is unchanged. *)
Example nat_variance : block_variance (corelib "Datatypes" "nat") = Some (None, true).
Proof. vm_compute. reflexivity. Qed.

(** * Occurrence instances *)

Definition lvl (l : Level.t) : Universe.t := Universe.make (LevelExpr.make l).

MetaRocq Quote Definition quoted_prod_nat := (prod nat nat).
Example prod_nat_instance :
  match quoted_prod_nat with tApp (tInd _ u) _ => Some u | _ => None end = Some [lvl Level.lzero; lvl Level.lzero].
Proof. vm_compute. reflexivity. Qed.

MetaRocq Quote Definition quoted_list_list := (list (list nat)).
Example list_list_instance :
  match quoted_list_list with tApp (tInd _ u) [tApp (tInd _ u') _] => Some (u, u') | _ => None end
  = Some ([lvl Level.lzero], [lvl Level.lzero]).
Proof. vm_compute. reflexivity. Qed.

(** Under a binder the instance is the binder's level, and [list A : Type@{max(Set,u)}]
    gives the outer occurrence an algebraic instance. *)
MetaRocq Quote Definition quoted_list_fun := (fun A : Type => list (list A)).
Example list_fun_instances :
  match quoted_list_fun with
  | tLambda _ (tSort (sType s)) (tApp (tInd _ [u]) [tApp (tInd _ [u']) _]) =>
      Universe.eqb u' s && Universe.eqb u (Universe.sup (lvl Level.lzero) s)
  | _ => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

(** [both] mentions [wrap] at its binder's level and at [Set]. *)
Example both_instances :
  match decl_and_before (here "both") quoted_decls with
  | Some (Ast.Env.ConstantDecl {| Ast.Env.cst_body := Some
      (tLambda _ (tSort (sType s)) (tLambda _ (tApp (tInd _ [u]) _) (tLambda _ (tApp (tInd _ [u']) _) _))) |}, _) =>
      Universe.eqb u s && Universe.eqb u' (lvl Level.lzero)
  | _ => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

(** A case on a template inductive carries the instance of its parameters. *)
MetaRocq Quote Definition quoted_fst := (fun p : nat * bool => match p with (a, _) => a end).
Example fst_case_instance :
  match quoted_fst with tLambda _ _ (tCase _ p _ _) => Some p.(puinst) | _ => None end
  = Some [lvl Level.lzero; lvl Level.lzero].
Proof. vm_compute. reflexivity. Qed.

(** * Prop lowering

    Rocq types [prod True True] in [Prop]; no universe instance of the
    translated [prod] expresses this, and the quoter rejects the occurrence
    (specialised copies at [Prop] are not implemented). *)

Check (prod True True : Prop).
Fail MetaRocq Quote Definition quoted_prod_true := (prod True True).
Check (mkw True I : wrap True).
Fail MetaRocq Quote Definition quoted_mkw_true := (mkw True I).
(** One relevant parameter is enough: [prod nat True : Set] is not lowered. *)
MetaRocq Quote Definition quoted_prod_nat_true := (prod nat True).

(** * The Template direct kernel checker accepts the quoted declarations

    Each declaration is quoted on its own (small universe set) and checked
    in the environment of the declarations it depends on.  [wrap] has an
    [Irrelevant] template level, [nest] an [Invariant] one, and [both] uses
    [wrap] at two different instances.  ([prod] and [list] are accepted as
    well but take minutes each, so they are not part of the build.) *)

Definition dummy_decl : Ast.Env.global_decl :=
  Ast.Env.InductiveDecl (Ast.Env.Build_mutual_inductive_body Finite 0 [] [] Monomorphic_ctx None).

MetaRocq Quote Recursively Definition q_wrap := wrap.
Definition wrap_univs := Ast.Env.universes (fst q_wrap).
Definition wrap_retro := Ast.Env.retroknowledge (fst q_wrap).
Definition wrap_split := Eval vm_compute in decl_and_before (here "wrap") (Ast.Env.declarations (fst q_wrap)).
Definition wrap_decl := Eval vm_compute in option_get dummy_decl (option_map fst wrap_split).
Definition wrap_before := Eval vm_compute in option_get [] (option_map snd wrap_split).
Example wrap_accepted :
  direct_global_declaration true quot_test_guard quot_test_worker wrap_univs wrap_retro
    wrap_before (here "wrap") wrap_decl ↦ Some wrap_decl.
Proof. quot_step. Qed.
MetaRocq Quote Recursively Definition q_nest := nest.
Definition nest_univs := Ast.Env.universes (fst q_nest).
Definition nest_retro := Ast.Env.retroknowledge (fst q_nest).
Definition nest_split := Eval vm_compute in decl_and_before (here "nest") (Ast.Env.declarations (fst q_nest)).
Definition nest_decl := Eval vm_compute in option_get dummy_decl (option_map fst nest_split).
Definition nest_before := Eval vm_compute in option_get [] (option_map snd nest_split).
Example nest_accepted :
  direct_global_declaration true quot_test_guard quot_test_worker nest_univs nest_retro
    nest_before (here "nest") nest_decl ↦ Some nest_decl.
Proof. quot_step. Qed.
MetaRocq Quote Recursively Definition q_both := both.
Definition both_univs := Ast.Env.universes (fst q_both).
Definition both_retro := Ast.Env.retroknowledge (fst q_both).
Definition both_split := Eval vm_compute in decl_and_before (here "both") (Ast.Env.declarations (fst q_both)).
Definition both_decl := Eval vm_compute in option_get dummy_decl (option_map fst both_split).
Definition both_before := Eval vm_compute in option_get [] (option_map snd both_split).
Example both_accepted :
  direct_global_declaration true quot_test_guard quot_test_worker both_univs both_retro
    both_before (here "both") both_decl ↦ Some both_decl.
Proof. quot_step. Qed.
