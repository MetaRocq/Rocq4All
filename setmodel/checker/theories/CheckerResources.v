(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes uGraph.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpec PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView TemplateAnnotationSearch
  TemplateEnvCheck TemplateIndCheck.
From MetaRocq.Template Require Ast.
From MetaRocq.PCUIC Require PCUICGuardCheckingCorrect.
Import PCUICGuardCheckingCorrect.GuardCheckingInstances.

(** * Running the checker on quoted Rocq code in [Prop] mode

    Two pieces of harness, neither used by the consistency theorem
    ([CheckedConsistency.v] is about every [elaboration_resources]):

    - [quoted_prop_resources]: [TemplateQuoteCheck.quoted_resources] is at
      [sprop_checker_flags], where [Prop] is not a well-formed sort, so a
      quoted Rocq development using [Prop] is rejected.  This is the same
      record at [prop_checker_flags], with the same three metatheoretic
      hypotheses restated there and the guard decided by [guard_dec].
    - [declare_levels]: the quoter leaves out of an environment's universe
      set the level of an inductive's sort when it occurs in no constructor
      type, and template-polymorphic levels.  [declare_levels] adds every
      global level occurring in the declarations, with no constraints. *)

(** ** Prop-mode resources *)

Axiom assumed_prop_injectivity : forall Σ : global_env_ext,
  ∥ @wf prop_checker_flags (@guard_checking prop_checker_flags) Σ ∥ -> ∥ @Property1 prop_checker_flags (@guard_checking prop_checker_flags) Σ ∥.
Axiom assumed_prop_normalization : forall Σ : global_env_ext,
  ∥ @wf prop_checker_flags (@guard_checking prop_checker_flags) Σ ∥ -> ∥ @TypingCertificates.DeepNormalizationIn prop_checker_flags (@guard_checking prop_checker_flags) Σ ∥.
Axiom assumed_prop_comparison_injectivity : forall Σ : global_env_ext,
  ∥ @wf prop_checker_flags (@guard_checking prop_checker_flags) Σ ∥ -> ∥ @DeclarativeComparisonInjectivity prop_checker_flags (@guard_checking prop_checker_flags) Σ ∥.

Definition quoted_prop_resources : elaboration_resources prop_checker_flags :=
  {| res_inj := assumed_prop_injectivity;
     res_norm := assumed_prop_normalization;
     res_comparison_injectivity := assumed_prop_comparison_injectivity;
     res_guard := fun Σ kind Γ ds => guard_dec kind Σ Γ ds;
     res_fuel := 1000 |}.

(** ** Declaring the levels of a quoted environment *)

Definition sort_levels (s : Sort.t) : list Level.t :=
  match s with
  | sType u => LevelSet.elements (Universe.levels u)
  | _ => []
  end.

Definition instance_levels (u : Instance.t) : list Level.t :=
  concat (map (fun l => LevelSet.elements (Universe.levels l)) u).

Fixpoint term_levels (t : Ast.term) : list Level.t :=
  match t with
  | Ast.tEvar _ args => concat (map term_levels args)
  | Ast.tSort s => sort_levels s
  | Ast.tCast t _ v => term_levels t ++ term_levels v
  | Ast.tProd _ A B | Ast.tLambda _ A B => term_levels A ++ term_levels B
  | Ast.tLetIn _ b B t => term_levels b ++ term_levels B ++ term_levels t
  | Ast.tApp f args => term_levels f ++ concat (map term_levels args)
  | Ast.tConst _ u | Ast.tInd _ u | Ast.tConstruct _ _ u => instance_levels u
  | Ast.tCase _ p c brs =>
    instance_levels p.(Ast.puinst) ++ concat (map term_levels p.(Ast.pparams)) ++ term_levels p.(Ast.preturn) ++
    option_default (fun l => concat (map term_levels l)) p.(Ast.pinvert) [] ++
    term_levels c ++ concat (map (fun br => term_levels br.(Ast.bbody)) brs)
  | Ast.tProj _ t => term_levels t
  | Ast.tFix mfix _ | Ast.tCoFix mfix _ =>
    concat (map (fun d => term_levels d.(TemplateBasicAst.dtype) ++ term_levels d.(TemplateBasicAst.dbody)) mfix)
  | Ast.tArray u arr def ty =>
    LevelSet.elements (Universe.levels u) ++ concat (map term_levels arr) ++ term_levels def ++
    term_levels ty
  | _ => []
  end.

Definition context_levels (Γ : Ast.Env.context) : list Level.t :=
  concat (map (fun d => option_default term_levels d.(TemplateBasicAst.decl_body) [] ++
                        term_levels d.(TemplateBasicAst.decl_type)) Γ).

Definition constructor_levels (c : Ast.Env.constructor_body) : list Level.t :=
  context_levels c.(Ast.Env.cstr_args) ++ concat (map term_levels c.(Ast.Env.cstr_indices)) ++
  term_levels c.(Ast.Env.cstr_type).

Definition projection_levels (p : Ast.Env.projection_body) : list Level.t :=
  term_levels p.(Ast.Env.proj_type).

Definition one_inductive_levels (b : Ast.Env.one_inductive_body) : list Level.t :=
  context_levels b.(Ast.Env.ind_indices) ++ sort_levels b.(Ast.Env.ind_sort) ++
  term_levels b.(Ast.Env.ind_type) ++
  concat (map constructor_levels b.(Ast.Env.ind_ctors)) ++
  concat (map projection_levels b.(Ast.Env.ind_projs)).

Definition decl_levels (d : Ast.Env.global_decl) : list Level.t :=
  match d with
  | Ast.Env.ConstantDecl cb =>
    term_levels cb.(Ast.Env.cst_type) ++ option_default term_levels cb.(Ast.Env.cst_body) []
  | Ast.Env.InductiveDecl m =>
    context_levels m.(Ast.Env.ind_params) ++ concat (map one_inductive_levels m.(Ast.Env.ind_bodies))
  end.

(** Universe variables are bound by their declaration; only global levels
    are declared. *)
Definition declare_levels (Σ : Ast.Env.global_env) : Ast.Env.global_env :=
  let ls := filter (fun l => negb (Level.is_var l))
              (concat (map (fun d => decl_levels d.2) Σ.(Ast.Env.declarations))) in
  {| Ast.Env.universes := (LevelSet.union (levels_of_list ls) Σ.(Ast.Env.universes).1,
                           Σ.(Ast.Env.universes).2);
     Ast.Env.declarations := Σ.(Ast.Env.declarations);
     Ast.Env.retroknowledge := Σ.(Ast.Env.retroknowledge) |}.
