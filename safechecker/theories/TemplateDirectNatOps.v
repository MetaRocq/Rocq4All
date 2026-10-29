(* Distributed under the terms of the MIT license. *)
(** * Diagnostic verification of the bodies of [Nat]-tagged operations

    For a constant tagged [cst_nat_op = Some role], the weak head step of
    the direct checker computes on literal arguments ([TemplateDirectNatLit])
    and trusts that the constant's body denotes the operation. This file
    checks, for the operations with a defining equation set (natlit plan v2
    §2.7.3, phase A), that the δ-body satisfies the equations, by the direct
    conversion [infer_template_backend_conversion] over a context [x y : Nat],
    with the constant under test removed from the tagged constants (so its
    own hook cannot fire and the check is not circular). The tagged
    dependencies of an equation set ([Nat.pred] for [sub], [add] for [mul],
    [mul] for [pow] and [shiftLeft]) stay tagged; their hook fires on
    literals only.

    This is a diagnostic: it reports, it is no part of a verdict, and no
    lemma is stated about it. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes UniversesDec.
From MetaRocq.Template Require Import Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts
  TemplateDirectConversionModel TemplateDirectEnvCheck.
From MetaRocq.Common Require NatLit.
From Partial Require Import Partial.

(** The outcome for one tagged operation. *)
Inductive nat_op_verdict : Set :=
  | NOVerified
  | NOUnverified (reason : string)
  | NONoEquations.

Definition nat_op_name (op : NatLit.nat_op) : string :=
  match op with
  | NatLit.NatAdd => "add" | NatLit.NatSub => "sub" | NatLit.NatMul => "mul" | NatLit.NatPow => "pow"
  | NatLit.NatGcd => "gcd" | NatLit.NatMod => "mod" | NatLit.NatDiv => "div" | NatLit.NatBeq => "beq"
  | NatLit.NatBle => "ble" | NatLit.NatLand => "land" | NatLit.NatLor => "lor" | NatLit.NatXor => "xor"
  | NatLit.NatShiftLeft => "shiftLeft" | NatLit.NatShiftRight => "shiftRight"
  end.

Definition nat_role_name (r : NatLit.nat_role) : string :=
  match r with NatLit.RoleOp op => nat_op_name op | NatLit.RoleAux NatLit.AuxPred => "pred" end.

(** The equation sets. An equation is a label and two terms in the
    context [x y : Nat] ([x] is [tRel 1], [y] is [tRel 0]); [c] is the
    constant under test and [dep] a candidate for the dependency. *)
Section Equations.
Context (nat : inductive) (bool : inductive) (c : term) (dep : term).

Definition eq_z : term := tConstruct nat 0 [].
Definition eq_S (t : term) : term := mkApps (tConstruct nat 1 []) [t].
(** Lean's [Bool]: [false] is constructor 0, [true] constructor 1. *)
Definition eq_tt : term := tConstruct bool 1 [].
Definition eq_ff : term := tConstruct bool 0 [].
Definition eq_x : term := tRel 1.
Definition eq_y : term := tRel 0.
Definition c1 (a : term) := mkApps c [a].
Definition c2 (a b : term) := mkApps c [a; b].
Definition d2 (a b : term) := mkApps dep [a; b].

Definition nat_role_equations (r : NatLit.nat_role) : option (list (string * term * term)) :=
  match r with
  | NatLit.RoleAux NatLit.AuxPred => Some
      [("pred 0", c1 eq_z, eq_z); ("pred (S y)", c1 (eq_S eq_y), eq_y)]
  | NatLit.RoleOp NatLit.NatAdd => Some
      [("add x 0", c2 eq_x eq_z, eq_x);
       ("add x (S y)", c2 eq_x (eq_S eq_y), eq_S (c2 eq_x eq_y))]
  | NatLit.RoleOp NatLit.NatMul => Some
      [("mul x 0", c2 eq_x eq_z, eq_z);
       ("mul x (S y)", c2 eq_x (eq_S eq_y), d2 (c2 eq_x eq_y) eq_x)]
  | NatLit.RoleOp NatLit.NatSub => Some
      [("sub x 0", c2 eq_x eq_z, eq_x);
       ("sub x (S y)", c2 eq_x (eq_S eq_y), mkApps dep [c2 eq_x eq_y])]
  | NatLit.RoleOp NatLit.NatPow => Some
      [("pow x 0", c2 eq_x eq_z, eq_S eq_z);
       ("pow x (S y)", c2 eq_x (eq_S eq_y), d2 (c2 eq_x eq_y) eq_x)]
  | NatLit.RoleOp NatLit.NatBeq => Some
      [("beq 0 0", c2 eq_z eq_z, eq_tt); ("beq 0 (S y)", c2 eq_z (eq_S eq_y), eq_ff);
       ("beq (S x) 0", c2 (eq_S eq_x) eq_z, eq_ff);
       ("beq (S x) (S y)", c2 (eq_S eq_x) (eq_S eq_y), c2 eq_x eq_y)]
  | NatLit.RoleOp NatLit.NatBle => Some
      [("ble 0 0", c2 eq_z eq_z, eq_tt); ("ble 0 (S y)", c2 eq_z (eq_S eq_y), eq_tt);
       ("ble (S x) 0", c2 (eq_S eq_x) eq_z, eq_ff);
       ("ble (S x) (S y)", c2 (eq_S eq_x) (eq_S eq_y), c2 eq_x eq_y)]
  | NatLit.RoleOp NatLit.NatShiftLeft => Some
      [("shiftLeft x 0", c2 eq_x eq_z, eq_x);
       ("shiftLeft x (S y)", c2 eq_x (eq_S eq_y), c2 (d2 (eq_S (eq_S eq_z)) eq_x) eq_y)]
  | NatLit.RoleOp _ => None
  end.
End Equations.

(** The role an equation set refers to, if any. *)
Definition nat_role_dependency (r : NatLit.nat_role) : option NatLit.nat_role :=
  match r with
  | NatLit.RoleOp NatLit.NatSub => Some (NatLit.RoleAux NatLit.AuxPred)
  | NatLit.RoleOp NatLit.NatMul => Some (NatLit.RoleOp NatLit.NatAdd)
  | NatLit.RoleOp NatLit.NatPow | NatLit.RoleOp NatLit.NatShiftLeft => Some (NatLit.RoleOp NatLit.NatMul)
  | _ => None
  end.

Definition nat_role_returns_bool (r : NatLit.nat_role) : bool :=
  match r with NatLit.RoleOp NatLit.NatBeq | NatLit.RoleOp NatLit.NatBle => true | _ => false end.

Definition nat_eqn_ctx (nat : inductive) : Env.context :=
  [Env.vass (mkBindAnn (nNamed "y") Relevant) (natT nat);
   Env.vass (mkBindAnn (nNamed "x") Relevant) (natT nat)].

(** The universes of the check: the environment's constraints (the Lean
    importer declares every constant with an empty polymorphic context),
    the tagged constants but [kn]. *)
Definition nat_ops_universes (univs : ContextSet.t) (retro : Environment.Retroknowledge.t)
    (decls : Env.global_declarations) (kn : kername) : template_universe_comparison :=
  template_prepared_universes_nat
    (prepare_universes (direct_ext_constraints univs Monomorphic_ctx)) retro
    (template_quot_names_of decls)
    (filter (fun kr => negb (eqb kr.1 kn)) (template_nat_ops_of decls)) NatLit.nat_max_bits.

(** Check a list of equations: the label of the first failing one. *)
Fixpoint check_nat_equations (decls : Env.global_declarations)
    (universes : template_universe_comparison) (Γ : Env.context)
    (eqs : list (string * term * term)) : partial (option string) :=
  match eqs with
  | [] => p_ret None
  | (label, lhs, rhs) :: rest =>
    p_bind (infer_template_backend_conversion decls universes Γ lhs rhs) (fun answer =>
    match answer with
    | Some true => check_nat_equations decls universes Γ rest
    | Some false => p_ret (Some (label ^ ": not convertible"))
    | None => p_ret (Some (label ^ ": ill-typed or no answer"))
    end)
  end.

(** Try the dependency candidates in turn: verified when the equations hold
    for one of them, otherwise the reason of the last. *)
Fixpoint check_nat_candidates (decls : Env.global_declarations)
    (universes : template_universe_comparison) (Γ : Env.context)
    (eqs_of : term -> option (list (string * term * term)))
    (cands : list kername) (last : string) : partial nat_op_verdict :=
  match cands with
  | [] => p_ret (NOUnverified last)
  | d :: rest =>
    match eqs_of (tConst d []) with
    | None => p_ret NONoEquations
    | Some eqs =>
      p_bind (check_nat_equations decls universes Γ eqs) (fun r =>
      match r with
      | None => p_ret NOVerified
      | Some why => check_nat_candidates decls universes Γ eqs_of rest why
      end)
    end
  end.

Definition direct_nat_op_verify (univs : ContextSet.t) (retro : Environment.Retroknowledge.t)
    (decls : Env.global_declarations) (kn : kername) (r : NatLit.nat_role) : partial nat_op_verdict :=
  match nat_role_equations {| inductive_mind := kn; inductive_ind := 0 |}
          {| inductive_mind := kn; inductive_ind := 0 |} (tConst kn []) (tConst kn []) r with
  | None => p_ret NONoEquations
  | Some _ =>
    match retro.(Environment.Retroknowledge.retro_nat) with
    | None => p_ret (NOUnverified "no registered Nat")
    | Some natkn =>
      let nat := {| inductive_mind := natkn; inductive_ind := 0 |} in
      let boolo := match retro.(Environment.Retroknowledge.retro_bool) with
                   | Some b => Some {| inductive_mind := b; inductive_ind := 0 |}
                   | None => None end in
      if nat_role_returns_bool r && negb (match boolo with Some _ => true | None => false end) then
        p_ret (NOUnverified "no registered Bool")
      else
      let bool := match boolo with Some b => b | None => nat end in
      let universes := nat_ops_universes univs retro decls kn in
      let Γ := nat_eqn_ctx nat in
      let eqs_of dep := nat_role_equations nat bool (tConst kn []) dep r in
      match nat_role_dependency r with
      | None => check_nat_candidates decls universes Γ eqs_of [kn] ""
      | Some dr =>
        let cands := map fst (filter (fun kr => eqb kr.2 dr && negb (eqb kr.1 kn))
                                     (template_nat_ops_of decls)) in
        match cands with
        | [] => p_ret (NOUnverified ("no constant tagged " ^ nat_role_name dr))
        | _ => check_nat_candidates decls universes Γ eqs_of cands ""
        end
      end
    end
  end.
