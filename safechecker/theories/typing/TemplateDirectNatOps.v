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
From MetaRocq.SafeChecker Require TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectDeclarationCheck.
From MetaRocq.Common Require NatLit.
From Partial Require Import Partial.

(** The outcome for one tagged operation. *)
Inductive nat_op_verdict : Set :=
  | NOVerified
  | NOUnverified (reason : string)
  | NONoEquations
  (** S8b: a role, dependency or name could not be resolved uniquely, or a
      worker's declared type has not the expected shape. *)
  | NODeclined (reason : string).

Definition nat_op_name (op : NatLit.nat_op) : string :=
  match op with
  | NatLit.NatAdd => "add" | NatLit.NatSub => "sub" | NatLit.NatMul => "mul" | NatLit.NatPow => "pow"
  | NatLit.NatGcd => "gcd" | NatLit.NatMod => "mod" | NatLit.NatDiv => "div" | NatLit.NatBeq => "beq"
  | NatLit.NatBle => "ble" | NatLit.NatLand => "land" | NatLit.NatLor => "lor" | NatLit.NatXor => "xor"
  | NatLit.NatShiftLeft => "shiftLeft" | NatLit.NatShiftRight => "shiftRight"
  end.

Definition nat_role_name (r : NatLit.nat_role) : string :=
  match r with NatLit.RoleOp op => nat_op_name op | NatLit.RoleAux NatLit.AuxPred => "pred" end.

(** ** S8b: the δ-normal term builders (EQUATIONS-7ops v1.1, variant I)

    Terms over de Bruijn levels with the canonical names of the Lean
    constants ([LeanDirect], mask 0); [verify_eqns] below renames them to
    the constants found in the environment. *)
Module NatTerms.
(** ** Names *)
Definition pq (s : string) : string := """" ^ s ^ """".
Definition lkn_at (cs : list string) (mask : string) : kername :=
  (MPfile ["LeanDirect"], "[" ^ String.concat "," cs ^ "]@" ^ mask).
Definition lkn (cs : list string) : kername := lkn_at (map pq cs) "0".
Definition lkn_rec (cs : list string) : kername :=
  (MPdot (MPfile ["LeanDirect"]) "Rec", "[" ^ String.concat "," (map pq cs) ^ "]@0").
Definition lind (cs : list string) : inductive := {| inductive_mind := lkn cs; inductive_ind := 0 |}.

(** Lean's level 1 ([Sort 1 = Type]): the importer maps level 0 to [SProp]
    and [succ] to [Sort.super] (LeanTranslate.v, [level]). *)
Definition lean_u1 : Universe.t :=
  match Sort.super Sort.sSProp with Sort.sType u => u | _ => Universe.make LevelExpr.type1 end.
Definition I1 : Instance.t := [lean_u1].
Definition I11 : Instance.t := [lean_u1; lean_u1].
Definition I111 : Instance.t := [lean_u1; lean_u1; lean_u1].

(** ** Terms over de Bruijn levels *)
Definition tm := nat -> term.
Definition var (l : nat) : tm := fun d => tRel (d - l - 1).
Definition K (t : term) : tm := fun _ => t.
Definition ap (f : tm) (xs : list tm) : tm := fun d => mkApps (f d) (map (fun x => x d) xs).
Definition binder_r (r : relevance) (n : string) : aname := mkBindAnn (nNamed n) r.
Definition lam_r (r : relevance) (n : string) (A : tm) (b : tm -> tm) : tm :=
  fun d => tLambda (binder_r r n) (A d) (b (var d) (S d)).
Definition pi_r (r : relevance) (n : string) (A : tm) (b : tm -> tm) : tm :=
  fun d => tProd (binder_r r n) (A d) (b (var d) (S d)).
Definition lam := lam_r Relevant.
Definition plam := lam_r Irrelevant.
Definition pi := pi_r Relevant.
Definition ppi := pi_r Irrelevant.

(** A probe: a context (outermost binder first), then the two sides. *)
Inductive ptm : Type :=
  | PDone (lhs rhs : tm)
  | PBind (n : string) (r : relevance) (A : tm) (k : tm -> ptm).

Fixpoint close (d : nat) (Γ : Ast.Env.context) (p : ptm) : Env.context * term * term :=
  match p with
  | PDone l r => (Γ, l d, r d)
  | PBind n r A k => close (S d) (Ast.Env.vass (binder_r r n) (A d) :: Γ) (k (var d))
  end.

(** ** The constants *)
Definition C (cs : list string) : tm := K (tConst (lkn cs) []).
Definition Cu (cs : list string) (u : Instance.t) : tm := K (tConst (lkn cs) u).
Definition natI := lind ["Nat"].
Definition boolI := lind ["Bool"].
Definition decI := lind ["Decidable"].
Definition psigI := lind ["PSigma"].
Definition eqI := lind ["Eq"].
Definition cNat : tm := K (tInd natI []).
Definition cBool : tm := K (tInd boolI []).
Definition cProp : tm := K (tSort Sort.sSProp).
Definition cType : tm := K (tSort (Sort.super Sort.sSProp)).
Definition cFalse : tm := K (tInd (lind ["False"]) []).
Definition z : tm := K (tConstruct natI 0 []).
Definition Sn (t : tm) : tm := ap (K (tConstruct natI 1 [])) [t].
Definition one : tm := Sn z.
Definition two : tm := Sn (Sn z).
Definition ff : tm := K (tConstruct boolI 0 []).
Definition tt : tm := K (tConstruct boolI 1 []).
Definition Lt (a b : tm) : tm := ap (C ["Nat"; "lt"]) [a; b].
Definition Le (a b : tm) : tm := ap (K (tInd (lind ["Nat"; "le"]) [])) [a; b].
Definition Eq (A a b : tm) : tm := ap (K (tInd eqI I1)) [A; a; b].
Definition Not (P : tm) : tm := ppi "_" P (fun _ => cFalse).
Definition Dec (P : tm) : tm := ap (K (tInd decI [])) [P].
Definition isTrue (P h : tm) : tm := ap (K (tConstruct decI 1 [])) [P; h].
Definition isFalse (P h : tm) : tm := ap (K (tConstruct decI 0 [])) [P; h].
(** [dite α c h (λ _ : c. t) (λ _ : c → False. e)]. *)
Definition dite (A P dec : tm) (t e : tm -> tm) : tm :=
  ap (Cu ["dite"] I1) [A; P; dec; plam "h" P t; plam "h" (Not P) e].
Definition decLe (a b : tm) := ap (C ["Nat"; "decLe"]) [a; b].
Definition decLt (a b : tm) := ap (C ["Nat"; "decLt"]) [a; b].
Definition decEqNat (a b : tm) := ap (C ["instDecidableEqNat"]) [a; b].
Definition decEqBool (a b : tm) := ap (C ["instDecidableEqBool"]) [a; b].
Definition decide (P d : tm) := ap (C ["Decidable"; "decide"]) [P; d].
Definition add (a b : tm) := ap (C ["Nat"; "add"]) [a; b].
Definition sub (a b : tm) := ap (C ["Nat"; "sub"]) [a; b].
Definition ndiv (a b : tm) := ap (C ["Nat"; "div"]) [a; b].
Definition nmod (a b : tm) := ap (C ["Nat"; "mod"]) [a; b].
Definition natfam : tm := lam "_" cNat (fun _ => cNat).
Definition Sig2 : tm := ap (K (tInd psigI I11)) [cNat; natfam].
Definition pair (a b : tm) : tm := ap (K (tConstruct psigI 0 I11)) [cNat; natfam; a; b].
Definition casesOnSig (M p f : tm) : tm := ap (Cu ["PSigma"; "casesOn"] I111) [cNat; natfam; M; p; f].
Definition sfst (p : tm) : tm :=
  casesOnSig (lam "_" Sig2 (fun _ => cNat)) p (lam "n" cNat (fun n => lam "m" cNat (fun _ => n))).
Definition hfst : tm := lam "p" Sig2 sfst.
Definition wfix (A M h F a : tm) : tm := ap (Cu ["WellFounded"; "Nat"; "fix"] I11) [A; M; h; F; a].
Definition wfixgo (A M h F k a hf : tm) : tm :=
  ap (Cu ["WellFounded"; "Nat"; "fix"; "go"] I11) [A; M; h; F; k; a; hf].
(** The type of the recursive-call argument of a [WellFounded.Nat.fix]
    functional over [Σ2] at the point [p], in δ-normal spelling. *)
Definition recT (p : tm) : tm :=
  pi "y" Sig2 (fun y => ppi "hy" (Lt (sfst y) (sfst p)) (fun _ => cNat)).
Definition private_name (file : list string) (rest : list string) : kername :=
  lkn_at (map pq ("_private" :: file) ++ ["0"] ++ map pq rest) "0".

Definition eqtt (b : tm) := Eq cBool b tt.

(** ** EQUATIONS-7ops v1.1 (variant I): the δ-normal spelling

    Every non-recursive helper unfolded; left folded: the ops, the fuel
    workers, [WellFounded.Nat.fix.go], [Nat.bitwise] and the recursors
    [Decidable.rec], [Bool.rec], [PSigma.rec] (v1.1 §2.2). *)
Definition Crec (cs : list string) (u : Instance.t) : tm := K (tConst (lkn_rec cs) u).
Definition DREC (P M e t s : tm) : tm := ap (Crec ["Decidable"; "rec"] I1) [P; M; e; t; s].
Definition BREC (M a b s : tm) : tm := ap (Crec ["Bool"; "rec"] I1) [M; a; b; s].
Definition PREC (M f p : tm) : tm := ap (Crec ["PSigma"; "rec"] I111) [cNat; natfam; M; f; p].
Definition beq (a b : tm) := ap (C ["Nat"; "beq"]) [a; b].
Definition ble (a b : tm) := ap (C ["Nat"; "ble"]) [a; b].
Definition refl (A a : tm) : tm := ap (K (tConstruct eqI 0 I1)) [A; a].
Definition noConf (a b h : tm) : tm :=
  ap (K (tConst (lkn_at [pq "Bool"; pq "noConfusion"] "1") [])) [cFalse; a; b; h].
Definition DECEQB (b : tm) : tm :=
  BREC (lam "b" cBool (fun b => Dec (eqtt b)))
    (isFalse (eqtt ff) (plam "h" (eqtt ff) (fun h => noConf ff tt h)))
    (isTrue (eqtt tt) (refl cBool tt)) b.
(** [Bool.decEq a b], both open. *)
Definition DECEQB2 (a b : tm) : tm :=
  BREC (lam "x" cBool (fun x => Dec (Eq cBool x b)))
    (BREC (lam "x" cBool (fun x => Dec (Eq cBool ff x)))
       (isTrue (Eq cBool ff ff) (refl cBool ff))
       (isFalse (Eq cBool ff tt) (plam "h" (Eq cBool ff tt) (fun h => noConf ff tt h))) b)
    (BREC (lam "x" cBool (fun x => Dec (Eq cBool tt x)))
       (isFalse (Eq cBool tt ff) (plam "h" (Eq cBool tt ff) (fun h => noConf tt ff h)))
       (isTrue (Eq cBool tt tt) (refl cBool tt)) b) a.
Definition DECLE (y x : tm) : tm :=
  DREC (eqtt (ble y x)) (lam "_" (Dec (eqtt (ble y x))) (fun _ => Dec (Le y x)))
    (plam "h" (Not (eqtt (ble y x))) (fun h =>
       isFalse (Le y x) (ap (C ["Nat"; "not_le_of_not_ble_eq_true"]) [y; x; h])))
    (plam "h" (eqtt (ble y x)) (fun h =>
       isTrue (Le y x) (ap (C ["Nat"; "le_of_ble_eq_true"]) [y; x; h])))
    (DECEQB (ble y x)).
Definition DECEQ (n v : tm) : tm :=
  ap (BREC (lam "b" cBool (fun b => ppi "h" (Eq cBool (beq n v) b) (fun _ => Dec (Eq cNat n v))))
         (plam "h" (Eq cBool (beq n v) ff) (fun h =>
            isFalse (Eq cNat n v) (ap (C ["Nat"; "ne_of_beq_eq_false"]) [n; v; h])))
         (plam "h" (Eq cBool (beq n v) tt) (fun h =>
            isTrue (Eq cNat n v) (ap (C ["Nat"; "eq_of_beq_eq_true"]) [n; v; h])))
         (beq n v))
     [refl cBool (beq n v)].
Definition DCONST (P A : tm) : tm := lam "_" (Dec P) (fun _ => A).
Definition EAGER (n : tm) : tm :=
  DREC (eqtt (beq n n)) (DCONST (eqtt (beq n n)) cNat)
    (plam "_" (Not (eqtt (beq n n))) (fun _ => n)) (plam "_" (eqtt (beq n n)) (fun _ => n))
    (DECEQB (beq n n)).
Definition DECIDE (P d : tm) : tm :=
  DREC P (DCONST P cBool) (plam "_" (Not P) (fun _ => ff)) (plam "_" P (fun _ => tt)) d.
Definition fstR (p : tm) : tm :=
  PREC (lam "_" Sig2 (fun _ => cNat)) (lam "n" cNat (fun n => lam "m" cNat (fun _ => n))) p.
Definition FST : tm := lam "p" Sig2 fstR.
Definition RECTY (p : tm) : tm :=
  pi "y" Sig2 (fun y => ppi "hy" (Lt (fstR y) (fstR p)) (fun _ => cNat)).
Definition PMOT : tm := lam "_p" Sig2 (fun p => pi "rec" (RECTY p) (fun _ => cNat)).
Definition proof1 (u : Instance.t) := Cu ["WellFounded"; "Nat"; "fix"; "_proof_1"] u.
Definition proof2 := Cu ["WellFounded"; "Nat"; "fix"; "_proof_2"] I1.
Definition gcd_proof : tm :=
  K (tConst (private_name ["Init"; "Data"; "Nat"; "Gcd"] ["Nat"; "gcd"; "_unary"; "_proof_1"]) []).
Definition bitwise_proof : tm :=
  K (tConst (private_name ["Init"; "Data"; "Nat"; "Bitwise"; "Basic"] ["Nat"; "bitwise"; "_unary"; "_proof_1"]) []).

(** GC1, v1.1. *)
Definition GF : tm :=
  lam "p" Sig2 (fun p => lam "rec" (RECTY p) (fun rec =>
    ap (PREC PMOT
      (lam "m" cNat (fun m => lam "n" cNat (fun n => lam "rec" (RECTY (pair m n)) (fun rec' =>
         DREC (Eq cNat m z) (DCONST (Eq cNat m z) cNat)
           (plam "h" (Not (Eq cNat m z)) (fun hh => ap rec' [pair (nmod n m) m; ap gcd_proof [m; n; hh]]))
           (plam "_" (Eq cNat m z) (fun _ => n))
           (DECEQ m z))))) p) [rec])).

(** B1, v1.1 + v1.2 note [Low]: the proof argument of [bitwise._unary._proof_1]
    is the [¬ n = 0] branch's binder. *)
Definition dite' (P dec : tm) (e t : tm -> tm) : tm :=
  DREC P (DCONST P cNat) (plam "h" (Not P) e) (plam "h" P t) dec.
Definition BF (f : tm) : tm :=
  lam "p" Sig2 (fun p => lam "rec" (RECTY p) (fun rec =>
    ap (PREC PMOT
      (lam "n" cNat (fun n => lam "m" cNat (fun m => lam "rec" (RECTY (pair n m)) (fun rec' =>
         dite' (Eq cNat n z) (DECEQ n z)
           (fun hn => dite' (Eq cNat m z) (DECEQ m z)
              (fun _ =>
                 let R := ap rec' [pair (ndiv n two) (ndiv m two); ap bitwise_proof [n; m; hn]] in
                 let fb := ap f [DECIDE (Eq cNat (nmod n two) one) (DECEQ (nmod n two) one);
                                 DECIDE (Eq cNat (nmod m two) one) (DECEQ (nmod m two) one)] in
                 dite' (eqtt fb) (DECEQB fb) (fun _ => add R R) (fun _ => add (add R R) one))
              (fun _ => dite' (eqtt (ap f [tt; ff])) (DECEQB (ap f [tt; ff])) (fun _ => z) (fun _ => n)))
           (fun _ => dite' (eqtt (ap f [ff; tt])) (DECEQB (ap f [ff; tt])) (fun _ => z) (fun _ => m))))))
      p) [rec])).

(** Land / Lor / Xor, v1.1. *)
Definition bb (body : tm -> tm -> tm) : tm := lam "a" cBool (fun a => lam "b" cBool (fun b => body a b)).
Definition and_lam := bb (fun a b => BREC (lam "_" cBool (fun _ => cBool)) ff b a).
Definition or_lam := bb (fun a b => BREC (lam "_" cBool (fun _ => cBool)) b tt a).
Definition xor_lam := bb (fun a b => BREC (lam "_" cBool (fun _ => cBool)) tt ff
                                       (DECIDE (Eq cBool a b) (DECEQB2 a b))).

Definition Γ2 (k : tm -> tm -> ptm) : ptm :=
  PBind "x" Relevant cNat (fun x => PBind "y" Relevant cNat (fun y => k x y)).
Definition probe_WG1 : ptm :=
  PBind "α" Relevant cType (fun A =>
  PBind "M" Relevant (pi "_" A (fun _ => cType)) (fun M =>
  PBind "h" Relevant (pi "_" A (fun _ => cNat)) (fun h =>
  PBind "F" Relevant (pi "a" A (fun a => pi "rec" (pi "b" A (fun b =>
      ppi "hb" (Lt (ap h [b]) (ap h [a])) (fun _ => ap M [b]))) (fun _ => ap M [a]))) (fun F =>
  PBind "k" Relevant cNat (fun k =>
  PBind "a" Relevant A (fun a =>
  PBind "hf" Irrelevant (Lt (ap h [a]) (Sn k)) (fun hf =>
  PDone (wfixgo A M h F (Sn k) a hf)
    (ap F [a; lam "b" A (fun b => plam "hb" (Lt (ap h [b]) (ap h [a])) (fun hb =>
       wfixgo A M h F k b
         (ap (Cu ["WellFounded"; "Nat"; "fix"; "_proof_1"] I1) [A; h; k; a; hf; b; hb])))])))))))).
Definition probe_GC1_v11 : ptm :=
  Γ2 (fun x y => PDone (ap (C ["Nat"; "gcd"]) [x; y])
    (wfixgo Sig2 (lam "_" Sig2 (fun _ => cNat)) FST GF (EAGER (add x one)) (pair x y)
       (ap proof2 [Sig2; FST; pair x y]))).
Definition probe_B1_v11 : ptm :=
  PBind "f" Relevant (pi "_" cBool (fun _ => pi "_" cBool (fun _ => cBool))) (fun f =>
  PBind "n" Relevant cNat (fun n => PBind "m" Relevant cNat (fun m =>
  PDone (ap (C ["Nat"; "bitwise"]) [f; n; m])
    (wfixgo Sig2 (lam "_" Sig2 (fun _ => cNat)) FST (BF f) (EAGER (add n one)) (pair n m)
       (ap proof2 [Sig2; FST; pair n m]))))).
Definition probe_bitop (op : string) (F : tm) : ptm :=
  Γ2 (fun x y => PDone (ap (C ["Nat"; op]) [x; y]) (ap (C ["Nat"; "bitwise"]) [F; x; y])).
Definition probe_DREC (true_ : bool) : ptm :=
  PBind "P" Relevant cProp (fun P =>
  PBind "M" Relevant (pi "_" (Dec P) (fun _ => cType)) (fun M =>
  PBind "h" Irrelevant (if true_ then P else Not P) (fun h =>
  PBind "e" Relevant (ppi "h" (Not P) (fun h => ap M [isFalse P h])) (fun e =>
  PBind "t" Relevant (ppi "h" P (fun h => ap M [isTrue P h])) (fun t =>
  PDone (DREC P M e t (if true_ then isTrue P h else isFalse P h))
        (ap (if true_ then t else e) [h])))))).
Definition probe_BREC (true_ : bool) : ptm :=
  PBind "M" Relevant (pi "_" cBool (fun _ => cType)) (fun M =>
  PBind "a" Relevant (ap M [ff]) (fun a => PBind "b" Relevant (ap M [tt]) (fun b =>
  PDone (BREC M a b (if true_ then tt else ff)) (if true_ then b else a)))).
Definition probe_PREC : ptm :=
  PBind "M" Relevant (pi "_" Sig2 (fun _ => cType)) (fun M =>
  PBind "f" Relevant (pi "a" cNat (fun a => pi "b" cNat (fun b => ap M [pair a b]))) (fun f =>
  PBind "a" Relevant cNat (fun a => PBind "b" Relevant cNat (fun b =>
  PDone (PREC M f (pair a b)) (ap f [a; b]))))).
End NatTerms.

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

Definition direct_nat_op_verify_s8 (univs : ContextSet.t) (retro : Environment.Retroknowledge.t)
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

(** ** S8b: the E-roles and the equation sets of div, mod, shiftRight, gcd,
    land, lor, xor (EQUATIONS-7ops v1.1, variant I, with the v1.2 notes)

    Prototype only: the E-roles and the N-role names are found by their Lean
    name among [decls] (the importer tags no E-role); a name with no
    candidate or with two candidates declines. The ops an equation names
    ([add], [sub], [div], [mod], [beq], [ble]) are found by their tag, and
    must be unique too. *)
Import NatTerms.

Inductive nat_erole : Set :=
  | AuxDivGo | AuxModCore | AuxModCoreGo | AuxWfFixGo | AuxBitwise
  | AuxDecidableRec | AuxBoolRec | AuxPSigmaRec.

Definition all_nat_eroles : list nat_erole :=
  [AuxDivGo; AuxModCore; AuxModCoreGo; AuxWfFixGo; AuxBitwise; AuxDecidableRec; AuxBoolRec; AuxPSigmaRec].

Definition nat_erole_name (e : nat_erole) : string :=
  match e with
  | AuxDivGo => "AuxDivGo" | AuxModCore => "AuxModCore" | AuxModCoreGo => "AuxModCoreGo"
  | AuxWfFixGo => "AuxWfFixGo" | AuxBitwise => "AuxBitwise" | AuxDecidableRec => "AuxDecidableRec"
  | AuxBoolRec => "AuxBoolRec" | AuxPSigmaRec => "AuxPSigmaRec"
  end.

Definition nat_erole_eqb (a b : nat_erole) : bool := eqb (nat_erole_name a) (nat_erole_name b).

(** The Lean name of an E-role (mask 0). *)
Definition nat_erole_kn (e : nat_erole) : kername :=
  match e with
  | AuxDivGo => lkn ["Nat"; "div"; "go"]
  | AuxModCore => lkn ["Nat"; "modCore"]
  | AuxModCoreGo => lkn ["Nat"; "modCore"; "go"]
  | AuxWfFixGo => lkn ["WellFounded"; "Nat"; "fix"; "go"]
  | AuxBitwise => lkn ["Nat"; "bitwise"]
  | AuxDecidableRec => lkn_rec ["Decidable"; "rec"]
  | AuxBoolRec => lkn_rec ["Bool"; "rec"]
  | AuxPSigmaRec => lkn_rec ["PSigma"; "rec"]
  end.

(** The E-roles an equation set folds (spec §2.2, "deps"). *)
Definition nat_erole_deps (e : nat_erole) : list nat_erole :=
  match e with
  | AuxDivGo | AuxModCoreGo => [AuxDecidableRec; AuxBoolRec]
  | AuxModCore => [AuxModCoreGo]
  | AuxBitwise => [AuxWfFixGo; AuxPSigmaRec; AuxDecidableRec; AuxBoolRec]
  | _ => []
  end.

Definition nat_role_edeps (r : NatLit.nat_role) : list nat_erole :=
  match r with
  | NatLit.RoleOp NatLit.NatDiv => [AuxDivGo]
  | NatLit.RoleOp NatLit.NatMod => [AuxModCore; AuxDecidableRec; AuxBoolRec]
  | NatLit.RoleOp NatLit.NatGcd => [AuxWfFixGo; AuxPSigmaRec; AuxDecidableRec; AuxBoolRec]
  | NatLit.RoleOp (NatLit.NatLand | NatLit.NatLor | NatLit.NatXor) =>
      [AuxBitwise; AuxBoolRec; AuxDecidableRec]
  | _ => []
  end.

(** The E-roles the tagged roles [rs] need, transitively, in the order of
    [all_nat_eroles]: the survey reports one line for each. *)
Definition nat_eroles_for (rs : list NatLit.nat_role) : list nat_erole :=
  let l0 := flat_map nat_role_edeps rs in
  let l1 := l0 ++ flat_map nat_erole_deps l0 in
  let l2 := l1 ++ flat_map nat_erole_deps l1 in
  filter (fun e => existsb (nat_erole_eqb e) l2) all_nat_eroles.

(** *** The equations *)

(** An equation: a probe term ([ptm]) giving the context and the two sides;
    for a fuel worker, the context is instead the telescope of the worker's
    declared type at the instance [u], the binder [fuel] (0-based) replaced
    by [k : Nat] (spec §2.1 item 3, v1.2 note D1/D2); the probe's own
    binders then only name the variables. *)
Inductive nat_eqn : Type :=
  | NEq (label : string) (p : ptm)
  | NTele (label : string) (worker : kername) (u : Instance.t) (fuel : nat) (p : ptm).

(** D2 / MC2: [op x (S y) ≡ wk (S y) (zero_lt_succ y) (S x) x (lt_succ_self x)]. *)
Definition start_eqn (op wk : list string) : ptm :=
  Γ2 (fun x y => PDone (ap (C op) [x; Sn y])
    (ap (C wk) [Sn y; ap (C ["Nat"; "zero_lt_succ"]) [y]; Sn x; x; ap (C ["Nat"; "lt_succ_self"]) [x]])).

(** G1 / MG1: [wk y hy (S k) x hf ≡ DREC (Nat.le y x) (λ_. Nat) (λ_. e x)
    (λ h. t (wk y hy k (sub x y) (div_rec_fuel_lemma x y k hy h hf))) (DECLE y x)]. *)
Definition worker_eqn (wk : list string) (e : tm -> tm) (t : tm -> tm) : ptm :=
  PBind "y" Relevant cNat (fun y => PBind "hy" Irrelevant (Lt z y) (fun hy =>
  PBind "k" Relevant cNat (fun k => PBind "x" Relevant cNat (fun x =>
  PBind "hf" Irrelevant (Lt x (Sn k)) (fun hf =>
  PDone (ap (C wk) [y; hy; Sn k; x; hf])
    (DREC (Le y x) (DCONST (Le y x) cNat)
       (plam "_" (Not (Le y x)) (fun _ => e x))
       (plam "h" (Le y x) (fun h => t (ap (C wk) [y; hy; k; sub x y;
                       ap (C ["Nat"; "div_rec_fuel_lemma"]) [x; y; k; hy; h; hf]])))
       (DECLE y x))))))).

Definition nat_role_eqns (r : NatLit.nat_role) : option (list nat_eqn) :=
  match r with
  | NatLit.RoleOp NatLit.NatDiv => Some
      [NEq "D1 div x 0" (Γ2 (fun x _ => PDone (ndiv x z) z));
       NEq "D2 div x (S y)" (start_eqn ["Nat"; "div"] ["Nat"; "div"; "go"])]
  | NatLit.RoleOp NatLit.NatMod => Some
      [NEq "M1 mod 0 y" (Γ2 (fun _ y => PDone (nmod z y) z));
       NEq "M2 mod (S x) 0" (Γ2 (fun x _ => PDone (nmod (Sn x) z) (Sn x)));
       NEq "M3 mod (S x) (S y)" (Γ2 (fun x y => PDone (nmod (Sn x) (Sn y))
         (DREC (Le (Sn y) (Sn x)) (DCONST (Le (Sn y) (Sn x)) cNat)
            (plam "_" (Not (Le (Sn y) (Sn x))) (fun _ => Sn x))
            (plam "_" (Le (Sn y) (Sn x)) (fun _ => ap (C ["Nat"; "modCore"]) [Sn x; Sn y]))
            (DECLE (Sn y) (Sn x)))))]
  | NatLit.RoleOp NatLit.NatShiftRight => Some
      [NEq "shiftRight x 0" (Γ2 (fun x _ => PDone (ap (C ["Nat"; "shiftRight"]) [x; z]) x));
       NEq "shiftRight x (S y)" (Γ2 (fun x y => PDone (ap (C ["Nat"; "shiftRight"]) [x; Sn y])
         (ndiv (ap (C ["Nat"; "shiftRight"]) [x; y]) two)))]
  | NatLit.RoleOp NatLit.NatGcd => Some [NEq "GC1 gcd x y" probe_GC1_v11]
  | NatLit.RoleOp NatLit.NatLand => Some [NEq "land x y" (probe_bitop "land" and_lam)]
  | NatLit.RoleOp NatLit.NatLor => Some [NEq "lor x y" (probe_bitop "lor" or_lam)]
  | NatLit.RoleOp NatLit.NatXor => Some [NEq "xor x y" (probe_bitop "xor" xor_lam)]
  | _ => None
  end.

Definition nat_erole_eqns (e : nat_erole) : list nat_eqn :=
  match e with
  | AuxDivGo => [NTele "G1 div.go y hy (S k) x hf" (lkn ["Nat"; "div"; "go"]) [] 2
                   (worker_eqn ["Nat"; "div"; "go"] (fun _ => z) (fun r => add r one))]
  | AuxModCore =>
      [NEq "MC1 modCore x 0" (Γ2 (fun x _ => PDone (ap (C ["Nat"; "modCore"]) [x; z]) x));
       NEq "MC2 modCore x (S y)" (start_eqn ["Nat"; "modCore"] ["Nat"; "modCore"; "go"])]
  | AuxModCoreGo => [NTele "MG1 modCore.go y hy (S k) x hf" (lkn ["Nat"; "modCore"; "go"]) [] 2
                       (worker_eqn ["Nat"; "modCore"; "go"] (fun x => x) (fun r => r))]
  | AuxDecidableRec =>
      [NEq "DREC (isTrue h)" (probe_DREC true); NEq "DREC (isFalse h)" (probe_DREC false)]
  | AuxBoolRec => [NEq "BREC ff" (probe_BREC false); NEq "BREC tt" (probe_BREC true)]
  | AuxWfFixGo => [NTele "WG1 fix.go α M h F (S k) x hf" (lkn ["WellFounded"; "Nat"; "fix"; "go"]) I11 4
                     probe_WG1]
  | AuxPSigmaRec => [NEq "PREC M f ⟨a, b⟩" probe_PREC]
  | AuxBitwise => [NEq "B1 bitwise f n m" probe_B1_v11]
  end.

(** *** Renaming the canonical names to the environment's constants *)

Fixpoint term_names (t : term) (acc : list kername) : list kername :=
  match t with
  | tConst k _ => k :: acc
  | tInd i _ => inductive_mind i :: acc
  | tConstruct i _ _ => inductive_mind i :: acc
  | tProd _ A B | tLambda _ A B => term_names A (term_names B acc)
  | tLetIn _ a A b => term_names a (term_names A (term_names b acc))
  | tCast a _ b => term_names a (term_names b acc)
  | tApp f l => term_names f (fold_right term_names acc l)
  | _ => acc
  end.

(** The builders only produce [tRel], [tSort], [tProd], [tLambda], [tLetIn],
    [tCast], [tApp], [tConst], [tInd], [tConstruct]. *)
Fixpoint rename_term (rn : kername -> kername) (t : term) : term :=
  match t with
  | tConst k u => tConst (rn k) u
  | tInd i u => tInd {| inductive_mind := rn (inductive_mind i); inductive_ind := inductive_ind i |} u
  | tConstruct i n u =>
      tConstruct {| inductive_mind := rn (inductive_mind i); inductive_ind := inductive_ind i |} n u
  | tProd na A B => tProd na (rename_term rn A) (rename_term rn B)
  | tLambda na A B => tLambda na (rename_term rn A) (rename_term rn B)
  | tLetIn na a A b => tLetIn na (rename_term rn a) (rename_term rn A) (rename_term rn b)
  | tCast a k b => tCast (rename_term rn a) k (rename_term rn b)
  | tApp f l => tApp (rename_term rn f) (map (rename_term rn) l)
  | _ => t
  end.

Definition drop1 (s : string) : string :=
  match s with String.String _ s' => s' | String.EmptyString => s end.
Definition str_suffix (suf s : string) : bool :=
  String.prefix (String.rev String.EmptyString suf) (String.rev String.EmptyString s).

(** [kn] has the Lean name [canon], or is a private copy of it
    ([_private.<file>.0.<name>], same mask, same module path). *)
Definition name_matches (canon kn : kername) : bool :=
  (if Classes.eq_dec kn.1 canon.1 then true else false) &&
  (eqb kn.2 canon.2 ||
   (String.prefix "[""_private""," kn.2 && str_suffix (",0," ^ drop1 canon.2) kn.2)).

Definition nat_all_roles : list NatLit.nat_role :=
  NatLit.RoleAux NatLit.AuxPred ::
  map NatLit.RoleOp [NatLit.NatAdd; NatLit.NatSub; NatLit.NatMul; NatLit.NatPow; NatLit.NatGcd;
                     NatLit.NatMod; NatLit.NatDiv; NatLit.NatBeq; NatLit.NatBle; NatLit.NatLand;
                     NatLit.NatLor; NatLit.NatXor; NatLit.NatShiftLeft; NatLit.NatShiftRight].

Definition nat_role_canon (r : NatLit.nat_role) : kername := lkn ["Nat"; nat_role_name r].

Definition canon_display (cn : kername) : string :=
  match find (fun e => eqb cn (nat_erole_kn e)) all_nat_eroles with
  | Some e => nat_erole_name e
  | None => cn.2
  end.

Inductive resolved : Set := RFound (kn : kername) | RFail (why : string).

(** Resolve a canonical name: the op under test [under] by itself, the
    other ops by their tag, everything else by name. *)
Definition resolve_name (decls : Env.global_declarations) (under : option (kername * NatLit.nat_role))
    (cn : kername) : resolved :=
  let tagged_other r' := filter (fun kr => eqb kr.2 r' &&
                           match under with Some (kn, _) => negb (eqb kr.1 kn) | None => true end)
                           (template_nat_ops_of decls) in
  let by_role :=
    match find (fun r' => eqb cn (nat_role_canon r')) nat_all_roles with
    | Some r' =>
      Some match tagged_other r' with
      | [kr] => RFound kr.1
      | [] => RFail ("no constant tagged " ^ nat_role_name r')
      | _ => RFail ("two constants tagged " ^ nat_role_name r')
      end
    | None => None
    end in
  match under with
  | Some (kn, r) => if eqb cn (nat_role_canon r) then RFound kn else
    match by_role with Some res => res | None =>
      match filter (fun d => name_matches cn d.1) decls with
      | [d] => RFound d.1
      | [] => RFail ("no constant tagged " ^ canon_display cn)
      | _ => RFail ("two candidates for " ^ canon_display cn)
      end end
  | None =>
    match by_role with Some res => res | None =>
      match filter (fun d => name_matches cn d.1) decls with
      | [d] => RFound d.1
      | [] => RFail ("no constant tagged " ^ canon_display cn)
      | _ => RFail ("two candidates for " ^ canon_display cn)
      end end
  end.

Fixpoint resolve_all (res : kername -> resolved) (ns : list kername)
    (acc : list (kername * kername)) : string + list (kername * kername) :=
  match ns with
  | [] => inr acc
  | n :: ns =>
    if existsb (fun p => eqb p.1 n) acc then resolve_all res ns acc
    else match res n with
         | RFound k => resolve_all res ns ((n, k) :: acc)
         | RFail why => inl why
         end
  end.

Definition apply_renaming (m : list (kername * kername)) (n : kername) : kername :=
  match find (fun p => eqb p.1 n) m with Some p => p.2 | None => n end.

Definition nat_eqn_names (e : nat_eqn) : list kername :=
  match e with
  | NEq _ p =>
    let '(Γ, l, r) := close 0 [] p in
    fold_right (fun d acc => term_names d.(decl_type) acc) (term_names l (term_names r [])) Γ
  | NTele _ w _ _ p => let '(_, l, r) := close 0 [] p in w :: term_names l (term_names r [])
  end.

(** *** The telescope context of a fuel worker *)

Fixpoint prod_spine (n : nat) (t : term) : option (list (aname * term)) :=
  match n with
  | 0 => Some []
  | S n => match t with
           | tProd na A B => option_map (cons (na, A)) (prod_spine n B)
           | _ => None
           end
  end.

(** Binders before [fuel] unchanged, [fuel] becomes [k : Nat], a binder
    [A_j] at depth [d = j - fuel ≥ 1] above it becomes
    [subst [S (tRel 0)] (d - 1) (lift 1 d A_j)], i.e. [A_j[fuel := S k]]
    (for [div.go]'s [A₅]: [subst [S (tRel 0)] 1 (lift 1 2 A₅)]). *)
Definition tele_decl (ni : inductive) (fuel j : nat) (b : aname * term) : Env.context_decl :=
  if j <? fuel then Env.vass b.1 b.2
  else if j =? fuel then Env.vass (mkBindAnn (nNamed "k") Relevant) (tInd ni [])
  else let d := j - fuel in
       Env.vass b.1 (subst [mkApps (tConstruct ni 1 []) [tRel 0]] (d - 1) (lift 1 d b.2)).

Definition tele_ctx (decls : Env.global_declarations) (ni : inductive) (wkn : kername)
    (u : Instance.t) (fuel n : nat) : option Env.context :=
  match find (fun d => eqb d.1 wkn) decls with
  | Some (_, Env.ConstantDecl cb) =>
    match prod_spine n (subst_instance u cb.(Env.cst_type)) with
    | Some bs =>
      match nth_error bs fuel with
      | Some (_, tInd i []) =>
        if eqb i ni then Some (List.rev (mapi (tele_decl ni fuel) bs)) else None
      | _ => None
      end
    | None => None
    end
  | _ => None
  end.

Definition nat_eqn_inst (decls : Env.global_declarations) (ni : inductive) (rn : kername -> kername)
    (e : nat_eqn) : string + (string * Env.context * term * term) :=
  match e with
  | NEq label p =>
    let '(Γ, l, r) := close 0 [] p in
    inr (label, map (map_decl (rename_term rn)) Γ, rename_term rn l, rename_term rn r)
  | NTele label w u fuel p =>
    let '(Γ, l, r) := close 0 [] p in
    match tele_ctx decls ni (rn w) u fuel #|Γ| with
    | Some Γ' => inr (label, Γ', rename_term rn l, rename_term rn r)
    | None => inl (label ^ ": type shape")
    end
  end.

Fixpoint nat_eqns_inst (decls : Env.global_declarations) (ni : inductive) (rn : kername -> kername)
    (es : list nat_eqn) : string + list (string * Env.context * term * term) :=
  match es with
  | [] => inr []
  | e :: es =>
    match nat_eqn_inst decls ni rn e with
    | inl why => inl why
    | inr i => match nat_eqns_inst decls ni rn es with inl why => inl why | inr rest => inr (i :: rest) end
    end
  end.

(** The typed-sides conjunct (spec §2.2 item 2): the context and both sides
    are checked by the checker's own typing algorithm. The conversion pipeline
    [infer_template_conversion_with] only synthesises types (it does not check
    application arguments), so it alone does not give the conjunct: fixture
    [natlit_bogus_thm]. Fixpoints are not expected in an equation (guard
    rejects). *)
Definition nat_typing_params (univs : ContextSet.t) :=
  let levels := direct_ext_levels univs Monomorphic_ctx in
  (direct_sortb true levels,
   TemplateDirectCheck.direct_prepared_instanceb levels
     (prepare_universes (direct_ext_constraints univs Monomorphic_ctx))).

Definition nat_eqn_typed (univs : ContextSet.t) (decls : Env.global_declarations)
    (universes : template_universe_comparison) (Γ : Env.context) (l r : term) : partial bool :=
  let '(valid_sort, valid_instance) := nat_typing_params univs in
  let guard := fun (_ : bool) (_ : Env.context) (_ : TemplateBasicAst.mfixpoint term) => false in
  let infer t Δ := TemplateDirectCheckEliminations.template_direct_infer_terms decls universes
                     valid_sort valid_instance guard t Δ in
  p_bind (TemplateDirectDeclarationCheck.direct_context decls universes valid_sort valid_instance guard [] Γ)
    (fun ok => match ok with
     | None => p_ret false
     | Some _ =>
       let Δ := TemplateDirectDeclarationCheck.direct_context_view decls valid_instance Γ in
       p_bind (infer l Δ) (fun a => match a with
       | None => p_ret false
       | Some _ => p_bind (infer r Δ) (fun b => p_ret (match b with Some _ => true | None => false end))
       end)
     end).

(** Each equation in its own context: the label of the first failing one. *)
Fixpoint check_nat_eqns (univs : ContextSet.t) (decls : Env.global_declarations)
    (universes : template_universe_comparison)
    (eqs : list (string * Env.context * term * term)) : partial (option string) :=
  match eqs with
  | [] => p_ret None
  | (label, Γ, lhs, rhs) :: rest =>
    p_bind (nat_eqn_typed univs decls universes Γ lhs rhs) (fun typed =>
    if negb typed then p_ret (Some (label ^ ": ill-typed")) else
    p_bind (infer_template_backend_conversion decls universes Γ lhs rhs) (fun answer =>
    match answer with
    | Some true => check_nat_eqns univs decls universes rest
    | Some false => p_ret (Some (label ^ ": not convertible"))
    | None => p_ret (Some (label ^ ": ill-typed or no answer"))
    end))
  end.

Definition verify_eqns (univs : ContextSet.t) (retro : Environment.Retroknowledge.t)
    (decls : Env.global_declarations)
    (universes : template_universe_comparison) (under : option (kername * NatLit.nat_role))
    (eqs : list nat_eqn) : partial nat_op_verdict :=
  match retro.(Environment.Retroknowledge.retro_nat) with
  | None => p_ret (NOUnverified "no registered Nat")
  | Some natkn =>
    let ni := {| inductive_mind := natkn; inductive_ind := 0 |} in
    match resolve_all (resolve_name decls under) (flat_map nat_eqn_names eqs) [] with
    | inl why => p_ret (NODeclined why)
    | inr m =>
      match nat_eqns_inst decls ni (apply_renaming m) eqs with
      | inl why => p_ret (NODeclined why)
      | inr es =>
        p_bind (check_nat_eqns univs decls universes es) (fun r =>
        p_ret match r with None => NOVerified | Some why => NOUnverified why end)
      end
    end
  end.

(** An E-role: checked with every tagged op hooked. *)
Definition direct_nat_erole_verify (univs : ContextSet.t) (retro : Environment.Retroknowledge.t)
    (decls : Env.global_declarations) (e : nat_erole) : partial nat_op_verdict :=
  verify_eqns univs retro decls (nat_ops_universes univs retro decls (nat_erole_kn e)) None (nat_erole_eqns e).

(** The constant an E-role line reports: the unique candidate, or the Lean name. *)
Definition nat_erole_display (decls : Env.global_declarations) (e : nat_erole) : string :=
  match filter (fun d => name_matches (nat_erole_kn e) d.1) decls with
  | [d] => string_of_kername d.1
  | _ => string_of_kername (nat_erole_kn e)
  end.

Definition direct_nat_op_verify (univs : ContextSet.t) (retro : Environment.Retroknowledge.t)
    (decls : Env.global_declarations) (kn : kername) (r : NatLit.nat_role) : partial nat_op_verdict :=
  match nat_role_eqns r with
  | Some eqs => verify_eqns univs retro decls (nat_ops_universes univs retro decls kn) (Some (kn, r)) eqs
  | None => direct_nat_op_verify_s8 univs retro decls kn r
  end.
