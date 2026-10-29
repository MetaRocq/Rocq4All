(* Distributed under the terms of the MIT license. *)
(** * S8b probes: conversion checks on the real Lean bodies (diagnostic)

    Plain definitions, no lemmas, no verdict.  The natlit S8b design
    (EQUATIONS-7ops.md §4 step 1) asks, before any equation table is
    written, whether the direct conversion decides five mechanisms on the
    bodies the Lean importer produces: R1 the universe instances of the
    polymorphic helpers, R2 [Nat.rec] on [S k] in
    [WellFounded.Nat.fix.go], R3 [PSigma.casesOn] on [PSigma.mk], R4 ζ of
    the [let]s of [Nat.bitwise._unary], R5 the relevant ι of
    [Decidable.casesOn]; and the review's spot checks D2, G1, GC1, B1.

    Constants are referred to by the importer's kernel names
    ([LeanQuotient.kn]: [LeanDirect], the rendered Lean name, [@mask]).
    Terms are written with binders as functions over de Bruijn levels
    ([tm]), so the large right-hand sides (GC1, B1) carry no hand-counted
    indices.  [checker.exe --probe-conv] prints one line per probe. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes UniversesDec.
From MetaRocq.Template Require Import Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionTwoContexts TemplateConversionBackend
  TemplateDirectConversionModel TemplateDirectEnvCheck TemplateDirectNatOps.
Import TemplateDirectNatOps.NatTerms.
From MetaRocq.Common Require NatLit.
From Partial Require Import Partial.


(** ** The probes *)

(** R5 + R1 ([dite.{1}]), the design's fixture: [dite (0 < 0) (decLt 0 0)]. *)
Definition probe_dite_closed : ptm :=
  PDone (dite cNat (Lt z z) (decLt z z) (fun _ => one) (fun _ => z)) z.
(** The D2 mechanism on open [y]: [decLt 0 (S y)] reduces to [isTrue _]. *)
Definition probe_dite_open : ptm :=
  Γ2 (fun x y => PDone (dite cNat (Lt z (Sn y)) (decLt z (Sn y)) (fun _ => one) (fun _ => z)) one).
(** R5: DI1 and DI2 on the real [dite] (α := Nat). *)
Definition probe_DI1 : ptm :=
  PBind "P" Relevant cProp (fun P => PBind "h" Irrelevant P (fun h =>
  PBind "t" Relevant (ppi "_" P (fun _ => cNat)) (fun t =>
  PBind "e" Relevant (ppi "_" (Not P) (fun _ => cNat)) (fun e =>
  PDone (ap (Cu ["dite"] I1) [cNat; P; isTrue P h; t; e]) (ap t [h]))))).
Definition probe_DI2 : ptm :=
  PBind "P" Relevant cProp (fun P => PBind "h" Irrelevant (Not P) (fun h =>
  PBind "t" Relevant (ppi "_" P (fun _ => cNat)) (fun t =>
  PBind "e" Relevant (ppi "_" (Not P) (fun _ => cNat)) (fun e =>
  PDone (ap (Cu ["dite"] I1) [cNat; P; isFalse P h; t; e]) (ap e [h]))))).
(** R3: [PSigma.casesOn] on [PSigma.mk], closed and open. *)
Definition probe_psig_closed : ptm := PDone (sfst (pair one two)) one.
Definition probe_psig_open : ptm := Γ2 (fun x y => PDone (sfst (pair x y)) x).
(** R2: WG1, [WellFounded.Nat.fix.go] at [S k] (generic α, M at level 1). *)

(** D2: [div x (S y) ≡ div.go (S y) (zero_lt_succ y) (Sn x) x (lt_succ_self x)]. *)
Definition probe_D2 : ptm :=
  Γ2 (fun x y => PDone (ndiv x (Sn y))
    (ap (C ["Nat"; "div"; "go"]) [Sn y; ap (C ["Nat"; "zero_lt_succ"]) [y]; Sn x; x;
                                  ap (C ["Nat"; "lt_succ_self"]) [x]])).
(** G1: the step of [Nat.div.go] at fuel [S k]. *)
Definition go (y hy k x hf : tm) := ap (C ["Nat"; "div"; "go"]) [y; hy; k; x; hf].
Definition probe_G1 : ptm :=
  PBind "y" Relevant cNat (fun y => PBind "hy" Irrelevant (Lt z y) (fun hy =>
  PBind "k" Relevant cNat (fun k => PBind "x" Relevant cNat (fun x =>
  PBind "hf" Irrelevant (Lt x (Sn k)) (fun hf =>
  PDone (go y hy (Sn k) x hf)
    (dite cNat (Le y x) (decLe y x)
       (fun h => add (go y hy k (sub x y)
                       (ap (C ["Nat"; "div_rec_fuel_lemma"]) [x; y; k; hy; h; hf])) one)
       (fun _ => z))))))).
(** GC1: [gcd x y] against [_unary]'s body at [⟨x, y⟩], δ-normal spelling. *)
Definition gcd_F : tm :=
  lam "p" Sig2 (fun p => lam "rec" (recT p) (fun rec =>
    ap (casesOnSig (lam "p" Sig2 (fun p' => pi "rec" (recT p') (fun _ => cNat))) p
      (lam "m" cNat (fun m => lam "n" cNat (fun n => lam "rec" (recT (pair m n)) (fun rec' =>
         dite cNat (Eq cNat m z) (decEqNat m z) (fun _ => n)
           (fun hh => ap rec' [pair (nmod n m) m;
                               ap (K (tConst (private_name ["Init"; "Data"; "Nat"; "Gcd"]
                                                ["Nat"; "gcd"; "_unary"; "_proof_1"]) [])) [m; n; hh]])))))) [rec])).
Definition probe_GC1 : ptm :=
  Γ2 (fun x y => PDone (ap (C ["Nat"; "gcd"]) [x; y])
    (wfix Sig2 (lam "_" Sig2 (fun _ => cNat)) hfst gcd_F (pair x y))).
(** B1: [bitwise f n m] against [_unary]'s body, the five [let]s ζ-reduced. *)
Definition bit_F (f : tm) : tm :=
  lam "p" Sig2 (fun p => lam "rec" (recT p) (fun rec =>
    ap (casesOnSig (lam "p" Sig2 (fun p' => pi "rec" (recT p') (fun _ => cNat))) p
      (lam "n" cNat (fun n => lam "m" cNat (fun m => lam "rec" (recT (pair n m)) (fun rec' =>
         dite cNat (Eq cNat n z) (decEqNat n z)
           (fun _ => dite cNat (eqtt (ap f [ff; tt])) (decEqBool (ap f [ff; tt]) tt) (fun _ => m) (fun _ => z))
           (fun _ => dite cNat (Eq cNat m z) (decEqNat m z)
              (fun _ => dite cNat (eqtt (ap f [tt; ff])) (decEqBool (ap f [tt; ff]) tt) (fun _ => n) (fun _ => z))
              (fun hh =>
                 let R := ap rec' [pair (ndiv n two) (ndiv m two);
                    ap (K (tConst (private_name ["Init"; "Data"; "Nat"; "Bitwise"; "Basic"]
                                     ["Nat"; "bitwise"; "_unary"; "_proof_1"]) [])) [n; m; hh]] in
                 let fb := ap f [decide (Eq cNat (nmod n two) one) (decEqNat (nmod n two) one);
                                 decide (Eq cNat (nmod m two) one) (decEqNat (nmod m two) one)] in
                 dite cNat (eqtt fb) (decEqBool fb tt) (fun _ => add (add R R) one) (fun _ => add R R)))))))) [rec])).
Definition probe_B1 : ptm :=
  PBind "f" Relevant (pi "_" cBool (fun _ => pi "_" cBool (fun _ => cBool))) (fun f =>
  PBind "n" Relevant cNat (fun n => PBind "m" Relevant cNat (fun m =>
  PDone (ap (C ["Nat"; "bitwise"]) [f; n; m])
    (wfix Sig2 (lam "_" Sig2 (fun _ => cNat)) hfst (bit_F f) (pair n m))))).
Definition probe_land : ptm :=
  Γ2 (fun x y => PDone (ap (C ["Nat"; "land"]) [x; y])
    (ap (C ["Nat"; "bitwise"]) [C ["Bool"; "and"]; x; y])).


(** G1, v1.1. *)
Definition probe_G1_v11 : ptm :=
  PBind "y" Relevant cNat (fun y => PBind "hy" Irrelevant (Lt z y) (fun hy =>
  PBind "k" Relevant cNat (fun k => PBind "x" Relevant cNat (fun x =>
  PBind "hf" Irrelevant (Lt x (Sn k)) (fun hf =>
  PDone (go y hy (Sn k) x hf)
    (DREC (Le y x) (DCONST (Le y x) cNat)
       (plam "_" (Not (Le y x)) (fun _ => z))
       (plam "h" (Le y x) (fun h => add (go y hy k (sub x y)
                       (ap (C ["Nat"; "div_rec_fuel_lemma"]) [x; y; k; hy; h; hf])) one))
       (DECLE y x))))))).
(** Bisecting G1 (compare returns no answer). *)
Definition G1ctx (body : tm -> tm -> tm -> tm -> tm -> ptm) : ptm :=
  PBind "y" Relevant cNat (fun y => PBind "hy" Irrelevant (Lt z y) (fun hy =>
  PBind "k" Relevant cNat (fun k => PBind "x" Relevant cNat (fun x =>
  PBind "hf" Irrelevant (Lt x (Sn k)) (fun hf => body y hy k x hf))))).
Definition G1_rhs_v10 (y hy k x hf : tm) : tm :=
  dite cNat (Le y x) (decLe y x)
    (fun h => add (go y hy k (sub x y) (ap (C ["Nat"; "div_rec_fuel_lemma"]) [x; y; k; hy; h; hf])) one)
    (fun _ => z).
Definition probe_G1_decle : ptm := Γ2 (fun x y => PDone (decLe y x) (DECLE y x)).
Definition probe_G1_ble : ptm := Γ2 (fun x y => PDone (ble y x) (ble y x)).
Definition probe_G1_refl : ptm := G1ctx (fun y hy k x hf => PDone (go y hy (Sn k) x hf) (go y hy (Sn k) x hf)).
Definition probe_G1_rhs_refl : ptm := G1ctx (fun y hy k x hf => PDone (G1_rhs_v10 y hy k x hf) (G1_rhs_v10 y hy k x hf)).
Definition probe_G1_go_open : ptm :=
  G1ctx (fun y hy k x hf => PBind "x'" Relevant cNat (fun x' => PBind "h'" Irrelevant (Lt x' k) (fun h' =>
    PDone (go y hy k x' h') (go y hy k x' h')))).
Definition probe_G1_delta : ptm := G1ctx (fun y hy k x hf =>
  PDone (go y hy (Sn k) x hf)
    (ap (Cu ["Nat"; "brecOn"] I1)
       [lam "f" cNat (fun f => pi "x" cNat (fun x' => ppi "h" (Lt x' f) (fun _ => cNat)));
        Sn k; ap (C ["Nat"; "div"; "go"; "_f"]) [y; hy]; x; hf])).
(** G1 with the divisor and dividend closed, the fuel open. *)
Definition probe_G1_closed : ptm :=
  PBind "hy" Irrelevant (Lt z one) (fun hy => PBind "k" Relevant cNat (fun k =>
  PBind "hf" Irrelevant (Lt (Sn two) (Sn k)) (fun hf =>
  PDone (go one hy (Sn k) (Sn two) hf) (G1_rhs_v10 one hy k (Sn two) hf)))).
(** G1 with the fuel closed ([S (S 0)]): only [x], [y] open. *)
Definition probe_G1_fuel2 : ptm :=
  PBind "y" Relevant cNat (fun y => PBind "hy" Irrelevant (Lt z y) (fun hy =>
  PBind "x" Relevant cNat (fun x => PBind "hf" Irrelevant (Lt x two) (fun hf =>
  PDone (go y hy two x hf) (G1_rhs_v10 y hy one x hf))))).

Definition LEle (a b : tm) : tm :=
  ap (K (tConst (lkn_at [pq "LE"; pq "le"] "1") [])) [cNat; C ["instLENat"]; a; b].
Definition probe_b_lele : ptm := Γ2 (fun x y => PDone (LEle y x) (Le y x)).
Definition probe_b_declele : ptm := Γ2 (fun x y => PDone (Dec (LEle y x)) (Dec (Le y x))).
Definition probe_b_decleself : ptm := Γ2 (fun x y => PDone (Dec (Le y x)) (Dec (Le y x))).
Definition probe_b_deceqb : ptm := Γ2 (fun x y => PDone (decEqBool (ble y x) tt) (DECEQB (ble y x))).
Definition probe_b_isTrue : ptm := Γ2 (fun x y => PBind "h" Irrelevant (Le y x) (fun h =>
  PDone (isTrue (LEle y x) h) (isTrue (Le y x) h))).
Definition probe_b_G1_y1 : ptm :=
  PBind "hy" Irrelevant (Lt z one) (fun hy =>
  PBind "x" Relevant cNat (fun x => PBind "hf" Irrelevant (Lt x two) (fun hf =>
  PDone (go one hy two x hf) (G1_rhs_v10 one hy one x hf)))).
Definition probe_b_G1_x3 : ptm :=
  PBind "y" Relevant cNat (fun y => PBind "hy" Irrelevant (Lt z y) (fun hy =>
  PBind "k" Relevant cNat (fun k => PBind "hf" Irrelevant (Lt (Sn two) (Sn k)) (fun hf =>
  PDone (go y hy (Sn k) (Sn two) hf) (G1_rhs_v10 y hy k (Sn two) hf))))).
(** The dite of the step against itself, spelled once with [decLe] and
    once with its δ-unfolding (the body of [Nat.decLe]). *)
Definition decLe_body (y x : tm) : tm :=
  dite (Dec (LEle y x)) (eqtt (ble y x)) (decEqBool (ble y x) tt)
    (fun h => isTrue (LEle y x) (ap (C ["Nat"; "le_of_ble_eq_true"]) [y; x; h]))
    (fun h => isFalse (LEle y x) (ap (C ["Nat"; "not_le_of_not_ble_eq_true"]) [y; x; h])).
Definition probe_b_decLe_delta : ptm := Γ2 (fun x y => PDone (decLe y x) (decLe_body y x)).
Definition probe_b_dite_delta : ptm := Γ2 (fun x y =>
  PDone (dite cNat (Le y x) (decLe y x) (fun _ => one) (fun _ => z))
        (dite cNat (Le y x) (decLe_body y x) (fun _ => one) (fun _ => z))).

(** Negative controls: must be decided [no]. *)
Definition probe_neg_G1 : ptm := G1ctx (fun y hy k x hf =>
  PDone (go y hy (Sn k) x hf)
    (dite cNat (Le y x) (decLe y x)
      (fun h => add (go y hy k (sub x y) (ap (C ["Nat"; "div_rec_fuel_lemma"]) [x; y; k; hy; h; hf])) one)
      (fun _ => one))).
Definition probe_neg_gcd : ptm := Γ2 (fun x y => PDone (ap (C ["Nat"; "gcd"]) [x; y]) (ap (C ["Nat"; "gcd"]) [y; x])).

(** R5 (v1.1): [Nat.bitwise Bool.and ≡ Nat.bitwise (λ a b. BREC …)] at [Nat → Nat → Nat]. *)
Definition probe_and_eta : ptm :=
  PDone (ap (C ["Nat"; "bitwise"]) [C ["Bool"; "and"]]) (ap (C ["Nat"; "bitwise"]) [and_lam]).
(** R6 (v1.1): the recursor ι-equations, on the recursor constants. *)
(** The v1.0 literal probe through the recursor: [Decidable.rec] on [decLt 0 0]. *)
Definition probe_DREC_lit : ptm :=
  PDone (DREC (Lt z z) (DCONST (Lt z z) cNat) (plam "_" (Not (Lt z z)) (fun _ => z))
           (plam "_" (Lt z z) (fun _ => one)) (decLt z z)) z.

(** ** R4: ζ on the real functional of [Nat.bitwise._unary] *)
Fixpoint zeta (t : term) : term :=
  match t with
  | tLetIn _ v _ b => subst [zeta v] 0 (zeta b)
  | tLambda na A b => tLambda na (zeta A) (zeta b)
  | tProd na A b => tProd na (zeta A) (zeta b)
  | tApp f xs => mkApps (zeta f) (map zeta xs)
  | t => t
  end.
Fixpoint count_lets (t : term) : nat :=
  match t with
  | tLetIn _ v A b => 1 + count_lets v + count_lets A + count_lets b
  | tLambda _ A b | tProd _ A b => count_lets A + count_lets b
  | tApp f xs => count_lets f + fold_left (fun n x => n + count_lets x) xs 0
  | _ => 0
  end.
Definition const_body (decls : Ast.Env.global_declarations) (k : kername) : option term :=
  match template_lookup decls k with
  | Some (Ast.Env.ConstantDecl c) => Ast.Env.cst_body c
  | _ => None
  end.
(** [_unary = λ f. fix Σ2 M h F]: [F] under the binder [f]. *)
Definition bitwise_functional (decls : Ast.Env.global_declarations) : option term :=
  match const_body decls (lkn ["Nat"; "bitwise"; "_unary"]) with
  | Some (tLambda _ _ (tApp _ [_; _; _; F])) => Some F
  | _ => None
  end.
(** [[f; n; m] ⊢ F ⟨S n, S m⟩ ≡ (ζ F) ⟨S n, S m⟩]: the decisions [n = 0],
    [m = 0] reduce, and the [let] block is reached under the conversion. *)
Definition probe_zeta (decls : Ast.Env.global_declarations) : option ptm :=
  match bitwise_functional decls with
  | None => None
  | Some F =>
    Some (PBind "f" Relevant (pi "_" cBool (fun _ => pi "_" cBool (fun _ => cBool))) (fun _ =>
          PBind "n" Relevant cNat (fun n => PBind "m" Relevant cNat (fun m =>
          PDone (ap (fun d => lift (d - 1) 0 F) [pair (Sn n) (Sn m)])
                (ap (fun d => lift (d - 1) 0 (zeta F)) [pair (Sn n) (Sn m)])))))
  end.

(** ** Diagnostics *)
Fixpoint tsize (t : term) : nat :=
  match t with
  | tCast a _ b => 1 + tsize a + tsize b
  | tProd _ A b | tLambda _ A b => 1 + tsize A + tsize b
  | tLetIn _ v A b => 1 + tsize v + tsize A + tsize b
  | tApp f xs => 1 + tsize f + fold_left (fun n x => n + tsize x) xs 0
  | tCase _ p c bs => 1 + fold_left (fun n x => n + tsize x) (pparams p) 0 + tsize (preturn p)
                      + tsize c + fold_left (fun n b => n + tsize (bbody b)) bs 0
  | tProj _ c => 1 + tsize c
  | _ => 1
  end.
Fixpoint show (fuel : nat) (t : term) : string :=
  match fuel with
  | 0 => "…"
  | Datatypes.S f =>
    match t with
    | tRel n => "#" ^ string_of_nat n
    | tSort _ => "Sort"
    | tProd _ A b => "(Π " ^ show f A ^ ", " ^ show f b ^ ")"
    | tLambda _ A b => "(λ " ^ show f A ^ ", " ^ show f b ^ ")"
    | tLetIn _ v _ b => "(let " ^ show f v ^ " in " ^ show f b ^ ")"
    | tApp g xs => "(" ^ show f g ^ " " ^ String.concat " " (map (show f) xs) ^ ")"
    | tConst k _ => snd k
    | tInd i _ => snd (inductive_mind i)
    | tConstruct i n _ => snd (inductive_mind i) ^ "/" ^ string_of_nat n
    | tCase ci _ c _ => "(case<" ^ (match ci_relevance ci with Relevant => "R" | Irrelevant => "I" end) ^ "> "
                        ^ show f c ^ ")"
    | tProj p c => show f c ^ ".π" ^ string_of_nat (proj_arg p)
    | tFix _ _ => "fix"
    | tNat _ _ => "lit"
    | _ => "?"
    end
  end.

(** R1: the instances at which [target] occurs in [t]. *)
Fixpoint instances_of (target : kername) (t : term) : list Instance.t :=
  match t with
  | tConst k u => if eqb k target then [u] else []
  | tInd i u | tConstruct i _ u => if eqb (inductive_mind i) target then [u] else []
  | tProd _ A b | tLambda _ A b => instances_of target A ++ instances_of target b
  | tLetIn _ v A b => instances_of target v ++ instances_of target A ++ instances_of target b
  | tApp f xs => instances_of target f ++ concat (map (instances_of target) xs)
  | tCase _ p c bs => concat (map (instances_of target) (pparams p)) ++ instances_of target (preturn p)
                      ++ instances_of target c ++ concat (map (fun b => instances_of target (bbody b)) bs)
  | tProj _ c => instances_of target c
  | tFix mfix _ => concat (map (fun d => instances_of target (dtype d) ++ instances_of target (dbody d)) mfix)
  | _ => []
  end.

Fixpoint nodup_eqb (us : list Instance.t) : list Instance.t :=
  match us with
  | [] => []
  | u :: us => u :: filter (fun v => negb (eqb u v)) (nodup_eqb us)
  end.

(** The instance checks: (owner, helper, the instance the probes use). *)
Definition instance_checks : list (list string * kername * Instance.t) :=
  [(["Nat"; "div"], lkn ["dite"], I1);
   (["Nat"; "gcd"; "_unary"], lkn ["dite"], I1);
   (["Nat"; "gcd"; "_unary"], lkn ["WellFounded"; "Nat"; "fix"], I11);
   (["Nat"; "gcd"; "_unary"], lkn ["PSigma"; "casesOn"], I111);
   (["Nat"; "gcd"; "_unary"], lkn ["PSigma"], I11);
   (["Nat"; "gcd"; "_unary"], lkn ["Eq"], I1);
   (["Nat"; "gcd"], lkn ["PSigma"], I11);
   (["Nat"; "bitwise"; "_unary"], lkn ["WellFounded"; "Nat"; "fix"], I11);
   (["Nat"; "bitwise"; "_unary"], lkn ["PSigma"; "casesOn"], I111);
   (["Nat"; "bitwise"; "_unary"], lkn ["dite"], I1);
   (["WellFounded"; "Nat"; "fix"], lkn ["WellFounded"; "Nat"; "fix"; "go"], []);
   (["WellFounded"; "Nat"; "eager"], lkn ["ite"], I1);
   (["Nat"; "xor"], lkn_at [pq "bne"] "1", []);
   (["Nat"; "xor"], lkn_at [pq "bne"] "0", []);
   (["Bool"; "decEq"], lkn_at [pq "Bool"; pq "noConfusion"] "1", []);
   (["Nat"; "decEq"], lkn ["Eq"], I1);
   (["Bool"; "and"], lkn_rec ["Bool"; "rec"], I1);
   (["Decidable"; "casesOn"], lkn_rec ["Decidable"; "rec"], []);
   (["PSigma"; "casesOn"], lkn_rec ["PSigma"; "rec"], [])].

Definition show_instance (u : Instance.t) : string :=
  "[" ^ String.concat "," (map (fun l => if eqb l lean_u1 then "1" else "?") u) ^ "]".

Definition instance_report (decls : Ast.Env.global_declarations) '(owner, target, ours) : string :=
  let k := lkn owner in
  match const_body decls k with
  | None => "R1 " ^ snd k ^ ": no body"
  | Some b =>
    let us := instances_of target b in
    "R1 " ^ snd k ^ " ∋ " ^ snd target ^ ": " ^ string_of_nat (List.length us) ^ " uses, instances "
    ^ String.concat " " (map show_instance (nodup_eqb us)) ^ ", probes use " ^ show_instance ours
    ^ (if forallb (eqb ours) us then " (match)" else " (MISMATCH or polymorphic)")
  end.

(** R5: the case relevance in the body of the imported [Decidable.rec]. *)
Fixpoint case_relevances (t : term) : list relevance :=
  match t with
  | tLambda _ _ b | tProd _ _ b => case_relevances b
  | tCase ci _ _ _ => [ci_relevance ci]
  | tFix [d] _ => case_relevances (dbody d)
  | _ => []
  end.
Definition relevance_report (decls : Ast.Env.global_declarations) (cs : list string) : string :=
  match template_lookup decls (lkn_rec cs) with
  | Some (Ast.Env.ConstantDecl c) =>
    "R5 " ^ snd (lkn_rec cs) ^ ": body cases "
    ^ String.concat "," (map (fun r => match r with Relevant => "Relevant" | Irrelevant => "Irrelevant" end)
                            (match Ast.Env.cst_body c with Some b => case_relevances b | None => [] end))
    ^ ", constant relevance " ^ (match Ast.Env.cst_relevance c with Relevant => "Relevant" | Irrelevant => "Irrelevant" end)
  | _ => "R5 " ^ snd (lkn_rec cs) ^ ": not found"
  end.

(** The probes, with the constant whose hook is disabled during the run. *)
Definition probes (decls : Ast.Env.global_declarations) : list (string * kername * option ptm) :=
  [("R1+R5 dite (0<0) (decLt 0 0) ≡ 0", lkn ["Nat"; "div"], Some probe_dite_closed);
   ("R5 dite (0<S y) (decLt 0 (S y)) ≡ 1", lkn ["Nat"; "div"], Some probe_dite_open);
   ("R5 DI1 dite α P (isTrue h) t e ≡ t h", lkn ["Nat"; "div"], Some probe_DI1);
   ("R5 DI2 dite α P (isFalse h) t e ≡ e h", lkn ["Nat"; "div"], Some probe_DI2);
   ("R3 PSigma.casesOn ⟨1,2⟩ (λ a b. a) ≡ 1", lkn ["Nat"; "div"], Some probe_psig_closed);
   ("R3 PSigma.casesOn ⟨x,y⟩ (λ a b. a) ≡ x", lkn ["Nat"; "div"], Some probe_psig_open);
   ("R2 WG1 fix.go (S k) ≡ F x (λ y hy. fix.go k …)", lkn ["Nat"; "div"], Some probe_WG1);
   ("R4 bitwise F ⟨S n,S m⟩ ≡ (ζ F) ⟨S n,S m⟩", lkn ["Nat"; "land"], probe_zeta decls);
   ("D2 div x (S y) ≡ div.go (S y) _ (Sn x) x _", lkn ["Nat"; "div"], Some probe_D2);
   ("G1 div.go y hy (S k) x hf ≡ dite …", lkn ["Nat"; "div"], Some probe_G1);
   ("GC1 gcd x y ≡ fix … ⟨x,y⟩", lkn ["Nat"; "gcd"], Some probe_GC1);
   ("B1 bitwise f n m ≡ fix … ⟨n,m⟩", lkn ["Nat"; "land"], Some probe_B1);
   ("land x y ≡ bitwise Bool.and x y", lkn ["Nat"; "land"], Some probe_land);
   ("v1.1 R6 DREC P M e t (isTrue h) ≡ t h", lkn ["Nat"; "div"], Some (probe_DREC true));
   ("v1.1 R6 DREC P M e t (isFalse h) ≡ e h", lkn ["Nat"; "div"], Some (probe_DREC false));
   ("v1.1 R6 DREC on decLt 0 0 ≡ 0", lkn ["Nat"; "div"], Some probe_DREC_lit);
   ("v1.1 BREC M a b ff ≡ a", lkn ["Nat"; "div"], Some (probe_BREC false));
   ("v1.1 BREC M a b tt ≡ b", lkn ["Nat"; "div"], Some (probe_BREC true));
   ("v1.1 R2 PREC M f ⟨a,b⟩ ≡ f a b", lkn ["Nat"; "div"], Some probe_PREC);
   ("v1.1 R5 bitwise Bool.and ≡ bitwise (λ a b. BREC _ ff b a)", lkn ["Nat"; "land"], Some probe_and_eta);
   ("v1.1 G1 div.go y hy (S k) x hf ≡ DREC … (DECLE y x)", lkn ["Nat"; "div"; "go"], Some probe_G1_v11);
   ("v1.1 G1 (unhook div)", lkn ["Nat"; "div"], Some probe_G1_v11);
   ("v1.1 GC1 gcd x y ≡ fixgo … (EAGER (add x 1)) ⟨x,y⟩ …", lkn ["Nat"; "gcd"], Some probe_GC1_v11);
   ("v1.1 B1 bitwise f n m ≡ fixgo … (BF f) …", lkn ["Nat"; "land"], Some probe_B1_v11);
   ("v1.1 land x y ≡ bitwise (λ a b. BREC _ ff b a) x y", lkn ["Nat"; "land"], Some (probe_bitop "land" and_lam));
   ("v1.1 lor x y ≡ bitwise (λ a b. BREC _ b tt a) x y", lkn ["Nat"; "lor"], Some (probe_bitop "lor" or_lam));
   ("v1.1 xor x y ≡ bitwise (λ a b. BREC _ tt ff (DECIDE …)) x y", lkn ["Nat"; "xor"], Some (probe_bitop "xor" xor_lam));
   ("v1.0 G1 (unhook div)", lkn ["Nat"; "div"], Some probe_G1);
   ("G1-bisect decLe y x ≡ DECLE y x", lkn ["Nat"; "div"], Some probe_G1_decle);
   ("G1-bisect ble y x ≡ itself", lkn ["Nat"; "div"], Some probe_G1_ble);
   ("G1-bisect go (S k) ≡ itself", lkn ["Nat"; "div"], Some probe_G1_refl);
   ("G1-bisect rhs ≡ itself", lkn ["Nat"; "div"], Some probe_G1_rhs_refl);
   ("G1-bisect go k x' h' ≡ itself", lkn ["Nat"; "div"], Some probe_G1_go_open);
   ("G1-bisect go (S k) ≡ brecOn (S k) go._f", lkn ["Nat"; "div"], Some probe_G1_delta);
   ("G1-bisect go 1 _ (S k) 3 _ ≡ rhs", lkn ["Nat"; "div"], Some probe_G1_closed);
   ("G1-bisect go y _ 2 x _ ≡ rhs (fuel 1)", lkn ["Nat"; "div"], Some probe_G1_fuel2);
   ("G1-bisect LE.le y x ≡ Nat.le y x", lkn ["Nat"; "div"], Some probe_b_lele);
   ("G1-bisect Dec (LE.le y x) ≡ Dec (Nat.le y x)", lkn ["Nat"; "div"], Some probe_b_declele);
   ("G1-bisect Dec (Nat.le y x) ≡ itself", lkn ["Nat"; "div"], Some probe_b_decleself);
   ("G1-bisect instDecidableEqBool (ble y x) tt ≡ DECEQB", lkn ["Nat"; "div"], Some probe_b_deceqb);
   ("G1-bisect isTrue (LE.le y x) h ≡ isTrue (Nat.le y x) h", lkn ["Nat"; "div"], Some probe_b_isTrue);
   ("G1-bisect y:=1, fuel 2, x open", lkn ["Nat"; "div"], Some probe_b_G1_y1);
   ("G1-bisect x:=3, y and fuel open", lkn ["Nat"; "div"], Some probe_b_G1_x3);
   ("G1-bisect decLe y x ≡ its body", lkn ["Nat"; "div"], Some probe_b_decLe_delta);
   ("G1-bisect dite (decLe y x) ≡ dite (body)", lkn ["Nat"; "div"], Some probe_b_dite_delta);
   ("NEG G1 with else-branch 1", lkn ["Nat"; "div"], Some probe_neg_G1);
   ("NEG gcd x y ≡ gcd y x", lkn ["Nat"; "gcd"], Some probe_neg_gcd)].

Section Run.
Context (univs : ContextSet.t) (retro : Environment.Retroknowledge.t)
  (decls : Ast.Env.global_declarations).

Definition infer_side universes Γ t : partial (option term) :=
  template_backend_run decls universes (split_local (request_infer Γ t)).
Definition whnf_side universes Γ t : partial (option term) :=
  template_backend_run decls universes (split_local (request_whnf Γ t)).

Definition show_opt (o : option term) : string :=
  match o with Some t => show 6 t | None => "none" end.

Definition tab : string := String.String Byte.x09 String.EmptyString.
Definition show_ob (o : option bool) : string :=
  match o with Some true => "true" | Some false => "false" | None => "none" end.

(** One line: label, result (yes | no | ill-typed lhs/rhs | types differ |
    no answer), node sizes, the stages of the comparison (inferred types,
    their sorts, type agreement, term comparison) and the weak head normal
    forms of both sides. *)
Definition run_probe (label : string) (unhook : kername) (p : option ptm) : partial string :=
  match p with
  | None => p_ret (label ^ tab ^ "not built (constant missing)")
  | Some p =>
    let '(Γ, l, r) := close 0 [] p in
    let universes := nat_ops_universes univs retro decls unhook in
    let run := template_backend_run decls universes in
    let sizes := "lhs " ^ string_of_nat (tsize l) ^ " nodes, rhs " ^ string_of_nat (tsize r) ^ " nodes"
                 ^ (if Nat.eqb (count_lets r + count_lets l) 0 then ""
                    else ", lets lhs " ^ string_of_nat (count_lets l) ^ " rhs " ^ string_of_nat (count_lets r)) in
    p_bind (run (split_local (request_whnf Γ l))) (fun wl =>
    p_bind (run (split_local (request_whnf Γ r))) (fun wr =>
    let tail := tab ^ "whnf lhs " ^ show_opt wl ^ tab ^ "whnf rhs " ^ show_opt wr in
    p_bind (run (split_local (request_infer Γ l))) (fun tl =>
    p_bind (run (split_local (request_infer Γ r))) (fun tr =>
    match tl, tr with
    | None, _ => p_ret (label ^ tab ^ "ill-typed lhs" ^ tab ^ sizes ^ tail)
    | _, None => p_ret (label ^ tab ^ "ill-typed rhs" ^ tab ^ sizes ^ tail)
    | Some A, Some B =>
      p_bind (run (split_local (request_sort Γ A))) (fun sA =>
      p_bind (run (split_local (request_sort Γ B))) (fun sB =>
      match sA, sB with
      | Some s, Some s' =>
        p_bind (run (split_compare Γ (tSort Sort.type0) (Sort.super Sort.type0)
                                   Γ (tSort Sort.type0) (Sort.super Sort.type0) A B)) (fun agr =>
        match agr with
        | Some true =>
          p_bind (run (split_compare Γ A s Γ B s' l r)) (fun ans =>
          let res := match ans with Some true => "yes" | Some false => "no"
                                    | None => "no answer (compare none)" end in
          p_ret (label ^ tab ^ res ^ tab ^ sizes ^ tail))
        | _ => p_ret (label ^ tab ^ "types: " ^ show_ob agr ^ " (" ^ show 8 A ^ " vs " ^ show 8 B ^ ")"
                      ^ tab ^ sizes ^ tail)
        end)
      | _, _ => p_ret (label ^ tab ^ "unsorted type" ^ tab ^ sizes ^ tail)
      end))
    end))))
  end.

(** A raw comparison of two terms at a given type (for bisecting a probe). *)
(** The [i]-th report line: instance checks, relevance checks, probes. *)
Definition probe_line (i : nat) : partial (option string) :=
  let n1 := List.length instance_checks in
  match nth_error instance_checks i with
  | Some c => p_ret (Some (instance_report decls c))
  | None =>
    match i - n1 with
    | 0 => p_ret (Some (relevance_report decls ["Decidable"; "rec"]))
    | 1 => p_ret (Some (relevance_report decls ["PSigma"; "rec"]))
    | 2 => p_ret (Some ("R4 lets in the imported Nat.bitwise._unary body: "
                        ^ match const_body decls (lkn ["Nat"; "bitwise"; "_unary"]) with
                          | Some b => string_of_nat (count_lets b) | None => "no body" end))
    | j =>
      match nth_error (probes decls) (j - 3) with
      | Some (label, unhook, p) => p_bind (run_probe label unhook p) (fun s => p_ret (Some s))
      | None => p_ret None
      end
    end
  end.
End Run.
