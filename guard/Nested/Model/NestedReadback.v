(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.Template Require Ast.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuard
  PCUICLiftSubst PCUICFixObligation PCUICReflect PCUICUnivSubst PCUICCases
  PCUICSize PCUICCumulativitySpec.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateStructuralGuard.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations TemplateDirectCheckEliminations.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateSyntaxEquality.
From MetaRocq.SetModel Require Import CandidateTyping NestedCertificate.
Import TemplateConversionContexts.
Set Default Goal Selector "!".

(** A proposal is untrusted. The checker below recomputes its erasure,
    typing, recursion policy and obligations, including those of local
    fixpoints. No typing derivation is needed to run the search. *)
Module NestedReadback.
Module B := TemplateBasicAst.
Local Notation "'let?' x ':=' v 'in' f" :=
  (match v with Some x => f | None => None end)
  (at level 10, x pattern, v at level 100, f at level 200).

Definition reader := context -> Ast.term -> option term -> option (term * term).

Definition level t :=
  match t with tSort s => s | _ => Sort.type0 end.

Definition signature (rec : reader) Γ (d : B.def Ast.term) :=
  let? (A,T) := rec Γ d.(B.dtype) None in
  Some {| dname := d.(B.dname); dtype := A; dsort := level T;
          dbody := tRel 0; rarg := d.(B.rarg) |}.

Definition block (rec : reader) Γ raw :=
  let? sigs := map_option_out (map (signature rec Γ) raw) in
  let Δ := fix_context sigs in
  map_option_out (map (fun pair =>
    let '(d,r) := pair in
    let? (b,_) := rec (Γ ,,, Δ) r.(B.dbody) (Some (lift0 #|Δ| d.(dtype))) in
    Some {| dname := d.(dname); dtype := d.(dtype); dsort := d.(dsort);
            dbody := b; rarg := d.(rarg) |}) (combine sigs raw)).

Definition apply_one (rec : reader) Γ (acc : option (term * term)) x :=
  let? (f,F) := acc in
  match F with
  | tProd na s r A B =>
    let? (a,_) := rec Γ x (Some A) in
    Some (tApp na s r A B f a, B{0 := a})
  | _ => None
  end.

Definition rename_context (names : list aname) (ctx : context) : context :=
  map (fun pair =>
    let '(na,d) := pair in
    {| decl_name := na; decl_sort := d.(decl_sort);
       decl_body := d.(decl_body); decl_type := d.(decl_type) |}) (combine names ctx).

Section Environment.
Variable Σ : global_env_ext.

Definition find (i : inductive) :=
  match lookup_env Σ.1 i.(inductive_mind) with
  | Some (InductiveDecl md) =>
    let? id := nth_error md.(ind_bodies) i.(inductive_ind) in Some (md,id)
  | _ => None end.

Definition synths (rec : reader) Γ xs :=
  map_option_out (map (fun x => option_map fst (rec Γ x None)) xs).

Definition construct (rec : reader) Γ i k u xs :=
  let? (md,id) := find i in
  let? cd := nth_error id.(ind_ctors) k in
  let? args := synths rec Γ xs in
  Some (tConstruct i k u args, cstr_node_type i md cd u args).

Definition read_case (rec : reader) Γ (ci : case_info) (p : Ast.predicate Ast.term) c
    (bs : list (Ast.branch Ast.term)) :=
  let? (md,id) := find ci.(ci_ind) in
  let? ps := synths rec Γ p.(Ast.pparams) in
  let? xs := synths rec Γ (match p.(Ast.pinvert) with Some l => l | None => [] end) in
  let? (a,_) := rec Γ c (Some (tInd ci p.(Ast.puinst) (ps ++ xs))) in
  let ctx := rename_context p.(Ast.pcontext) (ind_predicate_context ci md id) in
  let Δ := case_predicate_context_gen ci md id ps p.(Ast.puinst) p.(Ast.pcontext) in
  let? (R,U) := rec (Γ ,,, Δ) p.(Ast.preturn) None in
  let pred := {| puinst := p.(Ast.puinst); pcontext := ctx; pparams := ps;
                 pindices := xs; psort := level U; preturn := R |} in
  let? brs := map_option_out (map (fun pair =>
    let '(b,cd) := pair in
    let names := b.(Ast.bcontext) in
    let fields := rename_context names (cstr_branch_context ci md cd) in
    let Ξ := case_branch_context_gen ci md ps p.(Ast.puinst) names cd in
    let? (body,_) := rec (Γ ,,, Ξ) b.(Ast.bbody) None in
    Some {| bcontext := fields; bbody := body |}) (combine bs id.(ind_ctors))) in
  Some (tCase ci pred a brs, case_type Δ pred xs a).

Fixpoint read fuel : reader :=
  match fuel with
  | 0 => fun _ _ _ => None
  | S k => fun Γ t expected =>
    let rec := read k in
    match t with
    | Ast.tRel n =>
      let? d := nth_error Γ n in Some (tRel n,lift0 (S n) d.(decl_type))
    | Ast.tSort s => Some (tSort s,tSort (Sort.super s))
    | Ast.tProd na A B =>
      let? (a,ta) := rec Γ A None in
      let? (b,tb) := rec (vass na (level ta) a :: Γ) B None in
      Some (tProd na (level ta) (level tb) a b,tSort (Sort.sort_of_product (level ta) (level tb)))
    | Ast.tLambda na A b =>
      let? (a,ta) := rec Γ A None in
      let '(s,r,cod) := match expected with
        | Some (tProd _ s r _ B) => (s,r,Some B)
        | _ => (level ta,Sort.type0,None) end in
      let? (body,T) := rec (vass na s a :: Γ) b cod in
      let B := match cod with Some B => B | _ => T end in
      (* Imported rules are applied to their parameters without an
         expected type. Recover the result sort from the inferred
         codomain, including universe-polymorphic motives. *)
      let r := match cod, B with
        | Some _, _ => r
        | None, tSort u => Sort.super u
        | None, tApp _ _ _ _ (tSort u) _ _ => u
        | None, tProd _ l h _ _ => Sort.sort_of_product l h
        | _, _ => r end in
      Some (tLambda na s r a B body,tProd na s r a B)
    | Ast.tLetIn na x A b =>
      let? (a,ta) := rec Γ A None in
      let? (v,_) := rec Γ x (Some a) in
      let? (body,T) := rec (vdef na (level ta) v a :: Γ) b None in
      Some (tLetIn na (level ta) v a body T,T{0 := v})
    | Ast.tConst kn u =>
      match lookup_env Σ.1 kn with
      | Some (ConstantDecl cb) => Some (tConst kn u,subst_instance u cb.(cst_type))
      | _ => None end
    | Ast.tInd i u =>
      let? (_,id) := find i in Some (tInd i u [], tSort (subst_instance u id.(ind_sort)))
    | Ast.tConstruct i j u => construct rec Γ i j u []
    | Ast.tApp (Ast.tInd i u) xs =>
      let? (_,id) := find i in
      let? args := synths rec Γ xs in Some (tInd i u args,tSort (subst_instance u id.(ind_sort)))
    | Ast.tApp (Ast.tConstruct i j u) xs => construct rec Γ i j u xs
    | Ast.tApp f xs => fold_left (apply_one rec Γ) xs (rec Γ f None)
    | Ast.tCase ci p c bs => read_case rec Γ ci p c bs
    | Ast.tProj p c =>
      let? (a,T) := rec Γ c None in
      match T with
      | tInd _ u args =>
        let? (_,id) := find p.(proj_ind) in
        let? field := nth_error id.(ind_projs) p.(proj_arg) in
        Some (tProj p u args (subst_instance_sort u field.(proj_sort)) a,
          subst0 (a :: List.rev args) (subst_instance u field.(proj_type)))
      | _ => None end
    | Ast.tFix raw i =>
      let? defs := block rec Γ raw in
      let? d := nth_error defs i in Some (tFix defs i,d.(dtype))
    | _ => None
    end
  end.

Definition propose Γ raw :=
  block (read (size (tFix (map template_guard_definition raw) 0))) Γ raw.


Section Validate.
Context {cf : checker_flags} {gc : GuardChecker}.
Variable decide : context -> mfixpoint -> bool.
Hypothesis sound : forall Γ mf, decide Γ mf = true -> fix_guard Σ Γ mf.
Hypothesis domains : forall Γ mf, wf_local Σ Γ -> decide Γ mf = true ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mf) Γ) mf ->
  All (on_obligation (typing Σ) Γ) (guard_obligations Σ mf) ->
  All (fun ob => Σ ⨾ Γ ,,, fix_context mf ,,, ob_ctx ob ⊢ ob_term ob : ob_type ob)
    (domain_obligations Σ mf).

Definition validate Γ raw :=
  match propose Γ raw with
  | Some out =>
    if eqb_template_term (Ast.tFix (map template_erased_definition out) 0) (Ast.tFix raw 0)
    then CandidateTyping.certificate Σ decide (size (tFix out 0)) Γ out
    else false
  | None => false end.

Theorem validate_sound Γ raw :
  wf_local Σ Γ -> validate Γ raw = true ->
  ∑ chosen : mfixpoint, ProofProduct
    (map template_erased_definition chosen = raw)
    (forall n d, nth_error chosen n = Some d -> Σ ⨾ Γ ⊢ tFix chosen n : d.(dtype)).
Proof.
  intros local. unfold validate. destruct (propose Γ raw) as [out|]; [|discriminate].
  destruct (eqb_template_term (Ast.tFix (map template_erased_definition out) 0)
    (Ast.tFix raw 0)) eqn:test; [|discriminate].
  assert (same : map template_erased_definition out = raw).
  { destruct (eqb_template_term_spec (Ast.tFix (map template_erased_definition out) 0)
    (Ast.tFix raw 0)) as [same|]; [now injection same|discriminate]. }
  intro ok. exists out. split; [exact same|].
  exact (CandidateTyping.certificate_sound Σ decide sound domains _ Γ out local ok).
Qed.

Definition run ds Γ co ctx raw :=
  NestedCertificate.run Σ ds co ctx raw && negb co && validate Γ raw.

Theorem blocks ds Γ co raw :
  direct_recursive_witness_at (Σ:=Σ) (run ds Γ) Γ co raw.
Proof.
  intros initial erased local _ _ [[_ fixonly]%andb_prop ok]%andb_prop.
  destruct co; [discriminate|]. constructor. rewrite erased.
  exact (validate_sound Γ raw local ok).
Qed.

End Validate.
End Environment.
End NestedReadback.
