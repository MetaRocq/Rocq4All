(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification
  PCUICGuardObligations PCUICInstDef PCUICSigmaCalculus PCUICClosed PCUICInstConv
  PCUICRenameConv PCUICRecursionSyntax PCUICUnivSubst PCUICAnnotationSkeleton
  PCUICGuardCorrectSpec PCUICFixObligation PCUICContextSubst PCUICBodyWeakeningEnv.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape PCUICStructuralGuard PCUICNestedListGuard
  PCUICGuardCorrectProofs PCUICFixShapeSkeleton PCUICFixShapeInst PCUICFixShapeAlpha
  PCUICFixShapeUnivSubst PCUICStructuralGuardCorrect TemplateStructuralGuard.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification.
Set Default Goal Selector "!".

(** Closure tests shared by the structural extension and closed replay. *)
Module ClosedBlock.
Definition closed_obligation (o : fix_obligation) :=
  closedn_ctx 0 o.(ob_ctx) &&
  closedn #|o.(ob_ctx)| o.(ob_term) &&
  closedn #|o.(ob_ctx)| o.(ob_type).

Lemma closed_obligation_inst σ o :
  closed_obligation o = true -> inst_ob σ o = o.
Proof.
  destruct o as [Δ t A s]. unfold closed_obligation, inst_ob. cbn [ob_ctx ob_term ob_type ob_sort].
  intros ok. apply andb_prop in ok as [ok hA]. apply andb_prop in ok as [hΔ ht].
  have ctx : inst_context σ Δ = Δ.
  { clear t A ht hA. induction Δ as [|d Δ ih]; [reflexivity|].
    rw closedn_ctx_cons in hΔ. apply andb_prop in hΔ as [rest cl].
    rw inst_context_snoc (ih rest) -up_Upn (inst_closed_decl #|Δ| σ d cl). reflexivity. }
  rw ctx !up_Upn (inst_closed σ _ _ ht) (inst_closed σ _ _ hA). reflexivity.
Qed.

Definition canonical_def (d : def sort term) :=
  let ty := RecursionSyntax.strip_up_s d.(dtype) d.(dsort) in
  {| dname := d.(dname); dtype := ty.1; dsort := ty.2;
     dbody := d.(dbody); rarg := d.(rarg) |}.

Lemma strip_su u t : forall s, RecursionSyntax.strip_up_s (subst_instance u t) (subst_instance_sort u s) =
  (subst_instance u (RecursionSyntax.strip_up_s t s).1,
   subst_instance_sort u (RecursionSyntax.strip_up_s t s).2).
Proof. induction t; intro level; try reflexivity. apply IHt. Qed.

Definition fixed_decl (d : context_decl) :=
  closedu_sort 0 d.(decl_sort) && test_decl (closedu 0) d.

Definition fixed_ob (o : fix_obligation) :=
  forallb fixed_decl o.(ob_ctx) && closedu 0 o.(ob_term) &&
  closedu 0 o.(ob_type) && closedu_sort 0 o.(ob_sort).

Lemma fixed_ob_su u o : fixed_ob o = true -> si_ob u o = o.
Proof.
  destruct o as [Δ t A s]. unfold fixed_ob, si_ob. cbn [ob_ctx ob_term ob_type ob_sort].
  intros ok. repeat rw andb_true_iff in ok. destruct ok as [[[ctx ht] hA] hs].
  assert (same : subst_instance u Δ = Δ).
  { induction Δ as [|[na [b|] T r] Δ ih]; [reflexivity| |].
    all: cbn [forallb] in ctx; apply andb_prop in ctx as [d rest];
      rw subst_instance_context_cons (ih rest); f_equal;
      unfold fixed_decl, test_decl in d; cbn in d; repeat rw andb_true_iff in d;
      destruct d as [sr hT].
    - destruct hT as [hb hT].
      change (vdef na (subst_instance_sort u r) (subst_instance u b) (subst_instance u T) =
              vdef na r b T).
      now rw (closedu_subst_instance u _ hb) (closedu_subst_instance u _ hT) (closedu_subst_instance_univ u _ sr).
    - change (vass na (subst_instance_sort u r) (subst_instance u T) = vass na r T).
      now rw (closedu_subst_instance u _ hT) (closedu_subst_instance_univ u _ sr). }
  now rw same (closedu_subst_instance u _ ht) (closedu_subst_instance u _ hA)
    (closedu_subst_instance_univ u _ hs).
Qed.

End ClosedBlock.

(** The same two inductives must justify both checks. A local list
    fixpoint consumes a field of the outer constructor. Its element is
    smaller for the outer call and its tail for the local call. *)
Module NestedStructural.
Import FixShape NestedListGuard ClosedBlock.

Definition keys (mf : mfixpoint) : option (kername * kername) :=
  match mf with
  | [d] =>
    match def_kn d, d.(dbody) with
    | Some tree, tLambda _ _ _ _ _ (tCase _ _ _ brs) =>
      match leaf_doms brs with
      | tInd i _ _ :: _ => Some (tree, i.(inductive_mind))
      | _ => None
      end
    | _, _ => None
    end
  | _ => None
  end.

Definition usable (md : mutual_inductive_body) :=
  existsb (fun b => match b.(ind_kelim) with Some _ => true | None => false end) md.(ind_bodies).

Definition dependencies (lk : kername -> option mutual_inductive_body) mf :=
  match keys mf with
  | Some (a,b) =>
    match lk a, lk b with
    | Some tree, Some container =>
      if negb (a == b) && usable tree && usable container
      then Some (add_global_decl
        (add_global_decl empty_global_env (b, InductiveDecl container))
        (a, InductiveDecl tree))
      else None
    | _, _ => None
    end
  | _ => None
  end.

Definition nested lk mf :=
  closedn 0 (tFix mf 0) && closedu 0 (tFix mf 0) &&
  match dependencies lk mf with
  | Some local_env => nested_listb local_env mf
  | None => false
  end.

Definition read (Σ : global_env) kn :=
  option_map guard_block_without_projections (skeleton_lookup_ind Σ kn).

Definition accepts (Σ : global_env) mf :=
  if skeleton_accepted Σ mf then true else nested (read Σ) (map guard_skeleton_def mf).

Definition annotated (Σ : global_env) mf :=
  let block := map canonical_def mf in
  let obs := nested_obligations block in
  match dependencies (lookup_ind Σ) (map guard_skeleton_def mf) with
  | Some local_env =>
    if closedn 0 (tFix block 0) && closedu 0 (tFix block 0) &&
       nested_listb local_env block && forallb closed_obligation obs && forallb fixed_ob obs
    then Some obs else None
  | None => None
  end.

Definition obligations Σ mf :=
  if skeleton_accepted Σ mf then fix_obligation_list Σ mf
  else match annotated Σ mf with Some obs => obs | None => [annotation_mismatch] end.

Definition checker : GuardChecker :=
  {| guard := fun b Σ _ mf =>
       match b with Fix => accepts Σ.1 mf = true | CoFix => False end;
     guard_obligations := fun Σ => obligations Σ.1;
     guard_depth := fun _ d => PCUICGuardDepth.def_depth d |}.

Definition template : TemplateGuardChecker :=
  {| template_guard := fun _ _ _ ds co _ defs =>
      if co then false else
      if template_structural_fix_guard ds defs then true
      else nested (template_guard_lookup ds) (map template_guard_definition defs) |}.

End NestedStructural.
