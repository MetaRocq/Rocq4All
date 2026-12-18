(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification PCUICPositivityDefault.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingData.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape PCUICStructuralGuard.
From MetaRocq.SetModel Require Import NestedMvpElab NestedMvpInfer.
Require Import TypingTransparent.

#[local] Existing Instance NestedMvpInfer.mvp_orc_none.
#[local] Existing Instance NestedMvpInfer.mvp_up_none_sound.

(** A concrete obstruction to well-formedness of the current reannotation.
    The input is newest first. Elaborating a suffix gives precisely the
    corresponding suffix of the full elaboration, so only the declarations
    up to and including [Pos.compare_cont] need to be evaluated. *)
Definition compare_cont_name : kername := (MPdot (MPfile ["PosDef"; "BinNums"; "Corelib"]) "Pos", "compare_cont").
Fixpoint compare_cont_suffix (ds : NT.Env.global_declarations) :=
  match ds with
  | [] => []
  | (kn, _) :: tl => if eqb kn compare_cont_name then ds else compare_cont_suffix tl
  end.
Definition elaborate (annot : kername * NT.Env.global_decl -> kername * global_decl) ds :=
  mvp_elab_env_b (map annot ds).
Definition compare_cont_env := elaborate Annotation.annotate_global_uncached (compare_cont_suffix Input.decls).
Definition check_head_fix (u : ContextSet.t) (ds : global_declarations) :=
 match ds with
 | (kn, ConstantDecl cb) :: rest => match cb.(cst_body) with
    | Some (tFix fs _) =>
      (kn == compare_cont_name, GuardDef.structural_guard Fix
        (mk_global_env u rest Retroknowledge.empty) fs)
    | _ => (false,false) end
 | _ => (false,false) end.

Lemma fix_guard_necessary {cf : checker_flags} :
  forall Σ Γ t T, @typing cf structural_guard_checker Σ Γ t T ->
  match t with
  | tFix fs _ => GuardDef.structural_guard Fix Σ.1 fs = true
  | _ => True
  end.
Proof.
  fix IH 5. intros Σ Γ t T h. destruct h; try exact I.
  - apply (proj1 (structural_guard_spec Fix Σ Γ mfix)). assumption.
  - eapply (IH Σ Γ t). eassumption.
  - eapply (IH Σ Γ t). eassumption.
  - eapply (IH Σ Γ t). eassumption.
Qed.

#[local] Existing Instance structural_guard_checker.
#[local] Existing Instance pcuic_positivity_criterion.
Definition univs := transparent_program.1.(NT.Env.universes).

Lemma check_head_fix_wf {cf : checker_flags} u ds :
  on_global_decls (lift_typing typing) u Retroknowledge.empty ds ->
  check_head_fix u ds = (true, false) -> False.
Proof.
  intros h. destruct h as [|rest kn [cb|md] hr hd]; try discriminate.
  pose proof (on_global_decl_d _ _ _ _ _ _ hd) as hon.
  cbn in hon. unfold on_constant_decl in hon. destruct hon as [[hb _] _].
  unfold check_head_fix. cbn in hb |- *.
  destruct (cst_body cb) as [b|]; [|discriminate].
  destruct b; try discriminate. intros he.
  pose proof (fix_guard_necessary _ _ _ _ hb) as hg.
  cbn [fst] in hg.
  pose proof (f_equal snd he) as hn. exact (diff_true_false (eq_trans (eq_sym hg) hn)).
Qed.

Lemma compare_cont_suffix_split ds : exists pre, ds = pre ++ compare_cont_suffix ds.
Proof.
  induction ds as [|[kn d] ds [pre h]]; [now exists []|].
  cbn. destruct (eqb kn compare_cont_name).
  - now exists [].
  - exists ((kn,d)::pre). cbn. now rw -h.
Qed.

Lemma elab_suffix annot ds pre :
  exists pre', elaborate annot (pre ++ ds) = pre' ++ elaborate annot ds.
Proof.
  induction pre as [|a pre [pre' h]]; [now exists []|].
  unfold elaborate, mvp_elab_env_b in h |- *. cbn [app map fold_right].
  rw h. eexists (_ :: pre'). reflexivity.
Qed.

Lemma suffix_wf {cf : checker_flags} u pre ds :
  on_global_decls (lift_typing typing) u Retroknowledge.empty (pre ++ ds) ->
  on_global_decls (lift_typing typing) u Retroknowledge.empty ds.
Proof.
  induction pre as [|[kn d] pre IH]; [exact (fun h => h)|].
  cbn [app]. intros h. inversion h; subst. apply IH. assumption.
Qed.

(** [compare_cont r x y] recurses on [y] (argument 2, zero-based).
    The outer match scrutinizes [x] (de Bruijn index 1 under three lambdas).
    [FixShape.def_shape_lk] requires a match on [y] (index 0 here). *)
Definition head_match (ds : global_declarations) :=
 match ds with
 | (kn, ConstantDecl cb) :: _ => match cb.(cst_body) with
    | Some (tFix [d] 0) =>
      let '(n,t) := FixShape.peel_lambdas (FixShape.guard_skeleton_def d).(dbody) in
      match t with
      | tCase _ _ (tRel i) _ => Some (d.(rarg), n, i)
      | _ => None end
    | _ => None end
 | _ => None end.

Example compare_cont_head_match : head_match compare_cont_env = Some (2, 3, 1).
Proof. vm_compute. reflexivity. Qed.

Example compare_cont_rejected : check_head_fix univs compare_cont_env = (true, false).
Proof. vm_compute. reflexivity. Qed.

Lemma guard_failure_not_wf {cf : checker_flags} u annot ds pre :
  check_head_fix u (elaborate annot (compare_cont_suffix ds)) = (true, false) ->
  wf (mk_global_env u (pre ++ elaborate annot ds) Retroknowledge.empty) -> False.
Proof.
  intros failed [_ hd].
  destruct (compare_cont_suffix_split ds) as [prefix h].
  destruct (elab_suffix annot (compare_cont_suffix ds) prefix) as [pre' e].
  apply (check_head_fix_wf (cf:=cf) u (elaborate annot (compare_cont_suffix ds))); [|exact failed].
  apply (suffix_wf u pre'). rw -e -h. exact (suffix_wf u pre _ hd).
Qed.

Theorem transparent_not_wf {cf : checker_flags} pre :
  wf (mk_global_env univs (pre ++ elaborate Annotation.annotate_global_uncached Input.decls) Retroknowledge.empty) -> False.
Proof.
  exact (guard_failure_not_wf univs Annotation.annotate_global_uncached
           Input.decls pre compare_cont_rejected).
Qed.

(** The obstruction is already present in the smaller quotation. It
    persists when the elaborated typing block is added at the head. *)
Definition original_deps :=
  filter (fun d => negb (eqb d.1 native_owner.(inductive_mind))) native_env.(NT.Env.declarations).

Example original_compare_cont_rejected :
  check_head_fix native_env.(NT.Env.universes)
    (elaborate annotate_global (compare_cont_suffix original_deps)) = (true, false).
Proof. vm_compute. reflexivity. Qed.

Theorem original_not_wf {cf : checker_flags} pre :
  wf (mk_global_env native_env.(NT.Env.universes)
        (pre ++ elaborate annotate_global original_deps) Retroknowledge.empty) -> False.
Proof.
  exact (guard_failure_not_wf native_env.(NT.Env.universes) annotate_global
           original_deps pre original_compare_cont_rejected).
Qed.
