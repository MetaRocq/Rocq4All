(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateConversionFoundations.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuardTests
  TemplateDirectListGuardSoundness TemplateThunkSoundness PCUICStructuralCallbacks.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets ModelInterp
  ModelFix ModelMutualGuard.

Module MutualTests (Import Z : IZFU).
Module C := NoChoice Z.
Module U := ModelMutualGuard.ModelMutualGuard Z C.
Import U U.Ls U.Ls.L U.Nested.
Set Default Goal Selector "!".

(** Both functions consume two successors and then call the other
    member. Under the two case fields and the major, #3 names the
    second member and #4 names the first. *)
Definition inner_at n := case_nat (tRel 0)
  (case_nat (tRel 0) (PCUICStructuralGuardTests.app (tRel n) (tRel 0))).
Definition member_at n := def_nat g_sort (PCUICStructuralGuardTests.lam (inner_at n)).
Definition pair_defs := [member_at 3; member_at 4].
Definition staged :=
  match PCUICToTemplate.trans_global_decls g_env.(declarations) with
  | Some ds => stage_completed ds
  | None => stage_completed []
  end.

Example checked_pair : checked [] staged pair_defs.
Proof. left. vm_compute. reflexivity. Qed.

(** This example reaches the callback route without a prior structural
    success. Use its actual scan in the model proof below. *)
Example pair_callback :
  StructuralCallbacks.Base.accepts g_env pair_defs = false /\
  StructuralCallbacks.extra staged (erased pair_defs) = true.
Proof. vm_compute. split; reflexivity. Qed.

Example old_major_rejected :
  ~ checked [] staged [member_at 3; def_nat g_sort (PCUICStructuralGuardTests.lam
    (case_nat (tRel 0) (case_nat (tRel 0)
      (PCUICStructuralGuardTests.app (tRel 4) (tRel 2)))))].
Proof. vm_compute. intros [e|e]; discriminate. Qed.

Definition suc x := Ast.tApp (Ast.tConstruct (mkInd nat_kn 0) 1 []) [x].
Lemma cross_edge x :
  DirectListSoundness.block_call ThunkSoundness.force (erased pair_defs) x (suc (suc x)).
Proof.
  exists (template_erased_definition (member_at 3)), [].
  split; [now left|]. split; [reflexivity|].
  apply DirectListSoundness.under.
  eapply DirectListSoundness.branch_call with (i:=1) (u:=[]) (args:=[suc x]) (fields:=[suc x]).
  - reflexivity.
  - apply DirectListSoundness.reference. reflexivity.
  - reflexivity.
  - apply incl_refl.
  - eapply DirectListSoundness.branch_call with (i:=1) (u:=[]) (args:=[x]) (fields:=[x]).
    + reflexivity.
    + apply DirectListSoundness.reference. reflexivity.
    + reflexivity.
    + apply incl_refl.
    + eapply DirectListSoundness.here with (i:=0) (x:=Ast.tRel 0).
      * constructor.
      * reflexivity.
      * reflexivity.
      * apply DirectListSoundness.reference. reflexivity.
Qed.
Section Meaning.
Context (g : genv) (v : valuation) (γ : nat -> ZFSet).
Let N := g.(g_ind) (mkInd nat_kn 0) g_inst v [].
Let Ovalue := g.(g_ctor) (mkInd nat_kn 0) 0 g_inst v [].
Let field x := nth 0 (g.(g_branch) (mkInd nat_kn 0) 1 g_inst v [] [] x) ∅.
Context (pred : ZFSet -> option ZFSet) (code : ZFSet -> Ast.term)
  (zero_ok : Ovalue ∈ N)
  (view : forall x, x ∈ N ->
     match pred x with
     | None => forall a b, case_sel x [a;b] ≡ a
     | Some y => y ∈ N ∧ field x ≡ y ∧ holds (code x = suc (code y)) ∧
                   forall a b, case_sel x [a;b] ≡ b
     end).

Definition arity (_ : nat) := 1.
Definition body_at k := inner_at (3+k).
Definition other k := 1-k.
Definition child k (y : ZFSet) : fnode := (other k,⟨y;∅⟩).
Definition children (t : fnode) :=
  match pred (pfst t.2) with
  | Some x => match pred x with Some y => [child t.1 y] | None => [] end
  | None => []
  end.
Definition answer (_ : fnode) (ys : list ZFSet) := nth 0 ys Ovalue.
Definition represents (t : fnode) (w : Ast.term) := holds (w = code (pfst t.2)).
Let D := fnodes g v γ pair_defs arity.
Let B := fconcl g v γ pair_defs arity.

Lemma domain k e : D (k,e) -> holds (k < 2) ∧ pfst e ∈ N.
Proof.
  unfold D, fnodes. cbn [fst snd]. change (#|pair_defs|) with 2.
  destruct (k <? 2) eqn:bound; [|intros []].
  apply Nat.ltb_lt in bound. intro he. split; [now constructor|].
  assert (ty : fdty pair_defs k = tProd g_name g_sort g_sort natT natT).
  { destruct k as [|[|k]]; try reflexivity; lia. }
  rw ty in he.
  destruct (fstS (in_dsetn_prod g v 0 g_name g_sort g_sort natT natT γ e eq_refl) he)
    as [a [ha [tail [_ eqa]]]].
  exact (transpS (fun x => x ∈ N) (sym (trans (fequal pfst eqa) (pfst_pair _ _))) ha).
Qed.

Lemma child_valid k y : y ∈ N -> D (child k y).
Proof.
  intro hy. unfold child, other. destruct k; cbn [Nat.sub].
  all:
    apply (sndS (in_dsetn_prod g v 0 g_name g_sort g_sort natT natT γ _ eq_refl));
    exists y; split; try exact hy.
  all: exists ∅; split; [exact empty_in_oneS|reflexivity].
Qed.

Lemma result k e : k < 2 -> B (k,e) ≡ N.
Proof. destruct k as [|[|k]]; intro hk; try reflexivity; lia. Qed.

Lemma pair_rules : local_rules D B pair_defs represents children answer.
Proof.
  split.
  - intros t _. exists (code (pfst t.2)). constructor. reflexivity.
  - split.
    + intros [k e] major dt [same] c mem. subst major.
      destruct (domain _ _ dt) as [_ h].
      unfold children in mem. cbn [fst snd] in *.
      pose proof (view _ h) as vx.
      destruct (pred (pfst e)) as [x|]; [|contradiction].
      destruct vx as [hx [_ [[cx] _]]]. pose proof (view _ hx) as vy.
      destruct (pred x) as [y|]; [|contradiction].
      destruct vy as [hy [_ [[cy] _]]]. destruct mem as [<-|[]].
      split; [exact (child_valid k y hy)|]. exists (code y). split.
      * exact (transpS (fun z => holds (code y = code z)) (sym (pfst_pair y ∅))
          (proven _ eq_refl)).
      * constructor. cbn [fst snd]. rw cx cy. apply cross_edge.
    + intros [k e] dt ys fit. destruct (domain k e dt) as [[hk] _].
      refine (transpS (fun X => answer (k,e) ys ∈ X) (sym (result k e hk)) _).
      unfold children in fit. cbn [fst snd] in fit.
      destruct (pred (pfst e)) as [x|]; [destruct (pred x) as [y|]|];
        destruct ys as [|a ys]; cbn [answers_fit] in fit; try exact zero_ok; try solve [destruct fit].
      exact (transpS (fun X => a ∈ X) (result (other k) _ ltac:(unfold other; lia)) (fstS fit)).
Qed.

Lemma pair_equations : equations g v γ pair_defs arity body_at children answer.
Proof.
  intros l len _ [k e] dt. destruct (domain _ _ dt) as [[hk] h].
  pose (f := nth (other k) l ∅).
  assert (body : finner g v γ pair_defs arity body_at l (k,e) ≡
    case_sel (pfst e) [Ovalue;case_sel (field (pfst e))
      [Ovalue;app f (field (field (pfst e)))]]).
  { destruct l as [|a [|b [|z l]]]; try discriminate.
    destruct k as [|[|k]]; try reflexivity; lia. }
  refine (trans _ (sym body)).
  unfold children. cbn [fst snd]. pose proof (view _ h) as vx.
  destruct (pred (pfst e)) as [x|]; [|exact (sym (vx _ _))].
  destruct vx as [hx [ex [_ select]]].
  refine (trans _ (sym (select _ _))).
  refine (trans _ (sym (fequal (fun z => case_sel z [Ovalue;app f (field z)]) ex))).
  pose proof (view _ hx) as vy.
  destruct (pred x) as [y|]; [|exact (sym (vy _ _))].
  destruct vy as [_ [ey [_ select']]].
  refine (trans _ (sym (select' _ _))).
  refine (trans _ (sym (fequal (app f) ey))).
  refine (trans _ (fequal (app f) (pfst_pair y ∅))).
  destruct k as [|[|k]]; try reflexivity; lia.
Qed.

(** These are the ordinary semantic premises supplied by typing.
    The two functions are never assumed to satisfy their own equations. *)
Theorem pair_unique
    (ok : forall k, k < 2 -> headok g v γ (fdty pair_defs k))
    (dom : dom_ok g v γ pair_defs)
    (body : forall l, #|l| = 2 -> table_ok g v γ pair_defs l ->
      forall k, k < 2 ->
      interp g v (ctx_env 2 (List.rev l) γ) (fdbody pair_defs k) ∈
        interp g v γ (fdty pair_defs k)) :
  exS (list ZFSet) (uniqueS (fix_sol 2 (fix_tys g v γ pair_defs) (fix_bods g v γ pair_defs))).
Proof.
  refine (callback_solution g v γ pair_defs arity body_at represents children answer
    staged (proj2 pair_callback) _ _ ok dom body pair_rules pair_equations).
  - intros [|[|k]] hk; try reflexivity. change (S (S k) < 2) in hk. lia.
  - intros [|[|k]] hk; try reflexivity. change (S (S k) < 2) in hk. lia.
Qed.
End Meaning.
End MutualTests.
