(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICPropTypeFunctions PCUICPropTypeFunctionExamples.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelTracePrincipal.

(** Fundamental theorem for the isolated dependent-function subsystem.
    This includes candidate Prop <= Type, nonidentical beta annotations,
    eta and computed-root reflection. It is NOT soundness of all PCUIC:
    globals, inductives, quotients, recursion and arity lifts are absent. *)
Module ModelTraceFunctionsSound (Import Z : IZFU).
Include ModelTracePrincipal.ModelTracePrincipal Z.
Import L.
Module F := PCUICPropTypeFunctions.PropTypeFunctions.
Set Default Goal Selector "!".

Lemma sort_equality_concrete phi v s s' : satisfies v phi -> eq_sort phi s s' ->
  Sort.to_csort v s = Sort.to_csort v s'.
Proof.
  intros hv same. destruct s, s'; cbn in same |- *; try contradiction; try reflexivity.
  f_equal. exact (same v hv).
Qed.

Theorem functions_sound Σ g :
  (forall Γ t T, F.typing Σ Γ t T -> Box (typed Σ g Γ t T)) ×
  (forall Γ t u T, F.conversion Σ Γ t u T -> Box (equal Σ g Γ t u)).
Proof.
  apply (F.typing_conversion_mut Σ
    (fun Γ t T _ => Box (typed Σ g Γ t T))
    (fun Γ t u T _ => Box (equal Σ g Γ t u))).
  - intros Γ n d lookup. constructor. apply typed_atom; [reflexivity | ].
    exact (holds_rel Σ g Γ n d lookup).
  - intros Γ s. constructor. apply typed_atom; [reflexivity | ]. exact (holds_sort Σ g Γ s).
  - intros Γ na sA sB A B hA [domain] hB [fibers]. constructor.
    apply typed_atom; [reflexivity | ]. exact (holds_product Σ g Γ na sA sB A B (fstS domain) (fstS fibers)).
  - intros Γ na sA sB A B body hA [domain] hB [fibers] ht [value]. constructor.
    exact (typed_lambda Σ g Γ na sA sB A B body fibers value).
  - intros Γ na sA sB A B fn arg hA [domain] hB [fibers] hf [function] ha [argument].
    constructor. apply typed_atom; [reflexivity | ].
    exact (holds_application Σ g Γ na sA sB A B fn arg (fstS function) (fstS argument)).
  - intros Γ na sB b B body T hb [value] ht [body_ok]. constructor.
    apply typed_atom; [reflexivity | ]. exact (holds_let Σ g Γ na sB b B body T (fstS value) (fstS body_ok)).
  - intros Γ A s s' hA [sorted] below. constructor. apply typed_atom; [reflexivity | ].
    exact (holds_lift Σ g Γ A s s' below (fstS sorted)).
  - intros Γ t A s s' ht [value] hA [sorted] below. constructor. exact (typed_raise Σ g Γ t A s s' value).
  - intros Γ t A s s' ht [value] hA [sorted] below. constructor. exact (typed_lower Σ g Γ t A s s' value).
  - intros Γ t A B s ht [value] hB [sorted] hc [codes]. constructor.
    exact (typed_conversion Σ g Γ t A B value codes).
  - intros Γ na na' A A' s s' upper t T ht [sorted] below below' hc [domain_eq] hb [body].
    constructor.
    assert (contexts : forall v γ, satisfies v (global_ext_constraints Σ) ->
      sat_ctx g v γ (Γ ,, vass na' s' A') -> sat_ctx g v γ (Γ ,, vass na s A)).
    { intros v γ valid [tail [head _]].
      split; [exact tail | ]. split; [ | exact ttS].
      exact (transpS (fun X => γ 0 ∈ X)
        (sym (domain_eq v (fun n => γ (S n)) valid tail)) head). }
    destruct body as [member principal_eq]. split.
    + intros v γ valid assignment. exact (member v γ valid (contexts v γ valid assignment)).
    + intros name dom cod domain family content shape v γ valid assignment.
      exact (principal_eq name dom cod domain family content shape
        v γ valid (contexts v γ valid assignment)).
  - intros Γ t T ht [value]. constructor. intros v γ hv hγ. reflexivity.
  - intros Γ t u T hc [same]. constructor. exact (equal_symmetric Σ g Γ t u same).
  - intros Γ t u w T hc [left] hc' [right]. constructor.
    intros v γ hv hγ. exact (trans (left v γ hv hγ) (right v γ hv hγ)).
  - intros Γ t u A B s hc [same] hB [sorted] hAB [codes]. constructor. exact same.
  - intros Γ t u A s s' hc [same] hA [sorted] below. constructor. exact same.
  - intros Γ t u A s s' hc [same] hA [sorted] below. constructor. exact same.
  - intros Γ na sA sB A B na' sA' sB' A' B' body arg
      hA [domain] hB [fibers] ht [values] ha [argument] hf [function]. constructor.
    exact (equal_beta_general Σ g Γ na sA sB A B na' sA' sB' A' B' body arg
      function argument fibers values).
  - intros Γ na sB b B body T ht [value]. constructor. exact (equal_zeta Σ g Γ na sB b B body T).
  - intros Γ index decl body lookup definition. constructor.
    intros v γ valid assignment.
    destruct (sat_ctx_nth g v Γ γ index decl assignment lookup) as [_ same].
    rewrite definition in same.
    cbn [interp]. exact (trans same (sym (interp_lift0 _ _ _ _ _))).
  - intros Γ na sA sB A B fn hf [function]. constructor.
    exact (equal_eta Σ g Γ na sA sB A B fn (fstS function)).
  - intros Γ A s ht [value]. constructor. intros v γ hv hγ. reflexivity.
  - intros Γ A s s' s'' ht [value] below below'. constructor. intros v γ hv hγ. reflexivity.
  - intros Γ A B s s' hc [same] below. constructor. exact same.
  - intros Γ na sA sB sB' A B hA [domain] hB [fibers] below. constructor.
    exact (equal_product_codomain Σ g Γ na sA sB sB' A B below (fstS fibers)).
  - intros Γ na sA sA' sB A B hA [domain] hB [fibers] below. constructor.
    exact (equal_product_domain Σ g Γ na sA sA' sB A B below (fstS fibers)).
  - intros Γ na na' sA sB sA' sB' A A' B B' relevance domain_sort family_sort
      ht [value] ht' [value'] hA [domains] hB [fibers].
    constructor. intros v γ hv hγ. cbn [interp].
    assert (levels : lvl v (Sort.sort_of_product sA sB) =
        lvl v (Sort.sort_of_product sA' sB')).
    { unfold lvl. rewrite !to_csort_sort_of_product.
      rewrite (sort_equality_concrete _ _ _ _ hv domain_sort).
      now rewrite (sort_equality_concrete _ _ _ _ hv family_sort). }
    rewrite levels. apply trace_pi_ext.
    + exact (domains v γ hv hγ).
    + intros a ha. apply (fibers v (scons a γ) hv). cbn.
      split; [exact hγ | ]. split; [exact ha | exact ttS].
  - intros Γ na sA sB A A' B B' t u ht [value] ht' [value'] hA [domains] hb [bodies].
    constructor. intros v γ hv hγ. cbn [interp]. apply trace_lam_ext_domain.
    + exact (domains v γ hv hγ).
    + intros a ha. apply (bodies v (scons a γ) hv). cbn.
      split; [exact hγ | ]. split; [exact ha | exact ttS].
  - intros Γ na sA sB A B f f' a a' ht [value] ht' [value'] hf [functions] ha [arguments].
    constructor. intros v γ hv hγ. cbn [interp].
    exact (trans (fequal (fun F => trace_app F (interp g v γ a)) (functions v γ hv hγ))
      (fequal (fun x => trace_app (interp g v γ f') x) (arguments v γ hv hγ))).
  - intros Γ t u T hT [sorted] ht [left] hu [right]. constructor.
    intros v γ hv hγ. apply (oneS_unique (interp g v γ T) _ _).
    + apply ZFinpower. exact ((fstS sorted) v γ hv hγ).
    + exact ((fstS left) v γ hv hγ).
    + exact ((fstS right) v γ hv hγ).
  - intros Γ s s' same. constructor. intros v γ hv hγ. cbn [interp].
    unfold interp_sort. rewrite (sort_equality_concrete _ _ _ _ hv same). reflexivity.
  - intros Γ A s r s' r' ht [value] sources targets below below'.
    constructor. intros v γ hv hγ. reflexivity.
  - intros Γ na na' sA sB A B relevance ht [left] ht' [right].
    constructor. intros v γ hv hγ. reflexivity.
Qed.

(** If a universe belonged to itself, it would contain its own Russell
    subset by power-set closure and transitivity. *)
Lemma universe_not_in_itself n : 𝕍 n ∈ 𝕍 n -> FalseS.
Proof.
  intros self.
  set (r := ZFcomp (𝕍 n) (fun x => x ∈ x -> FalseS)).
  assert (inside : r ∈ 𝕍 n).
  { apply (ZFuniv_trans n r (𝒫 (𝕍 n))).
    - apply ZFinpower. intros x member.
      exact (fstS ((fstS (ZFincomp (𝕍 n) (fun y => y ∈ y -> FalseS) x)) member)).
    - now apply ZFuniv_power. }
  assert (not_self : r ∈ r -> FalseS).
  { intro member.
    exact (sndS ((fstS (ZFincomp (𝕍 n) (fun y => y ∈ y -> FalseS) r)) member) member). }
  apply not_self.
  unfold r at 2. apply ZFincomp. exact (mkAndS inside not_self).
Qed.

Lemma universe_levels_separate n m : n <> m -> 𝕍 n ≡ 𝕍 m -> FalseS.
Proof.
  intros different same.
  assert (strict : (n < m)%nat -> 𝕍 n ≡ 𝕍 m -> FalseS).
  { intros less equal.
    apply (universe_not_in_itself n).
    refine (transpS (fun X => 𝕍 n ∈ X) (sym equal) _).
    apply (univ_le_incl (n := S n) (m := m)); [lia | apply ZFuniv_hierarchy]. }
  destruct (Compare_dec.le_lt_dec n m) as [le|gt].
  - apply strict; [lia | exact same].
  - apply (universe_not_in_itself m).
    refine (transpS (fun X => 𝕍 m ∈ X) same _).
    apply (univ_le_incl (n := S m) (m := n)); [lia | apply ZFuniv_hierarchy].
Qed.

(** A valuation and a satisfying local assignment witness a refutation. *)
Lemma universe_code_refutation Σ g Γ u w T v γ :
  satisfies v (global_ext_constraints Σ) ->
  sat_ctx g v γ Γ ->
  val v u <> val v w ->
  F.conversion Σ Γ (tSort (Sort.sType u)) (tSort (Sort.sType w)) T -> FalseS.
Proof.
  intros valid assignment different converts.
  destruct (snd (functions_sound Σ g) _ _ _ _ converts) as [same].
  apply (universe_levels_separate (val v u) (val v w) different).
  exact (same v γ valid assignment).
Qed.

Theorem closed_type_sort_conversion_iff Σ (g : genv) u w :
  (F.conversion Σ [] (tSort (Sort.sType u)) (tSort (Sort.sType w))
    (tSort (Sort.super (Sort.sType w))) -> eq_universe (global_ext_constraints Σ) u w) *
  (eq_universe (global_ext_constraints Σ) u w ->
    F.conversion Σ [] (tSort (Sort.sType u)) (tSort (Sort.sType w))
    (tSort (Sort.super (Sort.sType w)))).
Proof.
  split.
  - intros converts v valid.
    destruct (PeanoNat.Nat.eq_dec (val v u) (val v w)) as [same|different].
    + exact same.
    + destruct (universe_code_refutation Σ g [] u w _ v (fun _ => ∅)
        valid ttS different converts).
  - intro equal. now apply F.cv_sort.
Qed.

Lemma prop_space_not_universe n : 𝒫 oneS ≡ 𝕍 n -> FalseS.
Proof.
  intro same. apply (universe_not_in_itself n).
  exact (transpS (fun X => X ∈ 𝕍 n) same (prop_in_univ n)).
Qed.

Lemma prop_type_code_refutation Σ g Γ u T v γ :
  satisfies v (global_ext_constraints Σ) ->
  sat_ctx g v γ Γ ->
  F.conversion Σ Γ (tSort Sort.sProp) (tSort (Sort.sType u)) T -> FalseS.
Proof.
  intros valid assignment converts.
  destruct (snd (functions_sound Σ g) _ _ _ _ converts) as [same].
  assert (equal : 𝒫 oneS ≡ 𝕍 (val v u)).
  { exact (same v γ valid assignment). }
  exact (prop_space_not_universe (val v u) equal).
Qed.

(** Relative consistency witness. This uses a satisfying valuation,
    explicitly avoiding vacuous conclusions from inconsistent constraints. *)
Module Examples := PCUICPropTypeFunctionExamples.PropTypeFunctionExamples.

Lemma church_false_empty g v γ : interp g v γ Examples.church_false ≡ ∅.
Proof.
  apply ZFext; [ | apply empty_sub]. intros F member.
  change (F ∈ trace_pi 0 (𝒫 oneS) (fun a => a)) in member.
  assert (empty_prop : ∅ ∈ 𝒫 oneS).
  { apply ZFinpower. apply empty_sub. }
  destruct (ZFinempty _ (trace_pi_app 0 (𝒫 oneS) (fun a => a) F ∅ member empty_prop)).
Qed.

Theorem no_false Σ (g : genv) v : satisfies v (global_ext_constraints Σ) ->
  forall t, F.typing Σ [] t Examples.church_false -> FalseS.
Proof.
  intros valuation_ok t derivation.
  destruct (fst (functions_sound Σ g) [] t Examples.church_false derivation) as [sound].
  pose proof ((fstS sound) v (fun _ => ∅) valuation_ok ttS) as member.
  exact (ZFinempty _ (transpS (fun X => _ ∈ X) (church_false_empty g v (fun _ => ∅)) member)).
Qed.

Definition unused_globals : genv :=
  mk_genv (fun _ _ _ => ∅) (fun _ _ _ _ => ∅)
    (fun _ _ _ _ _ => ∅) (fun _ _ _ _ _ _ => []).

Corollary function_subsystem_consistent Σ v : satisfies v (global_ext_constraints Σ) ->
  forall t, F.typing Σ [] t Examples.church_false -> FalseS.
Proof. exact (no_false Σ unused_globals v). Qed.

End ModelTraceFunctionsSound.
