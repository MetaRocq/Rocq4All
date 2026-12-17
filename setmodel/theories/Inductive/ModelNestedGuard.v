(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelFixOk ModelFixNested ModelAccPos.

(** * Recursion through nested constructor fields

    The semantic counterpart of a list callback gets an induction
    hypothesis at the head of any visited cell. The tail carries the same
    permission to visit cells. The accumulator carries no such permission.
    More generally the container can be indexed and have several recursive
    fields. The proof uses the support of its own least fixed point.

    We keep the original [fix_sol] and the original interpretation of bodies.
    [nested_fix_solution] uses the nested induction principle in place of
    the immediate recursive fields of [ModelFixType.child_wf]. *)
Module ModelNestedGuardF (Import Z : IZFU) (Import M : FixOkT Z).
Include ModelAccPosF Z M.
Import L.
Set Default Goal Selector "!".

(** A field can expose the recursive occurrence only after an application.
    Keep the support of the codomain so that forcing a thunk can also
    expose another container. The domain is independent of the block. *)
Section Fields.
Context (n : nat).
Definition field_ih (P : AC.fam) (no : nest_occ n) E y : SProp :=
  forall p, p ∈ na_B no E y ->
    onCode P (AC.pfst (na_g no E y p)) (AC.psnd (na_g no E y p)).

Definition hole_occ (idx : (nat -> ZFSet) -> ZFSet) : nest_occ n :=
  {| na_F := fun E X => X (idx E);
     na_A := oneS; na_B := fun _ _ => oneS;
     na_g := fun E x _ => ⟨ idx E ; x ⟩;
     na_small := oneS_in_univ n;
     na_acc := fun E => AC.acc_hole n (idx E) |}.

Lemma hole_ih P idx E y i a :
  field_ih P (hole_occ idx) E y -> idx E ≡ AC.fcode i a -> P i a y.
Proof.
  intros ih e.
  exact (transpS (P i a) (AC.psnd_pair _ _)
    (ih ∅ empty_in_oneS i a (trans (AC.pfst_pair _ _) e))).
Qed.

Context (m : nat) (D : ZFSet) (hD : D ∈ 𝕍 n).
Definition arrow_occ (no : nest_occ n) : nest_occ n :=
  {| na_F := fun E X => setPi m D (fun _ => na_F no E X);
     na_A := D ⨯ na_A no;
     na_B := fun E f => AC.dpairs D (fun d => na_B no E (setAppArr D (𝕍 m) f d));
     na_g := fun E f p => na_g no E (setAppArr D (𝕍 m) f (AC.pfst p)) (AC.psnd p);
     na_small := setProd_typing n hD (na_small no);
     na_acc := fun E => AC.acc_arr n m D _ _ _ _ (na_acc no E) |}.

Lemma force_ih P no E X f d :
  f ∈ na_F (arrow_occ no) E X -> d ∈ D ->
  field_ih P (arrow_occ no) E f -> field_ih P no E (app f d).
Proof.
  intros hf hd ih. cbn in hf. apply ZFincomp in hf.
  refine (transpS (field_ih P no E) (sym (app_graph _ _ _ _ (fstS hf) hd)) _).
  intros p hp.
  pose proof (ih ⟨ d ; p ⟩ (AC.dpairs_intro D
    (fun z => na_B no E (setAppArr D (𝕍 m) f z)) d p hd hp)) as h.
  refine (transpS (fun o => onCode P (AC.pfst o) (AC.psnd o)) _ h).
  exact (fequal2 (fun z b => na_g no E (setAppArr D (𝕍 m) f z) b)
    (AC.pfst_pair d p) (AC.psnd_pair d p)).
Qed.
End Fields.

(** Nested type parameters compose. A support path first visits a
    parameter of the outer container and then follows a path in that
    parameter. Only the inner occurrence supplies the family code. *)
Section Composition.
Context (n : nat) (outer inner : nest_occ n).
Definition small_field (no : nest_occ n) : SProp :=
  forall E X, AC.TSp n X -> na_F no E X ∈ 𝕍 n.

Context (small : small_field inner).

Definition compose_occ : nest_occ n :=
  {| na_F := fun E X => na_F outer E (fun _ => na_F inner E X);
     na_A := na_A outer ⨯ na_A inner;
     na_B := fun E y => AC.dpairs (na_B outer E y)
       (fun a => na_B inner E (AC.psnd (na_g outer E y a)));
     na_g := fun E y p => na_g inner E (AC.psnd (na_g outer E y (AC.pfst p))) (AC.psnd p);
     na_small := setProd_typing n (na_small outer) (na_small inner);
     na_acc := fun E => AC.acc_comp n (fun X _ => na_F outer E X) (fun X _ => na_F inner E X)
       _ (fun _ => na_B outer E) (fun _ => na_g outer E)
       _ (fun _ => na_B inner E) (fun _ => na_g inner E) ∅
       (fun _ => na_acc outer E) (fun X hx _ => small E X hx) (fun _ => na_acc inner E) |}.

Lemma compose_ih P E y p :
  field_ih n P compose_occ E y -> p ∈ na_B outer E y ->
  field_ih n P inner E (AC.psnd (na_g outer E y p)).
Proof.
  intros ih hp q hq.
  pose proof (ih ⟨ p ; q ⟩ (AC.dpairs_intro (na_B outer E y)
    (fun a => na_B inner E (AC.psnd (na_g outer E y a))) p q hp hq)) as h.
  refine (transpS (fun o => onCode P (AC.pfst o) (AC.psnd o)) _ h).
  exact (fequal2 (fun a b => na_g inner E (AC.psnd (na_g outer E y a)) b)
    (AC.pfst_pair p q) (AC.psnd_pair p q)).
Qed.
End Composition.

Definition hole_small n idx : small_field n (hole_occ n idx) :=
  fun E X hX => hX (idx E).

Section Container.
Context (n : nat) (Θ : (ZFSet -> ZFSet) -> (ZFSet -> ZFSet) -> ZFSet -> ZFSet)
  (AX AY : ZFSet) (hAX : AX ∈ 𝕍 n) (hAY : AY ∈ 𝕍 n)
  (BX BY : ZFSet -> ZFSet -> ZFSet) (gX gY : ZFSet -> ZFSet -> ZFSet -> ZFSet)
  (hmaps : AC.JMaps n Θ) (hacc : AC.JAcc n Θ AX AY BX BY gX gY).

(** Instantiate the annotation of [ModelFixNested] with the actual container
    operator. The index may depend on the earlier constructor fields. *)
Definition container_occ (idx : (nat -> ZFSet) -> ZFSet) : nest_occ n :=
  {| na_F := fun E X => AC.Nest n Θ X (idx E);
     na_A := AC.Paths n AX AY;
     na_B := fun E => AC.Bmu n Θ BX BY gX gY (idx E);
     na_g := fun E => AC.gmu n Θ BX BY gX gY (idx E);
     na_small := AC.Paths_small n AX AY hAX hAY;
     na_acc := fun E => AC.lfpP_acc n Θ AX AY hAX hAY BX BY gX gY hmaps hacc (idx E) |}.

(** Obtain the induction hypothesis at the exact family, indices and value
    of a recursive call, without requiring the element to be the immediate
    head of the container. *)
Lemma container_ih (idx : (nat -> ZFSet) -> ZFSet) E y X P i args x :
  AC.TSp n X -> y ∈ AC.Nest n Θ X (idx E) ->
  AC.nested_visit BX BY gX gY (idx E) y ⟨ AC.fcode i args ; x ⟩ ->
  field_ih n P (container_occ idx) E y -> P i args x.
Proof.
  intros hX hy path ih.
  destruct (fstS (AC.visit_support n Θ AX AY hAX hAY BX BY gX gY hmaps hacc
    X hX _ _ hy _) path) as [p [hp e]].
  exact (transpS (P i args) (AC.psnd_eq _ _ _ e) (ih p hp i args (AC.pfst_eq _ _ _ e))).
Qed.

Lemma compose_visit (ix : (nat -> ZFSet) -> ZFSet) inner small E y X P o :
  AC.TSp n X -> y ∈ AC.Nest n Θ X (ix E) ->
  AC.nested_visit BX BY gX gY (ix E) y o ->
  field_ih n P (compose_occ n (container_occ ix) inner small) E y ->
  field_ih n P inner E (AC.psnd o).
Proof.
  intros hX hy path ih.
  destruct (fstS (AC.visit_support n Θ AX AY hAX hAY BX BY gX gY hmaps hacc
    X hX _ _ hy _) path) as [p [hp e]].
  exact (transpS (fun z => field_ih n P inner E (AC.psnd z)) e
    (compose_ih n (container_occ ix) inner small P E y p ih hp)).
Qed.

(** A nested visit also recovers the inner type. The caller does
    not need a separate typing hypothesis for the callback head. *)
Lemma compose_typed (ix : (nat -> ZFSet) -> ZFSet) inner small E y X o :
  AC.TSp n X ->
  y ∈ na_F (compose_occ n (container_occ ix) inner small) E X ->
  AC.nested_visit BX BY gX gY (ix E) y o ->
  AC.psnd o ∈ na_F inner E X.
Proof.
  intros hX hy path.
  set (Y := fun _ : ZFSet => na_F inner E X).
  assert (hY : AC.TSp n Y) by exact (fun _ => small E X hX).
  destruct (fstS (AC.visit_support n Θ AX AY hAX hAY BX BY gX gY hmaps hacc
    Y hY _ _ hy _) path) as [p [hp e]].
  exact (transpS (fun z => AC.psnd z ∈ na_F inner E X) e
    (nest_occ_in (container_occ ix) E Y y p hY hy hp)).
Qed.

(** Fold over a container while retaining the outer induction hypotheses.
    [allow] is fixed for the whole traversal, so a call made by a local
    helper at arbitrary depth still refers to the enclosing block. *)
Theorem container_ind X (hX : AC.TSp n X) (allow : ZFSet -> SProp)
    (Q : ZFSet -> ZFSet -> SProp) :
  (forall j y, y ∈ Θ X (AC.Nest n Θ X) j ->
    (forall a, a ∈ BX j y -> allow (gX j y a)) ->
    (forall b, b ∈ BY j y -> Q (AC.pfst (gY j y b)) (AC.psnd (gY j y b))) ->
    Q j y) ->
  forall j y, y ∈ AC.Nest n Θ X j ->
    (forall o, AC.nested_visit BX BY gX gY j y o -> allow o) -> Q j y.
Proof.
  intros step.
  refine (AC.T_ind n (Θ X) AY BY gY hAY (AC.inner_maps n Θ hmaps X hX)
    (AC.inner_acc n Θ AX AY BX BY gX gY hacc X hX)
    (fun j y => (forall o, AC.nested_visit BX BY gX gY j y o -> allow o) -> Q j y) _).
  intros j y hy ih ok. apply (step j y hy).
  - intros a ha. exact (ok _ (AC.visit_field BX BY gX gY j y a ha)).
  - intros b hb. apply (ih b hb). intros o ho.
    exact (ok _ (AC.visit_deeper BX BY gX gY j y b o hb ho)).
Qed.
End Container.

(** A branch is built from local data and requests for induction hypotheses.
    [bind] permits later requests to depend on earlier answers, for example
    a list fold whose step uses the recursive result at the tail. [lam]
    permits arbitrarily many requests below a binder. No global, already
    typed self-reference is available when proving the branch. *)
Section Branches.
Context (D : fnode -> SProp) (T : fnode -> ZFSet).
Local Abbreviation oracle := (fnode -> ZFSet).
Local Abbreviation rhs := (oracle -> ZFSet).

Definition branch_rules (R : rhs -> ZFSet -> SProp) : SProp :=
  (forall z A, z ∈ A -> R (fun _ => z) A) ∧
  (forall c, D c -> R (fun rec => rec c) (T c)) ∧
  (forall F A (K : ZFSet -> rhs) B, R F A -> (∀ x ∈ A, R (K x) B) ->
      R (fun rec => K (F rec) rec) B) ∧
  (forall n A B (F : ZFSet -> rhs), (∀ x ∈ A, B x ∈ 𝕍 n) ->
      (∀ x ∈ A, R (F x) (B x)) ->
      R (fun rec => lam A (fun x => F x rec)) (setPi n A B)) ∧
  (forall F G A, R F A -> (forall rec, F rec ≡ G rec) -> R G A).

Definition branch_ih (F : rhs) A : SProp :=
  forall R, branch_rules R -> R F A.

Lemma branch_pure x A : x ∈ A -> branch_ih (fun _ => x) A.
Proof. intros h R [ret _]. exact (ret x A h). Qed.

Lemma branch_call c : D c -> branch_ih (fun rec => rec c) (T c).
Proof. intros h R [_ [ask _]]. exact (ask c h). Qed.

Lemma branch_bind F A (K : ZFSet -> rhs) B :
  branch_ih F A -> (∀ x ∈ A, branch_ih (K x) B) ->
  branch_ih (fun rec => K (F rec) rec) B.
Proof.
  intros a b R rules. pose proof rules as [_ [_ [bind _]]].
  exact (bind F A K B (a R rules) (fun x hx => b x hx R rules)).
Qed.

Lemma branch_lambda n A B (F : ZFSet -> rhs) :
  (∀ x ∈ A, B x ∈ 𝕍 n) -> (∀ x ∈ A, branch_ih (F x) (B x)) ->
  branch_ih (fun rec => lam A (fun x => F x rec)) (setPi n A B).
Proof.
  intros hB hF R rules. pose proof rules as [_ [_ [_ [abs _]]]].
  exact (abs n A B F hB (fun x hx => hF x hx R rules)).
Qed.

Lemma branch_eq F G A :
  branch_ih F A -> (forall rec, F rec ≡ G rec) -> branch_ih G A.
Proof.
  intros a e R rules. pose proof rules as [_ [_ [_ [_ eq]]]].
  exact (eq F G A (a R rules) e).
Qed.

(** Evaluate an application spine from left to right. A known argument
    (in particular the major) retains its exact value. Other arguments
    can make recursive calls and their types can depend on earlier ones. *)
Inductive arguments : list rhs -> (list ZFSet -> SProp) -> SProp :=
| args_nil Q : Q [] -> arguments [] Q
| args_known Q f fs x :
    (forall rec, f rec ≡ x) ->
    arguments fs (fun l => Q (x :: l)) -> arguments (f :: fs) Q
| args_bind Q f fs A :
    branch_ih f A ->
    (∀ x ∈ A, arguments fs (fun l => Q (x :: l))) -> arguments (f :: fs) Q.

Lemma arguments_sound fs Q (K : list ZFSet -> rhs) C :
  arguments fs Q -> (forall l, Q l -> branch_ih (K l) C) ->
  branch_ih (fun rec => K (map (fun f => f rec) fs) rec) C.
Proof.
  intro cert. revert K. induction cert as [Q h|Q f fs x e _ ih|Q f fs A a _ ih]; intros K done.
  - exact (done [] h).
  - refine (branch_eq _ _ _ (ih (fun l => K (x :: l)) (fun l => done _)) _).
    intros rec. exact (fequal (fun z => K (z :: map (fun f => f rec) fs) rec) (sym (e rec))).
  - refine (branch_bind _ _ (fun x rec => K (x :: map (fun f => f rec) fs) rec) _ a _).
    intros x hx. exact (ih x hx (fun l => K (x :: l)) (fun l => done _)).
Qed.

(** The two properties needed for the model's well-founded recursion are
    consequences of the branch rules. In particular locality is derived,
    not a condition on the interpretation of a recursive block. *)
Definition local_value (F : rhs) (A : ZFSet) : SProp :=
  forall rec : oracle, (forall c, D c -> rec c ∈ T c) ->
    F rec ∈ A ∧ (forall rec' : oracle, (forall c, D c -> rec c ≡ rec' c) -> F rec ≡ F rec').

Lemma branch_sound F A : branch_ih F A -> local_value F A.
Proof.
  intros cert. apply (cert local_value). split; [|split; [|split; [|split]]].
  - intros z B hz rec _. split; [exact hz|intros; reflexivity].
  - intros c hc rec hr. split; [exact (hr c hc)|intros rec' e; exact (e c hc)].
  - intros f B K C a b rec hr.
    destruct (a rec hr) as [hf ef]. destruct (b (f rec) hf rec hr) as [hk ek].
    split; [exact hk|]. intros rec' e.
    exact (trans (ek rec' e) (fequal (fun z => K z rec') (ef rec' e))).
  - intros n B C f hC body rec hr. split.
    + exact (lam_in_pi n B C _ hC (fun x hx => fstS (body x hx rec hr))).
    + intros rec' e. apply lam_ext; [reflexivity|].
      intros x hx. exact (sndS (body x hx rec hr) rec' e).
  - intros f g B a e rec hr. destruct (a rec hr) as [hf ef]. split.
    + exact (transpS (fun z => z ∈ B) (e rec) hf).
    + intros rec' eq. exact (trans (sym (e rec)) (trans (ef rec' eq) (e rec'))).
Qed.
End Branches.

(** The set of calls used for a particular input can depend on the
    constructor decomposition. Choosing one decomposition globally would
    require a choice principle, and constructor injectivity fails in Prop.
    Instead a derivation records a sufficient set of calls. Two derivations
    agree by comparing their answers on the intersection of those sets. *)
Section Evaluation.
Context (T : fnode -> ZFSet) (H : fnode -> (fnode -> ZFSet) -> ZFSet).

Definition eval_closed (Q : fnode -> ZFSet -> SProp) : SProp :=
  forall t D f, local_value D T (H t) (T t) ->
    (forall c, D c -> Q c (f c)) -> Q t (H t f).

Definition evaluates t y : SProp := forall Q, eval_closed Q -> Q t y.

Lemma eval_step : eval_closed evaluates.
Proof.
  intros t D f loc done Q closed.
  exact (closed t D f loc (fun c h => done c h Q closed)).
Qed.

Lemma eval_typed t y : evaluates t y -> y ∈ T t.
Proof.
  intro ev. refine (ev (fun c z => z ∈ T c) _).
  intros c D f loc done. exact (fstS (loc f done)).
Qed.

(** The union of two compatible partial answers. Neither membership in a
    support nor equality of semantic values has to be decidable. *)
Definition combine (D E : fnode -> SProp) (f g : fnode -> ZFSet) c :=
  {z ϵ f c ∣ D c} ∪ {z ϵ g c ∣ E c}.

Lemma eval_inv t y : evaluates t y -> forall Q : SProp,
  (forall D f, local_value D T (H t) (T t) ->
    (forall c, D c -> evaluates c (f c)) -> y ≡ H t f -> Q) -> Q.
Proof.
  intro ev.
  pose (R := fun t y => evaluates t y ∧
    (forall Q : SProp, (forall D f, local_value D T (H t) (T t) ->
      (forall c, D c -> evaluates c (f c)) -> y ≡ H t f -> Q) -> Q)).
  refine (sndS (ev R _)). intros u D f loc done.
  pose (part := fun c h => fstS (done c h)).
  split; [exact (eval_step u D f loc part)|].
  intros Q k. exact (k D f loc part (eqS_refl _)).
Qed.

Lemma eval_unique t y : evaluates t y -> forall z, evaluates t z -> y ≡ z.
Proof.
  intro ev.
  pose (R := fun t y => y ∈ T t ∧ (forall z, evaluates t z -> y ≡ z)).
  refine (sndS (ev R _)).
  intros c D f loc ih.
  destruct (loc f (fun d hd => fstS (ih d hd))) as [ht ef].
  split; [exact ht|]. intros z ev'. apply (eval_inv _ _ ev').
  intros E g loc' done ez.
  pose proof (sndS (loc' g (fun d hd => eval_typed _ _ (done d hd)))) as eg.
  pose (agree := fun d hd he => sndS (ih d hd) _ (done d he)).
  refine (trans (ef (combine D E f g) _) (sym (trans ez (eg (combine D E f g) _)))).
  - intros d hd. apply ZFext.
    + intros a ha. apply inSetUnion. left. now apply ZFincomp.
    + intros a ha. apply inSetUnion in ha. destruct ha as [h|h]; apply ZFincomp in h.
      * exact (fstS h).
      * exact (transpS (fun X => a ∈ X) (sym (agree d hd (sndS h))) (fstS h)).
  - intros d he. apply ZFext.
    + intros a ha. apply inSetUnion. right. now apply ZFincomp.
    + intros a ha. apply inSetUnion in ha. destruct ha as [h|h]; apply ZFincomp in h.
      * exact (transpS (fun X => a ∈ X) (agree d (sndS h) he) (fstS h)).
      * exact (fstS h).
Qed.

Definition answer t := ι ({y ϵ T t ∣ evaluates t y}).

Lemma answer_of t y : evaluates t y -> evaluates t (answer t).
Proof.
  intro ev.
  assert (uniq : exU ZFSet (fun z => z ∈ {a ϵ T t ∣ evaluates t a})).
  { exists y. split.
    - apply ZFincomp. split; [exact (eval_typed _ _ ev)|exact ev].
    - intros z hz. apply ZFincomp in hz. exact (eval_unique _ _ ev z (sndS hz)). }
  pose proof (ZFindescr _ uniq) as h. apply ZFincomp in h. exact (sndS h).
Qed.

Lemma answer_eq t : evaluates t (answer t) -> answer t ≡ H t answer.
Proof.
  intro ev. apply (eval_inv _ _ ev). intros D f loc done e.
  refine (trans e (sndS (loc f (fun c h => eval_typed _ _ (done c h))) answer _)).
  intros c hc. exact (eval_unique _ _ (done c hc) _ (answer_of _ _ (done c hc))).
Qed.

(** One induction step, shared by fixpoints and concrete tests of the
    branch calculus. A candidate solution need only satisfy its equations
    on the domain; it is not assumed to be typed. *)
Definition determined (dom : fnode -> SProp) t :=
  evaluates t (answer t) ∧
  (forall F, (forall z, dom z -> F z ≡ H z F) -> F t ≡ answer t).

Lemma determine dom t D :
  dom t -> branch_ih D T (H t) (T t) ->
  (forall c, D c -> dom c ∧ determined dom c) -> determined dom t.
Proof.
  intros ht branch ih.
  pose proof (branch_sound _ _ _ _ branch) as loc.
  pose proof (eval_step t D answer loc (fun c hc => fstS (sndS (ih c hc)))) as ev.
  pose proof (answer_of _ _ ev) as hv.
  split; [exact hv|]. intros F eq.
  refine (trans (eq t ht) (sym (trans (answer_eq _ hv) _))).
  refine (sndS (loc answer _) F _).
  - intros c hc. exact (eval_typed _ _ (fstS (sndS (ih c hc)))).
  - intros c hc. exact (sym (sndS (sndS (ih c hc)) F eq)).
Qed.
End Evaluation.

Section Solution.
Context (g : genv) (kn : kername) (md : mutual_inductive_body)
  (u : Instance.t) (v : valuation) (n : nat) (nest : nest_ann n)
  (γ : nat -> ZFSet) (mfix : mfixpoint) (m : nat -> nat)
  (family : fnode -> nat) (params : fnode -> list ZFSet) (major : fnode -> ZFSet).
Let domain := fnodes g v γ mfix m.
Let conclusion := fconcl g v γ mfix m.
Let w := subst_instance_valuation u v.
Let index := fun t => AC.fcode (family t) (params t).

(** A call reads the actual curried function in the environment of the
    fixpoint body. Its result has the conclusion at this tuple of arguments. *)
Definition read_call k e rec :=
  uncn (m k) (fdty mfix k) (nth k (fvals g v γ mfix m rec) ∅) e.

Definition can_call D i args x : SProp :=
  forall k e, domain (k, e) -> index (k, e) ≡ AC.fcode i args -> major (k, e) ≡ x ->
    branch_ih D conclusion (read_call k e) (conclusion (k, e)).

(** Recover ordinary left-associated application from a call at a tuple. *)
Lemma call_apps D i a x k l Δ U :
  can_call D i a x ->
  FixShape.strip_prods (m k) (fdty mfix k) = Some (Δ,U) -> #|l| = m k ->
  domain (k, tup l) -> index (k, tup l) ≡ AC.fcode i a -> major (k, tup l) ≡ x ->
  branch_ih D conclusion (fun rec => apps (nth k (fvals g v γ mfix m rec) ∅) l)
    (conclusion (k, tup l)).
Proof.
  intros call shape len hd ei ex.
  refine (branch_eq _ _ _ _ _ (call k (tup l) hd ei ex) _).
  intros rec. exact (uncn_tup _ _ _ _ _ _ shape len).
Qed.

(** Interpret the actual recursive reference underneath local binders.
    Only the function number is static. The tuple may vary with the oracle. *)
Lemma call_interp D k depth (ρ : (fnode -> ZFSet) -> nat -> ZFSet) args Q C :
  k < #|mfix| ->
  (forall rec j, ρ rec (depth + j) ≡
    ctx_env #|mfix| (List.rev (fvals g v γ mfix m rec)) γ j) ->
  Forall (fun a => Sort.is_propositional a.(aa_scod) = false) args ->
  arguments D conclusion (map (fun a rec => interp g v (ρ rec) a.(aa_arg)) args) Q ->
  (forall l, Q l -> branch_ih D conclusion
    (fun rec => apps (nth k (fvals g v γ mfix m rec) ∅) l) C) ->
  branch_ih D conclusion (fun rec => interp g v (ρ rec)
    (mkApps (tRel (depth + (#|mfix| - S k))) args)) C.
Proof.
  intros hk env relevant values read.
  refine (branch_eq _ _ _ _ _ (arguments_sound D conclusion _ Q
    (fun l rec => apps (nth k (fvals g v γ mfix m rec) ∅) l) C values read) _).
  intros rec. apply sym.
  assert (spine : forall f, interp g v (ρ rec) (mkApps f args) ≡
    apps (interp g v (ρ rec) f) (map (fun a => interp g v (ρ rec) a.(aa_arg)) args)).
  { clear - relevant. induction relevant as [|a args ha _ ih]; intros f.
    - reflexivity.
    - cbn [mkApps map apps]. refine (trans (ih _) _).
      unfold mkApp. cbn [interp]. now rw ha. }
  refine (trans (spine _) _). apply fequal2; [|now rw map_map].
  cbn [interp]. refine (trans (env rec _) _). unfold ctx_env.
  rw (proj2 (Nat.ltb_lt _ _) (ltac:(lia) : #|mfix| - S k < #|mfix|)).
  rw rev_nth; [rw length_fvals; lia|]. rw length_fvals.
  now replace (#|mfix| - S (#|mfix| - S k)) with k by lia.
Qed.

(** The branch receives direct and nested induction hypotheses together.
    [P] is abstract: one can request a recursive value there or inspect
    another constructor there. Only strict subterms have this permission. *)
Definition inspect (P : AC.fam) j a x : SProp :=
  forall Q : SProp,
    (forall idecl k cd pv iv bs,
      nth_error md.(ind_bodies) j = Some idecl ->
      nth_error idecl.(ind_ctors) k = Some cd ->
      #|pv| = md.(ind_npars) -> tsat g w (ptel md) junk pv ->
      ctor_fits g w md idecl pv iv k bs ->
      a ≡ pv ++ iv -> x ≡ ctor_val idecl k bs ->
      rec_ih_nested g kn u v w nest j k P cd
        (tenv g w (ctel cd) (penv g w md pv) bs) -> Q) -> Q.

(** Split a case in the actual body, including a further match on a
    previously inspected field. For elimination from a proposition into
    data the singleton restriction must supply [k = 0]. *)
Definition case_scope (ρ : (fnode -> ZFSet) -> nat -> ZFSet) ci (p : predicate term)
    k (br : branch term) x rec :=
  ctx_env #|br.(bcontext)| (g.(g_branch) ci.(ci_ind) k p.(puinst) v
    (map (interp g v (ρ rec)) p.(pparams)) (map (interp g v (ρ rec)) p.(pindices)) x) (ρ rec).

Lemma inspect_case P j a x D ρ ci (p : predicate term) c brs C :
  inspect P j a x ->
  Sort.is_propositional p.(psort) = false ->
  (forall rec, interp g v (ρ rec) c ≡ x) ->
  (forall id k cd pv iv bs,
      nth_error md.(ind_bodies) j = Some id ->
      nth_error id.(ind_ctors) k = Some cd ->
      #|pv| = md.(ind_npars) -> tsat g w (ptel md) junk pv ->
      ctor_fits g w md id pv iv k bs ->
      a ≡ pv ++ iv -> x ≡ ctor_val id k bs ->
      rec_ih_nested g kn u v w nest j k P cd
        (tenv g w (ctel cd) (penv g w md pv) bs) ->
      forall Q : SProp, (forall br, (Sort.is_propositional id.(ind_sort) = true -> k = 0) ->
        nth_error brs k = Some br ->
        branch_ih D conclusion
          (fun rec => interp g v (case_scope ρ ci p k br x rec) br.(bbody)) C -> Q) -> Q) ->
  branch_ih D conclusion (fun rec => interp g v (ρ rec) (tCase ci p c brs)) C.
Proof.
  intros view rel major_eq branches. apply (view _).
  intros id k cd pv iv bs hi hk hp hv hf ea ex ih.
  apply (branches id k cd pv iv bs hi hk hp hv hf ea ex ih _). intros br single hb val.
  refine (branch_eq _ _ _ _ _ val _). intros rec. apply sym.
  cbn [interp]. rw rel.
  set (f := fun k br => interp g v (case_scope ρ ci p k br x rec) br.(bbody)).
  refine (trans (fequal (fun z => case_sel z (mapi (fun k br =>
    interp g v (case_scope ρ ci p k br z rec) br.(bbody)) brs)) (major_eq rec)) _).
  change (case_sel x (mapi f brs) ≡ f k br).
  refine (trans (fequal (fun z => case_sel z (mapi f brs)) ex) _).
  unfold ctor_val. destruct (Sort.is_propositional id.(ind_sort)) eqn:pr.
  - specialize (single eq_refl). subst k. destruct brs; [discriminate|].
    cbn in hb. injection hb as <-. apply case_sel_empty.
  - refine (trans (case_sel_ctor _ _ _ _) _).
    + rw mapi_length. exact (nth_error_Some_length hb).
    + have h := nth_error_mapi f k brs. rw hb in h.
      rw (nth_error_nth _ _ _ h). reflexivity.
Qed.

Context (inner : nat -> term).
Let step := fstep g v γ mfix m inner.
Definition nested_branch_obligation : SProp :=
  forall t, domain t -> forall (P : AC.fam) D,
    (forall i a x, P i a x -> can_call D i a x) ->
    (forall i a x, P i a x -> inspect P i a x) ->
    inspect P (family t) (params t) (major t) ->
    branch_ih D conclusion (step t) (conclusion t).

Context (hrec : forall P, rec_step_nested g kn md u v nest P ->
      forall j a x, x ∈ g.(g_ind) {| inductive_mind := kn; inductive_ind := j |} u v a -> P j a x)
  (hmajor : forall t, domain t ->
     major t ∈ g.(g_ind) {| inductive_mind := kn; inductive_ind := family t |} u v (params t))
  (hrel : forall k, k < #|mfix| -> FixShape.relprods (m k) (fdty mfix k)).

Lemma inspect_map (P Q : AC.fam) :
  (forall j a x, P j a x -> Q j a x) ->
  forall j a x, inspect P j a x -> inspect Q j a x.
Proof.
  intros lift j a x h R k. apply (h R).
  intros id b cd pv iv bs hj hb hp hv hf ea ex [direct nested].
  apply (k id b cd pv iv bs hj hb hp hv hf ea ex). split.
  - intros q d Δ ind ui args s hd hn hs hm e he hy.
    exact (lift _ _ _ (direct q d Δ ind ui args s hd hn hs hm e he hy)).
  - intros q no hn p hp' i l ei. exact (lift _ _ _ (nested q no hn p hp' i l ei)).
Qed.

Let V := answer conclusion step.
Definition solved := determined conclusion step domain.

Definition ready (i : nat) (a : list ZFSet) (x : ZFSet) : SProp :=
  forall t, domain t -> index t ≡ AC.fcode i a -> major t ≡ x -> solved t.

Section Closure.
Variable goal : fam.

(** Keep the ability to inspect a child again. This closure permits an
    arbitrary number of matches before a recursive call, including at a
    family for which there is no function in the block. *)
Definition available i a x : SProp :=
  forall Q : AC.fam,
    (forall j b y, goal j b y -> inspect Q j b y -> Q j b y) -> Q i a x.

Lemma available_intro i a x :
  goal i a x -> inspect available i a x -> available i a x.
Proof.
  intros hr hi Q close. apply (close i a x hr).
  exact (inspect_map available Q (fun j b y h => h Q close) i a x hi).
Qed.

Lemma available_ready i a x : available i a x -> goal i a x.
Proof. intro h. exact (h goal (fun _ _ _ r _ => r)). Qed.

Lemma available_inspect i a x : available i a x -> inspect available i a x.
Proof.
  intro h.
  pose (Q := fun j b y => available j b y ∧ inspect available j b y).
  refine (sndS (h Q _)). intros j b y hr hi.
  pose proof (inspect_map Q available (fun _ _ _ z => fstS z) _ _ _ hi) as hv.
  split; [exact (available_intro _ _ _ hr hv)|exact hv].
Qed.

Lemma nested_induction
    (prove_goal : forall j a x, inspect available j a x -> goal j a x) :
  forall j a x, x ∈ g.(g_ind) {| inductive_mind := kn; inductive_ind := j |} u v a ->
    goal j a x.
Proof.
  intros j a x hx. apply available_ready.
  refine (hrec available _ j a x hx).
  intros i id k cd pv iv bs hi hk hp hv hf ih.
  assert (h : inspect available i (pv ++ iv) (ctor_val id k bs)).
  { intros Q h. exact (h id k cd pv iv bs hi hk hp hv hf (eqS_refl _) (eqS_refl _) ih). }
  exact (available_intro _ _ _ (prove_goal _ _ _ h) h).
Qed.
End Closure.

Let D := fun c => domain c ∧ solved c.

Lemma call_available i a x : available ready i a x -> can_call D i a x.
Proof.
  intros p k e h ei ex.

  pose proof (available_ready ready i a x p (k,e) h ei ex) as sol.
  refine (branch_eq _ _ _ _ _ (branch_call D conclusion (k,e) (mkAndS h sol)) _).
  destruct (fnodes_inv _ _ _ _ _ _ h) as [hk [he]].
  intros rec. unfold read_call. rw (nth_fvals _ _ _ _ _ _ _ hk).
  exact (sym (uncn_curn _ _ _ _ _ _ _ (hrel k hk) he)).
Qed.

Lemma solve_branch (branches : nested_branch_obligation) t :
  domain t -> inspect (available ready) (family t) (params t) (major t) -> solved t.
Proof.
  intros ht h.
  exact (determine conclusion step domain t D ht
    (branches t ht (available ready) D call_available (available_inspect ready) h)
    (fun c hc => hc)).
Qed.

Lemma solve_nodes (branches : nested_branch_obligation) :
  forall t, domain t -> solved t.
Proof.
  intros t ht.
  refine (nested_induction ready _ _ _ _ (hmajor t ht) t ht (eqS_refl _) (eqS_refl _)).
  intros j a x hi z hz ei ex. apply (solve_branch branches z hz).
  destruct (AC.fcode_inj _ _ _ _ ei) as [ej ea].
  refine (transpS (fun i => inspect (available ready) i _ _) (sym ej) _).
  exact (transp2S (inspect (available ready) j) (sym ea) (sym ex) hi).
Qed.

Theorem nested_fix_solution (branches : nested_branch_obligation)
    (hstrip : forall k, k < #|mfix| -> FixShape.strip_lambdas (m k) (fdbody mfix k) = Some (inner k))
    (hok : forall k, k < #|mfix| -> headok g v γ (fdty mfix k))
    (hbody : forall l, #|l| = #|mfix| ->
       (forall k, k < #|mfix| -> nth k l ∅ ∈ interp g v γ (fdty mfix k)) ->
       forall k, k < #|mfix| ->
         interp g v (ctx_env #|mfix| (List.rev l) γ) (fdbody mfix k) ∈ interp g v γ (fdty mfix k)) :
  exS (list ZFSet) (uniqueS (fix_sol #|mfix| (fix_tys g v γ mfix) (fix_bods g v γ mfix))).
Proof.
  pose proof (solve_nodes branches) as solved_all.
  refine (fix_sol_of_nodes g v γ mfix m inner hrel hstrip hok hbody V _ _ _).
  - intros t ht. exact (answer_eq conclusion step _ (fstS (solved_all t ht))).
  - intros t ht. exact (eval_typed conclusion step _ _ (fstS (solved_all t ht))).
  - intros F _ eq t ht. exact (sndS (solved_all t ht) F eq).
Qed.
(** A proof-valued recursive block only needs the empty set to inhabit
    each conclusion. No proof objects are distinguished by a case split. *)
Definition proof_domain k e :=
  e ∈ dsetp g v (m k) (fdty mfix k) γ.

Definition inhabited (i : nat) (a : list ZFSet) (x : ZFSet) : SProp :=
  forall k e, k < #|mfix| -> proof_domain k e ->
    index (k,e) ≡ AC.fcode i a -> major (k,e) ≡ x -> ∅ ∈ conclusion (k,e).

Definition nested_proof_obligation : SProp :=
  forall k e, k < #|mfix| -> proof_domain k e -> forall P : fam,
    (forall i a x, P i a x -> inhabited i a x) ->
    (forall i a x, P i a x -> inspect P i a x) ->
    inspect P (family (k,e)) (params (k,e)) (major (k,e)) -> ∅ ∈ conclusion (k,e).

Theorem nested_proof_solution
    (hmaj : forall k e, k < #|mfix| -> proof_domain k e ->
       major (k,e) ∈ g.(g_ind) {| inductive_mind := kn; inductive_ind := family (k,e) |}
         u v (params (k,e)))
    (hprop : forall k, k < #|mfix| -> 0 < m k /\ FixShape.proprods (m k) (fdty mfix k))
    (branches : nested_proof_obligation)
    (hbody : forall l, #|l| = #|mfix| ->
       (forall k, k < #|mfix| -> nth k l ∅ ∈ interp g v γ (fdty mfix k)) ->
       forall k, k < #|mfix| ->
         interp g v (ctx_env #|mfix| (List.rev l) γ) (fdbody mfix k) ∈ interp g v γ (fdty mfix k)) :
  exS (list ZFSet) (uniqueS (fix_sol #|mfix| (fix_tys g v γ mfix) (fix_bods g v γ mfix))).
Proof.
  apply (fix_sol_prop g v γ mfix); [| |exact hbody].
  - intros k hk. destruct (hprop k hk) as [pos prods].
    exact (proprods_sub _ _ _ _ _ pos prods).
  - intros k hk. apply (empty_in_prods _ _ (m k) _ _ (proj2 (hprop k hk))).
    intros e he. refine (nested_induction inhabited _ _ _ _ (hmaj k e hk he)
      k e hk he (eqS_refl _) (eqS_refl _)).
    intros j a x hi l f hl hf ei ex.
    apply (branches l f hl hf (available inhabited)
      (available_ready inhabited) (available_inspect inhabited)).
    destruct (AC.fcode_inj _ _ _ _ ei) as [ej ea].
    refine (transpS (fun i => inspect (available inhabited) i _ _) (sym ej) _).
    exact (transp2S (inspect (available inhabited) j) (sym ea) (sym ex) hi).
Qed.
End Solution.
End ModelNestedGuardF.

Module ModelNestedGuard (Import Z : IZFU).
Include ModelFixOk.ModelFixOk Z.
Include ModelNestedGuardF Z.
End ModelNestedGuard.
