(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICLiftSubst PCUICSigmaCalculus PCUICInduction PCUICFixObligation PCUICUnivSubst.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateGuardSpecification.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateStructuralGuard TemplateNestedStructuralGuard TemplateLeanGuard TemplateDirectListGuard PCUICFixShape.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelGlobal ModelNestedGlobal ModelContextInsertion.

(** * Typing the open terms of nested recursors

    Evaluate ordinary terms in the context without the recursive block.
    Reinsert the block only when interpreting the original PCUIC body.
    The two environments can agree on the locals without assigning
    well-typed values to the recursive functions. *)
Module ModelNestedAlignmentF (Import Z : IZFU) (Import C : ChoiceOp Z) (Import M : GlobalT Z C).
Include ModelNestedGlobalF Z C M.
Module Insertion := ModelContextInsertion Z M.
Import L.
Set Default Goal Selector "!".

(** The syntax consumed by replay may be a representative of the block
    whose typing premises we received. Only the list of obligations needs
    to agree. Keep the typing derivations at their original guard. *)
Definition obligation_prems {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) g Γ mf :=
  ∑ (original : GuardChecker) (block : mfixpoint),
    @fix_prems cf original Σ g Γ block ×
    (@guard_obligations gc Σ mf = @guard_obligations original Σ block).

(** The derivation uses only membership of each obligation in this
    valuation. This also permits an instantiated block to supply the
    entries of its open source under a substituted environment. *)
Definition entries {gc : GuardChecker} (Σ : global_env_ext) g mf v γ : SProp :=
  forall i ob, nth_error (guard_obligations Σ mf) i = Some ob ->
    interp g v γ (ob_lambda ob) ∈ interp g v γ (ob_pi ob).

Section Typing.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext)
  (g : genv) (Γ : context) (mf : mfixpoint) (hp : obligation_prems (cf:=cf) Σ g Γ mf)
  (v : valuation) (γ : nat -> ZFSet)
  (hv : satisfies v (global_ext_constraints Σ)) (hγ : sat_ctx g v γ Γ).

Lemma entries_of_prems : entries Σ g mf v γ.
Proof.
  intros i ob ho.
  destruct hp as [original [block [(_ & _ & _ & _ & _ & obs & _) same]]].
  rw same in ho.
  destruct (All_nth_error _ _ _ _ _ obs ho) as [ht _].
  destruct (tpx_tp Σ g ht) as [_ [_ both]].
  destruct (box2_fst both) as [mem].
  exact (mem v γ hv hγ).
Qed.
End Typing.

Section Open.
Context {gc : GuardChecker} (Σ : global_env_ext) (g : genv) (mf : mfixpoint)
  (v : valuation) (γ : nat -> ZFSet) (evidence : entries Σ g mf v γ).

(** Consume an individual typing derivation, without [GuardShape] or
    an assumption about the ordering of the guard obligations. *)
Lemma open_obligation i ob vals :
  nth_error (guard_obligations Σ mf) i = Some ob ->
  (exists Δ d, ob.(ob_ctx) = Δ ++ [d] /\ d.(decl_body) = None) ->
  #|vals| = #|ob.(ob_ctx)| ->
  let E := ctx_env #|ob.(ob_ctx)| vals γ in
  sat_ass g v E ob.(ob_ctx) ->
  lam_prod_concl g v ob.(ob_term) ob.(ob_type) ob.(ob_sort) E.
Proof.
  intros ho [Δ [d [eq hd]]] hl E sat.
  pose proof (evidence i ob ho) as mem.
  destruct (lam_prod_inst_box g v _ vals hl) as [use].
  refine (use _ _ _ γ _ sat).
  unfold ob_lambda, ob_pi in mem.
  rw eq in mem. rw eq. exact (lam_prod_hyp_intro _ _ _ _ _ _ _ _ hd mem).
Qed.
End Open.

Section Derive.
Context (ds : template_staged_declarations) (defs : B.mfixpoint Ast.term)
  (g : genv) (kn : kername) (md : mutual_inductive_body)
  (u : Instance.t) (v : valuation) (n : nat) (nest : nest_ann n)
  (γ : nat -> ZFSet) (mf : mfixpoint) (m : nat -> nat)
  (family : fnode -> nat) (params : fnode -> list ZFSet) (major : fnode -> ZFSet).
Let w := subst_instance_valuation u v.
Let T := fconcl g v γ mf m.
Local Abbreviation env := (nat -> ZFSet).
Local Abbreviation oracle := (fnode -> ZFSet).

Definition live (h : nat) (E : env) (ρ : oracle -> env) : SProp :=
  (forall rec i, i < h -> ρ rec i ≡ E i) ∧
  (forall rec j, ρ rec (h + j) ≡ ctx_env #|mf| (List.rev (fvals g v γ mf m rec)) γ j) ∧
  (forall j, E (h + j) ≡ γ j).

Lemma live_input k e :
  live (m k) (tenvn (m k) γ e)
    (fun rec => tenvn (m k) (ctx_env #|mf| (List.rev (fvals g v γ mf m rec)) γ) e).
Proof.
  split; [intros rec i hi; now apply tenvn_fix_lt|].
  split; [intros rec j|intros j]; apply tenvn_shift.
Qed.

Lemma live_env_insertion h E ρ rec :
  live h E ρ -> Insertion.env_insertion #|mf| h E (ρ rec).
Proof.
  intros [hloc [block tail]]. split; [exact (hloc rec)|].
  intros i hi. replace i with (h + (i - h)) by lia.
  replace (#|mf| + (h + (i - h))) with (h + (#|mf| + (i - h))) by lia.
  refine (trans (block rec _) _). rw ctx_env_after. apply sym, tail.
Qed.

Lemma live_lift h E ρ t rec : live h E ρ ->
  interp g v (ρ rec) (lift #|mf| h t) ≡ interp g v E t.
Proof.
  intro ok. exact (Insertion.interp_lift_insertion g v _ _ _ _
    (live_env_insertion h E ρ rec ok) t).
Qed.

Lemma live_push h E ρ b vals (vs : oracle -> list ZFSet) :
  live h E ρ -> (forall rec, vs rec ≡ vals) ->
  live (b+h) (ctx_env b vals E) (fun rec => ctx_env b (vs rec) (ρ rec)).
Proof.
  intros [hloc [block tail]] fixed.
  split.
  - intros rec i hi. unfold ctx_env at 1 2. destruct (Nat.ltb_spec i b).
    + exact (fequal (fun l => nth i l ∅) (fixed rec)).
    + apply hloc. lia.
  - split; [intros rec j|intro j]; rw -Nat.add_assoc ctx_env_after; [apply block|apply tail].
Qed.

(** The evidence accumulated on a path consists only of constructor
    fields. It contains neither an induction predicate nor a recursive
    oracle. A child of a container is selected by a support position. *)
Definition extend_fields (R : AC.fam) j k (E : env) : AC.fam :=
  fun i a x => forall Q : SProp,
    (R i a x -> Q) ->
    (forall q no b, nest j k q = Some no ->
      b ∈ na_B no E (E q) ->
      AC.pfst (na_g no E (E q) b) ≡ AC.fcode i a ->
      AC.psnd (na_g no E (E q) b) ≡ x -> Q) -> Q.

Lemma extend_fields_sound R j k E (P : AC.fam) :
  (forall i a x, R i a x -> P i a x) -> nest_ih nest j k P E ->
  forall i a x, extend_fields R j k E i a x -> P i a x.
Proof.
  intros old fields i a x child. apply (child _ (old i a x)).
  intros q no b atq hb code value.
  exact (transpS (P i a) value (fields q no atq b hb i a code)).
Qed.

Lemma extend_fields_here R j k E q no :
  nest j k q = Some no -> field_ih n (extend_fields R j k E) no E (E q).
Proof.
  intros hn b hb i a code Q _ here.
  exact (here q no b hn hb code (eqS_refl _)).
Qed.

(** Infer the tuple of a recursive call from its actual argument terms.
    Lifting the terms above the block preserves the whole dependent spine. *)
Definition actual_values (E : env) (args : list app_annot) :=
  map (fun a => interp g v E a.(aa_arg)) args.
Definition insert_args h (args : list app_annot) :=
  map (fun a => mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod)
    (lift #|mf| h a.(aa_dom)) (lift #|mf| (S h) a.(aa_cod))
    (lift #|mf| h a.(aa_arg))) args.

Lemma actual_arguments h E ρ args D Q :
  live h E ρ -> Q (actual_values E args) ->
  arguments D T (map (fun a rec => interp g v (ρ rec) a.(aa_arg)) (insert_args h args)) Q.
Proof.
  intros ok. induction args as [|a args ih] in Q |- *; intro goal.
  - exact (args_nil _ _ _ goal).
  - refine (args_known _ _ _ _ _ (interp g v E a.(aa_arg)) _ _).
    + intro rec. exact (live_lift h E ρ _ rec ok).
    + exact (ih (fun l => Q (interp g v E a.(aa_arg) :: l)) goal).
Qed.

Context (data : bool) (root : fnode).
Definition result (A : ZFSet) := if data then A else ∅.
Definition run_term (ρ : oracle -> env) (t : term) (rec : oracle) :=
  result (interp g v (ρ rec) t).

(** A fold step may use both a recursive call at the head and the
    accumulator. Its equations and typing can be checked independently
    of the abstract induction hypothesis and permission to read. *)
Definition callback_code j args a A b B c C :=
  Ast.tLambda a A (Ast.tLambda b B (Ast.tLambda c C
    (Ast.tApp (Ast.tRel j) args))).
Definition callback_ctx (ctx : list guard_slot) name inst xs :=
  Unknown :: Unknown :: list_fold_head ds ctx (Ast.tConst name inst) xs :: ctx.

Definition head_answer k e rec := result (read_call g v γ mf m k e rec).

Inductive fold_spec (R : AC.fam) (ctx : list guard_slot) (E : env) :
    Ast.term -> term -> ZFSet -> SProp :=
| fold_equations name inst L Q zero xs a A b B c C j args pos actuals k d
    (Θ : (ZFSet -> ZFSet) -> (ZFSet -> ZFSet) -> ZFSet -> ZFSet)
    AX AY hAX hAY BX BY gX gY hmaps hacc ix idx small env0 X y
    (F : ZFSet -> ZFSet -> oracle -> ZFSet) (U : ZFSet -> ZFSet -> ZFSet)
    (input : ZFSet -> ZFSet) (step : ZFSet -> ZFSet -> ZFSet -> ZFSet -> ZFSet)
    t :
    Ast.closedn #|ctx| (callback_code j args a A b B c C) = false ->
    j < #|callback_ctx ctx name inst xs| ->
    nth_error args pos = Some (Ast.tApp
      (Ast.tRel (reference (callback_ctx ctx name inst xs) defs k)) actuals) ->
    nth_error defs k = Some d -> nth_error actuals d.(B.rarg) = Some (Ast.tRel 2) ->
    AC.TSp n X ->
    y ∈ na_F (compose_occ n (container_occ n Θ AX AY hAX hAY BX BY gX gY hmaps hacc ix)
      (hole_occ n idx) small) env0 X ->
    field_ih n R (compose_occ n (container_occ n Θ AX AY hAX hAY BX BY gX gY hmaps hacc ix)
      (hole_occ n idx) small) env0 y ->
    (∀ x ∈ X (idx env0), let e := input x in
       (if data then fnodes g v γ mf m (k,e) else proof_domain g v γ mf m k e) ∧
       idx env0 ≡ AC.fcode (family (k,e)) (params (k,e)) ∧ x ≡ major (k,e)) ->
    (let Y := fun _ : ZFSet => X (idx env0) in
     forall i z, z ∈ Θ Y (AC.Nest n Θ Y) i ->
     (exS ZFSet (fun r => r ∈ U i z ∧ forall rec, r ≡ F i z rec)) ∨
     exS ZFSet (fun p => exS ZFSet (fun q =>
       p ∈ BX i z ∧ q ∈ BY i z ∧
       let e := input (AC.psnd (gX i z p)) in
       let r := AC.pfst (gY i z q) in let tail := AC.psnd (gY i z q) in
       (∀ h ∈ T (k,e), (∀ acc ∈ U r tail, step i z h acc ∈ U i z)) ∧
       (forall rec, step i z (head_answer k e rec) (F r tail rec) ≡ F i z rec)))) ->
    (forall ρ, live #|ctx| E ρ -> forall rec, F (ix env0) y rec ≡ run_term ρ t rec) ->
    fold_spec R ctx E (Ast.tApp (Ast.tConst name inst)
      [L;Q;zero;callback_code j args a A b B c C;xs]) t (U (ix env0) y).

(** Typing rules on the PCUIC body. Recursive calls use the stripped
    type telescope, with no membership premise for a recursive function.
    The method rule substitutes the actual argument into an open PCUIC
    expression. Its typing premise is in the extended local context. *)
Inductive derives : AC.fam -> list guard_slot -> env -> Ast.term -> term -> ZFSet -> SProp :=
| ty_fold R ctx E src t A : fold_spec R ctx E src t A -> derives R ctx E src t A
| ty_const R ctx E src t A :
    result (interp g v E t) ∈ A ->
    derives R ctx E src (lift #|mf| #|ctx| t) A
| ty_change R ctx E src t A B :
    derives R ctx E src t A -> A ≡ B -> derives R ctx E src t B
| ty_recur R ctx E actuals k d args Δ U :
    nth_error defs k = Some d -> k < #|mf| ->
    FixShape.strip_prods (m k) (fdty mf k) = Some (Δ,U) ->
    #|args| = m k ->
    (data = true -> Forall (fun a => Sort.is_propositional a.(aa_scod) = false) args) ->
    tsat g v (List.rev Δ) γ (actual_values E args) ->
    (let t := (k,tup (actual_values E args)) in R (family t) (params t) (major t)) ->
    derives R ctx E (Ast.tApp (Ast.tRel (reference ctx defs k)) actuals)
      (mkApps (tRel (reference ctx defs k)) (insert_args #|ctx| args))
      (T (k,tup (actual_values E args)))
(** A callback can read the same recursive oracle at every argument.
    Its argument is unmarked and the open environment grows by one. *)
| ty_lambda R ctx E na0 A0 src na s r A B b (F : ZFSet -> ZFSet) :
    data = true -> Sort.is_propositional r = false ->
    (∀ x ∈ interp g v E A,
      derives R (Unknown :: ctx) (scons x E) src b (F x)) ->
    derives R ctx E (Ast.tLambda na0 A0 src)
      (tLambda na s r (lift #|mf| #|ctx| A) B b)
      (InformativeProducts.setPi (interp g v E A) F)
| ty_beta R ctx E src na sA sB U V b x (a : app_annot) rest T :
    Sort.is_propositional sB = false ->
    Sort.is_propositional a.(aa_scod) = false ->
    a.(aa_arg) = lift #|mf| #|ctx| x ->
    interp g v E x ∈ interp g v E U ->
    derives R ctx E src (mkApps (b {0 := a.(aa_arg)}) rest) T ->
    derives R ctx E src
      (mkApps (tLambda na sA sB (lift #|mf| #|ctx| U) V b) (a :: rest)) T
(** A method prefix can itself depend on earlier recursive results.
    Each actual is authorized by its own occurrence in the source scan. *)
| ty_apply R ctx E j args i src na s r U V f a A F B :
    data = true -> Sort.is_propositional r = false ->
    DirectList.replay_head #|ctx| #|arities defs| j args = true -> nth_error args i = Some src ->
    derives R ctx E src a A ->
    derives R ctx E (Ast.tApp j args) f F ->
    (∀ x ∈ A, (∀ h ∈ F, app h x ∈ B)) ->
    derives R ctx E (Ast.tApp j args) (tApp na s r U V f a) B
| ty_method R ctx E j args i src a A b B :
    DirectList.replay_head #|ctx| #|arities defs| j args = true -> nth_error args i = Some src -> derives R ctx E src a A ->
    (∀ x ∈ A, result (interp g v (scons x E) b) ∈ B) ->
    derives R ctx E (Ast.tApp j args)
      ((lift #|mf| (S #|ctx|) b) {0 := a}) B
| ty_case R ctx E ci0 p0 src bs0 j a c ci p bs
    (left : nat -> Ast.branch Ast.term) (right : nat -> branch term) A :
    (data = true -> Sort.is_propositional p.(psort) = false) ->
    (forall id k cd, nth_error md.(ind_bodies) j = Some id ->
      nth_error id.(ind_ctors) k = Some cd ->
      (data = true -> Sort.is_propositional id.(ind_sort) = true -> k = 0) /\
      nth_error bs0 k = Some (left k) /\ nth_error bs k = Some (right k) /\
      #|branch_slots ds ci0.(BasicAst.ci_ind) k (left k) (observe ds ctx src)| =
      #|(right k).(bcontext)|) ->
    (forall id k cd pv iv fields, nth_error md.(ind_bodies) j = Some id ->
      nth_error id.(ind_ctors) k = Some cd -> #|pv| = md.(ind_npars) ->
      tsat g w (ptel md) junk pv -> ctor_fits g w md id pv iv k fields ->
      a ≡ pv ++ iv -> interp g v E c ≡ ctor_val id k fields ->
      derives (extend_fields R j k (tenv g w (ctel cd) (penv g w md pv) fields))
        (branch_slots ds ci0.(BasicAst.ci_ind) k (left k) (observe ds ctx src) ++ ctx)
        (ctx_env #|(right k).(bcontext)| (g.(g_branch) ci.(ci_ind) k p.(puinst) v
          (map (interp g v E) p.(pparams)) (map (interp g v E) p.(pindices)) (interp g v E c)) E)
        (left k).(Ast.bbody) (right k).(bbody) A) ->
    (R j a (interp g v E c) ∨ (AC.fcode j a ≡ AC.fcode (family root) (params root) ∧ interp g v E c ≡ major root)) ->
    derives R ctx E (Ast.tCase ci0 p0 src bs0)
      (tCase ci (map_predicate_k id (lift #|mf|) #|ctx| p)
        (lift #|mf| #|ctx| c) bs) A.


Lemma live_case h E ρ ci (p : predicate term) k br c :
  live h E ρ ->
  live (#|br.(bcontext)| + h)
    (ctx_env #|br.(bcontext)| (g.(g_branch) ci.(ci_ind) k p.(puinst) v
       (map (interp g v E) p.(pparams)) (map (interp g v E) p.(pindices)) (interp g v E c)) E)
    (case_scope g v ρ ci (map_predicate_k id (lift #|mf|) h p) k br (interp g v E c)).
Proof.
  intro ok. unfold case_scope. apply live_push; [exact ok|].
  intro rec. cbn [map_predicate_k pparams pindices puinst]. rw !map_map.
  assert (lifted : forall ts, map (fun a => interp g v (ρ rec) (lift #|mf| h a)) ts ≡
      map (interp g v E) ts).
  { induction ts as [|a l ih]; [reflexivity|].
    exact (fequal2 (@cons ZFSet) (live_lift h E ρ a rec ok) ih). }
  exact (fequal2 (fun pv iv => g.(g_branch) ci.(ci_ind) k p.(puinst) v pv iv (interp g v E c))
    (lifted _) (lifted _)).
Qed.

Context (P : AC.fam) (D : fnode -> SProp)
  (smaller : forall i a x, P i a x -> inspect g kn md u v n nest P i a x)
  (start : inspect g kn md u v n nest P (family root) (params root) (major root))
  (rel : data = true -> forall k, k < #|mf| -> FixShape.relprods (m k) (fdty mf k)).
Local Abbreviation checks := (aligned ds defs g kn md u v n nest γ mf m family params major data P D).

Lemma lift_method h E ρ a b A B src j args i ctx :
  h = #|ctx| -> live h E ρ -> DirectList.replay_head #|ctx| #|arities defs| j args = true -> nth_error args i = Some src ->
  checks ctx [] src (run_term ρ a) A ->
  (∀ x ∈ A, result (interp g v (scons x E) b) ∈ B) ->
  checks ctx [] (Ast.tApp j args)
    (run_term ρ ((lift #|mf| (S h) b) {0 := a})) B.
Proof.
  intros len ok kind idx arg meth.
  eapply al_eq.
  - refine (al_arg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ctx j args i src _ A
      (fun x _ => result (interp g v (scons x E) b)) _ kind idx arg _).
    intros x hx. apply al_value, meth, hx.
  - intro rec. unfold run_term. unfold result. destruct data; [|reflexivity].
    apply sym. refine (trans (interp_subst0 _ _ _ _ _) _).
    apply (live_lift (S h) (scons (interp g v (ρ rec) a) E)
      (fun r => scons (interp g v (ρ rec) a) (ρ r)) b rec).
    destruct ok as [hl [hb ht]]. split.
    + intros r [|ii] hi; [reflexivity|]. apply hl. lia.
    + split; [intros r j'|intros j']; [apply hb|apply ht].
Qed.

Lemma fold_spec_aligned R ctx E src t A :
  fold_spec R ctx E src t A ->
  forall ρ, live #|ctx| E ρ -> (forall i a x, R i a x -> P i a x) ->
    checks ctx [] src (run_term ρ t) A.
Proof.
  intros spec ρ ok old. destruct spec as [name inst L Q zero xs a A b B c C j args pos actuals k d
    Θ AX AY hAX hAY BX BY gX gY hmaps hacc ix idx small env0 X y F U input step t
    open_cb local_j index hd head hx hy fields actual cases eval].
  assert (rec_cb : Ast.noccur_between #|ctx| #|arities defs|
      (callback_code j args a A b B c C) = false).
  { unfold callback_code. cbn [Ast.noccur_between].
    repeat (apply andb_false_iff; right).
    destruct (forallb _ args) eqn:free; [|reflexivity].
    have miss := proj1 (forallb_forall _ _) free _ (nth_error_In _ _ index).
    have hit := reference_occurs (callback_ctx ctx name inst xs) defs k d actuals hd.
    change (Ast.noccur_between (S (S (S #|ctx|))) #|arities defs|
      (Ast.tApp (Ast.tRel (reference (callback_ctx ctx name inst xs) defs k)) actuals)
      = true) in miss.
    rw hit in miss. discriminate. }
  eapply al_eq; [|exact (eval ρ ok)].
  refine (al_fold ds defs g kn md u v n nest γ mf m family params major data P D ctx
    name inst L Q zero _ xs Θ AX AY hAX hAY BX BY gX gY hmaps hacc ix (hole_occ n idx)
    small env0 X y F U rec_cb open_cb hx hy _ _).
  - intros _ p hp i l code. exact (old _ _ _ (fields p hp i l code)).
  - intros Y i z hz heads tails.
    destruct (cases i z hz) as [[r [mem eq]]|[p [q [hp [hq [typed eq]]]]]].
    + eapply al_eq; [apply al_value; exact mem|exact eq].
    + destruct (heads p hp) as [mem path]. set (x := AC.psnd (gX i z p)) in *.
      set (e := input x) in *. destruct (actual x mem) as [domain [code val]].
      assert (mark : forall selected, nth_error actuals d.(B.rarg) = Some selected ->
        tracked P n (observe ds (callback_ctx ctx name inst xs) selected)
          (hole_occ n (fun _ => AC.fcode (family (k,e)) (params (k,e)))) junk (major (k,e))).
      { intros selected hs. rw head in hs. injection hs as <-.
        eapply track_hole; [reflexivity|]. intros _.
        exact (transpS (P _ _) val (hole_ih n P _ env0 x _ _ path code)). }
      assert (call : checks (callback_ctx ctx name inst xs) []
        (Ast.tApp (Ast.tRel (reference (callback_ctx ctx name inst xs) defs k)) actuals)
        (head_answer k e) (T (k,e))).
      { unfold head_answer, result. destruct data.
        - eapply al_read; [reflexivity|exact hd|exact domain|exact mark].
        - eapply al_proof; [reflexivity|exact hd|exact domain|exact mark]. }
      unfold callback_code. apply al_beta, al_beta, al_beta.
      eapply al_eq; [|exact eq].
      refine (al_arg ds defs g kn md u v n nest γ mf m family params major data P D
        (callback_ctx ctx name inst xs) (Ast.tRel j) args pos _ _ _ (fun h rec =>
          step i z h (F (AC.pfst (gY i z q)) (AC.psnd (gY i z q)) rec)) _ eq_refl index call _).
      intros h hh. apply al_local; [exact local_j|].
      refine (branch_bind _ _ _ _ (fun acc _ => step i z h acc) _ (tails q hq) _).
      intros acc ha. apply branch_pure. exact (typed h hh acc ha).
Qed.

Theorem derive_open R ctx E src t A :
  derives R ctx E src t A ->
  forall ρ, live #|ctx| E ρ -> (forall i a x, R i a x -> P i a x) ->
    checks ctx [] src (run_term ρ t) A.
Proof.
  intro proof. induction proof as
    [R ctx E src t A fold
    |R ctx E src t A H
    |R ctx E src t A B sub IHderives H
    |R ctx E actuals k d args Δ U H H0 H1 H2 H3 H4 H5
    |R ctx E na0 A0 src na s r A B b F mode nr sub ih
    |R ctx E src na sA sB U V b x a rest B lamrel apprel arg mem sub ih
    |R ctx E j args i src na s r U V f a A F B mode nr kind idx _ ia _ iff0 sound
    |R ctx E j args i src a A b B kind H sub IHderives H0
    |R ctx E ci0 p0 src bs0 j a c ci p bs left right A ps shape sub arms access]; intros ρ ok old.
  - exact (fold_spec_aligned _ _ _ _ _ _ fold ρ ok old).
  - eapply al_eq; [apply al_value; exact H|].
    intro rec. exact (fequal result (sym (live_lift _ _ _ t rec ok))).
  - exact (transpS (checks _ _ _ _) H (IHderives ρ ok old)).
  - assert (len : #|actual_values E args| = m k) by (unfold actual_values; now rw length_map).
    pose proof (strip_prods_tup g v _ _ _ _ _ _ H1 len H4) as tuple.
    specialize (old _ _ _ H5).
    unfold run_term, result. destruct data eqn:hd.
    + refine (al_call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ctx actuals k d Δ U ρ _
        (fun l => l ≡ actual_values E args) _ _ H (fstS (sndS ok)) _
        (actual_arguments _ _ _ _ _ _ ok (eqS_refl _)) H1 _ _ _ _).
      * reflexivity.
      * unfold insert_args. apply Forall_map. exact (H3 eq_refl).
      * intros l eq. exact (eq_trans (eqS_nat _ _ (fequal (@List.length ZFSet) eq)) len).
      * intros l eq. destruct (sym eq). apply fnodes_intro; [assumption|].
        exact (dsetp_dsetn _ _ _ _ _ _ (rel eq_refl k H0) tuple).
      * intros l eq. destruct eq. reflexivity.
      * intros l eq selected hs. destruct (sym eq). eapply track_hole; [reflexivity|intros _; exact old].
    + eapply al_proof; [reflexivity|exact H|exact tuple|].
      intros selected hs. eapply track_hole; [reflexivity|intros _; exact old].
  - eapply al_eq.
    + eapply al_lambda with (F := fun x => run_term (fun rec => scons x (ρ rec)) b).
      * intros x hx. refine (ih x hx _ _ old).
        destruct ok as [loc [block tail]]. split.
        -- intros rec [|i] hi; [reflexivity|]. apply loc. cbn in hi. lia.
        -- split; [exact block|exact tail].
    + intro rec. unfold run_term, result. cbn [interp]. rw mode nr.
      apply lam_ext; [exact (sym (live_lift _ _ _ _ rec ok))|].
      intros x hx. reflexivity.
  - (* Restore the original annotated application for every recursive
       oracle. The argument and its domain only use the open context. *)
    eapply al_eq; [exact (ih ρ ok old)|].
    intro rec. unfold run_term. apply (fequal result).
    cbn [mkApps]. apply interp_mkApps_cong.
    refine (trans (interp_subst0 _ _ _ _ _) _).
    unfold mkApp. cbn [interp]. rw apprel lamrel. apply sym, app_lam.
    rw arg. exact (transp2S (fun x X => x ∈ X)
      (sym (live_lift _ _ _ _ rec ok)) (sym (live_lift _ _ _ _ rec ok)) mem).
  - eapply al_eq.
    + refine (al_arg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ctx j args i src _ A
        (fun x rec => app (run_term ρ f rec) x) _ kind idx (ia ρ ok old) _).
      intros x hx. exact (al_map _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ctx _ _ F
        (fun h => app h x) _ (iff0 ρ ok old) (sound x hx)).
    + intro rec. unfold run_term, result. cbn [interp]. now rw mode nr.
  - eapply lift_method; [reflexivity|exact ok|exact kind|exact H|exact (IHderives ρ ok old)|exact H0].
  - assert (see : inspect g kn md u v n nest P j a (interp g v E c)).
    { destruct access as [child|[code val]].
      - exact (smaller _ _ _ (old _ _ _ child)).
      - destruct (AC.fcode_inj _ _ _ _ code) as [ej ea].
        refine (transpS (fun i => inspect g kn md u v n nest P i _ _) (sym ej) _).
        exact (transp2S (inspect g kn md u v n nest P (family root)) (sym ea) (sym val) start). }
    assert (branch : forall id k cd pv iv fields,
      nth_error md.(ind_bodies) j = Some id -> nth_error id.(ind_ctors) k = Some cd ->
      #|pv| = md.(ind_npars) -> tsat g w (ptel md) junk pv -> ctor_fits g w md id pv iv k fields ->
      a ≡ pv ++ iv -> interp g v E c ≡ ctor_val id k fields ->
      rec_ih_nested g kn u v w nest j k P cd (tenv g w (ctel cd) (penv g w md pv) fields) ->
      checks (branch_slots ds ci0.(BasicAst.ci_ind) k (left k) (observe ds ctx src) ++ ctx)
        [] (left k).(Ast.bbody)
        (run_term (case_scope g v ρ ci (map_predicate_k (fun x => x) (lift #|mf|) #|ctx| p)
                    k (right k) (interp g v E c)) (right k).(bbody)) A).
    { intros id k cd pv iv fields hi hk hp hs hf ea ex ih.
      apply (arms _ _ _ _ _ _ hi hk hp hs hf ea ex).
      - destruct (shape _ _ _ hi hk) as [_ [_ [_ len]]]. rw length_app len.
        exact (live_case _ _ _ _ _ _ _ _ ok).
      - exact (extend_fields_sound R j k _ P old (sndS ih)). }
    unfold run_term, result in *. destruct data.
    + eapply (al_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j a _ _ _ _ _ _ left right).
      * exact see.
      * exact (ps eq_refl).
      * intro rec. exact (live_lift _ _ _ _ rec ok).
      * intros id k cd hi hk. destruct (shape id k cd hi hk) as [single [hl [hr _]]].
        exact (conj (single eq_refl) (conj hl hr)).
      * exact branch.
    + eapply (al_proof_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j a _ left).
      * reflexivity.
      * exact see.
      * intros id k cd hi hk. exact (proj1 (proj2 (shape id k cd hi hk))).
      * exact branch.
Qed.
End Derive.

(** Lambda peeling is a consequence of [on_major], not a new layout
    condition on accepted recursive definitions. *)
Lemma peel_major ds i t : DirectList.on_major ds i t = true ->
  exists b, peel (S i) t = Some b.
Proof.
  induction i in t |- *; destruct t; try discriminate.
  - intros _. eexists. reflexivity.
  - exact (IHi _).
Qed.

Lemma peeled outer ds defs k d : DirectList.guard outer ds defs = true ->
  nth_error defs k = Some d -> exists src, peel (S d.(B.rarg)) d.(B.dbody) = Some src.
Proof.
  intros check hd. unfold DirectList.guard in check.
  apply andb_true_iff in check as [_ all].
  pose proof (proj1 (forallb_forall _ _) all d (nth_error_In _ _ hd)) as h.
  apply andb_true_iff in h as [h _]. apply andb_true_iff in h as [_ h].
  exact (peel_major _ _ _ h).
Qed.

Section Blocks.
Context (ds : template_staged_declarations) (defs : B.mfixpoint Ast.term)
  (g : genv) (kn : kername) (md : mutual_inductive_body)
  (u : Instance.t) (v : valuation) (n : nat) (nest : nest_ann n)
  (γ : nat -> ZFSet) (mf : mfixpoint) (m : nat -> nat)
  (family : fnode -> nat) (params : fnode -> list ZFSet) (major : fnode -> ZFSet).

Definition typed_recursors (data : bool) (inner : nat -> term) :=
  forall k d src Δ U, nth_error defs k = Some d ->
    peel (S d.(B.rarg)) d.(B.dbody) = Some src ->
    FixShape.strip_prods (m k) (fdty mf k) = Some (Δ,U) ->
    forall e, sat_ass g v (tenvn (m k) γ e) Δ ->
    derives ds defs g md u v n nest γ mf m family params major data (k,e)
      (fun _ _ _ => FalseS) (inputs d) (tenvn (m k) γ e) src (inner k)
      (interp g v (tenvn (m k) γ e) U).

Context (outer : nat) (guarded : DirectList.guard outer ds defs = true)
  (lengths : #|defs| = #|mf|)
  (arity : forall k d, nth_error defs k = Some d -> m k = S d.(B.rarg))
  (spine : forall k, k < #|mf| -> exists Δ U, FixShape.strip_prods (m k) (fdty mf k) = Some (Δ,U)).

Lemma input_length k d : nth_error defs k = Some d -> #|inputs d| = m k.
Proof.
  intro hd. unfold inputs, major_arguments.
  rw List.length_rev length_app repeat_length (arity _ _ hd). cbn. lia.
Qed.

Lemma typed_node data inner k e d src :
  typed_recursors data inner ->
  k < #|mf| -> proof_domain g v γ mf m k e ->
  nth_error defs k = Some d -> peel (S d.(B.rarg)) d.(B.dbody) = Some src ->
  derives ds defs g md u v n nest γ mf m family params major data (k,e)
    (fun _ _ _ => FalseS) (inputs d) (tenvn (m k) γ e) src (inner k)
    (fconcl g v γ mf m (k,e)).
Proof.
  intros typed hk he hd hs. destruct (spine k hk) as [Δ [U strip]].
  unfold fconcl. cbn. rw (strip_prods_concl _ _ _ _ strip).
  exact (typed k d src Δ U hd hs strip e (strip_prods_sat g v _ _ _ _ _ _ strip he)).
Qed.

Theorem derive_block_alignment inner :
  (forall k, k < #|mf| -> FixShape.relprods (m k) (fdty mf k)) ->
  typed_recursors true inner ->
  block_alignment ds defs g kn md u v n nest γ mf m family params major inner.
Proof.
  intros rel typed k e he.
  destruct (fnodes_inv _ _ _ _ _ _ he) as [hk [mem]]. cbn in hk, mem.
  destruct (nth_error defs k) as [d|] eqn:hd.
  2: { apply nth_error_None in hd. lia. }
  destruct (peeled outer ds defs k d guarded hd) as [src hs]. rw hs.
  intros P D small start.
  pose proof (typed_node _ _ _ _ _ _ typed hk (dsetn_dsetp _ _ _ _ _ _ mem) hd hs) as node.
  refine (derive_open ds defs g kn md u v n nest γ mf m family params major true (k,e)
    P D small start (fun _ => rel) _ _ _ _ _ _ node
    (fun rec => tenvn (m k) (ctx_env #|mf| (List.rev (fvals g v γ mf m rec)) γ) e) _ _).
  - rw (input_length _ _ hd). exact (live_input g v γ mf m k e).
  - intros i a x bad. destruct bad.
Qed.

Theorem derive_proof_alignment inner :
  typed_recursors false inner ->
  proof_alignment ds defs g kn md u v n nest γ mf m family params major.
Proof.
  intros typed k e hk he.
  destruct (nth_error defs k) as [d|] eqn:hd.
  2: { apply nth_error_None in hd. lia. }
  destruct (peeled outer ds defs k d guarded hd) as [src hs]. rw hs.
  intros P small start.
  pose proof (typed_node _ _ _ _ _ _ typed hk he hd hs) as node.
  refine (derive_open ds defs g kn md u v n nest γ mf m family params major false (k,e)
    P (fun _ => FalseS) small start _ _ _ _ _ _ _ node
    (fun rec => tenvn (m k) (ctx_env #|mf| (List.rev (fvals g v γ mf m rec)) γ) e) _ _).
  - discriminate.
  - rw (input_length _ _ hd). exact (live_input g v γ mf m k e).
  - intros i a x bad. destruct bad.
Qed.
End Blocks.


Section Checked.
Context {gc : GuardChecker} (Σ : global_env_ext) (g : genv) (mf : mfixpoint)
  (v : valuation) (γ : nat -> ZFSet) (evidence : entries Σ g mf v γ).

(** The syntax of the entries we need from [type_Fix]. All three rules
    below use actual entries. No model hypothesis on the interpretation
    of the method, the argument tuple or the recursive functions occurs
    in the declaration of [entry]. *)
Definition entry (mode : bool) (Δ : context) (t A : term) : Prop :=
  exists i s, Sort.is_propositional s = negb mode /\
    nth_error (guard_obligations Σ mf) i = Some (mk_fix_obligation Δ t A s).

Definition outer_assumption (Δ : context) :=
  exists Δ' d, Δ = Δ' ++ [d] /\ d.(decl_body) = None.

Lemma entry_mem mode Δ t A E :
  entry mode Δ t A -> outer_assumption Δ ->
  sat_ass g v E Δ -> (forall j, E (#|Δ| + j) ≡ γ j) ->
  result mode (interp g v E t) ∈ interp g v E A.
Proof.
  intros [i [s [hs hi]]] shape sat tail.
  set (vals := map E (seq 0 #|Δ|)).
  assert (hl : #|vals| = #|Δ|) by (unfold vals; now rw length_map length_seq).
  assert (same : forall j, ctx_env #|Δ| vals γ j ≡ E j).
  { intro j. unfold ctx_env, vals. destruct (Nat.ltb_spec j #|Δ|) as [lt|ge].
    - now rw (nth_map_seq _ _ _ _ lt).
    - refine (trans (sym (tail (j - #|Δ|))) _).
      now replace (#|Δ| + (j - #|Δ|)) with j by lia. }
  pose proof (open_obligation Σ g mf v γ evidence i _ vals hi shape hl
    (sat_ass_ext g v Δ E _ (fun j => sym (same j)) sat)) as h.
  pose proof (lam_prod_concl_ext g v t A s _ E same h) as r.
  unfold lam_prod_concl in r. rw hs in r. destruct mode; exact r.
Qed.

Context
  (ds : template_staged_declarations) (defs : B.mfixpoint Ast.term)
  (md : mutual_inductive_body) (u : Instance.t) (n : nat) (nest : nest_ann n)
  (m : nat -> nat) (family : fnode -> nat) (params : fnode -> list ZFSet)
  (major : fnode -> ZFSet) (data : bool) (root : fnode).
Local Abbreviation body := (derives ds defs g md u v n nest γ mf m family params major data root).

Lemma checked_value R ctx E src Δ t A :
  entry data Δ t A -> outer_assumption Δ ->
  sat_ass g v E Δ -> (forall j, E (#|Δ| + j) ≡ γ j) ->
  body R ctx E src (lift #|mf| #|ctx| t) (interp g v E A).
Proof. intros ht shape sat tail. apply ty_const. exact (entry_mem _ _ _ _ _ ht shape sat tail). Qed.

(** Discharge the extra binder for an IH result, including when the
    surrounding method computes a proof. *)
Lemma checked_method R ctx E j args i src a na s Δ A b B :
  DirectList.replay_head #|ctx| #|arities defs| j args = true -> nth_error args i = Some src ->
  body R ctx E src a (interp g v E A) ->
  entry data (vass na s A :: Δ) b (lift0 1 B) ->
  outer_assumption Δ -> sat_ass g v E Δ -> (forall q, E (#|Δ| + q) ≡ γ q) ->
  body R ctx E (Ast.tApp j args)
    ((lift #|mf| (S #|ctx|) b) {0 := a}) (interp g v E B).
Proof.
  intros kind idx sub ht [Δ' [d [hd ass]]] sat tail.
  eapply ty_method; [exact kind|exact idx|exact sub|].
  intros x hx. refine (transpS (fun X => _ ∈ X) (interp_lift0 g v 1 B (scons x E)) _).
  refine (entry_mem _ _ _ _ (scons x E) ht _ (mkAndS sat hx) _).
  - exists (vass na s A :: Δ'), d. split; [now rw hd|exact ass].
  - exact tail.
Qed.

Lemma checked_tuple Δ E args telescope :
  ctx_inst (entry true) Δ (map aa_arg args) (List.rev (lift_context #|Δ| 0 telescope)) ->
  outer_assumption Δ -> sat_ass g v E Δ -> (forall i, E (#|Δ| + i) ≡ γ i) ->
  tsat g v (List.rev telescope) γ (actual_values g v E args).
Proof.
  intros typed shape sat tail.
  assert (h : tsat g v (List.rev (lift_context #|Δ| 0 telescope)) E
    (map (interp g v E) (map aa_arg args))).
  { apply (ctx_inst_tsat g v (fun F => sat_ass g v F Δ ∧ (forall j, F (#|Δ| + j) ≡ γ j)) Δ);
      [|exact (mkAndS sat tail)].
    eapply ctx_inst_impl; [exact typed|].
    intros t A ht. constructor. intros F [sat' tail'].
    exact (entry_mem true Δ t A F ht shape sat' tail'). }
  rw map_map in h.
  refine (tsat_ext g v _ _ _ _ _ (fstS (tsat_lift_context g v #|Δ| 0 telescope E _) h)).
  intro i. rw (proj2 (Nat.ltb_ge i 0) (Nat.le_0_l i)). apply tail.
Qed.

Lemma checked_call_arguments (R : AC.fam) ctx E actuals k d args Δ telescope U :
  nth_error defs k = Some d -> k < #|mf| ->
  FixShape.strip_prods (m k) (fdty mf k) = Some (telescope,U) ->
  #|args| = m k ->
  (data = true -> Forall (fun a => Sort.is_propositional a.(aa_scod) = false) args) ->
  ctx_inst (entry true) Δ (map aa_arg args) (List.rev (lift_context #|Δ| 0 telescope)) ->
  outer_assumption Δ -> sat_ass g v E Δ -> (forall i, E (#|Δ| + i) ≡ γ i) ->
  (let t := (k,tup (actual_values g v E args)) in R (family t) (params t) (major t)) ->
  body R ctx E (Ast.tApp (Ast.tRel (reference ctx defs k)) actuals)
    (mkApps (tRel (reference ctx defs k)) (insert_args mf #|ctx| args))
    (fconcl g v γ mf m (k,tup (actual_values g v E args))).
Proof.
  intros hd hk ht len rel argsok shape sat tail child.
  eapply ty_recur; [exact hd|exact hk|exact ht|exact len|exact rel| |exact child].
  exact (checked_tuple _ _ _ _ argsok shape sat tail).
Qed.
End Checked.


(** A syntax-directed fragment with no extra guard obligations. The
    scrutinee is a unary, unindexed family. Intermediate matches can
    cross any number of families of the mutual declaration, including
    families with no recursive function. All results share a type in Γ.
    The leaves are ambient variables, recursive reads or applications
    of ambient methods. *)
Section Paths.
Context (g : genv) (good : genv_ok g) (kn : kername)
  (md : mutual_inductive_body) (np : md.(ind_npars) = 0)
  (u : Instance.t) (v : valuation) (n : nat) (nest : nest_ann n)
  (ds : template_staged_declarations) (defs : B.mfixpoint Ast.term)
  (Γ : context) (γ : nat -> ZFSet) (sat : sat_ctx g v γ Γ)
  (mf : mfixpoint) (target : nat -> nat) (B0 : term) (data : bool).
Let w := subst_instance_valuation u v.
Let ind j := {| inductive_mind := kn; inductive_ind := j |}.
Let dom j := tInd (ind j) u [].
Let V j := g.(g_ind) (ind j) u v [].
Let A := interp g v γ B0.
Let key (t : fnode) := target t.1.
Let par (_ : fnode) : list ZFSet := [].
Let arg (t : fnode) := pfst t.2.
Let ar (_ : nat) := 1.
Context (base : data = false -> A ⊂ oneS)
  (sig : forall k, k < #|mf| -> exists na s,
    FixShape.strip_prods 1 (fdty mf k) = Some ([vass na s (dom (target k))], lift0 1 B0))
  (branches : forall j id k, nth_error md.(ind_bodies) j = Some id ->
    forall idxs x, g.(g_branch) (ind j) k u v [] idxs x ≡ branch_sem g md id k u v [] idxs x).

Definition locals := nat -> nat -> bool -> Prop.
Definition fields (j k : nat) (cd : constructor_body) : locals :=
  fun q i strict => strict = true /\ exists d,
    nth_error cd.(cstr_args) q = Some d /\ d.(decl_body) = None /\
    subst_instance u d.(decl_type) = dom i /\
    nest j k q = Some (hole_occ n (fun _ => AC.fcode i [])).

Definition scope (root : fnode) (R : AC.fam) (E : nat -> ZFSet) (l : locals) : SProp :=
  forall q i strict, l q i strict -> E q ∈ V i ∧
    if strict then R i [] (E q) else
      (AC.fcode i [] ≡ AC.fcode (key root) [] ∧ E q ≡ arg root).

Lemma fields_scope (idxs : list ZFSet) root R E j id k cd pv iv bs x :
  nth_error md.(ind_bodies) j = Some id -> nth_error id.(ind_ctors) k = Some cd ->
  Sort.is_propositional id.(ind_sort) = false ->
  #|pv| = md.(ind_npars) -> ctor_fits g w md id pv iv k bs -> x ≡ ctor_val id k bs ->
  scope root (extend_fields n nest R j k (tenv g w (ctel cd) (penv g w md pv) bs))
    (ctx_env #|cd.(cstr_args)| (g.(g_branch) (ind j) k u v [] idxs x) E) (fields j k cd).
Proof.
  intros hi hk sort len fit ex q i strict [-> [d [hd [hb [ht hn]]]]].
  rw np in len. destruct pv as [|p pv]; [|discriminate].
  unfold ctor_fits in fit. rw hk in fit. destruct fit as [size [tel _]].
  set (F := tenv g w (ctel cd) (penv g w md []) bs).
  have lt := nth_error_Some_length hd.
  assert (lookup : ctx_env #|cd.(cstr_args)| (g.(g_branch) (ind j) k u v [] idxs x) E q ≡ F q).
  { unfold ctx_env. rw (proj2 (Nat.ltb_lt _ _) lt).
    refine (trans (fequal (fun l => nth q l ∅) (branches _ _ _ hi idxs x)) _).
    unfold branch_sem. rw hk (branch_fields_rel _ _ _ _ sort) -(eqS_nat _ _ size) (nth_map_seq _ _ _ _ lt).
    exact (fequal (fun l => tenv g w (ctel cd) (penv g w md []) l q)
      (trans (fequal (branch_bs id #|bs|) ex) (dec_ctor_val _ _ _ sort))). }
  split.
  - refine (transpS (fun z => z ∈ V i) (sym lookup) _).
    assert (hr : nth_error (ctel cd) (#|cd.(cstr_args)| - S q) = Some d).
    { unfold ctel. rw -nth_error_rev; assumption. }
    pose proof (tsat_nth _ _ _ _ _ _ _ tel hr hb) as h.
    unfold ctel in h. rw List.length_rev in h.
    replace (#|cd.(cstr_args)| - S (#|cd.(cstr_args)| - S q)) with q in h by lia.
    refine (transpS (fun X => F q ∈ X) _ h).
    refine (trans (sym (interp_subst_instance g v u _ _ good)) _).
    rw ht. reflexivity.
  - refine (transpS (extend_fields n nest R j k F i []) (sym lookup) _).
    exact (hole_ih n _ _ _ _ i [] (extend_fields_here n nest R j k F q _ hn) (eqS_refl _)).
Qed.

Definition ambient r ty := exists d, nth_error Γ r = Some d /\ lift0 (S r) d.(decl_type) = ty.
Lemma ambient_mem r ty : ambient r ty -> γ r ∈ interp g v γ ty.
Proof.
  intros [d [hd <-]].
  exact (transpS (fun X => γ r ∈ X) (sym (interp_lift0 _ _ _ _ _))
    (fstS (sat_ctx_nth _ _ _ _ _ _ sat hd))).
Qed.

Lemma residual k e : k < #|mf| -> fconcl g v γ mf ar (k,e) ≡ A.
Proof.
  intro hk. destruct (sig _ hk) as [na [s hs]].
  unfold fconcl, ar. cbn [fst snd]. rw (strip_prods_concl _ _ _ _ hs).
  exact (interp_lift0 _ _ _ _ _).
Qed.

Definition method_term h r na s :=
  tApp na s s B0 (lift0 1 B0) (tRel (S (h+r))) (tRel 0).

(** These rules inspect syntax and field annotations only. In particular
    [path_call] needs neither a semantic tuple nor a typing obligation. *)
Context (leaf : term) (leaf_src : Ast.term)
  (leaf_type : interp g v γ leaf ∈ A).

Inductive path_body : locals -> list guard_slot -> Ast.term -> term -> Prop :=
| path_leaf l ctx :
    path_body l ctx leaf_src (lift #|mf| #|ctx| (lift0 #|ctx| leaf))
| path_call l ctx q k d a :
    nth_error defs k = Some d -> k < #|mf| ->
    l q (target k) true -> a.(aa_arg) = tRel q ->
    (data = true -> Sort.is_propositional a.(aa_scod) = false) ->
    path_body l ctx (Ast.tApp (Ast.tRel (reference ctx defs k)) [Ast.tRel q])
      (mkApps (tRel (reference ctx defs k)) (insert_args mf #|ctx| [a]))
| path_method l ctx r na s src t :
    ambient r (tProd na s s B0 (lift0 1 B0)) ->
    Sort.is_propositional s = negb data ->
    path_body l ctx src t ->
    path_body l ctx (Ast.tApp (Ast.tRel (#|ctx| + #|mf| + r)) [src])
      ((lift #|mf| (S #|ctx|) (method_term #|ctx| r na s)) {0 := t})
| path_case l ctx q j strict ci0 p0 bs0 ci p bs
    (left : nat -> Ast.branch Ast.term) (right : nat -> branch term) :
    l q j strict -> ci.(ci_ind) = ind j -> p.(puinst) = u -> p.(pparams) = [] ->
    (data = true -> Sort.is_propositional p.(psort) = false) ->
    (forall id k cd, nth_error md.(ind_bodies) j = Some id -> nth_error id.(ind_ctors) k = Some cd ->
      Sort.is_propositional id.(ind_sort) = false /\
      nth_error bs0 k = Some (left k) /\ nth_error bs k = Some (right k) /\
      #|branch_slots ds ci0.(BasicAst.ci_ind) k (left k) (observe ds ctx (Ast.tRel q))| =
        #|cd.(cstr_args)| /\ #|(right k).(bcontext)| = #|cd.(cstr_args)|) ->
    (forall id k cd, nth_error md.(ind_bodies) j = Some id -> nth_error id.(ind_ctors) k = Some cd ->
      path_body (fields j k cd)
       (branch_slots ds ci0.(BasicAst.ci_ind) k (left k) (observe ds ctx (Ast.tRel q)) ++ ctx)
       (left k).(Ast.bbody) (right k).(bbody)) ->
    path_body l ctx (Ast.tCase ci0 p0 (Ast.tRel q) bs0)
      (tCase ci (map_predicate_k id (lift #|mf|) #|ctx| p) (lift #|mf| #|ctx| (tRel q)) bs).

Lemma path_body_type l ctx src t :
  path_body l ctx src t ->
  forall root R E, scope root R E l -> (forall j, E (#|ctx|+j) ≡ γ j) ->
    derives ds defs g md u v n nest γ mf ar key par arg data root R ctx E src t A.
Proof.
  intro tree. induction tree as
    [l ctx|l ctx q k d a hd hk child ea rel
    |l ctx r na s src t meth sort sub ih
    |l ctx q j strict ci0 p0 bs0 ci p bs left right atq eind eu ep pred arms sub ih];
    intros root R E scoped tail.
  - apply ty_const.
    assert (h : interp g v E (lift0 #|ctx| leaf) ∈ A).
    { refine (transpS (fun z => z ∈ A) (sym (interp_lift0 _ _ _ _ _)) _).
      exact (transpS (fun z => z ∈ A) (sym (interp_ext g v leaf _ γ tail)) leaf_type). }
    unfold result. destruct data eqn:mode.
    + exact h.
    + exact (transpS (fun z => z ∈ A) (fstS (in_oneS _) (base eq_refl _ h)) h).
  - destruct (scoped _ _ _ child) as [mem smaller].
    destruct (sig _ hk) as [na [s strip]].
    eapply ty_change; [|exact (residual k (tup (actual_values g v E [a])) hk)].
    eapply ty_recur; [exact hd|exact hk|exact strip|reflexivity| | |].
    + intro h. constructor; [exact (rel h)|constructor].
    + unfold actual_values. cbn [map]. rw ea. exact (mkAndS mem ttS).
    + unfold actual_values. cbn [map]. rw ea.
      exact (transpS (R (target k) []) (sym (pfst_pair (E q) ∅)) smaller).
  - refine (ty_method ds defs g md u v n nest γ mf ar key par arg data root R ctx E (Ast.tRel (#|ctx| + #|mf| + r))
      [src] 0 src t A (method_term #|ctx| r na s) A eq_refl eq_refl (ih _ _ _ scoped tail) _).
    intros x hx. pose proof (ambient_mem _ _ meth) as h.
    unfold method_term, result. cbn [interp scons] in h |- *. rw sort in h. rw sort.
    destruct data.
    + refine (transpS (fun z => app (E (#|ctx|+r)) x ∈ z) (interp_lift0 g v 1 B0 (scons x γ)) _).
      exact (InformativeProducts.app_in_pi _ _ _ _ (transpS (fun z => z ∈ _) (sym (tail r)) h) hx).
    + refine (transpS (fun z => ∅ ∈ z) (interp_lift0 g v 1 B0 (scons x γ)) _).
      exact (propPi_app _ _ _ _ h hx).
  - destruct (scoped _ _ _ atq) as [_ access].
    eapply (ty_case ds defs g md u v n nest γ mf ar key par arg data root R ctx E ci0 p0 (Ast.tRel q) bs0 j [] (tRel q) ci p bs left right).
    + exact pred.
    + intros id k cd hi hk. destruct (arms _ _ _ hi hk) as [nr [hl [hr [ls lr]]]].
      split; [intros _; congruence|]. split; [exact hl|]. split; [exact hr|congruence].
    + intros id k cd pv iv children hi hk hp hs hf eq ex.
      destruct (arms _ _ _ hi hk) as [nr [hl [hr [ls lr]]]].
      rw eind eu ep lr. apply (ih id k cd hi hk).
      * exact (fields_scope _ root R E _ _ _ _ _ _ _ _ hi hk nr hp hf ex).
      * intro r. rw length_app ls -Nat.add_assoc ctx_env_after. apply tail.
    + destruct strict; [left|right]; exact access.
Qed.


Definition initial k : locals :=
  fun q j strict => q = 0 /\ j = target k /\ strict = false.
Definition path_block (inner : nat -> term) :=
  forall k d src, nth_error defs k = Some d ->
    peel (S d.(B.rarg)) d.(B.dbody) = Some src ->
    path_body (initial k) (inputs d) src (inner k).

Context (len : #|defs| = #|mf|)
  (unary : forall k d, nth_error defs k = Some d -> d.(B.rarg) = 0).

Lemma paths_typed inner :
  path_block inner ->
  typed_recursors ds defs g md u v n nest γ mf ar key par arg data inner.
Proof.
  intros paths k d src Δ U hd peel' strip e hs.
  have hk := nth_error_Some_length hd. rw len in hk.
  destruct (sig _ hk) as [na [s h]]. unfold ar in strip. rw h in strip.
  injection strip as <- <-.
  refine (ty_change ds defs g md u v n nest γ mf ar key par arg data (k,e) _ _ _ _ _ A _ _ _).
  - apply (path_body_type _ _ _ _ (paths k d src hd peel')).
    + intros q j strict [-> [-> ->]]. split; [exact (sndS hs)|].
      split; reflexivity.
    + intro i. unfold inputs, major_arguments. rw (unary _ _ hd). reflexivity.
  - exact (sym (interp_lift0 _ _ 1 _ _)).
Qed.

Lemma path_major k e :
  k < #|mf| -> proof_domain g v γ mf ar k e -> arg (k,e) ∈ V (target k).
Proof.
  intros hk h. destruct (sig _ hk) as [na [s strip]].
  exact (sndS (strip_prods_sat g v 1 _ _ _ _ _ strip h)).
Qed.

Section Decision.
Context (outer : nat) (accepted : DirectList.guard outer ds defs = true).
Lemma path_arity k d : nth_error defs k = Some d -> ar k = S d.(B.rarg).
Proof. intro hd. now rw (unary k d hd). Qed.
Lemma path_spine k : k < #|mf| -> exists Δ U,
  FixShape.strip_prods (ar k) (fdty mf k) = Some (Δ,U).
Proof. intros hk. destruct (sig k hk) as [na [s h]]. eauto. Qed.

Theorem path_alignment inner :
  path_block inner ->
  (if data then
    (forall k, k < #|mf| -> FixShape.relprods 1 (fdty mf k)) ->
    block_alignment ds defs g kn md u v n nest γ mf ar key par arg inner
   else proof_alignment ds defs g kn md u v n nest γ mf ar key par arg).
Proof.
  intro syntax. pose proof (paths_typed inner syntax) as typed.
  destruct data.
  - intro relevant. exact (derive_block_alignment ds defs g kn md u v n nest γ mf ar key par arg
      outer accepted len path_arity path_spine inner relevant typed).
  - exact (derive_proof_alignment ds defs g kn md u v n nest γ mf ar key par arg
      outer accepted len path_arity path_spine inner typed).
Qed.

Theorem path_certificate inner :
  path_block inner ->
  (forall k, k < #|mf| -> FixShape.strip_lambdas 1 (fdbody mf k) = Some (inner k)) ->
  (forall k, k < #|mf| -> if data then FixShape.relprods 1 (fdty mf k)
                         else FixShape.proprods 1 (fdty mf k)) ->
  branch_certificate g v γ mf kn md u n nest ar key par arg.
Proof.
  intros syntax stripped products.
  pose proof (path_alignment inner syntax) as h.
  destruct data.
  - refine (data_branches _ _ _ _ _ _ _ _ _ _ _ _ _ inner _ products stripped _).
    + intros [k e] node. destruct (fnodes_inv _ _ _ _ _ _ node) as [hk [mem]].
      exact (path_major k e hk (dsetn_dsetp _ _ _ _ _ _ mem)).
    + exact (guarded_branches outer ds defs g kn md u v n nest γ mf ar key par arg inner
        len accepted (h products)).
  - refine (proof_branches _ _ _ _ _ _ _ _ _ _ _ _ _ path_major _ _).
    + intros k hk. split; [unfold ar; lia|exact (products _ hk)].
    + exact (guarded_proofs outer ds defs g kn md u v n nest γ mf ar key par arg len accepted h).
Qed.


End Decision.
Theorem lean_paths check_univs decl check_retro ctx originals inner :
  defs = LeanGuard.block originals ->
  @template_recursive_guard lean_template_guard check_univs decl check_retro ds false ctx originals = true ->
  template_structural_fix_guard ds defs = false ->
  path_block inner ->
  (forall k, k < #|mf| -> FixShape.strip_lambdas 1 (fdbody mf k) = Some (inner k)) ->
  (forall k, k < #|mf| -> if data then FixShape.relprods 1 (fdty mf k)
                         else FixShape.proprods 1 (fdty mf k)) ->
  (forall P, rec_step_nested g kn md u v nest P ->
      forall j a x, x ∈ g.(g_ind) (ind j) u v a -> P j a x) ->
  nested_block g v γ mf.
Proof.
  intros eq ok nonstruct paths stripped products induction.
  refine (nested_at g v γ mf kn md u n nest ar key par arg induction _).
  refine (path_certificate #|ctx| _ inner paths stripped products).
  rw eq. rw eq in nonstruct.
  exact (lean_nested_scan check_univs decl check_retro ds ctx originals ok nonstruct).
Qed.

End Paths.
End ModelNestedAlignmentF.

Module ModelNestedAlignment (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelGlobal.ModelGlobal Z C.
Include ModelNestedAlignmentF Z C.
End ModelNestedAlignment.
