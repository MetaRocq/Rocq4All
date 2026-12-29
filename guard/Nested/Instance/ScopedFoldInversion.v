(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICInduction PCUICTyping PCUICLiftSubst PCUICGuard PCUICCumulativitySpec.
From MetaRocq.SafeChecker Require Import TemplateStaged.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape PCUICNestedListGuard
  TemplateNestedStructuralGuard TemplateDirectListGuard TemplateListGuardSoundness
  TemplateDirectListGuardSoundness TemplateThunkSoundness.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets ScopedFold ScopedFoldTrace.
Module ScopedFoldInversion (Import Z : IZFU) (D : ScopedFold.FoldBase Z).
Module Trace := ScopedFoldTrace.ScopedFoldTrace Z D.
Module F := Trace.F.
Module Calls := DirectListSoundness.
Import D D.L F F.Ls NestedListGuard.
Module A := Ast.
Set Default Goal Selector "!".

(** Any observable result of a function graph forces the arguments
    into their domains. There is no assumption of a typing derivation
    for each subterm in a recursively extended valuation. *)
Lemma domain_of_result g v γ T args f :
    FixShape.relprods #|args| T ->
    f ∈ interp g v γ T ->
    forall z, z ∈ apps f args ->
    tup args ∈ dsetn g v #|args| T γ.
Proof.
  induction args as [|a args ih] in γ,T,f |- *; intros rel typed z mem.
  - exact empty_in_oneS.
  - have E : dsetn g v (S #|args|) T γ =
      dsetn g v (S #|args|) (RecursionSyntax.strip_up T) γ.
    { clear rel typed ih. induction T; try reflexivity. exact IHT. }
    cbn [length apps] in *. rw E. rw -interp_strip_up in typed.
    cbn [FixShape.relprods] in rel.
    destruct (RecursionSyntax.strip_up T); try discriminate.
    apply andb_prop in rel as [sort tail]. apply negb_true_iff in sort.
    cbn [interp] in typed. rw sort in typed.
    assert (used : exS ZFSet (fun y => y ∈ app f a)).
    { clear ih tail E. revert mem. generalize (app f a).
      induction args as [|x xs rec]; intros h obs.
      - exists z. exact obs.
      - destruct (rec (app h x) obs) as [y hy]. exact (app_elem _ _ _ hy). }
    destruct used as [y hy].
    assert (inside : a ∈ interp g v γ t1).
    { refine (app_lam_dom _ (app f) a y _).
      exact (transpS (fun h => y ∈ app h a) (sym (lam_app_eta _ _ _ typed)) hy). }
    apply pair_in_dsetn; [exact sort|exact inside|].
    exact (ih _ _ (app f a) tail (app_in_pi _ _ _ _ typed inside) z mem).
Qed.

Lemma prefix_rel prefix T :
    FixShape.relprods (S prefix) T -> FixShape.relprods prefix T.
Proof.
  induction prefix as [|k ih] in T |- *; [reflexivity|].
  cbn [FixShape.relprods]. destruct (RecursionSyntax.strip_up T); try discriminate.
  move/andP => [ok tail]. now apply/andP; split; [|apply ih].
Qed.

Section Declared.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) g (env : guard_environment (cf:=cf) Σ g)
    (i : inductive) (md : mutual_inductive_body) (u : Instance.t) (v : valuation) (X : ZFSet) (size : #|u| = #|abstract_instance md.(ind_universes)|) (sat : satisfies v (global_ext_constraints Σ)).
Let L := g.(g_ind) i u v [X].

Lemma declared_application γ kn cb ui body d prefix x z na s r A B :
    declared_constant Σ kn cb -> cb.(cst_body) = Some body ->
    subst_instance ui body = tFix [d] 0 ->
    subst_instance ui cb.(cst_type) = d.(dtype) ->
    consistent_instance_ext Σ cb.(cst_universes) ui ->
    FixShape.relprods (S #|prefix|) d.(dtype) ->
    dconcln #|prefix| d.(dtype) = tProd na s r A B ->
    Sort.is_propositional r = false ->
    interp g v (tenvn #|prefix| γ (tup prefix)) A ≡ L ->
    z ∈ apps (g.(g_const) kn ui v) (prefix ++ [x]) ->
    (forall (Σ' : global_env_ext) d', PCUICGuardDepth.def_depth d' <= guard_depth Σ' d') ->
    valid_call g i u v X γ d prefix (g.(g_const) kn ui v).
Proof.
  intros decl def fixeq ty ui_ok rel last comp dom result hdepth.
  destruct (declared_fold Σ g env v γ kn cb ui body d decl def fixeq ty ui_ok sat hdepth)
    as [eq [typed [hok hdom]]].
  pose proof (transpS (fun f => f ∈ _) (sym eq) typed) as member.
  refine (valid_prefix Σ g i md u v X size γ d prefix _ na s r A B eq member _ last comp dom hok hdom).
  have e : forall f, apps f (prefix ++ [x]) = app (apps f prefix) x.
  { clear rel last dom result. induction prefix as [|a l ih]; intro f; [reflexivity|exact (ih (app f a))]. }
  rw e in result. destruct (app_elem _ _ _ result) as [y hy].
  exact (domain_of_result _ _ _ _ prefix _ (prefix_rel _ _ rel) member _ hy).
Qed.
End Declared.

(** The checker inspects flattened Template applications. Invert one
    argument at a time, retaining the result sort of each application. *)
Inductive erased : term -> expr -> Prop :=
| ev i : erased (tRel i) (var i)
| ea na s r A B t u f a : erased t f -> erased u a ->
    erased (tApp na s r A B t u) (ap f a)
| eu s r t e : erased t e -> erased (tUp s r t) e
| eua s r t e : erased t e -> erased (tUpA s r t) e.

Fixpoint live (t : term) :=
  match t with
  | tApp _ _ r _ _ f x => negb (Sort.is_propositional r) && live f && live x
  | tUp _ _ t | tUpA _ _ t => live t
  | _ => true
  end.

Lemma computational t e : erased t e -> live t -> implements t e.
Proof.
  induction 1; intro ok; try solve [constructor; auto].
  cbn in ok. move/andP: ok => [/andP [/negbTE comp left] right]. now constructor; auto.
Qed.

Inductive rendered : A.term -> expr -> Prop :=
| rv i : rendered (A.tRel i) (var i)
| ra i args a f e : rendered (A.mkApps (A.tRel i) args) f ->
    rendered a e -> rendered (A.mkApps (A.tRel i) (args ++ [a])) (ap f e).

Lemma recover t e : rendered (PCUICToTemplate.trans t) e -> erased t e.
Proof.
  induction t using PCUICInduction.term_forall_list_ind in e |- *; intro h;
    try solve [constructor; auto].
  all: cbn [PCUICToTemplate.trans] in h; inversion h; subst; try solve [constructor].
  all: try solve [destruct args; discriminate].
  - destruct (PCUICToTemplate.trans t3); discriminate.
  - destruct (template_mkApps_snoc_inv _ (PCUICToTemplate.trans t4) (A.tRel i) _
      (trans_template_flat t3) eq_refl (eq_sym H)) as [xs [fun_eq split]].
    apply List.app_inj_tail in split as [<- ->]. constructor.
    + apply IHt3. now rw fun_eq.
    + now apply IHt4.
  - destruct args, args0; discriminate.
  - destruct args, args0; discriminate.
  - unfold trans_prim in *. destruct p.π2; discriminate.
  - unfold trans_prim in *. destruct p.π2, args; discriminate.
Qed.

(** The executable recognizer fixes both the argument order of the
    callback and every argument of the recursive tail call. *)
Lemma recognized_cons raw i br :
    list_fold_case raw = Some (i,br) -> rendered br.(A.bbody) F.cons_body.
Proof.
  unfold list_fold_case.
  repeat match goal with
    |- context [match ?x with _ => _ end] => destruct x eqn:?; try discriminate
  end.
  intros [= <- <-].
  repeat match goal with H : ?x = ?y |- context [?x] => rw H end.
  unfold F.cons_body, F.tail_call.
  apply (ra 3 [A.tRel 1;A.tRel 0]).
  - apply (ra 3 [A.tRel 1]); [apply (ra 3 [])|]; constructor.
  - apply (ra 7 [A.tRel 6;A.tRel 5;A.tRel 4;A.tRel 3]); [|constructor].
    apply (ra 7 [A.tRel 6;A.tRel 5;A.tRel 4]); [|constructor].
    apply (ra 7 [A.tRel 6;A.tRel 5]); [|constructor].
    apply (ra 7 [A.tRel 6]); [apply (ra 7 [])|]; constructor.
Qed.

Lemma scanned_fold ds ctx kn ui xs roots strict :
    list_fold_head ds ctx (A.tConst kn ui) xs = Subterm roots strict ->
    exists cb raw i br,
      staged_completed_lookup ds kn = Some (A.Env.ConstantDecl cb) /\
      cb.(A.Env.cst_body) = Some raw /\
      list_fold_case raw = Some (i,br) /\ rendered br.(A.bbody) F.cons_body.
Proof.
  cbn [list_fold_head].
  destruct (staged_completed_lookup ds kn) as [[cb|]|] eqn:decl; try discriminate.
  destruct (A.Env.cst_opaque cb), (A.Env.cst_quot cb), (A.Env.cst_body cb) as [raw|] eqn:body;
    try discriminate.
  destruct (list_fold_case raw) as [[i br]|] eqn:check; try discriminate.
  intros _. exists cb, raw, i, br. repeat split; try assumption.
  exact (recognized_cons _ _ _ check).
Qed.

(** Reconstruct the erased edge at the point where a marked list
    callback reads the head. [reach] describes the enclosing path into
    the five-argument application, including any leading parameters. *)
Section Visit.
Context (defs : TemplateBasicAst.mfixpoint A.term) (major : A.term)
    (li : inductive) (ui : Instance.t) (elt last : A.term).
Let arities := List.rev (map (@TemplateBasicAst.rarg A.term) defs).
Let invokes := Calls.invokes ThunkSoundness.force arities.
Fixpoint cells (xs : list A.term) :=
  match xs with [] => last | x :: tail => ListGuard.cell li ui elt x (cells tail) end.

Lemma visit_member xs x :
    In x xs -> exists tail, ListGuard.visits li (cells xs) x tail.
Proof.
  induction xs as [|a xs ih]; [intros []|].
  intros [<-|inside].
  - exists (cells xs). constructor.
  - destruct (ih inside) as [tail h]. exists tail. now apply ListGuard.later.
Qed.

Lemma fold_edge kn u a q b step xs values heads x :
    Calls.path ThunkSoundness.force values xs (cells heads) ->
    (forall child, invokes child values [] (A.tApp (A.tConst kn u) [a;q;b;step;xs]) ->
      Calls.block_call ThunkSoundness.force defs child major) ->
    (forall tail, exists ih, invokes x values [x;tail;ih] step) ->
    In x heads -> Calls.block_call ThunkSoundness.force defs x major.
Proof.
  intros path reach reads inside. destruct (visit_member _ _ inside) as [tail visited].
  destruct (reads tail) as [ih enter]. apply reach.
  exact (Calls.step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ path visited enter).
Qed.
End Visit.

(** The partial evaluator needs no independent proof of a callback's
    closure under arbitrary answers. Instantiate the ordinary typed
    callback at the constant table that returns the proposed answer. *)
Inductive exists_in {X : Set} (j : X) (js : list X) : SProp :=
| present : In j js -> exists_in j js.

Section Induction.
Context {I J : Set} (render : J -> A.term) (nodes : I -> SProp)
  (rep : I -> J -> SProp) (defs : TemplateBasicAst.mfixpoint A.term)
  (major : J) (Y : ZFSet) (c : (I -> ZFSet) -> ZFSet)
  (call : ZFSet -> I) (K : ZFSet -> ZFSet -> ZFSet -> ZFSet -> ZFSet).
Let answers := fun _ : I => Y.
Let total := Trace.M.typed_table nodes answers.
Let Q := fun _ : ZFSet => Y.
Let minor a xs y (r : I -> ZFSet) := K a xs (r (call a)) y.

Lemma marked_heads (l : list ZFSet) (js : list J)
    li ui elt last kn u a q b step xs values :
    Calls.path ThunkSoundness.force values xs (cells li ui elt last (map render js)) ->
    (forall child, Calls.invokes ThunkSoundness.force
      (List.rev (map (@TemplateBasicAst.rarg A.term) defs)) child values []
        (A.tApp (A.tConst kn u) [a;q;b;step;xs]) ->
      Calls.block_call ThunkSoundness.force defs child (render major)) ->
    (forall j tail, In j js -> exists ih,
      Calls.invokes ThunkSoundness.force (List.rev (map (@TemplateBasicAst.rarg A.term) defs))
        (render j) values [render j;tail;ih] step) ->
    (forall x, In x l -> nodes (call x) ∧
      exS J (fun j => rep (call x) j ∧ exists_in j js)) ->
    (forall x t y r, In x l -> incl t l ->
      total r -> y ∈ Y ->
      apply_step (c r) x (spine t) y ∈ Y ∧
      K x (spine t) (r (call x)) y ≡ apply_step (c r) x (spine t) y) ->
    Trace.branches render nodes answers rep defs major c Q minor l.
Proof.
  intros path reach reads valid typed.
  enough (go : forall t, incl t l ->
      Trace.branches render nodes answers rep defs major c Q minor t) by exact (go l (fun _ h => h)).
  intro t. induction t as [|x t ih]; intros sub; [exact ttS|].
  have here := sub x (or_introl eq_refl).
  have rest : incl t l by intros z hz; apply sub; now right.
  split; [|exact (ih rest)].
  destruct (valid x here) as [node [j [repr [mem]]]].
  have edge := fold_edge defs (render major) li ui elt last kn u a q b step xs values
    (map render js) (render j) path reach (fun tail => reads j tail mem) (in_map _ _ _ mem).
  refine (Trace.head_branch render nodes answers rep defs major c Q minor x (spine t)
    (call x) j (K x (spine t)) node repr edge (fun _ _ => eqS_refl _) _ _).
  - intros z y hz hy. destruct (typed x t y (fun _ => z) here rest (fun _ _ => hz) hy)
      as [inside eq]. exact (transpS (fun v => v ∈ Y) (sym eq) inside).
  - intros r y ok hy. exact (sndS (typed x t y r here rest ok hy)).
Qed.
End Induction.

(** Evaluate the head callback from its three binders. Applications
    of recursive self are read only at the current head. *)
Section Callback.
Context (g : genv) (v : valuation) (s : sort) (out : Sort.is_propositional s = false).

(** Application caches and the result annotation of each lambda do
    not participate in this interpretation. *)
Inductive body_code : term -> (ZFSet -> ZFSet -> ZFSet -> ZFSet) -> Prop :=
| head_call a b A C : body_code (tApp a b s A C (tRel 5) (tRel 2)) (fun _ x _ => x)
| accumulated : body_code (tRel 0) (fun _ _ y => y)
| initial kn u : body_code (tConst kn u) (fun _ _ _ => g.(g_const) kn u v)
| combine a b A C a' b' A' C' x y p q :
    body_code x p -> body_code y q ->
    body_code (tApp a b s A C (tApp a' b' s A' C' (tRel 6) x) y)
      (fun op h t => app (app op (p op h t)) (q op h t)).

Lemma code_eval t p (code : body_code t p) E :
  interp g v E t ≡ p (E 6) (app (E 5) (E 2)) (E 0).
Proof.
  induction code; cbn [interp]; try reflexivity; rw out; [reflexivity|].
  apply fequal2; [now apply fequal|assumption].
Qed.

Lemma apply_callback t p (code : body_code t p) E
    n r X R n' r' L R' n'' r'' Z R'' x xs y :
    x ∈ interp g v E X ->
    xs ∈ interp g v (scons x E) L ->
    y ∈ interp g v (scons xs (scons x E)) Z ->
    apply_step (interp g v E
      (tLambda n r s X R (tLambda n' r' s L R' (tLambda n'' r'' s Z R'' t)))) x xs y
      ≡ p (E 3) (app (E 2) x) y.
Proof.
  intros hx ht hy. unfold apply_step. cbn [interp]. rw out.
  refine (trans (fequal (fun h => app (app h xs) y) (app_lam _ _ _ hx)) _).
  refine (trans (fequal (fun h => app h y) (app_lam _ _ _ ht)) _).
  exact (trans (app_lam _ _ _ hy) (code_eval _ _ code (scons y (scons xs (scons x E))))).
Qed.
End Callback.

(** The erased fold recognizer supplies both branch sizes and the
    exact two callback expressions. The remaining information is read
    from the PCUIC annotations, which Template erases. *)
Definition translate := PCUICToTemplate.trans.
Fixpoint drop (n : nat) (t : A.term) :=
  match n, t with S k, A.tLambda _ _ body => drop k body | _, _ => t end.

Lemma drop_ok n t inner : FixShape.strip_lambdas n t = Some inner ->
    drop n (translate t) = translate inner.
Proof.
  induction n in t |- *; [now intros [= ->]|].
  destruct t; try discriminate. exact (IHn _).
Qed.

Lemma recognized_case d i br :
    list_fold_case (translate (tFix [d] 0)) = Some (i,br) ->
    exists ci p z,
      drop 5 (translate d.(dbody)) = A.tCase ci p (A.tRel 0) [z;br] /\
      ci.(ci_ind) = i /\ #|z.(A.bcontext)| = 0 /\ #|br.(A.bcontext)| = 2 /\
      z.(A.bbody) = A.tRel 2.
Proof.
  cbn [translate PCUICToTemplate.trans list_fold_case].
  unfold list_fold_case. cbn.
  repeat match goal with
    |- context [match ?x with _ => _ end] => destruct x eqn:?; try discriminate
  end.
  intros [= <- <-]. eexists _, _, _. cbn [drop]. split; [reflexivity|]. repeat split; try reflexivity; repeat match goal with H : ?x = ?y |- context [?x] => rw H end; reflexivity.
Qed.

Lemma recovered_layout γ A Q b c d i br Δ T ci p z s :
    list_fold_case (translate (tFix [d] 0)) = Some (i,br) ->
    FixShape.strip_prods 5 d.(dtype) = Some (Δ,T) ->
    FixShape.relprods 5 d.(dtype) ->
    FixShape.strip_lambdas 5 d.(dbody) = Some (tCase ci p (tRel 0) [z;s]) ->
    Sort.is_propositional p.(psort) = false ->
    live z.(bbody) -> live s.(bbody) ->
    fold_body i d γ [A;Q;b;c] b c.
Proof.
  intros ok prods rel shape sort lz ls.
  destruct (recognized_case _ _ _ ok) as (info & pred & nilb & raw & idx & nz & ns & base).
  rw (drop_ok _ _ _ shape) in raw.
  cbn [translate PCUICToTemplate.trans map] in raw. injection raw as ei ep ez es. subst info pred nilb br.
  cbn in nz, ns, base. rw length_map in nz. rw length_map in ns.
  exists Δ, T, ci, p, z, s, (var 2), F.cons_body.
  repeat split; try assumption; try easy.
  - apply computational; [apply recover; unfold translate in base; rw base; constructor|exact lz].
  - apply computational; [apply recover; exact (recognized_cons _ _ _ ok)|exact ls].
  - constructor.
Qed.



End ScopedFoldInversion.
