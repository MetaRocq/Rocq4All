(* Distributed under the terms of the MIT license. *)
(** Cyclic PCUIC traversals over the emitted Tree/List family.
    The original walk combines a recursive result with the fold IH.
    [recognized_semantics] derives the simulation for all recognized
    annotated blocks from the full guard decision. *)
From Stdlib Require Import ssreflect Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICFixObligation PCUICGuardSpecification PCUICSigmaCalculus PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets ModelInterp ModelFix
  ModelNestedListFix ModelGuardedCalls ModelNestedMutualListTests NestedFiniteTarget NestedGenericHeadCapturesTests
   NestedMutualSyntaxTests.
Import MetaRocq.SetModel.Legacy.NestedGenericHeadCapturesTests.NestedFiniteTargetTests MetaRocq.SetModel.Legacy.NestedGenericHeadCapturesTests.NestedPolynomialOpeningTests.

From MetaRocq.SetModel Require Export ModelListCallback.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateConversionFoundations
  TemplateGuardSpecification TemplateRecursiveWellformed.
From MetaRocq.SafeChecker.GuardChecker Require Import
  TemplateNestedStructuralGuard TemplateDirectListGuard TemplateStructuralGuard
  PCUICFixShape PCUICGuardCorrectProofs TemplateListGuardSoundness
  TemplateDirectListGuardSoundness TemplateThunkSoundness.

From MetaRocq.TemplatePCUIC Require TemplateSyntaxEquality.
Module WalkGuard.
Import ListWalk.
(** This callback needs the head mark supplied by the fold. *)
Lemma case_only_fails ds out zero recursor :
  staged_completed_lookup ds nm_target =
    PCUICToTemplate.trans_global_decl nm_target (InductiveDecl (finite_target nm_target nft_list_families)) ->
  DirectList.cases_only 1 ds (map template_erased_definition (walk out zero recursor)) = false.
Proof.
  intro target.
  lazy -[known_inductive branch_slots list_fold_head].
  unfold branch_slots, known_inductive. cbn [inductive_mind]. rw target. reflexivity.
Qed.

(** Compute the marks directly from both emitted declarations and the
    staged transparent eliminator, without assuming the Boolean check. *)
Theorem accepted_from_declarations ds out zero recursor :
  staged_completed_lookup ds nm_target =
    PCUICToTemplate.trans_global_decl nm_target (InductiveDecl (finite_target nm_target nft_list_families)) ->
  staged_completed_lookup ds npo_name =
    PCUICToTemplate.trans_global_decl npo_name (InductiveDecl npo_block) ->
  staged_completed_lookup ds recursor =
    PCUICToTemplate.trans_global_decl recursor (ConstantDecl fold_decl) ->
  let erased := map template_erased_definition (walk out zero recursor) in
  DirectList.guard 1 ds erased = true /\
    list_guard_route 1 ds false erased = Eliminator.
Proof.
  intros target src lookup erased.
  have checked : DirectList.guard 1 ds erased = true :=
    CallbackGuard.guard_generated ds target src recursor lookup out zero ordinary.
  have direct : template_structural_fix_guard ds erased = false :=
    CallbackGuard.recursive_direct_fails ds out zero recursor ordinary target eq_refl eq_refl.
  split; [exact checked|]. unfold list_guard_route. rw checked direct.
  unfold erased. rw (case_only_fails _ out zero recursor target). reflexivity.
Qed.

Lemma completed_lookup {Σ : global_env} raw name decl :
  PCUICToTemplate.trans_global_decls Σ.(declarations) = Some raw ->
  lookup_global Σ.(declarations) name = Some decl ->
  staged_completed_lookup (stage_completed raw) name =
    PCUICToTemplate.trans_global_decl name decl.
Proof.
  intros tr found. unfold staged_completed_lookup.
  rw staged_lookup_completed (template_lookup_translated _ _ name tr) found.
  destruct (PCUICToTemplate.trans_global_decl name decl); reflexivity.
Qed.

Theorem program_recursive_view_guard {cf : checker_flags} (Σ : global_env) raw out zero recursor p :
  wf Σ ->
  declared_minductive Σ nm_target (finite_target nm_target nft_list_families) ->
  declared_minductive Σ npo_name npo_block ->
  declared_constant Σ recursor fold_decl ->
  PCUICToTemplate.trans_global_decls Σ.(declarations) = Some raw ->
  @template_recursive_view_guard list_template_guard_view Σ.(universes) Monomorphic_ctx Σ.(retroknowledge)
    (stage_completed raw) false (PCUICToTemplate.trans_local (walk_ctx out))
    (map template_erased_definition (block out zero recursor (canonical p))) = true.
Proof.
  intros wf target source recursor_decl tr.
  have m := @completed_lookup Σ raw _ _ tr (declared_minductive_to_gen (wfΣ := wf) target).
  have l := @completed_lookup Σ raw _ _ tr (declared_minductive_to_gen (wfΣ := wf) source).
  have r := @completed_lookup Σ raw _ _ tr (declared_constant_to_gen (wfΣ := wf) recursor_decl).
  have checked := CallbackGuard.guard_generated (stage_completed raw) m l recursor r out zero p.
  unfold template_recursive_view_guard. apply andb_true_iff. split.
  - change (match list_guard_route 1 (stage_completed raw) false
       (map template_erased_definition (block out zero recursor (canonical p))) with
       | Rejected => false | _ => true end = true).
    unfold list_guard_route. rw checked.
    destruct (template_structural_fix_guard _ _); [reflexivity|].
    destruct (DirectList.cases_only _ _ _); reflexivity.
  - lazy -[staged_completed_lookup emit]. rw m. reflexivity.
Qed.

Theorem walk_recursive_view_guard {cf : checker_flags} (Σ : global_env) raw out zero recursor :
  wf Σ ->
  declared_minductive Σ nm_target (finite_target nm_target nft_list_families) ->
  declared_minductive Σ npo_name npo_block ->
  declared_constant Σ recursor fold_decl ->
  PCUICToTemplate.trans_global_decls Σ.(declarations) = Some raw ->
  @template_recursive_view_guard list_template_guard_view Σ.(universes) Monomorphic_ctx Σ.(retroknowledge)
    (stage_completed raw) false (PCUICToTemplate.trans_local (walk_ctx out))
    (map template_erased_definition (walk out zero recursor)) = true.
Proof. exact (program_recursive_view_guard Σ raw out zero recursor ordinary). Qed.
(** Source terms enter the installed checker through their checked view. *)
Theorem program_recursive_guard {cf : checker_flags} (Σ : global_env) raw out zero recursor p original :
  wf Σ ->
  declared_minductive Σ nm_target (finite_target nm_target nft_list_families) ->
  declared_minductive Σ npo_name npo_block ->
  declared_constant Σ recursor fold_decl ->
  PCUICToTemplate.trans_global_decls Σ.(declarations) = Some raw ->
  template_guard_view (Σ, Monomorphic_ctx) (stage_completed raw) original =
    map template_erased_definition (block out zero recursor (canonical p)) ->
  @template_recursive_guard list_template_guard Σ.(universes) Monomorphic_ctx Σ.(retroknowledge)
    (stage_completed raw) false (PCUICToTemplate.trans_local (walk_ctx out)) original = true.
Proof.
  intros wf target source declared translated viewed.
  change (@template_recursive_view_guard list_template_guard_view Σ.(universes) Monomorphic_ctx Σ.(retroknowledge)
    (stage_completed raw) false (PCUICToTemplate.trans_local (walk_ctx out))
    (template_guard_view (Σ, Monomorphic_ctx) (stage_completed raw) original) = true).
  rw viewed. exact (program_recursive_view_guard Σ raw out zero recursor p wf target source declared translated).
Qed.

Theorem walk_recursive_guard {cf : checker_flags} (Σ : global_env) raw out zero recursor original :
  wf Σ ->
  declared_minductive Σ nm_target (finite_target nm_target nft_list_families) ->
  declared_minductive Σ npo_name npo_block ->
  declared_constant Σ recursor fold_decl ->
  PCUICToTemplate.trans_global_decls Σ.(declarations) = Some raw ->
  template_guard_view (Σ, Monomorphic_ctx) (stage_completed raw) original =
    map template_erased_definition (walk out zero recursor) ->
  @template_recursive_guard list_template_guard Σ.(universes) Monomorphic_ctx Σ.(retroknowledge)
    (stage_completed raw) false (PCUICToTemplate.trans_local (walk_ctx out)) original = true.
Proof. exact (program_recursive_guard Σ raw out zero recursor ordinary original). Qed.

(** Codes live in Set and retain the whole branching structure. A
    nested recursive call can pick any head visited by the fold. *)
Local Unset Elimination Schemes.
Inductive shape : Set := Node (children : list shape).
Local Set Elimination Schemes.
Local Definition element := Ast.tInd (mkInd nm_target 0) [].
Definition forest (xs : list Ast.term) := ListGuard.spine npo_ind [] element xs.
Fixpoint render (s : shape) : Ast.term :=
  match s with Node xs =>
    Ast.tApp (Ast.tConstruct (mkInd nm_target 0) 0 []) [forest (map render xs)]
  end.

Lemma rendered_visit xs child : In child xs ->
  exists tail, ListGuard.visits npo_ind (forest (map render xs)) (render child) tail.
Proof.
  induction xs as [|a xs ih]; [contradiction|].
  intros [e|inside].
  - subst a. eexists. apply ListGuard.first.
  - destruct (ih inside) as [tail h]. exists tail. apply ListGuard.later, h.
Qed.

Lemma program_call out zero recursor p xs child :
  recursive p = true ->
  In child xs ->
  DirectListSoundness.block_call ThunkSoundness.force
    (map template_erased_definition (block out zero recursor (canonical p)))
    (render child) (render (Node xs)).
Proof.
  intros reads inside. destruct (rendered_visit xs child inside) as [tail visit].
  exists (template_erased_definition (member out zero recursor (canonical p))), [].
  split; [now left|]. split; [reflexivity|].
  apply DirectListSoundness.under.
  eapply DirectListSoundness.branch_call with (i := 0) (u := [])
    (args := [forest (map render xs)]) (fields := [forest (map render xs)]).
  - reflexivity.
  - apply DirectListSoundness.reference. reflexivity.
  - reflexivity.
  - apply incl_refl.
  - eapply DirectListSoundness.step with (ih := Ast.tRel 0).
    + apply DirectListSoundness.reference. reflexivity.
    + exact visit.
    + apply DirectListSoundness.under, DirectListSoundness.under, DirectListSoundness.under.
      exact (CallbackGuard.read_path out zero p (render child) tail (Ast.tRel 0)
        (forest (map render xs)) (render (Node xs)) reads).
Qed.

(** Find a syntactic call of the enclosing unary function on the list
    head. The head is #2 and the recursive function is #5 under the
    three callback binders, field and major. *)
Fixpoint head_request t :=
  match t with
  | Ast.tApp (Ast.tRel n) args =>
    (Nat.eqb n 5 && match args with Ast.tRel 2 :: _ => true | _ => false end)
    || existsb head_request args
  | _ => false
  end.

Lemma head_request_sound h tail ih fields major t :
  head_request t = true ->
  DirectListSoundness.invokes ThunkSoundness.force [0] h
    [ih;tail;h;fields;major] [] t.
Proof.
  induction t using TemplateSyntaxEquality.term_forall_list_rect; cbn [head_request]; try discriminate.
  destruct t; try discriminate. intro req. apply orb_true_iff in req as [direct|arg].
  - apply andb_true_iff in direct as [index first]. apply Nat.eqb_eq in index. subst n.
    destruct l as [|x l]; [discriminate|]. destruct x; try discriminate.
    destruct n as [|[|[|n]]]; try discriminate.
    eapply DirectListSoundness.here with (i := 0) (x := Ast.tRel 2).
    + constructor.
    + reflexivity.
    + reflexivity.
    + apply DirectListSoundness.reference. reflexivity.
  - apply existsb_exists in arg as [x [inside read]].
    destruct (All_In _ _ _ inside X) as [inv].
    exact (DirectListSoundness.argument _ _ _ _ _ _ _ inside (inv read)).
Qed.

Definition tree_request (d : TemplateBasicAst.def Ast.term) :=
  Nat.eqb d.(TemplateBasicAst.rarg) 0 &&
  match d.(TemplateBasicAst.dbody) with
  | Ast.tLambda _ _ (Ast.tCase ci _ (Ast.tRel 0) [br]) =>
    (ci.(ci_ind) == mkInd nm_target 0) && Nat.eqb #|br.(Ast.bcontext)| 1 &&
    match br.(Ast.bbody) with
    | Ast.tApp (Ast.tConst _ _) [_;_;_;Ast.tLambda _ _ (Ast.tLambda _ _ (Ast.tLambda _ _ body));Ast.tRel 0] =>
       head_request body
    | _ => false
    end
  | _ => false
  end.

Lemma tree_request_sound d :
  tree_request d = true ->
  forall xs u, In u xs ->
    DirectListSoundness.block_call ThunkSoundness.force [d] (render u) (render (Node xs)).
Proof.
  intros req xs u inside. destruct (rendered_visit xs u inside) as [tail visit].
  unfold tree_request in req. apply andb_true_iff in req as [idx req]. apply Nat.eqb_eq in idx.
  exists d, []. split; [now left|]. split; [now rw idx|]. cbn [map List.rev app]. rw idx.
  destruct (TemplateBasicAst.dbody d); try discriminate.
  apply DirectListSoundness.under. destruct t2; try discriminate.
  destruct t2; try discriminate. destruct n; try discriminate.
  destruct branches as [|br [|br' l]]; try discriminate.
  apply andb_true_iff in req as [[ind len]%andb_true_iff req].
  apply eqb_eq in ind. apply Nat.eqb_eq in len.
  eapply DirectListSoundness.branch_call with (i := 0) (u := [])
    (args := [forest (map render xs)]) (fields := [forest (map render xs)]).
  - reflexivity.
  - rw ind. apply DirectListSoundness.reference. reflexivity.
  - now rw len.
  - apply incl_refl.
  - destruct (Ast.bbody br); try discriminate.
    destruct t; try discriminate.
    repeat match type of req with
    | match ?x with _ => _ end = true => destruct x; try discriminate
    end.
    eapply DirectListSoundness.step with (ih := Ast.tRel 0).
    + apply DirectListSoundness.reference. reflexivity.
    + exact visit.
    + apply DirectListSoundness.under, DirectListSoundness.under, DirectListSoundness.under.
      now apply head_request_sound.
Qed.

Example request_positive out zero f :
  tree_request (template_erased_definition (walk_member out zero f)) = true.
Proof. reflexivity. Qed.

Example request_tail_rejected out zero f :
  tree_request (template_erased_definition (member out zero f (Read 1))) = false.
Proof. reflexivity. Qed.

End WalkGuard.

Module ModelNestedListFixTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Module Ls := ModelNestedMutualListTests.ModelNestedMutualListTests Z C.
Include ModelGuardedCalls.ModelGuardedCalls Z.
Import L ListWalk.
Set Default Goal Selector "!".

Section WalkProof.
Context {cf : checker_flags} (Σ : global_env) (modeled : Ls.env_model Σ)
  (declared : declared_minductive Σ nm_target (finite_target nm_target nft_list_families))
  (v : valuation) (valid : satisfies v (global_ext_constraints (Σ,Monomorphic_ctx)))
  (wellformed : wf Σ) (source : declared_minductive Σ npo_name npo_block).
Let env := Ls.genv_of Σ.(declarations).
Let g := mk_genv env.(Ls.g_const) env.(Ls.g_ind) env.(Ls.g_ctor) env.(Ls.g_branch).
Let A := Ls.completed_list_tree Σ v.
Let lists := Ls.completed_original_list Σ v A.
Let node := Ls.realized_list_node Σ v.

Lemma payload_spine X (P : ZFSet -> SProp) xs : (forall x, x ∈ X -> P x) -> Ls.realized_lists X xs ->
  exS (list ZFSet) (fun l => xs ≡ spine l ∧ all_in P l).
Proof.
  intros incl h. apply (h (fun xs => exS (list ZFSet)
    (fun l => xs ≡ spine l ∧ all_in P l))).
  intros y [empty|[a [ha [tail [[l [code rest]] pair]]]]].
  - exists []. exact (mkAndS empty ttS).
  - exists (a :: l). split.
    + exact (trans pair (fequal (cons_value a) code)).
    + exact (mkAndS (incl _ ha) rest).
Qed.

Lemma tree_induction : list_induction A node.
Proof.
  intros P step. apply (Ls.realized_list_nested_induction Σ modeled declared v valid wellformed source P).
  intros xs member payloads. destruct (payload_spine _
    (fun x => x ∈ A ∧ P x) xs (fun x hx => ltac:(apply ZFincomp in hx; exact hx)) payloads) as [l [code hl]].
  destruct (sym code). apply step; [exact hl|].
  exact (Ls.realized_list_node_member Σ modeled declared v valid wellformed source _ member).
Qed.

Lemma spine_member l : all_in (fun a => a ∈ A) l -> spine l ∈ lists.
Proof.
  intro members.
  apply (transpS (fun X => spine l ∈ X)
    (Ls.completed_list_equivalence Σ modeled declared v valid wellformed source)).
  apply (sndS (Ls.completed_list_copy_fixed_point Σ modeled declared v valid _)).
  induction l as [|a l ih]; [apply Ls.realized_lists_nil|].
  exact (Ls.realized_lists_cons _ _ _ (fstS members) (ih (sndS members))).
Qed.

Context (out zero recursor : kername) (γ : nat -> ZFSet).
Context (p : program).
Let defs := block out zero recursor (canonical p).
Let inner := fun _ : nat => inner_body out zero recursor (canonical p).
Let B := g.(g_const) out [] v.
Let z := g.(g_const) zero [] v.
Let add x y := app (app (γ 0) x) y.
Let domain := fnodes g v γ defs (fun _ => 1).
Let result := fconcl g v γ defs (fun _ => 1).
Let at_tree (x : ZFSet) : fnode := (0,⟨x;∅⟩).
Let xs_of (t : fnode) := pfst (psnd (pfst t.2)).
Lemma project_node xs : xs_of (at_tree (node xs)) ≡ xs.
Proof.
  refine (trans (fequal (fun x => pfst (psnd x)) (pfst_pair _ _)) _).
  refine (trans (fequal (fun x => pfst (psnd x))
    (Ls.realized_list_node_code Σ modeled declared v xs)) _).
  exact (trans (fequal pfst (psnd_pair _ _)) (pfst_pair _ _)).
Qed.

Lemma inside x : x ∈ A -> domain (at_tree x).
Proof.
  intro hx. apply fnodes_intro; [constructor|].
  apply (pair_in_dsetn _ _ 0 nm_name Sort.type0 Sort.type0 tree (tConst out []));
    [reflexivity|exact hx|exact empty_in_oneS].
Qed.
Lemma outside t : domain t -> exS ZFSet (fun x => x ∈ A ∧ t ≡ at_tree x).
Proof.
  destruct t as [k e]. intro ht.
  destruct (fnodes_inv _ _ _ _ _ _ ht) as [hk [he]].
  change (k < 1) in hk. replace k with 0 in * by lia.
  apply (in_dsetn_prod _ _ 0 nm_name Sort.type0 Sort.type0 tree (tConst out []) γ e eq_refl) in he.
  destruct he as [x [hx [tail [empty code]]]]. exists x. split; [exact hx|].
  apply in_oneS in empty. destruct (sym empty). exact (fequal (fun e => (0,e)) code).
Qed.

Fixpoint compute (q : program) x y :=
  match q with
  | Read _ => x
  | Accum => y
  | Seed => z
  | Join u w => add (compute u x y) (compute w x y)
  end.
Let combine x y := compute p x y.
Let cb f := lam A (fun a => lam lists (fun _ => lam B (fun y => combine (app f a) y))).
Let fold_graph := app (app (app (g.(g_const) recursor [] v) A) B) z.
Let elim f := app fold_graph (cb f).
Let total f := forall x, x ∈ A -> app f x ∈ B.
Let n := lvl v (Sort.sort_of_product Sort.type0 Sort.type0).
Let arr X Y := InformativeProducts.setPi X (fun _ => Y).
Let callbacks := arr A (arr lists (arr B B)).
Definition fold_spec (graph : ZFSet) : SProp :=
  (forall c, c ∈ callbacks -> app (app graph c) nil_value ≡ z) ∧
  (forall c, c ∈ callbacks -> forall a xs, a ∈ A -> xs ∈ lists ->
      app (app graph c) (cons_value a xs) ≡
      app (app (app c a) xs) (app (app graph c) xs)).

Context (out_decl zero_decl : constant_body)
  (out_found : declared_constant Σ out out_decl)
  (out_mono : out_decl.(cst_universes) = Monomorphic_ctx)
  (out_type : out_decl.(cst_type) = tSort Sort.type0)
  (zero_found : declared_constant Σ zero zero_decl)
  (zero_mono : zero_decl.(cst_universes) = Monomorphic_ctx)
  (zero_type : zero_decl.(cst_type) = tConst out [])
  (context_ok : Ls.sat_ctx env v γ (walk_ctx out))
  (registered : declared_constant Σ recursor fold_decl).

Lemma small : B ∈ 𝕍 n.
Proof.
  destruct (Ls.em_type Σ modeled Monomorphic_ctx out out_decl [] v γ
    out_found ltac:(rw out_mono; reflexivity) valid) as [typed].
  rw out_type in typed. exact typed.
Qed.

Lemma zero_ok : z ∈ B.
Proof.
  destruct (Ls.em_type Σ modeled Monomorphic_ctx zero zero_decl [] v γ
    zero_found ltac:(rw zero_mono; reflexivity) valid) as [typed].
  rw zero_type in typed. exact typed.
Qed.

Lemma add_ok x y : x ∈ B -> y ∈ B -> add x y ∈ B.
Proof.
  intros hx hy.
  exact (InformativeProducts.app_in_pi B (fun _ => B) _ y
    (InformativeProducts.app_in_pi B (fun _ => arr B B) (γ 0) x (fstS (sndS context_ok)) hx) hy).
Qed.

Lemma combine_ok x y : x ∈ B -> y ∈ B -> combine x y ∈ B.
Proof.
  intros hx hy. unfold combine. induction p; cbn [compute]; auto using add_ok, zero_ok.
Qed.

Let recval := g.(g_const) recursor [] v.
Let U := interp_sort v Sort.type0.
Lemma tree_small : A ∈ U.
Proof.
  exact (Ls.finite_completed_family_small Σ wellformed modeled nm_target nft_list_families
    declared 0 _ eq_refl v valid).
Qed.

Lemma fold_unfold : recval ≡ interp g v (ctx_env 1 [recval] γ) fold_def.(dbody).
Proof.
  destruct (Ls.em_type Σ modeled Monomorphic_ctx recursor fold_decl [] v γ
    registered eq_refl valid) as [typed].
  destruct (Ls.em_body Σ modeled recursor fold_decl (tFix [fold_def] 0) [] v γ
    registered eq_refl) as [unfolded].
  change (recval ∈ interp g v γ fold_type) in typed.
  change (recval ≡ interp g v γ (tFix [fold_def] 0)) in unfolded.
  refine (trans unfolded (trans _ (fequal (fun h => interp g v (ctx_env 1 [h] γ) fold_def.(dbody))
    (sym unfolded)))).
  exact (typed_singleton_unfold g v γ fold_def
    U (fun X => interp g v (scons X γ) (family (tRel 0))) A
    (transpS (fun h => h ∈ interp g v γ fold_type) unfolded typed) tree_small).
Qed.

Lemma cons_fields a xs :
  g.(g_branch) npo_ind 1 [] v [A] [] (cons_value a xs) ≡ [xs; a].
Proof.
  destruct (Ls.em_branch Σ modeled npo_ind 1 npo_block npo_body [] v [A] []
    (cons_value a xs) (conj source eq_refl)) as [branch].
  refine (trans branch _).
  change ([dnth 1 (psnd (cons_value a xs)); dnth 0 (psnd (cons_value a xs))] ≡ [xs; a]).
  refine (trans (fequal (fun p => [dnth 1 p;dnth 0 p]) (psnd_pair _ _)) _).
  refine (trans (fequal (fun y => [y;dnth 0 (enc [a;xs])])
    (dnth_enc 1 [a;xs] ltac:(constructor))) _).
  exact (fequal (fun x => [xs;x]) (dnth_enc 0 [a;xs] ltac:(repeat constructor))).
Qed.

Let branches c fields :=
  let a := nth 1 fields ∅ in
  let xs := nth 0 fields ∅ in
  [z; app (app (app c a) xs) (app (app fold_graph c) xs)].
Let select c xs := case_sel xs (branches c (g.(g_branch) npo_ind 1 [] v [A] [] xs)).

Lemma fold_beta c xs : c ∈ callbacks -> xs ∈ lists ->
  app (app fold_graph c) xs ≡ select c xs.
Proof.
  intros hc hx.
  refine (trans (fequal (fun f => app (app (app (app (app f A) B) z) c) xs) fold_unfold) _).
  refine (trans (fequal (fun f => app (app (app (app f B) z) c) xs) (app_lam _ _ _ tree_small)) _).
  refine (trans (fequal (fun f => app (app (app f z) c) xs) (app_lam _ _ _ small)) _).
  refine (trans (fequal (fun f => app (app f c) xs) (app_lam _ _ _ zero_ok)) _).
  refine (trans (fequal (fun f => app f xs) (app_lam _ _ _ hc)) _).
  exact (app_lam _ _ _ hx).
Qed.

Theorem declared_fold_spec : fold_spec fold_graph.
Proof.
  split.
  - intros c hc. refine (trans (fold_beta c _ hc (spine_member [] ttS)) _).
    exact (case_sel_ctor 0 _ (branches c _) ltac:(repeat constructor)).
  - intros c hc a xs ha hx.
    assert (member : cons_value a xs ∈ lists).
    { apply (Ls.original_list_closed Σ modeled source v valid A tree_small).
      right. exists a. split; [exact ha|]. exists xs. now split. }
    refine (trans (fold_beta c _ hc member) _).
    refine (trans (fequal (fun fs => case_sel (cons_value a xs) (branches c fs)) (cons_fields a xs)) _).
    exact (case_sel_ctor 1 _ (branches c [xs;a]) ltac:(constructor)).
Qed.
Let empty_eq := fstS declared_fold_spec.
Let cons_eq := sndS declared_fold_spec.

Lemma lists_small : lists ∈ 𝕍 n.
Proof.
  refine (transpS (fun X => X ∈ 𝕍 n)
    (Ls.completed_list_equivalence Σ modeled declared v valid wellformed source) _).
  exact (Ls.finite_completed_family_small Σ wellformed modeled nm_target nft_list_families
    declared 1 _ eq_refl v valid).
Qed.

(** The equations above are just the eliminator's specification. No
    equation is assumed for an ill-typed recursive callback. *)
Let eval f x := interp g v (scons x (ctx_env 1 [f] γ)) (inner 0).
Let curried r := lam A (fun a => r (at_tree a)).
Import WalkGuard.
Let erased := map template_erased_definition defs.

(** Replacing reads by the head hypothesis makes the callback a term
    over just the two answers and the outer context. This equality is
    independent of their typing and of any total recursive function. *)
Lemma interpret_minor q x y :
  interp g v (ctx_env 2 [y;x] γ) (minor_term out zero q) ≡ compute q x y.
Proof.
  induction q as [i| | |u iu w iw]; try reflexivity.
  exact (fequal2 add iu iw).
Qed.

Lemma combine_of_obligation (T : context -> term -> term -> Type) :
  sat_ctx g v γ (walk_ctx out) ->
  on_obligation (Prop_local_conj T (PtyX (Σ,Monomorphic_ctx) g))
    (walk_ctx out) (minor out zero p) ->
  forall x y, x ∈ B -> y ∈ B -> combine x y ∈ B.
Proof.
  intros sat ob x y hx hy.
  have h := obligation_instance (Σ,Monomorphic_ctx) g (walk_ctx out) T
    (minor out zero p) ob v γ valid sat [y;x] eq_refl
    (mkAndS (mkAndS ttS hx) hy).
  exact (transpS (fun z => z ∈ B) (interpret_minor p x y) h).
Qed.

Section WithMinor.
Context (minor_ok : forall x y, x ∈ B -> y ∈ B -> combine x y ∈ B).

Lemma callback_member f : total f -> cb f ∈ callbacks.
Proof.
  intro typed.
  apply InformativeProducts.lam_in_pi. intros a ha.
  apply InformativeProducts.lam_in_pi. intros xs _.
  apply InformativeProducts.lam_in_pi. intros y hy.
  exact (minor_ok _ _ (typed _ ha) hy).
Qed.

Lemma elim_step f (typed : total f) l :
  all_in (fun a => a ∈ A) l ->
  app (elim f) (spine l) ∈ B ∧
  forall a, a ∈ A -> app (elim f) (cons_value a (spine l)) ≡
     combine (app f a) (app (elim f) (spine l)).
Proof.
  intro hl.
  assert (reduce : forall xs, xs ∈ lists -> app (elim f) xs ∈ B ->
      forall a, a ∈ A -> app (elim f) (cons_value a xs) ≡ combine (app f a) (app (elim f) xs)).
  { intros xs member tail a ha. refine (trans (cons_eq _ (callback_member _ typed) a xs ha member) _).
    refine (trans (fequal (fun h => app (app h xs) (app (elim f) xs))
      (app_lam _ _ _ ha)) _).
    refine (trans (fequal (fun h => app h (app (elim f) xs)) (app_lam _ _ _ member)) _).
    exact (app_lam _ _ _ tail). }
  assert (mem : app (elim f) (spine l) ∈ B).
  { induction l as [|a l ih].
    - exact (transpS (fun x => x ∈ B) (sym (empty_eq _ (callback_member _ typed))) zero_ok).
    - destruct hl as [ha rest]. have tail := ih rest.
      exact (transpS (fun x => x ∈ B) (sym (reduce _ (spine_member l rest) tail _ ha))
               (minor_ok _ _ (typed a ha) tail)). }
  exact (mkAndS mem (reduce _ (spine_member _ hl) mem)).
Qed.

(** Evaluate the callback at arbitrary bindings. Only the recursive
    function, the current head, the accumulator and the captured
    combining function can contribute to the result. *)
Let branch_env f x fields := ctx_env 1 fields (scons x (ctx_env 1 [f] γ)).
Lemma interpret_program q f x fields a tail y :
  interp g v (scons y (scons tail (scons a (branch_env f x fields))))
    (emit out zero (canonical q)) ≡ compute q (app f a) y.
Proof.
  induction q as [i| | |u iu w iw]; try reflexivity.
  exact (fequal2 add iu iw).
Qed.

Lemma interpret_callback f x fields :
  interp g v (branch_env f x fields) (make_callback out zero (canonical p)) ≡ cb f.
Proof.
  unfold cb.
  apply lam_ext; [reflexivity|]. intros a _.
  apply lam_ext; [reflexivity|]. intros tail _.
  apply lam_ext; [reflexivity|]. intros y _.
  exact (interpret_program p f x fields a tail y).
Qed.

Lemma eval_node f xs : eval f (node xs) ≡ app (elim f) xs.
Proof.
  pose (fields := g.(g_branch) (mkInd nm_target 0) 0 [] v [] [] (node xs)).
  change (case_sel (node xs) [app (app fold_graph
    (interp g v (branch_env f (node xs) fields) (make_callback out zero (canonical p))))
    (nth 0 fields ∅)] ≡ app (elim f) xs).
  refine (trans (fequal (fun c => case_sel (node xs)
    [app (app fold_graph c) (nth 0 fields ∅)]) (interpret_callback f (node xs) fields)) _).
  refine (trans (fequal (fun y => case_sel y _) (Ls.realized_list_node_code Σ modeled declared v xs)) _).
  refine (trans (case_sel_ctor 0 _ [_] ltac:(constructor)) _).
  exact (fequal (fun l => app (elim f) (nth 0 l ∅))
    (Ls.realized_list_node_beta Σ modeled declared v xs)).
Qed.

Lemma body_ok l : #|l| = #|defs| ->
   (forall k, k < #|defs| -> nth k l ∅ ∈ interp g v γ (fdty defs k)) ->
   forall k, k < #|defs| -> interp g v (ctx_env #|defs| (List.rev l) γ) (fdbody defs k)
     ∈ interp g v γ (fdty defs k).
Proof.
  destruct l as [|f [|u l]]; try discriminate. intros _ typed k hk.
  change (k < 1) in hk. replace k with 0 by lia.
  have tf : total f := fun a ha =>
    InformativeProducts.app_in_pi A (fun _ => B) f a (typed 0 ltac:(constructor)) ha.
  apply (InformativeProducts.lam_in_pi A (fun _ => B) (eval f)).
  refine (tree_induction (fun x => eval f x ∈ B) _).
  intros l payloads _.
  assert (members : all_in (fun a => a ∈ A) l).
  { induction l as [|a l ih]; [exact ttS|].
    exact (mkAndS (fstS (fstS payloads)) (ih (sndS payloads))). }
  exact (transpS (fun y => y ∈ B) (sym (eval_node f (spine l))) (fstS (elim_step f tf l members))).
Qed.

Lemma actual_step r x :
  fstep g v γ defs (fun _ => 1) inner (at_tree x) r ≡ eval (curried r) x.
Proof. exact (fequal (eval (curried r)) (pfst_pair x ∅)). Qed.

(** Each completed tree admits a finite shape. We quantify over all
    such witnesses and never choose a global encoding of model values. *)
Fixpoint decode s :=
  match s with Node xs => node (spine (map decode xs)) end.
Let represents t s := t ≡ at_tree (decode s).

Lemma decode_member s : decode s ∈ A.
Proof.
  revert s. fix ih 1. intros [xs].
  apply (Ls.realized_list_node_member Σ modeled declared v valid wellformed source).
  apply spine_member.
  revert xs. fix children 1. intros [|x xs].
  - exact ttS.
  - exact (mkAndS (ih x) (children xs)).
Qed.

Lemma decode_covers x : x ∈ A -> exS shape (fun s => x ≡ decode s).
Proof.
  refine (tree_induction (fun a => exS shape (fun s => a ≡ decode s)) _ x).
  intros l payloads _.
  assert (codes : exS (list shape) (fun xs => l ≡ map decode xs)).
  { induction l as [|a l ih]; [exists []; reflexivity|].
    destruct payloads as [[_ [s code]] tail]. destruct (ih tail) as [xs rest].
    exists (s::xs). exact (fequal2 (@cons ZFSet) code rest). }
  destruct codes as [xs eqs]. exists (Node xs).
  exact (fequal (fun ys => node (spine ys)) eqs).
Qed.

Lemma shapes_cover t : domain t -> exS shape (represents t).
Proof.
  intro dt. destruct (outside _ dt) as [x [hx eq]].
  destruct (decode_covers x hx) as [s code].
  exists s. exact (trans eq (fequal at_tree code)).
Qed.

Let step_fn := fun _ _ x y : ZFSet => combine x y.
Let read_children := list_step at_tree xs_of z step_fn (fun _ y => y).

Lemma no_read q : recursive q = false ->
  forall x x' y, compute q x y ≡ compute q x' y.
Proof.
  induction q as [idx| | |u iu w iw]; try discriminate; try reflexivity.
  intro h. apply orb_false_iff in h as [hu hw]. intros x x' y.
  exact (fequal2 add (iu hu _ _ _) (iw hw _ _ _)).
Qed.

Lemma independent_run l : recursive p = false ->
  let y := run at_tree z step_fn (fun _ => z) l in
  y ∈ B ∧ forall r, y ≡ run at_tree z step_fn r l.
Proof.
  intro h. induction l as [|a l ih].
  - split; [exact zero_ok|intro; reflexivity].
  - destruct ih as [typed eq]. split; [exact (minor_ok _ _ zero_ok typed)|].
    intro r. refine (trans (fequal (combine z) (eq r)) _).
    exact (no_read p h z (r (at_tree a)) _).
Qed.

Theorem walk_trace t s : domain t -> represents t s ->
  trace render domain result represents erased s (result t)
    (read_children t) (fstep g v γ defs (fun _ => 1) inner t).
Proof.
  intros _ e. unfold represents in e. destruct (sym e). clear e. destruct s as [xs].
  pose (l := map decode xs).
  assert (members : all_in (fun a => a ∈ A) l).
  { unfold l. induction xs as [|j rest ih]; [exact ttS|exact (mkAndS (decode_member j) ih)]. }
  pose (partial := fun r => run at_tree z step_fn r l).
  refine (trace_eq render domain result represents erased (Node xs) B partial partial _ _ _ _ _).
  - destruct (recursive p) eqn:reads.
    + refine (trace_run render domain result represents erased (Node xs) decode at_tree
        z step_fn (fun _ => B) zero_ok _ xs _
        (fun child => program_call out zero recursor p xs child reads)).
      * intros j js x y hx hy. exact (minor_ok _ _ hx hy).
      * intros j _. split; [exact (inside _ (decode_member j))|reflexivity].
    + destruct (independent_run l reads) as [typed eq].
      refine (trace_eq _ _ _ _ _ _ _ _ _ _ _ (returns _ _ _ _ _ _ _ _ typed) eq _).
      intros r _. exact (eq r).
  - intro r. apply sym. unfold read_children, list_step.
    refine (trans (fequal (fun ys => fold at_tree z step_fn r ys) (project_node (spine l))) _).
    exact (fold_spine at_tree z step_fn r l).
  - intros r typed.
    assert (tf : total (curried r)).
    { intros a ha. exact (transpS (fun y => y ∈ B) (sym (app_lam _ _ _ ha))
        (typed _ (inside _ ha))). }
    refine (trans (sym (fold_spine at_tree z step_fn r l)) _).
    refine (trans _ (sym (trans (actual_step r (node (spine l))) (eval_node (curried r) (spine l))))).
    refine (run_agrees at_tree z step_fn A r (app (elim (curried r)))
      (empty_eq _ (callback_member _ tf)) _ l members).
    intros a rest ha tail. refine (trans (sndS (elim_step _ tf rest tail) a ha) _).
    exact (fequal (fun y => combine y _) (app_lam _ _ _ ha)).
Qed.

Theorem guarded_walk_headok ds :
  DirectList.guard 1 ds erased = true -> headok g v γ (tFix defs 0).
Proof.
  intro checked.
  refine (fix_sol_guarded_calls render g v γ defs (fun _ => 1) inner represents
    read_children 1 ds checked _ _ _ body_ok shapes_cover walk_trace).
  - intros k hk. change (k < 1) in hk. replace k with 0 by lia. reflexivity.
  - intros k hk. change (k < 1) in hk. replace k with 0 by lia. reflexivity.
  - intros k hk. change (k < 1) in hk. replace k with 0 by lia.
    exact (mkAndS ttS (fun _ _ => mkAndS small ttS)).
Qed.

End WithMinor.

(** The original direct proof via list induction also works without
    translating the rest of the global environment. *)
Theorem walk_headok : headok g v γ (tFix defs 0).
Proof.
  change (exS (list ZFSet) (uniqueS (fix_sol 1 (fix_tys g v γ defs) (fix_bods g v γ defs)))).
  pose (step := fun _ _ x y : ZFSet => combine x y).
  pose (finish := fun _ y : ZFSet => y).
  refine (fix_sol_nested g v γ defs (fun _ => 1) (body_ok combine_ok) inner
    (list_step at_tree xs_of z step finish) _ _ _ _ _).
  - intros k hk. change (k < 1) in hk. replace k with 0 by lia. reflexivity.
  - intros k hk. change (k < 1) in hk. replace k with 0 by lia. reflexivity.
  - intros k hk. change (k < 1) in hk. replace k with 0 by lia.
    exact (mkAndS ttS (fun _ _ => mkAndS small ttS)).
  - refine (list_cover domain result A node at_tree xs_of tree_induction inside outside project_node
      (fun _ => B) z step finish zero_ok _ _).
    + intros a l x y _ _ hx hy. exact (combine_ok _ _ hx hy).
    + intros l y _ _ hy. exact hy.
  - intros r typed.
    assert (tf : total (curried r)).
    { intros a ha. exact (transpS (fun y => y ∈ B) (sym (app_lam _ _ _ ha))
        (typed _ (inside _ ha))). }
    refine (list_agrees domain A node at_tree xs_of tree_induction outside project_node
      z step finish _ r (app (elim (curried r))) (empty_eq _ (callback_member combine_ok _ tf)) _ _).
    + intros a l ha members.
      refine (trans (sndS (elim_step combine_ok _ tf l members) a ha) _).
      exact (fequal (fun x => combine x _) (app_lam _ _ _ ha)).
    + intros l _ _. exact (trans (actual_step _ _) (eval_node _ _)).
Qed.

Let value := interp g v γ (tFix defs 0).

(** Membership at the declared function type and the unfolding
    equation refer to the ordinary interpretation of [tFix]. *)
Lemma semantics_of_solution : headok g v γ (tFix defs 0) ->
  value ∈ interp g v γ (arrow tree (tConst out [])) ∧
  value ≡ lam A (eval value).
Proof.
  intros [l sol].
  have e : value ≡ nth 0 l ∅ := fix_val_eq _ _ _ 0 _ sol ltac:(constructor).
  destruct (fstS sol) as [len components].
  destruct (components 0 ltac:(constructor)) as [typed eq].
  split; [exact (transpS (fun f => f ∈ interp g v γ (arrow tree (tConst out []))) (sym e) typed)|].
  destruct l as [|f [|u l]].
  - exact (match (transpS (fun k => match k with O => TrueS | S _ => FalseS end) len ttS) with end).
  - exact (trans e (trans eq (fequal (fun h => lam A (eval h)) (sym e)))).
  - exact (match (transpS (fun k => match k with S (S _) => TrueS | _ => FalseS end) len ttS) with end).
Qed.

(** The input is an annotated PCUIC block. No semantic trace,
    representation or choice of a partial evaluator is a premise. *)
Lemma recognized_with_minor raw input :
  (forall x y, x ∈ B -> y ∈ B -> combine x y ∈ B) ->
  PCUICToTemplate.trans_global_decls Σ.(declarations) = Some raw ->
  recognize out zero recursor input = Some p ->
  @template_recursive_view_guard list_template_guard_view Σ.(universes) Monomorphic_ctx Σ.(retroknowledge)
    (stage_completed raw) false (PCUICToTemplate.trans_local (walk_ctx out))
    (map template_erased_definition input) = true ->
  let f := interp g v γ (tFix input 0) in
  headok g v γ (tFix input 0) ∧
  f ∈ interp g v γ (arrow tree (tConst out [])) ∧
  f ≡ interp g v (ctx_env 1 [f] γ) (fdbody input 0).
Proof.
  intros minor_ok tr parsed run.
  have target := @completed_lookup Σ raw _ _ tr
    (declared_minductive_to_gen (wfΣ := wellformed) declared).
  have src := @completed_lookup Σ raw _ _ tr
    (declared_minductive_to_gen (wfΣ := wellformed) source).
  have rec := @completed_lookup Σ raw _ _ tr
    (declared_constant_to_gen (wfΣ := wellformed) registered).
  have rebuilt := recognized _ _ _ _ _ parsed.
  assert (checked : DirectList.guard 1 (stage_completed raw)
        (map template_erased_definition input) = true).
  { destruct (recursive p) eqn:reads.
    - have local := CallbackGuard.recognized_local _ _ _ _ _ parsed.
      have failed := CallbackGuard.recursive_direct_fails _ out zero recursor p target local reads.
      rw -rebuilt in failed. exact (extension_checked_view _ _ _ _ _ _ run failed).
    - rw rebuilt (CallbackGuard.no_read_canonical _ reads).
      exact (CallbackGuard.guard_generated _ target src recursor rec out zero p). }
  have same := CallbackGuard.checked_block _ _ _ _ _ _ target parsed checked.
  clear rebuilt.
  subst input.
  have ok := guarded_walk_headok minor_ok (stage_completed raw) checked.
  exact (mkAndS ok (semantics_of_solution ok)).
Qed.

Theorem recognized_semantics raw input :
  PCUICToTemplate.trans_global_decls Σ.(declarations) = Some raw ->
  recognize out zero recursor input = Some p ->
  @template_recursive_view_guard list_template_guard_view Σ.(universes) Monomorphic_ctx Σ.(retroknowledge)
    (stage_completed raw) false (PCUICToTemplate.trans_local (walk_ctx out))
    (map template_erased_definition input) = true ->
  let f := interp g v γ (tFix input 0) in
  headok g v γ (tFix input 0) ∧
  f ∈ interp g v γ (arrow tree (tConst out [])) ∧
  f ≡ interp g v (ctx_env 1 [f] γ) (fdbody input 0).
Proof. exact (recognized_with_minor raw input combine_ok). Qed.

Theorem walk_semantics :
  value ∈ interp g v γ (arrow tree (tConst out [])) ∧
  value ≡ lam A (eval value).
Proof. exact (semantics_of_solution walk_headok). Qed.

Lemma walk_node xs : xs ∈ lists -> app value (node xs) ≡ app (elim value) xs.
Proof.
  intro member.
  have hx := Ls.realized_list_node_member Σ modeled declared v valid wellformed source xs member.
  exact (trans (fequal (fun f => app f (node xs)) (sndS walk_semantics))
    (trans (app_lam _ _ _ hx) (eval_node value xs))).
Qed.

Lemma walk_total : total value.
Proof.
  intros a ha. exact (InformativeProducts.app_in_pi A (fun _ => B) _ _ (fstS walk_semantics) ha).
Qed.

Theorem walk_nil : app value (node nil_value) ≡ z.
Proof. exact (trans (walk_node _ (spine_member [] ttS)) (empty_eq _ (callback_member combine_ok _ walk_total))). Qed.

Theorem walk_cons a xs : a ∈ A -> xs ∈ lists ->
  app value (node (cons_value a xs)) ≡ combine (app value a) (app value (node xs)).
Proof.
  intros ha hxs.
  have realized := Ls.original_list_least Σ modeled source v A xs hxs.
  destruct (payload_spine A (fun x => x ∈ A) xs (fun _ hx => hx) realized) as [l [code hl]].
  destruct (sym code).
  refine (trans (walk_node _ (spine_member (a::l) (mkAndS ha hl))) _).
  refine (trans (sndS (elim_step combine_ok _ walk_total l hl) a ha) _).
  exact (fequal (combine (app value a)) (sym (walk_node _ (spine_member _ hl)))).
Qed.
End WalkProof.
(** Local guard for the computational grammar. The captured function
    fixes the surrounding context for this restricted proof. *)
Definition callback_checker out zero recursor : GuardChecker :=
  {| guard := fun kind Σ Γ defs =>
       match kind with
       | Fix =>
         Γ = walk_ctx out /\
         exists raw obs,
           PCUICToTemplate.trans_global_decls Σ.1.(declarations) = Some raw /\
           callback_obligations out zero recursor defs = Some obs /\
           @template_recursive_view_guard list_template_guard_view Σ.1.(universes) Σ.2 Σ.1.(retroknowledge)
             (stage_completed raw) false (PCUICToTemplate.trans_local Γ)
             (map template_erased_definition defs) = true
       | CoFix => False
       end;
     guard_obligations := fun _ defs =>
       match callback_obligations out zero recursor defs with Some obs => obs | None => [] end |}.

(** The conclusion requested by [hfix], for the recognized branch.
    Both ordinary semantic premises can be proved directly for this
    grammar. The only typing induction hypotheses used here come from
    the obligations. In particular there is no hypothesis that the old
    structural guard succeeded or that any recursive solution exists. *)
Section CallbackSolution.
Context {cf : checker_flags} (Σ : global_env) (modeled : Ls.env_model Σ)
  (declared : declared_minductive Σ nm_target (finite_target nm_target nft_list_families))
  (wellformed : wf Σ) (source : declared_minductive Σ npo_name npo_block)
  (out zero recursor : kername)
  (out_decl zero_decl : constant_body)
  (out_found : declared_constant Σ out out_decl)
  (out_mono : out_decl.(cst_universes) = Monomorphic_ctx)
  (out_type : out_decl.(cst_type) = tSort Sort.type0)
  (zero_found : declared_constant Σ zero zero_decl)
  (zero_mono : zero_decl.(cst_universes) = Monomorphic_ctx)
  (zero_type : zero_decl.(cst_type) = tConst out [])
  (registered : declared_constant Σ recursor fold_decl).
Let env := Ls.genv_of Σ.(declarations).
Let g := mk_genv env.(Ls.g_const) env.(Ls.g_ind) env.(Ls.g_ctor) env.(Ls.g_branch).
Let Σe := (Σ,Monomorphic_ctx).
Let Γ := walk_ctx out.

Theorem callback_hfix (T : context -> term -> term -> Type) raw input obs :
  PCUICToTemplate.trans_global_decls Σ.(declarations) = Some raw ->
  callback_obligations out zero recursor input = Some obs ->
  @template_recursive_view_guard list_template_guard_view Σ.(universes) Monomorphic_ctx Σ.(retroknowledge)
    (stage_completed raw) false (PCUICToTemplate.trans_local Γ)
    (map template_erased_definition input) = true ->
  All (on_obligation (Prop_local_conj T (PtyX Σe g)) Γ) obs ->
  Box (forall v γ, satisfies v (global_ext_constraints Σe) -> sat_ctx g v γ Γ ->
    exS (list ZFSet) (uniqueS (fix_sol #|input| (fix_tys g v γ input) (fix_bods g v γ input)))).
Proof.
  unfold callback_obligations. intros tr generated checked typed.
  destruct (recognize _ _ _ _) as [p|] eqn:parsed; [|discriminate].
  injection generated as <-.
  constructor. intros v γ hv hγ.
  have ob := All_nth_error _ _ _ 0 (minor out zero p) typed eq_refl.
  have closed := combine_of_obligation Σ v hv out zero γ p T hγ ob.
  exact (fstS (recognized_with_minor Σ modeled declared v hv wellformed source
    out zero recursor γ p out_decl zero_decl out_found out_mono out_type
    zero_found zero_mono zero_type registered raw input closed tr parsed checked)).
Qed.

Let gc := callback_checker out zero recursor.

Theorem callback_checker_hfix Δ defs :
  @fix_prems cf gc Σe g Δ defs ->
  Box (forall v γ, satisfies v (global_ext_constraints Σe) -> sat_ctx g v γ Δ ->
    exS (list ZFSet) (uniqueS (fix_sol #|defs| (fix_tys g v γ defs) (fix_bods g v γ defs)))).
Proof.
  intros (_ & [eq [raw [obs [tr [gen check]]]]] & _ & _ & _ & minors). subst Δ.
  cbn [gc callback_checker guard_obligations] in minors. rw gen in minors.
  exact (callback_hfix (@typing cf gc Σe) raw defs obs tr gen check minors).
Qed.

(** Here the declarations alone supply the additional typing judgments. *)
Theorem callback_type_Fix Δ defs n d :
  let P := @typing cf gc Σe in
  All_local_env_c P Δ ->
  @fix_guard gc Σe Δ defs ->
  nth_error defs n = Some d ->
  All_def_type_c P Δ defs ->
  All_def_body_c P (fix_context defs) Δ defs ->
  wf_fixpoint_typing Σe defs ->
  P Δ (tFix defs n) d.(dtype).
Proof.
  intros P ctx check nth types bodies wf.
  refine (@type_Fix cf gc Σe Δ defs n d ctx check nth types bodies wf _).
  destruct check as [eq witness]. subst Δ.
  assert (gen : callback_obligations out zero recursor defs =
      Some (@guard_obligations gc Σe defs)).
  { destruct witness as [raw [obs [_ [gen _]]]].
    cbn [gc callback_checker guard_obligations]. now rw gen. }
  exact (@callback_obligations_typed cf gc Σe out zero out_decl zero_decl out_found out_mono
    out_type zero_found zero_mono zero_type recursor defs _ gen).
Qed.
End CallbackSolution.
(** Proof-valued traversals may have an arbitrary dependent codomain.
    The obligation types use the actual constructors of the two declared
    inductives. The parameters [base] and [step] are proof terms. *)
Definition tree_node := tConstruct (mkInd nm_target 0) 0 [] [tRel 0].
Definition tree_nil := tConstruct npo_ind 0 [] [tree].
Definition tree_cons := tConstruct npo_ind 1 [] [tree;tRel 1;tRel 0].
Definition tree_minors R base step sr :=
  dependent_minors tree trees R (node_motive R tree_node) tree_nil tree_cons
    base step Sort.type0 Sort.type0 sr sr.

(** Inside a case branch the base can mention the field and the major.
    Instantiate these with nil and node nil. At a step substitute cons
    and node cons, preserving ambient variables. The recursive binder
    is excluded by [noccur_between] except for explicit calls to the head. *)
Definition wrap_list xs := tConstruct (mkInd nm_target 0) 0 [] [xs].
Definition base_env i :=
  match i with
  | 0 => tree_nil
  | 1 => wrap_list tree_nil
  | 2 => tree
  | S (S (S k)) => tRel k
  end.
Definition step_env i :=
  let fields := lift0 2 tree_cons in
  match i with
  | 0 => tRel 0
  | 1 => tRel 2
  | 2 => tRel 3
  | 3 => fields
  | 4 => wrap_list fields
  | 5 => tree
  | S (S (S (S (S (S k))))) => tRel (4 + k)
  end.

Fixpoint step_minor t :=
  match t with
  | tApp _ _ _ _ _ (tRel 5) (tRel 2) => Some (tRel 1)
  | tApp na sa sb A B f x =>
    if noccur_between 5 1 A && noccur_between 6 1 B then
      match step_minor f, step_minor x with
      | Some f', Some x' =>
        Some (tApp na sa sb (inst step_env A) (inst (up 1 step_env) B) f' x')
      | _,_ => None
      end
    else None
  | _ => if noccur_between 5 1 t then Some (inst step_env t) else None
  end.

Definition tree_payload (body : term) :=
  match body with
  | tLambda _ _ _ _ _ (tCase _ _ _ [br]) =>
    match br.(bbody) with
    | tApp _ _ _ _ _ (tApp _ _ _ _ _ (tApp _ _ _ _ _ _ base)
        (tLambda _ _ _ _ _ (tLambda _ _ _ _ _ (tLambda _ _ _ _ _ callback)))) _ =>
      if noccur_between 2 1 base then
        option_map (fun step => (inst base_env base, step)) (step_minor callback)
      else None
    | _ => None
    end
  | _ => None
  end.

Definition tree_obligations (defs : mfixpoint) :=
  match defs with
  | [d] =>
    match d.(dtype), tree_payload d.(dbody) with
    | tProd _ sa sr A R, Some (base, step) =>
      if (sa == Sort.type0) && (A == tree) && Sort.is_propositional sr &&
         WalkGuard.tree_request (template_erased_definition d)
      then Some (tree_minors R base step sr) else None
    | _,_ => None
    end
  | _ => None
  end.

Example extract_read out zero :
  step_minor (emit out zero (Read 2)) = Some (tRel 1).
Proof. reflexivity. Qed.

Example extract_tail_fails out zero :
  step_minor (emit out zero (Read 1)) = None.
Proof. reflexivity. Qed.

Example extract_join out zero recursor :
  tree_payload (walk_member out zero recursor).(dbody) =
    Some (tConst zero [], ap (tConst out []) (tConst out [])
      (ap (tConst out []) (arrow (tConst out []) (tConst out [])) (tRel 4) (tRel 1)) (tRel 0)).
Proof. reflexivity. Qed.

(** These are the open judgments that an elaborator can check directly.
    In the cons case the context adds head, tail, head proof and tail
    proof, in that order. *)
Definition open_minor {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ ob :=
  let Δ := Γ ,,, ob.(ob_ctx) in
  (wf_local Σ Δ × (Σ ⨾ Δ ⊢ ob.(ob_term) : ob.(ob_type)) ×
    (Σ ⨾ Δ ⊢ ob.(ob_type) : tSort ob.(ob_sort)))%type.

Lemma tree_obligations_typed {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ defs obs :
  tree_obligations defs = Some obs ->
  All (open_minor Σ Γ) obs -> All (on_obligation (typing Σ) Γ) obs.
Proof.
  intros generated.
  assert (ass : All (fun ob => All (fun d : context_decl => d.(decl_body) = None)
      ob.(ob_ctx)) obs).
  { destruct defs as [|d [|d' rest]]; try discriminate.
    unfold tree_obligations in generated. destruct (dtype d); try discriminate.
    destruct (tree_payload (dbody d)) as [[base step]|]; [|discriminate].
    destruct (_ && _); [|discriminate]. injection generated as <-.
    repeat constructor. }
  clear generated. intro local. induction local as [|[Δ t A s] obs [hw [ht hA]] tail ih]; [constructor|].
  inversion ass; subst. constructor.
  - apply (close_minor Σ Γ Δ); assumption.
  - now apply ih.
Qed.

(** Exercise generation independently of typing. The fixture varies
    the declared result family of a callback body to test substitution. *)
Definition proof_input out zero recursor R p : mfixpoint :=
  [{| dname := mkBindAnn nAnon Irrelevant;
      dtype := tProd nm_name Sort.type0 Sort.sProp tree R;
      dbody := (member out zero recursor p).(dbody);
      rarg := 0; dsort := Sort.sProp |}].

Example generate_proof_minors out zero recursor R :
  tree_obligations (proof_input out zero recursor R (Read 2)) =
    Some (tree_minors R (tConst zero []) (tRel 1) Sort.sProp).
Proof. reflexivity. Qed.

Example reject_mixed_reads out zero recursor R :
  tree_obligations (proof_input out zero recursor R (Join (Read 2) (Read 1))) = None.
Proof. reflexivity. Qed.

Example reject_computational out zero recursor :
  tree_obligations (walk out zero recursor) = None.
Proof. reflexivity. Qed.

(** A local [GuardChecker] for the proof-valued extension branch.
    It is deliberately not installed as an instance. The construction
    tests the fixpoint rule and its model premise independently of the
    stability laws needed by the complete conversion development. *)
Definition tree_decision (Σ : global_env_ext) (Γ : context) (defs : mfixpoint) :=
  match PCUICToTemplate.trans_global_decls Σ.1.(declarations), tree_obligations defs with
  | Some raw, Some _ =>
    let ds := stage_completed raw in
    let erased := map template_erased_definition defs in
    negb (template_structural_fix_guard ds erased) &&
    @template_recursive_view_guard list_template_guard_view Σ.1.(universes) Σ.2 Σ.1.(retroknowledge)
      ds false (PCUICToTemplate.trans_local Γ) erased
  | _, _ => false
  end.

Definition tree_checker : GuardChecker :=
  {| guard := fun kind Σ Γ defs =>
       match kind with
       | Fix => tree_decision Σ Γ defs = true
       | CoFix => False
       end;
     guard_obligations := fun _ defs =>
       match tree_obligations defs with Some obs => obs | None => [] end |}.

Lemma tree_checker_spec Σ Γ defs :
  @fix_guard tree_checker Σ Γ defs ->
  tree_obligations defs = Some (@guard_obligations tree_checker Σ defs) /\
  exists raw, PCUICToTemplate.trans_global_decls Σ.1.(declarations) = Some raw /\
    template_structural_fix_guard (stage_completed raw) (map template_erased_definition defs) = false /\
    @template_recursive_view_guard list_template_guard_view Σ.1.(universes) Σ.2 Σ.1.(retroknowledge)
      (stage_completed raw) false (PCUICToTemplate.trans_local Γ)
      (map template_erased_definition defs) = true.
Proof.
  intro h. change (tree_decision Σ Γ defs = true) in h.
  unfold tree_decision in h. cbn [tree_checker guard_obligations].
  destruct (PCUICToTemplate.trans_global_decls _) as [raw|] eqn:tr; [|discriminate].
  destruct (tree_obligations defs) as [obs|] eqn:gen; [|discriminate].
  apply andb_true_iff in h as [old ok]. apply negb_true_iff in old.
  split; [reflexivity|]. exists raw. now repeat split.
Qed.

(** The ordinary [type_Fix] rule takes the generated judgments directly. *)
Theorem tree_type_Fix {cf : checker_flags} Σ Γ defs n d :
  let P := @typing cf tree_checker Σ in
  All_local_env_c P Γ ->
  @fix_guard tree_checker Σ Γ defs ->
  nth_error defs n = Some d ->
  All_def_type_c P Γ defs ->
  All_def_body_c P (fix_context defs) Γ defs ->
  wf_fixpoint_typing Σ defs ->
  All (@open_minor cf tree_checker Σ Γ) (@guard_obligations tree_checker Σ defs) ->
  P Γ (tFix defs n) d.(dtype).
Proof.
  intros P ctx check nth types bodies wf local.
  exact (@type_Fix cf tree_checker Σ Γ defs n d ctx check nth types bodies wf
    (@tree_obligations_typed cf tree_checker Σ Γ defs _ (proj1 (tree_checker_spec _ _ _ check)) local)).
Qed.

Section TreeProof.
Import WalkGuard.
Context {cf : checker_flags} (Σ : global_env) (modeled : Ls.env_model Σ)
  (declared : declared_minductive Σ nm_target (finite_target nm_target nft_list_families))
  (wellformed : wf Σ) (source : declared_minductive Σ npo_name npo_block).
Let env := Ls.genv_of Σ.(declarations).
Let g := mk_genv env.(Ls.g_const) env.(Ls.g_ind) env.(Ls.g_ctor) env.(Ls.g_branch).
Let Σe := (Σ,Monomorphic_ctx).

Theorem tree_proof_hfix (T : context -> term -> term -> Type) Γ d na R sr base step ds
    (pr : Sort.is_propositional sr = true)
    (signature : d.(dtype) = tProd na Sort.type0 sr tree R)
    (bodies : All (on_def_body (lift_typing1 (Prop_local_conj T (Pty Σe g)))
      (fix_context [d]) Γ) [d])
    (typed : All (on_obligation (Prop_local_conj T (PtyX Σe g)) Γ)
      (tree_minors R base step sr))
    (checked : DirectList.guard #|Γ| ds [template_erased_definition d] = true)
    (request : tree_request (template_erased_definition d) = true) :
  Box (forall v γ, satisfies v (global_ext_constraints Σe) -> sat_ctx g v γ Γ ->
    exS (list ZFSet) (uniqueS (fix_sol 1 (fix_tys g v γ [d]) (fix_bods g v γ [d])))).
Proof.
  refine (dependent_proof_hfix tree trees R tree_node tree_nil tree_cons base step na
    Sort.type0 Sort.type0 sr pr Σe g Γ T d signature bodies typed render
    (fun s => match s with Node xs => xs end) (fun v _ => decode Σ v) #|Γ| ds checked _ _).
  - intros [xs]. exact (tree_request_sound _ request xs).
  - intros v γ hv _. split; [exact (decode_covers Σ modeled declared v hv wellformed source)|].
    split; [exact (decode_member Σ modeled declared v hv wellformed source)|].
    split.
    + intro xs. apply (spine_member Σ modeled declared v hv wellformed source).
      induction xs as [|s xs ih]; [exact ttS|].
      exact (mkAndS (decode_member Σ modeled declared v hv wellformed source s) ih).
    + split.
      * destruct (Ls.em_ctor Σ modeled npo_ind 0 npo_block npo_body [] v [Ls.completed_list_tree Σ v]
          (conj source eq_refl)) as [nil_code]. exact nil_code.
      * split.
        -- intros s xs.
           destruct (Ls.em_ctor Σ modeled npo_ind 1 npo_block npo_body [] v
             [Ls.completed_list_tree Σ v; decode Σ v s; spine (map (decode Σ v) xs)]
             (conj source eq_refl)) as [cons_code]. exact cons_code.
        -- intros [xs]. reflexivity.
Qed.

(** In the extension-only branch of the full Template decision, the
    ordinary body judgments and the two generated obligation judgments
    suffice. There is no separate trace, representation or path premise. *)
Theorem tree_obligations_hfix (T : context -> term -> term -> Type) Γ defs obs ds
    (bodies : All (on_def_body (lift_typing1 (Prop_local_conj T (Pty Σe g)))
      (fix_context defs) Γ) defs)
    (generated : tree_obligations defs = Some obs)
    (typed : All (on_obligation (Prop_local_conj T (PtyX Σe g)) Γ) obs)
    (checked : @template_recursive_view_guard list_template_guard_view Σ.(universes) Monomorphic_ctx
      Σ.(retroknowledge) ds false (PCUICToTemplate.trans_local Γ)
      (map template_erased_definition defs) = true)
    (extension : template_structural_fix_guard ds (map template_erased_definition defs) = false) :
  Box (forall v γ, satisfies v (global_ext_constraints Σe) -> sat_ctx g v γ Γ ->
    exS (list ZFSet) (uniqueS (fix_sol #|defs| (fix_tys g v γ defs) (fix_bods g v γ defs)))).
Proof.
  have direct := extension_checked_view _ _ _ _ _ _ checked extension.
  rw PCUICToTemplate.trans_local_length in direct.
  destruct defs as [|d [|d' rest]]; try discriminate.
  unfold tree_obligations in generated.
  destruct (dtype d) eqn:ty; try discriminate.
  destruct (tree_payload (dbody d)) as [[base step]|] eqn:payload; [|discriminate].
  destruct (_ && _) eqn:checks; [|discriminate]. injection generated as <-.
  apply andb_true_iff in checks as [conditions request].
  apply andb_true_iff in conditions as [sorts erased].
  apply andb_true_iff in sorts as [small domain].
  apply eqb_eq in small. apply eqb_eq in domain. subst.
  exact (tree_proof_hfix T Γ d _ _ _ base step ds erased ty bodies typed direct request).
Qed.

Theorem tree_checker_hfix Γ defs :
  @fix_prems cf tree_checker Σe g Γ defs ->
  Box (forall v γ, satisfies v (global_ext_constraints Σe) -> sat_ctx g v γ Γ ->
    exS (list ZFSet) (uniqueS (fix_sol #|defs| (fix_tys g v γ defs) (fix_bods g v γ defs)))).
Proof.
  intros (_ & checked & _ & bodies & _ & minors).
  destruct (tree_checker_spec _ _ _ checked) as [gen [raw [_ [old ok]]]].
  exact (tree_obligations_hfix (@typing cf tree_checker Σe) Γ defs _ (stage_completed raw)
    bodies gen minors ok old).
Qed.
End TreeProof.
End ModelNestedListFixTests.
