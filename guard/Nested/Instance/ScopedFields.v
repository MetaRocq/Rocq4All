(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICInduction PCUICReflect
  PCUICTyping PCUICGuard PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape TemplateDirectListGuard
  TemplateDirectListGuardSoundness TemplateThunkSoundness.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets ScopedFold
  ScopedDescent ScopedIteration.

(** Semantic locality for mutual recursion over direct constructor fields.
    The [reads] relation records the forms of the annotated expressions.
    Descent comes from the executable scoped certificate. *)
Module ScopedFields (Import Z : IZFU) (D : ScopedFold.FoldBase Z).
Module I := ScopedIteration.ScopedIteration Z D.
Module T := I.T.
Module Snd := DirectListSoundness.
Import D D.L TemplateConversionContexts.
Set Default Goal Selector "!".

Scheme All for list.

(** Constructor witnesses use de Bruijn field order, as does the
    [branch_call] rule of the scoped certificate. *)
Inductive tree : Set := node (index : nat) (fields : list tree).

Lemma collect (P : nat -> tree -> SProp) n :
  (forall q, q < n -> exS tree (P q)) ->
  exS (list tree) (fun l => #|l| ≡ n ∧
    forall q j, nth_error l q = Some j -> P q j).
Proof.
  induction n as [|n ih] in P |- *; intro h.
  - exists []. split; [reflexivity|intros [|q] j bad; discriminate].
  - destruct (h 0 ltac:(lia)) as [t ht].
    destruct (ih (fun q => P (S q)) (fun q lt => h _ (le_n_S _ _ lt))) as [l [len all]].
    exists (t::l). split; [exact (fequal S len)|].
    intros [|q] j e; [now injection e as <-|exact (all q j e)].
Qed.

Section Trees.
Context (g : genv) (v : valuation) (kn : kername) (id : one_inductive_body).
Let i := mkInd kn 0.
Let U := g.(g_ind) i [] v [].
Fixpoint render (j : tree) : Ast.term :=
  match j with node k l => Ast.tApp (Ast.tConstruct i k []) (map render l) end.

(** Nonrecursive fields can carry arbitrary payloads. We need a
    representation only for fields used as trees. *)
Definition direct c q :=
  match nth_error c.(cstr_args) q with
  | Some d => (d.(decl_body) == None) && (d.(decl_type) == tInd i [] [])
  | None => false
  end.

(** Convert field indices to levels in the extended branch context. *)
Definition payloads h c :=
  let n := #|c.(cstr_args)| in
  map (fun q => n + h - S q) (filter (fun q => negb (direct c q)) (seq 0 n)).

Lemma outside_payloads h c q :
  q < #|c.(cstr_args)| -> ~ In (#|c.(cstr_args)| + h - S q) (payloads h c) ->
  direct c q = true.
Proof.
  intros lt allowed. destruct (direct c q) eqn:e; [reflexivity|].
  exfalso. apply allowed. apply in_map_iff. exists q. split; [reflexivity|]. apply filter_In. split.
  - apply in_seq. lia.
  - now rw e.
Qed.

Inductive shows : ZFSet -> tree -> SProp :=
| shows_node x k c bs l :
    x ∈ U -> nth_error id.(ind_ctors) k = Some c ->
    x ≡ ⟨ tag k ; enc bs ⟩ ->
    #|l| = #|c.(cstr_args)| ->
    (forall q j, nth_error l q = Some j -> direct c q = true ->
       shows (nth q (g.(g_branch) i k [] v [] [] x) ∅) j) ->
    shows x (node k l).

Lemma shown x j : shows x j -> x ∈ U.
Proof. now intros []. Qed.

Section Representation.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (env : guard_environment (cf:=cf) Σ g)
  (md : mutual_inductive_body)
  (decl : declared_minductive Σ.1 kn md)
  (finite : check_recursivity_kind (lookup_env Σ.1) kn Finite)
  (single : md.(ind_bodies) = [id])
  (zero : md.(ind_npars) = 0)
  (mono : #|abstract_instance md.(ind_universes)| = 0)
  (computes : Sort.is_propositional id.(ind_sort) = false)
  (sat : satisfies v (global_ext_constraints Σ)).
Let w := subst_instance_valuation [] v.

Theorem representation x : x ∈ U -> exS tree (shows x).
Proof.
  intro hx.
  refine (ge_rec Σ g env kn md [] v (fun _ _ y => y ∈ U -> exS tree (shows y))
    decl finite sat (eq_sym mono) _ 0 [] x hx hx).
  intros a b k c pv iv bs hb hc np _ fit ih mem.
  rw single in hb. destruct a as [|[|a]]; try discriminate. injection hb as <-.
  rw zero in np. destruct pv; [|discriminate].
  unfold ctor_fits in fit. rw hc in fit. destruct fit as [size [tel _]].
  pose (E := tenv g w (ctel c) (penv g w md []) bs).
  assert (child : forall q, q < #|c.(cstr_args)| ->
       exS tree (fun t => direct c q = true -> shows (E q) t)).
  { intros q lt. destruct (direct c q) eqn:dir; [|exists (node 0 []); discriminate].
    unfold direct in dir. destruct (nth_error c.(cstr_args) q) as [d|] eqn:hd;
      [|apply nth_error_None in hd; lia].
    apply andb_true_iff in dir as [none ty]. apply eqb_eq in none, ty.
    assert (inside : E q ∈ U).
    { have arg := hd. rw (nth_error_rev _ _ lt) in arg.
      have h := tsat_nth _ _ _ _ _ _ _ tel arg none.
      unfold ctel in h. rw List.length_rev ty in h.
      replace (#|cstr_args c| - S (#|cstr_args c| - S q)) with q in h by lia.
      exact (transpS (fun Y => E q ∈ Y)
        (sym (interp_subst_instance g v [] (tInd i [] []) junk (ge_ok _ _ env))) h). }
    specialize (ih q d [] i [] [] sProp hd none ltac:(now rw ty) eq_refl).
    rw ty in ih. destruct (ih ∅ empty_in_oneS inside inside) as [t ht].
    exists t. exact (fun _ => ht). }
  destruct (collect (fun q t => direct c q = true -> shows (E q) t) _ child) as [l [len children]].
  exists (node k l). eapply eqS_nat_elim; [exact len|]. intro hl.
  refine (shows_node _ _ c bs _ mem hc _ hl _).
  - unfold ctor_val. now rw computes.
  - intros q j e dir.
    have hi : nth_error md.(ind_bodies) 0 = Some id by now rw single.
    have br := ge_branch Σ g env i k md id [] v [] [] (ctor_val id k bs) (conj decl hi) c hc.
    refine (transpS (fun z => shows z j) (sym _) (children _ _ e dir)).
    refine (trans (fequal (fun l => nth q l ∅) br) _).
    unfold branch_sem. rw hc (branch_fields_rel _ _ _ _ computes) -(eqS_nat _ _ size)
      (nth_map_seq _ #|c.(cstr_args)| q ∅ ltac:(rw -hl; exact (nth_error_Some_length e))).
    exact (fequal (fun l => tenv g w (ctel c) (penv g w md []) l q) (dec_ctor_val _ _ _ computes)).
Qed.
End Representation.

(** [reads] describes data flow, without checking which recursive
    arguments decrease. In particular a call on the root has this shape.
    Only the original certificate will exclude that call.

    [ordinary] lists the levels of additional parameters and payloads,
    counted from the outermost local binder. A new binder shifts indices
    but leaves the levels of existing binders unchanged. *)
Inductive reads_at (n : nat) : list nat -> nat -> term -> Prop :=
| independent ordinary h t :
    (forall q, h <= q -> q < h+n -> noccur_plain_idx q 1 t) -> reads_at n ordinary h t
| call ordinary h na sa sb A B f x :
    h <= f -> f < h+n -> x < h -> ~ In (h - S x) ordinary ->
    reads_at n ordinary h (tApp na sa sb A B (tRel f) (tRel x))
| construct ordinary h ind k u args :
    (forall a, In a args -> reads_at n ordinary h a) -> reads_at n ordinary h (tConstruct ind k u args)
| method ordinary h na sa sb A B f a :
    (f < h \/ h+n <= f) -> reads_at n ordinary h a ->
    reads_at n ordinary h (tApp na sa sb A B (tRel f) a)
| continue ordinary h na sa sb A B f a slot args :
    PCUICToTemplate.trans f = Ast.tApp (Ast.tRel slot) args ->
    reads_at n ordinary h f -> reads_at n ordinary h a -> reads_at n ordinary h (tApp na sa sb A B f a)
| constant ordinary h na sa sb A B name u a :
    reads_at n ordinary h a -> reads_at n ordinary h (tApp na sa sb A B (tConst name u) a)
| apply_local ordinary h na a b A B nm sa sb C body x :
    x < h -> ~ In (h - S x) ordinary -> reads_at n ordinary (S h) body ->
    reads_at n ordinary h (tApp na a b A B (tLambda nm sa sb (tInd i [] []) C body) (tRel x))
| abstraction ordinary h na sa sb A B t :
    (forall q, h <= q -> q < h+n -> noccur_plain_idx q 1 A) ->
    reads_at n (h :: ordinary) (S h) t ->
    reads_at n ordinary h (tLambda na sa sb A B t)
| lift_type ordinary h a b t : reads_at n ordinary h t -> reads_at n ordinary h (tUp a b t)
| select ordinary h ci p x brs :
    ci.(ci_ind) = i -> p.(puinst) = [] -> p.(pparams) = [] -> p.(pindices) = [] ->
    x < h -> ~ In (h - S x) ordinary ->
    (forall k c, nth_error id.(ind_ctors) k = Some c ->
       exists b, nth_error brs k = Some b /\ #|b.(bcontext)| = #|c.(cstr_args)|) ->
    (forall k c b, nth_error id.(ind_ctors) k = Some c -> nth_error brs k = Some b ->
       reads_at n (payloads h c ++ ordinary) (#|b.(bcontext)| + h) b.(bbody)) ->
    reads_at n ordinary h (tCase ci p (tRel x) brs).

Definition reads n := reads_at n [].

Lemma selected (ρ : nat -> ZFSet) ci (p : predicate term) brs x k bs b :
    ci.(ci_ind) = i -> p.(puinst) = [] -> p.(pparams) = [] -> p.(pindices) = [] ->
    Sort.is_propositional p.(psort) = false ->
    ρ x ≡ ⟨ tag k ; enc bs ⟩ -> nth_error brs k = Some b ->
    interp g v ρ (tCase ci p (tRel x) brs) ≡
      interp g v (ctx_env #|b.(bcontext)| (g.(g_branch) i k [] v [] [] (ρ x)) ρ) b.(bbody).
Proof.
  intros ii uu pp ix sort e nth. cbn [interp]. rw sort ii uu pp ix.
  set (f := fun k b => interp g v
    (ctx_env #|b.(bcontext)| (g.(g_branch) i k [] v [] [] (ρ x)) ρ) b.(bbody)).
  change (case_sel (ρ x) (mapi f brs) ≡ f k b).
  refine (trans (fequal (fun z => case_sel z (mapi f brs)) e) _).
  refine (trans (case_sel_ctor _ _ _ _) _).
  - rw mapi_length. exact (nth_error_Some_length nth).
  - have h := nth_error_mapi f k brs. rw nth in h.
    rw (nth_error_nth _ _ _ h). reflexivity.
Qed.

Section Block.
Context (γ : nat -> ZFSet) (mf : mfixpoint).
Let n := #|mf|.
Let ar := fun _ : nat => 1.
Let nodes := fnodes g v γ mf ar.
Let defs := I.raw mf.
Let slots := List.rev (map (@TemplateBasicAst.rarg Ast.term) defs).
Let recval r := List.rev (fvals g v γ mf ar r).
Let at_node f x : fnode := (n - S f, tup [x]).
Let rep (t : fnode) j := shows (pfst (snd t)) j.

Definition shape (d : def sort term) :=
  d.(rarg) = 0 /\
  (exists na sa sb B, d.(dtype) = tProd na sa sb (tInd i [] []) B /\
    Sort.is_propositional sb = false) /\
  exists na sa sb B t, d.(BasicAst.dbody) = tLambda na sa sb (tInd i [] []) B t /\
    reads n 1 t.
Context (checked : forall d, In d mf -> shape d).

Lemma domain f (lt : f < n) :
  exists na sa sb B, fdty mf f = tProd na sa sb (tInd i [] []) B /\
     Sort.is_propositional sb = false.
Proof.
  unfold fdty. destruct (nth_error mf f) eqn:e.
  - destruct (checked d (nth_error_In _ _ e)) as [_ [ty _]]. exact ty.
  - apply nth_error_None in e. unfold n in lt. lia.
Qed.

Lemma recursive_value r f x : f < n -> x ∈ U ->
    nodes (at_node f x) ∧ app (nth f (recval r) ∅) x ≡ r (at_node f x).
Proof.
  intros lt hx. destruct (domain (n-S f) ltac:(lia)) as (na & sa & sb & B & e & rel).
  split.
  - apply fnodes_intro; [change (n-S f < n); lia|]. unfold ar. rw e.
    exact (pair_in_dsetn g v 0 na sa sb (tInd i [] []) B γ x ∅ rel hx empty_in_oneS).
  - unfold recval. have len := length_fvals g v γ mf ar r.
    rw (rev_nth (fvals g v γ mf ar r) ∅ ltac:(rw len; exact lt)) len.
    rw (nth_fvals g v γ mf ar r (n-S f) ltac:(change (n-S f < n); lia)) e.
    unfold ar. cbn [curn]. rw rel.
    exact (app_lam U (fun y => r (at_node f y)) x hx).
Qed.

(** The local list has a slot for each binder. Only tree slots require
    finite witnesses. The other slots use an arbitrary placeholder, so we
    can use the same indices for semantic and operational lookup. The
    mutual functions occupy the next interval in reverse order. *)
Definition frame (ordinary : list nat) (l : list tree) r s (ρ σ : nat -> ZFSet) :=
   (forall q j, nth_error l q = Some j -> ~ In (#|l| - S q) ordinary -> shows (ρ q) j) ∧
   (forall q, q < #|l| \/ #|l| + n <= q -> ρ q ≡ σ q) ∧
   (forall f, f < n -> ρ (#|l|+f) ≡ nth f (recval r) ∅ ∧ σ (#|l|+f) ≡ nth f (recval s) ∅).

Lemma extend ordinary l r s ρ σ (h : frame ordinary l r s ρ σ) (xs : list tree) a c :
   #|xs| = #|c.(cstr_args)| ->
   (forall q j, nth_error xs q = Some j -> direct c q = true -> shows (nth q a ∅) j) ->
   frame (payloads #|l| c ++ ordinary) (xs ++ l) r s (ctx_env #|xs| a ρ) (ctx_env #|xs| a σ).
Proof.
  destruct h as [inside [same calls]]. intros size fields.
  unfold frame. rw length_app. split.
  - intros q j e allowed. unfold ctx_env. destruct (Nat.ltb_spec q #|xs|).
    + rw nth_error_app1 in e; [lia|]. apply (fields _ _ e).
      apply (outside_payloads #|l|); [lia|]. intro payload. apply allowed. apply in_or_app.
      left. now rw size.
    + rw nth_error_app2 in e; [lia|]. apply (inside _ _ e).
      replace (#|l| - S (q - #|xs|)) with (#|xs| + #|l| - S q) by lia. intro bad. apply allowed. apply in_or_app. now right.
  - split.
    + intros q bound. unfold ctx_env. destruct (Nat.ltb_spec q #|xs|).
      * reflexivity.
      * apply same. lia.
    + intros f lt. rw -Nat.add_assoc. rw !ctx_env_after. exact (calls _ lt).
Qed.

Lemma slot f : f < n -> nth_error slots f = Some 0.
Proof.
  intro lt. unfold slots, defs, I.raw. rw map_map -map_rev nth_error_map.
  destruct (nth_error (List.rev mf) f) eqn:e.
  - have h := nth_error_In _ _ e. apply in_rev in h.
    destruct (checked _ h) as [q _]. cbn. now rw q.
  - apply nth_error_None in e. rw List.length_rev in e. unfold n in lt. lia.
Qed.

(** The same relation on answers is threaded through the syntax.
    A query must carry the actual invocation in the erased program. *)
Definition queries l t (r s : fnode -> ZFSet) :=
   forall c j, nodes c -> rep c j ->
     Snd.invokes ThunkSoundness.force slots (render j) (map render l) []
       (PCUICToTemplate.trans t) -> r c ≡ s c.

Lemma args_eq (l : list term) (f f' : term -> ZFSet) :
    (forall x, In x l -> f x ≡ f' x) -> map f l ≡ map f' l.
Proof.
  induction l as [|x l ih]; intro all; [reflexivity|].
  cbn. exact (fequal2 cons (all x (or_introl eq_refl)) (ih (fun y e => all y (or_intror e)))).
Qed.

(** Erasure flattens an application spine. Extending a variable-headed
    spine preserves every invocation in its prefix, including a direct
    call whose major argument was already supplied. *)
Lemma more_arguments c l f args a :
    Snd.invokes ThunkSoundness.force slots c l [] (Ast.tApp (Ast.tRel f) args) ->
    Snd.invokes ThunkSoundness.force slots c l [] (Ast.tApp (Ast.tRel f) (args ++ [a])).
Proof.
  intro h. inversion h; subst; try discriminate.
  - eapply Snd.here; [eassumption|eassumption| |eassumption].
    rw nth_error_app1; [eapply nth_error_Some_length; eassumption|assumption].
  - eapply Snd.argument; [apply in_or_app; left; eassumption|eassumption].
Qed.

Lemma read_local ordinary h t (shape : reads_at n ordinary h t) : forall l ρ σ r s,
    #|l| = h -> frame ordinary l r s ρ σ -> queries l t r s ->
    interp g v ρ t ≡ interp g v σ t.
Proof.
  induction shape as [m h t free|m h na sa sb A B f x lo hi bound treevar|
    m h ind k u args _ ih|m h na sa sb A B f a no _ ih|
    m h na sa sb A B f a slot args spine _ ihf _ iha|m h na sa sb A B name u a _ ih|
    m h na a b A B nm sa sb C body x bound treevar _ ih|
    m h na sa sb A B t free _ ih|m h a b t _ ih|
    m h ci p x brs ii uu pp ix bound treevar branches _ ih];
    intros l ρ σ r s len fr agree.
  - apply (interp_noccur_idx g v t (fun q => (h <=? q) && (q <? h+n))).
    + intros q. move/andP => [/Nat.leb_le a /Nat.ltb_lt b]. exact (free q a b).
    + intros q e. apply (fstS (sndS fr)). move/andb_false_iff: e =>
        [/Nat.leb_gt a|/Nat.ltb_ge b]; lia.
  - cbn [interp]. destruct (Sort.is_propositional sb); [reflexivity|].
    destruct (nth_error l x) as [j|] eqn:look;
      [|apply nth_error_None in look; lia].
    destruct fr as [inside [same calls]].
    specialize (inside _ _ look ltac:(now rw len)).
    have lt : f-h < n by lia.
    specialize (calls _ lt). replace (#|l| + (f-h)) with f in calls by lia.
    destruct calls as [er es].
    destruct (recursive_value r _ _ lt (shown _ _ inside)) as [valid left].
    destruct (recursive_value s _ _ lt (shown _ _ inside)) as [_ right].
    refine (trans (fequal (fun z => app z (ρ x)) er) (trans left _)).
    refine (trans _ (sym (trans (fequal2 app es (sym (same x ltac:(lia)))) right))).
    apply (agree _ j valid).
    + exact (transpS (fun z => shows z j) (sym (pfst_pair _ _)) inside).
    + cbn [PCUICToTemplate.trans Ast.mkApps].
      refine (Snd.here _ _ _ _ f [Ast.tRel x] 0 (Ast.tRel x) _ _ eq_refl _).
      * now rw length_map len.
      * rw length_map len. exact (slot _ lt).
      * constructor. now rw nth_error_map look.
  - cbn [interp]. apply fequal. apply args_eq.
    intros a ha. apply (ih a ha l ρ σ r s len fr).
    intros c j valid repr ask. apply (agree c j valid repr).
    cbn [PCUICToTemplate.trans]. destruct args as [|a' rest]; [contradiction|].
    refine (Snd.method_argument _ _ _ _ (Ast.tConstruct ind k u)
      (map PCUICToTemplate.trans (a'::rest)) (PCUICToTemplate.trans a) eq_refl _ ask).
    apply in_map. exact ha.
  - cbn [interp]. destruct (Sort.is_propositional sb); [reflexivity|].
    apply fequal2.
    + apply (fstS (sndS fr)). lia.
    + apply (ih l ρ σ r s len fr). intros c j valid repr ask.
      apply (agree c j valid repr). cbn [PCUICToTemplate.trans Ast.mkApps].
      exact (Snd.argument _ _ _ _ f [PCUICToTemplate.trans a] (PCUICToTemplate.trans a) (or_introl eq_refl) ask).
  - cbn [interp]. destruct (Sort.is_propositional sb); [reflexivity|].
    apply fequal2.
    + apply (ihf l ρ σ r s len fr). intros c j valid repr ask.
      apply (agree c j valid repr). cbn [PCUICToTemplate.trans]. rw spine in ask |- *.
      apply more_arguments. exact ask.
    + apply (iha l ρ σ r s len fr). intros c j valid repr ask.
      apply (agree c j valid repr). cbn [PCUICToTemplate.trans]. rw spine.
      cbn [Ast.mkApps]. eapply Snd.argument; [apply in_or_app; right; left; reflexivity|exact ask].
  - cbn [interp]. destruct (Sort.is_propositional sb); [reflexivity|].
    apply fequal. apply (ih l ρ σ r s len fr). intros c j valid repr ask.
    apply (agree c j valid repr). cbn [PCUICToTemplate.trans Ast.mkApps].
    eapply Snd.method_argument; [reflexivity|left; reflexivity|exact ask].
  - cbn [interp]. destruct (Sort.is_propositional b); [reflexivity|].
    have same := fstS (sndS fr) x ltac:(lia).
    destruct (Sort.is_propositional sb); [exact (fequal (app ∅) same)|].
    destruct (nth_error l x) as [j|] eqn:look;
      [|apply nth_error_None in look; lia].
    have inside := fstS fr _ _ look ltac:(now rw len).
    have hx := shown _ _ inside.
    refine (trans (app_lam U (fun y => interp g v (scons y ρ) body) _ hx) _).
    refine (trans _ (sym (app_lam U (fun y => interp g v (scons y σ) body) _
      (transpS (fun z => z ∈ U) same hx)))).
    apply (ih (j::l) _ _ r s (f_equal S len)).
    + split.
      * intros [|q] z e allowed; [now injection e as <-|exact (fstS fr _ _ e allowed)].
      * split.
        -- intros [|q] out; [exact same|]. apply (fstS (sndS fr)). cbn in out. lia.
        -- exact (sndS (sndS fr)).
    + intros c z hc hz ask. apply (agree c z hc hz).
      cbn [PCUICToTemplate.trans Ast.mkApps].
      eapply Snd.redex with (vs:=[render j]).
      * constructor; [|constructor]. intros ds _. constructor. now rw nth_error_map look.
      * apply Snd.under. exact ask.
  - cbn [interp]. destruct (Sort.is_propositional sb); [reflexivity|].
    apply lam_ext.
    + apply (interp_noccur_idx g v A (fun q => (h <=? q) && (q <? h+n))).
      * intros q. move/andP => [/Nat.leb_le a /Nat.ltb_lt b]. exact (free q a b).
      * intros q e. apply (fstS (sndS fr)). move/andb_false_iff: e =>
          [/Nat.leb_gt a|/Nat.ltb_ge b]; lia.
    + intros y _. apply (ih (node 0 [] :: l) _ _ r s (f_equal S len)).
      * split.
        -- intros [|q] z e allowed.
           ++ exfalso. apply allowed. left. cbn. lia.
           ++ apply (fstS fr q z e). intro bad. apply allowed. right. exact bad.
        -- split.
           ++ intros [|q] out; [reflexivity|]. apply (fstS (sndS fr)). cbn in out. lia.
           ++ exact (sndS (sndS fr)).
      * intros c z hc hz ask. apply (agree c z hc hz).
        cbn [PCUICToTemplate.trans]. eapply Snd.in_abstraction. exact ask.
  - exact (ih l ρ σ r s len fr agree).
  - destruct (Sort.is_propositional p.(psort)) eqn:sort;
      [cbn [interp]; now rw sort|].
    destruct (nth_error l x) as [j|] eqn:look; [|apply nth_error_None in look; lia].
    pose proof (fstS fr _ _ look ltac:(now rw len)) as repr.
    assert (layer : forall z, shows z j -> forall (P : SProp),
      (forall k c bs xs, j = node k xs -> nth_error id.(ind_ctors) k = Some c ->
       z ≡ ⟨ tag k ; enc bs ⟩ -> #|xs| = #|c.(cstr_args)| ->
       (forall q y, nth_error xs q = Some y -> direct c q = true ->
         shows (nth q (g.(g_branch) i k [] v [] [] z) ∅) y) -> P) -> P).
    { clear. intros z e. destruct e as [z k c bs xs _ hc eq count all].
      intros P cont. exact (cont k c bs xs eq_refl hc eq count all). }
    apply (layer _ repr). intros k c bs xs ej hc tag_eq count all. subst j.
    destruct (branches _ _ hc) as [b [hb size]].
    have ex := fstS (sndS fr) x ltac:(lia).
    refine (trans (selected ρ ci p brs x k bs b ii uu pp ix sort tag_eq hb) _).
    refine (trans _ (sym (selected σ ci p brs x k bs b ii uu pp ix sort
      (trans (sym ex) tag_eq) hb))).
    replace #|b.(bcontext)| with #|xs| by lia.
    refine (trans _ (fequal (fun z => interp g v
      (ctx_env #|xs| (g.(g_branch) i k [] v [] [] z) σ) b.(bbody)) ex)).
    have extended := extend _ _ _ _ _ _ fr xs _ c count all.
    rw len in extended.
    apply (ih k c b hc hb (xs ++ l) _ _ r s ltac:(rw length_app; lia) extended).
    intros child j valid repr' ask. apply (agree _ _ valid repr').
    cbn [PCUICToTemplate.trans]. rw map_app in ask.
    refine (Snd.branch_call _ _ _ _ _ _ _ _ k
      {| Ast.bcontext := map decl_name b.(bcontext);
         Ast.bbody := PCUICToTemplate.trans b.(bbody) |}
      [] (map render xs) (map render xs) _ _ _ _ ask).
    + now rw nth_error_map hb.
    + rw ii. constructor. now rw nth_error_map look.
    + cbn [Ast.bcontext]. rw !length_map. lia.
    + exact (incl_refl _).
Qed.

Lemma node_value t : nodes t -> pfst t.2 ∈ U.
Proof.
  intro ht. destruct (fnodes_inv _ _ _ _ _ _ ht) as [lt [tuple]].
  destruct (domain _ lt) as (na & sa & sb & B & e & rel).
  unfold ar in tuple. rw e in tuple.
  apply (in_dsetn_prod _ _ _ _ _ _ _ _ _ _ rel) in tuple as [x [hx [tail [_ pair]]]].
  exact (transpS (fun z => z ∈ U)
    (sym (trans (fequal pfst pair) (pfst_pair _ _))) hx).
Qed.

Lemma body_local :
  I.local_on_calls nodes (fconcl g v γ mf ar) render rep defs
    (I.observe g v γ mf ar (T.equations g v γ mf)).
Proof.
  intros t j valid repr r s _ _ agree.
  destruct (fnodes_inv _ _ _ _ _ _ valid) as [lt _].
  destruct (nth_error mf t.1) eqn:member; [|apply nth_error_None in member; lia].
  have hd := nth_error_In _ _ member.
  destruct (checked _ hd) as [zero [(na & sa & sb & B & ty & rel)
    (nm & a & b & C & u & body & path)]].
  unfold I.observe. cbn [T.equations T.bodies].
  rw !(T.body_at _ _ _ _ _ _ lt).
  unfold fdty, fdbody, ar. rw member body ty. cbn [uncn interp].
  destruct (Sort.is_propositional b); [reflexivity|].
  pose (ρ := fun r => ctx_env n (recval r) γ).
  pose (x := pfst t.2).
  have hx := node_value _ valid.
  refine (trans (app_lam U (fun x => interp g v (scons x (ρ r)) u) x hx) _).
  refine (trans _ (sym (app_lam U (fun x => interp g v (scons x (ρ s)) u) x hx))).
  apply (read_local _ _ _ path [j] _ _ r s eq_refl).
  - split.
    + intros [|[|q]] y e _; try discriminate. injection e as <-. exact repr.
    + split.
      * intros [|q] out; [reflexivity|].
        cbn in out. have hi : (q <? n) = false by apply Nat.ltb_ge; lia.
        unfold scons, ρ, ctx_env. now rw hi.
      * intros f hf. have hi := proj2 (Nat.ltb_lt f n) hf.
        cbn [length Nat.add scons]. unfold ρ, ctx_env. rw hi. split; reflexivity.
  - intros c y hc hy ask. apply (agree c y hc hy).
    exists (template_erased_definition d), []. split; [apply in_map; exact hd|].
    split; [cbn; now rw zero|].
    change (Snd.invokes ThunkSoundness.force slots (render y) [] [render j]
      (PCUICToTemplate.trans d.(BasicAst.dbody))).
    rw body. cbn [PCUICToTemplate.trans]. now apply Snd.under.
Qed.

(** Membership of the curried unary table follows pointwise from its
    output type. This works even if the codomain depends on the input. *)
Lemma curried r : I.total_table nodes (fconcl g v γ mf ar) r ->
    forall k, k < n -> nth k (fvals g v γ mf ar r) ∅ ∈ interp g v γ (fdty mf k).
Proof.
  intros hr k hk. destruct (domain _ hk) as (na & sa & sb & B & e & rel).
  rw (nth_fvals _ _ _ _ _ _ _ hk) e. unfold ar. cbn [curn interp]. rw rel.
  apply InformativeProducts.lam_in_pi. intros x hx.
  assert (ht : nodes (k,tup [x])).
  { apply fnodes_intro; [exact hk|]. unfold ar. rw e.
    exact (pair_in_dsetn g v 0 na sa sb (tInd i [] []) B γ x ∅ rel hx empty_in_oneS). }
  specialize (hr _ ht). unfold fconcl, ar in hr. cbn in hr. rw e in hr.
  cbn [tenvn dconcln] in hr.
  exact (transpS (fun z => r (k,tup [x]) ∈ interp g v (scons z γ) B) (pfst_pair x ∅) hr).
Qed.

Theorem fields_solution depth ds
    (cert : ScopedDescent.certificate depth ds defs)
    (typed : T.maps (T.equations g v γ mf))
    (cover : forall x, x ∈ U -> exS tree (shows x))
    (seed : exS (list ZFSet) (fun l => #|l| ≡ n ∧
       forall k, k < n -> nth k l ∅ ∈ interp g v γ (fdty mf k))) :
    exS (list ZFSet) (uniqueS (T.solves (T.equations g v γ mf))).
Proof.
  refine (I.iterated_curried g v γ mf ar _ typed curried render rep depth ds defs
    cert (fun t ht => cover _ (node_value t ht)) body_local seed).
  intros k hk. destruct (domain _ hk) as (na & sa & sb & B & e & rel).
  unfold ar. rw e. cbn. now rw rel.
Qed.

End Block.
End Trees.

(** Specializing universes in the surrounding context preserves the
    interpretation of the monomorphic data and its branch environments. *)
Lemma revalue g v w kn id (ok : genv_ok g) (vw : T.revalued v w) :
    let i := mkInd kn 0 in
    let U := g.(g_ind) i [] v [] in
    let W := g.(g_ind) i [] w [] in
    (forall x, x ∈ U -> exS tree (shows g v kn id x)) ->
    (forall x, x ∈ W -> exS tree (shows g w kn id x)).
Proof.
  induction vw as [v|v u w path ih]; cbn zeta.
  - exact (fun r => r).
  - intro repr. apply ih. intros x hx.
    have inst : inst_agree [] [] v (subst_instance_valuation u v) :=
      inst_agree_subst_instance u [] v.
    have eq := fstS (sndS ok) (mkInd kn 0) [] [] v _ [] inst.
    destruct (repr x (transpS (fun X => x ∈ X) (sym eq) hx)) as [j hj].
    exists j. clear hx. induction hj as [x k c bs l hx hc tag_eq len sub rec].
    refine (shows_node _ _ _ _ _ _ c bs _ (transpS (fun X => x ∈ X) eq hx) hc tag_eq len _).
    intros q a e dir.
    have br := sndS (sndS (sndS ok)) (mkInd kn 0) k [] [] v _ [] [] x inst.
    exact (transpS (fun y => shows _ _ _ _ (nth q y ∅) a) br (rec q a e dir)).
Qed.

Definition endomorphisms kn id (mf : mfixpoint) :=
  forall d, In d mf -> shape kn id mf d /\
    exists na sa sb, d.(dtype) = tProd na sa sb (tInd (mkInd kn 0) [] []) (tInd (mkInd kn 0) [] []) /\
      Sort.is_propositional sb = false.

Definition inhabited (P : T.system) :=
  exS (list ZFSet) (fun l => #|l| ≡ T.count P ∧
    forall k, k < T.count P -> nth k l ∅ ∈ nth k (T.types P) ∅).

Lemma same_inhabited P Q : T.same P Q -> inhabited P -> inhabited Q.
Proof.
  destruct P, Q. unfold T.same, inhabited. cbn. intros [e [ty _]] h.
  destruct e, ty. exact h.
Qed.

(** Construct an initial assignment out of the function arguments.
    Each member can use a different local expression. The context here
    contains only its own parameters. The recovered source environment
    therefore needs no separate satisfaction hypothesis. *)
Inductive local_term : context -> term -> term -> Prop :=
| parameter Δ j d :
    nth_error Δ j = Some d ->
    local_term Δ (tRel j) (lift0 (S j) d.(decl_type))
| abstract_arg Δ na sa sb A B b :
    Sort.is_propositional sb = false ->
    local_term (vass na sa A :: Δ) b B ->
    local_term Δ (tLambda na sa sb A B b) (tProd na sa sb A B)
| specialize_arg Δ na sa sb A B f a :
    Sort.is_propositional sb = false ->
    local_term Δ f (tProd na sa sb A B) -> local_term Δ a A ->
    local_term Δ (tApp na sa sb A B f a) (B{0 := a})
| raise_type Δ t A s s' :
    local_term Δ t A -> local_term Δ t (tUp s s' A).

Lemma local_member g v Δ t A (h : local_term Δ t A) :
    forall γ, sat_ctx g v γ Δ -> interp g v γ t ∈ interp g v γ A.
Proof.
  induction h as [Δ j d at_j | Δ na sa sb A B b rel _ ih |
    Δ na sa sb A B f a rel _ ihf _ iha | Δ t A s s' _ ih]; intros γ ctx.
  - refine (transpS (fun Y => γ j ∈ Y) (sym (interp_lift0 g v _ _ γ)) _).
    exact (fstS (sat_ctx_nth g v Δ γ j d ctx at_j)).
  - cbn [interp]. rw rel. apply InformativeProducts.lam_in_pi. intros x hx.
    exact (ih (scons x γ) (mkAndS ctx (mkAndS hx ttS))).
  - specialize (ihf γ ctx). cbn [interp] in ihf |- *. rw rel in ihf |- *.
    refine (transpS (fun Y => _ ∈ Y) (sym (interp_subst0 g v a B γ)) _).
    exact (InformativeProducts.app_in_pi _ _ _ _ ihf (iha γ ctx)).
  - exact (ih γ ctx).
Qed.

Lemma local_assignment g v γ (mf : mfixpoint) :
    (forall d, In d mf -> exists t, local_term [] t d.(dtype)) ->
    inhabited (T.equations g v γ mf).
Proof.
  unfold inhabited. cbn [T.equations T.count T.types]. unfold fix_tys.
  induction mf as [|d rest ih]; intro init.
  - exists []. split; [reflexivity|intros k lt; cbn in lt; lia].
  - destruct (init d (or_introl eq_refl)) as [t ht].
    destruct (ih (fun d hd => init d (or_intror hd))) as [l [len members]].
    exists (interp g v γ t :: l). split; [exact (fequal S len)|].
    intros [|k] lt.
    + exact (local_member g v _ _ _ ht γ ttS).
    + exact (members k (le_S_n _ _ lt)).
Qed.

Section Solves.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (g : genv)
  (env : guard_environment (cf:=cf) Σ g)
  (kn : kername) (md : mutual_inductive_body) (id : one_inductive_body)
  (decl : declared_minductive Σ.1 kn md)
  (finite : check_recursivity_kind (lookup_env Σ.1) kn Finite)
  (single : md.(ind_bodies) = [id])
  (zero : md.(ind_npars) = 0)
  (mono : #|abstract_instance md.(ind_universes)| = 0)
  (computes : Sort.is_propositional id.(ind_sort) = false)
  (Γ : context) (final : mfixpoint) (hp : @fix_prems cf ScopedDescent.policy Σ g Γ final)
  (prefix : global_env) (ds : TemplateStaged.template_staged_declarations) (original : mfixpoint)
  (evidence : ScopedDescent.evidence Fix prefix ds original)
  (path : ScopedDescent.family Fix prefix original Σ.1 final).
Let i := mkInd kn 0.
Let mf := I.inspected original.

(** The syntax condition concerns only the source. Its recursive calls
    may target any member. The original guard supplies all descent facts. *)
Lemma solve_at v γ (sat : satisfies v (global_ext_constraints Σ)) (ctx : sat_ctx g v γ Γ)
    (syntax : forall d, In d mf -> shape kn id mf d)
    (init : forall w δ, T.same (T.equations g v γ final) (T.equations g w δ mf) ->
       inhabited (T.equations g w δ mf)) :
    exS (list ZFSet) (uniqueS (fix_sol #|final| (fix_tys g v γ final) (fix_bods g v γ final))).
Proof.
  destruct evidence as [depth [_ [_ cert]]]. rw -I.erase_inspected in cert.
  destruct (T.pull_family g _ _ _ _ (ge_ok _ _ env) path v γ) as [w [δ [vw same]]].
  pose proof (T.compose _ _ _ same (T.reverse _ _ (I.inspected_eq g w δ original))) as eq.
  refine (T.transfer _ _ eq _).
  have cover := @representation g v kn id cf _ Σ env md decl finite single zero mono computes sat.
  have repr := revalue g v w kn id (ge_ok _ _ env) vw cover.
  refine (fields_solution g w kn id δ mf syntax depth ds cert
    (T.pull_maps _ _ eq (T.ordinary_maps g Σ Γ final hp v γ sat ctx)) repr _).
  destruct (init w δ eq) as [l [len mem]]. exists l. split; [exact len|].
  intros k hk. rw -(nth_tys g w δ mf k hk). exact (mem k hk).
Qed.

Theorem scoped_fields_iff
    (syntax : forall d, In d mf -> shape kn id mf d)
    v γ (sat : satisfies v (global_ext_constraints Σ)) (ctx : sat_ctx g v γ Γ) :
    exS (list ZFSet) (uniqueS (fix_sol #|final| (fix_tys g v γ final) (fix_bods g v γ final))) ↔
    inhabited (T.equations g v γ final).
Proof.
  split.
  - intros [l [[len ty] _]]. exists l. split; [exact len|].
    intros k hk. exact (fstS (ty k hk)).
  - intro seed. exact (solve_at v γ sat ctx syntax (fun w δ eq => same_inhabited _ _ eq seed)).
Qed.

Theorem scoped_arguments
    (syntax : forall d, In d mf -> shape kn id mf d)
    (init : forall d, In d mf -> exists t, local_term [] t d.(dtype))
    v γ (sat : satisfies v (global_ext_constraints Σ)) (ctx : sat_ctx g v γ Γ) :
    exS (list ZFSet) (uniqueS (fix_sol #|final| (fix_tys g v γ final) (fix_bods g v γ final))).
Proof.
  exact (solve_at v γ sat ctx syntax (fun w δ _ => local_assignment g w δ mf init)).
Qed.

(** For functions returning the argument type, the identity gives the
    initial assignment, including when that type is empty. *)
Theorem scoped_fields (syntax : endomorphisms kn id mf)
    v γ (sat : satisfies v (global_ext_constraints Σ)) (ctx : sat_ctx g v γ Γ) :
    exS (list ZFSet) (uniqueS (fix_sol #|final| (fix_tys g v γ final) (fix_bods g v γ final))).
Proof.
  refine (scoped_arguments (fun d hd => proj1 (syntax d hd)) _ v γ sat ctx).
  intros d hd. destruct (proj2 (syntax d hd)) as (na & sa & sb & ty & rel).
  rw ty. eexists. apply abstract_arg; [exact rel|].
  eapply parameter with (j:=0) (d:=vass na sa (tInd i [] [])). reflexivity.
Qed.
End Solves.

End ScopedFields.
