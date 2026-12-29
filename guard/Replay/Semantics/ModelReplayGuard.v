(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICGuard PCUICGuardSpecification PCUICSize PCUICCumulativitySpec PCUICAstUtils PCUICTyping PCUICLiftSubst PCUICSigmaCalculus PCUICInduction PCUICNamelessDef PCUICFixObligation PCUICUnivSubst PCUICContextSubst.
From MetaRocq.PCUIC Require Import PCUICReflect PCUICContextInsertion PCUICAnnotationSkeleton.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateGuardReadback TemplateStaged TemplateGuardSpecification TemplateConversionFoundations TemplateDirectCheckEliminations.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICLeanGuard TemplateStructuralGuard TemplateNestedStructuralGuard TemplateLeanGuard TemplateDirectListGuard PCUICStructuralGuard PCUICFixShape.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelGlobal ModelNestedGlobal ModelNestedAlignment.
From MetaRocq.SetModel Require Import ModelDependentAlignment ReplayObligations ReplayDepth ReplayCases.
Import ReplayDepth.

Module ModelReplayGuardF (Import Z : IZFU) (Import C : ChoiceOp Z) (Import M : GlobalT Z C).
Include ModelDependentAlignmentF Z C M.
Import L.
Set Default Goal Selector "!".

(** A replay under an instantiated universe valuation uses induction at
    the target valuation. Only the values of the inductive instance matter. *)
Lemma dsetp_vagree g v w n t γ δ :
  genv_ok g -> vagree v w -> (forall i, γ i ≡ δ i) ->
  dsetp g v n t γ ≡ dsetp g w n t δ.
Proof.
  intros ok agree. induction n as [|n ih] in t,γ,δ |- *; [intros; reflexivity|].
  intro same. induction t; cbn [dsetp]; try reflexivity; try apply IHt.
  apply fequal, repl_ext.
  - exact (trans (interp_agree g v w t1 γ ok agree) (interp_ext _ _ _ _ _ same)).
  - intros a _. apply repl_ext; [|intros; reflexivity].
    apply ih, scons_ext; [reflexivity|exact same].
Qed.

Lemma rec_step_instance g kn md u u' v v' P :
  genv_ok g -> inst_agree u u' v v' ->
  rec_step g kn md u' v' P -> rec_step g kn md u v P.
Proof.
  intros ok agree step j id k cd pv iv bs hj hk np pars fit ih.
  have va := vagree_inst _ _ _ _ agree.
  have ha := ind_agree_vagree g _ _ md id ok va.
  apply (step j id k cd pv iv bs hj hk np).
  - exact (tsat_agree _ _ _ _ _ _ _ _ (fstS ha) (fun _ => eqS_refl _) pars).
  - exact (ctor_fits_agree _ _ _ _ _ _ _ _ _ _ ha fit).
  - destruct (sndS ha k cd hk) as [ht _].
    pose proof (tenv_agree _ _ _ _ _ _ _ bs ht (penv_agree _ _ _ _ _ pv (fstS ha))) as he.
    intros q dd Δ ind ui args s atq hb shape key e in_e mem.
    have dom := dsetp_vagree g _ _ #|Δ| dd.(decl_type) _ _ ok va (fun i => he (S q+i)).
    have first := transpS (fun X => e ∈ X) (sym dom) in_e.
    pose proof (trans (map_interp_vagree g _ _ _ args ok va)
      (map_interp_env g _ _ _ args (tenvn_ext #|Δ| _ _ e (fun i => he (S q+i))))) as ea.
    pose proof (fequal (fun f => uncn #|Δ| dd.(decl_type) f e) (he q)) as ex.
    destruct ok as [_ [hi _]].
    have use := transpS (fun X => _ ∈ X)
      (sym (trans (hi ind _ _ _ _ _ agree) (fequal (g_ind g ind u' v') ea)))
      (transpS (fun x => x ∈ _) (sym ex) mem).
    exact (transp2S (fun l y => P _ l y) ea ex (ih q dd Δ ind ui args s atq hb shape key e first use)).
Qed.

Definition induction_at (Σ : global_env_ext) u v :=
  exists u' v', satisfies v' (global_ext_constraints Σ) /\
    #|u'| = #|u| /\ inst_agree u' u v' v.

Lemma induction_subst Σ u i v :
  satisfies v (global_ext_constraints Σ) ->
  induction_at Σ u (subst_instance_valuation i v).
Proof.
  intro sat. exists u@[i],v. split; [exact sat|].
  split; [apply subst_instance_instance_length|apply inst_agree_subst_instance].
Qed.

(** Direct fields already have induction hypotheses in [ge_rec]. Recover
    their dependent indices in the constructor environment, without a
    separate bound on the universe of the whole family. *)
Section DirectFields.
Context (g : genv) (kn : kername) (md : mutual_inductive_body)
  (u : Instance.t) (v : valuation).
Let w := subst_instance_valuation u v.

(** The recursive-field decomposition already traverses universe
    lifts. Use the same head when recovering a direct induction
    hypothesis from the constructor telescope. *)
Lemma direct_field_head t s ind ui args :
  strip_up t = tInd ind ui args ->
  exists r, FixShape.decompose_prods t s = ([], tInd ind ui args, r).
Proof.
  induction t in s |- *; cbn [strip_up]; try discriminate.
  - apply IHt.
  - injection 1 as -> -> ->. now exists s.
Qed.

Definition direct_field (q : nat) (d : context_decl) : option (nest_occ 0) :=
  match d.(decl_body), strip_up d.(decl_type) with
  | None, tInd ind _ args =>
      if eqb ind.(inductive_mind) kn then
        Some (hole_occ 0 (fun E => AC.fcode ind.(inductive_ind)
          (map (interp g w (fun z => E (S q + z))) args)))
      else None
  | _, _ => None
  end.

Definition direct_fields : nest_ann 0 :=
  fun i k q =>
    match nth_error md.(ind_bodies) i with
    | Some id =>
      match nth_error id.(ind_ctors) k with
      | Some cd =>
        match nth_error cd.(cstr_args) q with
        | Some d => direct_field q d
        | None => None end
      | None => None end
    | None => None end.

Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (env : guard_environment (cf:=cf) Σ g)
  (decl : declared_minductive Σ.1 kn md)
  (hu : #|u| = #|abstract_instance md.(ind_universes)|).

Lemma direct_ih i id k cd pv iv bs :
  nth_error md.(ind_bodies) i = Some id -> nth_error id.(ind_ctors) k = Some cd ->
  ctor_fits g w md id pv iv k bs ->
  let E := tenv g w (ctel cd) (penv g w md pv) bs in
  forall P, rec_ih g kn u v w P cd E -> nest_ih direct_fields i k P E.
Proof.
  intros hi hk fit E P ih q no h.
  unfold direct_fields in h. rw hi hk in h.
  destruct (nth_error cd.(cstr_args) q) as [d|] eqn:hd; [|discriminate].
  unfold direct_field in h. destruct (decl_body d) eqn:hb; [discriminate|].
  destruct (strip_up (decl_type d)) eqn:ht; try discriminate.
  match type of ht with _ = tInd ?i ?ui ?a => rename i into ind, ui into ui0, a into args end.
  destruct (eqb_spec ind.(inductive_mind) kn) as [key|]; [|discriminate].
  injection h as <-.
  destruct (direct_field_head _ sProp _ _ _ ht) as [r dec].
  have ui0' := ge_recinst Σ g env (mkInd kn i) md id k cd q d [] ind ui0 args r
    (conj decl hi) hk hd hb dec key.
  unfold ctor_fits in fit. rw hk in fit. destruct fit as [_ [sat _]].
  have lt := nth_error_Some_length hd.
  have atq : nth_error (ctel cd) (#|cd.(cstr_args)| - S q) = Some d.
  { unfold ctel. rw -nth_error_rev; assumption. }
  have mem := tsat_nth _ _ _ _ _ _ _ sat atq hb.
  have len : #|ctel cd| = #|cd.(cstr_args)| by (unfold ctel; now rw List.length_rev).
  rw len -interp_strip_up ht ui0' in mem.
  replace (#|cd.(cstr_args)| - S (#|cd.(cstr_args)| - S q)) with q in mem by lia.
  replace (#|cd.(cstr_args)| - (#|cd.(cstr_args)| - S q)) with (S q) in mem by lia.
  have direct := ih q d [] ind ui0 args r hd hb dec key ∅ empty_in_oneS
    (transpS (fun X => _ ∈ X) (g_ind_abstract g (ge_ok Σ g env) md u v ind _ hu) mem).
  intros p hp j a eq.
  destruct (AC.fcode_inj _ _ _ _ (trans (sym (AC.pfst_pair _ _)) eq)) as [ej ea].
  exact (transpS (P j a) (sym (AC.psnd_pair _ _))
    (transp2S (fun i a => P i a (E q)) ej ea direct)).
Qed.

Theorem direct_induction_at (finite : check_recursivity_kind (lookup_env Σ.1) kn Finite)
    (sat : induction_at Σ u v) P :
  rec_step_nested g kn md u v direct_fields P ->
  forall j a x, x ∈ g.(g_ind) (mkInd kn j) u v a -> P j a x.
Proof.
  intros step j a x hx.
  assert (rs : rec_step g kn md u v P).
  { intros i id k cd pv iv bs hi hk np pars fit ih.
    exact (step i id k cd pv iv bs hi hk np pars fit
      (mkAndS ih (direct_ih i id k cd pv iv bs hi hk fit P ih))). }
  destruct sat as [u' [v' [sat [len agree]]]].
  have ok := ge_ok Σ g env.
  refine (ge_rec Σ g env kn md u' v' P decl finite sat (eq_trans len hu)
    (rec_step_instance _ _ _ _ _ _ _ _ ok agree rs) j a x _).
  destruct ok as [_ [hi _]]. exact (transpS (fun X => x ∈ X)
    (sym (hi _ _ _ _ _ _ agree)) hx).
Qed.
Theorem direct_induction (finite : check_recursivity_kind (lookup_env Σ.1) kn Finite)
    (sat : satisfies v (global_ext_constraints Σ)) P :
  rec_step_nested g kn md u v direct_fields P ->
  forall j a x, x ∈ g.(g_ind) (mkInd kn j) u v a -> P j a x.
Proof.
  refine (direct_induction_at finite _ P). exists u,v. split; [exact sat|].
  split; [reflexivity|]. split; reflexivity.
Qed.
End DirectFields.

(** Scope information for the major argument and the direct fields in
    scope. The flag distinguishes a strict subterm from the original root. *)
Definition marks := nat -> option (nat * list term * bool).
Definition marks_ok (r : marks) (l : labels) :=
  forall q i ts b, r q = Some (i,ts,b) -> l i ts (tRel q) b.

Lemma strip_weight n t b :
  FixShape.strip_lambdas n t = Some b -> weight b <= weight t.
Proof.
  induction n in t |- *; [injection 1 as ->; lia|].
  destruct t; try discriminate. cbn [FixShape.strip_lambdas weight].
  intro h. specialize (IHn _ h). lia.
Qed.

Section Replay.
Context {cf : checker_flags} {gc0 : GuardChecker} {gc : GuardChecker} (Σ : global_env_ext)
  (mf : mfixpoint) (ds : template_staged_declarations) (defs : B.mfixpoint Ast.term)
  (kn : kername) (md : mutual_inductive_body) (u : Instance.t)
  (m target : nat -> nat) (indices : nat -> list term) (data : bool).

Definition new_marks (cd : constructor_body) (p : predicate term) (r : marks) : marks :=
  fun q => match nth_error cd.(cstr_args) q with
  | Some d =>
    match d.(decl_body), d.(decl_type) with
    | None, tInd ind _ ts =>
      if ind.(inductive_mind) == kn
      then Some (ind.(inductive_ind),field_terms md u p q (#|cd.(cstr_args)| - S q) ts,true)
      else None
    | _, _ => None end
  | None => match r (q - #|cd.(cstr_args)|) with
    | Some (i,ts,b) => Some (i, map (lift0 #|cd.(cstr_args)|) ts,b)
    | None => None end
  end.

(** Constructor scope follows from the model of the looked-up block.
    Rechecking names against all declarations would make the decision
    depend on the ambient environment even after a successful lookup. *)
Section Scoped.
Context (closed_ctors : forall j id k cd,
  nth_error md.(ind_bodies) j = Some id -> nth_error id.(ind_ctors) k = Some cd ->
  tclosed (declared_name Σ.1) #|md.(ind_params)| (ctel cd)).

Lemma new_marks_ok g v j id k cd p r l :
  nth_error md.(ind_bodies) j = Some id -> nth_error id.(ind_ctors) k = Some cd ->
  marks_ok r l ->
  marks_ok (new_marks cd p r)
    (under #|cd.(cstr_args)| (slots g md u v 0 (direct_fields g kn md u v)
      (declared_name Σ.1) j k cd p) l).
Proof.
  intros hj hk prev q i ts b. unfold new_marks.
  destruct (nth_error cd.(cstr_args) q) as [d|] eqn:hd.
  - destruct (decl_body d) eqn:hb; [discriminate|].
    destruct (decl_type d) eqn:ht; try discriminate.
    match type of ht with _ = tInd ?idx ?ui ?a => rename idx into ind, a into args end.
    destruct (ind.(inductive_mind) == kn) eqn:key; [|discriminate].
    injection 1 as <- <- <-. left. split; [reflexivity|].
    have atq : nth_error (ctel cd) (#|cd.(cstr_args)| - S q) = Some d.
    { have lt := nth_error_Some_length hd. unfold ctel. now rw -nth_error_rev. }
    have scoped := tclosed_nth _ _ _ _ _ (closed_ctors _ _ _ _ hj hk) atq.
    rw ht in scoped. cbn [wfm] in scoped. apply andb_prop in scoped as [_ scope].
    exists q, args. split; [exact (nth_error_Some_length hd)|].
    split; [reflexivity|]. split; [reflexivity|]. split.
    + exact (proj2 (forallb_Forall _ _) scope).
    + unfold direct_fields. rw hj hk hd. unfold direct_field. rw hb ht. cbn [strip_up]. rw key. reflexivity.
  - destruct (r _) as [[[a fields] strict]|] eqn:old; [|discriminate].
    injection 1 as <- <- <-. right. apply nth_error_None in hd.
    exists fields, (tRel (q - #|cd.(cstr_args)|)). split; [exact (prev _ _ _ _ old)|].
    split; [reflexivity|]. cbn. f_equal. lia.
Qed.

Definition entryb mode Δ t A :=
  existsb (fun ob =>
    (Sort.is_propositional ob.(ob_sort) == negb mode) &&
    (ob.(ob_ctx) == Δ) && (ob.(ob_term) == t) && (ob.(ob_type) == A))
    (guard_obligations Σ mf).

Lemma entryb_sound mode Δ t A : entryb mode Δ t A = true -> entry Σ mf mode Δ t A.
Proof.
  unfold entryb. intros h. apply existsb_exists in h as [[Δ' t' A' s] [hin h]].
  apply In_nth_error in hin as [i hi].
  repeat rw andb_true_iff in h. destruct h as [[[hs hΔ] ht] ha].
  apply eqb_eq in hΔ, ht, ha. cbn in hΔ, ht, ha. subst Δ' t' A'.
  exists i,s. split; [exact (eqb_eq _ _ hs)|exact hi].
Qed.

Definition variableb (Δ : context) t A :=
  match t with
  | tRel i => match nth_error Δ i with
    | Some d => match d.(decl_body) with
      | None => nl (lift0 (S i) d.(decl_type)) == nl A
      | Some _ => false end
    | None => false end
  | _ => false end.

Definition argumentb Δ t A := variableb Δ t A || entryb true Δ t A.

Lemma argumentb_sound Δ t A : argumentb Δ t A = true -> argument Σ mf Δ t A.
Proof.
  unfold argumentb. intros h. apply orb_true_iff in h as [h|h].
  - destruct t; try discriminate. unfold variableb in h.
    destruct (nth_error Δ n) as [d|] eqn:hd; [|discriminate].
    destruct (decl_body d) eqn:hb; [discriminate|].
    apply eqb_eq in h. exact (arg_var_names Σ mf Δ n d A hd hb h).
  - exact (arg_checked Σ mf Δ t A (entryb_sound _ _ _ _ h)).
Qed.

Fixpoint spineb Δ (args : list term) (tel : context) :=
  match args,tel with
  | [], [] => true
  | a :: args', d :: tel' =>
    match d.(decl_body) with
    | None => argumentb Δ a d.(decl_type) && spineb Δ args' (subst_telescope [a] 0 tel')
    | Some _ => false end
  | _, _ => false end.

Lemma spineb_sound Δ args tel : spineb Δ args tel = true ->
  ctx_inst (argument Σ mf) Δ args tel.
Proof.
  induction args as [|a args ih] in tel |- *; destruct tel as [|[na body A s] tel]; try discriminate.
  - intros _. constructor.
  - destruct body; [discriminate|]. cbn. intro h. apply andb_true_iff in h as [arg rest].
    constructor; [exact (argumentb_sound _ _ _ arg)|exact (ih _ rest)].
Qed.

Definition drop_args h (args : list app_annot) :=
  map (fun a => mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod)
    (remove_binders #|mf| h a.(aa_dom)) (remove_binders #|mf| (S h) a.(aa_cod)) (remove_binders #|mf| h a.(aa_arg))) args.

Definition labelb (r : marks) i ts x strict :=
  match x with
  | tRel q => match r q with
    | Some (j,us,b) => (j == i) && (map nl us == map nl ts) && (b == strict)
    | _ => false end
  | _ => false end.

Lemma labelb_sound r l i ts x strict :
  marks_ok r l -> labelb r i ts x strict = true ->
  exists us, l i us x strict /\ map nl us = map nl ts.
Proof.
  intros ok. destruct x; try discriminate. unfold labelb.
  destruct (r n) as [[[j us] b]|] eqn:h; [|discriminate].
  intro yes. repeat rw andb_true_iff in yes. destruct yes as [[hi ht] hb].
  apply eqb_eq in hi, ht, hb. subst i strict. exists us. exact (conj (ok _ _ _ _ h) ht).
Qed.

Definition verify_call (r : marks) (ctx : list guard_slot) (Δ : context)
    (idx k : nat) args t A :=
  match nth_error defs k, FixShape.strip_prods (m k) (fdty mf k) with
  | Some _, Some (tel,U) =>
    (idx == reference ctx defs k) && (k <? #|mf|) && (#|args| == m k) &&
    (if data then forallb (fun a => negb (Sort.is_propositional a.(aa_scod))) args else true) &&
    spineb Δ (map aa_arg args) (List.rev (lift_context #|Δ| 0 tel)) &&
    labelb r (target k) (map (specialize_call #|Δ| args) (indices k))
      (specialize_call #|Δ| args (tRel 0)) true &&
    (mkApps (tRel idx) (insert_args mf #|ctx| args) == t) &&
    (nl (specialize_call #|Δ| args U) == nl A)
  | _, _ => false end.

Local Abbreviation validates g v :=
  (checked Σ g mf v ds defs kn md u 0 (direct_fields g kn md u v)
    (declared_name Σ.1) m target indices data).

Lemma verify_call_sound g v r l ctx Δ idx k args t A actuals :
  marks_ok r l -> verify_call r ctx Δ idx k args t A = true ->
  validates g v l ctx Δ (Ast.tApp (Ast.tRel idx) actuals) t A.
Proof.
  intros ok. unfold verify_call.
  destruct (nth_error defs k) as [d|] eqn:hd; [|discriminate].
  destruct (FixShape.strip_prods _ _) as [[tel U]|] eqn:ht; [|discriminate].
  intro h. repeat rw andb_true_iff in h.
  destruct h as [[[[[[[ref bound] ar] rel] spine] lab] et] ea].
  apply eqb_eq in ref, ar, et, ea. subst t idx.
  eapply check_names; [|exact ea].
  refine (check_call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k d args tel U hd
    (proj1 (Nat.ltb_lt _ _) bound) ht ar _ (spineb_sound _ _ _ spine)
    (labelb_sound _ _ _ _ _ _ ok lab)).
  intro e. rw e in rel. clear -rel.
  induction args; [constructor|]. cbn in rel. apply andb_true_iff in rel as [ha tl].
  constructor; [exact (proj1 (negb_true_iff _) ha)|exact (IHargs tl)].
Qed.

Definition leafb h Δ t A :=
  let b := remove_binders #|mf| h t in
  entryb data Δ b A || (data && variableb Δ b A).

Lemma nonrecursive_leaf_sound g v l ctx Δ src t A :
  avoids_binders #|mf| #|ctx| t = true ->
  leafb #|ctx| Δ t A = true -> validates g v l ctx Δ src t A.
Proof.
  intros cl h. rw -(lift_remove_binders _ _ _ cl).
  unfold leafb in h. apply orb_true_iff in h as [h|h].
  - apply check_leaf. exact (entryb_sound _ _ _ _ h).
  - apply andb_true_iff in h as [e h]. apply check_var; [exact e|].
    apply argumentb_sound. unfold argumentb. now rw h.
Qed.

Definition atom (r : marks) (ctx : list guard_slot) Δ (src : Ast.term) (t A : term) :=
  (avoids_binders #|mf| #|ctx| t && leafb #|ctx| Δ t A) ||
  match src with
  | Ast.tApp (Ast.tRel idx) _ =>
    verify_call r ctx Δ idx (#|defs| - S (idx - #|ctx|))
      (drop_args #|ctx| (snd (decompose_app t))) t A
  | _ => false end.

Lemma atom_sound g v r l ctx Δ src t A :
  marks_ok r l -> atom r ctx Δ src t A = true -> validates g v l ctx Δ src t A.
Proof.
  intros ok h. unfold atom in h. apply orb_true_iff in h as [h|h].
  - apply andb_true_iff in h as [cl leaf]. exact (nonrecursive_leaf_sound _ _ _ _ _ _ _ _ cl leaf).
  - destruct src; try discriminate.
    match goal with |- context [Ast.tApp ?f _] => destruct f; try discriminate end.
    eapply verify_call_sound; eassumption.
Qed.

Definition every {X : Type} (xs : list X) (f : nat -> X -> bool) :=
  forallb (fun k => match nth_error xs k with Some x => f k x | None => false end)
    (seq 0 #|xs|).

Lemma every_nth {X} (xs : list X) f k x :
  every xs f = true -> nth_error xs k = Some x -> f k x = true.
Proof.
  intros all hx. unfold every in all.
  have hi : In k (seq 0 #|xs|).
  { apply in_seq. split; [lia|exact (nth_error_Some_length hx)]. }
  have h := proj1 (List.forallb_forall _ _) all k hi. now rw hx in h.
Qed.

Definition source_arm (bs : list (Ast.branch Ast.term)) k :=
  nth k bs {| Ast.bcontext := []; Ast.bbody := Ast.tRel 0 |}.
Definition target_arm (bs : list (branch term)) k := nth k bs (mk_branch [] (tRel 0)).
Definition visitor := marks -> list guard_slot -> context -> Ast.term -> term -> term -> bool.

Definition arms (next : visitor) r ctx Δ ci0 src bs0 j (p : predicate term) bs A
    (k : nat) (cd : constructor_body) :=
  let b0 := source_arm bs0 k in
  let b := target_arm bs k in
  let fresh := branch_slots ds ci0.(BasicAst.ci_ind) k b0 (observe ds ctx src) in
  let ext := case_branch_context (mkInd kn j) md p (map decl_name b.(bcontext)) cd in
  let n := #|cd.(cstr_args)| in
  (k <? #|bs0|) && (k <? #|bs|) && (#|fresh| == n) && (#|b.(bcontext)| == n) &&
  (#|ext| == n) &&
  next (new_marks cd p r) (fresh ++ ctx) (ext ++ Δ) b0.(Ast.bbody) b.(bbody) (lift0 n A).

Definition visit_case (next : visitor) (r : marks) ctx Δ ci0 src bs0 ci (p : predicate term)
    q bs t A :=
  match r q with
  | Some (j,a,_) =>
    match nth_error md.(ind_bodies) j,
      make_context_subst (List.rev (subst_instance u md.(ind_params))) p.(pparams) [] with
    | Some idecl, Some _ =>
      (ci.(ci_ind) == mkInd kn j) && (p.(puinst) == u) &&
      (map nl p.(pparams) == map nl (firstn md.(ind_npars) a)) &&
      (if data then negb (Sort.is_propositional p.(psort)) else true) &&
      negb (Sort.is_propositional idecl.(ind_sort)) &&
      (tCase ci (map_predicate_k id (lift #|mf|) #|ctx| p) (lift #|mf| #|ctx| (tRel q)) bs == t) &&
      every idecl.(ind_ctors) (arms next r ctx Δ ci0 src bs0 j p bs A)
    | _,_ => false end
  | None => false end.

Definition visitor_sound g v (next : visitor) :=
  forall r l ctx Δ src t A, marks_ok r l -> next r ctx Δ src t A = true ->
    validates g v l ctx Δ src t A.

Lemma visit_case_sound g v next r l ctx Δ ci0 p0 src bs0 ci p q bs t A :
  visitor_sound g v next -> marks_ok r l ->
  visit_case next r ctx Δ ci0 src bs0 ci p q bs t A = true ->
  validates g v l ctx Δ (Ast.tCase ci0 p0 src bs0) t A.
Proof.
  intros ih ok. unfold visit_case.
  destruct (r q) as [[[j a] b]|] eqn:hq; [|discriminate].
  destruct (nth_error md.(ind_bodies) j) as [idecl|] eqn:hj; [|discriminate].
  destruct (make_context_subst _ _ _) as [cs|] eqn:hc; [|discriminate].
  intro h. repeat rw andb_true_iff in h.
  destruct h as [[[[[[hi hu] hp] hd] hs] ht] all].
  apply eqb_eq in hi, hu, hp, ht. subst t.
  apply make_context_subst_spec in hc. rw List.rev_involutive in hc.
  refine (check_case Σ g mf v ds defs kn md u 0 _ _ m target indices data l ctx Δ ci0 p0 src bs0
    j a (tRel q) b ci p bs cs (source_arm bs0) (target_arm bs) A
    (ok _ _ _ _ hq) hi hu hp hc _ _ _).
  - intro e. rw e in hd. exact (proj1 (negb_true_iff _) hd).
  - intros id k cd he hk. rw hj in he. injection he as <-.
    have h := every_nth _ _ _ _ all hk. unfold arms in h. cbn zeta in h.
    repeat rw andb_true_iff in h.
    destruct h as [[[[[h0 h1] hf] hb] hlen] _].
    have cl := closed_ctors _ _ _ _ hj hk.
    split; [exact (proj1 (negb_true_iff _) hs)|].
    split; [apply nth_error_nth'; exact (proj1 (Nat.ltb_lt _ _) h0)|].
    split; [apply nth_error_nth'; exact (proj1 (Nat.ltb_lt _ _) h1)|].
    exact (conj (eqb_eq _ _ hf) (conj (eqb_eq _ _ hb) (conj (eqb_eq _ _ hlen) cl))).
  - intros id k cd he hk. rw hj in he. injection he as <-.
    have h := every_nth _ _ _ _ all hk. unfold arms in h. cbn zeta in h.
    apply andb_true_iff in h as [_ h].
    exact (ih _ _ _ _ _ _ _ (new_marks_ok _ _ _ _ _ _ _ _ _ hj hk ok) h).
Qed.

(** Abstract the last actual of a method application. The resulting
    function must be typable outside the recursive block, and plugging
    the recursively checked argument back in must recover the target. *)
Definition method_body h na sA sB A B f :=
  tApp na sA sB (lift0 1 (remove_binders #|mf| h A)) (lift 1 1 (remove_binders #|mf| (S h) B))
    (lift0 1 (remove_binders #|mf| h f)) (tRel 0).

(** If a method prefix contains a recursive call, replay that prefix
    against the same source spine. Its number of preceding arguments
    selects the correct source actual at each step. *)
Definition visit_method (next : visitor) r ctx Δ (src : Ast.term) (t T : term) :=
  match src,t with
  | Ast.tApp head args, tApp na sA sB A B f a =>
    DirectList.replay_head #|ctx| #|arities defs| head args &&
    match nth_error args #|(decompose_app f).2| with
    | Some arg =>
      let b := method_body #|ctx| na sA sB A B f in
      let U := remove_binders #|mf| #|ctx| A in
      (if avoids_binders #|mf| #|ctx| f then
         (((lift #|mf| (S #|ctx|) b) {0 := a}) == t) &&
         entryb data (vass na sA U :: Δ) b (lift0 1 T)
       else data && negb (Sort.is_propositional sB) &&
         next r ctx Δ src f (tProd na sA sB U (lift0 1 T))) &&
      next r ctx Δ arg a U
    | None => false end
  | _,_ => false end.

Lemma visit_method_sound g v next :
  visitor_sound g v next -> visitor_sound g v (visit_method next).
Proof.
  intros ih r l ctx Δ src t T ok.
  destruct src; try discriminate.
  destruct t; try discriminate. unfold visit_method.
  intros [kind h]%andb_true_iff. revert h.
  match goal with |- context [nth_error ?args ?i] =>
    destruct (nth_error args i) as [arg|] eqn:idx; [|discriminate] end.
  intro h. apply andb_true_iff in h as [h sub].
  destruct (avoids_binders #|mf| _ _) in h.
  - apply andb_true_iff in h as [eq ent]. apply eqb_eq in eq. rw -eq.
    eapply check_method; [exact kind|exact idx| |exact (entryb_sound _ _ _ _ ent)].
    exact (ih _ _ _ _ _ _ _ ok sub).
  - apply andb_true_iff in h as [h fn]. apply andb_true_iff in h as [mode rel].
    apply negb_true_iff in rel.
    eapply check_apply; [exact mode|exact rel|exact kind|exact idx|
      exact (ih _ _ _ _ _ _ _ ok sub)|exact (ih _ _ _ _ _ _ _ ok fn)].
Qed.

(** Replay one head beta step on the annotated term. The viewed Template
    branch is already instantiated. Check the original lambda domain,
    argument and both result relevances before going under the remaining
    applications. No new typing entry is needed for a local assumption. *)
Definition beta_step h Δ t :=
  match decompose_app t with
  | (tLambda _ _ sB D _ b, a :: rest) =>
    let U := remove_binders #|mf| h D in
    let x := a.(aa_arg) in
    if negb (Sort.is_propositional sB) && negb (Sort.is_propositional a.(aa_scod)) &&
       (lift #|mf| h U == D) && (x == lift #|mf| h x) && variableb Δ x U
    then Some (mkApps (b {0 := x}) rest) else None
  | _ => None end.

Lemma beta_step_sound g v l ctx Δ src t t' T :
  beta_step #|ctx| Δ t = Some t' ->
  validates g v l ctx Δ src t' T -> validates g v l ctx Δ src t T.
Proof.
  unfold beta_step. destruct (decompose_app t) as [f args] eqn:head.
  rw (decompose_app_inv head).
  destruct f; try discriminate. destruct args as [|a rest]; [discriminate|].
  match goal with |- (if ?cond then _ else _) = _ -> _ =>
    destruct cond eqn:ok; [|discriminate] end.
  intros eq sub. injection eq as <-.
  apply andb_true_iff in ok as [ok var].
  apply andb_true_iff in ok as [ok fixed].
  apply andb_true_iff in ok as [ok dom].
  apply andb_true_iff in ok as [lr ar].
  apply eqb_eq in fixed, dom.
  match type of dom with lift _ _ ?A = _ => set (U := A) in * end.
  rw -dom.
  eapply check_beta; [now apply negb_true_iff|now apply negb_true_iff|exact fixed| |exact sub].
  apply argumentb_sound. unfold argumentb. now rw var.
Qed.

(** A callback argument is arbitrary. Only the captured values retain
    descent evidence, shifted over the new binder. *)
Definition capture (r : marks) : marks :=
  fun i => match i with
  | 0 => None
  | S q => match r q with
    | Some (j,ts,b) => Some (j,map (lift0 1) ts,b)
    | None => None end end.

Lemma capture_ok r l : marks_ok r l -> marks_ok (capture r) (shifted 1 l).
Proof.
  intros ok [|q] i ts b; [discriminate|]. cbn [capture].
  destruct (r q) as [[[j xs] strict]|] eqn:h; [|discriminate].
  injection 1 as <- <- <-. exists xs,(tRel q).
  split; [exact (ok _ _ _ _ h)|]. split; [reflexivity|].
  cbn. reflexivity.
Qed.

Definition visit_callback (next : visitor) r ctx Δ (src : Ast.term) (t T : term) :=
  match src,t with
  | Ast.tLambda _ _ body, tLambda na s u D V b =>
    let A := remove_binders #|mf| #|ctx| D in
    let B := remove_binders #|mf| (S #|ctx|) V in
    let Δ' := vass na s A :: Δ in
    data && negb (Sort.is_propositional u) &&
    (lift #|mf| #|ctx| A == D) && (lift #|mf| (S #|ctx|) B == V) &&
    (nl (tProd na s u A B) == nl T) && entryb true Δ' B (tSort u) &&
    next (capture r) (Unknown :: ctx) Δ' body b B
  | _,_ => false end.

Lemma visit_callback_sound g v next :
  visitor_sound g v next -> visitor_sound g v (visit_callback next).
Proof.
  intros ih r l ctx Δ src t T ok. destruct src; try discriminate.
  destruct t; try discriminate. unfold visit_callback. cbn zeta.
  intro h. apply andb_true_iff in h as [h body].
  apply andb_true_iff in h as [h cod].
  apply andb_true_iff in h as [h ret].
  apply andb_true_iff in h as [h val].
  apply andb_true_iff in h as [h dom].
  apply andb_true_iff in h as [mode nr]. apply eqb_eq in ret,val,dom.
  eapply check_names; [|exact ret]. match type of dom with lift _ _ ?A = _ => set (D := A) in * end.
  match type of val with lift _ _ ?B = _ => set (V := B) in * end.
  rw -val -dom. apply check_lambda; [exact mode|now apply negb_true_iff| |].
  - exact (entryb_sound _ _ _ _ cod).
  - exact (ih _ _ _ _ _ _ _ (capture_ok _ _ ok) body).
Qed.

Definition basic_step (next : visitor) : visitor :=
  fun r ctx Δ src t A =>
    match beta_step #|ctx| Δ t with
    | Some t' => next r ctx Δ src t' A
    | None => atom r ctx Δ src t A || visit_method next r ctx Δ src t A ||
              visit_callback next r ctx Δ src t A end.

Lemma basic_step_sound g v next :
  visitor_sound g v next -> visitor_sound g v (basic_step next).
Proof.
  intros ih r l ctx Δ src t A ok. unfold basic_step.
  destruct (beta_step _ _ _) as [t'|] eqn:step.
  { intro h. eapply beta_step_sound; [exact step|exact (ih _ _ _ _ _ _ _ ok h)]. }
  intro h. apply orb_true_iff in h as [h|lam].
  2: exact (visit_callback_sound _ _ _ ih _ _ _ _ _ _ _ ok lam).
  apply orb_true_iff in h as [a|meth].
  - exact (atom_sound _ _ _ _ _ _ _ _ _ ok a).
  - exact (visit_method_sound _ _ _ ih _ _ _ _ _ _ _ ok meth).
Qed.

Fixpoint replay (fuel : nat) : visitor :=
  match fuel with
  | 0 => atom
  | S n => fun r ctx Δ src t A =>
    if avoids_binders #|mf| #|ctx| t then leafb #|ctx| Δ t A else
    match src,t with
    | Ast.tCase ci0 _ x bs0, tCase ci p (tRel q) bs =>
      visit_case (replay n) r ctx Δ ci0 x bs0 ci
        (map_predicate_k id (remove_binders #|mf|) #|ctx| p) q bs t A
    | _, _ => basic_step (replay n) r ctx Δ src t A end
  end.

Lemma replay_sound g v fuel : visitor_sound g v (replay fuel).
Proof.
  induction fuel as [|n ih]; [exact (atom_sound g v)|].
  intros r l ctx Δ src t A ok.
  cbn [replay]. destruct (avoids_binders #|mf| _ _) eqn:cl.
  { exact (nonrecursive_leaf_sound _ _ _ _ _ _ _ _ cl). }
  destruct src; try exact (basic_step_sound g v _ ih _ _ _ _ _ _ _ ok).
  destruct t; try exact (basic_step_sound g v _ ih _ _ _ _ _ _ _ ok).
  match goal with |- context [tCase _ _ ?c _] => destruct c end;
    try exact (basic_step_sound g v _ ih _ _ _ _ _ _ _ ok).
  apply (visit_case_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih ok).
Qed.

(** A successful beta step cannot duplicate any traversed syntax. Its
    actual is a local variable, as witnessed by [variableb]. *)
Lemma beta_weight h Δ t t' :
  beta_step h Δ t = Some t' -> weight t' < weight t.
Proof.
  unfold beta_step. destruct (decompose_app t) as [f args] eqn:head.
  rw (decompose_app_inv head). destruct f; try discriminate.
  destruct args as [|a rest]; [discriminate|].
  match goal with |- (if ?cond then _ else _) = _ -> _ =>
    destruct cond eqn:ok; [|discriminate] end.
  injection 1 as <-. apply andb_true_iff in ok as [_ var].
  unfold variableb in var. destruct (aa_arg a) eqn:harg; try discriminate.
  rw -harg. eapply weight_beta. exact harg.
Qed.

Definition agree_below (t : term) (f g : visitor) :=
  forall r ctx Δ src a A, weight a < weight t ->
    f r ctx Δ src a A = g r ctx Δ src a A.

Lemma basic_agree f g r ctx Δ src t A :
  agree_below t f g ->
  basic_step f r ctx Δ src t A = basic_step g r ctx Δ src t A.
Proof.
  intro agree. unfold basic_step. destruct (beta_step _ _ _) as [a|] eqn:step.
  - apply agree. now apply (beta_weight _ _ _ _ step).
  - f_equal.
    2: { unfold visit_callback. destruct src; try reflexivity.
         destruct t; try reflexivity. f_equal. apply agree. cbn [weight]. lia. }
    unfold visit_method. destruct src; try reflexivity.
    destruct t; try reflexivity. f_equal. destruct (nth_error _ _); [|reflexivity].
    f_equal. f_equal.
    + destruct (avoids_binders #|mf| _ _); [reflexivity|]. f_equal. apply agree. cbn [weight]. lia.
    + apply agree. cbn [weight]. lia.
Qed.

Lemma case_agree f g r ctx Δ ci0 src bs0 ci p q bs A :
  let t := tCase ci p (tRel q) bs in
  let pred := map_predicate_k id (remove_binders #|mf|) #|ctx| p in
  agree_below t f g ->
  visit_case f r ctx Δ ci0 src bs0 ci pred q bs t A =
  visit_case g r ctx Δ ci0 src bs0 ci pred q bs t A.
Proof.
  intros t pred agree. unfold visit_case.
  destruct (r q) as [[[j a] b]|]; [|reflexivity].
  destruct (nth_error _ j); [|reflexivity].
  destruct (make_context_subst _ _ _); [|reflexivity].
  f_equal. unfold every. apply forallb_ext. intro k.
  destruct (nth_error _ k); [|reflexivity]. unfold arms. cbn zeta.
  f_equal. apply agree. unfold target_arm, t. cbn [weight].
  destruct (lt_dec k #|bs|) as [lt|ge].
  - have h := nth_error_size (fun b => weight b.(bbody))
      (nth_error_nth' bs (mk_branch [] (tRel 0)) lt). lia.
  - rw List.nth_overflow; cbn; lia.
Qed.

(** Above the syntactic bound, the visitor has exactly the same result
    at every depth, including on rejected blocks. *)
Lemma replay_stable n k r ctx Δ src t A :
  weight t < n -> weight t < k ->
  replay n r ctx Δ src t A = replay k r ctx Δ src t A.
Proof.
  induction n as [|n ih] in k, r, ctx, Δ, src, t, A |- *; [lia|].
  destruct k as [|k]; [lia|]. intros hn hk.
  have agree : agree_below t (replay n) (replay k).
  { intros r' ctx' Δ' src' a T ha. apply ih; lia. }
  cbn [replay]. destruct (avoids_binders #|mf| _ _); [reflexivity|].
  destruct src; try exact (basic_agree _ _ _ _ _ _ _ _ agree).
  destruct t; try exact (basic_agree _ _ _ _ _ _ _ _ agree).
  match goal with |- context [tCase _ _ ?c _] => destruct c end;
    try exact (basic_agree _ _ _ _ _ _ _ _ agree).
  apply case_agree. exact agree.
Qed.

Definition root_marks k : marks :=
  fun i => match i with 0 => Some (target k,indices k,false) | _ => None end.

Definition peeled_body k :=
  match FixShape.strip_lambdas (m k) (fdbody mf k) with
  | Some t => t | None => tRel 0 end.

Definition signatureb k (Δ : context) :=
  match Δ with
  | d :: _ =>
    match d.(decl_body), d.(decl_type) with
    | None, tInd ind ui ts =>
      (ind == mkInd kn (target k)) && (ui == u) && (map (lift0 1) ts == indices k)
    | _, _ => false end
  | [] => false end.

Lemma signatureb_sound k Δ U :
  FixShape.strip_prods (m k) (fdty mf k) = Some (Δ,U) ->
  signatureb k Δ = true -> signature mf kn u m target indices k.
Proof.
  intros ht. destruct Δ as [|[na body ty s] Δ]; [discriminate|].
  destruct body; [discriminate|]. destruct ty; try discriminate.
  unfold signatureb. cbn [decl_type decl_body].
  intro h. repeat rw andb_true_iff in h. destruct h as [[hi hu] hx].
  apply eqb_eq in hi, hu, hx. rw hi hu in ht.
  do 5 eexists. split; [exact ht|exact (eq_sym hx)].
Qed.

Definition memberb fuel k (d : B.def Ast.term) :=
  match peel (S d.(B.rarg)) d.(B.dbody),
        FixShape.strip_prods (m k) (fdty mf k),
        FixShape.strip_lambdas (m k) (fdbody mf k) with
  | Some src, Some (Δ,U), Some t =>
    (m k == S d.(B.rarg)) && signatureb k Δ &&
    (if data then FixShape.relprods (m k) (fdty mf k) else FixShape.proprods (m k) (fdty mf k)) &&
    replay fuel (root_marks k) (inputs d) Δ src t U
  | _,_,_ => false end.

Definition blockb fuel := (#|defs| == #|mf|) && every defs (memberb fuel).

Lemma blockb_stable n k :
  ReplayDepth.bound mf <= n -> ReplayDepth.bound mf <= k ->
  blockb n = blockb k.
Proof.
  intros hn hk. unfold blockb. destruct (#|defs| == #|mf|) eqn:len; [|reflexivity].
  apply eqb_eq in len. f_equal. unfold every. apply forallb_ext. intro i.
  destruct (nth_error defs i) as [d|] eqn:hd; [|reflexivity].
  have hi := nth_error_Some_length hd.
  unfold memberb, fdbody. destruct (nth_error mf i) as [e|] eqn:he;
    [|apply nth_error_None in he; lia].
  destruct (peel _ _) as [src|]; [|reflexivity].
  destruct (FixShape.strip_prods _ _) as [[Δ U]|]; [|reflexivity].
  destruct (FixShape.strip_lambdas _ _) as [t|] eqn:ht; [|reflexivity].
  have small := strip_weight _ _ _ ht.
  have body := bound_member _ _ _ he.
  f_equal. apply replay_stable; lia.
Qed.


Lemma blockb_checked g v fuel :
  blockb fuel = true ->
  checked_block Σ g mf v ds defs kn md u 0 (direct_fields g kn md u v)
    (declared_name Σ.1) m target indices data peeled_body.
Proof.
  intros h k d src Δ U hd hs ht.
  have test := every_nth _ _ _ _ (proj2 (proj1 (andb_true_iff _ _) h)) hd.
  unfold memberb in test. rw hs ht in test.
  unfold peeled_body. destruct (FixShape.strip_lambdas _ _) as [t|]; [|discriminate].
  apply andb_true_iff in test as [_ ok].
  refine (replay_sound g v fuel _ _ _ _ _ _ _ _ ok).
  intros [|q] i a b eq; [|discriminate]. injection eq as <- <- <-. repeat split.
Qed.

Lemma blockb_facts fuel :
  blockb fuel = true ->
  #|defs| = #|mf| /\
  (forall k d, nth_error defs k = Some d -> m k = S d.(B.rarg)) /\
  (forall k, k < #|mf| -> signature mf kn u m target indices k) /\
  (forall k, k < #|mf| -> FixShape.strip_lambdas (m k) (fdbody mf k) = Some (peeled_body k)) /\
  (forall k, k < #|mf| -> if data then FixShape.relprods (m k) (fdty mf k)
                           else FixShape.proprods (m k) (fdty mf k)).
Proof.
  intros h. apply andb_true_iff in h as [len all]. apply eqb_eq in len.
  have facts : forall k d, nth_error defs k = Some d ->
    m k = S d.(B.rarg) /\ signature mf kn u m target indices k /\
    FixShape.strip_lambdas (m k) (fdbody mf k) = Some (peeled_body k) /\
    (if data then FixShape.relprods (m k) (fdty mf k) else FixShape.proprods (m k) (fdty mf k)).
  { intros k d hd. have ok := every_nth _ _ _ _ all hd. unfold memberb in ok.
    destruct (peel _ _); [|discriminate].
    destruct (FixShape.strip_prods _ _) as [[Δ U]|] eqn:ht; [|discriminate].
    unfold peeled_body. destruct (FixShape.strip_lambdas _ _); [|discriminate].
    repeat rw andb_true_iff in ok. destruct ok as [[[ar sig] rel] _].
    exact (conj (eqb_eq _ _ ar) (conj (signatureb_sound _ _ _ ht sig) (conj eq_refl rel))). }
  split; [exact len|]. split; [intros k d hd; exact (proj1 (facts _ _ hd))|].
  split; [|split]; intros k bound; rw -len in bound;
    destruct (nth_error defs k) as [d|] eqn:hd;
    try (apply nth_error_None in hd; lia);
    destruct (facts _ _ hd) as [_ [sig [body rel]]]; assumption.
Qed.


End Scoped.

(** From the Lean decision and a successful replay to a unique solution.
    Every entry read during replay belongs to this very [mf]'s typed
    obligations. No semantic branch, field or induction premises remain. *)
Theorem replay_nested
    g (env : guard_environment (cf:=cf) (gc:=gc0) Σ g)
    (finite : check_recursivity_kind (lookup_env Σ.1) kn Finite)
    (declared : declared_minductive Σ.1 kn md)
    i id (member : nth_error md.(ind_bodies) i = Some id)
    (size : #|u| = #|abstract_instance md.(ind_universes)|)
    univs decl retro ctx originals fuel :
  defs = LeanGuard.block originals ->
  @template_recursive_guard lean_template_guard univs decl retro ds false ctx originals = true ->
  (negb (template_structural_fix_guard ds defs) || DirectList.guard #|ctx| ds defs) = true ->
  blockb fuel = true ->
  forall v γ, induction_at Σ u v -> entries Σ g mf v γ ->
    nested_block g v γ mf.
Proof.
  intros view ok nonstruct replayed.
  destruct (blockb_facts fuel replayed) as [len [arity [sigs [body prods]]]].
  have cl := ge_closed Σ g env (mkInd kn i) md id (conj declared member).
  intros v γ hv evidence.
  refine (lean_dependent_block Σ g (ge_ok Σ g env) mf v γ evidence ds defs kn md u
    0 (direct_fields g kn md u v) (declared_name Σ.1) (ic_params _ _ _ cl)
    _ m target indices data sigs len arity univs decl retro ctx originals peeled_body
    view ok nonstruct (blockb_checked _ g v fuel replayed) body prods _).
  - intros j idecl k hj cd hk pv iv x.
    exact (ge_branch Σ g env (mkInd kn j) k md idecl u v pv iv x (conj declared hj) cd hk).
  - intros j idecl k cd hj hk.
    have closed := ge_closed Σ g env (mkInd kn j) md idecl (conj declared hj).
    have ctors := ic_ctors _ _ _ closed.
    exact (proj1 (proj1 (List.Forall_forall _ _) ctors cd (nth_error_In _ _ hk))).
  - exact (direct_induction_at g kn md u v Σ env declared size finite hv).
Qed.

End Replay.

(** Infer the signature and the additional typing obligations from PCUIC.
    A hint supplies only the staged source and a traversal bound. The
    soundness argument works for arbitrary hints, including mismatched
    ones, since replay independently checks the PCUIC body. *)
Record source_hint := {
  hint_decls : template_staged_declarations;
  hint_defs : B.mfixpoint Ast.term;
  hint_depth : nat
}.

Definition nargs (mf : mfixpoint) k :=
  match nth_error mf k with Some d => S d.(rarg) | _ => 0 end.

Definition major_type mf k :=
  match FixShape.strip_prods (nargs mf k) (fdty mf k) with
  | Some (d :: _,_) => d.(decl_type)
  | _ => tRel 0 end.

Definition replay_member mf k :=
  match major_type mf k with tInd ind _ _ => ind.(inductive_ind) | _ => 0 end.
Definition replay_indices mf k :=
  match major_type mf k with tInd _ _ args => map (lift0 1) args | _ => [] end.

(** Only non-variable arguments need a separate typing judgment.
    Replay verifies the whole dependent spine, even for variables. *)
Fixpoint actual_obs Δ (args : list term) (tel : context) :=
  match args,tel with
  | a :: rest,d :: tail =>
    let obs := actual_obs Δ rest (subst_telescope [a] 0 tail) in
    if variableb Δ a d.(decl_type) then obs
    else mk_fix_obligation Δ a d.(decl_type) d.(decl_sort) :: obs
  | _,_ => [] end.

Definition replay_leaf_obs mf Δ t A s :=
  let b := remove_binders #|mf| #|Δ| t in
  if variableb Δ b A && negb (Sort.is_propositional s) then []
  else match decompose_app t with
  | (tRel q,args) =>
    if (#|Δ| <=? q) && (q <? #|Δ| + #|mf|) then
      let k := #|mf| - S (q - #|Δ|) in
      match FixShape.strip_prods (nargs mf k) (fdty mf k) with
      | Some (tel,_) =>
        actual_obs Δ (map aa_arg (drop_args mf #|Δ| args)) (List.rev (lift_context #|Δ| 0 tel))
      | _ => [] end
    else [mk_fix_obligation Δ b A s]
  | _ => [mk_fix_obligation Δ b A s] end.

(** Under an independent term there is no recursive call to justify.
    Ask for its ordinary typing at the expected type as a single unit.
    Keep the existing shortcut for local data variables. *)
Definition nonrecursive_obs (mf : mfixpoint) Δ t A s :=
  let b := remove_binders #|mf| #|Δ| t in
  if variableb Δ b A && negb (Sort.is_propositional s) then []
  else [mk_fix_obligation Δ b A s].

(** Classify only the application spine. The method obligation still
    checks the lifted prefix, including the complete local fixpoint. *)
Definition method_prefix h n head :=
  match head with
  | tRel j => (j <? h) || (h + n <=? j)
  | tConst _ _ | tLambda _ _ _ _ _ _ | tFix _ _ | tProj _ _ _ _ _ | tLetIn _ _ _ _ _ _ | tCase _ _ _ _ => true
  | _ => false end.

Fixpoint replay_branch_obs (mf : mfixpoint) (md : mutual_inductive_body)
    (fuel : nat) (Δ : context) t A s : list fix_obligation :=
  if avoids_binders #|mf| #|Δ| t then nonrecursive_obs mf Δ t A s else
  match fuel,t with
  | S n,tCase ci p (tRel _) bs =>
    match nth_error md.(ind_bodies) ci.(ci_ind).(inductive_ind) with
    | Some id =>
      List.concat (map (fun '(cd,b) =>
        let ext := case_branch_context ci.(ci_ind) md p (map decl_name b.(bcontext)) cd in
        replay_branch_obs mf md n (ext ++ Δ) b.(bbody) (lift0 #|ext| A) s)
        (List.combine id.(ind_ctors) bs))
    | None => [] end
  | S n,tLambda na sA sB U V b =>
      let Δ' := vass na sA (remove_binders #|mf| #|Δ| U) :: Δ in
      let B := remove_binders #|mf| (S #|Δ|) V in
      mk_fix_obligation Δ' B (tSort sB) (Sort.super sB) ::
      replay_branch_obs mf md n Δ' b B sB
  | S n,tApp na sA sB U B f a =>
    match beta_step mf #|Δ| Δ t with
    | Some t' => replay_branch_obs mf md n Δ t' A s
    | None =>
      if method_prefix #|Δ| #|mf| (fst (decompose_app t)) then
        let V := remove_binders #|mf| #|Δ| U in
        let b := method_body mf #|Δ| na sA sB U B f in
        (if avoids_binders #|mf| #|Δ| f then
           [mk_fix_obligation (vass na sA V :: Δ) b (lift0 1 A) s]
         else replay_branch_obs mf md n Δ f (tProd na sA sB V (lift0 1 A))
           (Sort.sort_of_product sA sB)) ++ replay_branch_obs mf md n Δ a V sA
      else replay_leaf_obs mf Δ t A s end
  | _,_ => replay_leaf_obs mf Δ t A s end.

(** If a subterm is independent, its ordinary typing obligation alone
    suffices for replay at every depth. Neither source syntax nor descent
    marks restrict the application of this rule. *)
Lemma replay_branch_obs_nonrecursive mf md fuel Δ t A s :
  avoids_binders #|mf| #|Δ| t = true ->
  replay_branch_obs mf md fuel Δ t A s = nonrecursive_obs mf Δ t A s.
Proof. intro cl. destruct fuel; cbn [replay_branch_obs]; now rw cl. Qed.

Theorem replay_nonrecursive_branch {gc : GuardChecker} Σ mf ds defs kn md u
    m target indices data fuel r ctx Δ src t A s :
  #|ctx| = #|Δ| ->
  avoids_binders #|mf| #|Δ| t = true ->
  Sort.is_propositional s = negb data ->
  incl (replay_branch_obs mf md fuel Δ t A s) (guard_obligations Σ mf) ->
  replay Σ mf ds defs kn md u m target indices data fuel r ctx Δ src t A = true.
Proof.
  intros len cl mode entries. rw (replay_branch_obs_nonrecursive _ _ _ _ _ _ _ cl) in entries.
  have ok : leafb Σ mf data #|Δ| Δ t A = true.
  { unfold nonrecursive_obs in entries. unfold leafb. cbn zeta.
    destruct (variableb Δ (remove_binders #|mf| #|Δ| t) A && negb (Sort.is_propositional s))
      eqn:var.
    - rw mode in var. apply andb_true_iff in var as [var d].
      apply orb_true_iff. right. now rw negb_involutive in d; rw d var.
    - apply orb_true_iff. left. unfold entryb. apply existsb_exists.
      exists (mk_fix_obligation Δ (remove_binders #|mf| #|Δ| t) A s).
      split; [apply entries; now left|]. cbn. now rw mode !eqb_refl. }
  destruct fuel.
  - cbn [replay]. unfold atom. now rw len cl ok.
  - cbn [replay]. now rw len cl ok.
Qed.

Definition member_obs mf md fuel (d : def sort term) :=
  let n := S d.(rarg) in
  match FixShape.strip_prods_s n d.(dtype) d.(dsort), FixShape.strip_lambdas n d.(dbody) with
  | Some (Δ,A,s),Some t => replay_branch_obs mf md fuel Δ t A s
  | _,_ => [] end.

Definition emitted mf md fuel := List.concat (map (member_obs mf md fuel) mf).
Lemma branch_obs_stable mf md n k Δ t A s :
  weight t < n -> weight t < k ->
  replay_branch_obs mf md n Δ t A s = replay_branch_obs mf md k Δ t A s.
Proof.
  induction n as [|n ih] in k, Δ, t, A, s |- *; [lia|].
  destruct k as [|k]; [lia|]. intros hn hk.
  cbn [replay_branch_obs]. destruct (avoids_binders #|mf| _ _); [reflexivity|].
  destruct t; try reflexivity.
  - cbn zeta.
    f_equal. apply ih; cbn [weight] in hn,hk; lia.
  - cbn [replay_branch_obs].
    destruct (beta_step _ _ _ _) as [t'|] eqn:step.
    + have h := beta_weight _ _ _ _ _ step. apply ih; lia.
    + destruct (method_prefix _ _ _); [|reflexivity]. f_equal.
      * destruct (avoids_binders #|mf| _ _); [reflexivity|]. apply ih; cbn [weight] in hn,hk; lia.
      * apply ih; cbn [weight] in hn,hk; lia.
  - match goal with |- context [tCase _ _ ?c _] => destruct c end; try reflexivity.
    cbn [replay_branch_obs]. destruct (nth_error _ _); [|reflexivity].
    f_equal. apply List.map_ext_in. intros [cd b] hb.
    apply List.in_combine_r in hb. apply In_nth_error in hb as [i hi].
    have lt := nth_error_size (fun b => weight b.(bbody)) hi.
    cbn [weight] in hn,hk. apply ih; lia.
Qed.

Lemma emitted_stable mf md n k :
  ReplayDepth.bound mf <= n -> ReplayDepth.bound mf <= k ->
  emitted mf md n = emitted mf md k.
Proof.
  intros hn hk. unfold emitted. f_equal. apply List.map_ext_in. intros d hd.
  apply In_nth_error in hd as [i hi]. have lt := bound_member _ _ _ hi.
  unfold member_obs. cbn zeta.
  destruct (FixShape.strip_prods_s _ _ _) as [[[Δ A] s]|]; [|reflexivity].
  destruct (FixShape.strip_lambdas _ _) as [t|] eqn:ht; [|reflexivity].
  have small := strip_weight _ _ _ ht.
  apply branch_obs_stable; lia.
Qed.


Definition replay_data (Σ : global_env_ext) mf :=
  match major_type mf 0 with
  | tInd ind u _ =>
    match lookup_env Σ.1 ind.(inductive_mind) with
    | Some (InductiveDecl md) => Some (ind.(inductive_mind),md,u)
    | _ => None end
  | _ => None end.

Definition hints := global_env_ext -> mfixpoint -> option source_hint.
Definition replay_obligations (find : hints) Σ mf :=
  match find Σ mf, replay_data Σ mf with
  | Some h, Some (_,md,_) => emitted mf md h.(hint_depth)
  | _,_ => FixShape.fix_obligation_list Σ.1 mf end.

Definition alignmentb {gc : GuardChecker} (Σ : global_env_ext) (Γ : context) mf h kn md u :=
  let ds := h.(hint_decls) in
  let defs := LeanGuard.block h.(hint_defs) in
  (negb (template_structural_fix_guard ds defs) || DirectList.guard #|trans_local Γ| ds defs) &&
  (0 <? #|md.(ind_bodies)|) && (#|u| == #|abstract_instance md.(ind_universes)|) &&
  blockb Σ mf ds defs kn md u (nargs mf) (replay_member mf) (replay_indices mf)
    (FixShape.relprods (nargs mf 0) (fdty mf 0)) h.(hint_depth).

Definition replay_check {gc : GuardChecker} (Σ : global_env_ext) Γ mf h kn md u :=
  @template_recursive_guard lean_template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge)
    h.(hint_decls) false (trans_local Γ) h.(hint_defs) &&
  alignmentb Σ Γ mf h kn md u.

(** [blockb] reads only the obligation projection. *)
Definition with_obs (obs : global_env_ext -> mfixpoint -> list fix_obligation) : GuardChecker :=
  {| guard := fun _ _ _ _ => False; guard_obligations := obs;
     guard_depth := fun _ _ => 0 |}.

Definition replay_guardb (find : hints) (Σ : global_env_ext) Γ mf :=
  match find Σ mf, replay_data Σ mf with
  | Some h, Some (kn,md,u) => @replay_check (with_obs (replay_obligations find)) Σ Γ mf h kn md u
  | _,_ => GuardDef.structural_guard Fix Σ.1 mf end.

Definition replay_guard (find : hints) : GuardChecker :=
  {| guard := fun b Σ Γ mf =>
       match b with Fix => replay_guardb find Σ Γ mf = true | CoFix => False end;
     guard_obligations := replay_obligations find;
     guard_depth := fun _ d => MetaRocq.PCUIC.PCUICGuardDepth.def_depth d |}.


Lemma replay_data_declared Σ mf kn md u :
  replay_data Σ mf = Some (kn,md,u) -> declared_minductive Σ.1 kn md.
Proof.
  unfold replay_data. destruct (major_type mf 0); try discriminate.
  match goal with |- context [lookup_env ?e ?k] =>
    destruct (lookup_env e k) as [[|decl]|] eqn:look; try discriminate end.
  intros h. injection h as <- <- <-. exact (lookup_global_Some_if_In _ _ _ look).
Qed.

(** On completed declarations, recover the source directly by the erasure
    used in [TemplateGuardCoincide]. Structural blocks keep their ordinary
    guard and obligations. The bound controls how far to split cases. *)
Definition erased_hint ds fuel mf : source_hint :=
  {| hint_decls := ds; hint_defs := map template_erased_definition mf; hint_depth := fuel |}.

(** The checker can be inside an inductive declaration with pending
    arities. Use its actual stage in that case. No agreement between a
    pending declaration and a completed translation is assumed. *)
(** The view may pass the structural test only after contracting a
    recursor rule. Keep the structural route only when the original
    annotated block also passes it. Otherwise require a descent scan
    of the view in [alignmentb] and replay on the original bodies. *)
Definition select_hint (Σ : global_env_ext) depth ds mf :=
  let h := erased_hint ds depth mf in
  if template_structural_fix_guard ds (LeanGuard.block h.(hint_defs)) &&
      GuardDef.structural_guard Fix Σ.1 mf
  then None else Some h.

Definition from_stages (depth : nat)
    (stage : global_env_ext -> option template_staged_declarations) : hints :=
  fun Σ mf => match stage Σ with
              | Some ds => select_hint Σ depth ds mf
              | None => None end.

Definition completed_stage (Σ : global_env_ext) :=
  option_map stage_completed (trans_global_decls Σ.1.(declarations)).

Definition from_erasure (depth : nat) := from_stages depth completed_stage.

(** The bound is computed from the annotated block, before selecting
    the route. The structural route keeps its original obligations. *)
Definition bounded_stages stage : hints :=
  fun Σ mf => from_stages (ReplayDepth.bound mf) stage Σ mf.

Lemma bounded_obligations stage Σ mf n :
  ReplayDepth.bound mf <= n ->
  replay_obligations (bounded_stages stage) Σ mf =
  replay_obligations (from_stages n stage) Σ mf.
Proof.
  intro le. unfold replay_obligations, bounded_stages, from_stages.
  destruct (stage Σ) as [ds|]; [|reflexivity].
  unfold select_hint. cbn [erased_hint hint_defs].
  destruct (_ && _); [reflexivity|].
  destruct (replay_data Σ mf) as [[[kn md] u]|]; [|reflexivity].
  apply emitted_stable; [apply Nat.le_refl|assumption].
Qed.

Section StagedReplay.
Context {cf : checker_flags}
  (stage : global_env_ext -> option template_staged_declarations).
Let find := bounded_stages stage.
Local Instance staged_guard : GuardChecker := replay_guard find.

(** Vary the traversal depth while reading exactly the obligations of
    the chosen guard. [bounded_obligations] shows that a larger depth
    would generate the same list. *)
Definition alignment_at (Σ : global_env_ext) Γ mf depth :=
  match from_stages depth stage Σ mf, replay_data Σ mf with
  | Some h, Some (kn,md,u) =>
    @alignmentb (with_obs (replay_obligations find)) Σ Γ mf h kn md u
  | _,_ => GuardDef.structural_guard Fix Σ.1 mf end.

Lemma alignment_bound Σ Γ mf n :
  ReplayDepth.bound mf <= n ->
  alignment_at Σ Γ mf (ReplayDepth.bound mf) = alignment_at Σ Γ mf n.
Proof.
  intro le. unfold alignment_at, from_stages.
  destruct (stage Σ) as [ds|]; [|reflexivity].
  unfold select_hint. cbn [erased_hint hint_defs].
  destruct (_ && _); [reflexivity|].
  destruct (replay_data Σ mf) as [[[kn md] u]|]; [|reflexivity].
  unfold alignmentb. cbn [erased_hint hint_depth hint_defs hint_decls].
  f_equal. apply blockb_stable; [apply Nat.le_refl|assumption].
Qed.

(** The supplemental decision has no external depth or fuel input. *)
Definition supplemental (Σ : global_env_ext) Γ mf :=
  let obs := replay_obligations find Σ mf in
  alignment_at Σ Γ mf (ReplayDepth.bound mf) && wf_fixpoint Σ.1 mf &&
    ReplayObligations.obligations Σ (ReplayObligations.budget obs) Γ obs.

Lemma supplemental_spec Σ Γ mf :
  supplemental Σ Γ mf = true <->
  exists n fuel, ReplayDepth.bound mf <= n /\
    alignment_at Σ Γ mf n = true /\ wf_fixpoint Σ mf /\
    ReplayObligations.obligations Σ fuel Γ (replay_obligations (from_stages n stage) Σ mf) = true.
Proof.
  unfold supplemental. cbn zeta.
  rw andb_true_iff andb_true_iff ReplayObligations.budget_spec.
  split.
  - intros [[a shape] [fuel ok]]. exists (ReplayDepth.bound mf), fuel.
    split; [apply Nat.le_refl|]. split; [exact a|]. split; [exact shape|].
    unfold find in ok. now rw -(bounded_obligations _ _ _ _ (Nat.le_refl _)).
  - intros [n [fuel [le [a [shape obs]]]]].
    rw (alignment_bound _ _ _ _ le). split; [exact (conj a shape)|].
    exists fuel. unfold find. now rw (bounded_obligations _ _ _ _ le).
Qed.

Lemma staged_guard_iff (Σ : global_env_ext) ds Γ mf :
  stage Σ = Some ds ->
  @template_recursive_guard lean_template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge)
    ds false (trans_local Γ) (map template_erased_definition mf) = true ->
  (fix_guard Σ Γ mf <-> alignment_at Σ Γ mf (ReplayDepth.bound mf) = true).
Proof.
  intros at_stage accepted.
  change (replay_guardb find Σ Γ mf = true <->
    match find Σ mf, replay_data Σ mf with
    | Some h, Some (kn,md,u) => @alignmentb (with_obs (replay_obligations find)) Σ Γ mf h kn md u
    | _,_ => GuardDef.structural_guard Fix Σ.1 mf end = true).
  unfold replay_guardb.
  destruct (find Σ mf) as [h|] eqn:chosen; [|reflexivity].
  destruct (replay_data Σ mf) as [[[kn md] u]|]; [|reflexivity].
  unfold find, bounded_stages, from_stages in chosen. rw at_stage in chosen.
  unfold select_hint in chosen. cbn zeta in chosen.
  destruct (_ && _) in chosen; [discriminate|].
  injection chosen as <-. unfold replay_check. rw andb_true_iff.
  split; [intros [_ a]; exact a|intro a; exact (conj accepted a)].
Qed.

(** The guard on the direct view and PCUIC replay agree exactly when
    every Template success passes alignment. Both routes are covered,
    including structural success after instantiating a recursor rule. *)
Theorem lean_replay_view_iff (Σ : global_env_ext) ds Γ source mf kn md u
    (at_stage : stage Σ = Some ds)
    (readback : template_guard_view Σ ds source = map template_erased_definition mf)
    (uniform : template_fix_relevance_uniform (LeanGuard.block (template_guard_view Σ ds source)) = true)
    (major : replay_data Σ mf = Some (kn,md,u))
    (shape : TemplateRecursiveWellformed.direct_wf_fixpoint ds (template_guard_view Σ ds source) = true) :
  fix_guard Σ Γ mf <->
  @template_guard lean_template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge)
    ds false (trans_local Γ) (template_guard_view Σ ds source) = true /\
  alignment_at Σ Γ mf (ReplayDepth.bound mf) = true.
Proof.
  rw readback. rw readback in uniform. rw readback in shape.
  change (fix_guard Σ Γ mf) with (replay_guardb (bounded_stages stage) Σ Γ mf = true).
  unfold replay_guardb, alignment_at, bounded_stages, from_stages, select_hint.
  rw at_stage major. cbn [erased_hint hint_defs].
  destruct (_ && _) eqn:route.
  - destruct (andb_prop _ _ route) as [direct _].
    cbn [template_guard lean_template_guard list_template_guard].
    unfold list_guard_route. rw uniform direct.
    split; [intro h; exact (conj eq_refl h)|intros [_ h]; exact h].
  - unfold replay_check, template_recursive_guard.
    cbn [erased_hint hint_defs hint_decls]. rw shape andb_true_r.
    exact (andb_true_iff _ _).
Qed.

Corollary lean_replay_guard_view_iff (Σ : global_env_ext) ds Γ source mf kn md u
    (at_stage : stage Σ = Some ds)
    (readback : template_guard_view Σ ds source = map template_erased_definition mf)
    (uniform : template_fix_relevance_uniform (LeanGuard.block (template_guard_view Σ ds source)) = true)
    (major : replay_data Σ mf = Some (kn,md,u))
    (shape : TemplateRecursiveWellformed.direct_wf_fixpoint ds (template_guard_view Σ ds source) = true)
    (aligned : alignment_at Σ Γ mf (ReplayDepth.bound mf) = true) :
  @template_guard lean_template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge)
    ds false (trans_local Γ) (template_guard_view Σ ds source) = true <->
  fix_guard Σ Γ mf.
Proof.
  rw (lean_replay_view_iff _ _ _ _ _ _ _ _ at_stage readback uniform major shape).
  tauto.
Qed.

Lemma staged_replay_sound (Σ : global_env_ext) ds Γ mf :
  stage Σ = Some ds ->
  @template_recursive_guard lean_template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge)
    ds false (trans_local Γ) (map template_erased_definition mf) = true ->
  supplemental Σ Γ mf = true ->
  wf_local Σ Γ ->
  fix_guard Σ Γ mf /\ wf_fixpoint Σ mf /\
    ∥ All (on_obligation (typing Σ) Γ) (guard_obligations Σ mf) ∥.
Proof.
  intros at_stage accepted checks wfΓ.
  unfold supplemental in checks. apply andb_true_iff in checks as [h obs].
  apply andb_true_iff in h as [aligned shape].
  split; [exact (proj2 (staged_guard_iff Σ ds Γ mf at_stage accepted) aligned)|].
  split; [exact shape|]. constructor.
  exact (ReplayObligations.obligations_sound Σ _ Γ _ wfΓ obs).
Qed.

(** Derive a PCUIC typing judgment without choosing either fuel or
    decomposing the guard route. [type_Fix] takes unsquashed obligations,
    which we reconstruct from the very same boolean evidence. *)
Theorem staged_replay_fix (Σ : global_env_ext) ds Γ mf i d :
  stage Σ = Some ds ->
  @template_recursive_guard lean_template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge)
    ds false (trans_local Γ) (map template_erased_definition mf) = true ->
  supplemental Σ Γ mf = true ->
  wf_local Σ Γ -> nth_error mf i = Some d ->
  All_def_type_c (typing Σ) Γ mf ->
  All_def_body_c (typing Σ) (fix_context mf) Γ mf ->
  All (fun ob => Σ ⨾ Γ ,,, fix_context mf ,,, ob_ctx ob ⊢ ob_term ob : ob_type ob)
    (domain_obligations Σ mf) ->
  Σ ⨾ Γ ⊢ tFix mf i : d.(dtype).
Proof.
  intros at_stage accepted checks wfΓ idx ty bd doms.
  have cert := staged_replay_sound Σ ds Γ mf at_stage accepted checks wfΓ.
  unfold supplemental in checks. apply andb_true_iff in checks as [_ obs].
  exact (ReplayObligations.checked_fix Σ _ Γ mf i d wfΓ (proj1 cert) idx ty bd
    (proj1 (proj2 cert)) obs doms).
Qed.

(** Use the ordinary typing of the bodies to revisit matches under the
    induction hypotheses. As in [staged_replay_fix], the conclusion is
    an unsquashed typing derivation. *)
Theorem staged_replay_fix_cases (Σ : global_env_ext) ds Γ mf i d :
  stage Σ = Some ds ->
  @template_recursive_guard lean_template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge)
    ds false (trans_local Γ) (map template_erased_definition mf) = true ->
  alignment_at Σ Γ mf (ReplayDepth.bound mf) = true ->
  wf_fixpoint Σ mf ->
  ReplayCases.remaining Σ Γ mf (guard_obligations Σ mf) = [] ->
  wf_local Σ Γ -> nth_error mf i = Some d ->
  All_def_type_c (typing Σ) Γ mf ->
  All_def_body_c (typing Σ) (fix_context mf) Γ mf ->
  All (fun ob => Σ ⨾ Γ ,,, fix_context mf ,,, ob_ctx ob ⊢ ob_term ob : ob_type ob)
    (domain_obligations Σ mf) ->
  Σ ⨾ Γ ⊢ tFix mf i : d.(dtype).
Proof.
  intros at_stage accepted aligned shape done wfΓ idx ty bd doms.
  apply (type_Fix _ _ _ _ d wfΓ (proj2 (staged_guard_iff Σ ds Γ mf at_stage accepted)
    aligned) idx ty bd shape); [|exact doms].
  apply (ReplayCases.complete Σ Γ mf _ wfΓ (All_def_body_of_c bd)).
  rw done. constructor.
Qed.

(** A sufficient condition for automatic replay. It need not hold even
    on a typed block. A branch obligation can itself contain a case. *)
Definition covers_stage (Σ : global_env_ext) ds :=
  forall Γ mf, wf_local Σ Γ ->
    All (on_def_type (lift_typing1 (typing Σ)) Γ) mf ->
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context mf) Γ) mf ->
    @template_recursive_guard lean_template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge)
      ds false (trans_local Γ) (map template_erased_definition mf) = true ->
    supplemental Σ Γ mf = true.

Theorem lean_guard_spec (Σ : global_env_ext) ds :
  stage Σ = Some ds -> covers_stage Σ ds ->
  direct_recursive_guard_strong (Σ := Σ)
    (@template_recursive_guard lean_template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds).
Proof.
  intros at_stage covered co Γ mf wfΓ types bodies ok.
  destruct co; [discriminate|].
  exact (staged_replay_sound Σ ds Γ mf at_stage ok (covered Γ mf wfΓ types bodies ok) wfΓ).
Qed.
(** Exact criterion for this PCUIC guard. Only obligations which the
    syntax-directed checker could not type still need a separate proof. *)
Definition stage_requirements (Σ : global_env_ext) ds :=
  forall Γ mf, wf_local Σ Γ ->
    All (on_def_type (lift_typing1 (typing Σ)) Γ) mf ->
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context mf) Γ) mf ->
    @template_recursive_guard lean_template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge)
      ds false (trans_local Γ) (map template_erased_definition mf) = true ->
    alignment_at Σ Γ mf (ReplayDepth.bound mf) = true /\ wf_fixpoint Σ mf /\
    ∥ All (on_obligation (typing Σ) Γ)
        (ReplayCases.remaining Σ Γ mf (guard_obligations Σ mf)) ∥.

Theorem lean_guard_spec_iff (Σ : global_env_ext) ds :
  stage Σ = Some ds ->
  (direct_recursive_guard_strong (Σ := Σ)
    (@template_recursive_guard lean_template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds)
   <-> stage_requirements Σ ds).
Proof.
  intro at_stage. split.
  - intros spec Γ mf wfΓ types bodies ok.
    destruct (spec false Γ mf wfΓ types bodies ok) as [gd [shape [obs]]].
    split; [exact (proj1 (staged_guard_iff Σ ds Γ mf at_stage ok) gd)|].
    split; [exact shape|]. constructor.
    exact (ReplayCases.remaining_of_all Σ Γ mf _ obs).
  - intros req co Γ mf wfΓ types bodies ok.
    destruct co; [discriminate|].
    destruct (req Γ mf wfΓ types bodies ok) as [a [shape [obs]]].
    split; [exact (proj2 (staged_guard_iff Σ ds Γ mf at_stage ok) a)|].
    split; [exact shape|]. constructor.
    exact (ReplayCases.complete Σ Γ mf _ wfΓ bodies obs).
Qed.
End StagedReplay.
(** What remains to check on the annotated block once the executable
    guard has accepted. This function never calls the source guard. *)
Definition erased_alignment fuel Σ Γ mf ds kn md u :=
  @alignmentb (with_obs (replay_obligations (from_erasure fuel))) Σ Γ mf
    (erased_hint ds fuel mf) kn md u.

Lemma erased_replay_iff fuel Σ Γ mf raw kn md u :
  trans_global_decls Σ.1.(declarations) = Some raw ->
  let ds := stage_completed raw in
  let defs := map template_erased_definition mf in
  template_structural_fix_guard ds (LeanGuard.block defs) = false ->
  replay_data Σ mf = Some (kn,md,u) ->
  (@fix_guard (replay_guard (from_erasure fuel)) Σ Γ mf <->
   @template_recursive_guard lean_template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge)
     ds false (trans_local Γ) defs = true /\
   erased_alignment fuel Σ Γ mf ds kn md u = true).
Proof.
  intros translated ds defs path report. unfold fix_guard. cbn [replay_guard guard].
  have found : from_erasure fuel Σ mf = Some (erased_hint ds fuel mf).
  { unfold from_erasure, from_stages, completed_stage. rw translated.
    change (select_hint Σ fuel ds mf = Some (erased_hint ds fuel mf)). unfold select_hint.
    change (template_structural_fix_guard ds
      (LeanGuard.block (erased_hint ds fuel mf).(hint_defs)) = false) in path.
    cbn zeta. now rw path. }
  unfold replay_guardb. rw report found. unfold replay_check. apply andb_true_iff.
Qed.

Lemma erased_replay_accepts_source fuel Σ Γ mf raw kn md u :
  trans_global_decls Σ.1.(declarations) = Some raw ->
  let ds := stage_completed raw in
  let defs := map template_erased_definition mf in
  template_structural_fix_guard ds (LeanGuard.block defs) = false ->
  replay_data Σ mf = Some (kn,md,u) ->
  @fix_guard (replay_guard (from_erasure fuel)) Σ Γ mf ->
  @template_recursive_guard lean_template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge)
    ds false (trans_local Γ) defs = true.
Proof.
  intros translated ds defs path report h.
  exact (proj1 (proj1 (erased_replay_iff fuel Σ Γ mf raw kn md u translated path report) h)).
Qed.

Section ErasedTyping.
Context {cf : checker_flags} (depth : nat).
Local Instance erased_guard : GuardChecker := replay_guard (from_erasure depth).

(** For completed declarations on the nested route, derive [type_Fix]
    with computed alignment and typing checks. No premise supplies the
    typing judgments for the auxiliary closed terms. *)
Theorem erased_replay_fix fuel (Σ : global_env_ext) Γ mf raw kn md u i d :
  trans_global_decls Σ.1.(declarations) = Some raw ->
  let ds := stage_completed raw in
  let defs := map template_erased_definition mf in
  template_structural_fix_guard ds (LeanGuard.block defs) = false ->
  replay_data Σ mf = Some (kn,md,u) ->
  @template_recursive_guard lean_template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge)
    ds false (trans_local Γ) defs = true ->
  erased_alignment depth Σ Γ mf ds kn md u = true ->
  ReplayObligations.obligations Σ fuel Γ (replay_obligations (from_erasure depth) Σ mf) = true ->
  wf_local Σ Γ -> nth_error mf i = Some d ->
  All_def_type_c (typing Σ) Γ mf ->
  All_def_body_c (typing Σ) (fix_context mf) Γ mf -> wf_fixpoint Σ mf ->
  All (fun ob => Σ ⨾ Γ ,,, fix_context mf ,,, ob_ctx ob ⊢ ob_term ob : ob_type ob)
    (domain_obligations Σ mf) ->
  Σ ⨾ Γ ⊢ tFix mf i : d.(dtype).
Proof.
  intros tr ds defs path report src align obs wfΓ idx ty bd shape doms.
  exact (ReplayObligations.checked_fix Σ fuel Γ mf i d wfΓ
    (proj2 (erased_replay_iff depth Σ Γ mf raw kn md u tr path report) (conj src align))
    idx ty bd shape obs doms).
Qed.
End ErasedTyping.

(** The major argument read by replay is the one read by the kernel.
    The kernel may keep peeling products and lets after this argument. *)
Local Lemma replay_major d rest ind u args :
  major_type (d :: rest) 0 = tInd ind u args ->
  check_one_fix d = Some ind.(inductive_mind).
Proof.
  unfold major_type, nargs, fdty. cbn [nth_error].
  destruct (FixShape.strip_prods (S d.(rarg)) d.(dtype)) as [[[|arg Δ] T]|] eqn:e;
    try discriminate.
  intros h. have hass := strip_prods_ass _ _ _ _ e.
  have len := strip_prods_length _ _ _ _ e. cbn in len.
  have dec := strip_prods_decompose_up _ _ _ _ [] e.
  rw (decompose_prod_assum_up_ctx (_ ++ [])) in dec.
  destruct d as [na ty b r]. cbn in len. unfold check_one_fix. cbn in dec |- *. rw dec.
  destruct (decompose_prod_assum_up [] T) as [c' t'].
  rw /app_context smash_context_app app_nil_r (smash_context_assumptions _ _ hass).
  rw List.rev_app_distr. cbn [List.rev].
  rw -app_assoc nth_error_app2; [rw List.length_rev; lia|].
  rw List.length_rev. replace (r - #|Δ|) with 0 by lia.
  cbn. rw h. destruct ind. reflexivity.
Qed.

(** The checker uses the first member's declaration. Kernel shape
    already ensures that all other inductive majors use that key. *)
Local Lemma common_major (Σ : global_env_ext) mf kn md u k ind ui args :
  wf_fixpoint Σ mf -> replay_data Σ mf = Some (kn,md,u) ->
  major_type mf k = tInd ind ui args -> ind.(inductive_mind) = kn.
Proof.
  intros wf. unfold replay_data.
  destruct (major_type mf 0) eqn:first; try discriminate.
  match goal with |- context [lookup_env ?e ?key] =>
    destruct (lookup_env e key) as [[|decl]|]; try discriminate end.
  intros found other. injection found as <- <- <-.
  destruct mf as [|d rest]; [discriminate|].
  have head := replay_major _ _ _ _ _ first.
  unfold wf_fixpoint, wf_fixpoint_gen in wf. apply andb_prop in wf as [_ wf].
  cbn [map map_option_out] in wf. rw head in wf.
  destruct (map_option_out (map check_one_fix rest)) as [ks|] eqn:kspec; [|discriminate].
  apply andb_prop in wf as [wf _]. apply andb_prop in wf as [same _].
  destruct k as [|k]; [congruence|].
  unfold major_type, nargs, fdty in other. cbn [nth_error] in other.
  destruct (nth_error rest k) as [e|] eqn:nth; [|discriminate].
  have key := replay_major e [] ind ui args other.
  destruct (All2_nth_error_Some k e (map_option_out_map_Some _ _ _ kspec) nth)
    as [key' [lookup match_key]].
  have test := proj1 (forallb_forall _ _) same key' (nth_error_In _ _ lookup).
  apply eqb_eq in test. congruence.
Qed.

Local Lemma peel_view n t b :
  FixShape.strip_lambdas n t = Some b ->
  peel n (LeanGuard.view 0 (PCUICToTemplate.trans t)) = Some (LeanGuard.view n (PCUICToTemplate.trans b)).
Proof.
  replace (LeanGuard.view n (PCUICToTemplate.trans b)) with (LeanGuard.view (n + 0) (PCUICToTemplate.trans b))
    by now rw Nat.add_0_r.
  generalize 0 as h. induction n as [|n ih] in t |- *; intros h ht.
  - injection ht as ->. reflexivity.
  - destruct t; try discriminate. cbn [PCUICToTemplate.trans LeanGuard.view peel].
    replace (S n + h) with (n + S h) by lia. apply ih. exact ht.
Qed.

Local Lemma stripped_mode n t s (data : bool) :
  (if data then FixShape.relprods (S n) t else FixShape.proprods (S n) t) = true ->
  exists Δ A z, FixShape.strip_prods_s (S n) t s = Some (Δ,A,z) /\
    Sort.is_propositional z = negb data.
Proof.
  induction n as [|n ih] in t, s, data |- *; destruct data;
    cbn [FixShape.relprods FixShape.proprods FixShape.strip_prods_s];
    destruct (strip_up t); try discriminate; intros ok; apply andb_prop in ok as [mode rest].
  - do 3 eexists. split; [reflexivity|now apply negb_true_iff].
  - do 3 eexists. split; [reflexivity|exact mode].
  - destruct (ih _ sB true rest) as [Δ [A [z [shape prop]]]].
    cbn [FixShape.strip_prods_s] in shape. rw shape. do 3 eexists. split; [reflexivity|exact prop].
  - destruct (ih _ sB false rest) as [Δ [A [z [shape prop]]]].
    cbn [FixShape.strip_prods_s] in shape. rw shape. do 3 eexists. split; [reflexivity|exact prop].
Qed.

Local Lemma avoids_stripped n t b count :
  FixShape.strip_lambdas n t = Some b ->
  avoids_binders count 0 t = true -> avoids_binders count n b = true.
Proof.
  intros shape. rw !avoids_binders_iff_lift. intros [r ->].
  replace n with (n + 0) by lia.
  revert shape. generalize 0 as h.
  induction n as [|n ih] in r |- *; intros h shape.
  - injection shape as <-. now exists r.
  - destruct r; try discriminate. replace (S n + h) with (n + S h) by lia. eapply ih. exact shape.
Qed.

(** After reading the signature, only the visitor on the residual
    body remains. The source and target binders are peeled in lockstep. *)
Definition body_replay {gc : GuardChecker} (Σ : global_env_ext) mf ds kn md u
    data fuel k (d : def sort term) : Prop :=
  forall Δ A t,
    FixShape.strip_prods (S d.(rarg)) d.(dtype) = Some (Δ,A) ->
    FixShape.strip_lambdas (S d.(rarg)) d.(dbody) = Some t ->
    replay Σ mf ds (LeanGuard.block (map template_erased_definition mf)) kn md u
      (nargs mf) (replay_member mf) (replay_indices mf) data fuel
      (root_marks (replay_member mf) (replay_indices mf) k)
      (inputs (B.map_def (@Datatypes.id Ast.term) (LeanGuard.view 0) (template_erased_definition d)))
      Δ (LeanGuard.view (S d.(rarg)) (PCUICToTemplate.trans t)) t A = true.

(** For an independent body the ordinary obligation is generated by
    [member_obs]. No additional assumption on entries or descent is needed. *)
Local Lemma member_replay_iff {gc : GuardChecker} (Σ : global_env_ext) mf ds kn md u
    (data : bool) fuel k d ind args b
    (shape : wf_fixpoint Σ mf) (look : replay_data Σ mf = Some (kn,md,u))
    (obs : guard_obligations Σ mf = emitted mf md fuel)
    (nth : nth_error mf k = Some d)
    (major : major_type mf k = tInd ind u args)
    (mode : (if data then FixShape.relprods (S d.(rarg)) d.(dtype)
             else FixShape.proprods (S d.(rarg)) d.(dtype)) = true)
    (body : FixShape.strip_lambdas (S d.(rarg)) d.(dbody) = Some b)
    (skip : bool) (visible : skip = true -> avoids_binders #|mf| 0 d.(dbody) = true) :
  memberb Σ mf ds (LeanGuard.block (map template_erased_definition mf)) kn md u
    (nargs mf) (replay_member mf) (replay_indices mf) data fuel k
    (B.map_def (@Datatypes.id Ast.term) (LeanGuard.view 0) (template_erased_definition d)) = true <->
  (skip = false ->
   body_replay Σ mf ds kn md u data fuel k d).
Proof.
  have key := common_major _ _ _ _ _ _ _ _ _ shape look major.
  destruct (stripped_mode _ _ d.(dsort) _ mode) as [Δ [A [z [p sortz]]]].
  have prod := strip_prods_s_strip _ _ _ _ _ _ p.
  have len := strip_prods_length _ _ _ _ prod.
  have sig : signatureb kn u (replay_member mf) (replay_indices mf) k Δ = true.
  { unfold signatureb, replay_member, replay_indices. rw major.
    unfold major_type, nargs, fdty in major. rw nth prod in major.
    destruct Δ as [|a Δ]; [discriminate|].
    have ass := strip_prods_ass _ _ _ _ prod. inversion ass as [|? ? empty _].
    rw empty major. destruct ind. cbn in key |- *. subst kn. now rw !eqb_refl. }
  unfold memberb. cbn [B.map_def B.rarg B.dbody template_erased_definition].
  have arity : nargs mf k = S d.(rarg) by (unfold nargs; now rw nth).
  have ty : fdty mf k = d.(dtype) by (unfold fdty; now rw nth).
  have tm : fdbody mf k = d.(dbody) by (unfold fdbody; now rw nth).
  rw arity ty tm (peel_view _ _ _ body) prod body sig mode eqb_refl.
  split.
  - intros yes _ Δ' A' t' ts bs. rw prod in ts. rw body in bs.
    injection ts as <- <-. injection bs as <-. exact yes.
  - intro visit. destruct skip eqn:absent.
    2: exact (visit eq_refl _ _ _ prod body).
    have free := visible eq_refl.
    eapply replay_nonrecursive_branch with (s := z).
    + unfold inputs, major_arguments. rw List.length_rev length_app repeat_length len. cbn. lia.
    + rw len. exact (avoids_stripped _ _ _ _ body free).
    + exact sortz.
    + rw obs. intros o entry. apply in_concat.
      exists (member_obs mf md fuel d). split; [apply in_map; exact (nth_error_In _ _ nth)|].
      unfold member_obs. now rw p body.
Qed.

(** Any subset of the independent members can be skipped. Choosing the
    exact annotated independence test imposes no extra restriction. *)
Theorem alignment_on_iff stage (Σ : global_env_ext) ds Γ mf kn md u
    (at_stage : stage Σ = Some ds)
    (shape : wf_fixpoint Σ mf)
    (look : replay_data Σ mf = Some (kn,md,u))
    (nonempty : 0 < #|md.(ind_bodies)|)
    (arity : #|u| = #|abstract_instance md.(ind_universes)|)
    (path : template_structural_fix_guard ds
       (LeanGuard.block (map template_erased_definition mf)) = false \/
       DirectList.guard #|trans_local Γ| ds
         (LeanGuard.block (map template_erased_definition mf)) = true)
    (skip : def sort term -> bool)
    (visible : forall (k : nat) d, nth_error mf k = Some d -> skip d = true ->
       avoids_binders #|mf| 0 d.(dbody) = true)
    (members : forall k d, nth_error mf k = Some d ->
       (exists ind args, major_type mf k = tInd ind u args) /\
       (if FixShape.relprods (nargs mf 0) (fdty mf 0)
        then FixShape.relprods (S d.(rarg)) d.(dtype)
        else FixShape.proprods (S d.(rarg)) d.(dtype)) = true /\
       (exists b, FixShape.strip_lambdas (S d.(rarg)) d.(dbody) = Some b)) :
  alignment_at stage Σ Γ mf (ReplayDepth.bound mf) = true <->
  (template_structural_fix_guard ds (LeanGuard.block (map template_erased_definition mf)) &&
   GuardDef.structural_guard Fix Σ.1 mf) = true \/
  (forall k d, nth_error mf k = Some d ->
     skip d = false ->
     @body_replay (with_obs (replay_obligations (bounded_stages stage))) Σ mf ds kn md u
       (FixShape.relprods (nargs mf 0) (fdty mf 0)) (ReplayDepth.bound mf) k d).
Proof.
  unfold alignment_at, from_stages. rw at_stage look.
  unfold select_hint. cbn [erased_hint hint_defs].
  destruct (_ && _) eqn:route.
  - split; [intros _; now left|intros _; exact (proj2 (andb_prop _ _ route))].
  - have obs : replay_obligations (bounded_stages stage) Σ mf =
        emitted mf md (ReplayDepth.bound mf).
    { unfold replay_obligations, bounded_stages, from_stages.
      rw at_stage look. unfold select_hint. cbn [erased_hint hint_defs]. now rw route. }
    have member := fun k d (nth : nth_error mf k = Some d) ind args b major mode body =>
      @member_replay_iff (with_obs (replay_obligations (bounded_stages stage)))
        Σ mf ds kn md u (FixShape.relprods (nargs mf 0) (fdty mf 0))
        (ReplayDepth.bound mf) k d ind args b shape look obs nth major mode body
        (skip d) (visible k d nth).
    unfold alignmentb. cbn [erased_hint hint_defs hint_decls hint_depth].
    repeat rw andb_true_iff. split.
    + intros [_ [_ all]]. right. intros k d nth.
      destruct (members k d nth) as [[ind [args major]] [mode [b body]]].
      apply (proj1 (member k d nth ind args b major mode body)).
      unfold every in all. rw forallb_forall in all.
      have index : In k (seq 0 #|LeanGuard.block (map template_erased_definition mf)|).
      { apply in_seq. unfold LeanGuard.block. rw !List.length_map.
        have bound := nth_error_Some_length nth. lia. }
      specialize (all k index). unfold LeanGuard.block at 1 in all.
      rw !nth_error_map nth in all. exact all.
    + intros [bad|visit]; [discriminate|]. split.
      * split; [split|].
        -- apply orb_true_iff. destruct path as [no|scan]; [left; now rw no|now right].
        -- now apply Nat.ltb_lt.
        -- now rw arity eqb_refl.
      * split.
        -- unfold LeanGuard.block. now rw !List.length_map eqb_refl.
        -- unfold every. rw forallb_forall. intros k hk. apply in_seq in hk.
           unfold LeanGuard.block in hk. rw !List.length_map in hk.
           unfold LeanGuard.block at 1. rw !nth_error_map.
           destruct (nth_error mf k) as [d|] eqn:nth; [|apply nth_error_None in nth; lia].
           destruct (members k d nth) as [[ind [args major]] [mode [b body]]].
           exact (proj2 (member k d nth ind args b major mode body) (visit k d nth)).
Qed.

(** The structural shortcut is unconditional. Otherwise, when no member
    hides its only recursive references in annotations, it suffices and
    is necessary to replay the visibly recursive members. *)
Theorem alignment_visible_iff stage (Σ : global_env_ext) ds Γ mf kn md u
    (at_stage : stage Σ = Some ds)
    (shape : wf_fixpoint Σ mf)
    (look : replay_data Σ mf = Some (kn,md,u))
    (nonempty : 0 < #|md.(ind_bodies)|)
    (arity : #|u| = #|abstract_instance md.(ind_universes)|)
    (path : template_structural_fix_guard ds
       (LeanGuard.block (map template_erased_definition mf)) = false \/
       DirectList.guard #|trans_local Γ| ds
         (LeanGuard.block (map template_erased_definition mf)) = true)
    (visible : no_hidden_recursion mf = true)
    (members : forall k d, nth_error mf k = Some d ->
       (exists ind args, major_type mf k = tInd ind u args) /\
       (if FixShape.relprods (nargs mf 0) (fdty mf 0)
        then FixShape.relprods (S d.(rarg)) d.(dtype)
        else FixShape.proprods (S d.(rarg)) d.(dtype)) = true /\
       (exists b, FixShape.strip_lambdas (S d.(rarg)) d.(dbody) = Some b)) :
  alignment_at stage Σ Γ mf (ReplayDepth.bound mf) = true <->
  (template_structural_fix_guard ds (LeanGuard.block (map template_erased_definition mf)) &&
   GuardDef.structural_guard Fix Σ.1 mf) = true \/
  (forall k d, nth_error mf k = Some d ->
     avoids_binders #|mf| 0 (annotation_skeleton d.(dbody)) = false ->
     @body_replay (with_obs (replay_obligations (bounded_stages stage))) Σ mf ds kn md u
       (FixShape.relprods (nargs mf 0) (fdty mf 0)) (ReplayDepth.bound mf) k d).
Proof.
  refine (alignment_on_iff stage Σ ds Γ mf kn md u at_stage shape look nonempty arity path
    (fun d => avoids_binders #|mf| 0 (annotation_skeleton d.(dbody))) _ members).
  intros k d nth. exact (proj1 (no_hidden_recursion_spec _) visible d (nth_error_In _ _ nth)).
Qed.

(** On an accepted input outside the common structural route, these are
    the exact remaining checks. There is no alignment premise. A source
    rejected by Lean cannot be accepted by replay under the readback,
    relevance, lookup and shape hypotheses below. *)
Theorem lean_replay_agreement_iff stage (Σ : global_env_ext) ds Γ source mf kn md u
    (at_stage : stage Σ = Some ds)
    (readback : template_guard_view Σ ds source = map template_erased_definition mf)
    (uniform : template_fix_relevance_uniform (LeanGuard.block (template_guard_view Σ ds source)) = true)
    (look : replay_data Σ mf = Some (kn,md,u))
    (shape : wf_fixpoint Σ mf)
    (checked : TemplateRecursiveWellformed.direct_wf_fixpoint ds (template_guard_view Σ ds source) = true)
    (visible : no_hidden_recursion mf = true)
    (members : forall k d, nth_error mf k = Some d ->
       (exists ind args, major_type mf k = tInd ind u args) /\
       (if FixShape.relprods (nargs mf 0) (fdty mf 0)
        then FixShape.relprods (S d.(rarg)) d.(dtype)
        else FixShape.proprods (S d.(rarg)) d.(dtype)) = true /\
       (exists b, FixShape.strip_lambdas (S d.(rarg)) d.(dbody) = Some b)) :
  let accepts := @template_guard lean_template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge)
    ds false (trans_local Γ) (template_guard_view Σ ds source) = true in
  let rules := LeanGuard.block (map template_erased_definition mf) in
  (accepts <-> @fix_guard (replay_guard (bounded_stages stage)) Σ Γ mf) <->
  (accepts ->
    (template_structural_fix_guard ds rules && GuardDef.structural_guard Fix Σ.1 mf) = false ->
    (template_structural_fix_guard ds rules = false \/
     DirectList.guard #|trans_local Γ| ds rules = true) /\
    0 < #|md.(ind_bodies)| /\ #|u| = #|abstract_instance md.(ind_universes)| /\
    forall k d, nth_error mf k = Some d ->
      avoids_binders #|mf| 0 (annotation_skeleton d.(dbody)) = false ->
      @body_replay (with_obs (replay_obligations (bounded_stages stage))) Σ mf ds kn md u
        (FixShape.relprods (nargs mf 0) (fdty mf 0)) (ReplayDepth.bound mf) k d).
Proof.
  cbn zeta. rw (lean_replay_view_iff stage Σ ds Γ source mf kn md u
    at_stage readback uniform look checked).
  split.
  - intros agree accepted route.
    have aligned := proj2 (proj1 agree accepted).
    pose proof aligned as parts.
    unfold alignment_at, from_stages in parts. rw at_stage look in parts.
    unfold select_hint in parts. cbn [erased_hint hint_defs] in parts. rw route in parts.
    unfold alignmentb in parts. cbn [erased_hint hint_depth hint_defs hint_decls] in parts.
    repeat rw andb_true_iff in parts.
    destruct parts as [[[path ne] ar] _].
    apply orb_true_iff in path. rw negb_true_iff in path.
    apply Nat.ltb_lt in ne. apply eqb_eq in ar.
    split; [exact path|]. split; [exact ne|]. split; [exact ar|].
    apply (alignment_visible_iff stage Σ ds Γ mf kn md u at_stage shape look
      ne ar path visible members) in aligned.
    destruct aligned as [bad|ok]; [congruence|exact ok].
  - intro needed. split; [intro accepted; split; [exact accepted|]|intros [yes _]; exact yes].
    destruct (template_structural_fix_guard ds (LeanGuard.block (map template_erased_definition mf))
       && GuardDef.structural_guard Fix Σ.1 mf) eqn:route.
    + unfold alignment_at, from_stages. rw at_stage look.
      unfold select_hint. cbn [erased_hint hint_defs]. rw route. exact (proj2 (andb_prop _ _ route)).
    + destruct (needed accepted eq_refl) as [path [ne [ar visit]]].
      apply (alignment_visible_iff stage Σ ds Γ mf kn md u at_stage shape look
        ne ar path visible members). now right.
Qed.

(** A nonrecursive block needs no replay-specific proof of descent.
    The annotated products through each major must have the same sort
    family, and each major must use the first member's universe instance.
    The independent shape check supplies the common inductive key. *)
Theorem alignment_independent stage (Σ : global_env_ext) ds Γ mf kn md u
    (at_stage : stage Σ = Some ds)
    (shape : wf_fixpoint Σ mf)
    (look : replay_data Σ mf = Some (kn,md,u))
    (nonempty : 0 < #|md.(ind_bodies)|)
    (arity : #|u| = #|abstract_instance md.(ind_universes)|)
    (path : template_structural_fix_guard ds
       (LeanGuard.block (map template_erased_definition mf)) = false \/
       DirectList.guard #|trans_local Γ| ds
         (LeanGuard.block (map template_erased_definition mf)) = true)
    (members : forall k d, nth_error mf k = Some d ->
       (exists ind args, major_type mf k = tInd ind u args) /\
       (if FixShape.relprods (nargs mf 0) (fdty mf 0)
        then FixShape.relprods (S d.(rarg)) d.(dtype)
        else FixShape.proprods (S d.(rarg)) d.(dtype)) = true /\
       (exists b, FixShape.strip_lambdas (S d.(rarg)) d.(dbody) = Some b) /\
       avoids_binders #|mf| 0 d.(dbody) = true) :
  alignment_at stage Σ Γ mf (ReplayDepth.bound mf) = true.
Proof.
  have free := fun k d nth (_ : true = true) => proj2 (proj2 (proj2 (members k d nth))).
  have facts := fun k d nth =>
    conj (proj1 (members k d nth))
      (conj (proj1 (proj2 (members k d nth))) (proj1 (proj2 (proj2 (members k d nth))))).
  apply (proj2 (alignment_on_iff stage Σ ds Γ mf kn md u at_stage shape look
    nonempty arity path (fun _ => true) free facts)).
  right. intros k d nth. discriminate.
Qed.

Lemma replay_finite (Σ : global_env_ext) mf kn md u :
  wf_fixpoint Σ mf -> replay_data Σ mf = Some (kn,md,u) ->
  check_recursivity_kind (lookup_env Σ.1) kn Finite.
Proof.
  intros wf. unfold replay_data.
  destruct (major_type mf 0) eqn:major; try discriminate.
  match goal with |- context [lookup_env ?e ?k] =>
    destruct (lookup_env e k) as [[|decl]|] eqn:look; try discriminate end.
  intros h. injection h as <- <- <-.
  unfold wf_fixpoint, wf_fixpoint_gen in wf. apply andb_prop in wf as [_ wf].
  destruct mf as [|d rest]; [discriminate|].
  have head := replay_major _ _ _ _ _ major.
  cbn [map map_option_out] in wf. rw head in wf.
  destruct (map_option_out (map check_one_fix rest)); [|discriminate].
  apply andb_prop in wf as [wf _]. apply andb_prop in wf as [_ finite]. exact finite.
Qed.

(** The source context bounds free method slots in the descent scan.
    The target context and the actual PCUIC block determine every typing
    obligation. They need not be the erased source of that scan. *)
Lemma checked_replay_at {cf : checker_flags} {gc0 : GuardChecker} {gc : GuardChecker}
    (Σ : global_env_ext) g (env : guard_environment (cf:=cf) (gc:=gc0) Σ g)
    mf source_ctx h kn md u
    (hd : replay_data Σ mf = Some (kn,md,u))
    (gd : @replay_check gc Σ source_ctx mf h kn md u = true) :
  check_recursivity_kind (lookup_env Σ.1) kn Finite ->
  forall v γ, induction_at Σ u v -> entries Σ g mf v γ ->
    nested_block g v γ mf.
Proof.
  intro finite.
  unfold replay_check in gd. apply andb_true_iff in gd as [ok gd].
  unfold alignmentb in gd. cbn zeta in gd.
  apply andb_true_iff in gd as [gd checked].
  apply andb_true_iff in gd as [gd len].
  apply andb_true_iff in gd as [gd has].
  rename gd into path. apply eqb_eq in len. apply Nat.ltb_lt in has.
  destruct (nth_error md.(ind_bodies) 0) as [body|] eqn:hb.
  2: { apply nth_error_None in hb. lia. }
  exact (@replay_nested cf gc0 gc Σ mf h.(hint_decls)
    (LeanGuard.block h.(hint_defs)) kn md u (nargs mf) (replay_member mf) (replay_indices mf)
    (FixShape.relprods (nargs mf 0) (fdty mf 0)) g env
    finite
    (replay_data_declared _ _ _ _ _ hd) 0 body hb len _ _ _ _ _ h.(hint_depth)
    eq_refl ok path checked).
Qed.

Lemma checked_replay_entries {cf : checker_flags} {gc0 : GuardChecker} {gc : GuardChecker}
    (Σ : global_env_ext) g (env : guard_environment (cf:=cf) (gc:=gc0) Σ g)
    mf source_ctx h kn md u
    (hd : replay_data Σ mf = Some (kn,md,u))
    (gd : @replay_check gc Σ source_ctx mf h kn md u = true) :
  check_recursivity_kind (lookup_env Σ.1) kn Finite ->
  forall v γ, satisfies v (global_ext_constraints Σ) -> entries Σ g mf v γ ->
    nested_block g v γ mf.
Proof.
  intros finite v γ sat. refine (checked_replay_at Σ g env mf source_ctx h kn md u hd gd finite v γ _).
  exists u,v. split; [exact sat|]. split; [reflexivity|]. split; reflexivity.
Qed.

Lemma checked_replay_nested {cf : checker_flags} {gc0 : GuardChecker} {gc : GuardChecker}
    (Σ : global_env_ext) g (env : guard_environment (cf:=cf) (gc:=gc0) Σ g)
    Γ mf (hp : obligation_prems (cf:=cf) Σ g Γ mf) source_ctx h kn md u
    (hd : replay_data Σ mf = Some (kn,md,u))
    (gd : @replay_check gc Σ source_ctx mf h kn md u = true) :
  check_recursivity_kind (lookup_env Σ.1) kn Finite ->
  forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
    nested_block g v γ mf.
Proof.
  intros finite v γ hv hγ.
  exact (checked_replay_entries Σ g env mf source_ctx h kn md u hd gd finite
    v γ hv (entries_of_prems Σ g Γ mf hp v γ hv hγ)).
Qed.

Lemma checked_replay_solution {cf : checker_flags} {gc0 : GuardChecker} {gc : GuardChecker}
    (Σ : global_env_ext) g (env : guard_environment (cf:=cf) (gc:=gc0) Σ g)
    Γ mf (hp : fix_prems Σ g Γ mf) source_ctx h kn md u
    (hd : replay_data Σ mf = Some (kn,md,u))
    (gd : @replay_check gc Σ source_ctx mf h kn md u = true) :
  (forall d, PCUICGuardDepth.def_depth d <= guard_depth Σ d) ->
  Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
    exS (list ZFSet) (uniqueS (fix_sol #|mf| (fix_tys g v γ mf) (fix_bods g v γ mf)))).
Proof.
  intro hdepth. refine (nested_fix_ok _ _ _ _ hdepth hp _).
  exact (@checked_replay_nested cf gc0 gc Σ g env Γ mf (gc; (mf; (hp,eq_refl)))
    source_ctx h kn md u hd gd (replay_finite Σ mf kn md u hp.2.2.2.2.1 hd)).
Qed.

(** Hints need no stability assumptions to solve a single accepted block. *)
Lemma replay_solutions_for {cf : checker_flags} {gc0 : GuardChecker} (find : hints) (Σ : global_env_ext) g
    (env : guard_environment (cf:=cf) (gc:=gc0) Σ g) :
  forall (test : FixCoFix -> global_env_ext -> context -> mfixpoint -> Prop),
  (forall Γ mf, test Fix Σ Γ mf -> replay_guardb find Σ Γ mf = true) ->
  guard_solutions Σ g {| guard := test; guard_obligations := replay_obligations find;
     guard_depth := fun _ d => MetaRocq.PCUIC.PCUICGuardDepth.def_depth d |}.
Proof.
  intros test accepts Γ mf hp.
  pose (other := {| guard := test; guard_obligations := replay_obligations find;
     guard_depth := fun _ d => MetaRocq.PCUIC.PCUICGuardDepth.def_depth d |}).
  have fallback : replay_obligations find Σ mf = FixShape.fix_obligation_list Σ.1 mf ->
    structural_prems (gc:=other) Σ g Γ mf.
  { intros eq. destruct hp as (ctx & gd & ty & bd & wff & obs).
    refine (ctx, (gd, (ty, (bd, (wff, _))))).
    cbn [guard_obligations replay_guard] in obs. rw eq in obs. exact obs. }
  have solve : structural_prems (gc:=other) Σ g Γ mf ->
      Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
        exS (list ZFSet) (uniqueS (fix_sol #|mf| (fix_tys g v γ mf) (fix_bods g v γ mf)))).
  { intros premises. apply (structural_solution_of_environment (gc:=other) Σ g env Γ mf (fun d => le_n _) premises).
    intros obs bf. destruct (fix_prems_obligations_real _ _ _ _ premises) as [obs' ho].
    exact (kernel_fix_checks_ok Σ.1 mf obs' _ _ _ ho (bf_map _ _ _ bf)
      (bf_lookup _ _ _ bf) (bf_kn_eq _ _ _ bf)). }
  have gd : replay_guardb find Σ Γ mf = true := accepts Γ mf hp.2.1.
  unfold replay_guardb in gd.
  destruct (find Σ mf) as [h|] eqn:hint.
  2: { apply solve.
       apply fallback. unfold replay_obligations. now rw hint. }
  destruct (replay_data Σ mf) as [[[kn md] u]|] eqn:hd.
  2: { apply solve.
       apply fallback. unfold replay_obligations. now rw hint hd. }
  exact (@checked_replay_solution cf gc0 other Σ g env Γ mf hp Γ h kn md u hd gd (fun d => le_n _)).
Qed.

Lemma replay_solutions_in {cf : checker_flags} {gc0 : GuardChecker} (find : hints) (Σ : global_env_ext) g
    (env : guard_environment (cf:=cf) (gc:=gc0) Σ g) :
  guard_solutions Σ g (replay_guard find).
Proof.
  exact (replay_solutions_for find Σ g env (@guard (replay_guard find)) (fun _ _ h => h)).
Qed.

Definition replay_semantic_guard_sound {cf : checker_flags} {pc : PositivityCriterion}
    (find : hints) : semantic_guard_sound cf (replay_guard find) pc.
Proof.
  constructor.
  - intros Σ g _ env _. exact (replay_solutions_in find Σ g env).
  - intros Σ g _ Γ mf [_ [impossible _]]. exact impossible.
Defined.

Section Sound.
Context {cf : checker_flags} {base : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable}
  (Σ : global_env) (φ : universes_decl) (Σ0 : global_env)
  (model : env_model Σ) (wf0 : @wf pc cf base Σ0)
  (same : Σ0.(universes) = Σ.(universes)) (find : hints).

Theorem replay_solutions :
  guard_solutions (Σ,φ) (genv_of Σ.(declarations)) (replay_guard find).
Proof.
  exact (replay_solutions_in find (Σ,φ) _
    (gm_guard_environment _ (fun _ _ _ _ => I) Σ _ φ Σ0 (env_gm _ model) wf0 same)).
Qed.

Theorem replay_sound_in :
  @sound_par cf (replay_guard find) (Σ,φ) (genv_of Σ.(declarations)) ×
  (forall Γ t T, @typing cf (replay_guard find) (Σ,φ) Γ t T ->
    PtyX (Σ,φ) (genv_of Σ.(declarations)) Γ t T).
Proof.
  exact (sound_in_guard Σ φ Σ0 model wf0 same (replay_guard find)
    (fun _ _ impossible => impossible) replay_solutions).
Qed.

(** Apply context insertion to a typing derivation under this model. *)
Corollary replay_nonrecursive_typing Γ (mf : mfixpoint) h t A v E ρ :
  avoids_binders #|mf| h t = true ->
  @typing cf (replay_guard find) (Σ,φ) Γ (remove_binders #|mf| h t) A ->
  satisfies v (global_ext_constraints (Σ,φ)) ->
  sat_ctx (genv_of Σ.(declarations)) v E Γ ->
  Insertion.env_insertion #|mf| h E ρ ->
  interp (genv_of Σ.(declarations)) v ρ t ∈ interp (genv_of Σ.(declarations)) v E A.
Proof.
  intros free ty hv sat ins.
  exact (Insertion.semantic_typing_insertion _ _ _ _ _ _ ins _ _ _ _
    free (replay_sound_in.2 _ _ _ ty).1 hv sat).
Qed.
End Sound.
End ModelReplayGuardF.
