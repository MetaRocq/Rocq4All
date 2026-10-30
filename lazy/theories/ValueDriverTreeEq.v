(* Distributed under the terms of the MIT license. *)
(** * ValueDriverTreeEq.v — the fuel interpretation of the driver body is [ValueDriverBlock] (WP-U7d)

    [LAZY_URP_NOFUEL.md] §1.3, §3 WP-U7d.  For an op instance [L] (the
    fuelled [VALUE_OPS], [value := tvalue]) and [D := ValueDriverBlock L]:

    - [ops_agree f O strip N P']: the hypotheses on ONE program [P'] (load
      fuel [N]) that U7e discharges from U7b/U7c: the table [O]'s
      fragments interpret to [L]'s ops ([interp (f_top f ebot N N) r]),
      its plain functions ARE [L]'s ([ot_fresh O (strip P') = L.fresh P']
      etc.; by [reflexivity] when the [pprog] versions read the same
      fields; WP-U7e: [decl_of]/[tele] pointwise, [ag_decl_of]/[ag_tele],
      with the extensionality lemmas [vsame_g_ext], [vkey_same_g_ext],
      [vdecl_ind_g_ext] in [agree]), and the fuelled op calls equal [L]'s at every depth
      ([f_fuel f ebot N n (Cwhnf (strip P') v) = L.whnf n P' v], [Capply],
      [Cunfold1], [Cplug]);
    - [Rsim n r]: [r] (a depth-[n] approximation) agrees with [L]'s ops at
      [n] and with the thirteen [D] functions at [n] (for [Dframes]: under
      [plugs_ok m w (Kw ++ Kr) pl], for the [m] of the fuelled call);
    - [driver_sim]: [f (Cdr …) = drbody …] and [ops_agree P'] give
      [Rsim n (f_fuel f ebot N n)] for every [n] (LITERAL equalities);
    - [value_compare_f_eq]: [value_compare_f f delta N … = D.value_compare … N …];
    - [value_compare_tnos_eq]: the driver path (no syntactic test) is
      literally [value_compare_nos … N] (the block's entry minus its test);
    - [value_compare_tnos_some], [value_compare_tf_cases_some] (WP-U7e): the same
      with the load agreeing on the tree's DEFINED answers only (U7e's
      [VGTree.load_some_lazy]: the tree's δ-closure search is step-wise);
    - [value_compare_tf_cases]: with a fuel-free test [seq] that is sound for
      the fuelled one ([syntax_equal_s_fuel]), [Some b] is either the
      shortcut's acceptance (the block accepts at every large fuel) or the
      driver path's [value_compare_nos … N = Some b] (equal to
      [D.value_compare … N] when the fuelled test at [N] is [false]).
    Instances at the end: [TL]/[TE] ([BL]/[BE]: [value_compare_f_eq_lazy/_eager],
    [value_compare_tf_cases_lazy/_eager]) and [TLD], the lazy ops with U7c's
    [unfold1 := VGTree.vunfold1_d], which is what the lazy tree is literally
    ([value_compare_f_eq_lazy_d], [value_compare_tf_cases_lazy_d]).

    Proof method: each body is unfolded once ([simpl D.vX] on the fuelled
    side, [drbody] on the tree side), [interp] is pushed through the tree
    ([interp_bind]), the ops and the depth-[n] calls are rewritten by
    [ops_agree]/[Rsim], the block's helpers are folded onto the shared
    ones of [ValueDriverTree] (by [reflexivity]), and the two sides are
    split on their common scrutinees.  No monotonicity is used. *)
From Stdlib Require Import List PArith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.SafeChecker Require Import TemplateConversion.
From IL2 Require Thunk ILLazyMachine.
From MetaRocq.Lazy Require Import ValueSpec PartialLazy PartialLazyFuel ValueCall ValueDriverTree.
From MetaRocq.Lazy Require ValueDriverBlock TemplateSyntacticShortcut.
From MetaRocq.Lazy Require ValueLazy ValueEager ValueDriverLazy ValueDriverEager VGTree.
Import ListNotations.
Set Default Goal Selector "!".

Local Abbreviation Tr X := (lorec ecall eresult X).

(** The helpers this file used to carry ([interp_mapT], [vblock_types_f],
    [vblock_bodies_f], [nth_error_map_seq], [vapp_run_app], the [_g_ext]
    lemmas, [firstn_prefix_one]) moved to [ValueDriverBlock.v] with the
    simulation lemmas (F2). *)

Module ValueDriverTreeEq (L : VALUE_OPS with Definition value := ILLazyMachine.tvalue).
(** WP-U7f3b (§2.6 D2): the entry block [D] (guard [VGuard1]: the [vtypes] of the
    guard's block [D0], whose guard is [VGuard0]).  The tree runs [D] at mode
    [true] and [D0] at mode [false] ([Cdr _ _ m _ _]); [SimFor G] is the
    simulation of the block over [G] at a mode whose [guardT] reads as [G]. *)
Module G1 := ValueDriverBlock.VGuard1 L.
Module D0 := G1.D0.
Module D := ValueDriverBlock.ValueDriverBlock L G1.

Section AgreeDef.
Context (f : forall c : ecall, lorec ecall eresult (eresult c)) (O : optree) (strip : L.prog -> pprog) (N : nat).
Local Abbreviation top := (f_top f ebot N N).

Record ops_agree (P' : L.prog) : Prop := {
  ag_inject : forall r d env t, interp top r (ot_inject O (strip P') d env t) = L.inject P' d env t;
  ag_dinject : forall r rf j d env, interp top r (ot_dinject O (strip P') rf j d env) = L.dinject P' rf j d env;
  ag_view : forall r w, interp top r (ot_view O (strip P') w) = L.view P' w;
  ag_fresh : ot_fresh O (strip P') = L.fresh P';
  ag_head : ot_head O (strip P') = L.head P';
  ag_lookup : ot_lookup O (strip P') = L.lookup P';
  ag_decl_of : forall w, ot_decl_of O (strip P') w = L.decl_of P' w;
  ag_tele : forall rf, ot_tele O (strip P') rf = L.tele P' rf;
  ag_fast : ot_fast O (strip P') = L.fast P';
  ag_whnf : forall n v, f_fuel f ebot N n (Cwhnf (strip P') v) = L.whnf n P' v;
  ag_apply : forall n v vs, f_fuel f ebot N n (Capply (strip P') v vs) = L.apply n P' v vs;
  ag_unfold1 : forall n v, f_fuel f ebot N n (Cunfold1 (strip P') v) = L.unfold1 n P' v;
  ag_plug : forall n K h, f_fuel f ebot N n (Cplug (strip P') K h) = L.plug n P' K h
}.
End AgreeDef.

Module SimFor (G : ValueDriverBlock.VGUARD L).
Module Dm := ValueDriverBlock.ValueDriverBlock L G.

(** F2: the simulation lemmas ([t_*], one per row, generic in the table
    [O], the program [Pt], the mode and the call table) live in the block
    ([Dm.Rsim_0], [Dm.Rsim_step]), where they also give the rows' [_S]
    equations.  What is left here is the tie to the fuelled tree. *)
Section Sim.
Context (f : forall c : ecall, lorec ecall eresult (eresult c)) (O : optree) (strip : L.prog -> pprog) (N : nat).
Local Abbreviation top := (f_top f ebot N N).
Context (U : template_universe_comparison) (oracle : kername + nat -> kername + nat -> bool) (gm : bool)
  (P' : L.prog) (Hag : ops_agree f O strip N P').
Local Abbreviation Pt := (strip P').

(** [Rsim n r]: [r] agrees with [L]'s ops and with the fourteen rows at [n]. *)
Definition Rsim (n : nat) (r : forall c, eresult c) : Prop := Dm.Rsim U oracle P' Pt gm n r.
Definition s_types n r (H : Rsim n r) := Dm.s_types U oracle P' Pt gm n r H.
Definition s_compare n r (H : Rsim n r) := Dm.s_compare U oracle P' Pt gm n r H.

Lemma ops_ok_of : Dm.ops_ok P' O Pt top.
Proof. destruct Hag; constructor; assumption. Qed.

(** ** The literal equalities, at every depth *)

Hypothesis Hf : forall c, f (Cdr U oracle gm Pt c) = drbody O U oracle gm Pt c.
Hypothesis Hguard : forall n Γv A B, interp top (f_fuel f ebot N n) (guardT O U oracle gm Pt Γv A B) =
  G.guard U oracle P' n Γv A B.

Theorem driver_sim n : Rsim n (f_fuel f ebot N n).
Proof.
  induction n as [|n IH].
  - apply Dm.Rsim_0; intros; first [apply (@ag_whnf _ _ _ _ _ Hag) | apply (@ag_apply _ _ _ _ _ Hag)
      | apply (@ag_unfold1 _ _ _ _ _ Hag) | apply (@ag_plug _ _ _ _ _ Hag) | reflexivity].
  - eapply (Dm.Rsim_step U oracle P' O Pt gm top n); [exact ops_ok_of|exact IH|apply Hguard|..];
      intros; first [apply (@ag_whnf _ _ _ _ _ Hag) | apply (@ag_apply _ _ _ _ _ Hag)
      | apply (@ag_unfold1 _ _ _ _ _ Hag) | apply (@ag_plug _ _ _ _ _ Hag) | rewrite f_fuel_S, Hf; reflexivity].
Qed.

(** The driver's entry call, as U7e uses it. *)
Corollary compare_fuel_eq n Γv A s v1 v2 :
  f_fuel f ebot N n (Cdr U oracle gm Pt (Dcompare Γv A s v1 v2)) = Dm.vcompare U oracle P' n Γv A s v1 v2.
Proof. exact (Dm.s_compare _ _ _ _ _ _ _ (driver_sim n) Γv A s v1 v2). Qed.

Corollary types_fuel_eq n Γv A B :
  f_fuel f ebot N n (Cdr U oracle gm Pt (Dtypes Γv A B)) = Dm.vtypes U oracle P' n Γv A B.
Proof. exact (Dm.s_types _ _ _ _ _ _ _ (driver_sim n) Γv A B). Qed.

End Sim.
End SimFor.

Module S0 := SimFor G1.G0.
Module S1 := SimFor G1.

Section Agree.
Context (f : forall c : ecall, lorec ecall eresult (eresult c)) (O : optree) (strip : L.prog -> pprog) (N : nat).
Local Abbreviation top := (f_top f ebot N N).

(** The two guards (§2.6 D2): at mode [false] the fast test, at mode [true] the
    [Dtypes] call at mode [false], which [S0] reads as [D0.vtypes = G1.guard]. *)
Lemma guard0_eq U oracle P' (Hag : ops_agree f O strip N P') n r Γv A B :
  interp top r (guardT O U oracle false (strip P') Γv A B) = G1.G0.guard U oracle P' n Γv A B.
Proof. cbn [guardT interp]. rewrite (@ag_fast _ _ _ _ _ Hag). reflexivity. Qed.

Lemma guard1_eq U oracle P' (Hag : ops_agree f O strip N P')
  (Hf0 : forall c, f (Cdr U oracle false (strip P') c) = drbody O U oracle false (strip P') c) n Γv A B :
  interp top (f_fuel f ebot N n) (guardT O U oracle true (strip P') Γv A B) = G1.guard U oracle P' n Γv A B.
Proof.
  cbn [guardT interp].
  exact (S0.types_fuel_eq f O strip N U oracle false P' Hag Hf0 (fun n => guard0_eq U oracle P' Hag n _) n Γv A B).
Qed.

(** The driver's entry call, as U7e uses it: the entry block [D] at mode [true]. *)
Corollary compare_fuel_eq U oracle P' (Hag : ops_agree f O strip N P')
  (Hf : forall m c, f (Cdr U oracle m (strip P') c) = drbody O U oracle m (strip P') c) n Γv A s v1 v2 :
  f_fuel f ebot N n (Cdr U oracle true (strip P') (Dcompare Γv A s v1 v2)) = D.vcompare U oracle P' n Γv A s v1 v2.
Proof.
  exact (S1.compare_fuel_eq f O strip N U oracle true P' Hag (Hf true)
    (guard1_eq U oracle P' Hag (Hf false)) n Γv A s v1 v2).
Qed.

(** ** The entry point *)

Lemma f_value_goals : D.value_goals = value_goals. Proof. reflexivity. Qed.

(** The block's entry without its syntactic test. *)
Definition value_compare_nos (decls : Ast.Env.global_declarations) (U : template_universe_comparison)
  (oracle : kername + nat -> kername + nat -> bool) (fuel : nat) (Γ : Ast.Env.context) (A : Ast.term) (s : sort)
  (t u : Ast.term) : option bool :=
  if Sort.is_sprop s then Some true else
  match L.load fuel decls Γ (value_goals Γ A t u) with
  | Some (P, vA :: vt :: vu :: hyps) => D.vcompare U oracle P fuel hyps vA s vt vu
  | _ => None
  end.

Lemma value_compare_split decls U oracle fuel Γ A s t u :
  D.value_compare decls U oracle fuel Γ A s t u =
  if TemplateSyntacticShortcut.TemplateSyntacticComparison.template_syntax_equal fuel t u then Some true
  else value_compare_nos decls U oracle fuel Γ A s t u.
Proof. reflexivity. Qed.

Section Entry.
Context (delta : bool) (decls : Ast.Env.global_declarations) (U : template_universe_comparison)
  (oracle : kername + nat -> kername + nat -> bool) (Γ : Ast.Env.context) (A : Ast.term) (s : sort) (t u : Ast.term).
Hypothesis Hf : forall U oracle m P c, f (Cdr U oracle m P c) = drbody O U oracle m P c.
Hypothesis Hload : f_fuel f ebot N N (Cload delta decls Γ (value_goals Γ A t u)) =
  option_map (fun p => (strip (fst p), snd p)) (L.load N decls Γ (value_goals Γ A t u)).
Hypothesis Hprog : forall P' vs, L.load N decls Γ (value_goals Γ A t u) = Some (P', vs) -> ops_agree f O strip N P'.

Theorem value_compare_f_eq : value_compare_f f delta N decls U oracle Γ A s t u = D.value_compare decls U oracle N Γ A s t u.
Proof.
  unfold value_compare_f, value_compare_tf, D.value_compare. rewrite f_value_goals.
  destruct TemplateSyntacticShortcut.TemplateSyntacticComparison.template_syntax_equal; [reflexivity|].
  destruct Sort.is_sprop; [reflexivity|].
  rewrite Hload. destruct (L.load N decls Γ (value_goals Γ A t u)) as [[P' vs]|] eqn:EL; cbn; [|reflexivity].
  destruct vs as [|vA [|vt [|vu hyps]]]; try reflexivity.
  apply (compare_fuel_eq U oracle P' (Hprog _ _ eq_refl) (fun m => Hf U oracle m (strip P'))).
Qed.

(** The block's entry without its syntactic test (the driver path). *)
Theorem value_compare_tnos_eq : value_compare_tnos f delta N decls U oracle Γ A s t u = value_compare_nos decls U oracle N Γ A s t u.
Proof.
  unfold value_compare_tnos, value_compare_nos.
  destruct Sort.is_sprop; [reflexivity|].
  rewrite Hload. destruct (L.load N decls Γ (value_goals Γ A t u)) as [[P' vs]|] eqn:EL; cbn; [|reflexivity].
  destruct vs as [|vA [|vt [|vu hyps]]]; try reflexivity.
  apply (compare_fuel_eq U oracle P' (Hprog _ _ eq_refl) (fun m => Hf U oracle m (strip P'))).
Qed.

(** The fuel-free test ([TemplateSyntacticComparisonS.template_syntax_equal_s], U7c) in place of
    the fuelled one.  It is only SOUND for the fuelled test ([seq_fuel] =
    [syntax_equal_s_fuel]); [false] does not make the fuelled test [false] (surface
    steps).  So a verdict of the entry is EITHER an acceptance of the shortcut, which
    the block gives at every large fuel, OR the driver path's answer at [N]
    ([value_compare_nos]); the latter is [D.value_compare … N]'s answer whenever the
    fuelled test at [N] is [false] ([value_compare_split]); otherwise U7e needs the
    driver path's own verdict (the second half of [template_direct_acceptance_sound_value] /
    [template_direct_rejection_sound_value], which never reads the test). *)
Theorem value_compare_tf_cases (seq : Ast.term -> Ast.term -> bool)
  (seq_fuel : seq t u = true -> exists n0, forall n, n0 <= n ->
     TemplateSyntacticShortcut.TemplateSyntacticComparison.template_syntax_equal n t u = true) b :
  value_compare_tf f seq delta N decls U oracle Γ A s t u = Some b ->
  (seq t u = true /\ b = true /\ exists n0, forall n, n0 <= n -> D.value_compare decls U oracle n Γ A s t u = Some true)
  \/ (seq t u = false /\ value_compare_nos decls U oracle N Γ A s t u = Some b).
Proof.
  rewrite value_compare_tf_split. destruct (seq t u) eqn:Es; intros E.
  - left. injection E as <-. split; [reflexivity|split; [reflexivity|]].
    destruct (seq_fuel eq_refl) as [n0 Hn0]. exists n0. intros n Hn.
    rewrite value_compare_split, (Hn0 n Hn). reflexivity.
  - right. split; [reflexivity|]. rewrite <- value_compare_tnos_eq. exact E.
Qed.
End Entry.

(** WP-U7e: the same with the load agreeing on DEFINED answers of the tree only
    ([VGTree.load_some_lazy]: the tree's δ-closure search runs one step per depth
    unit, the fuelled one in chunks, so they agree on finished searches). *)
Section EntrySome.
Context (delta : bool) (decls : Ast.Env.global_declarations) (U : template_universe_comparison)
  (oracle : kername + nat -> kername + nat -> bool) (Γ : Ast.Env.context) (A : Ast.term) (s : sort) (t u : Ast.term).
Hypothesis Hf : forall U oracle m P c, f (Cdr U oracle m P c) = drbody O U oracle m P c.
Hypothesis Hload : forall r, f_fuel f ebot N N (Cload delta decls Γ (value_goals Γ A t u)) = Some r ->
  option_map (fun p => (strip (fst p), snd p)) (L.load N decls Γ (value_goals Γ A t u)) = Some r.
Hypothesis Hprog : forall P' vs, L.load N decls Γ (value_goals Γ A t u) = Some (P', vs) -> ops_agree f O strip N P'.

Theorem value_compare_tnos_some b :
  value_compare_tnos f delta N decls U oracle Γ A s t u = Some b -> value_compare_nos decls U oracle N Γ A s t u = Some b.
Proof.
  unfold value_compare_tnos, value_compare_nos.
  destruct Sort.is_sprop; [exact id|].
  destruct (f_fuel f ebot N N (Cload delta decls Γ (value_goals Γ A t u))) as [r|] eqn:Et; [|discriminate].
  pose proof (Hload r eq_refl) as El.
  destruct (L.load N decls Γ (value_goals Γ A t u)) as [[P' vs]|] eqn:EL; [|discriminate].
  injection El as <-. cbn [fst snd].
  destruct vs as [|vA [|vt [|vu hyps]]]; try discriminate.
  rewrite (compare_fuel_eq U oracle P' (Hprog _ _ eq_refl) (fun m => Hf U oracle m (strip P'))). exact id.
Qed.

Theorem value_compare_tf_cases_some (seq : Ast.term -> Ast.term -> bool) b :
  value_compare_tf f seq delta N decls U oracle Γ A s t u = Some b ->
  (seq t u = true /\ b = true) \/ (seq t u = false /\ value_compare_nos decls U oracle N Γ A s t u = Some b).
Proof.
  rewrite value_compare_tf_split. destruct (seq t u) eqn:Es; intros E.
  - left. injection E as <-. split; reflexivity.
  - right. split; [reflexivity|]. exact (value_compare_tnos_some b E).
Qed.
End EntrySome.
End Agree.
End ValueDriverTreeEq.

(** ** The instances: the lazy ([BL]) and eager ([BE]) extraction blocks *)

Module TL := ValueDriverTreeEq ValueLazy.LazyValueOperations.
Module TE := ValueDriverTreeEq ValueEager.EagerValueOperations.

Lemma value_compare_block_tree_lazy : TL.D.value_compare = ValueDriverLazy.BL.value_compare.
Proof. reflexivity. Qed.
Lemma value_compare_block_tree_eager : TE.D.value_compare = ValueDriverEager.BE.value_compare.
Proof. reflexivity. Qed.
Lemma vcompare_block_tree_lazy : TL.D.vcompare = ValueDriverLazy.BL.vcompare.
Proof. reflexivity. Qed.
Lemma vcompare_block_tree_eager : TE.D.vcompare = ValueDriverEager.BE.vcompare.
Proof. reflexivity. Qed.

(** [value_compare_f N = BL.value_compare … N]: the lazy engine (load at
    [delta = false], programs stripped by [strip_lazy]). *)
Theorem value_compare_f_eq_lazy f O N decls U oracle Γ A s t u
  (Hf : forall U oracle m P c, f (Cdr U oracle m P c) = drbody O U oracle m P c)
  (Hload : f_fuel f ebot N N (Cload false decls Γ (value_goals Γ A t u)) =
     option_map (fun p => (strip_lazy (fst p), snd p)) (ValueLazy.LazyValueOperations.load N decls Γ (value_goals Γ A t u)))
  (Hprog : forall P' vs, ValueLazy.LazyValueOperations.load N decls Γ (value_goals Γ A t u) = Some (P', vs) ->
     TL.ops_agree f O strip_lazy N P') :
  value_compare_f f false N decls U oracle Γ A s t u = ValueDriverLazy.BL.value_compare decls U oracle N Γ A s t u.
Proof. rewrite <- value_compare_block_tree_lazy. exact (TL.value_compare_f_eq f O strip_lazy N false decls U oracle Γ A s t u Hf Hload Hprog). Qed.

Theorem value_compare_f_eq_eager f O N decls U oracle Γ A s t u
  (Hf : forall U oracle m P c, f (Cdr U oracle m P c) = drbody O U oracle m P c)
  (Hload : f_fuel f ebot N N (Cload true decls Γ (value_goals Γ A t u)) =
     option_map (fun p => (strip_eager (fst p), snd p)) (ValueEager.EagerValueOperations.load N decls Γ (value_goals Γ A t u)))
  (Hprog : forall P' vs, ValueEager.EagerValueOperations.load N decls Γ (value_goals Γ A t u) = Some (P', vs) ->
     TE.ops_agree f O strip_eager N P') :
  value_compare_f f true N decls U oracle Γ A s t u = ValueDriverEager.BE.value_compare decls U oracle N Γ A s t u.
Proof. rewrite <- value_compare_block_tree_eager. exact (TE.value_compare_f_eq f O strip_eager N true decls U oracle Γ A s t u Hf Hload Hprog). Qed.


Corollary value_compare_tf_cases_lazy f O N decls U oracle Γ A s t u b
  (Hf : forall U oracle m P c, f (Cdr U oracle m P c) = drbody O U oracle m P c)
  (Hload : f_fuel f ebot N N (Cload false decls Γ (value_goals Γ A t u)) =
     option_map (fun p => (strip_lazy (fst p), snd p)) (ValueLazy.LazyValueOperations.load N decls Γ (value_goals Γ A t u)))
  (Hprog : forall P' vs, ValueLazy.LazyValueOperations.load N decls Γ (value_goals Γ A t u) = Some (P', vs) ->
     TL.ops_agree f O strip_lazy N P') :
  value_compare_tf f TemplateSyntacticShortcut.TemplateSyntacticComparisonS.template_syntax_equal_s false N decls U oracle Γ A s t u = Some b ->
  (b = true /\ exists n0, forall n, n0 <= n -> ValueDriverLazy.BL.value_compare decls U oracle n Γ A s t u = Some true)
  \/ (TemplateSyntacticShortcut.TemplateSyntacticComparisonS.template_syntax_equal_s t u = false /\
      TL.value_compare_nos decls U oracle N Γ A s t u = Some b).
Proof.
  intros E. destruct (TL.value_compare_tf_cases f O strip_lazy N false decls U oracle Γ A s t u Hf Hload Hprog _
    (TemplateSyntacticShortcut.TemplateSyntacticComparisonS.syntax_equal_s_fuel t u) b E) as [(_ & Hb & H)|H];
    [left; split; [exact Hb|exact H]|right; exact H].
Qed.

Corollary value_compare_tf_cases_eager f O N decls U oracle Γ A s t u b
  (Hf : forall U oracle m P c, f (Cdr U oracle m P c) = drbody O U oracle m P c)
  (Hload : f_fuel f ebot N N (Cload true decls Γ (value_goals Γ A t u)) =
     option_map (fun p => (strip_eager (fst p), snd p)) (ValueEager.EagerValueOperations.load N decls Γ (value_goals Γ A t u)))
  (Hprog : forall P' vs, ValueEager.EagerValueOperations.load N decls Γ (value_goals Γ A t u) = Some (P', vs) ->
     TE.ops_agree f O strip_eager N P') :
  value_compare_tf f TemplateSyntacticShortcut.TemplateSyntacticComparisonS.template_syntax_equal_s true N decls U oracle Γ A s t u = Some b ->
  (b = true /\ exists n0, forall n, n0 <= n -> ValueDriverEager.BE.value_compare decls U oracle n Γ A s t u = Some true)
  \/ (TemplateSyntacticShortcut.TemplateSyntacticComparisonS.template_syntax_equal_s t u = false /\
      TE.value_compare_nos decls U oracle N Γ A s t u = Some b).
Proof.
  intros E. destruct (TE.value_compare_tf_cases f O strip_eager N true decls U oracle Γ A s t u Hf Hload Hprog _
    (TemplateSyntacticShortcut.TemplateSyntacticComparisonS.syntax_equal_s_fuel t u) b E) as [(_ & Hb & H)|H];
    [left; split; [exact Hb|exact H]|right; exact H].
Qed.

(** ** The lazy engine's [unfold1] as the tree reads it (U7c shift 2)

    U7c's lazy [Cunfold1] is literal with [VGTree.vunfold1_d n] (the diagonal reading of
    [vul k n]), not with [VGUnfold1.vunfold1 n] (only a one-sided transfer,
    [unfold1_transfer_lazy], with values related by [unfold1_rel]).  So the lazy tree is
    LITERALLY the block over [LazyValueOperationsD] (the lazy ops with
    [unfold1 := vunfold1_d]); [TLD] gives its equalities ([ops_agree]'s [ag_unfold1] is then
    [unfold1_fuel_lazy]).  The verdict for that block needs [VALUE_ENGINE]'s four [unfold1]
    clauses ([unfold1_holds], [unfold1_rigid], [unfold1_progress], [unfold1_mono]) for
    [vunfold1_d] (the rest of [LazyValueM] unchanged); the alternative, transferring along
    [unfold1_rel] inside the driver, needs the driver's monotonicity in its value arguments. *)
Module LazyValueOperationsD.
Definition prog := ValueLazy.LazyValueOperations.prog.
Definition value := ValueLazy.LazyValueOperations.value.
Definition load := ValueLazy.LazyValueOperations.load.
Definition inject := ValueLazy.LazyValueOperations.inject.
Definition fresh := ValueLazy.LazyValueOperations.fresh.
Definition whnf := ValueLazy.LazyValueOperations.whnf.
Definition apply := ValueLazy.LazyValueOperations.apply.
Definition unfold1 : nat -> prog -> value -> option (option value) := VGTree.vunfold1_d.
Definition view := ValueLazy.LazyValueOperations.view.
Definition is_whnf (P : prog) (w : value) : Prop := forall n, whnf n P w = Some w.
Definition head := ValueLazy.LazyValueOperations.head.
Definition lookup := ValueLazy.LazyValueOperations.lookup.
Definition decl_of := ValueLazy.LazyValueOperations.decl_of.
Definition tele := ValueLazy.LazyValueOperations.tele.
Definition dinject := ValueLazy.LazyValueOperations.dinject.
Definition plug := ValueLazy.LazyValueOperations.plug.
Definition fast := ValueLazy.LazyValueOperations.fast.
Definition decode := ValueLazy.LazyValueOperations.decode.
Definition decodes := ValueLazy.LazyValueOperations.decodes.
Definition decode_closure := ValueLazy.LazyValueOperations.decode_closure.
Definition decode_branches := ValueLazy.LazyValueOperations.decode_branches.
Definition decode_case := ValueLazy.LazyValueOperations.decode_case.
Definition decode_fix := ValueLazy.LazyValueOperations.decode_fix.
Definition decode_head := ValueLazy.LazyValueOperations.decode_head.
Definition decode_frame := ValueLazy.LazyValueOperations.decode_frame.
Definition decode_frames := ValueLazy.LazyValueOperations.decode_frames.
Definition fresh_args := ValueLazy.LazyValueOperations.fresh_args.
End LazyValueOperationsD.

Module TLD := ValueDriverTreeEq LazyValueOperationsD.

(** The lazy tree, literally: [value_compare_f N = (ValueDriverBlock LazyValueOperationsD).value_compare … N]. *)
Theorem value_compare_f_eq_lazy_d f O N decls U oracle Γ A s t u
  (Hf : forall U oracle m P c, f (Cdr U oracle m P c) = drbody O U oracle m P c)
  (Hload : f_fuel f ebot N N (Cload false decls Γ (value_goals Γ A t u)) =
     option_map (fun p => (strip_lazy (fst p), snd p)) (LazyValueOperationsD.load N decls Γ (value_goals Γ A t u)))
  (Hprog : forall P' vs, LazyValueOperationsD.load N decls Γ (value_goals Γ A t u) = Some (P', vs) ->
     TLD.ops_agree f O strip_lazy N P') :
  value_compare_f f false N decls U oracle Γ A s t u = TLD.D.value_compare decls U oracle N Γ A s t u.
Proof. exact (TLD.value_compare_f_eq f O strip_lazy N false decls U oracle Γ A s t u Hf Hload Hprog). Qed.

Corollary value_compare_tf_cases_lazy_d f O N decls U oracle Γ A s t u b
  (Hf : forall U oracle m P c, f (Cdr U oracle m P c) = drbody O U oracle m P c)
  (Hload : f_fuel f ebot N N (Cload false decls Γ (value_goals Γ A t u)) =
     option_map (fun p => (strip_lazy (fst p), snd p)) (LazyValueOperationsD.load N decls Γ (value_goals Γ A t u)))
  (Hprog : forall P' vs, LazyValueOperationsD.load N decls Γ (value_goals Γ A t u) = Some (P', vs) ->
     TLD.ops_agree f O strip_lazy N P') :
  value_compare_tf f TemplateSyntacticShortcut.TemplateSyntacticComparisonS.template_syntax_equal_s false N decls U oracle Γ A s t u = Some b ->
  (b = true /\ exists n0, forall n, n0 <= n -> TLD.D.value_compare decls U oracle n Γ A s t u = Some true)
  \/ (TemplateSyntacticShortcut.TemplateSyntacticComparisonS.template_syntax_equal_s t u = false /\
      TLD.value_compare_nos decls U oracle N Γ A s t u = Some b).
Proof.
  intros E. destruct (TLD.value_compare_tf_cases f O strip_lazy N false decls U oracle Γ A s t u Hf Hload Hprog _
    (TemplateSyntacticShortcut.TemplateSyntacticComparisonS.syntax_equal_s_fuel t u) b E) as [(_ & Hb & H)|H];
    [left; split; [exact Hb|exact H]|right; exact H].
Qed.
