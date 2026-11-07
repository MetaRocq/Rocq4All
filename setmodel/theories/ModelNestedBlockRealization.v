(** * Generic realization of MVP nested containers (milestone M5)

    [ModelNestedContainerRealization.v] realizes *first-order* containers:
    every field is a parameter or a uniform recursive occurrence.  This file
    removes that template restriction and works directly on the declaration.

    A [block_shape kn md sel] is a monomorphic block with assumption
    parameters ([#|ind_params| = ind_npars]) whose *selected* bodies are
    informative-sorted, index-free and have non-dependent constructor
    telescopes ([nondep_fields]).  This is exactly what
    [SupportedNestedSpec.nested_container] checks
    ([nested_container_block_shape]); the finite targets of
    [NestedFiniteTarget.v] are block shapes too ([finite_target_block_shape]).

    Each field of a selected body is classified syntactically
    ([uniform_rec]): either a uniform recursive occurrence of a selected body
    at exactly the block parameters, or anything else.  Any other field —
    a parameter, a closed capture, a closed function type, an occurrence of an
    earlier inductive, a non-selected body of the same block — is read by its
    fixed semantics in the parameter environment ([block_env]), which is
    well defined because the field does not mention the earlier fields.

    - [block_fixed_point]: at parameters satisfying [pars_fit], a selected
      body is the joint least fixed point of [block_operator]
      ([em_ind] gives closure, [em_rec] leastness).  This holds for every
      sort, every parameter telescope of assumptions and every field type.
    - [block_family_small]: the body at fitting parameters lies in the
      universe of its *declared* sort, for every informative sort.
    - [block_transport] / [block_realization]: two block shapes whose selected
      bodies are related by a copy map [copies] and whose constructor
      telescopes correspond field by field ([blocks_corr]: recursive fields go
      to recursive fields along [copies], all other fields have equal fixed
      semantics) have equal semantics, body by body.  [blocks_corr] is the
      interface the M3 compiler output has to discharge.
    - [completed_block_realization]: the instance where the target is a
      completed finite target, the container is any block accepted by
      [nested_container]; the container is only evaluated at the parameters
      given by the target (route M0). *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping PCUICUnivSubstitutionConv PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint NestedFiniteTarget SupportedNestedSpec.
From MetaRocq.SetModel Require Import NestedMutualDeclarations ModelNestedContainerRealization.

(** ** Syntax *)

Lemma noccur_between_sub t : forall k n k' n', noccur_between k n t ->
 k <= k' -> k' + n' <= k + n -> noccur_between k' n' t.
Proof.
 induction t using term_forall_list_ind; simpl; intros k0 n0 k' n' h l1 l2;
   unfold test_predicate_k, test_branch_k, test_def in *; rtoProp; try solve_all.
 all: try (apply/negP; move/andP => [/Nat.leb_le a /Nat.ltb_lt b];
   move/negP: h; apply; apply/andP; split; [apply/Nat.leb_le|apply/Nat.ltb_lt]; lia).
 all: try (repeat split; solve_all; eauto with arith).
 all: move/orP: h => [/Nat.ltb_lt a|/Nat.leb_le a]; apply/orP; [left; apply/Nat.ltb_lt|right; apply/Nat.leb_le]; lia.
Qed.

Fixpoint rels_eqb (ks : list nat) (args : list term) : bool :=
 match ks, args with
 | [], [] => true
 | k :: ks, tRel m :: args => Nat.eqb k m && rels_eqb ks args
 | _, _ => false
 end.
Lemma rels_eqb_spec ks args : rels_eqb ks args = true -> args = map tRel ks.
Proof.
 induction ks as [|k ks IH] in args |- *; destruct args as [|t args]; cbn; try discriminate; [reflexivity|].
 destruct t; try discriminate. move/andP => [/Nat.eqb_eq -> rest]. now rw (IH args rest).
Qed.

(** Uniform recursive occurrence of a selected body at depth [depth]. *)
Definition uniform_rec (kn : kername) (sel : nat -> bool) (n depth : nat) (t : term) : option nat :=
 match t with
 | tInd ind [] args =>
   if (ind.(inductive_mind) == kn) && sel ind.(inductive_ind) &&
      rels_eqb (map (fun p => depth + (n - S p)) (seq 0 n)) args
   then Some ind.(inductive_ind) else None
 | _ => None
 end.

Lemma is_assumption_context (Γ : context) : forallb is_assumption Γ = true -> assumption_context Γ.
Proof.
 induction Γ as [|[na [b|] ty s] Γ IH]; cbn; [constructor|discriminate|].
 intro rest. exact (assumption_context_vass na s ty Γ (IH rest)).
Qed.
Lemma nondep_bodies q T : nondep_fields q T = true -> Forall (fun d => d.(decl_body) = None) T.
Proof.
 induction T as [|[na [b|] ty s] T IH] in q |- *; cbn; [constructor|discriminate|].
 move/andP => [_ rest]. constructor; [reflexivity|exact (IH _ rest)].
Qed.
Lemma bodies_assumption_context (Γ : context) : Forall (fun d => d.(decl_body) = None) Γ -> assumption_context Γ.
Proof.
 induction 1 as [|[na [b|] ty s] Γ body _ IH]; cbn in *; [constructor|discriminate|].
 exact (assumption_context_vass na s ty Γ IH).
Qed.
Lemma nondep_assumptions q T : nondep_fields q T = true -> context_assumptions T = #|T|.
Proof.
 induction T as [|[na [b|] ty s] T IH] in q |- *; cbn; [reflexivity|discriminate|].
 move/andP => [_ rest]. now rw (IH _ rest).
Qed.
Lemma nondep_nth q T : nondep_fields q T = true -> forall q' d, nth_error T q' = Some d ->
 d.(decl_body) = None /\ noccur_between 0 (q + q') d.(decl_type) = true.
Proof.
 induction T as [|[na [b|] ty s] T IH] in q |- *; cbn; [intros _ [] ? ?; discriminate|discriminate|].
 move/andP => [fresh rest] [|q'] d found; cbn in found.
 - inversion found; subst d. cbn. rw Nat.add_0_r. split; [reflexivity|exact fresh].
 - rw -plus_n_Sm. exact (IH (S q) rest q' d found).
Qed.

(** The shape of a block whose selected bodies the generic realization handles. *)
Record block_shape (kn : kername) (md : mutual_inductive_body) (sel : nat -> bool) : Prop := {
 bs_universes : md.(ind_universes) = Monomorphic_ctx;
 bs_count : #|md.(ind_params)| = md.(ind_npars);
 bs_parameters : assumption_context md.(ind_params);
 bs_bodies : forall b body, sel b = true -> nth_error md.(ind_bodies) b = Some body ->
   Sort.is_propositional body.(ind_sort) = false /\
   forall k cd, nth_error body.(ind_ctors) k = Some cd ->
     cd.(cstr_indices) = [] /\ nondep_fields 0 (List.rev cd.(cstr_args)) = true }.

(** Every container accepted by [nested_container] (MVP fragment) is a block
    shape, whatever the selection. *)
Lemma nested_container_block_shape kn md sel :
 SupportedNestedSpec.nested_container md md.(ind_npars) = true ->
 md.(ind_universes) = Monomorphic_ctx -> block_shape kn md sel.
Proof.
 unfold SupportedNestedSpec.nested_container.
 move=> /andP [/andP [/andP [/andP [_ _] /Nat.eqb_eq count] assumptions] bodies] universes.
 split; [exact universes|exact count|exact (is_assumption_context _ assumptions)|].
 intros b body _ found. have inside := nth_error_In _ _ found.
 move: (proj1 (forallb_forall _ _) bodies body inside) => /andP [/andP [_ informative] ctors].
 split; [destruct (Sort.is_propositional body.(ind_sort)); [discriminate|reflexivity]|].
 intros k cd cfound. have cinside := nth_error_In _ _ cfound.
 move: (proj1 (forallb_forall _ _) ctors cd cinside) => /andP [indices fields].
 split; [destruct cd.(cstr_indices); [reflexivity|discriminate]|exact fields].
Qed.

Lemma nth_of_error {A} (l : list A) q x d : nth_error l q = Some x -> nth q l d = x.
Proof. induction l as [|y l IH] in q |- *; destruct q; cbn; try discriminate; [congruence|apply IH]. Qed.

Module ModelNestedBlockRealization (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedContainerRealization.ModelNestedContainerRealization Z C.
Import L.
Set Default Goal Selector "!".

Lemma uniform_rec_spec kn sel n depth t b : uniform_rec kn sel n depth t = Some b ->
 t = tInd (mkInd kn b) [] (container_args n depth) /\ sel b = true.
Proof.
 destruct t; cbn; try discriminate. destruct ind as [mind i], ui as [|l u]; cbn; [|discriminate].
 destruct (mind == kn) eqn:same; cbn; [|discriminate]. apply eqb_eq in same. subst mind.
 destruct (sel i) eqn:selected; cbn; [|discriminate].
 destruct (rels_eqb _ args) eqn:rels; [|discriminate]. intro e. inversion e; subst b.
 split; [|exact selected]. rw (rels_eqb_spec _ _ rels). unfold container_args. now rw map_map.
Qed.

(** ** Semantics of a block shape *)

Definition block_env {cf : checker_flags} (Σ : global_env) md v (As : list ZFSet) (q : nat) : nat -> ZFSet :=
 fun i => if i <? q then ∅ else penv (genv_of Σ.(declarations)) (subst_instance_valuation [] v) md As (i - q).
Definition block_field {cf : checker_flags} (Σ : global_env) kn md sel v As
 (P : nested_pred (nat * ZFSet)) (q : nat) (t : term) (a : ZFSet) : SProp :=
 match uniform_rec kn sel md.(ind_npars) q t with
 | Some b => P (b,a)
 | None => a ∈ interp (genv_of Σ.(declarations)) (subst_instance_valuation [] v) (block_env Σ md v As q) t
 end.
Fixpoint block_fields {cf : checker_flags} (Σ : global_env) kn md sel v As P q
 (T : context) (values : list ZFSet) : SProp :=
 match T, values with
 | [], [] => TrueS
 | d :: T, a :: values => block_field Σ kn md sel v As P q d.(decl_type) a ∧ block_fields Σ kn md sel v As P (S q) T values
 | _, _ => FalseS
 end.
Definition block_operator {cf : checker_flags} (Σ : global_env) kn md sel v As
 (P : nested_pred (nat * ZFSet)) (bx : nat * ZFSet) : SProp :=
 if sel bx.1 then
   match nth_error md.(ind_bodies) bx.1 with
   | None => FalseS
   | Some body => exS nat (fun k => match nth_error body.(ind_ctors) k with
     | None => FalseS
     | Some cd => exS (list ZFSet) (fun values =>
        block_fields Σ kn md sel v As P 0 (List.rev cd.(cstr_args)) values ∧ bx.2 ≡ ⟨tag k;enc values⟩)
     end)
   end
 else FalseS.
Definition block_original {cf : checker_flags} (Σ : global_env) kn b v As :=
 (genv_of Σ.(declarations)).(g_ind) (mkInd kn b) [] v As.

Lemma block_fields_mono {cf : checker_flags} Σ kn md sel v As P Q : nested_le P Q ->
 forall q T values, block_fields Σ kn md sel v As P q T values -> block_fields Σ kn md sel v As Q q T values.
Proof.
 intros grow q T. induction T as [|d T IH] in q |- *; intros [|a values]; cbn; try (intro h; exact h).
 intros [h rest]. split; [|exact (IH _ _ rest)].
 unfold block_field in *. destruct (uniform_rec _ _ _ _ _); [exact (grow _ h)|exact h].
Qed.
Lemma block_operator_mono {cf : checker_flags} Σ kn md sel v As : nested_mono (block_operator Σ kn md sel v As).
Proof.
 intros P Q grow [b x] step. unfold block_operator in *; cbn in *.
 destruct (sel b); [|exact step]. destruct (nth_error md.(ind_bodies) b) as [body|]; [|exact step].
 destruct step as [k step]. exists k. destruct (nth_error body.(ind_ctors) k) as [cd|]; [|exact step].
 destruct step as [values [fit code]]. exists values. split; [|exact code].
 exact (block_fields_mono Σ kn md sel v As P Q grow _ _ _ fit).
Qed.
Lemma block_fields_length {cf : checker_flags} Σ kn md sel v As P q T values :
 block_fields Σ kn md sel v As P q T values -> #|values| ≡ #|T|.
Proof.
 induction T as [|d T IH] in q,values |- *; destruct values as [|a values]; cbn; intro h.
 - exact (eqS_refl _).
 - destruct h.
 - destruct h.
 - destruct h as [_ rest]. exact (fequal S (IH _ _ rest)).
Qed.
Lemma block_fields_upgrade {cf : checker_flags} Σ kn md sel v As P Q T : forall q values,
 block_fields Σ kn md sel v As P q T values ->
 (forall q' d a b, nth_error T q' = Some d -> nth_error values q' = Some a ->
   uniform_rec kn sel md.(ind_npars) (q + q') d.(decl_type) = Some b -> P (b,a) -> Q (b,a)) ->
 block_fields Σ kn md sel v As Q q T values.
Proof.
 induction T as [|d T IH]; intros q [|a values]; cbn; try (intros h _; exact h).
 intros [h rest] upgrade. split.
 - unfold block_field in *. destruct (uniform_rec _ _ _ _ _) as [b|] eqn:rec; [|exact h].
   apply (upgrade 0 d a b eq_refl eq_refl); [rw Nat.add_0_r; exact rec|exact h].
 - apply (IH (S q) values rest). intros q' d' a' b found value rec.
   apply (upgrade (S q') d' a' b found value). rw -plus_n_Sm. exact rec.
Qed.

Lemma tenv_assumptions_nth g w (T : context) : Forall (fun d => d.(decl_body) = None) T ->
 forall γ values q' a, nth_error values q' = Some a -> q' < #|T| ->
 tenv g w T γ values (#|T| - S q') ≡ a.
Proof.
 induction 1 as [|d T body _ IH]; intros γ values q' a found bound; [cbn in bound; lia|].
 destruct d as [na [bd|] ty s]; cbn in body; [discriminate|].
 destruct values as [|b values]; [destruct q'; discriminate|].
 destruct q' as [|q']; cbn in found |- *.
 - inversion found; subst b. replace (S #|T| - 1) with (#|T| + 0) by lia.
   exact (tenv_shift g w T (scons a γ) values 0).
 - cbn in bound. exact (IH (scons b γ) values q' a found ltac:(lia)).
Qed.

Section Block.
Context {cf : checker_flags} (Σ : global_env) (modeled : env_model Σ)
 kn md sel (shape : block_shape kn md sel)
 (declared : declared_minductive Σ kn md)
 v (valid : satisfies v (global_ext_constraints (Σ,Monomorphic_ctx))).
Let g := genv_of Σ.(declarations).
Let n := md.(ind_npars).
Let w := subst_instance_valuation [] v.
Let members As (bx : nat * ZFSet) := bx.2 ∈ block_original Σ kn bx.1 v As.

Lemma block_penv As : #|As| = n -> forall p, p < n -> penv g w md As (n - S p) ≡ nth p As ∅.
Proof.
 intros length p bound. unfold penv,ptel.
 have count := bs_count _ _ _ shape. fold n in count.
 refine (trans (tenv_assumption_context g w md.(ind_params) junk As
   (bs_parameters _ _ _ shape) ltac:(lia) (n - S p) ltac:(lia)) _).
 rw rev_nth; [lia|]. now replace (#|As| - S (n - S p)) with p by lia.
Qed.
Lemma block_args_interp E As q : #|As| = n -> (forall i, E (q + i) ≡ penv g w md As i) ->
 map (interp g w E) (container_args n q) ≡ As.
Proof.
 intros length shift. unfold container_args. rw map_map. cbn.
 rw -length. apply map_seq_nth. rw length. intros p bound.
 exact (trans (shift (n - S p)) (block_penv As length p bound)).
Qed.
Lemma block_field_interp E As q t a : #|As| = n -> (forall i, E (q + i) ≡ penv g w md As i) ->
 noccur_between 0 q t = true ->
 a ∈ interp g w E t ↔ block_field Σ kn md sel v As (members As) q t a.
Proof.
 intros length shift fresh. unfold block_field. fold n. destruct (uniform_rec kn sel n q t) as [b|] eqn:rec.
 - destruct (uniform_rec_spec _ _ _ _ _ _ rec) as [-> _]. cbn [interp].
   assert (e : g.(g_ind) (mkInd kn b) [] w (map (interp g w E) (container_args n q)) ≡ block_original Σ kn b v As).
   { refine (trans (fequal (fun l => g.(g_ind) (mkInd kn b) [] w l) (block_args_interp E As q length shift)) _).
     apply finite_empty_instance_stable, genv_of_ok. }
   split; intro h; [exact (transpS (fun X => a ∈ X) e h)|exact (transpS (fun X => a ∈ X) (sym e) h)].
 - assert (e : interp g w E t ≡ interp g w (block_env Σ md v As q) t).
   { apply (interp_noccur g w t (fun i => i <? q)).
     - intros k hk. apply Nat.ltb_lt in hk. exact (noccur_between_sub t 0 q k 1 fresh ltac:(lia) ltac:(lia)).
     - intros i hi. apply Nat.ltb_ge in hi. unfold block_env. rw (proj2 (Nat.ltb_ge i q) hi).
       have s := shift (i - q). replace (q + (i - q)) with i in s by lia. exact s. }
   split; intro h; [exact (transpS (fun X => a ∈ X) e h)|exact (transpS (fun X => a ∈ X) (sym e) h)].
Qed.
Lemma block_tsat As T : #|As| = n -> forall q γ values, (forall i, γ (q + i) ≡ penv g w md As i) ->
 nondep_fields q T = true ->
 (#|values| ≡ #|T| ∧ tsat g w T γ values) ↔ block_fields Σ kn md sel v As (members As) q T values.
Proof.
 intro length. induction T as [|d T IH]; intros q γ values shift nd.
 - destruct values as [|a values].
   + split; intros _; [exact ttS|split; [exact (eqS_refl _)|exact ttS]].
   + split; [intros [size _]; destruct (eqS_S_0 _ size)|intro h; destruct h].
 - destruct d as [na [body|] ty s]; cbn in nd |- *; [discriminate|].
   apply andb_true_iff in nd as [fresh rest].
   destruct values as [|a values].
   + split; [intros [size _]; destruct (eqS_S_0 _ (sym size))|intro h; destruct h].
   + have field := block_field_interp γ As q ty a length shift fresh.
     have tail := IH (S q) (scons a γ) values (fun i => shift i) rest.
     split.
     * intros [size [inside fit]]. split; [exact (fstS field inside)|].
       exact (fstS tail (mkAndS (fequal Nat.pred size) fit)).
     * intros [hf ht]. destruct (sndS tail ht) as [size fit]. split; [exact (fequal S size)|].
       split; [exact (sndS field hf)|exact fit].
Qed.
Lemma block_lookup b body k cd : sel b = true -> nth_error md.(ind_bodies) b = Some body ->
 nth_error body.(ind_ctors) k = Some cd ->
 (Sort.is_propositional body.(ind_sort) = false) /\ cd.(cstr_indices) = [] /\
 nondep_fields 0 (List.rev cd.(cstr_args)) = true.
Proof.
 intros selected bfound cfound. destruct (bs_bodies _ _ _ shape b body selected bfound) as [informative ctors].
 destruct (ctors k cd cfound) as [indices fields]. tauto.
Qed.
Lemma block_fits As b body k cd values indices : #|As| = n -> sel b = true ->
 nth_error md.(ind_bodies) b = Some body -> nth_error body.(ind_ctors) k = Some cd ->
 ctor_fits g w md body As indices k values ↔
 (block_fields Σ kn md sel v As (members As) 0 (List.rev cd.(cstr_args)) values ∧ (nil : list ZFSet) ≡ indices).
Proof.
 intros length selected bfound cfound.
 destruct (block_lookup b body k cd selected bfound cfound) as [_ [results nd]].
 unfold ctor_fits. rw cfound. unfold ctel,cindices. rw results. cbn [map].
 rw -context_assumptions_rev (nondep_assumptions _ _ nd).
 have tsat_eq := block_tsat As (List.rev cd.(cstr_args)) length 0 (penv g w md As) values (fun i => eqS_refl _) nd.
 split.
 - intros [size [fit result]]. split; [|exact result]. exact (fstS tsat_eq (mkAndS size fit)).
 - intros [fit result]. destruct (sndS tsat_eq fit) as [size tfit].
   split; [exact size|]. split; [exact tfit|exact result].
Qed.
Lemma block_closed As : #|As| = n -> pars_fit g md w As ->
 forall bx, block_operator Σ kn md sel v As (members As) bx -> members As bx.
Proof.
 intros length parameters [b x] step. unfold block_operator in step; cbn in step |- *.
 destruct (sel b) eqn:selected; [|destruct step].
 destruct (nth_error md.(ind_bodies) b) as [body|] eqn:bfound; [|destruct step].
 destruct step as [k step]. destruct (nth_error body.(ind_ctors) k) as [cd|] eqn:cfound; [|destruct step].
 destruct step as [values [fit code]].
 destruct (block_lookup b body k cd selected bfound cfound) as [informative _].
 assert (inform : ind_informative body).
 { left. intro empty. rw empty nth_error_nil in cfound. discriminate. }
 assert (body_found : declared_inductive Σ (mkInd kn b) md body) by (split; [exact declared|exact bfound]).
 assert (instance : consistent_instance_ext (Σ,Monomorphic_ctx) md.(ind_universes) []).
 { unfold consistent_instance_ext. rw (bs_universes _ _ _ shape). reflexivity. }
 destruct (em_ind Σ modeled Monomorphic_ctx (mkInd kn b) md body [] v As body_found inform instance valid parameters) as [same].
 unfold block_original. apply (transpS (fun X => x ∈ X) (sym same)).
 assert (value : x ≡ ctor_sem md body k [] v (As ++ values)).
 { unfold ctor_sem,ctor_val. fold n. rw skipn_all_app_eq; [lia|]. rw informative. exact code. }
 apply (transpS (fun x => x ∈ ind_sem g md body [] v As) (sym value)).
 have intro := ind_sem_intro g md body k [] v As [] values ltac:(lia)
   (sndS (block_fits As b body k cd values [] length selected bfound cfound) (mkAndS fit (eqS_refl _))).
 rw app_nil_r in intro. exact intro.
Qed.

Let least_pred (j : nat) (args : list ZFSet) (x : ZFSet) : SProp :=
 sel j = true -> nested_lfp (block_operator Σ kn md sel v args) (j,x).

Lemma block_recursion As j idecl k cd values : #|As| = n ->
 nth_error md.(ind_bodies) j = Some idecl -> nth_error idecl.(ind_ctors) k = Some cd -> sel j = true ->
 block_fields Σ kn md sel v As (members As) 0 (List.rev cd.(cstr_args)) values ->
 rec_ih g kn [] v w least_pred cd (tenv g w (ctel cd) (penv g w md As) values) ->
 block_fields Σ kn md sel v As (nested_lfp (block_operator Σ kn md sel v As)) 0 (List.rev cd.(cstr_args)) values.
Proof.
 intros length bfound cfound selected fields ih.
 destruct (block_lookup j idecl k cd selected bfound cfound) as [_ [_ nd]].
 have size := block_fields_length _ _ _ _ _ _ _ _ _ _ fields.
 apply (block_fields_upgrade _ _ _ _ _ _ _ _ _ 0 values fields).
 intros q' d a b found value rec member. cbn in rec.
 destruct (uniform_rec_spec _ _ _ _ _ _ rec) as [dtype selb].
 destruct (nondep_nth 0 _ nd q' d found) as [dbody _].
 set (T := List.rev cd.(cstr_args)) in *.
 assert (bound : q' < #|T|) by (apply nth_error_Some; rw found; discriminate).
 set (pos := #|T| - S q').
 assert (lookup : nth_error cd.(cstr_args) pos = Some d).
 { have e := nth_error_rev T q' bound. unfold T in e at 2. rw List.rev_involutive in e.
   rw -e. exact found. }
 pose (E := tenv g w (ctel cd) (penv g w md As) values).
 assert (value_eq : E pos ≡ a).
 { exact (tenv_assumptions_nth g w T (nondep_bodies _ _ nd) (penv g w md As) values q' a value bound). }
 assert (args_eq : map (interp g w (fun i => E (S pos + i))) (container_args n q') ≡ As).
 { apply block_args_interp; [exact length|]. intro i.
   unfold E. replace (S pos + (q' + i)) with (#|ctel cd| + i) by (unfold pos; change (ctel cd) with T; lia).
   exact (tenv_shift g w _ _ values i). }
 apply (transpS (fun x => nested_lfp (block_operator Σ kn md sel v As) (b,x)) value_eq).
 apply (transpS (fun l => nested_lfp (block_operator Σ kn md sel v l) (b,E pos)) args_eq).
 destruct d as [na bd ty s]. cbn in dbody, dtype. subst bd ty.
 refine (ih pos (vass na s (tInd (mkInd kn b) [] (container_args n q')))
   [] (mkInd kn b) [] (container_args n q') sProp lookup eq_refl eq_refl eq_refl ∅ empty_in_oneS _ selb).
 change (E pos ∈ g.(g_ind) (mkInd kn b) [] v (map (interp g w (fun i => E (S pos + i))) (container_args n q'))).
 apply (transpS (fun l => E pos ∈ g.(g_ind) (mkInd kn b) [] v l) (sym args_eq)).
 exact (transpS (fun a => a ∈ block_original Σ kn b v As) (sym value_eq) member).
Qed.

Theorem block_least As b x : sel b = true -> x ∈ block_original Σ kn b v As ->
 nested_lfp (block_operator Σ kn md sel v As) (b,x).
Proof.
 assert (step : rec_step g kn md [] v least_pred).
 { intros j idecl k cd pv iv values bfound cfound count parameters fit ih selected.
   destruct (fstS (block_fits pv j idecl k cd values iv count selected bfound cfound) fit) as [fields_fit result].
   destruct (block_lookup j idecl k cd selected bfound cfound) as [informative _].
   apply (transpS (fun iv => nested_lfp (block_operator Σ kn md sel v (pv ++ iv)) (j, ctor_val idecl k values)) result).
   rw app_nil_r. apply (nested_lfp_closed _ (block_operator_mono Σ kn md sel v pv)).
   unfold block_operator; cbn. rw selected bfound. exists k. rw cfound. exists values. split.
   - exact (block_recursion pv j idecl k cd values count bfound cfound selected fields_fit ih).
   - unfold ctor_val. rw informative. reflexivity. }
 intros selected member.
 assert (size : #|([] : Instance.t)| = #|abstract_instance md.(ind_universes)|).
 { rw (bs_universes _ _ _ shape). reflexivity. }
 destruct (em_rec Σ modeled kn md [] v least_pred declared size step b As x member) as [result].
 exact (result selected).
Qed.

(** A selected body at fitting parameters is the least fixed point of its
    constructor algebra. *)
Theorem block_fixed_point As b x : #|As| = n -> pars_fit g md w As -> sel b = true ->
 x ∈ block_original Σ kn b v As ↔ nested_lfp (block_operator Σ kn md sel v As) (b,x).
Proof.
 intros length parameters selected. split; [exact (block_least As b x selected)|].
 intro least. exact (least (members As) (block_closed As length parameters)).
Qed.

(** Smallness at the declared sort (any informative sort, not only [Type0]). *)
Theorem block_family_small (wellformed : wf Σ) As b body : nth_error md.(ind_bodies) b = Some body ->
 ind_informative body -> Sort.is_propositional body.(ind_sort) = false -> pars_fit g md w As ->
 block_original Σ kn b v As ∈ 𝕍 (lvl w body.(ind_sort)).
Proof.
 intros bfound inform informative parameters.
 assert (body_found : declared_inductive Σ (mkInd kn b) md body) by (split; [exact declared|exact bfound]).
 assert (instance : consistent_instance_ext (Σ,Monomorphic_ctx) md.(ind_universes) []).
 { unfold consistent_instance_ext. rw (bs_universes _ _ _ shape). reflexivity. }
 apply (modeled_completed_family_small Σ modeled Monomorphic_ctx (mkInd kn b) md body [] v As
   body_found inform informative instance valid); [|exact parameters].
 exact (instance_valuation_satisfies Σ Σ Monomorphic_ctx md.(ind_universes) [] v wellformed eq_refl
   (em_udecl Σ modeled kn md declared) instance valid).
Qed.
End Block.

(** ** Transport between two block shapes *)

Section Transport.
Context {cf : checker_flags} (Σ : global_env) (modeled : env_model Σ)
 kn md selc (shc : block_shape kn md selc) (declared_c : declared_minductive Σ kn md)
 kt mt selt (sht : block_shape kt mt selt) (declared_t : declared_minductive Σ kt mt)
 v (valid : satisfies v (global_ext_constraints (Σ,Monomorphic_ctx)))
 (copies : list nat) (As Bs : list ZFSet).
Let g := genv_of Σ.(declarations).
Let w := subst_instance_valuation [] v.

Definition copy_rel b j : SProp :=
 match nth_error copies b with Some j' => if Nat.eqb j j' then TrueS else FalseS | None => FalseS end.
Lemma copy_rel_elim b j (Q : SProp) : copy_rel b j -> (nth_error copies b = Some j -> Q) -> Q.
Proof.
 unfold copy_rel. destruct (nth_error copies b) as [j'|]; [|intros []].
 destruct (Nat.eqb_spec j j'); [subst; intros _ h; exact (h eq_refl)|intros []].
Qed.
(** Field correspondence at depth [q]: recursive fields go to recursive
    fields along [copies]; every other field has the same fixed semantics. *)
Definition field_corr q (tc tt : term) : SProp :=
 match uniform_rec kn selc md.(ind_npars) q tc, uniform_rec kt selt mt.(ind_npars) q tt with
 | Some b, Some j => copy_rel b j
 | None, None => interp g w (block_env Σ md v As q) tc ≡ interp g w (block_env Σ mt v Bs q) tt
 | _, _ => FalseS
 end.
Fixpoint fields_corr q (Tc Tt : context) : SProp :=
 match Tc, Tt with
 | [], [] => TrueS
 | c :: Tc, t :: Tt => field_corr q c.(decl_type) t.(decl_type) ∧ fields_corr (S q) Tc Tt
 | _, _ => FalseS
 end.
Fixpoint ctors_corr (Cc Ct : list constructor_body) : SProp :=
 match Cc, Ct with
 | [], [] => TrueS
 | c :: Cc, t :: Ct => fields_corr 0 (List.rev c.(cstr_args)) (List.rev t.(cstr_args)) ∧ ctors_corr Cc Ct
 | _, _ => FalseS
 end.
(** The correspondence certificate between a container block and its copy. *)
Definition blocks_corr : SProp := forall b j, nth_error copies b = Some j ->
 if selc b && selt j then
   match nth_error md.(ind_bodies) b, nth_error mt.(ind_bodies) j with
   | Some bc, Some bt => ctors_corr bc.(ind_ctors) bt.(ind_ctors)
   | _, _ => FalseS
   end
 else FalseS.

Lemma ctors_corr_left Cc Ct k cc : ctors_corr Cc Ct -> nth_error Cc k = Some cc ->
 match nth_error Ct k with
 | Some ct => fields_corr 0 (List.rev cc.(cstr_args)) (List.rev ct.(cstr_args))
 | None => FalseS end.
Proof.
 induction Cc as [|c Cc IH] in Ct,k |- *; intros h found; [destruct k; discriminate|].
 destruct Ct as [|t Ct]; [destruct h|]. destruct h as [hf hr]. destruct k as [|k]; cbn in found |- *.
 - inversion found; subst cc. exact hf.
 - exact (IH Ct k hr found).
Qed.
Lemma ctors_corr_right Cc Ct k ct : ctors_corr Cc Ct -> nth_error Ct k = Some ct ->
 match nth_error Cc k with
 | Some cc => fields_corr 0 (List.rev cc.(cstr_args)) (List.rev ct.(cstr_args))
 | None => FalseS end.
Proof.
 induction Ct as [|t Ct IH] in Cc,k |- *; intros h found; [destruct k; discriminate|].
 destruct Cc as [|c Cc]; [destruct h|]. destruct h as [hf hr]. destruct k as [|k]; cbn in found |- *.
 - inversion found; subst ct. exact hf.
 - exact (IH Cc k hr found).
Qed.
Lemma fields_transport_fwd (Pc Pt : nested_pred (nat * ZFSet)) :
 (forall b a, Pc (b,a) -> forall j, nth_error copies b = Some j -> Pt (j,a)) ->
 forall Tc Tt q values, fields_corr q Tc Tt ->
 block_fields Σ kn md selc v As Pc q Tc values -> block_fields Σ kt mt selt v Bs Pt q Tt values.
Proof.
 intros step Tc. induction Tc as [|d Tc IH]; intros [|e Tt] q values corr fields.
 - exact fields.
 - destruct corr.
 - destruct corr.
 - destruct values as [|a values]; [destruct fields|].
   destruct corr as [fc rest]. destruct fields as [ff fr]. split; [|exact (IH Tt (S q) values rest fr)].
   unfold field_corr, block_field in *.
   destruct (uniform_rec kn selc _ q _) as [b|]; destruct (uniform_rec kt selt _ q _) as [j|].
   + exact (copy_rel_elim b j _ fc (fun e => step b a ff j e)).
   + destruct fc.
   + destruct fc.
   + exact (transpS (fun X => a ∈ X) fc ff).
Qed.
Lemma fields_transport_bwd (Pc Pt : nested_pred (nat * ZFSet)) :
 (forall j a, Pt (j,a) -> forall b, nth_error copies b = Some j -> Pc (b,a)) ->
 forall Tc Tt q values, fields_corr q Tc Tt ->
 block_fields Σ kt mt selt v Bs Pt q Tt values -> block_fields Σ kn md selc v As Pc q Tc values.
Proof.
 intros step Tc. induction Tc as [|d Tc IH]; intros [|e Tt] q values corr fields.
 - exact fields.
 - destruct corr.
 - destruct corr.
 - destruct values as [|a values]; [destruct fields|].
   destruct corr as [fc rest]. destruct fields as [ff fr]. split; [|exact (IH Tt (S q) values rest fr)].
   unfold field_corr, block_field in *.
   destruct (uniform_rec kn selc _ q _) as [b|]; destruct (uniform_rec kt selt _ q _) as [j|].
   + exact (copy_rel_elim b j _ fc (fun e => step j a ff b e)).
   + destruct fc.
   + destruct fc.
   + exact (transpS (fun X => a ∈ X) (sym fc) ff).
Qed.

Theorem block_transport_fwd : blocks_corr -> forall b x,
 nested_lfp (block_operator Σ kn md selc v As) (b,x) ->
 forall j, nth_error copies b = Some j -> nested_lfp (block_operator Σ kt mt selt v Bs) (j,x).
Proof.
 intros corr b x least.
 refine (least (fun bx => forall j, nth_error copies bx.1 = Some j ->
   nested_lfp (block_operator Σ kt mt selt v Bs) (j,bx.2)) _).
 intros [b' x'] step j e. unfold block_operator in step; cbn in step |- *.
 have c := corr b' j e. revert c.
 destruct (selc b') eqn:sb; [|destruct step]. destruct (selt j) eqn:st; cbn; intro c; [|destruct c].
 destruct (nth_error md.(ind_bodies) b') as [bc|] eqn:fb; [|destruct step].
 destruct (nth_error mt.(ind_bodies) j) as [bt|] eqn:ft; [|destruct c].
 destruct step as [k step]. destruct (nth_error bc.(ind_ctors) k) as [cc|] eqn:fk; [|destruct step].
 destruct step as [values [fields code]].
 have c' := ctors_corr_left _ _ k cc c fk. revert c'.
 destruct (nth_error bt.(ind_ctors) k) as [ct|] eqn:tk; intro c'; [|destruct c'].
 apply (nested_lfp_closed _ (block_operator_mono Σ kt mt selt v Bs)).
 unfold block_operator; cbn. rw st ft. exists k. rw tk. exists values. split; [|exact code].
 refine (fields_transport_fwd _ _ _ _ _ 0 values c' fields). intros b0 a h j0 e0. exact (h j0 e0).
Qed.
Theorem block_transport_bwd : blocks_corr -> forall j x,
 nested_lfp (block_operator Σ kt mt selt v Bs) (j,x) ->
 forall b, nth_error copies b = Some j -> nested_lfp (block_operator Σ kn md selc v As) (b,x).
Proof.
 intros corr j x least.
 refine (least (fun jx => forall b, nth_error copies b = Some jx.1 ->
   nested_lfp (block_operator Σ kn md selc v As) (b,jx.2)) _).
 intros [j' x'] step b e. unfold block_operator in step; cbn in step |- *.
 have c := corr b j' e. revert c.
 destruct (selt j') eqn:st; [|destruct step]. destruct (selc b) eqn:sb; cbn; intro c; [|destruct c].
 destruct (nth_error mt.(ind_bodies) j') as [bt|] eqn:ft; [|destruct step].
 destruct (nth_error md.(ind_bodies) b) as [bc|] eqn:fb; [|destruct c].
 destruct step as [k step]. destruct (nth_error bt.(ind_ctors) k) as [ct|] eqn:tk; [|destruct step].
 destruct step as [values [fields code]].
 have c' := ctors_corr_right _ _ k ct c tk. revert c'.
 destruct (nth_error bc.(ind_ctors) k) as [cc|] eqn:fk; intro c'; [|destruct c'].
 apply (nested_lfp_closed _ (block_operator_mono Σ kn md selc v As)).
 unfold block_operator; cbn. rw sb fb. exists k. rw fk. exists values. split; [|exact code].
 refine (fields_transport_bwd _ _ _ _ _ 0 values c' fields). intros j0 a h b0 e0. exact (h b0 e0).
Qed.

(** Two corresponding block shapes have equal semantics along [copies]. *)
Theorem block_realization b j : blocks_corr ->
 #|As| = md.(ind_npars) -> pars_fit g md w As ->
 #|Bs| = mt.(ind_npars) -> pars_fit g mt w Bs ->
 nth_error copies b = Some j ->
 block_original Σ kt j v Bs ≡ block_original Σ kn b v As.
Proof.
 intros corr lc pc lt pt e. have c := corr b j e. revert c.
 destruct (selc b) eqn:sb; [|intros []]. destruct (selt j) eqn:st; intro c; [|destruct c].
 have fc := block_fixed_point Σ modeled kn md selc shc declared_c v valid As b.
 have ft := block_fixed_point Σ modeled kt mt selt sht declared_t v valid Bs j.
 apply ZFext; intros x member.
 - apply (sndS (fc x lc pc sb)).
   exact (block_transport_bwd corr j x (fstS (ft x lt pt st) member) b e).
 - apply (sndS (ft x lt pt st)).
   exact (block_transport_fwd corr b x (fstS (fc x lc pc sb) member) j e).
Qed.
End Transport.

(** ** Finite targets are block shapes *)

Lemma finite_context_nondep target fields : forall q, nondep_fields q (finite_context target fields) = true.
Proof. induction fields as [|[na i] fields IH]; intro q; cbn; [reflexivity|exact (IH (S q))]. Qed.
Lemma finite_target_block_shape target families sel : block_shape target (finite_target target families) sel.
Proof.
 split; [reflexivity|reflexivity|constructor|].
 intros b body _ found.
 have count := finite_body_count target families.
 destruct (nth_error families b) as [fam|] eqn:ff; cycle 1.
 { apply nth_error_None in ff. rw -count in ff. apply nth_error_None in ff. rw ff in found. discriminate. }
 rw (finite_body_lookup target families b fam ff) in found. inversion found; subst body. clear found.
 split; [reflexivity|]. intros k cd cfound.
 cbn [nested_declaration_body finite_family_view nbv_constructors ind_ctors] in cfound.
 rw !nth_error_map in cfound.
 destruct (nth_error fam.(ff_constructors) k) as [[name fields]|]; cbn in cfound; [|discriminate].
 inversion cfound; subst cd; clear cfound. cbn.
 rw finite_constructor_fields List.rev_involutive.
 split; [exact (finite_constructor_result fields)|exact (finite_context_nondep target fields 0)].
Qed.
Lemma finite_target_pars_fit {cf : checker_flags} (Σ : global_env) target families w :
 pars_fit (genv_of Σ.(declarations)) (finite_target target families) w [].
Proof. split; exact ttS. Qed.
Lemma finite_uniform_rec target sel q i :
 uniform_rec target sel 0 q (tInd (mkInd target i) [] []) = if sel i then Some i else None.
Proof. cbn. rw eqb_refl. cbn. destruct (sel i); reflexivity. Qed.

(** ** Completed finite targets realize every MVP container *)

Section Completed.
Context {cf : checker_flags} (Σ : global_env) (wellformed : wf Σ) (modeled : env_model Σ)
 target families (target_declared : declared_minductive Σ target (finite_target target families))
 v (valid : satisfies v (global_ext_constraints (Σ,Monomorphic_ctx)))
 kn md (supported : SupportedNestedSpec.nested_container md md.(ind_npars) = true)
 (monomorphic : md.(ind_universes) = Monomorphic_ctx)
 (source_declared : declared_minductive Σ kn md)
 (copies : list nat) (As : list ZFSet)
 (length : #|As| = md.(ind_npars))
 (parameters : pars_fit (genv_of Σ.(declarations)) md (subst_instance_valuation [] v) As).
Let completed := finite_completed Σ target v.
Let source_shape := nested_container_block_shape kn md (fun _ => true) supported monomorphic.

(** The container (any block accepted by [nested_container]) at the
    parameters [As] is the completed copy family, provided the copy families
    correspond to the container's bodies field by field. *)
Theorem completed_block_realization b j :
 blocks_corr Σ kn md (fun _ => true) target (finite_target target families) (finite_copy_list copies) v copies As [] ->
 nth_error copies b = Some j ->
 completed j ≡ block_original Σ kn b v As.
Proof.
 intros corr found.
 exact (block_realization Σ modeled kn md (fun _ => true) source_shape source_declared
   target (finite_target target families) (finite_copy_list copies)
   (finite_target_block_shape target families (finite_copy_list copies)) target_declared
   v valid copies As [] b j corr length parameters eq_refl (finite_target_pars_fit Σ target families _) found).
Qed.
(** Smallness of every container body at its declared sort. *)
Theorem completed_block_small b body : nth_error md.(ind_bodies) b = Some body -> ind_informative body ->
 block_original Σ kn b v As ∈ 𝕍 (lvl (subst_instance_valuation [] v) body.(ind_sort)).
Proof.
 intros found inform.
 destruct (bs_bodies _ _ _ source_shape b body eq_refl found) as [informative _].
 exact (block_family_small Σ modeled kn md (fun _ => true) source_shape source_declared v valid wellformed
   As b body found inform informative parameters).
Qed.
End Completed.

End ModelNestedBlockRealization.
