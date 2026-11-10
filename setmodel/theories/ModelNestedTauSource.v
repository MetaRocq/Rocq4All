(** * The source block read through τ (milestone G6b, S1)

    For a block whose container occurrences capture earlier fields, the
    source inductive is interpreted by the τ-image of its compiled target
    ([nested_tau_step]).  This file proves that this interpretation is the
    constructor semantics of the source declaration:

    - [tau_img_small]: the τ-image family is small (replacement along the
      functional relation τ);
    - the key arguments of a compiled copy fit the container parameters;
    - a container occurrence with captures denotes the τ-image of its copy;
    - every source constructor corresponds to its compiled constructor.

    No axiom, no admitted statement. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive ModelCase ModelRel.
From MetaRocq.SetModel Require Import NestedMutualDeclarations ModelNestedGenv ModelNestedContainerRealization.
From MetaRocq.SetModel Require Import ModelTelescope NestedMvpCompile NestedMvpTarget.
From MetaRocq.PCUIC Require Import PCUICInductiveRenamingFacts PCUICWeakeningEnv.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualSyntax NestedMvpInfer NestedMvpIContainer NestedMvpILead ModelNestedMvpCorr.
From MetaRocq.SetModel Require Import NestedMvpCtorTyping NestedMvpBodyCheck.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelNestedIndexedRealization ModelGenericBlockRealization.
From MetaRocq.SetModel Require Import ModelNestedSourceTransfer ModelNestedNewInd ModelNestedTau ModelNestedTauCopy ModelNestedTauGenv ModelNestedTauCorr.

Set Default Goal Selector "!".

Module ModelNestedTauSource (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedTauCorr.ModelNestedTauCorr Z C.
Import L.
Import Tau.
Import TauCopy.
Import TauGenv.
Import TauCorr.

Module TauSource.

(** ** The τ-image family is small *)
Section Small.
Context {cf : checker_flags} (Σ : global_env) (g : genv) (modeled : realized_env_model Σ g)
 kn md sel (shape : iblock_shape md sel)
 (declared : declared_minductive Σ kn md)
 φ u (instance : consistent_instance_ext (Σ,φ) md.(ind_universes) u)
 v (valid : satisfies v (global_ext_constraints (Σ,φ)))
 (caps : nat -> nat) (nopi : tau_nopib kn md sel = true) (wellformed : wf Σ).

Theorem tau_img_small As Is b body : #|As| = md.(ind_npars) -> sel b = true ->
 nth_error md.(ind_bodies) b = Some body ->
 pars_fit g md (subst_instance_valuation u v) As ->
 tau_img g kn md sel caps u v As b Is ∈ 𝕍 (lvl (subst_instance_valuation u v) body.(ind_sort)).
Proof.
 intros length selected eb fit.
 set (n := lvl (subst_instance_valuation u v) body.(ind_sort)).
 set (X := iblock_original g kn b u v As Is).
 set (f := fun x => { y ϵ 𝕍 n ∣ tau_rel g kn md sel caps u v As (b, (Is, (x, y))) }).
 assert (di : declared_inductive Σ (mkInd kn b) md body) by (split; [exact declared|exact eb]).
 assert (e : tau_img g kn md sel caps u v As b Is ≡ ⋃ (repl X f)).
 { apply ZFext; intros y hy.
   - destruct (fstS (tau_img_spec Σ g modeled kn md sel shape declared φ u instance v valid caps nopi wellformed
                      As Is b y length selected) hy) as [x [hx r]].
     apply (sndS (ZFinunion _ _)). exists (f x). split; [apply (sndS (in_repl _ _ _)); exists x; split; [exact hx|reflexivity]|].
     apply ZFincomp. split; [|exact r].
     unfold tau_img in hy. rewrite eb in hy. apply ZFincomp in hy. exact (fstS hy).
   - destruct (fstS (ZFinunion _ _) hy) as [s [hs ys]].
     destruct (fstS (in_repl _ _ _) hs) as [x [hx es]].
     have ys' := transpS (fun s => y ∈ s) es ys. apply ZFincomp in ys'.
     apply (sndS (tau_img_spec Σ g modeled kn md sel shape declared φ u instance v valid caps nopi wellformed
                    As Is b y length selected)).
     exists x. split; [exact hx|exact (sndS ys')]. }
 apply (transpS (fun S => S ∈ 𝕍 n) (sym e)).
 destruct body.(ind_ctors) as [|c0 cs0] eqn:ctors.
 - assert (empty : ⋃ (repl X f) ≡ ∅).
   { apply ZFext; intros y hy; [|destruct (ZFinempty _ hy)].
     destruct (fstS (ZFinunion _ _) hy) as [s [hs ys]].
     destruct (fstS (in_repl _ _ _) hs) as [x [hx es]].
     destruct (rm_noctors _ _ modeled (mkInd kn b) md body u v (As ++ Is) x di ctors hx) as [ff]. destruct ff. }
   apply (transpS (fun S => S ∈ 𝕍 n) (sym empty)). apply empty_in_univ.
 - assert (inf : ind_informative body) by (left; rewrite ctors; discriminate).
   assert (fit' : pars_fit g md (subst_instance_valuation u v) (As ++ Is)).
   { unfold pars_fit in *. rewrite length_app -length. 
     replace (#|As| <=? #|As| + #|Is|) with true by (symmetry; apply Nat.leb_le; lia).
     split; [exact ttS|]. rewrite firstn_app_len. destruct fit as [_ fit]. rewrite firstn_all2 in fit; [lia|]. exact fit. }
   have small := GR.realized_completed_family_small Σ g modeled φ (mkInd kn b) md body u v (As ++ Is) di inf
     (proj1 (ibs_bodies _ _ shape b body eb)) instance valid
     (instance_valuation_satisfies Σ Σ φ md.(ind_universes) u v wellformed eq_refl
        (rm_udecl _ _ modeled kn md declared) instance valid) fit'.
   apply union_in_univ.
   + apply repl_in_univ; [exact small|]. intros x hx.
     have hxn : x ∈ 𝕍 n := ZFuniv_trans _ _ _ hx small.
     have lp := fstS (iblock_fixed_point Σ g modeled kn md sel shape declared φ u instance v valid As Is b x length fit selected) hx.
     destruct (tau_total g kn md sel caps u v As nopi (b, (Is, x)) lp) as [y0 r0]. cbn in r0.
     have y0n : y0 ∈ 𝕍 n := tau_rank g kn md sel caps u v As n nopi _ r0 hxn.
     assert (es : f x ≡ setSingl y0).
     { apply ZFext; intros y hy.
       - apply ZFincomp in hy. have ey := tau_functional g kn md sel caps u v As _ r0 y (sndS hy). cbn in ey.
         apply (sndS (ZFinpairing _ _ _)). left. exact (sym ey).
       - destruct (fstS (ZFinpairing _ _ _) hy) as [ey|ey]; apply ZFincomp;
           (split; [exact (transpS (fun z => z ∈ 𝕍 n) (sym ey) y0n)|
                    exact (transpS (fun z => tau_rel g kn md sel caps u v As (b, (Is, (x, z)))) (sym ey) r0)]). }
     apply (transpS (fun S => S ∈ 𝕍 n) (sym es)). apply ZFuniv_pair; exact y0n.
   + intros s hs. destruct (fstS (in_repl _ _ _) hs) as [x [hx es]].
     apply (transpS (fun S => S ∈ 𝕍 n) (sym es)).
     have hxn : x ∈ 𝕍 n := ZFuniv_trans _ _ _ hx small.
     have lp := fstS (iblock_fixed_point Σ g modeled kn md sel shape declared φ u instance v valid As Is b x length fit selected) hx.
     destruct (tau_total g kn md sel caps u v As nopi (b, (Is, x)) lp) as [y0 r0]. cbn in r0.
     have y0n : y0 ∈ 𝕍 n := tau_rank g kn md sel caps u v As n nopi _ r0 hxn.
     assert (es' : f x ≡ setSingl y0).
     { apply ZFext; intros y hy.
       - apply ZFincomp in hy. have ey := tau_functional g kn md sel caps u v As _ r0 y (sndS hy). cbn in ey.
         apply (sndS (ZFinpairing _ _ _)). left. exact (sym ey).
       - destruct (fstS (ZFinpairing _ _ _) hy) as [ey|ey]; apply ZFincomp;
           (split; [exact (transpS (fun z => z ∈ 𝕍 n) (sym ey) y0n)|
                    exact (transpS (fun z => tau_rel g kn md sel caps u v As (b, (Is, (x, z)))) (sym ey) r0)]). }
     apply (transpS (fun S => S ∈ 𝕍 n) (sym es')). apply ZFuniv_pair; exact y0n.
Qed.
End Small.

(** ** The key arguments of a copy fit the container parameters *)
Section KeyFit.
Context {cf : checker_flags} (Σ : global_env) (wellformed : wf Σ) (g0 : genv) (hg0 : genv_ok g0)
 (tg : kername) (mt : mutual_inductive_body) (caps : nat -> nat)
 (nopi : tau_nopib tg mt xpredT = true) (sht : iblock_shape mt xpredT)
 (modeled : realized_env_model Σ (block_step g0 tg mt)) (declared : declared_minductive Σ tg mt)
 φ ut (instance : consistent_instance_ext (Σ,φ) mt.(ind_universes) ut)
 v (valid : satisfies v (global_ext_constraints (Σ,φ)))
 (m : nat) (capTs : list term) (Bs cs : list ZFSet)
 (capTs_length : #|capTs| = m) (cs_length : #|cs| = m) (Bs_length : #|Bs| = mt.(ind_npars))
 (Bs_fit : pars_fit (block_step g0 tg mt) mt (subst_instance_valuation ut v) Bs)
 (capTs_free : forallb (tau_free tg 0) capTs = true)
 (cs_fit : forall p B, nth_error capTs p = Some B ->
   nth p cs ∅ ∈ interp (block_step g0 tg mt) (subst_instance_valuation ut v) junk B).
Let gt := block_step g0 tg mt.
Let g' := tau_target_genv g0 tg mt caps.
Let wt := subst_instance_valuation ut v.
Let Ecap := tau_cap_env g0 tg mt v ut m Bs cs.
Let count := ibs_count _ _ sht.
Let pars := ibs_parameters _ _ sht.
Let ut_length := consistent_instance_length instance.

Definition tau_direct_arg (ui : Instance.t) (a : term) (p : context_decl) : Prop :=
 exists j body, a = tInd (mkInd tg j) (abstract_instance mt.(ind_universes)) (container_args mt.(ind_npars) m) /\
  nth_error mt.(ind_bodies) j = Some body /\ subst_instance ui p.(decl_type) = tSort body.(ind_sort).
Definition tau_closed_arg (ui : Instance.t) (a : term) (p : context_decl) : Prop :=
 mvp_closed_arg_okb Σ.(declarations) ui a p = true /\ tau_free tg 0 a = true.
Definition tau_lam_arg (ui : Instance.t) (a : term) (p : context_decl) : Prop :=
 exists na na' sA j body A,
  a = tLambda na sA (Sort.super body.(ind_sort)) A (tSort body.(ind_sort))
        (tInd (mkInd tg j) (abstract_instance mt.(ind_universes)) (container_args mt.(ind_npars) (S m))) /\
  nth_error mt.(ind_bodies) j = Some body /\
  subst_instance ui p.(decl_type) = tProd na' sA (Sort.super body.(ind_sort)) A (tSort body.(ind_sort)) /\
  tau_free tg 0 A = true.
Definition tau_cap_arg (ui : Instance.t) (a : term) (p : context_decl) : Prop :=
 exists j B, a = tRel j /\ j < m /\ nth_error capTs (m - S j) = Some B /\ subst_instance ui p.(decl_type) = B.
Definition tau_arg_g (ui : Instance.t) (a : term) (p : context_decl) : Prop :=
 p.(decl_body) = None /\ (tau_direct_arg ui a p \/ tau_closed_arg ui a p \/ tau_lam_arg ui a p \/ tau_cap_arg ui a p).

Lemma tau_cap_env_pars i : Ecap (m + i) ≡ penv gt wt mt Bs i.
Proof.
 unfold Ecap, tau_cap_env. destruct (Nat.ltb_spec (m + i) m); [lia|].
 replace (m + i - m) with i by lia. reflexivity.
Qed.

Lemma tau_direct_small E q j body : (forall i, E (q + i) ≡ penv gt wt mt Bs i) ->
 nth_error mt.(ind_bodies) j = Some body ->
 interp g' wt E (tInd (mkInd tg j) (abstract_instance mt.(ind_universes)) (container_args mt.(ind_npars) q))
  ∈ interp_sort wt body.(ind_sort).
Proof.
 intros hE found.
 rw (interp_sort_relevant_lvl wt _ (proj1 (ibs_bodies _ _ sht j body found))).
 have e := tau_rec_interp g0 hg0 tg mt caps nopi count pars ut v ut_length Bs Bs_length q E j [] hE.
 rewrite app_nil_r in e.
 refine (transpS (fun X => X ∈ _) (sym e) _).
 exact (tau_img_small Σ gt modeled tg mt xpredT sht declared φ ut instance v valid caps nopi wellformed
          Bs [] j body Bs_length eq_refl found Bs_fit).
Qed.

Lemma tau_arg_mem ui (cu : closedu_instance 0 ui) a p γ : tau_arg_g ui a p ->
 interp g' wt Ecap a ∈ interp gt (subst_instance_valuation ui v) γ p.(decl_type).
Proof.
 intros [_ [h|[h|[h|h]]]].
 - destruct h as (j & body & -> & found & hty).
   refine (transpS (fun X => _ ∈ X) (interp_closedu_instance gt ui ut v γ _ (rm_ok _ _ modeled) cu) _).
   rw hty. exact (tau_direct_small Ecap m j body tau_cap_env_pars found).
 - destruct h as [hc hfree].
   refine (transpS (fun X => X ∈ _) (sym (tau_free_interp g0 tg mt caps ut v 0 a Ecap hfree)) _).
   exact (GR.mvp_closed_arg_mem Σ wellformed gt modeled φ ut v valid ui a p Ecap γ hc).
 - destruct h as (na & na' & sA & j & body & A & -> & found & hty & hfree).
   refine (transpS (fun X => _ ∈ X) (interp_closedu_instance gt ui ut v γ _ (rm_ok _ _ modeled) cu) _).
   rw hty.
   have hsp : Sort.is_propositional (Sort.super body.(ind_sort)) = false by destruct (ind_sort body).
   cbn [interp]. rw hsp.
   assert (eA : interp g' wt Ecap A ≡ interp gt wt γ A).
   { refine (trans (tau_free_interp g0 tg mt caps ut v 0 A Ecap hfree) _).
     exact (interp_closed gt wt 0 A Ecap γ _ hfree (fun n hn => match Nat.nlt_0_r n hn with end)). }
   refine (transpS (fun X => lam X _ ∈ setPi _ (interp gt wt γ A) _) (sym eA) _).
   apply lam_in_pi.
   + intros _ _. apply lvl_product_cod; [exact hsp|]. unfold interp_sort. rw to_csort_super.
     destruct (Sort.to_csort _ (ind_sort body)); [apply prop_in_univ|apply prop_in_univ|apply ZFuniv_hierarchy].
   + intros x _.
     refine (tau_direct_small (scons x Ecap) (S m) j body _ found).
     intros i. exact (tau_cap_env_pars i).
 - destruct h as (j & B & -> & hj & hB & hty).
   refine (transpS (fun X => _ ∈ X) (interp_closedu_instance gt ui ut v γ _ (rm_ok _ _ modeled) cu) _).
   rw hty.
   have hfree : tau_free tg 0 B = true := proj1 (forallb_forall _ _) capTs_free B (nth_error_In _ _ hB).
   refine (transpS (fun X => _ ∈ X) (interp_closed gt wt 0 B junk γ _ hfree (fun n hn => match Nat.nlt_0_r n hn with end)) _).
   cbn [interp]. unfold Ecap, tau_cap_env. destruct (Nat.ltb_spec j m) as [_|]; [|lia].
   rewrite rev_nth; [lia|]. rewrite cs_length. exact (cs_fit _ _ hB).
Qed.

Lemma tau_args_tsat ui (cu : closedu_instance 0 ui) args ps γ :
 Forall2 (tau_arg_g ui) args ps -> tsat gt (subst_instance_valuation ui v) ps γ (map (interp g' wt Ecap) args).
Proof.
 intros h. induction h as [|a p args ps ha _ IH] in γ |- *; [exact ttS|].
 cbn. rw (proj1 ha). split; [|exact (IH _)]. exact (tau_arg_mem ui cu a p γ ha).
Qed.

Theorem tau_key_pars_fit ui (cu : closedu_instance 0 ui) cmd args :
 #|cmd.(ind_params)| = cmd.(ind_npars) ->
 Forall2 (tau_arg_g ui) args (List.rev cmd.(ind_params)) ->
 pars_fit gt cmd (subst_instance_valuation ui v) (map (interp g' wt Ecap) args).
Proof.
 intros hn hargs. have hlen := Forall2_length hargs. rw List.length_rev in hlen.
 split.
 - rw length_map hlen hn Nat.leb_refl. exact ttS.
 - rw firstn_all2; [rw length_map; lia|]. exact (tau_args_tsat ui cu args _ junk hargs).
Qed.
End KeyFit.

(** ** A field without occurrence of the block is fixed *)
Lemma no_ind_occ_fixed tg sel uv n q t : no_ind_occ tg t -> classify_ifield tg sel uv n q t = ik_fixed.
Proof.
 intros h. unfold classify_ifield, indexed_rec.
 destruct t as [| | | | |na s1 s2 X B| | | | | | | | | | |]; try reflexivity.
 - cbn in h. move: h => /andP [_ hB]. destruct (Sort.is_propositional s2); [reflexivity|].
   destruct B; try reflexivity. cbn in hB. move: hB => /andP [hne _].
   destruct (eqb_spec (inductive_mind ind) tg) as [e|]; [|reflexivity].
   rw e eqb_refl in hne. discriminate.
 - cbn in h. move: h => /andP [hne _].
   destruct (eqb_spec (inductive_mind ind) tg) as [e|]; [|reflexivity].
   rw e eqb_refl in hne. discriminate.
Qed.

(** ** The source block of a compiled target with captures *)
Lemma mvp_cap_index_nth occ i : In i occ -> nth (mvp_cap_index occ i) occ 0 = i.
Proof.
 induction occ as [|j occ IH]; cbn; [intros []|]. intros h.
 destruct (Nat.eqb_spec i j) as [->|neq]; [reflexivity|]. apply IH. destruct h; [congruence|assumption].
Qed.

Lemma mvp_cap_index_lt occ i : In i occ -> mvp_cap_index occ i < #|occ|.
Proof.
 induction occ as [|j occ IH]; cbn; [intros []|]. intros h.
 destruct (Nat.eqb_spec i j) as [->|neq]; [lia|]. apply -> Nat.succ_lt_mono. apply IH. destruct h; [congruence|assumption].
Qed.

(** Abstracting the captured variables of a key argument. *)
Lemma interp_abstract g w E E' occ q a :
 (forall i, i < q -> ~ In i occ -> noccur_between i 1 a) ->
 (forall i, In i occ -> i < q -> E' (mvp_cap_index occ i) ≡ E i) ->
 (forall i, E' (#|occ| + i) ≡ E (q + i)) ->
 interp g w E a ≡ interp g w E' (mvp_abstract occ q a).
Proof.
 intros hno hcap hsh. unfold mvp_abstract. apply sym.
 refine (trans (interp_subst g w _ 0 _ _) _).
 refine (trans (interp_lift g w _ _ _ _) _).
 apply (interp_noccur g w a (fun i => (i <? q) && negb (existsb (Nat.eqb i) occ))).
 - intros k hk. move: hk => /andP [/Nat.ltb_lt hk hn]. apply hno; [exact hk|]. intro hin.
   have ex : existsb (Nat.eqb k) occ = true.
   { apply existsb_exists. exists k. split; [exact hin|apply Nat.eqb_refl]. }
   rewrite ex in hn. discriminate.
 - intros i hi. cbv beta. unfold subst_env. rewrite length_map length_seq.
   destruct (Nat.ltb_spec i q) as [lt|ge].
   + cbn in hi. apply negb_false_iff in hi.
     destruct (Nat.ltb_spec i 0); [lia|]. rewrite Nat.sub_0_r.
     destruct (Nat.ltb_spec i q); [|lia].
     set f := fun i => if existsb (Nat.eqb i) occ then tRel (mvp_cap_index occ i) else tRel 0.
     rewrite (nth_indep _ (tRel 0) (f 0)); [rewrite length_map length_seq; lia|].
     rewrite (map_nth f (seq 0 q) 0 i).
     rewrite seq_nth; [lia|]. cbn [Nat.add]. unfold f. rewrite hi. cbn [interp].
     apply hcap; [|exact lt]. apply existsb_exists in hi as [x [hx ex]]. apply Nat.eqb_eq in ex. now subst x.
   + destruct (Nat.ltb_spec (#|occ| + i) 0); [lia|]. rewrite Nat.sub_0_r.
     destruct (Nat.ltb_spec (#|occ| + i) q); [lia|].
     replace (#|occ| + i - q) with (#|occ| + (i - q)) by lia.
     refine (trans (hsh _) _). now replace (q + (i - q)) with i by lia.
Qed.

Lemma mvp_abstract_rename f occ q a :
 nested_map_names f (mvp_abstract occ q a) = mvp_abstract occ q (nested_map_names f a).
Proof.
 unfold mvp_abstract. rewrite nested_map_names_subst nested_map_names_lift map_map. f_equal.
 apply map_ext. intro i. now destruct existsb.
Qed.

Section TContainer.
Context {cf : checker_flags} (univs : ContextSet.t) (retro : Retroknowledge.t)
  (rest : global_declarations) (kn tg : kername) (md : mutual_inductive_body) (g0 : genv) (hg0 : genv_ok g0)
  (caps : nat -> nat).
Let mt := mvp_compile rest kn tg md.
Let Σt := mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro.
Let Σr := mk_global_env univs rest retro.
Let gt := block_step g0 tg mt.
Let g' := tau_target_genv g0 tg mt caps.
Let gs := nested_tau_step g0 kn tg mt caps #|md.(ind_bodies)|.
Context (wft : wf Σt) (modeled : realized_env_model Σt gt)
  (wfr : wf Σr) (modeled0 : realized_env_model Σr g0)
  (ne : kn <> tg) (ftg : fresh_global tg rest)
  (sht : iblock_shape mt xpredT)
  (mono : md.(ind_universes) = Monomorphic_ctx)
  (copy : mvp_copy_capb rest kn tg md = true)
  (keys_consistent : forall k cmd, In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
     consistent_instance_ext (mk_global_env univs rest retro, md.(ind_universes)) cmd.(ind_universes) k.1.2)
  φ v (valid : satisfies v (global_ext_constraints (Σt, φ)))
  (blk : tau_block_okb tg mt = true).
Let w := subst_instance_valuation [] v.
Let np := #|md.(ind_params)|.

Lemma tau_lookup_rest c d : lookup_global rest c = Some d -> lookup_global (declarations Σt) c = Some d.
Proof.
 intros h. cbn. case: eqb_spec => [e|_]; [|exact h]. subst c.
 move: ftg => /fresh_global_iff_lookup_global_None. congruence.
Qed.

(** A term checked in the rest of the environment does not mention the target. *)
Lemma tau_free_of_check x T : mvp_check (lookup_global rest) mvp_mono_inst [] x T -> mvp_univ_free x ->
  tau_free tg 0 x = true.
Proof.
 intros hck hfree.
 have ht : (Σr, φ) ;;; [] |- x : T.
 { exact (mvp_check_sound _ _ (Σr, φ) (fun _ => eq_refl) (mvp_mono_inst_sound _) [] x _ hck localenv_nil (mvp_univ_free_wf _ x hfree)). }
 have hw := ((realized_sound_in Σr g0 φ Σr modeled0 wfr eq_refl).1 [] x _ ht).1.
 unfold tau_free. refine (wfm_impl _ _ 0 x _ hw).
 intros c hc. destruct (eqb_spec c tg) as [e|]; [|reflexivity].
 exfalso. exact (declared_name_fresh univs retro tg rest c ftg hc e).
Qed.

Lemma tau_target_npars : mt.(ind_npars) = np.
Proof. by rw /mt /= /mvp_params List.length_rev length_map. Qed.

(** The capture telescope of a key is free of the target. *)
Lemma tau_caps_free capsk : mvp_cap_telescope_okb rest capsk = true ->
  forallb (tau_free tg 0) (map nb_type capsk) = true.
Proof.
 intros h. apply forallb_forall. intros B hB. apply in_map_iff in hB as [nb [<- hnb]].
 apply in_rev in hnb. destruct (In_nth_error _ _ hnb) as [j hj].
 destruct (mvp_cap_telescope_okb_nth rest capsk j nb h hj) as (_ & hfree & _ & hck & _).
 exact (tau_free_of_check _ _ hck hfree).
Qed.

(** The key arguments accepted by the capture check have one of the four
    semantic forms. *)
Lemma tau_args_of_capb capsk k cmd : forallb is_assumption cmd.(ind_params) ->
  mvp_args_capb rest tg md capsk k cmd = true ->
  Forall2 (tau_arg_g Σt tg mt #|capsk| (map nb_type capsk) k.1.2) k.2 (List.rev cmd.(ind_params)).
Proof.
 intros hpa hargs. unfold mvp_args_capb in hargs. apply andb_prop in hargs as [hargs htel].
 apply All_Forall.forallb2_Forall2 in hargs.
 have hpa' : forall d, In d (List.rev cmd.(ind_params)) -> d.(decl_body) = None.
 { intros d hd. apply In_rev in hd. have := proj1 (forallb_forall _ _) hpa d hd. rw /is_assumption. by destruct (decl_body d). }
 induction hargs as [|a p args ps h _ IH]; constructor.
 - split; [exact (hpa' p (or_introl eq_refl))|].
   unfold mvp_arg_capb in h.
   destruct (mvp_direct_arg_mb tg md #|capsk| k.1.2 a p) eqn:e1.
   { left. destruct (mvp_direct_arg_mb_inv _ _ _ _ _ _ e1) as (j & b & -> & hb & ht & _).
     eexists j, _. split; [|split; [exact (mvp_compile_original_body rest kn tg md j b hb)|exact ht]].
     rw tau_target_npars. reflexivity. }
   destruct (mvp_closed_arg_okb rest k.1.2 a p) eqn:e2.
   { right; left. split.
     - move: e2. rw /mvp_closed_arg_okb. move=> /andP [h1 h2]. rw h1 /=. exact (mvp_check_mono _ _ _ tau_lookup_rest _ _ _ h2).
     - move: e2. rw /mvp_closed_arg_okb. move=> /andP [/andP [/andP [/andP [_ hfree] _] _] hck].
       exact (tau_free_of_check _ _ hck hfree). }
   destruct (mvp_lam_arg_mb rest tg md #|capsk| k.1.2 a p) eqn:e3.
   { right; right; left.
     destruct (mvp_lam_arg_mb_inv _ _ _ _ _ _ _ e3) as (na & na' & sA & b & j & bd & A & -> & ep & hrel & hcu & hfree & hca & hck & hr & hb & eb & hbi).
     subst b. have hc := mvp_compile_original_body rest kn tg md j bd hb.
     refine (ex_intro _ na (ex_intro _ na' (ex_intro _ sA (ex_intro _ j (ex_intro _ _ (ex_intro _ A (conj _ (conj hc (conj ep _))))))))).
     - rw tau_target_npars. reflexivity.
     - exact (tau_free_of_check _ _ hck hfree). }
   right; right; right. cbn in h.
   destruct (mvp_cap_arg_okb_inv _ _ _ _ h) as (j & nb & -> & hj & hty & _).
   destruct (nth_error_rev_some _ _ _ hj) as [hlt hj'].
   exists j, (nb_type nb). split; [reflexivity|split; [exact hlt|split; [|exact (eq_sym hty)]]].
   rw nth_error_map hj'. reflexivity.
 - apply IH. intros d hd. exact (hpa' d (or_intror hd)).
Qed.

(** G6b: a container occurrence with captures denotes the value-indexed copy
    it is compiled to, at the values of its captured fields. *)
Theorem tau_container_field_transfer g q t ind k Bs Es :
  mvp_occurrence rest kn tg g q t = Some (ind, k) -> In k (mvp_keys rest kn tg md) ->
  (forall ind' u args, t = tInd ind' u args ->
     forallb (mvp_key_dep_okb q) (firstn (mvp_ind_npars rest ind' args) args)) ->
  src_occb kn tg #|md.(ind_bodies)| t ->
  #|Bs| = np -> pars_fit gt mt w Bs -> (forall i, Es (q + i) ≡ penv gt w mt Bs i) ->
  #|mvp_occ_captures rest q t| = #|mvp_key_caps rest kn tg md k| ->
  (forall p B, nth_error (map nb_type (mvp_key_caps rest kn tg md k)) p = Some B ->
     nth p (map Es (List.rev (mvp_occ_captures rest q t))) ∅ ∈ interp gt w junk B) ->
  (forall cmd, mvp_container rest k = Some cmd ->
     tau_icopies_certb tg mt k.1.1 cmd xpredT k.1.2 (mvp_copy_indices rest kn tg md k cmd)
       #|mvp_key_caps rest kn tg md k| k.2 (map nb_type (mvp_key_caps rest kn tg md k)) = true) ->
  (forall cmd b j, mvp_container rest k = Some cmd ->
     nth_error (mvp_copy_indices rest kn tg md k cmd) b = Some j -> caps j = #|mvp_key_caps rest kn tg md k|) ->
  interp gs w Es t ≡
  interp g' w Es (nested_field_target tg (mvp_instance md) #|mvp_originals rest kn tg md|
    (mvp_original_field rest kn tg md g q t)).
Proof.
  intros hocc hin hdep htg hl fit hγ caplen csfit cert capscopies.
  rewrite /mvp_original_field hocc.
  move: hocc. rewrite /mvp_occurrence. destruct (mvp_iocc rest kn t) eqn:hn; [|discriminate]. destruct (g <=? q); [|discriminate].
  destruct t; try discriminate.
  destruct (mvp_iocc_split _ _ _ _ _ hn) as (cdecl & body & hlk & hb & hic & hnp' & hlen' & _ & _ & hneq').
  intros heq; injection heq; clear heq; intros hk hind; subst ind k.
  specialize (hdep _ _ _ eq_refl).
  have hcomp := mvp_occ_captures_complete rest q ind0 ui args.
  unfold mvp_occ_captures in *. rewrite /mvp_occ_indices.
  rewrite ?hnp' in hdep hin caplen csfit cert capscopies hcomp |- *.
  set (P := firstn (ind_npars cdecl) args) in *.
  set (I := skipn (ind_npars cdecl) args).
  set (occ := mvp_dedup_nat _) in *.
  have hsplit : args = P ++ I by rewrite /P /I firstn_skipn.
  have hPl : #|P| = ind_npars cdecl by rewrite /P length_firstn; lia.
  have hics := proj1 (mvp_icontainer_spec _) hic.
  have count := ics_count _ hics. have hpar0 := ics_parameters _ hics.
  have hass : forallb is_assumption (ind_params cdecl) by apply/forallb_assumption_spec.
  have ishc : iblock_shape cdecl xpredT := mvp_icontainer_iblock_shape cdecl xpredT hic.
  clear hnp' hn.
  destruct ind0 as [C b]. cbn [inductive_mind inductive_ind fst snd] in *.
  have hneq : negb (C == kn) by destruct (eqb_spec C kn); [contradiction|reflexivity].
  set (k2 := map (fun a => nested_map_names (mvp_rename kn tg) (mvp_abstract occ q a)) P) in *.
  have hcmd : mvp_container rest (C, ui, k2) = Some cdecl by rewrite /mvp_container /= hlk.
  specialize (cert _ hcmd).
  set (capsk := mvp_key_caps rest kn tg md (C, ui, k2)) in *.
  destruct (proj1 (mvp_copy_capb_spec rest kn tg md copy) _ _ hin hcmd) as (cu & hargs & _).
  cbn [fst snd] in hargs, cert, cu.
  have htel : mvp_cap_telescope_okb rest capsk = true by destruct (andb_prop _ _ hargs).
  have capfree := tau_caps_free capsk htel.
  have hF2 := tau_args_of_capb capsk (C, ui, k2) cdecl hass hargs. cbn [fst snd] in hF2.
  have nopi : tau_nopib tg mt xpredT = true by destruct (andb_prop _ _ blk).
  have dt : declared_minductive Σt tg mt by (rewrite /declared_minductive /lookup_env /=; now left).
  have eu : ind_universes mt = Monomorphic_ctx by (rewrite -mono; reflexivity).
  have instt : consistent_instance_ext (Σt, φ) mt.(ind_universes) [] by (rewrite eu; reflexivity).
  have hnpt : ind_npars mt = np := tau_target_npars.
  have dc : declared_minductive Σt C cdecl.
  { rewrite /declared_minductive /lookup_env /=. right. exact (lookup_global_Some_if_In _ _ _ hlk). }
  have instc : consistent_instance_ext (Σt, φ) (ind_universes cdecl) ui.
  { have h0 := keys_consistent _ _ hin hcmd. cbn [fst snd] in h0. rewrite mono in h0.
    have h1 : consistent_instance_ext (Σt, Monomorphic_ctx) (ind_universes cdecl) ui.
    { refine (weakening_env_consistent_instance _ _ _ _ _ _ h0).
      apply strictly_extends_decls_extends_subrel. split; cbn; try reflexivity.
      exists [(tg, InductiveDecl mt)]. reflexivity. }
    exact (consistent_instance_ext_mono_ext Σt φ _ ui h1). }
  set (m := #|capsk|) in *.
  set (cs := map Es (List.rev occ)) in *.
  have csl : #|cs| = m by rewrite /cs length_map List.length_rev.
  have ctl : #|map nb_type capsk| = m by rewrite length_map.
  have Bsl : #|Bs| = ind_npars mt by rewrite hnpt.
  pose (Ecap := tau_cap_env g0 tg mt v [] m Bs cs).
  pose (Ks := map (interp g' w Ecap) k2).
  have hlen : #|k2| = ind_npars cdecl by rewrite /k2 length_map.
  have hKs : #|Ks| = ind_npars cdecl by rewrite /Ks length_map.
  assert (fitK : pars_fit gt cdecl (subst_instance_valuation ui v) Ks).
  { exact (tau_key_pars_fit Σt wft g0 hg0 tg mt caps nopi sht modeled dt φ [] instt v valid m _ Bs cs
      ctl csl Bsl fit capfree csfit ui cu cdecl k2 count hF2). }
  set (J := #|ind_bodies md| + (mvp_base rest kn tg md (C, ui, k2) + b)).
  have hnth : nth_error (mvp_copy_indices rest kn tg md (C, ui, k2) cdecl) b = Some J.
  { rewrite /mvp_copy_indices nth_error_map nth_error_seq.
    have := nth_error_Some_length hb. destruct (Nat.ltb_spec b #|ind_bodies cdecl|); [|lia]. cbn. intros _. f_equal. rewrite /J. lia. }
  assert (hpen : forall i, i < ind_npars cdecl ->
     penv gt (subst_instance_valuation ui v) cdecl Ks i ≡ interp g' w Ecap (nth i (List.rev k2) (tRel 0))).
  { intros i hi. unfold penv, ptel.
    have hKl : #|Ks| = #|ind_params cdecl| by rewrite hKs count.
    have hi' : i < #|ind_params cdecl| by rewrite count.
    refine (trans (tenv_assumption_context gt _ cdecl.(ind_params) junk Ks (bodies_assumption_context _ hpar0) hKl i hi') _).
    rewrite /Ks -map_rev.
    rewrite (nth_indep _ ∅ (interp g' w Ecap (tRel 0))); [rewrite length_map List.length_rev; lia|].
    rewrite (map_nth (interp g' w Ecap)). reflexivity. }
  have utl : #|([] : Instance.t)| = #|abstract_instance (ind_universes mt)| by rewrite eu.
  pose proof (tb := tau_icopies_corr g0 hg0 tg mt caps nopi sht C cdecl xpredT v ui [] cu utl _ m k2 _ Ks Bs cs
    hlen ctl csl Bsl capfree csfit hpen blk cert).
  have cc : forall b' j', nth_error (mvp_copy_indices rest kn tg md (C, ui, k2) cdecl) b' = Some j' -> caps j' = m.
  { intros b' j' h. exact (capscopies cdecl b' j' hcmd h). }
  pose (Is := map (interp g' w Es) (map (nested_map_names (mvp_rename kn tg)) I)).
  pose proof (e4 := tau_copy_realization Σt gt modeled wft C cdecl xpredT ishc dc tg mt xpredT sht dt φ v valid ui instc
    [] instt caps nopi _ m Ks Bs cs cc csl hKs fitK Bsl fit b J Is tb hnth).
  have hok := rm_ok _ _ modeled.
  assert (e3u : forall ind l, g_ind gt ind ui w l ≡ g_ind gt ind ui v l).
  { intros ind l. destruct hok as [_ [hi _]]. apply (hi ind ui ui w v l). split; [reflexivity|]. intros i.
    rewrite -subst_instance_universe_val'. f_equal.
    destruct (nth_in_or_default i ui Universe.zero) as [hui| ->]; [|apply closedu_subst_instance_universe; reflexivity].
    apply closedu_subst_instance_universe. move/forallb_forall: cu. now apply. }
  have hCt : (C == tg) = false.
  { destruct (eqb_spec C tg) as [e|]; [|reflexivity]. subst C.
    move: ftg => /fresh_global_iff_lookup_global_None. congruence. }
  have hrn : mvp_rename kn tg C = C.
  { rewrite /mvp_rename. move: hneq. by case: eqb_spec. }
  have hinst : mvp_instance md = [] by rewrite /mvp_instance mono.
  cbn [nested_field_target fst snd]. rewrite hinst mvp_originals_length.
  refine (trans (GR.interp_rename_on _ _ gs g' w Es _ (nested_tau_step_rename_on g0 kn tg mt caps #|md.(ind_bodies)|)
    (src_occb_ok _ _ _ _ htg)) _).
  cbn [nested_map_names].
  change (GR.rename_to kn tg) with (mvp_rename kn tg).
  have hmi : nested_map_inductive (mvp_rename kn tg) (mkInd C b) = mkInd C b by rewrite /nested_map_inductive /= hrn.
  rewrite hmi.
  assert (eS : interp g' w Es (tInd (mkInd C b) ui (map (nested_map_names (mvp_rename kn tg)) args))
    ≡ iblock_original gt C b ui v Ks Is).
  { cbn [interp]. unfold g' at 1, tau_target_genv. cbn [g_ind inductive_mind inductive_ind]. rewrite hCt.
    unfold iblock_original.
    refine (trans (e3u _ _) _).
    rewrite {1}hsplit !map_app. fold Is.
    apply (fequal (fun l => g_ind gt (mkInd C b) ui v (l ++ Is))).
    rewrite /Ks /k2 !map_map. apply ST.map_eqS. intros a ha. cbv beta.
    rewrite mvp_abstract_rename.
    apply interp_abstract.
    - intros i hi hni. rewrite noccur_between_nested_map_names.
      move/forallb_forall: hdep => hd. have hda := hd _ ha. unfold mvp_key_dep_okb in hda.
      destruct (orb_prop _ _ hda) as [h0|hr].
      + apply (noccur_between_sub a 0 q i 1 h0); lia.
      + destruct a; try discriminate. cbn. apply Nat.ltb_lt in hr.
        have hno := hcomp _ ha hr.
        destruct (Nat.ltb_spec n i); [reflexivity|]. destruct (Nat.leb_spec (i + 1) n); [reflexivity|].
        exfalso. apply hni. now replace i with n by lia.
    - intros i hin' hi. unfold Ecap, tau_cap_env. have hlt := mvp_cap_index_lt occ i hin'.
      destruct (Nat.ltb_spec (mvp_cap_index occ i) m) as [_|]; [|lia].
      rewrite /cs -map_rev List.rev_involutive.
      rewrite (nth_indep _ ∅ (Es 0)); [rewrite length_map; lia|].
      rewrite (map_nth Es). rewrite mvp_cap_index_nth; [exact hin'|]. reflexivity.
    - intros i. unfold Ecap, tau_cap_env. destruct (Nat.ltb_spec (#|occ| + i) m); [lia|].
      assert (e : #|occ| + i - m = i) by lia. rewrite e. exact (sym (hγ i)). }
  refine (trans eS _). refine (trans (sym e4) _).
  have cnt := ibs_count _ _ sht. have pars := ibs_parameters _ _ sht.
  pose proof (h := tau_rec_interp g0 hg0 tg mt caps nopi cnt pars [] v utl Bs Bsl q Es J
    (map tRel (List.rev occ) ++ map (nested_map_names (mvp_rename kn tg)) I) hγ).
  rewrite map_app map_map in h. apply sym.
  rewrite eu hnpt in h. exact h.
Qed.

End TContainer.

End TauSource.
End ModelNestedTauSource.
