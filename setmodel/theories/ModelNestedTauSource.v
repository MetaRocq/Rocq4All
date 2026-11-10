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

End TContainer.

End TauSource.
End ModelNestedTauSource.
