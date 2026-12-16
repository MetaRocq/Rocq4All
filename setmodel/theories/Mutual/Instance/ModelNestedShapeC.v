(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets.
From MetaRocq.SetModel Require Import GuardShape PositivityShape SupportedSpec SupportedDec ModelNestedShape ModelSatClos.

(** * Nested blocks checked under the environment's constraints (run 260)

    [nested_okcb] is [nested_okgb] with the constraints [φ] of the
    environment and the earlier blocks [bf_of rest]: a free field may be an
    earlier inductive whose sort is below the block's, or propositional
    ([ModelNestedAuto.bndb]); levels are compared under [φ]
    ([ModelSatLvl.lvl_eqcb], [lvl_leqcb]).  The guard is [mono_sat] of the
    environment's constraints.  Run 261: [φ] is first closed below the
    block's sort ([ModelSatClos.clos_cs]), so chains of constraints count. *)

Module ModelNestedShapeC (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedShape.ModelNestedShape Z C.
Import L.

Set Default Goal Selector "!".

(** Run 261: the declaration found is the one the environment declares. *)
Lemma ind_find_declared univs retro decls kn md : ind_find kn decls = Some md ->
  declared_minductive (mk_global_env univs decls retro) kn md.
Proof.
  unfold declared_minductive. cbn.
  induction decls as [|[kn' [cb|md']] rest IH]; cbn; try discriminate.
  - destruct (kn == kn'); [discriminate|intros h; right; exact (IH h)].
  - destruct (kn == kn') eqn:e; [|intros h; right; exact (IH h)].
    apply eqb_eq in e. subst kn'. intros h; injection h as <-. left; reflexivity.
Qed.

(** Run 261: in the model of the declarations before a block, the types of
    an earlier relevant informative block without local constraints are in
    the universe of its sort (its [ind_sem] is small, [gm_small]). *)
Lemma bf_of_small {cf : checker_flags} univs retro rest kn' md j idecl u w args :
  env_model (mk_global_env univs rest retro) ->
  bf_of rest kn' = Some md -> nth_error md.(ind_bodies) j = Some idecl -> bsmallb md idecl ->
  mono_sat (global_constraints (mk_global_env univs rest retro)) w ->
  (genv_of rest).(g_ind) (mkInd kn' j) u w args ∈ 𝕍 (lvl (subst_instance_valuation u w) idecl.(ind_sort)).
Proof.
  intros hm hf hj hs hw. unfold bf_of in hf.
  destruct (ind_find kn' rest) as [md'|] eqn:he; [injection hf as <-|discriminate].
  have hd : declared_inductive (mk_global_env univs rest retro) (mkInd kn' j) md' idecl
    by (split; [exact (ind_find_declared univs retro rest kn' md' he)|exact hj]).
  unfold bsmallb in hs. apply andb_prop in hs as [hs he0]. apply andb_prop in hs as [hp hi].
  have hp' : Sort.is_propositional idecl.(ind_sort) = false by (destruct (Sort.is_propositional _); easy).
  have hinf : ind_informative idecl.
  { unfold ind_informative. destruct (ind_ctors idecl), (ind_kelim idecl); try discriminate hi;
      [right; discriminate|left; discriminate|left; discriminate]. }
  set (v' := subst_instance_valuation u w).
  set (n := lvl v' idecl.(ind_sort)).
  set (P := pars_fit (genv_of rest) md' v' args).
  assert (hsem : P -> ind_sem (genv_of rest) md' idecl u w args ∈ 𝕍 n).
  { intros [hl hfit].
    have hcl := gm_closed _ _ _ hm _ _ _ hd. have hnp := ic_npars _ _ _ hcl.
    have hlen : #|firstn (ind_npars md') args| = context_assumptions (ind_params md').
    { rw -hnp length_firstn. destruct (ind_npars md' <=? #|args|) eqn:hle; [apply Nat.leb_le in hle; lia|].
      destruct hl. }
    have hsat : satisfies v' (global_ext_constraints (mk_global_env univs rest retro, ind_universes md')).
    { apply satisfies_union. split.
      - intros c hc. exfalso. apply UnivConstraintSet.is_empty_spec in he0. exact (he0 c hc).
      - exact (proj2 (mono_sat_closed _) u w hw v' (fun _ => eq_refl)). }
    unfold ind_sem. fold v'. apply setComp_sorting. unfold ind_carrier. rw hp'.
    apply union_list_in_univ. apply all_in_mapi_rec. intros k cdecl hk. cbn.
    destruct (gm_small _ _ _ hm _ _ _ _ _ v' _ hd hk hsat hp' hlen hfit) as [hsm].
    pose proof (tset_in_univ (genv_of rest) _ n _ _ hsm) as ht.
    apply repl_in_univ; [exact ht|].
    intros e hel. apply setMkPair_sorting; [apply tag_in_univ|].
    exact (ZFuniv_trans _ _ _ hel ht). }
  set (R := repl (ZFcomp oneS (fun _ => P)) (fun _ => ind_sem (genv_of rest) md' idecl u w args)).
  assert (hR : R ∈ 𝕍 n).
  { apply repl_in_univ; [apply setComp_sorting, oneS_in_univ|].
    intros y hy. apply ZFincomp in hy. exact (hsem (sndS hy)). }
  assert (hU : ⋃ R ∈ 𝕍 n) by (apply union_in_univ; [exact hR|intros a ha; exact (ZFuniv_trans _ _ _ ha hR)]).
  apply (ZFuniv_trans _ _ (𝒫 (⋃ R))); [apply ZFinpower|exact (ZFuniv_power _ _ hU)].
  intros x hx. destruct (em_sub _ hm _ _ _ u w args x hd hinf hx) as [hb].
  apply ZFinunion. exists (ind_sem (genv_of rest) md' idecl u w args). split; [|exact (fstS (sndS hb))].
  apply (repl_in _ (fun _ => _) ∅). apply ZFincomp. split; [exact empty_in_oneS|exact (fstS hb)].
Qed.

(** ** Earlier constants (run 261)

    The first constant declaration of a name; in the model of the
    declarations before a block, a monomorphic one has its value in its
    type ([gm_type]). *)
Lemma cst_find_declared univs retro decls kn cb : cst_find kn decls = Some cb ->
  declared_constant (mk_global_env univs decls retro) kn cb.
Proof.
  unfold declared_constant. cbn.
  induction decls as [|[kn' [cb'|md']] rest IH]; cbn; try discriminate.
  - destruct (kn == kn') eqn:e; [|intros h; right; exact (IH h)].
    apply eqb_eq in e. subst kn'. intros h; injection h as <-. left; reflexivity.
  - destruct (kn == kn'); [discriminate|intros h; right; exact (IH h)].
Qed.

Lemma cst_find_type {cf : checker_flags} univs retro rest c cb u w γ :
  env_model (mk_global_env univs rest retro) -> cst_find c rest = Some cb -> cokb cb u ->
  mono_sat (global_constraints (mk_global_env univs rest retro)) w ->
  (genv_of rest).(g_const) c u w ∈ interp (genv_of rest) w γ (subst_instance u cb.(cst_type)).
Proof.
  intros hm hf hk hw. unfold cokb in hk.
  destruct (cst_universes cb) eqn:hu; [|discriminate]. apply Nat.eqb_eq in hk.
  have hd := cst_find_declared univs retro rest c cb hf.
  have hc : consistent_instance_ext (mk_global_env univs rest retro, Monomorphic_ctx) (cst_universes cb) u
    by (rw hu; exact hk).
  have hsat : satisfies w (global_ext_constraints (mk_global_env univs rest retro, Monomorphic_ctx)).
  { apply satisfies_union. split.
    - intros x hx. cbn in hx. apply UnivConstraintSet.empty_spec in hx. contradiction.
    - exact (hw w (fun _ => eq_refl)). }
  destruct (gm_type _ _ _ hm Monomorphic_ctx c cb u w γ hd hc hsat) as [h]. exact h.
Qed.

(** Run 265: a found constant's value is its body (one unfolding step). *)
Lemma cst_find_body {cf : checker_flags} univs retro rest c cb b u w γ :
  env_model (mk_global_env univs rest retro) -> cst_find c rest = Some cb -> cb.(cst_body) = Some b ->
  (genv_of rest).(g_const) c u w ≡ interp (genv_of rest) w γ (subst_instance u b).
Proof.
  intros hm hf hb. have hd := cst_find_declared univs retro rest c cb hf.
  destruct (gm_body _ _ _ hm c cb b u w γ hd hb) as [h]. exact h.
Qed.

(** Run 273: the ι facts ([iota_sem]) of the model of the declarations
    before a block: constructors and branches of an earlier block are its
    [ctor_sem] and [branch_sem], and its types have nonempty elements. *)
Lemma bf_of_ctor decls ind md idecl k u w vs : bf_of decls ind.(inductive_mind) = Some md ->
  nth_error md.(ind_bodies) ind.(inductive_ind) = Some idecl ->
  (genv_of decls).(g_ctor) ind k u w vs = ctor_sem md idecl k u w vs.
Proof.
  unfold bf_of. induction decls as [|[kn' [cb|md']] rest IH]; cbn; try discriminate.
  - destruct (inductive_mind ind == kn'); [discriminate|exact IH].
  - unfold ctor_of. destruct (inductive_mind ind == kn'); [|exact IH].
    intros h hj. injection h as <-. rw hj. reflexivity.
Qed.

Lemma bf_of_branch decls ind md idecl k u w pv cv : bf_of decls ind.(inductive_mind) = Some md ->
  nth_error md.(ind_bodies) ind.(inductive_ind) = Some idecl ->
  exists g, (genv_of decls).(g_branch) ind k u w pv cv = branch_sem g md idecl k u w pv cv.
Proof.
  unfold bf_of. induction decls as [|[kn' [cb|md']] rest IH]; cbn; try discriminate.
  - destruct (inductive_mind ind == kn'); [discriminate|exact IH].
  - unfold branch_of. destruct (inductive_mind ind == kn'); [|exact IH].
    intros h hj. injection h as <-. rw hj. eexists; reflexivity.
Qed.

Lemma io_find_inv bf kn ind md idecl : io_find bf kn ind = Some (md, idecl) ->
  bf ind.(inductive_mind) = Some md /\ nth_error md.(ind_bodies) ind.(inductive_ind) = Some idecl /\
  Sort.is_propositional idecl.(ind_sort) = false /\ idecl.(ind_ctors) <> [].
Proof.
  unfold io_find. destruct (inductive_mind ind == kn); [discriminate|].
  destruct (bf (inductive_mind ind)) as [md'|] eqn:hb; [|discriminate].
  destruct (nth_error (ind_bodies md') (inductive_ind ind)) as [idecl'|] eqn:hj; [|discriminate].
  destruct (Sort.is_propositional (ind_sort idecl')) eqn:hp; [discriminate|].
  destruct (ind_ctors idecl') eqn:hc; [discriminate|]. intros h. injection h as <- <-.
  split; [first [exact hb|reflexivity]|split; [first [exact hj|reflexivity]|split; [exact hp|rw hc; discriminate]]].
Qed.

(** Run 277: the tuple types of earlier blocks, read off the environment model. *)
Lemma bf_of_tup {cf : checker_flags} univs retro rest kn md idecl cdecl PTs CTs u w pv x :
  env_model (mk_global_env univs rest retro) -> bf_of rest kn = Some md ->
  tupv kn md = Some (idecl, cdecl, PTs, CTs) ->
  mono_sat (global_constraints (mk_global_env univs rest retro)) w -> #|u| = 0 ->
  x ∈ (genv_of rest).(g_ind) (mkInd kn 0) u w pv ↔
  x ∈ { x ϵ ind_sem (genv_of rest) md idecl u w pv ∣
        pars_fit (genv_of rest) md (subst_instance_valuation u w) pv ∧ projs_ok idecl x }.
Proof.
  intros hm hb hv hw hu0. destruct (tupv_inv _ _ _ hv) as [hv' hmono].
  destruct (tup_view_inv _ _ _ _ _ hv') as [hbs [hpj hct] _ _ _].
  unfold bf_of in hb. destruct (ind_find kn rest) as [md'|] eqn:he; [injection hb as ->|discriminate].
  have hd : declared_inductive (mk_global_env univs rest retro) (mkInd kn 0) md idecl
    by (split; [exact (ind_find_declared univs retro rest _ md he)|rw hbs; reflexivity]).
  have hinf : ind_informative idecl by (left; rw hct; discriminate).
  split.
  - intros hx. destruct (em_sub _ hm _ _ _ u w _ _ hd hinf hx) as [[hp [hx' hpo]]].
    apply ZFincomp. split; [exact hx'|split; [exact hp|exact hpo]].
  - intros hx. apply ZFincomp in hx. destruct hx as [hx [hp _]].
    have hc : consistent_instance_ext (mk_global_env univs rest retro, Monomorphic_ctx) (ind_universes md) u
      by (rw hmono; exact hu0).
    have hsat : satisfies w (global_ext_constraints (mk_global_env univs rest retro, Monomorphic_ctx)).
    { apply satisfies_union. split.
      - intros y hy. cbn in hy. apply UnivConstraintSet.empty_spec in hy. contradiction.
      - exact (hw w (fun _ => eq_refl)). }
    destruct (em_ind _ hm Monomorphic_ctx _ _ _ u w _ hd hinf hc hsat hp) as [hind].
    exact (transpS (fun z => x ∈ z) (sym hind) hx).
Qed.

Lemma bf_of_iota {cf : checker_flags} univs retro rest kn :
  env_model (mk_global_env univs rest retro) -> iota_sem (bf_of rest) kn (genv_of rest).
Proof.
  intros hm. split; [|split].
  - intros ind md idecl k u w vs hf. destruct (io_find_inv _ _ _ _ _ hf) as [hb [hj [hp _]]].
    rw (bf_of_ctor rest ind md idecl k u w vs hb hj). unfold ctor_sem, ctor_val. rw hp. reflexivity.
  - intros ind md idecl k cdecl u w pv bs hf hk ha hl i. destruct (io_find_inv _ _ _ _ _ hf) as [hb [hj [hp _]]].
    destruct (bf_of_branch rest ind md idecl k u w pv (⟨ tag k ; enc bs ⟩) hb hj) as [g e]. rw e.
    exact (branch_sem_ass g md idecl k cdecl u w pv bs i hp hk ha hl).
  - intros ind md idecl u w vs x hf hx. destruct (io_find_inv _ _ _ _ _ hf) as [hb [hj [hp hc]]].
    unfold bf_of in hb. destruct (ind_find (inductive_mind ind) rest) as [md'|] eqn:he; [injection hb as <-|discriminate].
    have hd : declared_inductive (mk_global_env univs rest retro) ind md' idecl
      by (split; [exact (ind_find_declared univs retro rest _ md' he)|exact hj]).
    destruct (em_sub _ hm _ _ _ u w _ _ hd (or_introl hc) hx) as [[[hl _] [hx' _]]].
    destruct (ind_npars md' <=? #|vs|) eqn:hle; [|destruct hl]. apply Nat.leb_le in hle.
    rw -(firstn_skipn (ind_npars md') vs) in hx'.
    have hlen : #|firstn (ind_npars md') vs| = ind_npars md' by (rw length_firstn; lia).
    destruct (ind_sem_elim (genv_of rest) md' idecl u w _ _ x hlen hx') as [k [bs [hxe _]]].
    unfold ctor_val in hxe. rw hp in hxe. destruct (pair_inhabited (tag k) (enc bs)) as [y hy].
    exact (exS_intro _ _ y (transpS (fun z => y ∈ z) (sym hxe) hy)).
Qed.

(** Run 289: the registration through a virtual member, at the
    environment's constraints. *)
Definition valtC (φ : UnivConstraintSet.t) : altT := fun rest cs kn md p1 nq s0 =>
  valtbP (Some φ) (fun _ => clos_up (clos_cs φ s0) s0) (bf_of rest) (fun c => cst_find c rest) rest rest cs kn md p1 nq s0.

Definition nested_okcb (φ : UnivConstraintSet.t) (rest : global_declarations) kn mdecl : bool :=
  nested_okgb (clos_up (clos_cs φ (blk_sort mdecl)) (blk_sort mdecl)) (bf_of rest) (fun c => cst_find c rest) rest (cs_ofA (valtC φ) (Some φ) rest) kn mdecl.

(** Under the environment's own constraints, with its earlier recursive
    blocks (run 260) and, in the model of the declarations before the
    block, its earlier small blocks (run 261).  Run 263: the containers
    are registered with the environment check ([cs_ofx (Some φ)]), sound in the
    models of the tails. *)
Theorem nested_shape_autoc {cf : checker_flags} univs retro rest kn mdecl :
  (forall k, env_model (mk_global_env univs (skipn k rest) retro)) ->
  cont_okbA (valtC (snd univs)) (Some (snd univs)) ((kn, InductiveDecl mdecl) :: rest) -> nested_okcb (snd univs) rest kn mdecl ->
  GMB.nested_shape (g:=genv_of rest) univs retro kn mdecl rest.
Proof.
  intros hm. apply (nested_shape_gen _ _ _ _ _ _ _ _ _ (Some (snd univs)) (valtC (snd univs))).
  - intros w h. exact (clos_up_sat _ _ _ (clos_cs_sat _ _ _ (h w (fun _ => eq_refl)))).
  - intros kn' md j idecl u w args h. exact (bf_of_ok rest kn' md j idecl u w args h).
  - intros kn' md j idecl u w args. exact (bf_of_small univs retro rest kn' md j idecl u w args (hm 0)).
  - intros c cb u w γ. exact (cst_find_type univs retro rest c cb u w γ (hm 0)).
  - intros c cb b u w γ hf _ hb. exact (cst_find_body univs retro rest c cb b u w γ (hm 0) hf hb).
  - intros kn' md sA sB idecl u w a b. exact (bf_of_pair rest kn' md sA sB idecl u w a b).
  - intros kn' md sA s1 s2 sB idecl u w a b. exact (bf_of_sig rest kn' md sA s1 s2 sB idecl u w a b).
  - intros kn' md idecl cdecl PTs CTs u w pv x hb hv hw hu0. exact (bf_of_tup univs retro rest kn' md idecl cdecl PTs CTs u w pv x (hm 0) hb hv hw hu0).
  - exact (bf_of_iota univs retro rest kn (hm 0)).
  - intros φ' e w h. injection e as <-. exact (h w (fun _ => eq_refl)).
  - intros k _. split.
    + intros kn' md j idecl u w args. exact (bf_of_small univs retro (skipn k rest) kn' md j idecl u w args (hm k)).
    + intros c cb u w γ. exact (cst_find_type univs retro (skipn k rest) c cb u w γ (hm k)).
  - (* run 289: the virtual-member registrations of the tails *)
    intros k kn' md rest' e hcs hf p1 nq s0 hv.
    have es : skipn (S k) rest = rest'.
    { clear -e. induction k as [|k IH] in rest, e |- *; destruct rest as [|d rest]; cbn in *; try discriminate;
        [injection e as _ ->; reflexivity|exact (IH _ e)]. }
    have hm' := hm (S k). rw es in hm'.
    refine (valt_cont univs retro rest' kn' md (clos_up (clos_cs (snd univs) s0) s0) (bf_of rest') (fun c => cst_find c rest') rest' (Some (snd univs)) _
      _ _ _ _ _ _ _ _ _ _ _ hcs hf p1 nq s0 hv).
    + intros w h. exact (clos_up_sat _ _ _ (clos_cs_sat _ _ _ (h w (fun _ => eq_refl)))).
    + intros kn'' md' j idecl u w args h. exact (bf_of_ok rest' kn'' md' j idecl u w args h).
    + intros kn'' md' j idecl u w args. exact (bf_of_small univs retro rest' kn'' md' j idecl u w args hm').
    + intros c cb u w γ. exact (cst_find_type univs retro rest' c cb u w γ hm').
    + intros c cb b u w γ hf' _ hb. exact (cst_find_body univs retro rest' c cb b u w γ hm' hf' hb).
    + intros kn'' md' sA sB idecl u w a b. exact (bf_of_pair rest' kn'' md' sA sB idecl u w a b).
    + intros kn'' md' sA s1 s2 sB idecl u w a b. exact (bf_of_sig rest' kn'' md' sA s1 s2 sB idecl u w a b).
    + intros kn'' md' idecl cdecl PTs CTs u w pv x hb hv' hw hu0. exact (bf_of_tup univs retro rest' kn'' md' idecl cdecl PTs CTs u w pv x hm' hb hv' hw hu0).
    + exact (bf_of_iota univs retro rest' kn' hm').
    + intros φ' e' w h. injection e' as <-. exact (h w (fun _ => eq_refl)).
    + intros _. split.
      * intros kn'' md' j idecl u w args. exact (bf_of_small univs retro rest' kn'' md' j idecl u w args hm').
      * intros c cb u w γ. exact (cst_find_type univs retro rest' c cb u w γ hm').
Qed.

Fixpoint nested_env_okcb (φ : UnivConstraintSet.t) (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (kn, InductiveDecl mdecl) :: rest =>
      (* run 264: lazy under [vm_compute] (a plain block skips [nested_okcb]) *)
      (if (if (if supported_declb kn mdecl then sprop_elim_proofsb mdecl else false) then (if plain_positivityb kn mdecl then true else nested_okcb φ rest kn mdecl) else false) then nested_env_okcb φ rest else false)
  | (_, ConstantDecl _) :: rest => nested_env_okcb φ rest
  end.

(** Run 264: one pass computing [cont_okbx], [nested_env_okcb] and
    [cs_ofx] together.  The definitions recompute the registration of a
    tail for every declaration ([cont_okbx]) and every nested block
    ([nested_okcb]); [env_chk] registers every tail once and shares it.
    [env_chk_spec]: same values. *)
Fixpoint env_chk (φ : UnivConstraintSet.t) (decls : global_declarations) : bool * bool * list centry :=
  match decls with
  | [] => (true, true, [])
  | (kn, d) :: rest =>
    let '(co, no, cs) := env_chk φ rest in
    let co' := if forallb (ce_freshb kn) cs then co else false in
    match d with
    | ConstantDecl _ => (co', no, cs)
    | InductiveDecl mdecl =>
      (co',
       (if (if (if supported_declb kn mdecl then sprop_elim_proofsb mdecl else false)
            then (if plain_positivityb kn mdecl then true
                  else nested_okgb (clos_up (clos_cs φ (blk_sort mdecl)) (blk_sort mdecl)) (bf_of rest) (fun c => cst_find c rest) rest cs kn mdecl)
            else false) then no else false),
       reg_allA (valtC φ) (Some φ) rest cs kn mdecl (blk_sort mdecl) mdecl.(ind_npars) 0 ++ cs)
    end
  end.

Lemma env_chk_spec φ decls :
  env_chk φ decls = (cont_okbA (valtC φ) (Some φ) decls, nested_env_okcb φ decls, cs_ofA (valtC φ) (Some φ) decls).
Proof.
  induction decls as [|[kn [cb|mdecl]] rest IH]; [reflexivity| |]; cbn [env_chk]; rw IH; reflexivity.
Qed.

Lemma env_chk_ok φ decls cs : env_chk φ decls = (true, true, cs) ->
  cont_okbA (valtC φ) (Some φ) decls /\ nested_env_okcb φ decls.
Proof. rw env_chk_spec. intros e. injection e as h1 h2 _. now rw h1 h2. Qed.

Theorem shape_env_autoc {cf : checker_flags} univs retro decls :
  cont_okbA (valtC (snd univs)) (Some (snd univs)) decls -> nested_env_okcb (snd univs) decls -> shape_env univs retro decls.
Proof.
  induction decls as [|[kn [cb|mdecl]] rest IH]; [intros; exact I| |].
  - cbn. move=> /andP [_ hr] h. exact (IH hr h).
  - intros hc. have hr : cont_okbA (valtC (snd univs)) (Some (snd univs)) rest by (cbn in hc; move/andP: hc => [_ hr]; exact hr).
    cbn [nested_env_okcb shape_env]. move/andP => [/andP [/andP [hs hsp] hpn] hn].
    split; [|exact (IH hr hn)]. split; [exact (proj1 (supported_declb_spec _ _) hs)|]. intros hm.
    split; [|exact (proj1 (sprop_elim_proofsb_spec _) hsp)].
    move/orP: hpn => [hp|hp].
    + left. exact (proj1 (plain_positivityb_spec _ _) hp).
    + right. exact (nested_shape_autoc univs retro rest kn mdecl hm hc hp).
Qed.

Theorem env_model_wf_nestedc {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect} {gsh : GuardShape} {psh : PositivityShape} (P : global_declarations -> term -> Prop) univs retro decls :
  retro = Retroknowledge.empty ->
  (forall Σr φ T s, env_model Σr -> wf Σr -> P Σr.(declarations) T ->
     (Σr, φ) ⨾ [] ⊢ T : tSort s -> axiom_ok Σr φ T) ->
  on_global_univs univs ->
  on_global_decls (lift_typing typing) univs retro decls ->
  cont_okbA (valtC (snd univs)) (Some (snd univs)) decls -> nested_env_okcb (snd univs) decls ->
  axioms_ok P decls ->
  env_model (mk_global_env univs decls retro).
Proof.
  intros hretro hval hu hdecls hc hn hax.
  exact (env_model_wf_pos P univs retro decls comparison_positivity_sound hretro hval hu hdecls
    (shape_env_autoc univs retro decls hc hn) hax).
Qed.


End ModelNestedShapeC.
