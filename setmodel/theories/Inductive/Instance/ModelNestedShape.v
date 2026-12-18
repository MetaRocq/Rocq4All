(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets.
From MetaRocq.SetModel Require Import GuardShape PositivityShape SupportedSpec SupportedTyped SupportedDec ModelNestedAuto ModelContKind ModelContRedex ModelPairField ModelTupleField ModelVirtualReg.

(** * Nested blocks checked by booleans (run 255, T3/T4)

    [nested_okb] checks a block whose fields are free (in the block's
    universe), self occurrences, or uses of an earlier registered container
    ([ModelNestedAuto.cs_of]) at the container's family position with the
    block in the family's body.  With the containers' facts
    ([ModelNestedAuto.cs_env], established by induction from [cont_okb])
    it gives [GMB.nested_shape] ([nested_shape_auto]); the environment check
    [nested_env_okb] gives [shape_env] ([shape_env_auto]), hence a model of
    every well-formed environment that passes it ([env_model_wf_nested]),
    the production criterion of PCUIC included.

    Only monomorphic blocks with a closed sort shared by all their bodies
    are checked. *)

Module ModelNestedShape (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelVirtualReg.ModelVirtualReg Z C.
Import L.

Set Default Goal Selector "!".

(** ** Computed parts of [nested_shape] *)

Definition recarg_declb kn mdecl (dd : context_decl) : bool :=
  match dd.(decl_body) with
  | Some _ => true
  | None =>
      match FixShape.decompose_prods dd.(decl_type) sProp with
      | (_, tInd ind' u' args', _) =>
          if ind'.(inductive_mind) == kn then
            dom_noocc kn dd.(decl_type) && (u' == abstract_ind_instance mdecl) && forallb (no_ind_occ kn) args'
          else true
      | _ => true
      end
  end.

Definition recarg_okb kn mdecl : bool :=
  forallb (fun idecl => forallb (fun cdecl => forallb (recarg_declb kn mdecl) cdecl.(cstr_args)) idecl.(ind_ctors))
    mdecl.(ind_bodies).

Lemma recarg_okb_spec kn mdecl : recarg_okb kn mdecl -> recarg_ok kn mdecl.
Proof.
  intros h i idecl k cdecl q dd Δd ind' u' args' s' hi hk hq hbd hdec hkn.
  have h1 := proj1 (forallb_forall _ _) h _ (nth_error_In _ _ hi).
  have h2 := proj1 (forallb_forall _ _) h1 _ (nth_error_In _ _ hk).
  have h3 := proj1 (forallb_forall _ _) h2 _ (nth_error_In _ _ hq).
  move: h3. rw /recarg_declb hbd hdec hkn eqb_refl.
  move=> /andP [/andP [hd hu] ha]. split; [exact hd|]. split; [exact (eqb_eq _ _ hu)|exact ha].
Qed.

Fixpoint kfree_from kn mdecl i (l : list one_inductive_body) : bool :=
  match l with
  | [] => true
  | idecl :: l => forallb (ctor_kfree kn mdecl i) idecl.(ind_ctors) && kfree_from kn mdecl (S i) l
  end.

Lemma kfree_from_spec kn mdecl l : forall i, kfree_from kn mdecl i l ->
  forall j idecl k cdecl, nth_error l j = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
  ctor_kfree kn mdecl (i + j) cdecl.
Proof.
  induction l as [|a l IH]; intros i h j idecl k cdecl hj hk; [destruct j; discriminate|].
  cbn in h. move/andP: h => [ha hl]. destruct j as [|j].
  - cbn in hj. injection hj as <-. rw Nat.add_0_r.
    exact (proj1 (forallb_forall _ _) ha _ (nth_error_In _ _ hk)).
  - rw Nat.add_succ_r -Nat.add_succ_l. exact (IH (S i) hl j idecl k cdecl hj hk).
Qed.

Definition mono_univsb (mdecl : mutual_inductive_body) : bool :=
  match mdecl.(ind_universes) with Monomorphic_ctx => true | _ => false end.

(** ** The block check *)

(** Run 260: the check under constraints [φ] and earlier recursive blocks
    [bf] ([block_okb]); [nested_okb] is its instance with no constraint and
    no earlier block, [ModelNestedShapeC.nested_okcb] reads both from the environment.
    Run 261: and earlier constants [cdf].  Run 271: [vblock_okb] (fields may
    also be pairs of earlier blocks, [ModelPairField]). *)
Definition nested_okgb φ bf cdf (cwalk : global_declarations) (cs : list centry) kn (mdecl : mutual_inductive_body) : bool :=
  (if (if (if (if rel_blockb kn mdecl then vblock_okb kn mdecl cs (blk_sort mdecl) φ bf cdf cwalk else false) then forallb (fun idecl => idecl.(ind_sort) == blk_sort mdecl) mdecl.(ind_bodies) else false) then kfree_from kn mdecl 0 mdecl.(ind_bodies) else false) then recarg_okb kn mdecl else false).

Definition nested_okb (cs : list centry) kn (mdecl : mutual_inductive_body) : bool :=
  nested_okgb UnivConstraintSet.empty (fun _ => None) (fun _ => None) [] cs kn mdecl.

(** Run 273: the ι facts of the earlier blocks survive [block_base]. *)
Lemma iota_base bf kn mdecl g : iota_sem bf kn g -> iota_sem bf kn (block_base g kn mdecl).
Proof.
  intros [hc [hb hn]]. split; [|split].
  - intros ind md idecl k u w vs hf. cbn [block_base g_ctor]. unfold ctor_of.
    rw (io_find_ne bf kn ind md idecl hf). exact (hc _ _ _ k u w vs hf).
  - intros ind md idecl k cdecl u w pv bs hf. cbn [block_base g_branch]. unfold branch_of.
    rw (io_find_ne bf kn ind md idecl hf). exact (hb _ _ _ k cdecl u w pv bs hf).
  - intros ind md idecl u w vs x hf. exact (hn _ _ _ u w vs x hf).
Qed.

(** Run 289: the earlier-environment facts read in the block's base
    environment, shared by [nested_shape_gen] and [valt_cont]. *)
Lemma base_nb {cf : checker_flags} univs retro rest kn mdecl φ bf cdf :
  (forall w, mono_sat (global_constraints (mk_global_env univs rest retro)) w -> satisfies w φ) ->
  (forall kn' md j idecl u w args, bf kn' = Some md ->
     nth_error md.(ind_bodies) j = Some idecl ->
     block_noocc kn' md = false \/ Sort.is_propositional idecl.(ind_sort) = true ->
     (genv_of rest).(g_ind) (mkInd kn' j) u w args ⊂ bbnd md (subst_instance_valuation u w) j) ->
  (forall kn' md j idecl u w args, bf kn' = Some md ->
     nth_error md.(ind_bodies) j = Some idecl -> bsmallb md idecl ->
     mono_sat (global_constraints (mk_global_env univs rest retro)) w ->
     (genv_of rest).(g_ind) (mkInd kn' j) u w args ∈ 𝕍 (lvl (subst_instance_valuation u w) idecl.(ind_sort))) ->
  (forall c cb u w γ, cdf c = Some cb -> cokb cb u ->
     mono_sat (global_constraints (mk_global_env univs rest retro)) w ->
     (genv_of rest).(g_const) c u w ∈ interp (genv_of rest) w γ (subst_instance u cb.(cst_type))) ->
  (forall c cb b u w γ, cdf c = Some cb -> cokb cb u -> cb.(cst_body) = Some b ->
     (genv_of rest).(g_const) c u w ≡ interp (genv_of rest) w γ (subst_instance u b)) ->
  (forall kn' md sA sB idecl u w a b, bf kn' = Some md -> pairv kn' md = Some (sA, sB, idecl) ->
     pair_sem ((genv_of rest).(g_ind) (mkInd kn' 0) u w [a; b]) u w sA sB a b) ->
  (forall kn' md sA s1 s2 sB idecl u w a b, bf kn' = Some md -> sigv kn' md = Some (sA, s1, s2, sB, idecl) ->
     sig_sem ((genv_of rest).(g_ind) (mkInd kn' 0) u w [a; b]) u w sA s1 s2 sB a b) ->
  (forall kn' md idecl cdecl PTs CTs u w pv x, bf kn' = Some md -> tupv kn' md = Some (idecl, cdecl, PTs, CTs) ->
     mono_sat (global_constraints (mk_global_env univs rest retro)) w -> #|u| = 0 ->
     x ∈ (genv_of rest).(g_ind) (mkInd kn' 0) u w pv ↔
     x ∈ { x ϵ ind_sem (genv_of rest) md idecl u w pv ∣
           pars_fit (genv_of rest) md (subst_instance_valuation u w) pv ∧ projs_ok idecl x }) ->
  iota_sem bf kn (genv_of rest) ->
  forall R : Type, (( forall c cb u w γ, cdf c = Some cb -> cokb cb u -> no_ind_occ kn (subst_instance u cb.(cst_type)) ->
      mono_sat (global_constraints (mk_global_env univs rest retro)) w -> (block_base (genv_of rest) kn mdecl).(g_const) c u w ∈
        interp (block_base (genv_of rest) kn mdecl) w γ (subst_instance u cb.(cst_type))) -> ( forall c cb b u w γ, cdf c = Some cb -> cokb cb u -> cb.(cst_body) = Some b ->
      no_ind_occ kn (subst_instance u b) -> (block_base (genv_of rest) kn mdecl).(g_const) c u w ≡
        interp (block_base (genv_of rest) kn mdecl) w γ (subst_instance u b)) ->
  ( forall kn' md idecl cdecl PTs CTs u w pv x, bf kn' = Some md -> tupv kn' md = Some (idecl, cdecl, PTs, CTs) ->
      mono_sat (global_constraints (mk_global_env univs rest retro)) w -> #|u| = 0 -> #|pv| = #|PTs| -> forallb (no_ind_occ kn) (PTs ++ CTs) ->
      x ∈ (block_base (genv_of rest) kn mdecl).(g_ind) (mkInd kn' 0) u w pv ↔
      (tfit (block_base (genv_of rest) kn mdecl) (subst_instance_valuation u w) PTs junk pv ∧
       exS (list ZFSet) (fun bs => ffit (block_base (genv_of rest) kn mdecl) (subst_instance_valuation u w)
         (ctx_env #|PTs| (List.rev pv) junk) CTs bs ∧ x ≡ ⟨ tag 0 ; enc bs ⟩))) -> R) -> R.
Proof.
  intros hφ hbf hbs hcd hcdb hpr hsg htp0 hio R k.
  set (Gs := mono_sat (global_constraints (mk_global_env univs rest retro))).
  assert (hcf : forall c cb u w γ, cdf c = Some cb -> cokb cb u -> no_ind_occ kn (subst_instance u cb.(cst_type)) ->
      Gs w -> (block_base (genv_of rest) kn mdecl).(g_const) c u w ∈
        interp (block_base (genv_of rest) kn mdecl) w γ (subst_instance u cb.(cst_type))).
  { intros c cb u w γ hc hk hn hw.
    destruct (interp_genv_noocc_box (genv_of rest) (block_base (genv_of rest) kn mdecl) w
                (subst_instance u cb.(cst_type)) kn (fun _ _ _ => ltac:(reflexivity))
                (base_agree_ne (genv_of rest) kn mdecl)) as [he].
    exact (transpS (fun X => _ ∈ X) (he γ hn) (hcd c cb u w γ hc hk hw)). }
  assert (hcb : forall c cb b u w γ, cdf c = Some cb -> cokb cb u -> cb.(cst_body) = Some b ->
      no_ind_occ kn (subst_instance u b) -> (block_base (genv_of rest) kn mdecl).(g_const) c u w ≡
        interp (block_base (genv_of rest) kn mdecl) w γ (subst_instance u b)).
  { intros c cb b u w γ hc hk hbd hn.
    destruct (interp_genv_noocc_box (genv_of rest) (block_base (genv_of rest) kn mdecl) w
                (subst_instance u b) kn (fun _ _ _ => ltac:(reflexivity))
                (base_agree_ne (genv_of rest) kn mdecl)) as [he].
    exact (trans (hcdb c cb b u w γ hc hk hbd) (he γ hn)). }
  (* run 271: the block check, or the block check with pair fields *)
  (* run 277: the tuple types of earlier blocks, read in the base environment *)
  assert (hag : forall T w γ, no_ind_occ kn T ->
      interp (genv_of rest) w γ T ≡ interp (block_base (genv_of rest) kn mdecl) w γ T).
  { intros T w γ hT. destruct (interp_genv_noocc_box (genv_of rest) (block_base (genv_of rest) kn mdecl) w T kn
      (fun _ _ _ => ltac:(reflexivity)) (base_agree_ne (genv_of rest) kn mdecl)) as [he]. exact (he γ hT). }
  assert (htp : forall kn' md idecl cdecl PTs CTs u w pv x, bf kn' = Some md -> tupv kn' md = Some (idecl, cdecl, PTs, CTs) ->
      Gs w -> #|u| = 0 -> #|pv| = #|PTs| -> forallb (no_ind_occ kn) (PTs ++ CTs) ->
      x ∈ (block_base (genv_of rest) kn mdecl).(g_ind) (mkInd kn' 0) u w pv ↔
      (tfit (block_base (genv_of rest) kn mdecl) (subst_instance_valuation u w) PTs junk pv ∧
       exS (list ZFSet) (fun bs => ffit (block_base (genv_of rest) kn mdecl) (subst_instance_valuation u w)
         (ctx_env #|PTs| (List.rev pv) junk) CTs bs ∧ x ≡ ⟨ tag 0 ; enc bs ⟩))).
  { intros kn' md idecl cdecl PTs CTs u w pv x hbm hv hw hu0 hl hn.
    have hv' : tup_view md = Some (idecl, cdecl, PTs, CTs).
    { exact (proj1 (tupv_inv _ _ _ hv)). }
    have hc := tup_char_genv (genv_of rest) (block_base (genv_of rest) kn mdecl) kn md idecl cdecl PTs CTs u w pv x
      hv' hl hag hn.
    have h0 := htp0 kn' md idecl cdecl PTs CTs u w pv x hbm hv hw hu0.
    split; intros h; [exact (fstS hc (fstS h0 h))|exact (sndS h0 (sndS hc h))]. }
  exact (k hcf hcb htp).
Qed.

Lemma nested_shape_gen {cf : checker_flags} univs retro rest kn mdecl φ bf cdf cwalk xo (alt : altT) :
  (forall w, mono_sat (global_constraints (mk_global_env univs rest retro)) w -> satisfies w φ) ->
  (forall kn' md j idecl u w args, bf kn' = Some md ->
     nth_error md.(ind_bodies) j = Some idecl ->
     block_noocc kn' md = false \/ Sort.is_propositional idecl.(ind_sort) = true ->
     (genv_of rest).(g_ind) (mkInd kn' j) u w args ⊂ bbnd md (subst_instance_valuation u w) j) ->
  (forall kn' md j idecl u w args, bf kn' = Some md ->
     nth_error md.(ind_bodies) j = Some idecl -> bsmallb md idecl ->
     mono_sat (global_constraints (mk_global_env univs rest retro)) w ->
     (genv_of rest).(g_ind) (mkInd kn' j) u w args ∈ 𝕍 (lvl (subst_instance_valuation u w) idecl.(ind_sort))) ->
  (forall c cb u w γ, cdf c = Some cb -> cokb cb u ->
     mono_sat (global_constraints (mk_global_env univs rest retro)) w ->
     (genv_of rest).(g_const) c u w ∈ interp (genv_of rest) w γ (subst_instance u cb.(cst_type))) ->
  (forall c cb b u w γ, cdf c = Some cb -> cokb cb u -> cb.(cst_body) = Some b ->
     (genv_of rest).(g_const) c u w ≡ interp (genv_of rest) w γ (subst_instance u b)) ->
  (forall kn' md sA sB idecl u w a b, bf kn' = Some md -> pairv kn' md = Some (sA, sB, idecl) ->
     pair_sem ((genv_of rest).(g_ind) (mkInd kn' 0) u w [a; b]) u w sA sB a b) ->
  (forall kn' md sA s1 s2 sB idecl u w a b, bf kn' = Some md -> sigv kn' md = Some (sA, s1, s2, sB, idecl) ->
     sig_sem ((genv_of rest).(g_ind) (mkInd kn' 0) u w [a; b]) u w sA s1 s2 sB a b) ->
  (forall kn' md idecl cdecl PTs CTs u w pv x, bf kn' = Some md -> tupv kn' md = Some (idecl, cdecl, PTs, CTs) ->
     mono_sat (global_constraints (mk_global_env univs rest retro)) w -> #|u| = 0 ->
     x ∈ (genv_of rest).(g_ind) (mkInd kn' 0) u w pv ↔
     x ∈ { x ϵ ind_sem (genv_of rest) md idecl u w pv ∣
           pars_fit (genv_of rest) md (subst_instance_valuation u w) pv ∧ projs_ok idecl x }) ->
  iota_sem bf kn (genv_of rest) ->
  cons_ok xo (mono_sat (global_constraints (mk_global_env univs rest retro))) ->
  tails_ok xo (mono_sat (global_constraints (mk_global_env univs rest retro))) ((kn, InductiveDecl mdecl) :: rest) ->
  alt_ok alt xo (mono_sat (global_constraints (mk_global_env univs rest retro))) rest ->
  cont_okbA alt xo ((kn, InductiveDecl mdecl) :: rest) -> nested_okgb φ bf cdf cwalk (cs_ofA alt xo rest) kn mdecl ->
  GMB.nested_shape (g:=genv_of rest) univs retro kn mdecl rest.
Proof.
  intros hφ hbf hbs hcd hcdb hpr hsg htp0 hio hφx ht halt. cbn [cont_okbA]. move/andP => [hf hr]. unfold nested_okgb.
  move/andP => [/andP [/andP [/andP [hrel hb] hsort] hkf] hra].
  set (Gs := mono_sat (global_constraints (mk_global_env univs rest retro))).
  pose proof (cs_envA alt xo Gs (mono_sat_closed _) hφx rest halt hr (fun k => ht (S k))) as hcs.
  pose proof (cont_env_transp _ _ _ kn (base_agree_ne (genv_of rest) kn mdecl) _ hf hcs) as hcs0.
  have hg0 := block_base_ok _ kn mdecl (genv_of_ok rest).
  apply (base_nb univs retro rest kn mdecl φ bf cdf hφ hbf hbs hcd hcdb hpr hsg htp0 hio). intros hcf hcb htp.
  have hcm := nblock_parts _ kn mdecl _ Gs (mono_sat_closed _) hcs0 _ φ bf cdf cwalk hg0 hφ hbf hbs hcf hcb hpr hsg (iota_base bf kn mdecl _ hio) htp hb.
  split; [exact (proj1 (rel_blockb_spec _ _) hrel)|].
  split; [constructor; exact (fstS hcm)|].
  split; [|split; [intros i idecl k cdecl hi hk; exact (kfree_from_spec kn mdecl _ 0 hkf i idecl k cdecl hi hk)|
                   exact (recarg_okb_spec _ _ hra)]].
  constructor. intros u v j idecl args hu _ hm hj _ _.
  have hs := sndS hcm (subst_instance_valuation u v) hm j args.
  have es : idecl.(ind_sort) = blk_sort mdecl.
  { exact (eqb_eq _ _ (proj1 (forallb_forall _ _) hsort _ (nth_error_In _ _ hj))). }
  rw es. have hl := consistent_instance_length hu.
  exact (transpS (fun x => x ∈ _)
    (fib_vagree mdecl _ _ _ _ args (block_lfp_inv _ kn mdecl) (vagree_abstract mdecl u v hl)) hs).
Qed.

(** Run 289: the registration of a block through its virtual member
    ([ModelVirtualReg]), tried when [reg_okb] fails. *)
Definition valtb xo φ bf cdf cwalk rest cs kn (md : mutual_inductive_body) p1 nq s0 : bool :=
  match md.(ind_bodies) with
  | [b] => (* run 290: lazy [&&], same left-nested shape *)
    (if (if (if (if (if (if (b.(ind_sort) == s0)
     then (p1 <? md.(ind_npars)) else false)
     then (nq == md.(ind_npars) - S p1) else false)
     then negb (block_noocc kn md) else false)
     then vregck kn md p1 s0 (regfs xo rest cs kn s0) (regleb xo s0) else false)
     then vblock_okb kn md cs s0 φ bf cdf cwalk else false)
     then vblock_okb kn (vmd kn p1 md) cs s0 φ bf cdf cwalk else false)
  | _ => false
  end.

(** Run 290: [valtb] is the old [&&] chain (by conversion). *)
Lemma valtb_andb xo φ bf cdf cwalk rest cs kn (md : mutual_inductive_body) p1 nq s0 :
  valtb xo φ bf cdf cwalk rest cs kn md p1 nq s0 =
  match md.(ind_bodies) with
  | [b] => (b.(ind_sort) == s0) && (p1 <? md.(ind_npars)) && (nq == md.(ind_npars) - S p1) &&
           negb (block_noocc kn md) && vregck kn md p1 s0 (regfs xo rest cs kn s0) (regleb xo s0) &&
           vblock_okb kn md cs s0 φ bf cdf cwalk && vblock_okb kn (vmd kn p1 md) cs s0 φ bf cdf cwalk
  | _ => false
  end.
Proof. reflexivity. Qed.

(** Run 290: [valtb] with the constraint set behind a thunk, so that
    the environment check builds the block's closure only at the
    positions reaching the field checks ([valtbP_eq]). *)
Definition valtbP xo (φf : unit -> UnivConstraintSet.t) bf cdf cwalk rest cs kn (md : mutual_inductive_body) p1 nq s0 : bool :=
  match md.(ind_bodies) with
  | [b] =>
    (if (if (if (if (if (if (b.(ind_sort) == s0)
     then (p1 <? md.(ind_npars)) else false)
     then (nq == md.(ind_npars) - S p1) else false)
     then negb (block_noocc kn md) else false)
     then vregck kn md p1 s0 (regfs xo rest cs kn s0) (regleb xo s0) else false)
     then vblock_okb kn md cs s0 (φf tt) bf cdf cwalk else false)
     then vblock_okb kn (vmd kn p1 md) cs s0 (φf tt) bf cdf cwalk else false)
  | _ => false
  end.

Lemma valtbP_eq xo φ bf cdf cwalk rest cs kn (md : mutual_inductive_body) p1 nq s0 :
  valtbP xo (fun _ => φ) bf cdf cwalk rest cs kn md p1 nq s0 = valtb xo φ bf cdf cwalk rest cs kn md p1 nq s0.
Proof. reflexivity. Qed.

Definition valt_cont {cf : checker_flags} univs retro rest kn mdecl φ bf cdf cwalk xo cs :
  (forall w, mono_sat (global_constraints (mk_global_env univs rest retro)) w -> satisfies w φ) ->
  (forall kn' md j idecl u w args, bf kn' = Some md ->
     nth_error md.(ind_bodies) j = Some idecl ->
     block_noocc kn' md = false \/ Sort.is_propositional idecl.(ind_sort) = true ->
     (genv_of rest).(g_ind) (mkInd kn' j) u w args ⊂ bbnd md (subst_instance_valuation u w) j) ->
  (forall kn' md j idecl u w args, bf kn' = Some md ->
     nth_error md.(ind_bodies) j = Some idecl -> bsmallb md idecl ->
     mono_sat (global_constraints (mk_global_env univs rest retro)) w ->
     (genv_of rest).(g_ind) (mkInd kn' j) u w args ∈ 𝕍 (lvl (subst_instance_valuation u w) idecl.(ind_sort))) ->
  (forall c cb u w γ, cdf c = Some cb -> cokb cb u ->
     mono_sat (global_constraints (mk_global_env univs rest retro)) w ->
     (genv_of rest).(g_const) c u w ∈ interp (genv_of rest) w γ (subst_instance u cb.(cst_type))) ->
  (forall c cb b u w γ, cdf c = Some cb -> cokb cb u -> cb.(cst_body) = Some b ->
     (genv_of rest).(g_const) c u w ≡ interp (genv_of rest) w γ (subst_instance u b)) ->
  (forall kn' md sA sB idecl u w a b, bf kn' = Some md -> pairv kn' md = Some (sA, sB, idecl) ->
     pair_sem ((genv_of rest).(g_ind) (mkInd kn' 0) u w [a; b]) u w sA sB a b) ->
  (forall kn' md sA s1 s2 sB idecl u w a b, bf kn' = Some md -> sigv kn' md = Some (sA, s1, s2, sB, idecl) ->
     sig_sem ((genv_of rest).(g_ind) (mkInd kn' 0) u w [a; b]) u w sA s1 s2 sB a b) ->
  (forall kn' md idecl cdecl PTs CTs u w pv x, bf kn' = Some md -> tupv kn' md = Some (idecl, cdecl, PTs, CTs) ->
     mono_sat (global_constraints (mk_global_env univs rest retro)) w -> #|u| = 0 ->
     x ∈ (genv_of rest).(g_ind) (mkInd kn' 0) u w pv ↔
     x ∈ { x ϵ ind_sem (genv_of rest) md idecl u w pv ∣
           pars_fit (genv_of rest) md (subst_instance_valuation u w) pv ∧ projs_ok idecl x }) ->
  iota_sem bf kn (genv_of rest) ->
  cons_ok xo (mono_sat (global_constraints (mk_global_env univs rest retro))) -> (xo <> None -> orc_ok (mono_sat (global_constraints (mk_global_env univs rest retro))) rest) ->
  cont_env (mono_sat (global_constraints (mk_global_env univs rest retro))) (genv_of rest) cs -> forallb (ce_freshb kn) cs ->
  forall p1 nq s0, valtb xo φ bf cdf cwalk rest cs kn mdecl p1 nq s0 = true ->
  cont_ok (mono_sat (global_constraints (mk_global_env univs rest retro))) (genv_of ((kn, InductiveDecl mdecl) :: rest)) (mkCE kn mdecl p1 nq s0).
Proof.
  intros hφ hbf hbs hcd hcdb hpr hsg htp0 hio hφx ho hcs hf p1 nq s0 hv.
  apply (base_nb univs retro rest kn mdecl φ bf cdf hφ hbf hbs hcd hcdb hpr hsg htp0 hio). intros hcf hcb htp.
  unfold valtb in hv. destruct (ind_bodies mdecl) as [|b [|b' l]] eqn:hb; try discriminate.
  apply andb_prop in hv as [hv hvv]. apply andb_prop in hv as [hv hvb]. apply andb_prop in hv as [hv hck].
  apply andb_prop in hv as [hv hno]. apply andb_prop in hv as [hv _]. apply andb_prop in hv as [hs hp1].
  have hs' : b.(ind_sort) = s0 := eqb_eq _ _ hs.
  have hp1' : p1 < mdecl.(ind_npars) := proj1 (Nat.ltb_lt _ _) hp1.
  have hno' : block_noocc kn mdecl = false := proj1 (negb_true_iff _) hno.
  set (Gs := mono_sat (global_constraints (mk_global_env univs rest retro))).
  pose proof (cont_env_transp _ _ _ kn (base_agree_ne (genv_of rest) kn mdecl) _ hf hcs) as hcs0.
  have hg0 := block_base_ok _ kn mdecl (genv_of_ok rest).
  have hfs := regfs_sound xo Gs (mono_sat_closed _) rest cs hcs kn mdecl s0 hf hφx ho.
  refine (vreg_cont _ kn mdecl cs Gs (mono_sat_closed _) hcs0 s0 φ bf cdf cwalk hg0 hφ hbf hbs hcf hcb hpr hsg
    (iota_base bf kn mdecl _ hio) htp _ hfs _ p1 b hb hp1' hs' hvb hvv hck (genv_of ((kn, InductiveDecl mdecl) :: rest)) _ _ nq).
  - intros j u v args. exact (block_heq (genv_of rest) kn mdecl (mkInd kn j) u v eq_refl hno' args).
  - intros v γ d hd. exact (reg_doms_agree0 rest kn mdecl 0 v γ d hd).
Defined.

Theorem nested_shape_auto {cf : checker_flags} univs retro rest kn mdecl :
  cont_okb ((kn, InductiveDecl mdecl) :: rest) -> nested_okb (cs_of rest) kn mdecl ->
  GMB.nested_shape (g:=genv_of rest) univs retro kn mdecl rest.
Proof.
  intros hc hn. unfold cont_okb in hc. rw -cont_okbA_noalt in hc. unfold nested_okb, cs_of in hn. rw -cs_ofA_noalt in hn.
  refine (nested_shape_gen univs retro rest kn mdecl UnivConstraintSet.empty (fun _ => None) (fun _ => None) [] None noalt _ _ _ _ _ _ _ _ _ _ _ (noalt_ok _ _ _) hc hn).
  1: intros w _ c hc'; apply UnivConstraintSet.empty_spec in hc'; contradiction.
  - intros kn' md j idecl u w args h. discriminate.
  - intros kn' md j idecl u w args h. discriminate.
  - intros c cb u w γ h. discriminate.
  - intros c cb b u w γ h. discriminate.
  - intros kn' md sA sB idecl u w a b h. discriminate.
  - intros kn' md sA s1 s2 sB idecl u w a b h. discriminate.
  - intros kn' md idecl cdecl PTs CTs u w pv x h. discriminate.
  - exact (iota_sem_none kn _).
  - intros φ' e. discriminate.
  - intros k e. destruct (e eq_refl).
Qed.

(** ** The environment check *)

Fixpoint nested_env_okb (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (kn, InductiveDecl mdecl) :: rest =>
      (plain_positivityb kn mdecl || nested_okb (cs_of rest) kn mdecl) && nested_env_okb rest
  | (_, ConstantDecl _) :: rest => nested_env_okb rest
  end.

Theorem shape_env_auto {cf : checker_flags} univs retro decls :
  ind_decls_all supported_decl decls ->
  cont_okb decls -> nested_env_okb decls -> shape_env univs retro decls.
Proof.
  induction decls as [|[kn [cb|mdecl]] rest IH]; [intros; exact I| |].
  - intros hsd. have hsr : ind_decls_all supported_decl rest by (inversion hsd; assumption).
    cbn. move=> /andP [_ hr] h. exact (IH hsr hr h).
  - intros hsd hc. have hsr : ind_decls_all supported_decl rest by (inversion hsd; assumption).
    have hs : supported_decl kn mdecl by (inversion hsd; assumption).
    have hr : cont_okb rest by (cbn in hc; move/andP: hc => [_ hr]; exact hr).
    cbn [nested_env_okb shape_env]. move/andP => [hpn hn].
    split; [|exact (IH hsr hr hn)]. split; [exact hs|]. intros hm.
    move/orP: hpn => [hp|hp].
    + left. exact (proj1 (plain_positivityb_spec _ _) hp).
    + right. exact (nested_shape_auto univs retro rest kn mdecl hc hp).
Qed.

(** ** The model of an environment that passes the checks *)

Theorem env_model_wf_nested {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect} {gsh : GuardShape} {psh : PositivityShape} (P : global_declarations -> term -> Prop) univs retro decls :
  retro = Retroknowledge.empty ->
  (forall Σr φ T s, env_model Σr -> wf Σr -> P Σr.(declarations) T ->
     (Σr, φ) ⨾ [] ⊢ T : tSort s -> axiom_ok Σr φ T) ->
  on_global_univs univs ->
  on_global_decls (lift_typing typing) univs retro decls ->
  cont_okb decls -> nested_env_okb decls ->
  axioms_ok P decls ->
  env_model (mk_global_env univs decls retro).
Proof.
  intros hretro hval hu hdecls hc hn hax.
  exact (env_model_wf_pos P univs retro decls comparison_positivity_sound hretro hval hu hdecls
    (shape_env_auto univs retro decls (on_decls_supported _ _ _ hdecls) hc hn) hax).
Qed.

End ModelNestedShape.
