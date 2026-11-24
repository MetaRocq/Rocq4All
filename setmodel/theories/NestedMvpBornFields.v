(* Distributed under the terms of the MIT license. *)
(** * Run 121 (T3, D120-3, step b): the β-field test over the born-aware
    field-domain list

    [mvp_beta_fieldsb_wl] (NestedMvpTarget.v) threads the list of the domains
    of the earlier fields, [mvp_beta_fdl]; [copy_ncc_typed_gen] then needs
    that no born field precedes a β-field ([copy_born_beta]).  Here the same
    test threads the born-aware list [mvp_beta_fdl_b] (NestedMvpCtorTyping.v:
    the non closed dummy [tRel 0] at a born position), for an arbitrary born
    view [fb]:

    - [mvp_beta_fieldsb_wlb], with its specification
      [mvp_beta_fieldsb_wlb_spec] and the form [mvp_beta_fieldsb_wlb_hbc],
      which is literally the hypothesis [hbc] of [copy_ncc_typed_genb];
    - [mvp_beta_fieldsb_wlb_nb]: without a born field it is
      [mvp_beta_fieldsb_wl];
    - the key check [mvp_beta_key_okb_gb] over a container block, the
      born view given per constructor, with its inversion
      [mvp_beta_key_okb_gb_inv] into the two hypotheses [hbfree0] and [hbc]
      of [copy_ncc_typed_genb].

    Nothing here is called by a gate. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualSyntax NestedMvpCompile NestedMvpInfer NestedMvpILead NestedMvpConv
  NestedMvpCvLead NestedMvpIContainer NestedMvpTarget NestedMvpLateG NestedMvpCtorTyping.
Set Default Goal Selector "!".

Section BornFields.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.
Context (ue : option LevelSet.t) (Σ : global_declarations) (target : kername) (md : mutual_inductive_body).

Section Fields.
Context (fb : nat -> term -> option nested_field_view).

Fixpoint mvp_beta_fieldsb_wlb (lt : nat -> context_decl -> bool) (alt : nat -> term -> Sort.t -> bool) (fd : option (list term))
  (m : nat) (cd : list term) (k : mvp_key) (seen : bool) (q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | dc :: T =>
    mvp_beta_fieldb_w ue Σ target md alt fd m cd k q dc &&
    (negb (no_ind_occ k.1.1 dc.(decl_type)) || mvp_is_betab target k q dc || negb seen || lt q dc) &&
    mvp_beta_fieldsb_wlb lt alt (option_map (cons (mvp_beta_fdom_b target k fb q dc)) fd) m cd k
      (seen || mvp_is_betab target k q dc) (S q) T
  end.

Lemma mvp_beta_fieldsb_wlb_spec lt alt m cd k T : forall fd seen q, mvp_beta_fieldsb_wlb lt alt fd m cd k seen q T ->
  forall Ξ1 dc Ξ2, T = Ξ1 ++ dc :: Ξ2 ->
  mvp_beta_fieldb_w ue Σ target md alt (option_map (mvp_beta_fdl_b target k fb q Ξ1) fd) m cd k (q + #|Ξ1|) dc /\
  (no_ind_occ k.1.1 dc.(decl_type) -> mvp_is_betab target k (q + #|Ξ1|) dc = false ->
   seen || negb (mvp_no_betab target k q Ξ1) -> lt (q + #|Ξ1|) dc).
Proof.
  induction T as [|d0 T IH]; intros fd seen q h Ξ1 dc Ξ2 e; [destruct Ξ1; discriminate|].
  cbn [mvp_beta_fieldsb_wlb] in h. move/andP: h => [/andP [hf h0] h1]. destruct Ξ1 as [|e0 Ξ1]; cbn in e.
  - injection e as -> ->. rw Nat.add_0_r. split; [by destruct fd|]. intros hno hb hs. cbn in hs. rw orb_false_r in hs.
    move: h0. by rw hno hb hs.
  - injection e as -> e. cbn [length]. rw -Nat.add_succ_comm.
    destruct (IH _ _ _ h1 Ξ1 dc Ξ2 e) as [IH1 IH2]. split; [by destruct fd|].
    intros hno hb hs. apply (IH2 hno hb). move: hs. cbn [mvp_no_betab].
    destruct seen, (mvp_is_betab target k q e0); cbn; auto.
Qed.

(** The form of the hypothesis [hbc] of [copy_ncc_typed_genb]. *)
Lemma mvp_beta_fieldsb_wlb_hbc lt alt m cd k T : mvp_beta_fieldsb_wlb lt alt (Some []) m cd k false 0 T ->
  forall Ξ1 d Ξ2, T = Ξ1 ++ d :: Ξ2 ->
  mvp_beta_fieldb_w ue Σ target md alt (Some (mvp_beta_fdl_b target k fb 0 Ξ1 [])) m cd k #|Ξ1| d /\
  (no_ind_occ k.1.1 d.(decl_type) -> mvp_is_betab target k #|Ξ1| d = false ->
   negb (mvp_no_betab target k 0 Ξ1) -> lt #|Ξ1| d).
Proof.
  intros h Ξ1 d Ξ2 e. exact (mvp_beta_fieldsb_wlb_spec lt alt m cd k T (Some []) false 0 h Ξ1 d Ξ2 e).
Qed.

(** Without a born field the test is the former one. *)
Lemma mvp_beta_fieldsb_wlb_nb lt alt m cd k T : forall fd seen q,
  (forall j dj, nth_error T j = Some dj -> fb (q + j) dj.(decl_type) = None) ->
  mvp_beta_fieldsb_wlb lt alt fd m cd k seen q T = mvp_beta_fieldsb_wl ue Σ target md lt alt fd m cd k seen q T.
Proof.
  induction T as [|d0 T IH]; intros fd seen q h; [reflexivity|].
  cbn [mvp_beta_fieldsb_wlb mvp_beta_fieldsb_wl].
  have e0 : mvp_beta_fdom_b target k fb q d0 = mvp_beta_fdom target k q d0.
  { rw /mvp_beta_fdom_b. have := h 0 d0 eq_refl. rw Nat.add_0_r. by move=> ->. }
  rw e0 IH; [|reflexivity]. intros j dj hj. have := h (S j) dj hj. by rw -Nat.add_succ_comm.
Qed.
End Fields.

(** The key check over a container block: the β-field test of every
    constructor over the born-aware list, the born view [fbA] depending on the
    fields of the constructor, and the lead alternative of
    [mvp_beta_key_okb_wylx_g] unchanged. *)
Definition mvp_beta_key_okb_gb (lic : context -> list term -> context -> bool) (lsc : context -> term -> Sort.t -> bool)
  (fbA : context -> nat -> term -> option nested_field_view) (alt : nat -> term -> Sort.t -> bool)
  (fd : option (list term)) (m : nat) (cd : list term) (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  if mvp_ctors_allb cmd (fun A => mvp_beta_fieldsb_wlb (fbA A) (mvp_late_lt_g lsc ue Σ target cmd k A) alt fd m cd k false 0 A)
  then if mvp_beta_idx_okb_y Σ target true fd k cmd then true
       else match fd with Some _ => if mvp_extb then mvp_blead_gb lic target k cmd else false | None => false end
  else false.

Lemma mvp_beta_key_okb_gb_inv lic lsc fbA alt fd m cd k cmd :
  mvp_beta_key_okb_gb lic lsc fbA alt fd m cd k cmd = true ->
  mvp_ctors_allb cmd (fun A => mvp_beta_fieldsb_wlb (fbA A) (mvp_late_lt_g lsc ue Σ target cmd k A) alt fd m cd k false 0 A) = true /\
  (mvp_beta_idx_okb_y Σ target true fd k cmd = true \/ mvp_blead_gb lic target k cmd = true).
Proof.
  rw /mvp_beta_key_okb_gb. destruct (mvp_ctors_allb cmd _) eqn:e1; [|discriminate].
  destruct (mvp_beta_idx_okb_y Σ target true fd k cmd) eqn:e2; [by split; [|left]|].
  destruct fd; [|discriminate]. destruct mvp_extb; [|discriminate]. intros h. split; [reflexivity|right; exact h].
Qed.

(** From the key check, the two hypotheses of [copy_ncc_typed_genb] at a
    constructor. *)
Lemma mvp_beta_key_okb_gb_hbc lic lsc fbA alt m cd k cmd :
  mvp_beta_key_okb_gb lic lsc fbA alt (Some []) m cd k cmd = true ->
  (mvp_beta_idx_okb_y Σ target true (Some []) k cmd = true \/ mvp_blead_gb lic target k cmd = true) /\
  forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) ->
  forall Ξ1 d Ξ2, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
  mvp_beta_fieldb_w ue Σ target md alt (Some (mvp_beta_fdl_b target k (fbA (List.rev c.(cstr_args))) 0 Ξ1 [])) m cd k #|Ξ1| d /\
  (no_ind_occ k.1.1 d.(decl_type) -> mvp_is_betab target k #|Ξ1| d = false ->
   negb (mvp_no_betab target k 0 Ξ1) -> mvp_late_lt_g lsc ue Σ target cmd k (List.rev c.(cstr_args)) #|Ξ1| d).
Proof.
  move/mvp_beta_key_okb_gb_inv => [h1 h2]. split; [exact h2|]. intros bc c hb hc.
  exact (mvp_beta_fieldsb_wlb_hbc _ _ _ _ _ _ _ (proj1 (mvp_ctors_allb_spec cmd _) h1 bc c hb hc)).
Qed.

End BornFields.
