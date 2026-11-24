(** * Run 119 (D118-6): the lead and late-field tests of a copy at abstract checks

    The typing of the constructors of a copy (NestedMvpCtorTyping.v) reads
    two tests of the container:
    - the lead check, an instance check of the index arguments against the
      index telescope ([mvp_lead_cvic cvl Σ], the annotated inference
      [mvp_infer_cv] with a conversion oracle);
    - the late-field check, the sorting of a field lowered to the
      parameters (and the leading fields) of the container
      ([mvp_copy_late_fieldb], [mvp_copy_late_field1b]: the strict checker
      [mvp_check]).
    Both are stated here over an abstract check: an instance check [lic]
    and a sort check [lsc].  The former tests are the instances at
    [mvp_lead_cvic cvl Σ] and [mvp_lsc0 Σ], by conversion.  A stronger
    check (an inference with a projection case, an inference in place of
    the strict checker) is then a matter of instantiation, with one
    soundness hypothesis each (the classes [mvp_lic_sound], [mvp_lsc_sound]
    of NestedMvpCtorTyping.v).

    [mvp_lic_le], [mvp_lsc_le]: the abstract check accepts whatever the
    gate's check accepts (the tests of the key read by the gate imply the
    abstract ones).

    The β key check with both: [mvp_beta_key_okb_wylx_g], which tries the
    gate's test first, lazily ([if old then true else new]). *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpCompile NestedMvpInfer NestedMvpILead NestedMvpConv
  NestedMvpCvLead NestedMvpIContainer NestedMvpTarget.
Set Default Goal Selector "!".

Section LateG.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.

(** The strict sort check of the gate. *)
Definition mvp_lsc0 (Σ : global_declarations) : context -> term -> Sort.t -> bool :=
  fun Γ T s => mvp_check (lookup_global Σ) mvp_mono_inst Γ T (tSort s).

Class mvp_lsc_le (Σ : global_declarations) (lsc : context -> term -> Sort.t -> bool) : Prop :=
  mvp_lsc_le_at : forall Γ T s, mvp_lsc0 Σ Γ T s -> lsc Γ T s.

Lemma mvp_lsc_le_refl (Σ : global_declarations) : mvp_lsc_le Σ (mvp_lsc0 Σ).
Proof. intros Γ T s h. exact h. Qed.

Class mvp_lic_le (Σ : global_declarations) (lic : context -> list term -> context -> bool) : Prop :=
  mvp_lic_le_at : forall Γ ts Δ, mvp_lead_cvic (mvp_copy_cvy Σ) Σ Γ ts Δ -> lic Γ ts Δ.

Lemma mvp_lic_le_refl (Σ : global_declarations) : mvp_lic_le Σ (mvp_lead_cvic (mvp_copy_cvy Σ) Σ).
Proof. intros Γ ts Δ h. exact h. Qed.

Lemma mvp_lic_le_nil Σ lic (hle : mvp_lic_le Σ lic) Γ : lic Γ [] [] = true.
Proof. apply hle. apply mvp_lead_cvic_nil. Qed.

Section G.
Context (lsc : context -> term -> Sort.t -> bool).

Definition mvp_late_termb_g (cmd : mutual_inductive_body) q (T : term) (s : sort) : bool :=
  let T' := mvp_lower q T in
  (lift0 q T' == T) && lsc cmd.(ind_params) T' s.

Definition mvp_late_fieldb_g (cmd : mutual_inductive_body) q (d : context_decl) : bool :=
  let T' := mvp_lower q d.(decl_type) in
  (lift0 q T' == d.(decl_type)) && lsc cmd.(ind_params) T' d.(decl_sort).

Definition mvp_late_term1b_g (cmd : mutual_inductive_body) (Λ : context) n (T : term) (s : sort) : bool :=
  let T' := mvp_lower n T in
  (lift0 n T' == T) && lsc (cmd.(ind_params) ,,, Λ) T' s.

Definition mvp_late_field1b_g (cmd : mutual_inductive_body) (Λ : context) (g q : nat) (d : context_decl) : bool :=
  mvp_late_term1b_g cmd Λ (q - g) d.(decl_type) d.(decl_sort).

Lemma mvp_late_fieldb_g_term cmd q d :
  mvp_late_fieldb_g cmd q d = mvp_late_termb_g cmd q d.(decl_type) d.(decl_sort).
Proof. reflexivity. Qed.
End G.

(** The gate's tests are the instances at the strict check. *)
Lemma mvp_late_termb_g_old Σ cmd q T s : mvp_late_termb_g (mvp_lsc0 Σ) cmd q T s = mvp_copy_late_termb Σ cmd q T s.
Proof. reflexivity. Qed.
Lemma mvp_late_fieldb_g_old Σ cmd q d : mvp_late_fieldb_g (mvp_lsc0 Σ) cmd q d = mvp_copy_late_fieldb Σ cmd q d.
Proof. reflexivity. Qed.
Lemma mvp_late_term1b_g_old Σ cmd Λ n T s :
  mvp_late_term1b_g (mvp_lsc0 Σ) cmd Λ n T s = mvp_copy_late_term1b Σ cmd Λ n T s.
Proof. reflexivity. Qed.
Lemma mvp_late_field1b_g_old Σ cmd Λ g q d :
  mvp_late_field1b_g (mvp_lsc0 Σ) cmd Λ g q d = mvp_copy_late_field1b Σ cmd Λ g q d.
Proof. reflexivity. Qed.

Section Mono.
Context (lsc1 lsc2 : context -> term -> Sort.t -> bool) (h : forall Γ T s, lsc1 Γ T s -> lsc2 Γ T s).

Lemma mvp_late_termb_g_mono cmd q T s : mvp_late_termb_g lsc1 cmd q T s -> mvp_late_termb_g lsc2 cmd q T s.
Proof. rw /mvp_late_termb_g. move/andP => [-> h1]. exact (h _ _ _ h1). Qed.
Lemma mvp_late_fieldb_g_mono cmd q d : mvp_late_fieldb_g lsc1 cmd q d -> mvp_late_fieldb_g lsc2 cmd q d.
Proof. rw /mvp_late_fieldb_g. move/andP => [-> h1]. exact (h _ _ _ h1). Qed.
Lemma mvp_late_term1b_g_mono cmd Λ n T s : mvp_late_term1b_g lsc1 cmd Λ n T s -> mvp_late_term1b_g lsc2 cmd Λ n T s.
Proof. rw /mvp_late_term1b_g. move/andP => [-> h1]. exact (h _ _ _ h1). Qed.
Lemma mvp_late_field1b_g_mono cmd Λ g q d : mvp_late_field1b_g lsc1 cmd Λ g q d -> mvp_late_field1b_g lsc2 cmd Λ g q d.
Proof. exact (mvp_late_term1b_g_mono _ _ _ _ _). Qed.
End Mono.

Section Le.
Context (Σ : global_declarations) (lsc : context -> term -> Sort.t -> bool) (hle : mvp_lsc_le Σ lsc).

Lemma mvp_late_termb_g_of cmd q T s : mvp_copy_late_termb Σ cmd q T s -> mvp_late_termb_g lsc cmd q T s.
Proof. exact (mvp_late_termb_g_mono _ _ hle cmd q T s). Qed.
Lemma mvp_late_fieldb_g_of cmd q d : mvp_copy_late_fieldb Σ cmd q d -> mvp_late_fieldb_g lsc cmd q d.
Proof. exact (mvp_late_fieldb_g_mono _ _ hle cmd q d). Qed.
Lemma mvp_late_field1b_g_of cmd Λ g q d : mvp_copy_late_field1b Σ cmd Λ g q d -> mvp_late_field1b_g lsc cmd Λ g q d.
Proof. exact (mvp_late_field1b_g_mono _ _ hle cmd Λ g q d). Qed.
End Le.

(** The late-field test of the β key check: the gate's
    ([mvp_copy_late_lt]), or the abstract one, in the parameters or in the
    parameters and the first [mvp_slead target true k 0 A] fields. *)
Definition mvp_late_lt_g (lsc : context -> term -> Sort.t -> bool) (ue : option LevelSet.t) (Σ : global_declarations)
  (target : kername) (cmd : mutual_inductive_body) (k : mvp_key) (A : context) : nat -> context_decl -> bool :=
  fun q d =>
    if mvp_copy_late_lt ue Σ target cmd k A q d then true
    else if mvp_late_fieldb_g lsc cmd q d then true
    else let g := mvp_slead target true k 0 A in mvp_late_field1b_g lsc cmd (List.rev (firstn g A)) g q d.

Lemma mvp_late_lt_g_of lsc ue Σ target cmd k A q d :
  mvp_copy_late_lt ue Σ target cmd k A q d -> mvp_late_lt_g lsc ue Σ target cmd k A q d.
Proof. rw /mvp_late_lt_g. by move=> ->. Qed.

Lemma mvp_late_lt_g_spec lsc ue Σ (hle : mvp_lsc_le Σ lsc) target cmd k A q d :
  mvp_late_lt_g lsc ue Σ target cmd k A q d ->
  mvp_late_fieldb_g lsc cmd q d \/
  mvp_late_field1b_g lsc cmd (List.rev (firstn (mvp_slead target true k 0 A) A)) (mvp_slead target true k 0 A) q d.
Proof.
  rw /mvp_late_lt_g. destruct (mvp_copy_late_lt ue Σ target cmd k A q d) eqn:e.
  - intros _. destruct (mvp_copy_late_lt_spec ue Σ target cmd k A q d e) as [h|h].
    + left. exact (mvp_late_fieldb_g_of Σ lsc hle cmd q d h).
    + right. exact (mvp_late_field1b_g_of Σ lsc hle cmd _ _ q d h).
  - destruct (mvp_late_fieldb_g lsc cmd q d); [by left|]. cbv zeta. by right.
Qed.

(** The β-lead test at an abstract instance check. *)
Definition mvp_blead_gb (lic : context -> list term -> context -> bool) (target : kername)
  (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  forallb (fun bc => forallb (fun c =>
    mvp_lead_ctorb_at_g lic k.1.1 cmd (mvp_blead target k 0 (List.rev c.(cstr_args))) bc c)
      bc.(ind_ctors)) cmd.(ind_bodies).

Lemma mvp_blead_gb_mono (ic1 ic2 : context -> list term -> context -> bool)
  (h : forall Γ ts Δ, ic1 Γ ts Δ -> ic2 Γ ts Δ) target k cmd :
  mvp_blead_gb ic1 target k cmd -> mvp_blead_gb ic2 target k cmd.
Proof.
  rw /mvp_blead_gb. move=> /forallb_forall hb. apply forallb_forall => bc hbc.
  move: (hb bc hbc) => /forallb_forall hc. apply forallb_forall => c hc'.
  exact (mvp_lead_ctorb_at_g_mono _ _ h k.1.1 cmd _ bc c (hc c hc')).
Qed.

(** The β key check at an abstract lead check and an abstract late-field
    check, and the one that tries the gate's first. *)
Definition mvp_beta_key_okb_wylr_g (lic : context -> list term -> context -> bool)
  (lsc : context -> term -> Sort.t -> bool) (ue : option LevelSet.t)
  (Σ : global_declarations) (target : kername) (md : mutual_inductive_body) (alt : nat -> term -> Sort.t -> bool)
  (fd : option (list term)) (m : nat) (cd : list term) (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  if mvp_ctors_allb cmd (fun A => mvp_beta_fieldsb_wl ue Σ target md (mvp_late_lt_g lsc ue Σ target cmd k A) alt fd m cd k false 0 A)
  then match fd with Some _ => if mvp_extb then mvp_blead_gb lic target k cmd else false | None => false end
  else false.

Definition mvp_beta_key_okb_wylx_g (lic : context -> list term -> context -> bool)
  (lsc : context -> term -> Sort.t -> bool) (ue : option LevelSet.t)
  (Σ : global_declarations) (target : kername) (md : mutual_inductive_body) (alt : nat -> term -> Sort.t -> bool)
  (fd : option (list term)) (m : nat) (cd : list term) (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  if mvp_beta_key_okb_wyl ue Σ target md true alt fd m cd k cmd then true
  else mvp_beta_key_okb_wylr_g lic lsc ue Σ target md alt fd m cd k cmd.

Lemma mvp_beta_key_okb_wylx_g_of lic lsc ue Σ target md alt fd m cd k cmd :
  mvp_beta_key_okb_wyl ue Σ target md true alt fd m cd k cmd = true ->
  mvp_beta_key_okb_wylx_g lic lsc ue Σ target md alt fd m cd k cmd = true.
Proof. rw /mvp_beta_key_okb_wylx_g. by move=> ->. Qed.

Lemma mvp_late_lt_allb lsc ue Σ target md alt fd m cd k cmd :
  mvp_ctors_allb cmd (fun A => mvp_beta_fieldsb_wl ue Σ target md (mvp_copy_late_lt ue Σ target cmd k A) alt fd m cd k false 0 A) = true ->
  mvp_ctors_allb cmd (fun A => mvp_beta_fieldsb_wl ue Σ target md (mvp_late_lt_g lsc ue Σ target cmd k A) alt fd m cd k false 0 A) = true.
Proof.
  move/(mvp_ctors_allb_spec cmd _) => h. apply/(mvp_ctors_allb_spec cmd _) => bc c hb hc.
  exact (mvp_beta_fieldsb_wl_mono ue Σ target md _ _ (mvp_late_lt_g_of lsc ue Σ target cmd k _) _ _ _ _ _ _ _ _ (h bc c hb hc)).
Qed.

Lemma mvp_beta_key_okb_wylx_g_inv lic lsc ue Σ target md alt fd m cd k cmd :
  mvp_beta_key_okb_wylx_g lic lsc ue Σ target md alt fd m cd k cmd = true ->
  mvp_ctors_allb cmd (fun A => mvp_beta_fieldsb_wl ue Σ target md (mvp_late_lt_g lsc ue Σ target cmd k A) alt fd m cd k false 0 A) = true /\
  (mvp_beta_idx_okb_y Σ target true fd k cmd = true \/ mvp_blead_gb lic target k cmd = true).
Proof.
  rw /mvp_beta_key_okb_wylx_g /mvp_beta_key_okb_wylr_g.
  destruct (mvp_beta_key_okb_wyl ue Σ target md true alt fd m cd k cmd) eqn:e.
  - move=> _. move: e. rw /mvp_beta_key_okb_wyl. move/andP => [h1 h2].
    split; [exact (mvp_late_lt_allb lsc _ _ _ _ _ _ _ _ _ _ h1)|left; exact h2].
  - destruct (mvp_ctors_allb cmd _) eqn:e1; [|discriminate]. destruct fd; [|discriminate]. destruct mvp_extb; [|discriminate].
    intros h. split; [reflexivity|right; exact h].
Qed.

End LateG.
