(* Distributed under the terms of the MIT license. *)
(** * What typing gives of [supported_decl]

    The kernel asks of every inductive block ([on_inductive]) that its
    bodies are all propositional or all non-propositional
    ([onSortsUniform]) and that its constructors have block-free [let]s and
    no argument mentioning an earlier recursive one
    ([onRecArgsIndependent]).  This file relates these two fields to
    [supported_decl] of [SupportedSpec.v].

    - A block of propositions is a [prop_block].
    - A block in [Type] has every part of [rel_block] except one: the
      kernel tests occurrences of the earlier recursive arguments with
      [noccur_plain], which does not inspect annotations, while
      [rec_args_ok] uses [noccur_between], which does.  The kernel gives
      [rec_args_ok_plain] ([typed_shape], [wf_typed_shape]).
    - The gap is real for the model: [interp] reads two positions that
      [noccur_plain] skips, the [pindices] of a [tCase] and the expansion
      of a [tStr].  The residual condition is the one predicate
      [rec_args_annot_ok]; with it, typing gives [supported_decl]
      ([wf_supported], [only_supported_of_wf]).  It holds in particular
      when no constructor argument is recursive ([rec_args_ok_norec]).

    The file is generic (no set model content). *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.SetModel Require Import SupportedSpec.

Set Default Goal Selector "!".

(** [rec_args_ok] with the annotation-blind occurrence test of the kernel. *)
Fixpoint rec_args_ok_plain (kn : kername) (recs : list nat) (T : list context_decl) : bool :=
  match T with
  | [] => true
  | d :: T =>
    forallb (fun i => noccur_plain i 1 d.(decl_type) &&
                      option_default (noccur_plain i 1) d.(decl_body) true) recs &&
    let isrec := match d.(decl_body) with
                 | None => negb (no_ind_occ kn d.(decl_type))
                 | Some _ => false
                 end in
    rec_args_ok_plain kn (if isrec then 0 :: map S recs else map S recs) T
  end.

(** The de Bruijn indices of the recursive arguments of a context. *)
Fixpoint recs_of (kn : kername) (Γ : context) : list nat :=
  match Γ with
  | [] => []
  | e :: Γ => if decl_is_rec_arg kn e then 0 :: map S (recs_of kn Γ) else map S (recs_of kn Γ)
  end.

Lemma rec_vars_absent_recs kn i Γ d :
  rec_vars_absent kn i Γ d = true ->
  forallb (fun j => decl_noccur_var (i + j) d) (recs_of kn Γ) = true.
Proof.
  induction Γ as [|e Γ IH] in i |- *; cbn; [reflexivity|]. intros h.
  apply andb_true_iff in h as [h1 h2].
  assert (hS : forallb (fun j => decl_noccur_var (i + j) d) (map S (recs_of kn Γ)) = true).
  { rewrite forallb_map -(IH (S i) h2). apply forallb_ext. intros j. cbn.
    f_equal. lia. }
  destruct (decl_is_rec_arg kn e); cbn; [|exact hS].
  rewrite hS andb_true_r. rewrite Nat.add_0_r. exact h1.
Qed.

Lemma skipn_S_app {A} (l : list A) x l' : skipn (S #|l|) (l ++ x :: l') = l'.
Proof. induction l as [|a l IH]; cbn; [reflexivity|exact IH]. Qed.

Lemma rec_args_plain_gen kn T Γ1 :
  ctx_rec_args_independent kn (List.rev T ++ Γ1) = true ->
  rec_args_ok_plain kn (recs_of kn Γ1) T = true.
Proof.
  induction T as [|d T IH] in Γ1 |- *; [reflexivity|].
  cbn [List.rev rec_args_ok_plain]. intros h.
  rewrite -app_assoc in h. cbn [app] in h.
  apply andb_true_iff. split.
  - destruct (ctx_rec_args_independent_nth kn _ h #|List.rev T| d) as [_ ha].
    { rewrite nth_error_app2; [lia|]. rewrite Nat.sub_diag. reflexivity. }
    rewrite skipn_S_app in ha.
    exact (rec_vars_absent_recs kn 0 Γ1 d ha).
  - exact (IH (d :: Γ1) h).
Qed.

Lemma ctx_rec_args_plain kn Γ :
  ctx_rec_args_independent kn Γ = true -> rec_args_ok_plain kn [] (List.rev Γ) = true.
Proof.
  intros h. apply (rec_args_plain_gen kn (List.rev Γ) []).
  now rewrite List.rev_involutive app_nil_r.
Qed.

Lemma ctx_rec_args_lets kn Γ :
  ctx_rec_args_independent kn Γ = true ->
  Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true) Γ.
Proof.
  induction Γ as [|d Γ IH]; cbn; intros h; constructor.
  all: apply andb_true_iff in h as [h h3]; apply andb_true_iff in h as [h1 h2].
  - exact h1.
  - exact (IH h3).
Qed.

(** What the two kernel fields give: a block of propositions, or a block in
    [Type] with block-free [let]s and annotation-blind independence. *)
Definition typed_shape (kn : kername) (mdecl : mutual_inductive_body) : Prop :=
  prop_block kn mdecl \/
  Forall (fun idecl =>
    Sort.is_propositional idecl.(ind_sort) = false /\
    Forall (fun cdecl => Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true)
                           cdecl.(cstr_args) /\
                         rec_args_ok_plain kn [] (List.rev cdecl.(cstr_args))) idecl.(ind_ctors))
    mdecl.(ind_bodies).

Lemma kernel_typed_shape kn mdecl :
  ind_sorts_uniform mdecl = true -> ind_rec_args_independent kn mdecl = true ->
  typed_shape kn mdecl.
Proof.
  intros hu hi.
  assert (hc : forall idecl, In idecl mdecl.(ind_bodies) ->
    Forall (fun cdecl => Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true)
                           cdecl.(cstr_args) /\
                         rec_args_ok_plain kn [] (List.rev cdecl.(cstr_args))) idecl.(ind_ctors)).
  { intros idecl hin. apply Forall_forall. intros cdecl hc.
    unfold ind_rec_args_independent in hi.
    pose proof (proj1 (forallb_forall _ _) hi idecl hin) as h1. cbn in h1.
    pose proof (proj1 (forallb_forall _ _) h1 cdecl hc) as h2. cbn in h2.
    split; [exact (ctx_rec_args_lets kn _ h2)|exact (ctx_rec_args_plain kn _ h2)]. }
  unfold ind_sorts_uniform, bodies_sorts_uniform in hu.
  apply orb_true_iff in hu as [hp|hn].
  - left. apply Forall_forall. intros idecl hin. split.
    + exact (proj1 (forallb_forall _ _) hp idecl hin).
    + eapply Forall_impl; [exact (hc idecl hin)|]. intros cdecl h. exact (proj1 h).
  - right. apply Forall_forall. intros idecl hin. split; [|exact (hc idecl hin)].
    pose proof (proj1 (forallb_forall _ _) hn idecl hin) as h. cbn in h.
    unfold ind_body_propositional in h. now apply negb_true_iff in h.
Qed.

(** The residual condition: in a block in [Type], no constructor argument
    mentions an earlier recursive argument, annotations included. *)
Definition rec_args_annot_ok (kn : kername) (mdecl : mutual_inductive_body) : Prop :=
  Forall (fun idecl => Sort.is_propositional idecl.(ind_sort) = false ->
    Forall (fun cdecl => rec_args_ok kn [] (List.rev cdecl.(cstr_args))) idecl.(ind_ctors))
    mdecl.(ind_bodies).

Definition rec_args_annot_okb (kn : kername) (mdecl : mutual_inductive_body) : bool :=
  forallb (fun idecl => Sort.is_propositional idecl.(ind_sort) ||
    forallb (fun cdecl => rec_args_ok kn [] (List.rev cdecl.(cstr_args))) idecl.(ind_ctors))
    mdecl.(ind_bodies).

Lemma rec_args_annot_okb_spec kn mdecl :
  rec_args_annot_okb kn mdecl = true -> rec_args_annot_ok kn mdecl.
Proof.
  intros h. apply Forall_forall. intros idecl hin hs.
  pose proof (proj1 (forallb_forall _ _) h idecl hin) as h1. cbn in h1.
  rewrite hs in h1. cbn in h1. apply Forall_forall. intros cdecl hc.
  exact (proj1 (forallb_forall _ _) h1 cdecl hc).
Qed.

(** Without recursive arguments there is nothing to check. *)
Lemma rec_args_ok_norec kn T :
  forallb (fun d => negb (decl_is_rec_arg kn d)) T = true -> rec_args_ok kn [] T = true.
Proof.
  induction T as [|d T IH]; cbn; [reflexivity|]. intros h.
  apply andb_true_iff in h as [h1 h2]. unfold decl_is_rec_arg in h1.
  destruct (decl_body d); [exact (IH h2)|].
  destruct (no_ind_occ kn (decl_type d)); cbn in *; [exact (IH h2)|discriminate].
Qed.

Lemma typed_shape_supported kn mdecl :
  typed_shape kn mdecl -> rec_args_annot_ok kn mdecl -> supported_decl kn mdecl.
Proof.
  intros [hp|hr] ha; [right; left; exact hp|]. right. right.
  apply Forall_forall. intros idecl hin.
  destruct (proj1 (Forall_forall _ _) hr idecl hin) as [hs hc]. split; [exact hs|].
  pose proof (proj1 (Forall_forall _ _) ha idecl hin hs) as hk.
  apply Forall_forall. intros cdecl hcd. split.
  - exact (proj1 (proj1 (Forall_forall _ _) hc cdecl hcd)).
  - exact (proj1 (Forall_forall _ _) hk cdecl hcd).
Qed.

Definition ind_decls_all (P : kername -> mutual_inductive_body -> Prop)
    (decls : global_declarations) : Prop :=
  Forall (fun d => match d.2 with
                   | InductiveDecl mdecl => P d.1 mdecl
                   | ConstantDecl _ => True
                   end) decls.

Section Typed.
Context {cf : checker_flags} {pc : PositivityCriterion} {gc : GuardChecker}.

Lemma wf_typed_shape (Σ : global_env) : wf Σ -> ind_decls_all typed_shape Σ.(declarations).
Proof.
  intros [_ hd]. unfold ind_decls_all.
  induction hd as [|Σ' kn d hd IH od]; constructor; [|exact IH].
  destruct d as [c|mdecl]; cbn; [exact I|].
  pose proof (on_global_decl_d _ _ _ _ _ _ od) as o. cbn in o.
  exact (kernel_typed_shape kn mdecl (onSortsUniform o) (onRecArgsIndependent o)).
Qed.

Theorem wf_supported (Σ : global_env) :
  wf Σ -> ind_decls_all rec_args_annot_ok Σ.(declarations) ->
  ind_decls_all supported_decl Σ.(declarations).
Proof.
  intros wfΣ ha. pose proof (wf_typed_shape Σ wfΣ) as hs. unfold ind_decls_all in *.
  apply Forall_forall. intros [kn d] hin.
  pose proof (proj1 (Forall_forall _ _) hs _ hin) as h1.
  pose proof (proj1 (Forall_forall _ _) ha _ hin) as h2. cbn in *.
  destruct d as [c|mdecl]; [exact I|]. exact (typed_shape_supported kn mdecl h1 h2).
Qed.

Theorem only_supported_of_wf (Σ : global_env) :
  wf Σ ->
  ind_decls_all (fun kn mdecl => plain_decl kn mdecl /\ rec_args_annot_ok kn mdecl) Σ.(declarations) ->
  only_supported Σ.
Proof.
  intros wfΣ ha. pose proof (wf_typed_shape Σ wfΣ) as hs.
  unfold ind_decls_all, only_supported in *.
  apply Forall_forall. intros [kn d] hin.
  pose proof (proj1 (Forall_forall _ _) hs _ hin) as h1.
  pose proof (proj1 (Forall_forall _ _) ha _ hin) as h2. cbn in *.
  destruct d as [c|mdecl]; [exact I|]. destruct h2 as [hp hr].
  split; [exact (typed_shape_supported kn mdecl h1 hr)|exact hp].
Qed.

End Typed.
