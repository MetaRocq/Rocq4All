(* Distributed under the terms of the MIT license. *)
(** * What typing gives of [supported_decl]

    The kernel asks of every inductive block ([on_inductive]) that its
    bodies are all propositional or all non-propositional
    ([onSortsUniform]) and that its constructors have block-free [let]s and
    no argument mentioning an earlier recursive one
    ([onRecArgsIndependent]).  This file derives [supported_decl] of
    [SupportedSpec.v] from these two fields.

    - A block of propositions is a [prop_block].
    - A block in [Type] is a [rel_block]: the kernel rule and
      [rec_args_idx_ok] use the same occurrence test [noccur_plain_idx]
      (the computational positions, the indices of a match, the expansion
      of a string literal) and the same notion of recursive argument
      ([decl_is_rec_arg]).
    - Hence [wf Σ] gives [supported_decl] for every block
      ([wf_supported]), and [only_supported] follows from [plain_decl]
      alone ([only_supported_of_wf]).
    - [noccur_between], which inspects every annotation, implies
      [noccur_plain_idx] ([noccur_between_plain_idx]), so the stricter
      [rec_args_ok] implies [rec_args_idx_ok] ([rec_args_ok_idx]).

    The file is generic (no set model content). *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping.
From MetaRocq.SetModel Require Import SupportedSpec.

Set Default Goal Selector "!".

(** [noccur_plain_idx] inspects every position [interp] reads: the
    computational ones, the indices of a match and the expansion of a string
    literal.  [noccur_between] inspects the other annotations too. *)
Lemma noccur_between_plain_idx t : forall k n, noccur_between k n t -> noccur_plain_idx k n t.
Proof.
  induction t using term_forall_list_ind; intros k nn; cbn; try easy.
  all: try solve [solve_all].
  - destruct X as (hpars & hinds & _ & hret).
    move/andP => [/andP [hp hc] hb].
    move: hp. unfold test_predicate_k. move/andP => [/andP [/andP [/andP [_ hp] hi] _] hr].
    rewrite (IHt _ _ hc) (hret _ _ hr).
    apply/andP; split; [apply/andP; split; [apply/andP; split; [apply/andP; split|reflexivity]|reflexivity]|].
    + solve_all.
    + solve_all.
    + move: hb. unfold test_branches_k, test_branch_k.
      induction X0 as [|x l' [_ hx] _ IH]; cbn; [easy|].
      move/andP => [/andP [_ h] tl]. apply/andP; split; [exact (hx _ _ h)|exact (IH tl)].
  - generalize (#|m| + k) as k'; intros k'.
    induction X as [|d m' [h1 h2] _ IH]; cbn; [easy|].
    move/andP => [hd tl]. unfold test_def in hd. move/andP: hd => [a b].
    apply/andP; split; [|exact (IH tl)]. unfold test_def. now rewrite (h1 _ _ a) (h2 _ _ b).
  - generalize (#|m| + k) as k'; intros k'.
    induction X as [|d m' [h1 h2] _ IH]; cbn; [easy|].
    move/andP => [hd tl]. unfold test_def in hd. move/andP: hd => [a b].
    apply/andP; split; [|exact (IH tl)]. unfold test_def. now rewrite (h1 _ _ a) (h2 _ _ b).
Qed.

Lemma rec_args_ok_idx kn T : forall recs,
  rec_args_ok kn recs T = true -> rec_args_idx_ok kn recs T = true.
Proof.
  induction T as [|d T IH]; intros recs; cbn [rec_args_ok rec_args_idx_ok]; [reflexivity|].
  intros h. apply andb_true_iff in h as [h1 h2]. apply andb_true_iff. split; [|exact (IH _ h2)].
  eapply forallb_impl; [|exact h1]. cbv beta. intros i _ hi.
  apply andb_true_iff in hi as [x y]. apply andb_true_iff. split.
  - exact (noccur_between_plain_idx _ _ _ x).
  - destruct (decl_body d); cbn in *; [exact (noccur_between_plain_idx _ _ _ y)|reflexivity].
Qed.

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

Lemma rec_args_idx_gen kn T Γ1 :
  ctx_rec_args_independent kn (List.rev T ++ Γ1) = true ->
  rec_args_idx_ok kn (recs_of kn Γ1) T = true.
Proof.
  induction T as [|d T IH] in Γ1 |- *; [reflexivity|].
  cbn [List.rev rec_args_idx_ok]. intros h.
  rewrite -app_assoc in h. cbn [app] in h.
  apply andb_true_iff. split.
  - destruct (ctx_rec_args_independent_nth kn _ h #|List.rev T| d) as [_ ha].
    { rewrite nth_error_app2; [lia|]. rewrite Nat.sub_diag. reflexivity. }
    rewrite skipn_S_app in ha.
    exact (rec_vars_absent_recs kn 0 Γ1 d ha).
  - exact (IH (d :: Γ1) h).
Qed.

Lemma ctx_rec_args_idx kn Γ :
  ctx_rec_args_independent kn Γ = true -> rec_args_idx_ok kn [] (List.rev Γ) = true.
Proof.
  intros h. apply (rec_args_idx_gen kn (List.rev Γ) []).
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

(** What the two kernel fields give: a block of propositions or a block in
    [Type] with independent recursive arguments. *)
Lemma kernel_supported_rec kn mdecl :
  ind_sorts_uniform mdecl = true -> ind_rec_args_independent kn mdecl = true ->
  prop_block kn mdecl \/ rel_block kn mdecl.
Proof.
  intros hu hi.
  assert (hc : forall idecl, In idecl mdecl.(ind_bodies) ->
    Forall (fun cdecl => Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true)
                           cdecl.(cstr_args) /\
                         rec_args_idx_ok kn [] (List.rev cdecl.(cstr_args))) idecl.(ind_ctors)).
  { intros idecl hin. apply Forall_forall. intros cdecl hc.
    unfold ind_rec_args_independent in hi.
    pose proof (proj1 (forallb_forall _ _) hi idecl hin) as h1. cbn in h1.
    pose proof (proj1 (forallb_forall _ _) h1 cdecl hc) as h2. cbn in h2.
    split; [exact (ctx_rec_args_lets kn _ h2)|exact (ctx_rec_args_idx kn _ h2)]. }
  unfold ind_sorts_uniform, bodies_sorts_uniform in hu.
  apply orb_true_iff in hu as [hp|hn].
  - left. apply Forall_forall. intros idecl hin. split.
    + exact (proj1 (forallb_forall _ _) hp idecl hin).
    + eapply Forall_impl; [exact (hc idecl hin)|]. intros cdecl h. exact (proj1 h).
  - right. apply Forall_forall. intros idecl hin. split; [|exact (hc idecl hin)].
    pose proof (proj1 (forallb_forall _ _) hn idecl hin) as h. cbn in h.
    unfold ind_body_propositional in h. now apply negb_true_iff in h.
Qed.

Lemma kernel_supported kn mdecl :
  ind_sorts_uniform mdecl = true -> ind_rec_args_independent kn mdecl = true ->
  supported_decl kn mdecl.
Proof. intros hu hi. right. exact (kernel_supported_rec kn mdecl hu hi). Qed.

Definition ind_decls_all (P : kername -> mutual_inductive_body -> Prop)
    (decls : global_declarations) : Prop :=
  Forall (fun d => match d.2 with
                   | InductiveDecl mdecl => P d.1 mdecl
                   | ConstantDecl _ => True
                   end) decls.

Section Typed.
Context {cf : checker_flags} {pc : PositivityCriterion} {gc : GuardChecker}.

(** The same fact on a list of typed declarations: the form used by the
    direct gate, whose boolean test no longer checks [supported_decl]. *)
Theorem on_decls_supported univs retro decls :
  on_global_decls (lift_typing typing) univs retro decls -> ind_decls_all supported_decl decls.
Proof.
  intros hd. unfold ind_decls_all.
  induction hd as [|Σ' kn d hd IH od]; constructor; [|exact IH].
  destruct d as [c|mdecl]; cbn; [exact I|].
  pose proof (on_global_decl_d _ _ _ _ _ _ od) as o. cbn in o.
  exact (kernel_supported kn mdecl (onSortsUniform o) (onRecArgsIndependent o)).
Qed.

Theorem wf_supported (Σ : global_env) : wf Σ -> ind_decls_all supported_decl Σ.(declarations).
Proof. intros [_ hd]. exact (on_decls_supported _ _ _ hd). Qed.

Theorem only_supported_of_wf (Σ : global_env) :
  wf Σ -> only_plain Σ -> only_supported Σ.
Proof.
  intros wfΣ ha. pose proof (wf_supported Σ wfΣ) as hs.
  unfold ind_decls_all, only_supported in *.
  apply Forall_forall. intros [kn d] hin.
  pose proof (proj1 (Forall_forall _ _) hs _ hin) as h1.
  pose proof (proj1 (Forall_forall _ _) ha _ hin) as h2. cbn in *.
  destruct d as [c|mdecl]; [exact I|]. split; [exact h1|exact h2].
Qed.

End Typed.

(** [only_plain] is [ind_decls_all plain_decl], and is implied by
    [only_supported]. *)
Lemma only_plain_ind_decls_all (Σ : global_env) :
  only_plain Σ <-> ind_decls_all plain_decl Σ.(declarations).
Proof. reflexivity. Qed.

Lemma only_supported_plain (Σ : global_env) : only_supported Σ -> only_plain Σ.
Proof.
  unfold only_supported, only_plain. intros h. eapply Forall_impl; [exact h|].
  intros [kn [cb|mdecl]]; cbn; [easy|]. now intros [_ hp].
Qed.
