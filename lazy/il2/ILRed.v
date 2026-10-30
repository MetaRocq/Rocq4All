(** * ILRed.v — the IL calculus: flags, the rule table, [cred F], [normal_F]

    M0 (DESIGN.md §3, §10; R0 E1/E2/E5a; R1 C2/C3/C6).  Ported from
    il2/experiment/Red.v (IL half) and Normal.v; the PCUIC half is
    [TransRed.v].

    - [readings]: the calculus's (and the machine's) view of the
      constructor and projection table entries — integers only.
    - [flags]: β, ζ, ι, fix, δ per atom, and (R1, C2/E14) a projection flag
      *per projection entry* [f_proj], set by the front end to
      [ι ∧ (unfolded_p ∨ p ∈ tr_prj)].  There is no [all_flags] with
      [f_delta = fun _ => true] (R1 §2.8): the front end's flags are
      [TransRed.flags_of] of PCUIC-level flags (R2, C11), δ on the atoms
      with a contractum only.
    - [ihead F]: one rule per PCUIC rule (§3's table), guarded by the flag
      and by PCUIC's own side condition; δ reads the global table [glob].
    - [cred F]: closed contraction of [ihead F] in every position PCUIC's
      [red1] reduces in, and nowhere else (not in branch-context let
      bodies, not under [Ithunk]/[Iforce]: the calculus is on stripped
      terms).  [ired F] is its reflexive-transitive closure.
    - [inormal] (= [normal_F], R1 C6): no subterm in a [cred] position has
      the shape of an [ihead F] redex, closedness ignored.
    - [cred_iclosed] (R2, C18): [cred F] preserves IL scoping, given
      IL-closed δ bodies (what M1's machine needs).

    Imports only IL.v (Stdlib + [BasicAst]). *)

From Stdlib Require Import List Arith Lia Relations.
From MetaRocq.Common Require Import BasicAst.
From IL2 Require Import IL.
Import ListNotations.

Set Default Goal Selector "!".
Open Scope bool_scope.

(** ** Table readings (the machine's view of the entries) *)

Record readings : Type := mkreadings {
  cr_ind   : gidx -> gidx; (** the inductive (table index) of a constructor entry *)
  cr_c     : gidx -> nat;  (** its constructor number *)
  pr_ind   : gidx -> gidx; (** the inductive (table index) of a projection entry *)
  pr_npars : gidx -> nat;
  pr_arg   : gidx -> nat
}.

(** ** Flags (R1: [f_proj] per projection entry, [f_delta] per atom) *)

Record flags : Type := mkflags {
  f_beta  : bool;
  f_zeta  : bool;
  f_iota  : bool;
  f_fix   : bool;
  f_delta : gidx -> bool;  (** per atom index *)
  f_proj  : gidx -> bool   (** per projection entry (E14) *)
}.

(** ** The ι contractum (E1), fixpoints, [is_constructor] (E5a) *)

Fixpoint iassum (ctx : list (aname * option il)) : nat :=
  match ctx with
  | [] => 0
  | (_, None) :: ctx' => S (iassum ctx')
  | (_, Some _) :: ctx' => iassum ctx'
  end.

(** The substitution for a branch body (E1): innermost declaration first;
    an assumption takes the next field (fields innermost first), a let
    binder its body with the (closed) parameters and the outer values
    substituted.  This is PCUIC's [context_subst] on IL terms, and it is
    where [iota_red]'s [expand_lets] goes: no lifting. *)
Fixpoint ictx_subst (pars : list il) (ctx : list (option il)) (rfields : list il) : list il :=
  match ctx with
  | [] => []
  | Some b :: ctx' => let s := ictx_subst pars ctx' rfields in isubst (s ++ List.rev pars) 0 b :: s
  | None :: ctx' =>
      match rfields with
      | a :: rf => a :: ictx_subst pars ctx' rf
      | [] => []
      end
  end.

Definition iiota (npar : nat) (pars args : list il) (br : list (aname * option il) * il) : il :=
  isubst (ictx_subst pars (map snd (fst br)) (List.rev (skipn npar args))) 0 (snd br).

Definition ifix_subst (mfix : list (aname * il * nat * il)) : list il :=
  let fix aux n := match n with 0 => [] | S n => Ifix mfix n :: aux n end in aux (length mfix).

Definition iunfold_fix (mfix : list (aname * il * nat * il)) (i : nat) : option (nat * il) :=
  match nth_error mfix i with
  | Some d => Some (fd_rarg d, isubst (ifix_subst mfix) 0 (fd_body d))
  | None => None
  end.

(** PCUIC's [isConstruct_app]: any constructor application, under-applied
    included (E5a). *)
Definition iis_ctor_app (a : il) : bool :=
  match fst (spine a) with Ictor _ => true | _ => false end.

Definition iis_constructor (n : nat) (args : list il) : bool :=
  match nth_error args n with Some a => iis_ctor_app a | None => false end.

(** ** FixRel: the relevance of a fixpoint's recursive argument (lazy port, WP-A2a)

    Rocq4All's [cumul_fix] unfolds a fixpoint only when its recursive
    argument's type is relevant ([PCUICCumulativitySpec.v:1167-1184]); the
    Template driver reads that relevance syntactically off the component's
    declared type: the [rarg]-th product binder of the type, local
    definitions skipped ([template_telescope_binder]/[template_fix_relevance],
    [TemplateConversion.v:72-80]).  [itele_binder] is that reading on IL
    types: [Iprod] carries the binder's [aname] (with its relevance),
    [Ilet] is skipped; the laziness markers [Ithunk]/[Iforce] are
    transparent (the Template side has none; with them [itele_binder] is
    invariant under [strip], [itele_binder_strip]). *)
Fixpoint itele_binder (k : nat) (t : il) : option aname :=
  match t with
  | Iprod na _ B => match k with 0 => Some na | S k => itele_binder k B end
  | Ilet _ _ _ b => itele_binder k b
  | Ithunk p | Iforce p => itele_binder k p
  | _ => None
  end.

(** The verdict on the binder the reading found.  **The single point that
    decides the non-telescope case** ([None]: the type has fewer than
    [rarg + 1] syntactic product binders, e.g. a constant that unfolds to a
    product): it is *blocked* (no unfolding), the conservative choice (the
    driver's [template_whnf] fails there, [TemplateConversion.v:617];
    WP-B1 translates every [tFix] and typed fixpoints always have the
    telescope, [wf_fixpoint]/[check_one_fix], PCUICCumulativitySpec.v:555-586,
    so the case is unreachable on typed input).  Only [fd_rel_ok_dsubst] (below)
    and [ILStepCalc.fix_rel_dec] depend on [rel_ok_binder None = false]. *)
Definition rel_ok_binder (o : option aname) : bool :=
  match o with
  | Some na => match binder_relevance na with Relevant => true | Irrelevant => false end
  | None => false
  end.

(** A component may unfold: its recursive argument's binder is relevant. *)
Definition fd_rel_ok (d : aname * il * nat * il) : bool :=
  rel_ok_binder (itele_binder (fd_rarg d) (fd_type d)).

Definition fix_rel_ok (mfix : list (aname * il * nat * il)) (i : nat) : bool :=
  match nth_error mfix i with Some d => fd_rel_ok d | None => false end.

Section Calc.
Variable rd : readings.
Variable glob : gidx -> il.   (** the δ table: an atom's (closed) contractum, [TransRed.glob_coh] *)

(** ** The rule table (DESIGN.md §3, E2, R1 C2/C3) *)

Inductive ihead (F : flags) : il -> il -> Prop :=
| ih_beta na A b a : f_beta F = true -> ihead F (Iapp (Ilam na A b) a) (isubst [a] 0 b)
| ih_zeta na d A b : f_zeta F = true -> ihead F (Ilet na d A b) (isubst [d] 0 b)
| ih_iota ci pars pr r args brs br :
    f_iota F = true ->
    cr_ind rd r = ci_ind_i ci ->
    nth_error brs (cr_c rd r) = Some br ->
    length args = ci_npar_i ci + iassum (fst br) ->
    ihead F (Icase ci pars pr (mkIApps (Ictor r) args) brs) (iiota (ci_npar_i ci) pars args br)
| ih_proj p r args a :
    f_proj F p = true ->
    cr_ind rd r = pr_ind rd p -> cr_c rd r = 0 ->
    nth_error args (pr_npars rd p + pr_arg rd p) = Some a ->
    ihead F (Iproj p (mkIApps (Ictor r) args)) a
| ih_fix mfix i args narg fn :
    f_fix F = true ->
    fix_rel_ok mfix i = true ->
    iunfold_fix mfix i = Some (narg, fn) ->
    iis_constructor narg args = true ->
    ihead F (mkIApps (Ifix mfix i) args) (mkIApps fn args)
| ih_delta g : f_delta F g = true -> ihead F (Iatom g) (glob g).

(** ** [cred F]: closed contraction in every PCUIC position

    One-hole list positions are written [l1 ++ x :: l2] (PCUIC's [OnOne2]). *)
Inductive cred (F : flags) : il -> il -> Prop :=
| cr_head t u : ihead F t u -> iclosed 0 t = true -> cred F t u
| cr_prod_l na A A' B : cred F A A' -> cred F (Iprod na A B) (Iprod na A' B)
| cr_prod_r na A B B' : cred F B B' -> cred F (Iprod na A B) (Iprod na A B')
| cr_lam_l na A A' b : cred F A A' -> cred F (Ilam na A b) (Ilam na A' b)
| cr_lam_r na A b b' : cred F b b' -> cred F (Ilam na A b) (Ilam na A b')
| cr_let_d na d d' A b : cred F d d' -> cred F (Ilet na d A b) (Ilet na d' A b)
| cr_let_ty na d A A' b : cred F A A' -> cred F (Ilet na d A b) (Ilet na d A' b)
| cr_let_b na d A b b' : cred F b b' -> cred F (Ilet na d A b) (Ilet na d A b')
| cr_app_l f f' a : cred F f f' -> cred F (Iapp f a) (Iapp f' a)
| cr_app_r f a a' : cred F a a' -> cred F (Iapp f a) (Iapp f a')
| cr_case_par ci p1 x x' p2 pr c brs : cred F x x' ->
    cred F (Icase ci (p1 ++ x :: p2) pr c brs) (Icase ci (p1 ++ x' :: p2) pr c brs)
| cr_case_ret ci pars pr pr' c brs : cred F pr pr' ->
    cred F (Icase ci pars pr c brs) (Icase ci pars pr' c brs)
| cr_case_scr ci pars pr c c' brs : cred F c c' ->
    cred F (Icase ci pars pr c brs) (Icase ci pars pr c' brs)
| cr_case_br ci pars pr c b1 ctx b b' b2 : cred F b b' ->
    cred F (Icase ci pars pr c (b1 ++ (ctx, b) :: b2)) (Icase ci pars pr c (b1 ++ (ctx, b') :: b2))
| cr_proj p c c' : cred F c c' -> cred F (Iproj p c) (Iproj p c')
| cr_fix_ty m1 na ty ty' ra b m2 i : cred F ty ty' ->
    cred F (Ifix (m1 ++ (na, ty, ra, b) :: m2) i) (Ifix (m1 ++ (na, ty', ra, b) :: m2) i)
| cr_fix_body m1 na ty ra b b' m2 i : cred F b b' ->
    cred F (Ifix (m1 ++ (na, ty, ra, b) :: m2) i) (Ifix (m1 ++ (na, ty, ra, b') :: m2) i).

(** Many steps. *)
Definition ired (F : flags) : il -> il -> Prop := clos_refl_trans il (cred F).

(** ** [cred_nb F]: the non-block fragment (review F1, packet M)

    [cred] without the fixpoint block congruences [cr_fix_ty]/[cr_fix_body]
    (the IL has no cofixpoint terms, hence no cofix block congruence): the
    steps whose image is [Red1aNb.red1a_nb].  The machine's soundness chain
    ([ILLazySound]'s [HR_F]) takes only these. *)
Inductive cred_nb (F : flags) : il -> il -> Prop :=
| crn_head t u : ihead F t u -> iclosed 0 t = true -> cred_nb F t u
| crn_prod_l na A A' B : cred_nb F A A' -> cred_nb F (Iprod na A B) (Iprod na A' B)
| crn_prod_r na A B B' : cred_nb F B B' -> cred_nb F (Iprod na A B) (Iprod na A B')
| crn_lam_l na A A' b : cred_nb F A A' -> cred_nb F (Ilam na A b) (Ilam na A' b)
| crn_lam_r na A b b' : cred_nb F b b' -> cred_nb F (Ilam na A b) (Ilam na A b')
| crn_let_d na d d' A b : cred_nb F d d' -> cred_nb F (Ilet na d A b) (Ilet na d' A b)
| crn_let_ty na d A A' b : cred_nb F A A' -> cred_nb F (Ilet na d A b) (Ilet na d A' b)
| crn_let_b na d A b b' : cred_nb F b b' -> cred_nb F (Ilet na d A b) (Ilet na d A b')
| crn_app_l f f' a : cred_nb F f f' -> cred_nb F (Iapp f a) (Iapp f' a)
| crn_app_r f a a' : cred_nb F a a' -> cred_nb F (Iapp f a) (Iapp f a')
| crn_case_par ci p1 x x' p2 pr c brs : cred_nb F x x' ->
    cred_nb F (Icase ci (p1 ++ x :: p2) pr c brs) (Icase ci (p1 ++ x' :: p2) pr c brs)
| crn_case_ret ci pars pr pr' c brs : cred_nb F pr pr' ->
    cred_nb F (Icase ci pars pr c brs) (Icase ci pars pr' c brs)
| crn_case_scr ci pars pr c c' brs : cred_nb F c c' ->
    cred_nb F (Icase ci pars pr c brs) (Icase ci pars pr c' brs)
| crn_case_br ci pars pr c b1 ctx b b' b2 : cred_nb F b b' ->
    cred_nb F (Icase ci pars pr c (b1 ++ (ctx, b) :: b2)) (Icase ci pars pr c (b1 ++ (ctx, b') :: b2))
| crn_proj p c c' : cred_nb F c c' -> cred_nb F (Iproj p c) (Iproj p c').

Definition ired_nb (F : flags) : il -> il -> Prop := clos_refl_trans il (cred_nb F).

(** ** [normal_F] from the rule table (R1, C6) *)

Definition ctor_redex (h : il) (k : gidx -> list il -> bool) (args : list il) : bool :=
  match h with Ictor r => k r args | _ => false end.

Definition redex_head (F : flags) (t : il) : bool :=
  match t with
  | Iapp f _ =>
      (match f with Ilam _ _ _ => f_beta F | _ => false end) ||
      (let '(h, args) := spine t in
       match h with
       | Ifix mfix i =>
           f_fix F && fix_rel_ok mfix i && match iunfold_fix mfix i with Some (narg, _) => iis_constructor narg args | None => false end
       | _ => false
       end)
  | Ilet _ _ _ _ => f_zeta F
  | Icase ci _ _ c brs =>
      f_iota F &&
      (let '(h, args) := spine c in
       ctor_redex h (fun r args =>
         gidx_eqb (cr_ind rd r) (ci_ind_i ci) &&
         match nth_error brs (cr_c rd r) with
         | Some br => Nat.eqb (length args) (ci_npar_i ci + iassum (fst br))
         | None => false
         end) args)
  | Iproj p c =>
      f_proj F p &&
      (let '(h, args) := spine c in
       ctor_redex h (fun r args =>
         gidx_eqb (cr_ind rd r) (pr_ind rd p) && Nat.eqb (cr_c rd r) 0 &&
         match nth_error args (pr_npars rd p + pr_arg rd p) with Some _ => true | None => false end) args)
  | Iatom g => f_delta F g
  | _ => false
  end.

(** Every position [cred] reduces in (and under the laziness markers, which
    the calculus never sees: it runs on [strip]ped terms). *)
Fixpoint has_redex (F : flags) (t : il) : bool :=
  redex_head F t ||
  match t with
  | Iprod _ A B | Ilam _ A B => has_redex F A || has_redex F B
  | Ilet _ d A b => has_redex F d || has_redex F A || has_redex F b
  | Iapp f a => has_redex F f || has_redex F a
  | Icase _ pars pr c brs =>
      existsb (has_redex F) pars || has_redex F pr || has_redex F c || existsb (fun br => has_redex F (snd br)) brs
  | Iproj _ c => has_redex F c
  | Ifix mfix _ => existsb (fun d => has_redex F (fd_type d) || has_redex F (fd_body d)) mfix
  | Ithunk p | Iforce p => has_redex F p
  | _ => false
  end.

Definition inormal (F : flags) (t : il) : bool := negb (has_redex F t).

End Calc.

(** ** Facts about the table and [normal_F] *)

Lemma spine_acc_mkIApps_head : forall h args acc, (forall f a, h <> Iapp f a) ->
  spine_acc (mkIApps h args) acc = (h, args ++ acc).
Proof.
  intros h args; revert h; induction args using rev_ind; intros h acc Hh.
  - cbn. destruct h; try reflexivity. exfalso; eapply Hh; reflexivity.
  - rewrite mkIApps_snoc. cbn. rewrite IHargs by exact Hh. rewrite <- app_assoc. reflexivity.
Qed.

Lemma spine_mkIApps_head : forall h args, (forall f a, h <> Iapp f a) -> spine (mkIApps h args) = (h, args).
Proof. intros. unfold spine. rewrite spine_acc_mkIApps_head by auto. rewrite app_nil_r. reflexivity. Qed.

(** The check is complete for the rule table. *)
Theorem ihead_redex_head : forall rd glob F t u, ihead rd glob F t u -> redex_head rd F t = true.
Proof.
  intros rd glob F t u H. destruct H; cbn.
  - rewrite H. reflexivity.
  - exact H.
  - rewrite H. rewrite spine_mkIApps_head by discriminate. cbn.
    rewrite H0, gidx_eqb_refl, H1, H2, Nat.eqb_refl. reflexivity.
  - rewrite H. rewrite spine_mkIApps_head by discriminate. cbn.
    rewrite H0, gidx_eqb_refl, H1, !Nat.eqb_refl, H2. reflexivity.
  - destruct args as [|a args] using rev_ind.
    + unfold iis_constructor in H2. destruct narg; discriminate.
    + rewrite mkIApps_snoc. cbn [redex_head].
      replace (spine (Iapp (mkIApps (Ifix mfix i) args) a)) with (Ifix mfix i, args ++ [a]).
      2:{ rewrite <- mkIApps_snoc, spine_mkIApps_head by discriminate. reflexivity. }
      rewrite H, H0, H1, H2. apply Bool.orb_true_r.
  - exact H.
Qed.

Lemma existsb_mid {A} (p : A -> bool) : forall l1 x l2, p x = true -> existsb p (l1 ++ x :: l2) = true.
Proof. intros l1 x l2 H. rewrite existsb_app. cbn. rewrite H. rewrite !Bool.orb_true_r. reflexivity. Qed.

(** A [normal_F] term has no [cred F] step. *)
Theorem cred_has_redex : forall rd glob F t u, cred rd glob F t u -> has_redex rd F t = true.
Proof.
  intros rd glob F t u H. induction H; cbn [has_redex];
    repeat match goal with H : has_redex _ _ ?x = true |- context [has_redex _ _ ?x] => rewrite H end;
    rewrite ?Bool.orb_true_r; try reflexivity.
  - apply ihead_redex_head in H. destruct t; cbn [has_redex]; rewrite H; reflexivity.
  - rewrite (existsb_mid _ p1 x p2 IHcred). rewrite !Bool.orb_true_r. reflexivity.
  - rewrite (existsb_mid (fun br => has_redex rd F (snd br)) b1 (ctx, b) b2 IHcred).
    rewrite !Bool.orb_true_r. reflexivity.
  - rewrite (existsb_mid (fun d => has_redex rd F (fd_type d) || has_redex rd F (fd_body d)) m1 (na, ty, ra, b) m2).
    + rewrite Bool.orb_true_r. reflexivity.
    + cbn. rewrite IHcred. reflexivity.
  - rewrite (existsb_mid (fun d => has_redex rd F (fd_type d) || has_redex rd F (fd_body d)) m1 (na, ty, ra, b) m2).
    + rewrite Bool.orb_true_r. reflexivity.
    + cbn. rewrite IHcred. apply Bool.orb_true_r.
Qed.

Corollary inormal_no_cred : forall rd glob F t u, inormal rd F t = true -> ~ cred rd glob F t u.
Proof.
  intros rd glob F t u Hn Hc. apply cred_has_redex in Hc. unfold inormal in Hn. rewrite Hc in Hn. discriminate.
Qed.

(** ** FixRel: the reading is invariant under [strip] and substitution

    The tree evaluator reads [fd_rel_ok] off the *code* of a component; the
    calculus off its decoding ([ILStepCalc.fix_dec]: [isubst es 0 (strip
    ty)]).  A binder found on the code is found, the same, on every
    decoding; the non-telescope case ([None]) may become [Some] when a free
    index of the type is substituted by a product, so the converse needs
    [itele_binder (fd_rarg d) (fd_type d) <> None] ([fd_rel_ok_dsubst_eq],
    which holds on B1's output by [wf_fixpoint]; WP-D3 carries it in its code invariant). *)

Lemma itele_binder_strip : forall t k, itele_binder k (strip t) = itele_binder k t.
Proof.
  induction t; intros k; cbn [strip itele_binder]; try reflexivity; auto.
  destruct k; [reflexivity|apply IHt2].
Qed.

Lemma itele_binder_isubst : forall t k s j na, itele_binder k t = Some na -> itele_binder k (isubst s j t) = Some na.
Proof.
  induction t; intros k s j na H; cbn [isubst itele_binder] in *; try discriminate; eauto.
  destruct k; [exact H|eauto].
Qed.

Lemma itele_binder_dsubst : forall t k s j na, itele_binder k t = Some na ->
  itele_binder k (isubst s j (strip t)) = Some na.
Proof. intros. apply itele_binder_isubst. rewrite itele_binder_strip. assumption. Qed.

Lemma fd_rel_ok_dsubst : forall na ty ra b s j b', fd_rel_ok (na, ty, ra, b) = true ->
  fd_rel_ok (na, isubst s j (strip ty), ra, b') = true.
Proof.
  unfold fd_rel_ok; cbn [fd_rarg fd_type]. intros na ty ra b s j b' H.
  destruct (itele_binder ra ty) as [nb|] eqn:E; [|discriminate].
  rewrite (itele_binder_dsubst _ _ _ _ _ E). exact H.
Qed.

Lemma fd_rel_ok_dsubst_eq : forall na ty ra b s j b', itele_binder ra ty <> None ->
  fd_rel_ok (na, isubst s j (strip ty), ra, b') = fd_rel_ok (na, ty, ra, b).
Proof.
  unfold fd_rel_ok; cbn [fd_rarg fd_type]. intros na ty ra b s j b' H.
  destruct (itele_binder ra ty) as [nb|] eqn:E; [|congruence].
  rewrite (itele_binder_dsubst _ _ _ _ _ E). reflexivity.
Qed.

(** ** Scoping is preserved (R2, C18) *)

Fixpoint ictx_closed (npars : nat) (ctx : list (option il)) : bool :=
  match ctx with
  | [] => true
  | None :: ctx' => ictx_closed npars ctx'
  | Some b :: ctx' => ictx_closed npars ctx' && iclosed (length ctx' + npars) b
  end.

Lemma ctxc_ictx_closed : forall npars (ctx : list (aname * option il)),
  (fix ctxc (ctx : list (aname * option il)) : bool :=
     match ctx with
     | [] => true
     | (_, None) :: ctx' => ctxc ctx'
     | (_, Some b) :: ctx' => ctxc ctx' && iclosed (length ctx' + npars) b
     end) ctx = ictx_closed npars (map snd ctx).
Proof. intros npars ctx; induction ctx as [|[na [b|]] ctx IH]; cbn; rewrite ?IH, ?length_map; reflexivity. Qed.



Lemma forallb_rev' {A} (f : A -> bool) l : forallb f (List.rev l) = forallb f l.
Proof.
  induction l as [|a l IH]; cbn; [reflexivity|]. rewrite forallb_app, IH. cbn.
  rewrite Bool.andb_true_r, Bool.andb_comm. reflexivity.
Qed.

Fixpoint nassum_o (ctx : list (option il)) : nat :=
  match ctx with [] => 0 | None :: c => S (nassum_o c) | Some _ :: c => nassum_o c end.

Lemma iassum_nassum_o : forall ctx, iassum ctx = nassum_o (map snd ctx).
Proof. induction ctx as [|[na [b|]] ctx IH]; cbn; auto. Qed.

Lemma ictx_subst_closed : forall pars ctx rf,
  forallb (iclosed 0) pars = true -> forallb (iclosed 0) rf = true -> ictx_closed (length pars) ctx = true ->
  length rf = nassum_o ctx ->
  length (ictx_subst pars ctx rf) = length ctx /\ forallb (iclosed 0) (ictx_subst pars ctx rf) = true.
Proof.
  intros pars ctx; induction ctx as [|[b|] ctx IH]; intros rf Hp Hrf Hc Hl; cbn in *.
  - auto.
  - apply andb_prop in Hc as [Hc Hb]. destruct (IH rf Hp Hrf Hc Hl) as [E1 E2]. cbn. rewrite E1, E2.
    split; [reflexivity|]. rewrite Bool.andb_true_r. apply isubst_iclosed.
    + rewrite forallb_app, E2, forallb_rev', Hp. reflexivity.
    + rewrite length_app, length_rev, E1, Nat.add_0_r. exact Hb.
  - destruct rf as [|a rf]; cbn in *; [discriminate|]. apply andb_prop in Hrf as [Ha Hrf].
    destruct (IH rf Hp Hrf Hc ltac:(lia)) as [E1 E2]. rewrite E1, E2, Ha. auto.
Qed.

Lemma ifix_subst_closed : forall mfix i, iclosed 0 (Ifix mfix i) = true -> forallb (iclosed 0) (ifix_subst mfix) = true.
Proof.
  intros mfix i H. unfold ifix_subst. induction (length mfix); cbn; [reflexivity|].
  rewrite IHn, Bool.andb_true_r. exact H.
Qed.

Lemma length_ifix_subst : forall mfix, length (ifix_subst mfix) = length mfix.
Proof. intros mfix. unfold ifix_subst. induction (length mfix); cbn; auto. Qed.

Lemma ihead_iclosed : forall rd glob F t u, (forall g, f_delta F g = true -> iclosed 0 (glob g) = true) ->
  ihead rd glob F t u -> iclosed 0 t = true -> iclosed 0 u = true.
Proof.
  intros rd glob F t u Hg H Ht. destruct H.
  - cbn in Ht. apply andb_prop in Ht as [Hl Ha]. apply andb_prop in Hl as [_ Hb].
    apply isubst_iclosed; cbn; [rewrite Ha; reflexivity|exact Hb].
  - cbn in Ht. apply andb_prop in Ht as [Ht Hb]. apply andb_prop in Ht as [Hd _].
    apply isubst_iclosed; cbn; [rewrite Hd; reflexivity|exact Hb].
  - cbn in Ht. apply andb_prop in Ht as [Ht Hbrs]. apply andb_prop in Ht as [Ht Hc].
    apply andb_prop in Ht as [Hp _]. rewrite iclosed_mkIApps in Hc. apply andb_prop in Hc as [_ Ha].
    rewrite forallb_forall in Hbrs. specialize (Hbrs br (nth_error_In _ _ H1)).
    apply andb_prop in Hbrs as [Hctx Hb]. rewrite ctxc_ictx_closed in Hctx.
    unfold iiota. destruct (ictx_subst_closed pars (map snd (fst br)) (List.rev (skipn (ci_npar_i ci) args)) Hp)
      as [E1 E2].
    + rewrite forallb_rev'. rewrite <- (firstn_skipn (ci_npar_i ci) args) in Ha.
      rewrite forallb_app in Ha. apply andb_prop in Ha as [_ Ha]. exact Ha.
    + exact Hctx.
    + rewrite length_rev, length_skipn, <- iassum_nassum_o. lia.
    + apply isubst_iclosed; [exact E2|]. rewrite E1, length_map. exact Hb.
  - cbn in Ht. rewrite iclosed_mkIApps in Ht. apply andb_prop in Ht as [_ Ha].
    rewrite forallb_forall in Ha. apply Ha. eapply nth_error_In; eauto.
  - rewrite iclosed_mkIApps in *. apply andb_prop in Ht as [Hf Ha]. rewrite Ha, Bool.andb_true_r.
    unfold iunfold_fix in H1. destruct (nth_error mfix i) as [d|] eqn:Ed; [|discriminate]. injection H1 as _ <-.
    apply isubst_iclosed; [eapply ifix_subst_closed; eauto|].
    rewrite length_ifix_subst, Nat.add_0_r. cbn in Hf. rewrite forallb_forall in Hf.
    specialize (Hf d (nth_error_In _ _ Ed)). destruct d as [[[na ty] ra] b]. apply andb_prop in Hf as [_ Hb].
    rewrite Nat.add_0_r in Hb. exact Hb.
  - apply Hg. exact H.
Qed.

Theorem cred_iclosed : forall rd glob F t u, (forall g, f_delta F g = true -> iclosed 0 (glob g) = true) ->
  cred rd glob F t u -> forall k, iclosed k t = true -> iclosed k u = true.
Proof.
  intros rd glob F t u Hg H. induction H; intros k Hk; cbn in Hk |- *;
    repeat match goal with H : (_ && _) = true |- _ => apply andb_prop in H as [? ?] end;
    try (rewrite ?IHcred by assumption; repeat (apply andb_true_intro; split); first [reflexivity|assumption]; fail).
  - eapply iclosed_up; [|eapply ihead_iclosed; eauto]. lia.
  - (* case param *)
    replace (length (p1 ++ x' :: p2)) with (length (p1 ++ x :: p2)) by (rewrite !length_app; reflexivity).
    rewrite H1, H2, H3, !Bool.andb_true_r. rewrite forallb_app in *. cbn in *.
    apply andb_prop in H0 as [Ha Hb]. apply andb_prop in Hb as [Hx Hb]. rewrite Ha, Hb, IHcred by exact Hx. reflexivity.
  - (* case branch *)
    rewrite H0, H2, H3. cbn. rewrite forallb_app in *. cbn in *.
    apply andb_prop in H1 as [Ha Hb]. apply andb_prop in Hb as [Hx Hb]. apply andb_prop in Hx as [Hx1 Hx2].
    rewrite Ha, Hb, Hx1, IHcred by exact Hx2. reflexivity.
  - (* fix type *)
    rewrite forallb_app in *. cbn in *. rewrite !length_app in *. cbn in *.
    apply andb_prop in Hk as [Ha Hb]. apply andb_prop in Hb as [Hx Hb]. apply andb_prop in Hx as [Hx1 Hx2].
    rewrite Ha, Hb, Hx2, IHcred by exact Hx1. reflexivity.
  - (* fix body *)
    rewrite forallb_app in *. cbn in *. rewrite !length_app in *. cbn in *.
    apply andb_prop in Hk as [Ha Hb]. apply andb_prop in Hb as [Hx Hb]. apply andb_prop in Hx as [Hx1 Hx2].
    rewrite Ha, Hb, Hx1, IHcred by exact Hx2. reflexivity.
Qed.

(** ** The fixpoint's λ-nest is not regrouped by unfolding (§11 step 2(c)) *)

Lemma ifix_subst_not_lam : forall mfix, Forall not_lam (ifix_subst mfix).
Proof.
  intros mfix. unfold ifix_subst. induction (length mfix); cbn; constructor; [exact I|exact IHn].
Qed.

Theorem unfold_fix_nest : forall mfix i narg fn d,
  nth_error mfix i = Some d -> iunfold_fix mfix i = Some (narg, fn) ->
  let '(n, _, body) := lam_nest (fd_body d) in
  let '(n', _, body') := lam_nest fn in
  n = n' /\ body' = isubst (ifix_subst mfix) n body.
Proof.
  intros mfix i narg fn d Ed E. unfold iunfold_fix in E. rewrite Ed in E. injection E as _ <-.
  pose proof (lam_nest_isubst (fd_body d) (ifix_subst mfix) 0 (ifix_subst_not_lam mfix)) as H.
  destruct (lam_nest (fd_body d)) as [[n ds] body]. destruct (lam_nest (isubst _ 0 _)) as [[n' ds'] body'].
  rewrite Nat.add_0_r in H. exact H.
Qed.

(** ** M1's calculus library (R3, C24) *)

(** The linker half of the age ordering (E7/F4, C24): a δ-atom's body
    mentions only older atoms.  Guarded by [f_delta F]: [glob] is
    unconstrained off the δ set ([TransRed.glob_coh] speaks of δ atoms
    only).  Discharged at M2 by building the δ closure in dependency order
    (constants in Σ's order under [wf Σ], let-bound hypotheses outermost
    first under [closed_ctx Γ]).
    R4 (C28), for M2's table builder: [glob_below] speaks of *every* atom
    of a δ body, δ or not (sorts, inductives, opaque constants, [tVar]s
    without bodies), so the atoms are numbered: atoms without a body
    first, then transparent constants in Σ's declaration order, then
    let-bound hypotheses outermost first — one order for every flag set
    (it does not look at the flags), from [wf Σ] and [closed_ctx Γ]
    (C21). *)
Definition glob_below (F : flags) (glob : gidx -> il) : Prop :=
  forall g, f_delta F g = true -> Forall (fun g' => gidx_to_nat g' < gidx_to_nat g) (atoms_of (glob g)).

(* R5 (C33): [glob_scoped] deleted (unused since R4; [ILGlobals.link_ok]
   states the scoping of the δ code inline). *)

Section Cong.
Variables (rd : readings) (glob : gidx -> il) (F : flags).

Lemma ired_refl : forall t, ired rd glob F t t.
Proof. intros. apply rt_refl. Qed.

Lemma ired_step : forall t u, cred rd glob F t u -> ired rd glob F t u.
Proof. intros. apply rt_step. assumption. Qed.

Lemma ired_trans : forall t u v, ired rd glob F t u -> ired rd glob F u v -> ired rd glob F t v.
Proof. intros. eapply rt_trans; eauto. Qed.

(** A congruence of [cred] lifts to [ired]. *)
Lemma ired_cong : forall (C : il -> il), (forall t u, cred rd glob F t u -> cred rd glob F (C t) (C u)) ->
  forall t u, ired rd glob F t u -> ired rd glob F (C t) (C u).
Proof.
  intros C HC t u H. induction H.
  - apply rt_step. auto.
  - apply rt_refl.
  - eapply rt_trans; eauto.
Qed.

Lemma ired_app_l : forall f f' a, ired rd glob F f f' -> ired rd glob F (Iapp f a) (Iapp f' a).
Proof. intros f f' a. apply (ired_cong (fun x => Iapp x a)). intros; apply cr_app_l; auto. Qed.

Lemma ired_app_r : forall f a a', ired rd glob F a a' -> ired rd glob F (Iapp f a) (Iapp f a').
Proof. intros f a a'. apply (ired_cong (Iapp f)). intros; apply cr_app_r; auto. Qed.

Lemma ired_prod_l : forall na A A' B, ired rd glob F A A' -> ired rd glob F (Iprod na A B) (Iprod na A' B).
Proof. intros na A A' B. apply (ired_cong (fun x => Iprod na x B)). intros; apply cr_prod_l; auto. Qed.

Lemma ired_let_d : forall na d d' A b, ired rd glob F d d' -> ired rd glob F (Ilet na d A b) (Ilet na d' A b).
Proof. intros na d d' A b. apply (ired_cong (fun x => Ilet na x A b)). intros; apply cr_let_d; auto. Qed.

Lemma ired_case_scr : forall ci pars pr c c' brs, ired rd glob F c c' -> ired rd glob F (Icase ci pars pr c brs) (Icase ci pars pr c' brs).
Proof. intros ci pars pr c c' brs. apply (ired_cong (fun x => Icase ci pars pr x brs)). intros; apply cr_case_scr; auto. Qed.

Lemma ired_proj : forall p c c', ired rd glob F c c' -> ired rd glob F (Iproj p c) (Iproj p c').
Proof. intros p c c'. apply (ired_cong (Iproj p)). intros; apply cr_proj; auto. Qed.

(** The positions of an argument spine: the head and any argument. *)
Lemma cred_mkIApps_head : forall f f' args, cred rd glob F f f' -> cred rd glob F (mkIApps f args) (mkIApps f' args).
Proof.
  intros f f' args; revert f f'. induction args as [|a args IH]; intros f f' H; cbn; auto.
  apply IH. apply cr_app_l. exact H.
Qed.

Lemma cred_mkIApps_arg : forall f l1 a a' l2, cred rd glob F a a' ->
  cred rd glob F (mkIApps f (l1 ++ a :: l2)) (mkIApps f (l1 ++ a' :: l2)).
Proof.
  intros f l1 a a' l2 H. rewrite !mkIApps_app. cbn. apply cred_mkIApps_head. apply cr_app_r. exact H.
Qed.

Lemma ired_mkIApps_head : forall f f' args, ired rd glob F f f' -> ired rd glob F (mkIApps f args) (mkIApps f' args).
Proof. intros f f' args. apply (ired_cong (fun x => mkIApps x args)). intros; apply cred_mkIApps_head; auto. Qed.

Lemma ired_mkIApps_arg : forall f l1 a a' l2, ired rd glob F a a' ->
  ired rd glob F (mkIApps f (l1 ++ a :: l2)) (mkIApps f (l1 ++ a' :: l2)).
Proof. intros f l1 a a' l2. apply (ired_cong (fun x => mkIApps f (l1 ++ x :: l2))). intros; apply cred_mkIApps_arg; auto. Qed.

End Cong.

(** The non-block fragment: inside [cred]/[ired], a preorder and a
    congruence at every non-block position. *)
Section CongNb.
Variables (rd : readings) (glob : gidx -> il) (F : flags).

Lemma cred_nb_cred : forall t u, cred_nb rd glob F t u -> cred rd glob F t u.
Proof.
  induction 1;
    first [ apply cr_head; assumption | econstructor; eassumption ].
Qed.

Lemma ired_nb_ired : forall t u, ired_nb rd glob F t u -> ired rd glob F t u.
Proof.
  induction 1; [apply rt_step, cred_nb_cred; assumption|apply rt_refl|eapply rt_trans; eassumption].
Qed.

Lemma ired_nb_refl : forall t, ired_nb rd glob F t t.
Proof. intros. apply rt_refl. Qed.

Lemma ired_nb_step : forall t u, cred_nb rd glob F t u -> ired_nb rd glob F t u.
Proof. intros. apply rt_step. assumption. Qed.

Lemma ired_nb_head : forall t u, ihead rd glob F t u -> iclosed 0 t = true -> ired_nb rd glob F t u.
Proof. intros. apply ired_nb_step, crn_head; assumption. Qed.

Lemma ired_nb_trans : forall t u v, ired_nb rd glob F t u -> ired_nb rd glob F u v -> ired_nb rd glob F t v.
Proof. intros. eapply rt_trans; eauto. Qed.

Lemma ired_nb_cong : forall (C : il -> il), (forall t u, cred_nb rd glob F t u -> cred_nb rd glob F (C t) (C u)) ->
  forall t u, ired_nb rd glob F t u -> ired_nb rd glob F (C t) (C u).
Proof.
  intros C HC t u H. induction H.
  - apply rt_step. auto.
  - apply rt_refl.
  - eapply rt_trans; eauto.
Qed.

Lemma ired_nb_app_l : forall f f' a, ired_nb rd glob F f f' -> ired_nb rd glob F (Iapp f a) (Iapp f' a).
Proof. intros f f' a. apply (ired_nb_cong (fun x => Iapp x a)). intros; apply crn_app_l; auto. Qed.

Lemma ired_nb_app_r : forall f a a', ired_nb rd glob F a a' -> ired_nb rd glob F (Iapp f a) (Iapp f a').
Proof. intros f a a'. apply (ired_nb_cong (Iapp f)). intros; apply crn_app_r; auto. Qed.

Lemma ired_nb_prod_l : forall na A A' B, ired_nb rd glob F A A' -> ired_nb rd glob F (Iprod na A B) (Iprod na A' B).
Proof. intros na A A' B. apply (ired_nb_cong (fun x => Iprod na x B)). intros; apply crn_prod_l; auto. Qed.

Lemma ired_nb_let_d : forall na d d' A b, ired_nb rd glob F d d' -> ired_nb rd glob F (Ilet na d A b) (Ilet na d' A b).
Proof. intros na d d' A b. apply (ired_nb_cong (fun x => Ilet na x A b)). intros; apply crn_let_d; auto. Qed.

Lemma ired_nb_case_scr : forall ci pars pr c c' brs, ired_nb rd glob F c c' ->
  ired_nb rd glob F (Icase ci pars pr c brs) (Icase ci pars pr c' brs).
Proof. intros ci pars pr c c' brs. apply (ired_nb_cong (fun x => Icase ci pars pr x brs)). intros; apply crn_case_scr; auto. Qed.

Lemma ired_nb_proj : forall p c c', ired_nb rd glob F c c' -> ired_nb rd glob F (Iproj p c) (Iproj p c').
Proof. intros p c c'. apply (ired_nb_cong (Iproj p)). intros; apply crn_proj; auto. Qed.

Lemma cred_nb_mkIApps_head : forall f f' args, cred_nb rd glob F f f' -> cred_nb rd glob F (mkIApps f args) (mkIApps f' args).
Proof.
  intros f f' args; revert f f'. induction args as [|a args IH]; intros f f' H; cbn; auto.
  apply IH. apply crn_app_l. exact H.
Qed.

Lemma ired_nb_mkIApps_head : forall f f' args, ired_nb rd glob F f f' -> ired_nb rd glob F (mkIApps f args) (mkIApps f' args).
Proof. intros f f' args. apply (ired_nb_cong (fun x => mkIApps x args)). intros; apply cred_nb_mkIApps_head; auto. Qed.

End CongNb.
