(* Distributed under the terms of the MIT license. *)
(** * ValueCofix.v — the cofixpoint-under-projection step of [whnf] (G12, v6.4)

    The kernel's `knr` fires an [FCoFix] under a [Zproj] frame
    (`cClosure.ml:1900-1910`); spec v6.4 puts that step into [whnf], so a
    weak head never has a cofixpoint under a projection at the bottom of
    its spine ([head_exposed]).  il2's machine keeps cofixpoints inert
    (WP-B1's encoding: the atom [ACofix meta i] applied to every
    component's type and λ-encoded body), so the instance's [whnf] does the
    step itself, between two forcings:
    - read the forced value back ([trbw], D3: the code of a reduct of the
      held term, [rep_of_ired_a]);
    - [credex]: find the projected cofixpoint at the bottom of the code's
      spine (the positions [whne_s] descends: the head of an application,
      the argument of a projection, the scrutinee of a RELEVANT case — an
      irrelevant one is frozen, G15 — and the relevant recursive argument
      of a fixpoint, FixRel) and replace it by its unfolding, the
      component's body under the substitution of the block's components
      (each the encoding atom of its index, all loaded by WP-M-d);
    - force the thunk of the new code.

    Departure from the kernel (packet): the step goes through the readback
    (O(size of the spine's code)) and re-evaluates the frames from their
    codes, where `knr` contracts in place; cofixpoint projections are rare
    on the measured corpus and the sharing of the frames' arguments is the
    thunks' (they are read back as codes and re-suspended).

    Contents.
    - [credex] on IL codes and [tcredex] on erased Template terms, both
      structural.
    - [tcredex_red1t]: a [tcredex] step is a [red1t] step ([rt_cofix_proj]
      under [rt_app_l]/[rt_app_r]/[rt_proj_c]/[rt_case_scr]).
    - [credex_ts]: [credex] commutes with the strict translation on the
      fragment, given the leaves' tables facts.
    The annotated side ([cofix_head] ⇒ [tcredex] fires) is in
    [ValueInstance]. *)

From Stdlib Require Import List Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Template Require Import Ast TemplateBasicAst AstUtils.
From IL2 Require Import IL ILRed.
From MetaRocq.SafeChecker Require TemplateSyntaxEquality.
From MetaRocq.Lazy Require Import LazyIndex LazyFront TemplateRed LazyAstLemmas LazyReflect.
From MetaRocq.Lazy Require LazyFrontTotal.
Import ListNotations.

Set Default Goal Selector "!".
Open Scope bool_scope.

Module T := Ast.
Module E := Ast.Env.
Module B := TemplateBasicAst.

(** ** 1. The step on codes *)

Section Credex.
Variables (Tc : tables) (ng : gidx).

Fixpoint strip_ilams (k : nat) (t : il) : option il :=
  match k with
  | 0 => Some t
  | S k => match t with Ilam _ _ b => strip_ilams k b | _ => None end
  end.

(** The encoding's components, first index first. *)
Definition ccomps (meta : list (aname * nat)) (enc : list il) : list il :=
  map (fun j => mkIApps (Iatom (tb_atom Tc (ACofix meta j))) enc) (seq 0 #|meta|).

(** The unfolding of an applied encoding atom: its [i]-th body (an
    [#|meta|]-λ encoding) under the block's components, last first (as
    [tred_recursive_subst]), applied to the arguments after the encoding. *)
Definition cofix_unfold (c : il) : option il :=
  let '(h, cargs) := spine c in
  match h with
  | Iatom g =>
      if gidx_ltb g ng then
        match tb_atom_of Tc g with
        | ACofix meta i =>
            let k := #|meta| in
            if Nat.leb (2 * k) #|cargs| then
              let enc := firstn (2 * k) cargs in
              match nth_error enc (S (2 * i)) with
              | Some hb =>
                  match strip_ilams k hb with
                  | Some b => Some (mkIApps (isubst (List.rev (ccomps meta enc)) 0 b) (skipn (2 * k) cargs))
                  | None => None
                  end
              | None => None
              end
            else None
        | _ => None
        end
      else None
  | _ => None
  end.

Definition frozen_ci (ci : cinfo) : bool := snd (tb_ind_of Tc (ci_ind_i ci)).

Fixpoint credex (x : il) : option il :=
  match x with
  | Iapp f a =>
      let '(h, fargs) := spine f in
      match h with
      | Ifix mfix i =>
          if fix_rel_ok mfix i then
            match nth_error mfix i with
            | Some d =>
                if Nat.eqb #|fargs| (fd_rarg d) then option_map (Iapp f) (credex a)
                else if Nat.ltb (fd_rarg d) #|fargs| then option_map (fun f' => Iapp f' a) (credex f)
                else None
            | None => None
            end
          else None
      | _ => option_map (fun f' => Iapp f' a) (credex f)
      end
  | Iproj p c =>
      match cofix_unfold c with
      | Some c' => Some (Iproj p c')
      | None => option_map (Iproj p) (credex c)
      end
  | Icase ci pars pr c brs =>
      if frozen_ci ci then None else option_map (fun c' => Icase ci pars pr c' brs) (credex c)
  | _ => None
  end.

End Credex.

(** ** 2. The step on erased terms *)

Section TCredex.
Variable Σ : E.global_declarations.

Definition tcofix_unf (c : T.term) : option T.term :=
  match c with
  | T.tCoFix mfix i => option_map snd (tred_unfold true mfix i)
  | T.tApp (T.tCoFix mfix i) args =>
      match args with
      | [] => None
      | _ => option_map (fun nf => T.mkApps (snd nf) args) (tred_unfold true mfix i)
      end
  | _ => None
  end.

Definition fix_rel_t (mfix : B.mfixpoint T.term) (i : nat) : bool :=
  match tred_fix_relevance mfix i with Some Relevant => true | _ => false end.

Fixpoint tcredex (t : T.term) : option T.term :=
  match t with
  | T.tProj p c =>
      match tcofix_unf c with
      | Some c' => Some (T.tProj p c')
      | None => option_map (T.tProj p) (tcredex c)
      end
  | T.tCase ci p c brs =>
      match case_view Σ ci p brs with
      | Some _ => option_map (fun c' => T.tCase ci p c' brs) (tcredex c)
      | None => None
      end
  | T.tApp f args =>
      match f with
      | T.tFix mfix i =>
          if fix_rel_t mfix i then
            match nth_error mfix i with
            | Some d =>
                option_map (T.tApp f)
                  ((fix go (l : list T.term) (k : nat) : option (list T.term) :=
                      match l with
                      | [] => None
                      | a :: l' =>
                          match k with
                          | 0 => option_map (fun a' => a' :: l') (tcredex a)
                          | S k => option_map (cons a) (go l' k)
                          end
                      end) args d.(B.rarg))
            | None => None
            end
          else None
      | _ => option_map (fun f' => T.mkApps f' args) (tcredex f)
      end
  | _ => None
  end.

(** The list walk of the fixpoint case, named. *)
Fixpoint tgo (l : list T.term) (k : nat) : option (list T.term) :=
  match l with
  | [] => None
  | a :: l' =>
      match k with
      | 0 => option_map (fun a' => a' :: l') (tcredex a)
      | S k => option_map (cons a) (tgo l' k)
      end
  end.

Lemma tcredex_app_fix mfix i args :
  tcredex (T.tApp (T.tFix mfix i) args) =
  if fix_rel_t mfix i then
    match nth_error mfix i with
    | Some d => option_map (T.tApp (T.tFix mfix i)) (tgo args d.(B.rarg))
    | None => None
    end
  else None.
Proof.
  cbn [tcredex]. destruct (fix_rel_t mfix i); [|reflexivity]. destruct (nth_error mfix i); [|reflexivity].
  reflexivity.
Qed.

Definition is_tfix (t : T.term) : bool := match t with T.tFix _ _ => true | _ => false end.

Lemma tcredex_app_nonfix f l : is_tfix f = false ->
  tcredex (T.tApp f l) = option_map (fun f' => T.mkApps f' l) (tcredex f).
Proof. intros H. destruct f; try reflexivity. discriminate. Qed.

Lemma tgo_split l k l' : tgo l k = Some l' ->
  ∑ l1 a a' l2, (l = l1 ++ a :: l2) * (l' = l1 ++ a' :: l2) * (#|l1| = k) * (tcredex a = Some a').
Proof.
  induction l as [|a l IH] in k, l' |- *; intros E; [discriminate|]. destruct k as [|k]; cbn in E.
  - destruct (tcredex a) as [a'|] eqn:Ea; [|discriminate]. injection E as <-. exists [], a, a', l. auto.
  - destruct (tgo l k) as [l''|] eqn:El; [|discriminate]. injection E as <-.
    destruct (IH _ _ El) as (l1 & b & b' & l2 & [[[-> ->] <-] Eb]). exists (a :: l1), b, b', l2. auto.
Qed.

Lemma tcofix_unf_inv c c' : tcofix_unf c = Some c' ->
  ∑ mfix idx args narg fn, (c = T.mkApps (T.tCoFix mfix idx) args) * (tred_unfold true mfix idx = Some (narg, fn)) *
    (c' = T.mkApps fn args).
Proof.
  unfold tcofix_unf. destruct c; try discriminate.
  - destruct c; try discriminate. destruct args as [|a l]; [discriminate|].
    destruct (tred_unfold true mfix idx) as [[narg fn]|] eqn:Ef; [|discriminate]. intros [= <-].
    exists mfix, idx, (a :: l), narg, fn. auto.
  - destruct (tred_unfold true mfix idx) as [[narg fn]|] eqn:Ef; [|discriminate]. intros [= <-].
    exists mfix, idx, [], narg, fn. auto.
Qed.

(** A [tcredex] step is a [red1t] step. *)
Theorem tcredex_red1t Γ : forall t t', tcredex t = Some t' -> red1t Σ Γ t t'.
Proof.
  induction t using TemplateSyntaxEquality.term_forall_list_rect; intros t' E; cbn [tcredex] in E; try discriminate.
  - (* app *) rename X into Hargs.
    change (tcredex (T.tApp t l) = Some t') in E.
    destruct (is_tfix t) eqn:Etf.
    2:{ rewrite tcredex_app_nonfix in E by exact Etf.
        destruct (tcredex t) as [f'|] eqn:Ef; [|discriminate]. injection E as <-. apply rt_app_l. exact (IHt _ eq_refl). }
    destruct t; try discriminate. rewrite tcredex_app_fix in E.
    destruct (fix_rel_t mfix idx) eqn:Er; [|discriminate]. destruct (nth_error mfix idx) as [d|]; [|discriminate].
    destruct (tgo l (B.rarg d)) as [l'|] eqn:Eg; [|discriminate]. injection E as <-.
    destruct (tgo_split _ _ _ Eg) as (l1 & a & a' & l2 & [[[-> ->] _] Ea]).
    apply rt_app_r. apply All_app in Hargs as [_ Hargs]. inversion Hargs as [|? ? Ha _]; subst. exact (Ha _ Ea).
  - (* case *) destruct (case_view Σ ci p0 l) as [cv|]; [|discriminate].
    destruct (tcredex t) as [c'|] eqn:Ec; [|discriminate]. injection E as <-. apply rt_case_scr. exact (IHt _ eq_refl).
  - (* proj *) destruct (tcofix_unf t) as [c'|] eqn:Eu.
    + injection E as <-. destruct (tcofix_unf_inv _ _ Eu) as (mfix & idx & args & narg & fn & [[-> Ef] ->]).
      exact (rt_cofix_proj Σ Γ s mfix idx args narg fn Ef).
    + destruct (tcredex t) as [c'|] eqn:Ec; [|discriminate]. injection E as <-. apply rt_proj_c. exact (IHt _ eq_refl).
Qed.

End TCredex.

(** ** 3. [credex] along a spine *)

Section Spines.
Variables (Tc : tables) (ng : gidx).
Local Abbreviation credex := (credex Tc ng).

Fixpoint igo (l : list il) (k : nat) : option (list il) :=
  match l with
  | [] => None
  | a :: l' =>
      match k with
      | 0 => option_map (fun a' => a' :: l') (credex a)
      | S k => option_map (cons a) (igo l' k)
      end
  end.

Lemma igo_snoc l a k : igo (l ++ [a]) k =
  if Nat.eqb #|l| k then option_map (fun a' => l ++ [a']) (credex a)
  else if Nat.ltb k #|l| then option_map (fun l' => l' ++ [a]) (igo l k) else None.
Proof.
  induction l as [|b l IH] in k |- *.
  - destruct k; cbn; reflexivity.
  - destruct k as [|k].
    + cbn [app igo length Nat.eqb]. replace (Nat.ltb 0 (S #|l|)) with true by (symmetry; apply Nat.ltb_lt; lia).
      destruct (credex b); reflexivity.
    + cbn [app igo length]. rewrite IH.
      replace (Nat.eqb (S #|l|) (S k)) with (Nat.eqb #|l| k) by reflexivity.
      replace (Nat.ltb (S k) (S #|l|)) with (Nat.ltb k #|l|) by reflexivity.
      destruct (Nat.eqb #|l| k); [destruct (credex a); reflexivity|].
      destruct (Nat.ltb k #|l|); [|reflexivity]. destruct (igo l k); reflexivity.
Qed.

Lemma credex_mkIApps_fix mfix i : forall l,
  credex (mkIApps (Ifix mfix i) l) =
  if fix_rel_ok mfix i then
    match nth_error mfix i with
    | Some d => option_map (mkIApps (Ifix mfix i)) (igo l (fd_rarg d))
    | None => None
    end
  else None.
Proof.
  intros l. induction l as [|a l IH] using rev_ind.
  - cbn. destruct (fix_rel_ok mfix i); [|reflexivity]. destruct (nth_error mfix i); reflexivity.
  - rewrite mkIApps_snoc. cbn [ValueCofix.credex]. rewrite spine_mkIApps_head by (intros ? ? ?; discriminate).
    destruct (fix_rel_ok mfix i) eqn:Er; [|reflexivity]. destruct (nth_error mfix i) as [d|] eqn:Ed; [|reflexivity].
    rewrite igo_snoc.
    destruct (Nat.eqb_spec #|l| (fd_rarg d)) as [E|E].
    + destruct (credex a); cbn; [rewrite mkIApps_snoc|]; reflexivity.
    + destruct (Nat.ltb (fd_rarg d) #|l|); [|reflexivity]. rewrite IH.
      destruct (igo l (fd_rarg d)); cbn; [rewrite mkIApps_snoc|]; reflexivity.
Qed.

Lemma credex_mkIApps_other h : nonapp h -> (forall m i, h <> Ifix m i) -> forall l,
  credex (mkIApps h l) = option_map (fun h' => mkIApps h' l) (credex h).
Proof.
  intros Hn Hf l. induction l as [|a l IH] using rev_ind.
  - cbn. destruct (credex h); reflexivity.
  - rewrite mkIApps_snoc. cbn [ValueCofix.credex]. rewrite spine_mkIApps_head by exact Hn.
    assert (E : (match h with
               | Ifix mfix i =>
                   if fix_rel_ok mfix i then
                     match nth_error mfix i with
                     | Some d =>
                         if Nat.eqb #|l| (fd_rarg d) then option_map (Iapp (mkIApps h l)) (credex a)
                         else if Nat.ltb (fd_rarg d) #|l| then option_map (fun f' => Iapp f' a) (credex (mkIApps h l))
                         else None
                     | None => None
                     end
                   else None
               | _ => option_map (fun f' => Iapp f' a) (credex (mkIApps h l))
               end) = option_map (fun f' => Iapp f' a) (credex (mkIApps h l))).
    { destruct h; try reflexivity. exfalso. eapply Hf. reflexivity. }
    rewrite E, IH. destruct (credex h); cbn; [rewrite mkIApps_snoc|]; reflexivity.
Qed.

End Spines.

(** ** 4. [credex] commutes with the strict translation

    On the fragment ([rfrag], [fixok_at], leaves in [L]), given what the
    instance's tables give for the leaves: an encoding atom is loaded
    ([ng]) and read back as itself by the base tables [Tc], which agree
    with the translation's [tb] on it; no other loaded atom reads back as
    an encoding; a case's frozen flag is read back. *)

Section Commute.
Variables (Σ : E.global_declarations) (tb Tc : tables) (ng : gidx) (lvl : nat) (L : leaf -> Prop).
Local Abbreviation ts := (trans_at Σ tb lvl strict_policy).
Local Abbreviation lv := (leaves_at lvl Σ).

Hypothesis HB : forall l, L l -> l <> Lbad.
Hypothesis HA1 : forall m i, L (Latom (ACofix m i)) ->
  gidx_to_nat (tb_atom tb (ACofix m i)) < gidx_to_nat ng /\ tb_atom_of Tc (tb_atom tb (ACofix m i)) = ACofix m i /\
  tb_atom Tc (ACofix m i) = tb_atom tb (ACofix m i).
Hypothesis HA2 : forall a, L (Latom a) -> (forall m i, a <> ACofix m i) -> gidx_to_nat (tb_atom tb a) < gidx_to_nat ng ->
  forall m i, tb_atom_of Tc (tb_atom tb a) <> ACofix m i.
Hypothesis HI : forall i fr, L (Lind i fr) -> snd (tb_ind_of Tc (tb_ind tb i fr)) = fr.

Definition cenc d (mfix : B.mfixpoint T.term) : list il :=
  concat (map (fun df => [ts d df.(B.dtype);
                          hole_lams #|mfix| df.(B.dname) (Iatom (tb_atom tb AHole)) (ts (#|mfix| + d) df.(B.dbody))]) mfix).

Lemma ts_cofix d mfix i : ts d (T.tCoFix mfix i) = mkIApps (Iatom (tb_atom tb (ACofix (cofix_meta mfix) i))) (cenc d mfix).
Proof. rewrite tr_cofix. reflexivity. Qed.

Lemma cenc_gen d (mfix l : B.mfixpoint T.term) :
  #|concat (map (fun df => [ts d df.(B.dtype);
     hole_lams #|mfix| df.(B.dname) (Iatom (tb_atom tb AHole)) (ts (#|mfix| + d) df.(B.dbody))]) l)| = (2 * #|l|)%nat /\
  forall i, nth_error (concat (map (fun df => [ts d df.(B.dtype);
     hole_lams #|mfix| df.(B.dname) (Iatom (tb_atom tb AHole)) (ts (#|mfix| + d) df.(B.dbody))]) l)) (S (2 * i)%nat) =
  option_map (fun df => hole_lams #|mfix| df.(B.dname) (Iatom (tb_atom tb AHole)) (ts (#|mfix| + d) df.(B.dbody))) (nth_error l i).
Proof.
  induction l as [|df l [IH1 IH2]]; [split; [reflexivity|intros [|i]; reflexivity]|].
  split; [cbn [map concat app length]; rewrite IH1; lia|].
  intros [|i]; [reflexivity|].
  replace (S (2 * S i)) with (S (S (S (2 * i)))) by lia. cbn [map concat app nth_error]. exact (IH2 i).
Qed.

Lemma strip_hole_lams k na h b : strip_ilams k (hole_lams k na h b) = Some b.
Proof. induction k; cbn; auto. Qed.

Definition cwalk (mfix : B.mfixpoint T.term) (n : nat) : list T.term :=
  (fix walk (n : nat) : list T.term := match n with 0 => [] | S k => T.tCoFix mfix k :: walk k end) n.

Lemma cwalk_seq mfix n : cwalk mfix n = List.rev (map (T.tCoFix mfix) (seq 0 n)).
Proof.
  induction n as [|n IH]; [reflexivity|]. cbn [cwalk]. change (T.tCoFix mfix n :: cwalk mfix n = List.rev (map (T.tCoFix mfix) (seq 0 (S n)))).
  rewrite seq_S, map_app, rev_app_distr. cbn. f_equal. exact IH.
Qed.

Lemma cofix_leaves mfix i j : Forall L (lv 0 (T.tCoFix mfix i)) -> j < #|mfix| -> Forall L (lv 0 (T.tCoFix mfix j)).
Proof.
  rewrite !lv_cofix. intros H Hj. inversion H as [|? ? _ H1]; subst. inversion H1 as [|? ? Hh H2]; subst.
  constructor; [|constructor; [exact Hh|exact H2]].
  apply Forall_app in H2 as [H3 _]. rewrite Forall_forall in H3. apply H3.
  apply in_map_iff. exists j. split; [reflexivity|]. apply in_seq. lia.
Qed.

Lemma ts_closed t : Forall L (lv 0 t) -> LazyFrontTotal.fixok_at lvl Σ t = true -> iclosed 0 (ts 0 t) = true.
Proof.
  intros HL Hf. refine (proj1 (LazyFrontTotal.code_ok Σ tb (fun _ => True) lvl strict_policy t 0 _ Hf)).
  apply Forall_forall. intros l Hl. pose proof (proj1 (Forall_forall _ _) HL l Hl) as Hl'.
  destruct l; cbn; auto. exact (HB _ Hl' eq_refl).
Qed.

Definition is_tApp_cofix (c : T.term) : bool :=
  match c with T.tCoFix _ _ => true | T.tApp (T.tCoFix _ _) _ => true | _ => false end.

Lemma fixok_cofix_idx mfix i j : LazyFrontTotal.fixok_at lvl Σ (T.tCoFix mfix i) = LazyFrontTotal.fixok_at lvl Σ (T.tCoFix mfix j).
Proof. destruct lvl; reflexivity. Qed.

(** The unfolding of an applied encoding. *)
Lemma cofix_unfold_core mfix i l :
  Forall L (lv 0 (T.tCoFix mfix i)) -> LazyFrontTotal.fixok_at lvl Σ (T.tCoFix mfix i) = true ->
  cofix_unfold Tc ng (mkIApps (ts 0 (T.tCoFix mfix i)) l) =
  option_map (fun nf => mkIApps (ts 0 (snd nf)) l) (tred_unfold true mfix i).
Proof.
  intros HL Hf. rewrite ts_cofix, <- mkIApps_app. unfold cofix_unfold.
  rewrite spine_mkIApps_head by (intros ? ? ?; discriminate).
  rewrite lv_cofix in HL. pose proof HL as HL'. inversion HL' as [|? ? Ha _]; subst.
  destruct (HA1 _ _ Ha) as (Hg & Hof & Hc).
  rewrite gidx_ltb_spec. destruct (Nat.ltb_spec (gidx_to_nat (tb_atom tb (ACofix (cofix_meta mfix) i))) (gidx_to_nat ng)) as [_|]; [|lia]. rewrite Hof.
  destruct (cenc_gen 0 mfix mfix) as [Elen Enth]. fold (cenc 0 mfix) in Elen, Enth.
  assert (Ek : #|cofix_meta mfix| = #|mfix|) by (unfold cofix_meta; apply length_map).
  rewrite Ek. rewrite length_app, Elen.
  destruct (Nat.leb_spec (2 * #|mfix|) (2 * #|mfix| + #|l|)) as [_|]; [|lia].
  rewrite <- Elen, firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all, skipn_app, skipn_all, Nat.sub_diag, skipn_O.
  rewrite Enth. unfold tred_unfold.
  destruct (nth_error mfix i) as [df|] eqn:Edf; cbn [option_map]; [|reflexivity].
  rewrite strip_hole_lams. cbn [snd]. f_equal. f_equal.
  (* the substitution *)
  assert (Hcl : forallb (fun a => iclosed 0 (ts 0 a)) (tred_recursive_subst true mfix) = true).
  { apply forallb_forall. intros a Hain.
    change (tred_recursive_subst true mfix) with (cwalk mfix #|mfix|) in Hain. rewrite cwalk_seq in Hain.
    apply in_rev in Hain. apply in_map_iff in Hain as (j & <- & Hj). apply in_seq in Hj.
    apply ts_closed; [|rewrite (fixok_cofix_idx mfix j i); exact Hf]. apply (cofix_leaves mfix i j); [rewrite lv_cofix; exact HL|lia]. }
  pose proof (tr_subst Σ tb lvl (B.dbody df) (tred_recursive_subst true mfix) 0 0 Hcl) as Es.
  cbn [Nat.add] in Es. rewrite Es. f_equal.
  - change (tred_recursive_subst true mfix) with (cwalk mfix #|mfix|). rewrite cwalk_seq, map_rev, map_map.
    unfold ccomps. rewrite Ek. f_equal. apply map_ext_in. intros j Hj. apply in_seq in Hj.
    rewrite ts_cofix. f_equal. f_equal.
    pose proof (cofix_leaves mfix i j ltac:(rewrite lv_cofix; exact HL) ltac:(lia)) as Hj'.
    rewrite lv_cofix in Hj'. inversion Hj' as [|? ? Hj'' _]. exact (proj2 (proj2 (HA1 _ _ Hj''))).
  - f_equal. change (tred_recursive_subst true mfix) with (cwalk mfix #|mfix|).
    rewrite cwalk_seq, List.length_rev, length_map, length_seq. reflexivity.
Qed.

Local Abbreviation fo := (LazyFrontTotal.fixok_at lvl Σ).

Lemma fo_app f args : fo (T.tApp f args) = fo f && forallb fo args.
Proof. destruct lvl; reflexivity. Qed.
Lemma fo_proj p c : fo (T.tProj p c) = fo c.
Proof. destruct lvl; reflexivity. Qed.
Lemma fo_case ci p c brs : fo (T.tCase ci p c brs) = true -> fo c = true.
Proof.
  destruct lvl; cbn; intros H; repeat (apply andb_prop in H as [H ?]); assumption.
Qed.

(** A head that is no encoding never unfolds. *)
Lemma cofix_unfold_nonco h l : nonapp h ->
  (forall g, h = Iatom g -> gidx_to_nat g < gidx_to_nat ng -> forall m i, tb_atom_of Tc g <> ACofix m i) ->
  cofix_unfold Tc ng (mkIApps h l) = None.
Proof.
  intros Hn Hh. unfold cofix_unfold. rewrite spine_mkIApps_head by exact Hn.
  destruct h as [|g| | | | | | | | | |]; try reflexivity. rewrite gidx_ltb_spec.
  destruct (Nat.ltb_spec (gidx_to_nat g) (gidx_to_nat ng)) as [Hl|]; [|reflexivity].
  destruct (tb_atom_of Tc g) eqn:E; try reflexivity. exfalso. exact (Hh g eq_refl Hl _ _ E).
Qed.

Lemma head_noncofix f : rfrag Σ f = true -> isApp f = false -> (forall m i, f <> T.tCoFix m i) ->
  Forall L (lv 0 f) -> forall g, ts 0 f = Iatom g -> gidx_to_nat g < gidx_to_nat ng -> forall m i, tb_atom_of Tc g <> ACofix m i.
Proof.
  intros Hf Ha Hc HL g E Hg. destruct f; cbn in Ha; try discriminate; autorewrite with tr lv in E, HL; try discriminate;
    try (cbn in Hf; discriminate).
  all: try (exfalso; eapply Hc; reflexivity).
  all: try (injection E as <-; inversion HL as [|? ? Hl _]; subst; apply HA2; [exact Hl|intros ? ? ?; discriminate|exact Hg]).
  all: cbn in E, HL; injection E as <-; inversion HL as [|? ? Hl _]; subst; apply HA2; [exact Hl|intros ? ? ?; discriminate|exact Hg].
Qed.

Lemma ts_nonfix f : (forall m i, f <> T.tFix m i) -> rfrag Σ f = true -> isApp f = false -> forall m i, ts 0 f <> Ifix m i.
Proof.
  intros Hf Hr Ha m i E. destruct f; cbn in Ha; try discriminate; autorewrite with tr in E; try discriminate; try (cbn in Hr; discriminate).
  all: try (exfalso; eapply Hf; reflexivity).
  all: try (destruct (Nat.ltb _ _); discriminate).
  all: apply (f_equal (fun x => fst (spine x))) in E; rewrite fst_spine_mkIApps in E; discriminate.
Qed.

Lemma cofix_unfold_ts c : rfrag Σ c = true -> fo c = true -> Forall L (lv 0 c) ->
  cofix_unfold Tc ng (ts 0 c) = option_map (ts 0) (tcofix_unf c).
Proof.
  intros Hr Hf HL.
  destruct (is_tApp_cofix c) eqn:Ec.
  - (* an applied (or bare) encoding *)
    unfold is_tApp_cofix in Ec. destruct c; try discriminate.
    + destruct c; try discriminate. cbn in Hr. bsplit.
      destruct args as [|a l]; [cbn in H; discriminate|].
      rewrite tr_app_strict. rewrite lv_app in HL. apply Forall_app in HL as [HL _]. rewrite fo_app in Hf. bsplit.
      rewrite (cofix_unfold_core mfix idx (map (ts 0) (a :: l)) HL H2). cbn [tcofix_unf].
      destruct (tred_unfold true mfix idx) as [[narg fn]|]; cbn [option_map snd]; [rewrite tr_mkApps; reflexivity|reflexivity].
    + pose proof (cofix_unfold_core mfix idx [] HL Hf) as E. cbn [mkIApps] in E. rewrite E. cbn [tcofix_unf].
      destruct (tred_unfold true mfix idx) as [[narg fn]|]; reflexivity.
  - assert (Et : tcofix_unf c = None).
    { unfold is_tApp_cofix in Ec. destruct c; try reflexivity; try discriminate. destruct c; try reflexivity. discriminate. }
    rewrite Et. cbn [option_map].
    destruct c; try (cbn in Hr; discriminate).
    all: try (refine (cofix_unfold_nonco _ [] _ _);
              [autorewrite with tr; try (destruct (Nat.ltb _ _)); intros ? ? ?; discriminate|];
              apply (head_noncofix _ Hr eq_refl); [intros ? ? ?; discriminate|exact HL]).
    + (* app *) cbn in Hr. bsplit. rewrite tr_app_strict. rewrite lv_app in HL. apply Forall_app in HL as [HL _].
      assert (Hnc : forall m i, c <> T.tCoFix m i) by (intros m i ->; cbn in Ec; discriminate).
      assert (Hrc : rfrag Σ c = true) by assumption. assert (Hac : isApp c = false) by assumption.
      pose proof (ts_nonapp_head Σ tb lvl 0 c Hrc Hac) as Hn.
      assert (Hn' : nonapp (ts 0 c)) by (destruct c; try exact Hn; exfalso; eapply Hnc; reflexivity).
      apply (cofix_unfold_nonco _ _ Hn'). exact (head_noncofix _ Hrc Hac Hnc HL).
Qed.

Lemma fix_rel_eq mfix i : forallb (fun df => rfrag Σ df.(B.dtype)) mfix = true ->
  fix_rel_ok (fixmap Σ tb lvl 0 mfix) i = fix_rel_t mfix i.
Proof.
  intros Hf. unfold fix_rel_ok, fixmap, fix_rel_t, tred_fix_relevance. rewrite nth_error_map.
  destruct (nth_error mfix i) as [df|] eqn:E; cbn; [|reflexivity].
  unfold fd_rel_ok; cbn. apply nth_error_In in E. apply forallb_forall with (x := df) in Hf; [|exact E].
  rewrite itele_binder_ts by exact Hf. destruct (tred_telescope_binder _ _) as [na|]; cbn; [|reflexivity].
  unfold rel_ok_binder. destruct (binder_relevance na); reflexivity.
Qed.

Definition CP (t : T.term) : Prop :=
  rfrag Σ t = true -> fo t = true -> Forall L (lv 0 t) ->
  credex Tc ng (ts 0 t) = option_map (ts 0) (tcredex Σ t).

Lemma igo_ts : forall args, Forall CP args -> forallb (rfrag Σ) args = true -> forallb fo args = true ->
  Forall L (concat (map (lv 0) args)) ->
  forall k, igo Tc ng (map (ts 0) args) k = option_map (map (ts 0)) (tgo Σ args k).
Proof.
  induction args as [|a args IH]; intros HC Hr Hf HL k; [destruct k; reflexivity|].
  inversion HC as [|? ? Ha HCs]; subst.
  cbn [forallb] in Hr, Hf. apply andb_prop in Hr as [Hra Hrs]. apply andb_prop in Hf as [Hfa Hfs].
  cbn [map concat] in HL. apply Forall_app in HL as [HLa HLs].
  destruct k as [|k]; cbn [igo tgo map].
  - rewrite (Ha Hra Hfa HLa). destruct (tcredex Σ a); reflexivity.
  - rewrite (IH HCs Hrs Hfs HLs k). destruct (tgo Σ args k); reflexivity.
Qed.

(** **The commutation.** *)
Theorem credex_ts : forall t, CP t.
Proof.
  induction t using ast_ind; intros Hr Hf HL; cbn in Hr; bsplit; try discriminate.
  all: try (autorewrite with tr; cbn; reflexivity).
  - (* app *) rename t into f.
    match goal with IH1 : CP f |- _ => rename IH1 into IHf end.
    match goal with IH2 : Forall _ args |- _ => rename IH2 into IHargs end.
    assert (Hrf : rfrag Σ f = true) by assumption. assert (Hrargs : forallb (rfrag Σ) args = true) by assumption.
    unfold napp_node in *. bsplit.
    rewrite fo_app in Hf. bsplit. rewrite lv_app in HL. apply Forall_app in HL as [HLf HLa].
    rewrite tr_app_strict.
    destruct (is_tfix f) eqn:Efx.
    + destruct f; try discriminate. rewrite tr_fix. change (Ifix _ idx) with (Ifix (fixmap Σ tb lvl 0 mfix) idx).
      rewrite credex_mkIApps_fix, tcredex_app_fix.
      cbn in Hrf. bsplit. rewrite fix_rel_eq.
      2:{ apply forallb_forall. intros df Hdf. eapply forallb_forall in Hrf; [|exact Hdf]. bsplit. assumption. }
      destruct (fix_rel_t mfix idx); [|reflexivity].
      unfold fixmap at 1. rewrite nth_error_map. destruct (nth_error mfix idx) as [df|]; cbn [option_map]; [|reflexivity].
      cbn [fd_rarg]. rewrite (igo_ts args IHargs Hrargs ltac:(assumption) HLa).
      destruct (tgo Σ args (B.rarg df)); cbn [option_map]; [|reflexivity].
      rewrite tr_app_strict, tr_fix. reflexivity.
    + rewrite tcredex_app_nonfix by exact Efx.
      destruct (is_tApp_cofix f) eqn:Eco.
      * destruct f; try discriminate. rewrite ts_cofix, <- mkIApps_app.
        rewrite (credex_mkIApps_other Tc ng (Iatom _)) by (intros ? ? ?; discriminate). reflexivity.
      * assert (Hnc : forall m i, f <> T.tCoFix m i) by (intros m i ->; discriminate).
        assert (Hnf : forall m i, f <> T.tFix m i) by (intros m i ->; discriminate).
        assert (Hac : isApp f = false) by assumption.
        pose proof (ts_nonapp_head Σ tb lvl 0 f Hrf Hac) as Hn.
        assert (Hn' : nonapp (ts 0 f)) by (destruct f; try exact Hn; exfalso; eapply Hnc; reflexivity).
        rewrite (credex_mkIApps_other Tc ng (ts 0 f) Hn' (ts_nonfix f Hnf Hrf Hac)).
        rewrite (IHf Hrf ltac:(assumption) HLf). destruct (tcredex Σ f); cbn; [|reflexivity].
        rewrite tr_mkApps. reflexivity.
  - (* case *) rename t into c. pose proof (fo_case _ _ _ _ Hf) as Hfc.
    rewrite lv_case in HL. inversion HL as [|? ? HLi HL1]; subst. inversion HL1 as [|? ? _ HL2]; subst.
    apply Forall_app in HL2 as [_ HL3]. apply Forall_app in HL3 as [_ HL4]. apply Forall_app in HL4 as [_ HL5].
    apply Forall_app in HL5 as [HLc _].
    rewrite tr_case. cbn [ValueCofix.credex]. unfold frozen_ci, cinfo_of. cbn [ci_ind_i]. rewrite (HI _ _ HLi).
    cbn [tcredex]. destruct (case_view Σ ci p brs) as [cv|] eqn:Ecv; cbn [is_frozen]; [|reflexivity].
    match goal with IH : CP c |- _ => rewrite (IH ltac:(assumption) Hfc HLc) end.
    destruct (tcredex Σ c) as [c'|]; cbn [option_map]; [|reflexivity]. rewrite tr_case, Ecv. reflexivity.
  - (* proj *) rename t into c. rewrite fo_proj in Hf. rewrite lv_proj in HL. inversion HL as [|? ? _ HL1]; subst.
    inversion HL1 as [|? ? _ HL2]; subst.
    rewrite tr_proj. cbn [ValueCofix.credex tcredex]. rewrite (cofix_unfold_ts c ltac:(assumption) Hf HL2).
    destruct (tcofix_unf c) as [c'|]; cbn [option_map]; [rewrite tr_proj; reflexivity|].
    match goal with IH : CP c |- _ => rewrite (IH ltac:(assumption) Hf HL2) end. destruct (tcredex Σ c); cbn; [rewrite tr_proj|]; reflexivity.
  - (* cofix *) rewrite ts_cofix. rewrite (credex_mkIApps_other Tc ng (Iatom _)) by (intros ? ? ?; discriminate). reflexivity.
Qed.

End Commute.

(** ** 5. The leaves of a [tcredex] step *)

Section Leaves.
Variables (Σ : E.global_declarations) (lvl : nat) (L : leaf -> Prop).
Local Abbreviation lv := (leaves_at lvl Σ).

Lemma cofix_leaves_L mfix i j : Forall L (lv 0 (T.tCoFix mfix i)) -> j < #|mfix| -> Forall L (lv 0 (T.tCoFix mfix j)).
Proof.
  rewrite !lv_cofix. intros H Hj. inversion H as [|? ? _ H1]; subst. inversion H1 as [|? ? Hh H2]; subst.
  constructor; [|constructor; [exact Hh|exact H2]].
  apply Forall_app in H2 as [H3 _]. rewrite Forall_forall in H3. apply H3.
  apply in_map_iff. exists j. split; [reflexivity|]. apply in_seq. lia.
Qed.

Lemma unfold_leaves mfix i narg fn : Forall L (lv 0 (T.tCoFix mfix i)) -> tred_unfold true mfix i = Some (narg, fn) ->
  Forall L (lv 0 fn).
Proof.
  intros HL E. unfold tred_unfold in E. destruct (nth_error mfix i) as [df|] eqn:Edf; [|discriminate].
  injection E as _ <-.
  assert (Hs : Forall (fun a => Forall L (lv 0 a)) (tred_recursive_subst true mfix)).
  { apply Forall_forall. intros a Ha. change (tred_recursive_subst true mfix) with (cwalk mfix #|mfix|) in Ha.
    rewrite cwalk_seq in Ha. apply in_rev in Ha. apply in_map_iff in Ha as (j & <- & Hj). apply in_seq in Hj.
    apply (cofix_leaves_L mfix i j HL). lia. }
  assert (Hb : Forall L (lv (0 + #|tred_recursive_subst true mfix| + 0) (B.dbody df))).
  { change (tred_recursive_subst true mfix) with (cwalk mfix #|mfix|). rewrite cwalk_seq, List.length_rev, length_map, length_seq.
    rewrite lv_cofix in HL. inversion HL as [|? ? _ H1]; subst. inversion H1 as [|? ? _ H2]; subst.
    apply Forall_app in H2 as [_ H3]. apply Forall_concat_map_inv in H3. apply nth_error_In in Edf.
    rewrite Forall_forall in H3. specialize (H3 df Edf). apply Forall_app in H3 as [_ H4].
    replace (0 + #|mfix| + 0) with (#|mfix| + 0) by lia. exact H4. }
  exact (lv_subst lvl Σ L (B.dbody df) _ 0 0 Hs Hb).
Qed.

Theorem tcredex_leaves : forall t t', Forall L (lv 0 t) -> tcredex Σ t = Some t' -> Forall L (lv 0 t').
Proof.
  induction t using ast_ind; intros t' HL E; cbn [tcredex] in E; try discriminate.
  - (* app *) rename t into f. change (tcredex Σ (T.tApp f args) = Some t') in E.
    rewrite lv_app in HL. apply Forall_app in HL as [HLf HLa].
    destruct (is_tfix f) eqn:Efx.
    + destruct f; try discriminate. rewrite tcredex_app_fix in E.
      destruct (fix_rel_t mfix idx); [|discriminate]. destruct (nth_error mfix idx) as [d|]; [|discriminate].
      destruct (tgo Σ args (B.rarg d)) as [l'|] eqn:Eg; [|discriminate]. injection E as <-.
      destruct (tgo_split Σ _ _ _ Eg) as (l1 & a & a' & l2 & [[[-> ->] _] Ea]).
      rewrite lv_app. apply List.Forall_app; split; [exact HLf|].
      apply Forall_concat_map_inv in HLa. apply Forall_app in HLa as [HL1 HL2]. inversion HL2 as [|? ? HLa' HL3]; subst.
      apply Forall_concat_map_intro. apply List.Forall_app; split; [exact HL1|]. constructor; [|exact HL3].
      apply Forall_app in H as [_ H]. inversion H as [|? ? IHa _]; subst. exact (IHa _ HLa' Ea).
    + rewrite tcredex_app_nonfix in E by exact Efx.
      destruct (tcredex Σ f) as [f'|] eqn:Ef; [|discriminate]. injection E as <-.
      rewrite lv_mkApps. apply List.Forall_app; split; [exact (IHt _ HLf eq_refl)|exact HLa].
  - (* case *) destruct (case_view Σ ci p brs); [|discriminate].
    destruct (tcredex Σ t) as [c'|] eqn:Ec; [|discriminate]. injection E as <-.
    rewrite lv_case in HL |- *. inversion HL as [|? ? K1 HL1]; subst. inversion HL1 as [|? ? K2 HL2]; subst.
    constructor; [exact K1|]. constructor; [exact K2|].
    apply Forall_app in HL2 as [P1 HL3]. apply Forall_app in HL3 as [P2 HL4]. apply Forall_app in HL4 as [P3 HL5].
    apply Forall_app in HL5 as [P4 P5].
    apply Forall_app in P5 as [P6 P7].
    assert (P4' : Forall L (lv 0 c')) by eauto.
    repeat (apply List.Forall_app; split); first [exact P1|exact P2|exact P3|exact P4'|exact P6|exact P7].
  - (* proj *) rewrite lv_proj in HL. inversion HL as [|? ? K1 HL1]; subst. inversion HL1 as [|? ? K2 HL2]; subst.
    destruct (tcofix_unf t) as [c'|] eqn:Eu.
    + injection E as <-. rewrite lv_proj. constructor; [exact K1|]. constructor; [exact K2|].
      destruct (tcofix_unf_inv _ _ Eu) as (mfix & idx & args & narg & fn & [[-> Ef] ->]).
      rewrite lv_mkApps in HL2 |- *. apply Forall_app in HL2 as [HLc HLa]. apply List.Forall_app; split; [|exact HLa].
      exact (unfold_leaves mfix idx narg fn HLc Ef).
    + destruct (tcredex Σ t) as [c'|] eqn:Ec; [|discriminate]. injection E as <-.
      rewrite lv_proj. constructor; [exact K1|]. constructor; [exact K2|]. eauto.
Qed.

End Leaves.
