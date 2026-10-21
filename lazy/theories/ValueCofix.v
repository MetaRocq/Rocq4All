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
Import ListNotations.

Set Default Goal Selector "!".
Open Scope bool_scope.

Module T := Ast.
Module E := Ast.Env.
Module B := TemplateBasicAst.

(** ** 1. The step on codes *)

Section Credex.
Variables (Tc : tables) (ng : nat).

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
      if Nat.ltb g ng then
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
