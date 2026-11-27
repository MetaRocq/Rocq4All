(* Distributed under the terms of the MIT license. *)
(** * Run 140 (L6, T1): no inner view in the key arguments
    [mvp_noinner_ix]: no parameter argument of a key occurrence of a field
    ([mvp_occurrence_k_ix] at the first occurrence [mvp_first_occ_ix]) has an
    inner view [mvp_inner_view_ix].  Under it, the [hinner] premise of the
    born field correspondence holds vacuously ([mvp_noinner_ix_spec]).
    A decidable check, not wired into a gate. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICReflect PCUICLiftSubst PCUICClosed PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations.
From MetaRocq.SetModel Require Import NestedMvpNorm NestedMvpCompile NestedMvpTarget NestedMvpInfer NestedMvpIContainerIx NestedMvpCompileIx NestedMvpShareIx NestedMvpILead NestedMvpConv.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Section NoInner.
Context {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab}.
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body) (ik : list mvp_key).

Local Notation OCC := (mvp_occurrence_k_ix Σ kn target md ik).
Local Notation FO := (mvp_first_occ_ix Σ kn).

Definition mvp_noinner_t (q : nat) (t : term) : bool :=
  match t with
  | tInd ind _ args => forallb (fun a => negb (isSome (mvp_inner_view_ix Σ kn q a))) (firstn (mvp_ind_npars Σ ind args) args)
  | _ => true
  end.

Fixpoint mvp_fields_noinner_ix (g q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | d :: T =>
    (if isSome (OCC g q d.(decl_type)) then mvp_noinner_t q d.(decl_type) else true)
    && mvp_fields_noinner_ix g (S q) T
  end.

Definition mvp_noinner_ix : bool :=
  forallb (fun b => forallb (fun c => let Tc := List.rev c.(cstr_args) in mvp_fields_noinner_ix (FO Tc) 0 Tc)
    b.(ind_ctors)) md.(ind_bodies).

Lemma mvp_fields_noinner_ix_nth g q T i d p : mvp_fields_noinner_ix g q T -> nth_error T i = Some d ->
  OCC g (q + i) d.(decl_type) = Some p -> mvp_noinner_t (q + i) d.(decl_type).
Proof.
  induction T as [|d' T IH] in q, i |- *; intros h hi ho; destruct i; cbn in hi; try discriminate.
  - injection hi as <-. cbn in h. move/andP: h => [h _]. rewrite Nat.add_0_r in ho |- *. by rewrite ho in h.
  - cbn in h. move/andP: h => [_ h]. rewrite -Nat.add_succ_comm in ho |- *. exact (IH (S q) i h hi ho).
Qed.

Lemma mvp_noinner_ix_spec b c i d p ind0 u args a : mvp_noinner_ix -> In b md.(ind_bodies) -> In c b.(ind_ctors) ->
  nth_error (List.rev c.(cstr_args)) i = Some d ->
  OCC (FO (List.rev c.(cstr_args))) i d.(decl_type) = Some p ->
  d.(decl_type) = tInd ind0 u args -> In a (firstn (mvp_ind_npars Σ ind0 args) args) ->
  mvp_inner_view_ix Σ kn i a = None.
Proof.
  move=> /forallb_forall h hb hc hi ho ht ha. move: (h b hb) => /forallb_forall /(_ c hc) hcc.
  have := mvp_fields_noinner_ix_nth _ 0 _ i d p hcc hi ho. rewrite ht /mvp_noinner_t /=.
  move=> /forallb_forall /(_ a ha). by case: (mvp_inner_view_ix Σ kn i a).
Qed.

End NoInner.
