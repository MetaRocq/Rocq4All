(* Distributed under the terms of the MIT license. *)
(** * ValueLoadDomain.v — the load is in the domain of the fuel-free body, given the table (WP-U7f2 phase 2)

    [load_domain]: [Cload delta decls Γ ts] is in [domain ValueTreeEngine.ebody]
    under [table_ok] (internal): for the program [P0] the load builds (when
    [lp_ok P0]; E1: the front end's sweep is a structural walk), from some load fuel on, the
    runs of every deferred evaluator call the load issues are adequate
    ([ILLazyOk.ok_eval]: no call at fuel [0], issued suspensions included):
    - every δ link slot of each table the load links ([lp_F P0], and its
      δ-off copy for the lazy engine) — the slot's code over the prefix table;
    - every code the declaration cache suspends (a constant's type, closed:
      [dcq_terms] through [dc_mk_t]'s guard), over the linked table;
    - every goal code, over the linked table.
    The load's tree issues exactly these deferred calls (link slots, cache
    entries, cache fields and suspensions are [LTop] calls, nested three
    deep), so the run at load fuel [N >= 3] is [ok]; (D1) gives the domain.

    [table_sn] (§5) reduces [table_ok] to [Acc cred] of the decodings of
    the slots, the goals and the cache's (closed) codes
    ([ILLazyTermInst.eval_halts_ok_c]); [ValueTableSN.table_sn_typed]
    discharges [table_sn] from [wf Σ] and SN (WP-U7f2c). *)
From Stdlib Require Import List Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require TemplateConversion.
From IL2 Require IL ILRed ILMachine ILDecode ILLazyMachine GIdx ILLazyOk ILLazyTree ILLazyTermInst ILLazyTermOk ILLazyOrd.
From MetaRocq.Lazy Require LazyIndex ValueDepth LazyFront LazyFrontFacts LazyReflect ValueDeclCache ValueSpec ValueOrigin VGInstance.
From MetaRocq.Lazy Require Import PartialLazy PartialLazyFuel ValueCall VGTree ValueTreeEngine ValueTreeOps.
Import ListNotations.

Set Default Goal Selector "!".

(** ** 1. [ok_tree] of the combinators *)

Section OkTree.
Context {A : Type} {B : A -> Type} (topok rok : A -> Prop) (top r : forall x, B x).

Lemma ok_tree_bind {C D} (t : lorec A B C) (d : C -> lorec A B D) :
  ok_tree topok rok top r t -> ok_tree topok rok top r (d (interp top r t)) ->
  ok_tree topok rok top r (orec_bind t d).
Proof.
  induction t as [v|x k IH|m x k IH|x e]; cbn; [auto| | |]; intros [H1 H2] H3;
    (split; [exact H1|first [apply IH; assumption|exact H3]]).
Qed.

End OkTree.

Lemma ok_map_t {X Y} (topok rok : ecall -> Prop) (top r : forall c, eresult c) (h : X -> tree Y) l :
  (forall x, In x l -> ok_tree topok rok top r (h x)) -> ok_tree topok rok top r (map_t h l).
Proof.
  induction l as [|x l IH]; intros H; cbn [map_t]; [exact I|].
  apply ok_tree_bind; [apply H; left; reflexivity|]. apply ok_tree_bind; [apply IH; intros; apply H; right; assumption|exact I].
Qed.

(** ** 2. What the load issues *)

Import IL GIdx LazyFront.

Section Issued.
Variables (decls : Ast.Env.global_declarations) (P0 : lazy_prog).

(** The code [dc_mk_t] suspends for the declared term [t] at depth [k], if its guard passes. *)
Definition dc_code (k : nat) (t : Ast.term) : il :=
  trans_at decls (ValueDepth.tb_at (lp_tb P0) (lp_ngi P0) 0) (front_level decls) strict_policy k t.
Definition dc_guard (k : nat) (t : Ast.term) : bool :=
  (forallb (ValueDeclCache.memb0 P0) (leaves_at (front_level decls) decls k t) &&
   (iclosed k (dc_code k t) && ifix_ok (dc_code k t)))%bool.

(** The declared terms the cache SUSPENDS ([dc_mk_t] with [sus = true]):
    a constant's type, at depth [0] (WP-U7f2c, LAZY_URP_NOFUEL §2.7 (i)).
    The telescopes and the projection types keep their codes, unsuspended:
    they issue no deferred call. *)
Definition dcq_terms (q : dcq) : list (nat * Ast.term) :=
  match q with
  | DQty (ValueDeclCache.HdAtom g) =>
      match tb_atom_of (lp_tb P0) g with
      | AConst c u =>
          match TemplateConversion.template_lookup decls c with
          | Some (Ast.Env.ConstantDecl cb) => [(0, subst_instance u cb.(Ast.Env.cst_type))]
          | _ => []
          end
      | _ => []
      end
  | _ => []
  end.

Lemma dcq_terms_depth q k t : In (k, t) (dcq_terms q) -> k = 0.
Proof.
  destruct q as [h|h|h|h|h]; cbn; try tauto; destruct h as [r|g]; cbn; try tauto.
  all: destruct (tb_atom_of _ g); cbn; try tauto.
  all: destruct (TemplateConversion.template_lookup _ _) as [[cb|]|]; cbn; try tauto.
  all: intros [E|[]]; injection E; auto.
Qed.

(** The cache's handles ([dc_build_t]). *)
Definition dc_handles : list ValueDeclCache.hdl :=
  map ValueDeclCache.HdCtor (gidx_seq #|l_ctors (lp_lists P0)|) ++ map ValueDeclCache.HdAtom (gidx_seq (lp_ng P0)).

Definition dcq_fields (h : ValueDeclCache.hdl) : list dcq := [DQtel h; DQrec h; DQty h; DQprojs h].

End Issued.

(** The adequacy of the load's deferred runs at load fuel [N], for the
    machine flags [F] and the table [G] they run over.  E2-il2: a slot's
    deferred run is the call [Egeval G (lp_gcode P0) g], which reads the
    slot's code when it runs; its adequacy at [N] is the code's at
    [pred N] ([ILLazyTermOk.kok_fuelled]). *)
Definition slots_ok (F : ILRed.flags) (P0 : lazy_prog) (N : nat) : Prop :=
  forall g, ILRed.f_delta F g = true -> gidx_to_nat g < lp_ng P0 ->
    ILLazyTermOk.ok_fuelled F (lp_mr P0) N
      (Egeval (ILLazyMachine.tlink F (lp_mr P0) ILLazyMachine.gr_none ILLazyMachine.hk_none (lp_gcode P0) (gidx_to_nat g) N) (lp_gcode P0) g).

Definition cache_ok decls (F : ILRed.flags) (P0 : lazy_prog) (N : nat) : Prop :=
  forall h q k t, In h (dc_handles P0) -> In q (dcq_fields h) -> In (k, t) (dcq_terms decls P0 q) ->
    dc_guard decls P0 k t = true ->
    ILLazyTermOk.ok_fuelled F (lp_mr P0) N (Eeval (VGInstance.vlink F N P0) (dc_code decls P0 k t) [] []).

Definition goals_ok (F : ILRed.flags) (P0 : lazy_prog) (ts : list Ast.term) (N : nat) : Prop :=
  forall c, In c (VGInstance.goal_codes ts (lp_code P0)) ->
    ILLazyTermOk.ok_fuelled F (lp_mr P0) N (Eeval (VGInstance.vlink F N P0) c [] []).

(** The program a load builds. *)
Definition load_prog decls Γ ts : lazy_prog :=
  mk_lazy_prog decls Γ lazy_policy (VGInstance.goal_of ts).

Definition load_F (delta : bool) (P0 : lazy_prog) : ILRed.flags :=
  if delta then lp_F P0 else ValueOrigin.nodelta (lp_F P0).

(** [table_ok]: at the load's program, from some load fuel on, every
    deferred run of the load is adequate. *)
Definition table_ok (delta : bool) decls Γ ts : Prop :=
  let P0 := load_prog decls Γ ts in
  (lp_ok P0 = true ->
   exists h, forall N, h <= N ->
     slots_ok (load_F delta P0) P0 N /\ (delta = false -> slots_ok (lp_F P0) P0 N) /\
     cache_ok decls (load_F delta P0) P0 N /\ goals_ok (load_F delta P0) P0 ts N).

(** ** 3. The load's run is [ok] *)

Lemma seq_split : forall pre k n g suf, map gidx_of_nat (seq k n) = pre ++ g :: suf ->
  pre = map gidx_of_nat (seq k (length pre)) /\ g = gidx_of_nat (k + length pre) /\ length pre < n.
Proof.
  induction pre as [|x pre IH]; intros k n g suf H; (destruct n as [|n]; [discriminate|]); cbn in H |- *;
    injection H as Ex H.
  - subst. rewrite Nat.add_0_r. split; [reflexivity|]. split; [reflexivity|lia].
  - destruct (IH (S k) n g suf H) as (E1 & E2 & E3). subst x. split; [rewrite <- E1; reflexivity|].
    split; [rewrite E2; f_equal; lia|lia].
Qed.

Lemma gidx_seq_split n pre g suf : gidx_seq n = pre ++ g :: suf ->
  pre = gidx_seq (length pre) /\ gidx_to_nat g = length pre /\ length pre < n.
Proof.
  rewrite !gidx_seq_spec. intros H. destruct (seq_split pre 0 n g suf H) as (E1 & E2 & E3).
  split; [exact E1|]. split; [rewrite E2, gidx_to_of; reflexivity|exact E3].
Qed.



Local Abbreviation fd := (f_depth ebody ebot).

Lemma ok_top_ev L N F mr G c :
  ok_top ebody ebot (S L) N (Cev F mr (Eeval G c [] [])) <-> ILLazyTermOk.ok_fuelled F mr N (Eeval G c [] []).
Proof. cbn [ok_top]. apply (ILLazyTermOk.ok_depth_ev ebody ebody_ev). Qed.

Lemma ok_top_gev L N F mr G gcode g :
  ok_top ebody ebot (S L) N (Cev F mr (Egeval G gcode g)) <-> ILLazyTermOk.ok_fuelled F mr N (Egeval G gcode g).
Proof. cbn [ok_top]. apply (ILLazyTermOk.ok_depth_ev ebody ebody_ev). Qed.



Section Link.
Variables (N : nat) (F : ILRed.flags) (mr : ILMachine.mreadings) (gcode : gidx -> il).
Variables (rok : ecall -> Prop) (r : forall c, eresult c).
Local Abbreviation top := (f_top ebody ebot (S N) (S N)).
Local Abbreviation topok := (ok_top ebody ebot (S N) (S N)).

Lemma ok_link_fold : forall l G,
  (forall pre g suf, l = pre ++ g :: suf -> ILRed.f_delta F g = true ->
     ILLazyTermOk.ok_fuelled F mr (S N)
       (Egeval (fold_left (fun G g => ILLazyMachine.gset G g (ILLazyMachine.tlink_slot F mr ILLazyMachine.gr_none ILLazyMachine.hk_none gcode (S N) G g)) pre G)
          gcode g)) ->
  ok_tree topok rok top r (link_fold_t F mr gcode l G).
Proof.
  induction l as [|g l IH]; intros G H; cbn [link_fold_t]; [exact I|].
  apply ok_tree_bind.
  - unfold link_slot_t. destruct (ILRed.f_delta F g) eqn:Ed; [|exact I].
    cbn [ok_tree lsel_ok]. split; [|exact I]. apply ok_top_gev. exact (H [] g l eq_refl Ed).
  - replace (interp top r (link_slot_t F mr gcode G g)) with (ILLazyMachine.tlink_slot F mr ILLazyMachine.gr_none ILLazyMachine.hk_none gcode (S N) G g).
    + apply IH. intros pre g' suf E Ed. exact (H (g :: pre) g' suf ltac:(rewrite E; reflexivity) Ed).
    + unfold link_slot_t, ILLazyMachine.tlink_slot. destruct (ILRed.f_delta F g); [|reflexivity].
      cbn [interp lsel]. rewrite top_geval. reflexivity.
Qed.

End Link.

Lemma ok_link N F rok r P0 : slots_ok F P0 (S N) ->
  ok_tree (ok_top ebody ebot (S N) (S N)) rok (f_top ebody ebot (S N) (S N)) r (link_t F (lp_mr P0) P0).
Proof.
  intros Hs. unfold link_t. apply ok_link_fold. intros pre g suf E Ed.
  destruct (gidx_seq_split _ _ _ _ E) as (Ep & Eg & Hl).
  specialize (Hs g Ed ltac:(rewrite Eg; exact Hl)).
  unfold ILLazyMachine.tlink in Hs. rewrite Eg, <- Ep in Hs. exact Hs.
Qed.


(** The cache: every field's suspensions ([LTop], two levels below an entry). *)
Section Cache.
Variables (decls : Ast.Env.global_declarations) (P0 : lazy_prog) (F : ILRed.flags) (mr : ILMachine.mreadings)
  (G : ILLazyMachine.gtab) (L N : nat).
Variables (rok : ecall -> Prop) (r : forall c, eresult c).
Local Abbreviation top := (f_top ebody ebot (S L) (S N)).
Local Abbreviation topok := (ok_top ebody ebot (S L) (S N)).
Local Abbreviation okc k t :=
  (dc_guard decls P0 k t = true -> ILLazyTermOk.ok_fuelled F mr (S N) (Eeval G (dc_code decls P0 k t) [] [])).

Lemma ok_dc_mk sus k t : (sus = true -> okc k t) -> ok_tree topok rok top r (dc_mk_t decls P0 (susp_t F mr G) sus k t).
Proof.
  intros Hc. unfold dc_mk_t. cbv zeta.
  destruct (forallb _ _) eqn:E1; [|exact I]. destruct (_ && _)%bool eqn:E2; [|exact I].
  destruct sus; [|exact I]. specialize (Hc eq_refl).
  apply ok_tree_bind; [|exact I]. cbn [susp_t ok_tree lsel_ok]. split; [|exact I].
  apply ok_top_ev. apply Hc. unfold dc_guard. fold (dc_code decls P0 k t) in E2. rewrite E1, E2. reflexivity.
Qed.

(** A telescope issues no deferred call. *)
Lemma ok_tel : forall tel n,
  ok_tree topok rok top r (mapi_rec_t (fun j d => dc_mk_t decls P0 (susp_t F mr G) false j (ValueSpec.decl_term d)) tel n).
Proof.
  induction tel as [|d tel IH]; intros n; cbn [mapi_rec_t]; [exact I|].
  apply ok_tree_bind; [apply ok_dc_mk; discriminate|].
  apply ok_tree_bind; [apply IH|exact I].
Qed.

Lemma ok_tel_of tel : ok_tree topok rok top r (tel_of_t decls P0 (susp_t F mr G) tel).
Proof. unfold tel_of_t, dc_tel_t. apply ok_tree_bind; [apply ok_tel|exact I]. Qed.

Lemma ok_dc_field q : (forall k t, In (k, t) (dcq_terms decls P0 q) -> okc k t) ->
  dcq_field q = true -> ok_tree topok rok top r (dc_body decls P0 F mr G q).
Proof.
  intros H Hq. destruct q as [h|h|h|h|h]; try discriminate Hq; destruct h as [r0|g]; cbn [dc_body]; cbn [dcq_terms] in H.
  - destruct (tb_ctor_of _ r0) as [[i k] u].
    destruct (TemplateConversion.template_constructor decls i k) as [[md cd]|]; [apply ok_tel_of|exact I].
  - destruct (tb_atom_of _ g); try exact I.
    destruct (TemplateConversion.template_inductive decls _) as [[md id]|]; [apply ok_tel_of|exact I].
  - exact I.
  - destruct (tb_atom_of _ g); try exact I.
    destruct (TemplateConversion.template_inductive decls _) as [[md id]|]; [|exact I].
    destruct (nth_error _ 0) as [cd|]; [apply ok_tel_of|exact I].
  - exact I.
  - destruct (tb_atom_of _ g); try exact I.
    destruct (TemplateConversion.template_lookup decls _) as [[cb|]|]; try exact I.
    apply ok_tree_bind; [|exact I]. apply ok_dc_mk. intros _. apply H. left. reflexivity.
  - exact I.
  - destruct (tb_atom_of _ g); try exact I.
    destruct (TemplateConversion.template_inductive decls _) as [[md id]|]; [|exact I].
    apply ok_map_t. intros pd Hpd. apply ok_dc_mk. discriminate.
Qed.

End Cache.

Lemma ok_top_S L N x : ok_top ebody ebot (S L) N x = ok_depth ebody ebot (ok_top ebody ebot L N) (f_top ebody ebot L N) N x.
Proof. reflexivity. Qed.
Lemma ok_depth_S topok top n x :
  ok_depth ebody ebot topok top (S n) x = ok_tree topok (ok_depth ebody ebot topok top n) top (fd top n) (ebody x).
Proof. reflexivity. Qed.

Local Abbreviation fieldsok decls P0 F mr G N h :=
  (forall q, In q (dcq_fields h) -> forall k t, In (k, t) (dcq_terms decls P0 q) ->
     dc_guard decls P0 k t = true -> ILLazyTermOk.ok_fuelled F mr (S N) (Eeval G (dc_code decls P0 k t) [] [])).

Lemma ok_dc_entry decls P0 F mr G L N h : fieldsok decls P0 F mr G N h ->
  ok_top ebody ebot (S (S (S L))) (S N) (Cdc decls P0 F mr G (DQentry h)).
Proof.
  intros H.
  assert (Hf : forall q, In q (dcq_fields h) -> dcq_field q = true ->
            ok_top ebody ebot (S (S L)) (S N) (Cdc decls P0 F mr G q)).
  { intros q Hq Hfq. rewrite ok_top_S, ok_depth_S. change (ebody (Cdc decls P0 F mr G q)) with (dc_body decls P0 F mr G q).
    apply ok_dc_field; [|exact Hfq]. intros k t Hkt. apply (H q Hq k t Hkt). }
  rewrite ok_top_S, ok_depth_S. change (ebody (Cdc decls P0 F mr G (DQentry h))) with (dc_body decls P0 F mr G (DQentry h)).
  destruct h as [r0|g]; cbn [dc_body].
  - destruct (tb_ctor_of _ r0) as [[i k] u]. cbn [ok_tree lsel_ok]. split; [|exact I].
    apply Hf; [cbn; tauto|reflexivity].
  - destruct (tb_atom_of _ g); cbn [ok_tree lsel_ok]; try exact I.
    + split; [|exact I]. apply Hf; [cbn; tauto|reflexivity].
    + split; [apply Hf; [cbn; tauto|reflexivity]|].
      split; [apply Hf; [cbn; tauto|reflexivity]|].
      split; [apply Hf; [cbn; tauto|reflexivity]|exact I].
Qed.

Lemma ok_entries decls P0 F mr G topok rok top r : forall hs,
  (forall h, In h hs -> topok (Cdc decls P0 F mr G (DQentry h))) ->
  ok_tree topok rok top r (entries_t decls P0 F mr G hs).
Proof.
  induction hs as [|h hs IH]; intros H; cbn [entries_t]; [exact I|].
  cbn [ok_tree lsel_ok]. split; [apply H; left; reflexivity|].
  apply ok_tree_bind; [apply IH; intros; apply H; right; assumption|exact I].
Qed.

Lemma ok_dc_build decls P0 F mr G L N rok r :
  (forall h, In h (dc_handles P0) -> fieldsok decls P0 F mr G N h) ->
  ok_tree (ok_top ebody ebot (S (S (S L))) (S N)) rok (f_top ebody ebot (S (S (S L))) (S N)) r
    (dc_build_t decls P0 F mr G).
Proof.
  intros H. unfold dc_build_t. apply ok_tree_bind; [|apply ok_tree_bind; [|exact I]]; apply ok_entries;
    intros h Hh; apply ok_dc_entry, H; unfold dc_handles; apply in_or_app; [left|right]; exact Hh.
Qed.

(** ** 4. The load *)

Theorem load_ok delta decls Γ ts : table_ok delta decls Γ ts ->
  exists N n, ok ebody ebot N n (Cload delta decls Γ ts).
Proof.
  intros Hrest. unfold table_ok in Hrest. cbv zeta in Hrest.
  set (t := VGInstance.goal_of ts) in *. set (lvl := front_level decls) in *.
  set (P0 := load_prog decls Γ ts) in *.
  assert (Hmain : forall N, 3 <= N -> (lp_ok P0 = true ->
            slots_ok (load_F delta P0) P0 N /\ (delta = false -> slots_ok (lp_F P0) P0 N) /\
            cache_ok decls (load_F delta P0) P0 N /\ goals_ok (load_F delta P0) P0 ts N) ->
            ok ebody ebot N 1 (Cload delta decls Γ ts)).
  { intros N HN HP. destruct N as [|[|[|h]]]; [lia|lia|lia|].
    unfold ok. rewrite ok_depth_S. change (ebody (Cload delta decls Γ ts)) with (load_body delta decls Γ ts).
    unfold load_body. fold t. cbv zeta.
    replace (mk_lazy_prog decls Γ lazy_policy t) with P0 by reflexivity.
    destruct (lp_ok P0) eqn:Hok; [|exact I].
    destruct (HP eq_refl) as (Hs & Hs' & Hc & Hg).
    apply ok_tree_bind; [apply ok_link; exact Hs|].
    rewrite (interp_link _ _ (S (S (S h))) _ _ (fun G gc g => top_geval _ _ _ G gc g) P0 eq_refl).
    apply ok_tree_bind.
    - destruct delta; [exact I|]. apply ok_link. apply Hs'. reflexivity.
    - apply ok_tree_bind.
      + apply (ok_dc_build _ _ _ _ _ h (S (S h))). intros hd Hhd q Hq k t' Hkt Hgd.
        exact (Hc hd q k t' Hhd Hq Hkt Hgd).
      + apply ok_tree_bind; [|exact I]. apply ok_map_t. intros c Hcin.
        cbn [susp_t ok_tree lsel_ok]. split; [|exact I]. apply ok_top_ev. exact (Hg c Hcin). }
  destruct (lp_ok P0) eqn:Hok.
  - destruct (Hrest eq_refl) as [h Hh]. exists (S (S (S h))), 1. apply Hmain; [lia|]. intros _. apply Hh. lia.
  - exists 3, 1. apply Hmain; [lia|]. discriminate.
Qed.

Corollary load_domain delta decls Γ ts : table_ok delta decls Γ ts -> domain ebody (Cload delta decls Γ ts).
Proof. intros H. destruct (load_ok delta decls Γ ts H) as (N & n & Hn). exact (ok_domain ebody ebot N n _ Hn). Qed.


(** ** 5. [table_sn]: the slots, the goals and the cache from [Acc olt_nb]

    The δ slots, the goals and the cache's suspended codes (constant types,
    at depth [0]) are closed codes: their adequacy at every large fuel is
    [ILLazyTermInst.eval_halts_ok_c_h] on [Acc olt_nb] of their decodings
    (the slot's over its prefix table; W3-HALT H3a: the guard-free order).  A cache code's atoms are below the
    table ([dc_guard] checks the leaves, not the atoms of the code); the
    slots' and the goals' come with the front end's facts. *)

Local Abbreviation CRacc P0 T := (Acc (ILLazyOrd.olt_nb (ILMachine.mr_rd (lp_mr P0)) (lp_glob P0) (lp_F P0)) T).

Definition cache_sn decls (P0 : lazy_prog) : Prop :=
  forall h q k t, In h (dc_handles P0) -> In q (dcq_fields h) -> In (k, t) (dcq_terms decls P0 q) ->
    dc_guard decls P0 k t = true ->
    CRacc P0 (ILDecode.dsubst [] 0 (dc_code decls P0 k t)) /\
    Forall (fun g => gidx_to_nat g < lp_ng P0) (atoms_of (dc_code decls P0 k t)).

Definition table_sn (delta : bool) decls Γ ts : Prop :=
  let P0 := load_prog decls Γ ts in
  (lp_ok P0 = true ->
   (forall g, ILRed.f_delta (lp_F P0) g = true -> CRacc P0 (lp_glob P0 g)) /\
   (forall t, In t ts -> CRacc P0 (ILDecode.dsubst [] 0 (VGInstance.vcode P0 decls t))) /\
   cache_sn decls P0).

Lemma heights' {X} (Q : nat -> X -> Prop) : forall l,
  Forall (fun x => exists h, forall n, h <= n -> Q n x) l -> exists h, forall n, h <= n -> Forall (Q n) l.
Proof.
  induction 1 as [|x l [h1 H1] _ [h2 H2]]; [exists 0; constructor|].
  exists (Nat.max h1 h2). intros n Hn. constructor; [apply H1|apply H2]; lia.
Qed.

Lemma cred_nb_mono_flags rd glob F F' : ValueOrigin.flags_le F F' ->
  forall t u, ILRed.cred_nb rd glob F t u -> ILRed.cred_nb rd glob F' t u.
Proof.
  intros Hle t u H. induction H; try (econstructor; eassumption).
  apply ILRed.crn_head; [|assumption]. eapply ValueOrigin.ihead_mono_flags; eassumption.
Qed.

Lemma olt_nb_mono_flags rd glob F F' : ValueOrigin.flags_le F F' ->
  forall t u, ILLazyOrd.olt_nb rd glob F t u -> ILLazyOrd.olt_nb rd glob F' t u.
Proof.
  intros Hle t u H. induction H as [t u [Hr|Hs]|t w u _ IH1 _ IH2].
  - constructor 1. left. exact (cred_nb_mono_flags _ _ _ _ Hle _ _ Hr).
  - constructor 1. right. exact Hs.
  - econstructor 2; eassumption.
Qed.

Lemma acc_flags P0 F' : ValueOrigin.flags_le F' (lp_F P0) -> forall T, CRacc P0 T ->
  Acc (ILLazyOrd.olt_nb (ILMachine.mr_rd (lp_mr P0)) (lp_glob P0) F') T.
Proof.
  intros HF T HT. induction HT as [x _ IH]. constructor. intros y Hy. apply IH.
  exact (olt_nb_mono_flags _ _ _ _ HF _ _ Hy).
Qed.

Section Front.
Variables (decls : Ast.Env.global_declarations) (Γ : Ast.Env.context) (ts : list Ast.term) (P0 : lazy_prog).
Hypothesis FF : LazyFrontFacts.front_facts decls Γ (VGInstance.goal_of ts) P0.
Variable F' : ILRed.flags.
Hypothesis HF : ValueOrigin.flags_le F' (lp_F P0).

Lemma delta_le g : ILRed.f_delta F' g = true -> ILRed.f_delta (lp_F P0) g = true.
Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 HF)))) g). Qed.

Lemma front_gcode_ok : forall g, ILRed.f_delta F' g = true ->
  strip (lp_gcode P0 g) = lp_glob P0 g /\ iscoped (gidx_of_nat (lp_ng P0)) 0 (lp_gcode P0 g) = true.
Proof. intros g Hg. exact (LazyFrontFacts.fo_gcode_ok _ _ _ _ FF g (delta_le g Hg)). Qed.

Lemma front_glob_below : ILRed.glob_below F' (lp_glob P0).
Proof. intros g Hg. exact (LazyFrontFacts.fo_glob_below _ _ _ _ FF g (delta_le g Hg)). Qed.

Lemma slots_of_sn : (forall g, ILRed.f_delta (lp_F P0) g = true -> CRacc P0 (lp_glob P0 g)) ->
  exists h, forall N, h <= N -> slots_ok F' P0 N.
Proof.
  intros Hs.
  destruct (heights' (fun n g => ILRed.f_delta F' g = true ->
              ILLazyTermOk.ok_fuelled F' (lp_mr P0) n
                (Egeval (ILLazyMachine.tlink F' (lp_mr P0) ILLazyMachine.gr_none ILLazyMachine.hk_none (lp_gcode P0) (gidx_to_nat g) n) (lp_gcode P0) g))
              (gidx_seq (lp_ng P0))) as [h Hh].
  - apply Forall_forall. intros g _. destruct (ILRed.f_delta F' g) eqn:Ed; [|exists 0; intros; discriminate].
    destruct (front_gcode_ok g Ed) as [Hst Hsc]. unfold iscoped in Hsc.
    apply andb_prop in Hsc as [Hsc Hat]. apply andb_prop in Hsc as [Hcl Hfx].
    destruct (ILLazyTermInst.eval_halts_ok_c_h F' (ILRed.f_delta F') (lp_mr P0) (lp_gcode P0) (lp_glob P0) (lp_ng P0)
                front_gcode_ok front_glob_below (fun g h => h) (lp_glob P0 g)
                (acc_flags P0 F' HF _ (Hs g (delta_le g Ed))) (gidx_to_nat g) (lp_gcode P0 g)) as [h Hh].
    + unfold ILDecode.dsubst. rewrite isubst_nil. exact Hst.
    + exact Hcl.
    + exact Hfx.
    + rewrite <- atoms_of_strip, Hst. apply front_glob_below. exact Ed.
    + exists (S h). intros n Hn _. exact (proj2 (proj2 (Hh n (pred n) ltac:(lia) ltac:(lia)))).
  - exists h. intros N HN g Hg Hlt. specialize (Hh N HN). rewrite Forall_forall in Hh.
    apply Hh; [apply In_gidx_seq; exact Hlt|exact Hg].
Qed.

Lemma goal_scoped' t : In t ts -> iscoped (gidx_of_nat (lp_ng P0)) 0 (VGInstance.vcode P0 decls t) = true.
Proof.
  intros Ht. pose proof (LazyFrontFacts.fo_scoped _ _ _ _ FF) as Hs. rewrite (LazyFrontFacts.fo_code _ _ _ _ FF) in Hs.
  destruct ts as [|t0 ts0]; [destruct Ht|].
  change (VGInstance.goal_of (t0 :: ts0)) with (Ast.tApp (Ast.tSort Sort.type0) (t0 :: ts0)) in Hs.
  rewrite LazyReflect.tr_app in Hs.
  apply (VGInstance.iscoped_delay _ lazy_policy t).
  apply (VGInstance.iscoped_args _ _ _ _ Hs).
  apply (in_map (fun x => delay lazy_policy x
    (trans_at decls (lp_tb P0) (front_level decls) lazy_policy 0 x))). exact Ht.
Qed.

Lemma goals_of_sn : (forall t, In t ts -> CRacc P0 (ILDecode.dsubst [] 0 (VGInstance.vcode P0 decls t))) ->
  VGInstance.goal_codes ts (lp_code P0) = map (VGInstance.vcode P0 decls) ts ->
  exists h, forall N, h <= N -> goals_ok F' P0 ts N.
Proof.
  intros Hg Ec.
  destruct (heights' (fun n t => ILLazyTermOk.ok_fuelled F' (lp_mr P0) n
              (Eeval (VGInstance.vlink F' n P0) (VGInstance.vcode P0 decls t) [] [])) ts) as [h Hh].
  - apply Forall_forall. intros t Ht.
    pose proof (goal_scoped' t Ht) as Hsc. unfold iscoped in Hsc.
    apply andb_prop in Hsc as [Hsc Hat]. apply andb_prop in Hsc as [Hcl Hfx].
    destruct (ILLazyTermInst.eval_halts_ok_c_h F' (ILRed.f_delta F') (lp_mr P0) (lp_gcode P0) (lp_glob P0) (lp_ng P0)
                front_gcode_ok front_glob_below (fun g h => h) _ (acc_flags P0 F' HF _ (Hg t Ht))
                (lp_ng P0) (VGInstance.vcode P0 decls t) eq_refl Hcl Hfx) as [h Hh].
    + apply Forall_forall. intros g Hgi. rewrite forallb_forall in Hat. apply Nat.ltb_lt.
      rewrite <- gidx_ltb_of_nat. apply Hat, Hgi.
    + exists h. intros n Hn. exact (proj2 (proj2 (Hh n n Hn Hn))).
  - exists h. intros N HN c Hc. rewrite Ec in Hc. apply in_map_iff in Hc as (t & <- & Ht).
    specialize (Hh N HN). rewrite Forall_forall in Hh. exact (Hh t Ht).
Qed.

(** The cache's suspended codes (constant types, closed). *)
Lemma cache_of_sn : cache_sn decls P0 -> exists h, forall N, h <= N -> cache_ok decls F' P0 N.
Proof.
  intros Hc.
  destruct (heights' (fun n kt => dc_guard decls P0 (fst kt) (snd kt) = true ->
              ILLazyTermOk.ok_fuelled F' (lp_mr P0) n
                (Eeval (VGInstance.vlink F' n P0) (dc_code decls P0 (fst kt) (snd kt)) [] []))
              (flat_map (fun h => flat_map (dcq_terms decls P0) (dcq_fields h)) (dc_handles P0))) as [h Hh].
  - apply Forall_forall. intros [k t] Hkt. cbn [fst snd].
    apply in_flat_map in Hkt as (hd & Hhd & Hkt). apply in_flat_map in Hkt as (q & Hq & Hkt).
    destruct (dc_guard decls P0 k t) eqn:Eg; [|exists 0; intros; discriminate].
    destruct (Hc hd q k t Hhd Hq Hkt Eg) as [HA Hat].
    pose proof (dcq_terms_depth _ _ _ _ _ Hkt) as ->.
    unfold dc_guard in Eg. apply andb_prop in Eg as [_ Eg]. apply andb_prop in Eg as [Hcl Hfx].
    destruct (ILLazyTermInst.eval_halts_ok_c_h F' (ILRed.f_delta F') (lp_mr P0) (lp_gcode P0) (lp_glob P0) (lp_ng P0)
                front_gcode_ok front_glob_below (fun g h => h) _ (acc_flags P0 F' HF _ HA)
                (lp_ng P0) (dc_code decls P0 0 t) eq_refl Hcl Hfx Hat) as [h Hh].
    exists h. intros n Hn _. exact (proj2 (proj2 (Hh n n Hn Hn))).
  - exists h. intros N HN hd q k t Hhd Hq Hkt Hg. specialize (Hh N HN). rewrite Forall_forall in Hh.
    apply (Hh (k, t)); [|exact Hg]. apply in_flat_map. exists hd. split; [exact Hhd|].
    apply in_flat_map. exists q. split; assumption.
Qed.

End Front.

Theorem table_sn_ok delta decls Γ ts : table_sn delta decls Γ ts -> table_ok delta decls Γ ts.
Proof.
  intros Hrest. unfold table_sn in Hrest. unfold table_ok. cbv zeta in *.
  set (t := VGInstance.goal_of ts) in *. set (lvl := front_level decls) in *.
  set (P0 := load_prog decls Γ ts) in *.
  intros Hok. destruct (Hrest Hok) as (Hs & Hg & Hcs).
  assert (EF : LazyFront.lazy_front 0 decls Γ t = Some P0).
  { unfold LazyFront.lazy_front. change (mk_lazy_prog decls Γ lazy_policy t) with P0. rewrite Hok. reflexivity. }
  pose proof (LazyFrontFacts.lazy_front_facts 0 decls Γ t P0 EF) as FF.
  assert (Ec : VGInstance.goal_codes ts (lp_code P0) = map (VGInstance.vcode P0 decls) ts)
    by exact (VGInstance.goal_codes_eq 0 decls Γ ts P0 EF).
  assert (HF : ValueOrigin.flags_le (load_F delta P0) (lp_F P0))
    by (unfold load_F; destruct delta; [apply ValueOrigin.flags_le_refl|apply ValueOrigin.nodelta_le]).
  destruct (slots_of_sn decls Γ ts P0 FF _ HF Hs) as [h1 H1].
  destruct (slots_of_sn decls Γ ts P0 FF _ (ValueOrigin.flags_le_refl _) Hs) as [h2 H2].
  destruct (goals_of_sn decls Γ ts P0 FF _ HF Hg Ec) as [h3 H3].
  destruct (cache_of_sn decls Γ ts P0 FF _ HF Hcs) as [hc Hc].
  exists (Nat.max hc (Nat.max h1 (Nat.max h2 h3))). intros N HN.
  split; [apply H1; lia|]. split; [intros _; apply H2; lia|]. split; [apply Hc; lia|apply H3; lia].
Qed.

Corollary load_domain_sn delta decls Γ ts : table_sn delta decls Γ ts -> domain ebody (Cload delta decls Γ ts).
Proof. intros H. apply load_domain, table_sn_ok, H. Qed.
