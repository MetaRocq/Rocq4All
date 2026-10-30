(* Distributed under the terms of the MIT license. *)
(** * LazyEngineProofs.v — L1, L2, L3 for [LazyEngine.reduce] (WP-D4)

    [reduce_mono] (L2) is il2's monotonicity ([ILLazyMono.whnf_mono],
    [tlink_mono]) with the readback's ([trbw_mono]).  [reduce_total] (L3)
    is [eval_halts] on the accessibility [sn_cred_code] transports from
    [acc_red1t], with the readback's totality on well-formed values
    ([trbw_total]).  L1 ([reduce_origin], the chain of the WP-D1 review
    through the untyped [LazyEngineTyped.reds_origin]) and the M2 functor
    assembling L1–L3 ([LazyEngineImpl.LazyEngineM]) were deleted in W3a-0
    (off the final-theorem path); the lemmas here remain for their Value*
    and VG* consumers. *)

From Stdlib Require Import List Arith Lia Relations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames.
From MetaRocq.Template Require Ast TemplateBasicAst.
From IL2 Require Import IL ILRed ILMachine ILDecode Thunk ILLazyMachine ILLazyDecode ILLazyInv.
From IL2 Require ILLazyMono ILLazySound ILLazyTerm ILLazyTermInst.
From MetaRocq.Lazy Require Import LazyFront LazyReadback LazyEngine LazyReadbackFacts LazyFrontOk.
From MetaRocq.Lazy Require LazyFrontFacts.
Import ListNotations.

Set Default Goal Selector "!".

(** ** The stages of [reduce]

    Case analysis on [reduce_front] is done on goals, never on a hypothesis
    (a [destruct] of the front end in a hypothesis makes the kernel unfold
    the search ([closure_iter] over [closure_bound]-step chunks) and overflow). *)

Lemma reduce_inv n Σ Γ t raw' : reduce n Σ Γ t = Some raw' ->
  exists P, reduce_front n Σ Γ t = Some P /\ reduce_readback P (reduce_run n P) = Some raw'.
Proof. unfold reduce. destruct (reduce_front n Σ Γ t) as [P|] eqn:EP; [|discriminate]. intros H. exists P. split; [reflexivity|exact H]. Qed.

Lemma reduce_intro n Σ Γ t P raw' : reduce_front n Σ Γ t = Some P ->
  reduce_readback P (reduce_run n P) = Some raw' -> reduce n Σ Γ t = Some raw'.
Proof. intros E H. unfold reduce. rewrite E. exact H. Qed.

Lemma reduce_front_facts n Σ Γ t P : reduce_front n Σ Γ t = Some P -> LazyFrontFacts.front_facts Σ Γ t P.
Proof. unfold reduce_front. apply LazyFrontFacts.lazy_front_facts. Qed.

Lemma reduce_front_ok n Σ Γ t P : env_front Σ Γ -> reduce_front n Σ Γ t = Some P ->
  front_ok Σ Γ (front_level Σ) (lp_tb P) (lp_rd P) (lp_glob P) (lp_F P) (lp_body P) (LazyFrontFacts.tbl_mem (lp_lists P)).
Proof. unfold reduce_front. intros HE. apply (lazy_front_ok Σ Γ HE). Qed.

(** ** L2: fuel monotonicity *)

Lemma tle_not_bot v v' : ILLazyMono.tle v v' -> v <> Tbot -> v' <> Tbot.
Proof. intros H Hv. destruct H; try discriminate; congruence. Qed.

Theorem reduce_mono_proof : forall n n' Σ Γ raw raw',
  n <= n' -> reduce n Σ Γ raw = Some raw' -> reduce n' Σ Γ raw = Some raw'.
Proof.
  intros n n' Σ Γ raw raw' Hn. unfold reduce.
  destruct (reduce_front n Σ Γ raw) as [P|] eqn:EP; [|discriminate].
  rewrite (reduce_front_mono n n' Σ Γ raw P Hn EP).
  unfold reduce_readback, reduce_run.
  pose proof (ILLazyMono.whnf_mono (lp_F P) (lp_mr P) n n'
    (tlink (lp_F P) (lp_mr P) gr_none hk_none (lp_gcode P) (lp_ng P) n) (tlink (lp_F P) (lp_mr P) gr_none hk_none (lp_gcode P) (lp_ng P) n')
    (lp_code P) [] [] Hn (ILLazyMono.tlink_mono (lp_F P) (lp_mr P) (lp_gcode P) (lp_ng P) n n' Hn)
    ILLazyMono.tles_nil) as Hle.
  set (v := whnf _ _ gr_none hk_none n _ _ _) in *. set (v' := whnf _ _ gr_none hk_none n' _ _ _) in *.
  destruct (is_bot v) eqn:Eb; [discriminate|].
  rewrite (ILLazyTerm.is_bot_false _ (tle_not_bot v v' Hle (ILLazySound.is_bot_false v Eb))).
  destruct (trbw v) as [u|] eqn:Eu; [|discriminate].
  rewrite (trbw_mono v v' u Eu Hle). exact (fun H => H).
Qed.

(** ** The readback is total on well-formed values

    [twf] has no [Tbot] case, and a product's codomain is a λ-closure:
    [trbw] answers on every well-formed value. *)

Section Total.
Variables (F : flags) (dA : gidx -> bool) (Ft : flags) (mr : mreadings) (glob : gidx -> il).

Definition trbw_ok (v : tvalue) : Prop := exists u, trbw v = Some u.

Lemma trbws_ok : forall l, Forall trbw_ok l -> exists us, trbws l = Some us.
Proof.
  induction 1 as [|x l [u Hu] _ [us Hus]]; [exists []; reflexivity|].
  exists (u :: us). rewrite trbws_cons, Hu, Hus. reflexivity.
Qed.

Lemma twf_clos_lam t rho : twf F dA Ft mr glob (Tclos t rho) -> is_lam t = true.
Proof. intros H. inversion H; assumption. Qed.

Lemma trbw_pap_ok f args skip : trbw_ok f -> (exists ts, trbws args = Some ts) -> trbw_ok (Tpap f args skip).
Proof.
  intros [tf Htf] [ts Hts]. unfold trbw_ok. rewrite trbw_pap, Hts.
  destruct f as [t rho| |mfix rho i| | | | |]; destruct skip; try (rewrite Htf; eexists; reflexivity).
  - pose proof Htf as E. rewrite trbw_clos in E. destruct (trbws rho) as [es|]; [|discriminate].
    destruct (Nat.ltb (length args) (tnest_arity t)); [eexists; reflexivity|]. rewrite Htf. eexists; reflexivity.
  - pose proof Htf as E. rewrite trbw_fix in E. destruct (trbws rho) as [es|]; [|discriminate].
    destruct (nth_error mfix i) as [d|]; [destruct (_ && _)|]; try (eexists; reflexivity); rewrite Htf; eexists; reflexivity.
Qed.

Fixpoint trbw_total (v : tvalue) (H : twf F dA Ft mr glob v) {struct H} : trbw_ok v
with trbw_atom_total (a : tatom) (H : twf_atom F dA Ft mr glob a) {struct H} : exists u, trbw_atom a = Some u.
Proof.
  - unfold trbw_ok. destruct H as [t rho Hrho _ _ _|f args skip Hf Hargs _|mfix rho i Hrho _ _|og p e th He _ _
                  |r np bt prho fs Hp Hfs _ _ _ _ _|na vA t rho HA HB|a args Ha Hargs].
    + destruct (trbws_ok rho ((fix go l (Hl : Forall (twf F dA Ft mr glob) l) : Forall trbw_ok l :=
          match Hl with Forall_nil => Forall_nil _ | Forall_cons x l Hx Hl' => Forall_cons _ (trbw_total x Hx) (go l Hl') end) rho Hrho))
        as [es Hes].
      exists (dsubst es 0 t). rewrite trbw_clos, Hes. reflexivity.
    + destruct (trbws_ok args ((fix go l (Hl : Forall (twf F dA Ft mr glob) l) : Forall trbw_ok l :=
          match Hl with Forall_nil => Forall_nil _ | Forall_cons x l Hx Hl' => Forall_cons _ (trbw_total x Hx) (go l Hl') end) args Hargs))
        as [ts Hts].
      exact (trbw_pap_ok f args skip (trbw_total f Hf) (ex_intro _ ts Hts)).
    + destruct (trbws_ok rho ((fix go l (Hl : Forall (twf F dA Ft mr glob) l) : Forall trbw_ok l :=
          match Hl with Forall_nil => Forall_nil _ | Forall_cons x l Hx Hl' => Forall_cons _ (trbw_total x Hx) (go l Hl') end) rho Hrho))
        as [es Hes].
      exists (dsubst es 0 (Ifix mfix i)). rewrite trbw_fix, Hes. reflexivity.
    + destruct og as [g|].
      * exists (Iatom g). reflexivity.
      * destruct (trbws_ok e ((fix go l (Hl : Forall (twf F dA Ft mr glob) l) : Forall trbw_ok l :=
          match Hl with Forall_nil => Forall_nil _ | Forall_cons x l Hx Hl' => Forall_cons _ (trbw_total x Hx) (go l Hl') end) e He))
        as [es Hes].
        exists (dsubst es 0 p). rewrite trbw_thunk, Hes. reflexivity.
    + destruct (trbws_ok prho ((fix go l (Hl : Forall (twf F dA Ft mr glob) l) : Forall trbw_ok l :=
          match Hl with Forall_nil => Forall_nil _ | Forall_cons x l Hx Hl' => Forall_cons _ (trbw_total x Hx) (go l Hl') end) prho Hp))
        as [es Hes].
      destruct (trbws_ok fs ((fix go l (Hl : Forall (twf F dA Ft mr glob) l) : Forall trbw_ok l :=
          match Hl with Forall_nil => Forall_nil _ | Forall_cons x l Hx Hl' => Forall_cons _ (trbw_total x Hx) (go l Hl') end) fs Hfs))
        as [ts Hts].
      eexists. rewrite trbw_blk, Hes, Hts. reflexivity.
    + destruct (trbw_total vA HA) as [tA HtA]. pose proof (twf_clos_lam t rho HB) as Hl.
      destruct (trbw_total _ HB) as [tB HtB]. rewrite trbw_prod, HtA, HtB. cbn.
      rewrite trbw_clos in HtB. destruct (trbws rho) as [es|]; [|discriminate]. injection HtB as <-.
      destruct t; try discriminate. rewrite ILStepCalc.dsubst_lam. eexists; reflexivity.
    + destruct (trbw_atom_total a Ha) as [ta Hta].
      destruct (trbws_ok args ((fix go l (Hl : Forall (twf F dA Ft mr glob) l) : Forall trbw_ok l :=
          match Hl with Forall_nil => Forall_nil _ | Forall_cons x l Hx Hl' => Forall_cons _ (trbw_total x Hx) (go l Hl') end) args Hargs))
        as [ts Hts].
      eexists. rewrite trbw_accu, Hta, Hts. reflexivity.
  - destruct H as [g _|r|t rho _ Hc|na d A b rho _ Hrho _ _|r mfix rho i args d Hr Hfx Hargs _ _ _
                  |p v Hv _ _|ci pars pr v brs rho Hv _ _ Hrho _ _|na vA vB Hp].
    + eexists; reflexivity.
    + eexists; reflexivity.
    + exact (trbw_total _ Hc).
    + destruct (trbws_ok rho ((fix go l (Hl : Forall (twf F dA Ft mr glob) l) : Forall trbw_ok l :=
          match Hl with Forall_nil => Forall_nil _ | Forall_cons x l Hx Hl' => Forall_cons _ (trbw_total x Hx) (go l Hl') end) rho Hrho))
        as [es Hes].
      eexists. rewrite trbw_alet, Hes. reflexivity.
    + destruct (trbw_total r Hr) as [tr Htr]. destruct (trbw_total _ Hfx) as [tf Htf].
      destruct (trbws_ok args ((fix go l (Hl : Forall (twf F dA Ft mr glob) l) : Forall trbw_ok l :=
          match Hl with Forall_nil => Forall_nil _ | Forall_cons x l Hx Hl' => Forall_cons _ (trbw_total x Hx) (go l Hl') end) args Hargs))
        as [ts Hts].
      eexists. rewrite trbw_afix, Htr, Htf, Hts. reflexivity.
    + destruct (trbw_total v Hv) as [tv Htv]. eexists. cbn. rewrite Htv. reflexivity.
    + destruct (trbw_total v Hv) as [tv Htv].
      destruct (trbws_ok rho ((fix go l (Hl : Forall (twf F dA Ft mr glob) l) : Forall trbw_ok l :=
          match Hl with Forall_nil => Forall_nil _ | Forall_cons x l Hx Hl' => Forall_cons _ (trbw_total x Hx) (go l Hl') end) rho Hrho))
        as [es Hes].
      eexists. rewrite trbw_aswitch, Htv, Hes. reflexivity.
    + exact (trbw_total _ Hp).
Qed.

End Total.

(** ** The run of a program: halting and soundness *)

Lemma not_thunk w : (forall og th, w <> Tthunk og th) -> is_thunk w = false.
Proof. intros H. destruct w; try reflexivity. exfalso. eapply H. reflexivity. Qed.

Section Run.
Variable P : lazy_prog.
Local Abbreviation F := (lp_F P).
Local Abbreviation mr := (lp_mr P).
Local Abbreviation glob := (lp_glob P).
Local Abbreviation ng := (lp_ng P).
Local Abbreviation code := (lp_code P).

Hypothesis Hscoped : iscoped (gidx_of_nat ng) 0 code = true.
Hypothesis Hgcode : forall g, f_delta F g = true -> strip (lp_gcode P g) = glob g /\ iscoped (gidx_of_nat ng) 0 (lp_gcode P g) = true.
Hypothesis Hbelow : glob_below F glob.

Lemma code_closed : iclosed 0 code = true.
Proof. unfold iscoped in Hscoped. apply andb_prop in Hscoped as [H _]. apply andb_prop in H as [H _]. exact H. Qed.

Lemma code_fix : ifix_ok code = true.
Proof. unfold iscoped in Hscoped. apply andb_prop in Hscoped as [H _]. apply andb_prop in H as [_ H]. exact H. Qed.

Lemma code_atoms : Forall (fun g => gidx_to_nat g < ng) (atoms_of code).
Proof.
  unfold iscoped in Hscoped. apply andb_prop in Hscoped as [_ H]. apply Forall_forall. intros g Hg.
  rewrite forallb_forall in H. apply Nat.ltb_lt. rewrite <- gidx_ltb_of_nat. apply H, Hg.
Qed.

Lemma link_ok n : gtab_ok F (f_delta F) F mr glob (tlink F mr gr_none hk_none (lp_gcode P) ng n).
Proof. apply ILLazySound.tlink_ok; [intros g H; exact H|intros t u H; exact H|intros g H; exact H|]. intros g _ Hd. exact (Hgcode g Hd). Qed.

(** Soundness: an answer of the run is the readback of a forced
    well-formed value reachable from the code in the calculus. *)
Lemma run_sound n raw' : reduce_readback P (reduce_run n P) = Some raw' ->
  exists v u, twf F (f_delta F) F mr glob v /\ is_thunk v = false /\ trbw v = Some u /\ raw' = il_to_tterm (lp_tb P) 0 u /\
    ired (mr_rd mr) glob F (strip code) u /\ iclosed 0 u = true.
Proof.
  unfold reduce_readback, reduce_run. set (v := whnf _ _ gr_none hk_none n _ _ _).
  destruct (is_bot v) eqn:Eb; [discriminate|]. destruct (trbw v) as [u|] eqn:Eu; [|discriminate].
  intros E. injection E as <-.
  destruct (ILLazySound.whnf_sound F (f_delta F) F mr glob (fun t u h => h) n _ code [] (link_ok n) (Forall_nil _) code_closed code_fix
    (ILLazySound.is_bot_false v Eb)) as (Hw & Hnt & Hd).
  destruct (Hd [] tds_nil) as (T & HT & HR).
  destruct (trbw_sound F (f_delta F) F mr glob v T u Hw HT Eu) as [HR' Hc].
  exists v, u. split; [exact Hw|]. split.
  { exact (not_thunk _ Hnt). }
  split; [exact Eu|]. split; [reflexivity|]. split; [|exact Hc].
  eapply ILRed.ired_trans; [|exact HR']. unfold dsubst in HR. rewrite isubst_nil in HR. exact HR.
Qed.

(** Halting: under accessibility of the code for the calculus, some fuel
    answers. *)
Lemma run_halts : Acc (fun u v => cred (mr_rd mr) glob F v u) (dsubst [] 0 code) ->
  exists h, forall n, h <= n -> exists raw', reduce_readback P (reduce_run n P) = Some raw'.
Proof.
  intros HA.
  destruct (ILLazyTermInst.eval_halts_c F (f_delta F) mr (lp_gcode P) glob ng Hgcode Hbelow (fun g H => H) _ HA ng code eq_refl
    code_closed code_fix code_atoms) as [h Hh].
  exists h. intros n Hn.
  destruct (Hh n n Hn Hn) as [Hnb _].
  destruct (ILLazySound.whnf_sound F (f_delta F) F mr glob (fun t u h => h) n _ code [] (link_ok n) (Forall_nil _) code_closed code_fix Hnb)
    as (Hw & _ & _).
  destruct (trbw_total F (f_delta F) F mr glob _ Hw) as [u Hu].
  exists (il_to_tterm (lp_tb P) 0 u). unfold reduce_readback, reduce_run.
  rewrite (ILLazyTerm.is_bot_false _ Hnb), Hu. reflexivity.
Qed.

End Run.
