(* Distributed under the terms of the MIT license. *)
(** * ILLazyTree.v — the lazy evaluator as a fuel-free [lorec] body (WP-U7b, [LAZY_URP_NOFUEL.md] §1.2, §3)

    The eleven functions of [ILLazyMachine]'s evaluator block ([eval],
    [evargs], [evfields], [mkthunk], [mkthunks], [bind_ctx], [apply],
    [grab], [bind_nest], [enter_fix], [grabrec]) as ONE body over the
    [ValueCall.Cev] calls, [ev_body F mr : forall c : evcall, lorec ecall
    eresult (evresult c)], the text copied from [ILLazyMachine.v] §4 with
    [match fuel] removed:
    - a nested call at fuel [n] (inside a call at [S n]) is an [o_rec] of
      the corresponding [Cev F mr (E...)] call; a value-returning nested
      call in tail position is [o_rec c o_ret];
    - [mkthunk]'s suspension [Thunk.delay (fun _ => force_val (eval n G p
      e nil))] is the deferred call [o_lazy LDepth (Cev F mr (Eeval G p e
      nil))] post-mapped by [force_val] (the post-map is convertible,
      [Thunk.force (Thunk.delay g) = g tt]);
    - [Icase]'s field list (a [let] every branch of the prologue needs,
      computing [mkthunks] when the block's parameters must be re-bound)
      is passed to the prologue's continuation [ev_case_tail] (a top-level
      definition: no closure per case step in the extracted code);
    - the clauses that read no fuel ([apply _ v nil = v], [evargs _ nil =
      Some nil], [evfields _ _ 0 = Some acc]) are [o_ret]s, as at every fuel.
    The fuel-0 clauses are [ValueCall.evbot] (U7a; checked here: no change).

    Tree fragments (functions that peel no fuel; NOT calls, used with
    [PartialLazy.orec_bind] by the op bodies):
    - [whnf_t F mr G t env]: [whnf] = [force_val] of an [Eeval] call;
    - [tlink_t F mr gcode ng]: [tlink], the fold over [gidx_seq ng] as a
      structural recursion on the list, each δ slot the deferred call
      [o_lazy LTop (Cev F mr (Eeval G (gcode g) nil nil))] post-mapped by
      [force_val] (the slot's suspension runs at the load fuel).

    ** Shape for the assembly (U7e)
    [ebody c := match c with Cev F mr c => ev_body F mr c | ... end].  The
    equalities below are stated for ANY body [f] with
    [ev_agrees f := forall F mr c, f (Cev F mr c) = ev_body F mr c], and
    the fuel-0 table [ValueCall.ebot]:
    - [ev_depth_eq]: [f_depth f ebot top n (Cev F mr c) = ev_fuelled F mr n c]
      for EVERY [top] (the evaluator makes no [LTop] call);
    - [eval_fuel_eq] ... [grabrec_fuel_eq] (×11): [eval F mr n G t env args
      = f_fuel f ebot N n (Cev F mr (Eeval G t env args))] etc., for every
      [N] and [n]: no shift;
    - [whnf_t_eq]: the fragment at depth [S n] is [whnf F mr n];
    - [tlink_t_eq]: [interp (f_top f ebot N N) r (tlink_t F mr gcode ng) =
      tlink F mr gcode ng N] for every [N] and every [r] (the link with
      load fuel [N]; also at [N = 0], where both sides are [Tbot] slots).

    ARCH-A (packet M merged the former [ILKTree] copy): the body is over
    the calls [ValueCall.Ckev F mr gr hd c] with the readings [gr] and the
    hooks' data [hd]: [kev_body F mr gr hd], the text above plus T1 ([Icase],
    ι not firing) and T2 ([Eapply]'s accumulator row); the two hooks are
    CALLS [ValueCall.Ckhook hd q] (the kernels' outward calls: Rocq's
    [!conv], Lean's [whnf]), whose bodies the assembly gives (ARCH-B).  For
    any body [f] agreeing with [kev_body] ([kev_agrees f]), the depth
    interpretation of a machine call is the fuelled machine at the hooks
    [hk_of f top hd] ([kev_depth_eq]), whose answers at fuel [n] are the
    depth interpretation of the hook calls at [n].  The names above
    ([ev_body], [ev_agrees], [ev_fuelled], [ev_depth_eq], [ev_fuel_eq])
    are the instance at [gr_none] and no hook data ([Cev F mr c = Ckev F mr
    gr_none None c], §4), the engines' until ARCH-B.

    No shift, no one-sided transfer: every equality is literal.  The
    sanity corollary "[ILLazyMono.eval_mono] from (M)" is not provided
    (optional in the U7a interface: (T2)/(T3) are exact, so the verdict
    transfer needs only these equalities); [ILLazyMono] is untouched. *)

From Stdlib Require Import List Arith PArith.
From MetaRocq.Common Require Import BasicAst.
From IL2 Require Import IL ILRed ILMachine Thunk ILLazyMachine.
From MetaRocq.Lazy Require Import PartialLazy PartialLazyFuel.
From MetaRocq.Lazy Require ValueCall.
Import ListNotations.

Set Default Goal Selector "!".
Open Scope bool_scope.

Import ValueCall (evcall, Eeval, Eevargs, Eevfields, Emkthunk, Emkthunks, Ebind_ctx, Eapply, Egrab,
  Ebind_nest, Eenter_fix, Egrabrec, Egeval, evresult, ecall, Cev, Ckev, Ckhook, hkdesc, HKguard, HKwhnf, eresult, ebot, evbot).

(** ** 1. The body *)

Section KBody.
Variable F : flags.
Variable mr : mreadings.
Variable gr : grules.
Variable kd : option hkdesc.

Local Abbreviation call c := (Ckev F mr gr kd c).
Local Abbreviation ocall := (@o_rec ecall eresult _).
(** a tail call: the callee's value is the caller's (WP-U8perf: the
    [o_tail] node, interpreted in tail position; its clauses are those of
    the former [o_rec (Cev F mr c) o_ret]) *)
Local Abbreviation tail c := (@o_tail ecall eresult _ (Ckev F mr gr kd c) eq_refl).

(** The body: [ILLazyMachine.ev_gen] (the evaluator's one text) at the
    call universe [ecall], by [cbv] (the term the former hand-written
    [kev_body] was; its extraction is unchanged).  [kev_case_tail]:
    [Icase]'s prologue after the field list. *)
Definition kev_case_tail : gtab -> list il -> list (aname * option il) -> il -> list tvalue -> list tvalue
    -> list tvalue -> lorec ecall eresult tvalue :=
  Eval cbv beta delta [ev_case_tail_gen] in
  @ev_case_tail_gen (lorec ecall eresult) (fun T c k => @o_rec ecall eresult T (call c) k)
    (fun c => @o_tail ecall eresult (evresult c) (call c) eq_refl).

Definition kev_body : forall c : evcall, lorec ecall eresult (evresult c) :=
  Eval cbv beta delta [ev_gen] in
  @ev_gen F mr gr (lorec ecall eresult) (@o_ret ecall eresult)
    (fun T c k => @o_rec ecall eresult T (call c) k)
    (fun T q k => @o_rec ecall eresult T (Ckhook kd q) k)
    (fun T c k => @o_lazy ecall eresult T LDepth (call c) k)
    (fun c => @o_tail ecall eresult (evresult c) (call c) eq_refl)
    kev_case_tail.

(** ** 2. Tree fragments: [whnf] and the linker *)

(** [whnf]: the forced value of an [Eeval] call. *)
Definition kwhnf_t (G : gtab) (t : il) (env : list tvalue) : lorec ecall eresult tvalue :=
  ocall (call (Eeval G t env nil)) (fun (v : tvalue) => o_ret (force_val v)).

(** [tlink_slot]: a δ slot is the deferred call of its code's weak head at
    the load fuel ([LTop]).  E2-il2: the call is [Egeval G gcode g], which
    reads [gcode g] when it runs (when the slot is first forced), and the
    header is the atom (no code at link). *)
Definition ktlink_slot_t (gcode : gidx -> il) (G : gtab) (g : gidx) {C} (k : tvalue -> lorec ecall eresult C)
  : lorec ecall eresult C :=
  if f_delta F g then
    @o_lazy ecall eresult _ LTop (call (Egeval G gcode g)) (fun (th : Thunk.thunk tvalue) =>
    k (Tthunk (Some g, Iatom g, nil) (Thunk.delay (fun _ => force_val (Thunk.force th)))))
  else k (Taccu (TAid g) nil).

(** [tlink]'s [fold_left] over the slots, as a structural recursion. *)
Fixpoint ktlink_go (gcode : gidx -> il) (gs : list gidx) (G : gtab) {struct gs} : lorec ecall eresult gtab :=
  match gs with
  | nil => o_ret G
  | g :: gs' => ktlink_slot_t gcode G g (fun (v : tvalue) => ktlink_go gcode gs' (gset G g v))
  end.

Definition ktlink_t (gcode : gidx -> il) (ng : nat) : lorec ecall eresult gtab :=
  ktlink_go gcode (gidx_seq ng) PLeaf.

End KBody.

(** ** 3. Literal equalities with [ILLazyMachine] (readings and hook data) *)

(** The fuelled reading of a call is the machine's [run] (packet F; F4
    deleted the dispatcher [kev_fuelled]).  [run_fold] turns a [run] at a
    call back into the machine function of that call ([run_fold_in H]:
    in [H]). *)
Ltac run_fold :=
  rewrite ?geval_def;
  rewrite <- ?eval_def, <- ?evargs_def, <- ?evfields_def, <- ?mkthunk_def, <- ?mkthunks_def,
    <- ?bind_ctx_def, <- ?apply_def, <- ?grab_def, <- ?bind_nest_def, <- ?enter_fix_def, <- ?grabrec_def.

Ltac run_fold_in H :=
  rewrite ?geval_def in H;
  rewrite <- ?eval_def, <- ?evargs_def, <- ?evfields_def, <- ?mkthunk_def, <- ?mkthunks_def,
    <- ?bind_ctx_def, <- ?apply_def, <- ?grab_def, <- ?bind_nest_def, <- ?enter_fix_def, <- ?grabrec_def in H.

Section KEqualities.

Variable f : forall c : ecall, lorec ecall eresult (eresult c).

Definition kev_agrees : Prop := forall F mr gr hd c, f (Ckev F mr gr hd c) = kev_body F mr gr hd c.


(** The hooks a body's hook calls give at each depth. *)
Definition hk_of (top : forall x, eresult x) (hd : option hkdesc) : hooks :=
  {| hk_guard := fun n G ci pars pr sc brs env => f_depth f ebot top n (Ckhook hd (HKguard G ci pars pr sc brs env));
     hk_whnf  := fun n G v => f_depth f ebot top n (Ckhook hd (HKwhnf G v)) |}.

Lemma kev_bot_eq F mr gr hk c : evbot c = run F mr gr hk 0 c.
Proof. rewrite run_def. reflexivity. Qed.

Local Ltac stuck :=
  match goal with
  | |- context [match ?x with _ => _ end] => destruct x
  end.

(** Packet M: the agreement at one instance is enough (the body's calls
    keep [F], [mr], [gr], [hd]).  Packet F: one generic proof, the two
    bodies being the two instances of [ev_gen]. *)
Theorem kev_depth_eq_at F mr gr hd (hfa : forall c, f (Ckev F mr gr hd c) = kev_body F mr gr hd c) top n c :
  f_depth f ebot top n (Ckev F mr gr hd c) = run F mr gr (hk_of top hd) n c.
Proof.
  rewrite run_def. revert c. induction n as [|n IH]; intros c; [reflexivity|].
  rewrite f_depth_S, hfa. cbn [f_depth_ext ev_f].
  destruct c as [G t env args|G l env|G t k env acc|G p e|G ps e|G mask parv cx rf|G v args
                |G fn t rho all skip|G fn t env rest all skip|G fn mfix rho i all skip|G fn d rho all|G gcode g];
    [destruct t| | | | | | | | | | |];
    cbn [interp lsel kev_body mev_body rtab is_Mev hk_tab hk_of hk_guard hk_whnf];
    repeat first
      [ progress rewrite ?IH
      | progress cbn [interp lsel kev_body mev_body rtab is_Mev hk_tab hk_of hk_guard hk_whnf]
      | progress unfold kev_case_tail, mev_case_tail
      | reflexivity
      | stuck ].
Qed.

Hypothesis hf : kev_agrees.

Theorem kev_depth_eq F mr gr hd top n c :
  f_depth f ebot top n (Ckev F mr gr hd c) = run F mr gr (hk_of top hd) n c.
Proof. apply kev_depth_eq_at. intros c'. apply hf. Qed.

Section Fuel.
Variables (F : flags) (mr : mreadings) (gr : grules) (hd : option hkdesc) (N : nat).
Local Abbreviation hkN := (hk_of (f_top f ebot N N) hd).
Local Abbreviation ff n c := (f_fuel f ebot N n (Ckev F mr gr hd c)).

Corollary kev_fuel_eq n c : f_fuel f ebot N n (Ckev F mr gr hd c) = run F mr gr hkN n c.
Proof. apply kev_depth_eq. Qed.

Corollary keval_fuel_eq n G t env args : eval F mr gr hkN n G t env args = ff n (Eeval G t env args).
Proof. exact (eq_sym (kev_fuel_eq n (Eeval G t env args))). Qed.
Corollary kapply_fuel_eq n G v args : apply F mr gr hkN n G v args = ff n (Eapply G v args).
Proof. exact (eq_sym (kev_fuel_eq n (Eapply G v args))). Qed.
Corollary kmkthunk_fuel_eq n G p e : mkthunk F mr gr hkN n G p e = ff n (Emkthunk G p e).
Proof. exact (eq_sym (kev_fuel_eq n (Emkthunk G p e))). Qed.

Corollary kwhnf_fuel_eq n G t env : whnf F mr gr hkN n G t env = force_val (ff n (Eeval G t env nil)).
Proof. unfold whnf. rewrite keval_fuel_eq. reflexivity. Qed.

(** The [LTop] interpretation at the load fuel [N]: the machine at fuel
    [N], its hooks the depth interpretation one [LTop] level below. *)
Lemma f_top_kev_eq c : f_top f ebot N N (Ckev F mr gr hd c) =
  run F mr gr (hk_of (f_top f ebot (pred N) N) hd) N c.
Proof.
  destruct N as [|N']; cbn [f_top pred].
  - apply kev_bot_eq.
  - apply kev_depth_eq.
Qed.

End Fuel.

Lemma kwhnf_t_eq F mr gr hd top n G t env :
  interp top (f_depth f ebot top n) (kwhnf_t F mr gr hd G t env) = whnf F mr gr (hk_of top hd) n G t env.
Proof. cbn [kwhnf_t interp]. rewrite kev_depth_eq. reflexivity. Qed.

Lemma ktlink_go_eq F mr gr hd N r gcode gs G :
  interp (f_top f ebot N N) r (ktlink_go F mr gr hd gcode gs G) =
  fold_left (fun G g => gset G g (tlink_slot F mr gr (hk_of (f_top f ebot (pred N) N) hd) gcode N G g)) gs G.
Proof.
  revert G. induction gs as [|g gs IH]; intros G; cbn [ktlink_go fold_left interp].
  - reflexivity.
  - unfold ktlink_slot_t, tlink_slot. destruct (f_delta F g); cbn [interp lsel].
    + rewrite IH. unfold whnf. rewrite (f_top_kev_eq F mr gr hd N (Egeval G gcode g)), geval_def. reflexivity.
    + apply IH.
Qed.

Theorem ktlink_t_eq F mr gr hd N r gcode ng :
  interp (f_top f ebot N N) r (ktlink_t F mr gr hd gcode ng) = tlink F mr gr (hk_of (f_top f ebot (pred N) N) hd) gcode ng N.
Proof. apply ktlink_go_eq. Qed.

End KEqualities.

(** ** 4. Without readings (packet M): the engines' instance

    [Cev F mr c] is [Ckev F mr gr_none None c] ([ValueCall]); its body is
    [kev_body] at [gr_none] and no hook data, which issues no hook call
    ([sing_fires_none], [quot_pos_none]): its fuelled reading is the
    machine at [gr_none] at any hooks ([none_hk_all]). *)

Abbreviation ev_body := (fun F mr => kev_body F mr gr_none None).
Abbreviation ev_fuelled F mr := (run F mr gr_none hk_none).

Definition ev_agrees (f : forall c : ecall, lorec ecall eresult (eresult c)) : Prop :=
  forall F mr c, f (Cev F mr c) = ev_body F mr c.

Section Equalities.
Variable f : forall c : ecall, lorec ecall eresult (eresult c).
Hypothesis hf : ev_agrees f.

Theorem ev_depth_eq F mr top n c : f_depth f ebot top n (Cev F mr c) = ev_fuelled F mr n c.
Proof. rewrite (kev_depth_eq_at f F mr gr_none None (hf F mr) top n c). apply run_none_hk. Qed.

Corollary ev_fuel_eq F mr N n c : f_fuel f ebot N n (Cev F mr c) = ev_fuelled F mr n c.
Proof. apply ev_depth_eq. Qed.

End Equalities.
