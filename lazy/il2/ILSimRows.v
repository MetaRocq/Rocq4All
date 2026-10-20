(** * ILSimRows.v — one lemma per machine row (M1, agent core)

    For every row of [istep_opt F c]: from the invariant's syntactic
    clauses ([rest_ok]: [hinv], [code_ok], [stk_ok]) and a decoding of the
    state, the next state decodes to an [ired F]-reduct and has the
    syntactic clauses ([step_ok]).  [ILSim.v] dispatches on the code head. *)

From Stdlib Require Import List Arith PArith Lia Relations.
From MetaRocq.Common Require Import BasicAst.
From IL2 Require Import IL ILRed ILMachine ILDecode ILInv ILStepLemmas ILStepCalc.
Import ListNotations.

Set Default Goal Selector "!".
Open Scope bool_scope.

Ltac step_in Hs := unfold istep_opt in Hs;
  cbv beta zeta iota delta [is_stack is_ea is_heap is_accu is_env is_fn is_code ILMachine.rd ILMachine.mr] in Hs.

Ltac inv_ds Hd := inversion Hd; subst; try not_consumer; try not_prologue.

Ltac inv_dk :=
  match goal with H : dk _ _ _ _ (_ :: _) _ _ _ _ _ _ |- _ =>
    inversion H; subst; try (kill_argtail; fail)
  end.

Lemma idrop_length : forall (A : Type) n (l l' : list A), idrop n l = Some l' -> length l' = length l - n.
Proof.
  intros A n; induction n as [|n IH]; intros l l' E; cbn in E.
  - injection E as <-. lia.
  - destruct l as [|x l]; [discriminate|]. apply IH in E. cbn. lia.
Qed.

(** [GRABREC]'s body, as [istep_opt] writes it. *)
Definition grabrec_body (F : flags) (r : nat) (t : il) (k : icont) (s' : istate) : option ioutcome :=
  let h := is_heap s' in
  let stk := is_stack s' in
  let ea := is_ea s' in
  let unfold_it :=
    f_fix F && Nat.leb r ea &&
    match stack_val stk r with Some v => is_ctor h v | None => false end in
  if unfold_it then
    if f_beta F || Nat.eqb (nest_arity t) 0 then
      Some (IRunning (mkistate k (is_accu s') (is_fn s') (is_env s') stk ea h))
    else
      let (lc, h1) := ih_alloc h (Oclos t (is_env s')) in
      match stack_args stk (S ea), idrop (S ea) stk with
      | Some vs, Some rest =>
          let (l, h2) := ih_alloc h1 (Oaccu (Aclos (Vblk lc)) vs) in
          match rest with
          | Sframe code f e n :: tl => Some (IRunning (mkistate code (Vblk l) f e tl n h2))
          | _ => None
          end
      | _, _ => None
      end
  else if Nat.ltb ea r then
    match stack_args stk (S ea), idrop (S ea) stk with
    | Some vs, Some rest =>
        let (l, h') := ih_alloc h (Opap (is_fn s') vs false) in
        match rest with
        | Sframe code f e n :: tl => Some (IRunning (mkistate code (Vblk l) f e tl n h'))
        | _ => None
        end
    | _, _ => None
    end
  else
    match stack_args stk r, idrop r stk with
    | Some firstargs, Some stk1 =>
        let (lf, h1) := ih_alloc h (Opap (is_fn s') firstargs true) in
        match stk1 with
        | Sarg recarg :: stk2 =>
            let e := ea - r in
            match stack_args stk2 e, idrop e stk2 with
            | Some extra, Some stk3 =>
                let (lb, h2) := ih_alloc h1 (Oaccu (Afix recarg (Vblk lf)) extra) in
                match stk3 with
                | Sframe code f en n :: tl => Some (IRunning (mkistate code (Vblk lb) f en tl n h2))
                | _ => None
                end
            | _, _ => None
            end
        | _ => None
        end
    | _, _ => None
    end.

Lemma istep_grabrec : forall F c r t k a fn rho stk ea h,
  istep_opt F c (mkistate (OPgrabrec r t :: k) a fn rho stk ea h) =
  if f_fix F && Nat.leb r ea then
    match stack_val stk r with
    | Some v0 =>
        if il_is_thunk h v0 then
          match il_read_through (il_rt_fuel h) h v0 with
          | Some w =>
              match ireplace r (Sarg w) stk with
              | Some stk' =>
                  if il_is_thunk h w
                  then il_force (mkistate (OPgrabrec r t :: k) a fn rho stk' ea h) w (OPgrabrec r t :: k)
                  else grabrec_body F r t k (mkistate (OPgrabrec r t :: k) a fn rho stk' ea h)
              | None => None
              end
          | None => None
          end
        else grabrec_body F r t k (mkistate (OPgrabrec r t :: k) a fn rho stk ea h)
    | None => None
    end
  else grabrec_body F r t k (mkistate (OPgrabrec r t :: k) a fn rho stk ea h).
Proof. reflexivity. Qed.

Lemma prologue_fix_inv : forall h fn r t k rho, prologue h fn = Some (OPgrabrec r t :: k, rho) ->
  exists l i mfix rho0 d, fn = Vfixc l i /\ ih_get h l = Some (Ofix mfix rho0) /\ nth_error mfix i = Some d /\
    r = fd_rarg d /\ t = fd_body d /\ k = OPgrab t true :: OPeval (nest_body t) :: OPreturn :: nil /\
    rho = fix_comps l (length mfix) ++ rho0.
Proof.
  intros h fn r t k rho Hp. unfold prologue in Hp. destruct fn as [l|l i|]; [| |discriminate].
  - destruct (ih_get h l) as [o|]; [|discriminate]. destruct o; discriminate.
  - destruct (ih_get h l) as [o|] eqn:Eg; [|discriminate]. destruct o as [| |mfix rho0| | | |]; try discriminate.
    destruct (nth_error mfix i) as [d|] eqn:Ed; [|discriminate]. injection Hp; intros; subst.
    exists l, i, mfix, rho0, d. repeat split; auto.
Qed.


Section Rows.
Variables (F : flags) (c : ilconfig) (glob : nat -> il).

Definition rest_ok (s : istate) : Prop :=
  hinv F c glob (is_heap s) /\ code_ok c (is_heap s) (is_code s) (is_fn s) (is_env s) /\ stk_ok c s.

Definition step_ok (s' : istate) (T : il) : Prop :=
  (exists T', dstate (rdc c) glob F c s' T' /\ ired (rdc c) glob F T T') /\ rest_ok s'.

Definition row (s : istate) : Prop :=
  forall T s', rest_ok s -> dstate (rdc c) glob F c s T -> istep_opt F c s = Some (IRunning s') -> step_ok s' T.

Local Abbreviation R := (ired (rdc c) glob F).
Local Abbreviation DS := (dstate (rdc c) glob F c).
Local Abbreviation DK := (dk (rdc c) glob F).
Local Abbreviation DR := (dret (rdc c) glob F).

Lemma step_ok_same : forall s' T, DS s' T -> rest_ok s' -> step_ok s' T.
Proof. intros s' T Hd Hr. split; [exists T; split; [exact Hd|apply ired_refl]|exact Hr]. Qed.

Lemma step_ok_red : forall s' T T', DS s' T' -> R T T' -> rest_ok s' -> step_ok s' T.
Proof. intros s' T T' Hd HR Hr. split; [exists T'; split; assumption|exact Hr]. Qed.

Lemma step_ok_pre : forall s' T T2, R T T2 -> step_ok s' T2 -> step_ok s' T.
Proof.
  intros s' T T2 R1 ((T3 & Hd & R2) & Hr). split; [|exact Hr]. exists T3. split; [exact Hd|eapply ired_trans; eauto].
Qed.

(** *** The syntactic clauses of a state whose code is a [wfc] code *)

Lemma stk_ok_wfc : forall k a fn rho stk ea h, wfc c (length rho) k -> stack_ok c h stk ->
  stk_ok c (mkistate k a fn rho stk ea h).
Proof.
  intros k a fn rho stk ea h Hw Hs. unfold stk_ok; cbn.
  destruct k as [|op k]; [exact Hs|]. destruct op; try exact Hs. inversion Hw.
Qed.

Lemma rest_wfc : forall k a fn rho stk ea h, hinv F c glob h -> wfc c (length rho) k -> stack_ok c h stk ->
  rest_ok (mkistate k a fn rho stk ea h).
Proof.
  intros k a fn rho stk ea h Hi Hw Hs. split; [exact Hi|]. split; [apply wfc_code_ok; exact Hw|].
  apply stk_ok_wfc; assumption.
Qed.

(** A frame popped: its code and environment are the new registers. *)
Lemma rest_pop : forall h code f e n tl a, hinv F c glob h -> stack_ok c h (Sframe code f e n :: tl) ->
  rest_ok (mkistate code a f e tl n h).
Proof.
  intros h code f e n tl a Hi Hs. cbn in Hs.
  destruct Hs as [(Hb & Ht)|(-> & -> & -> & Hb)].
  - apply rest_wfc; assumption.
  - split; [exact Hi|]. split; [exact I|]. exact Hb.
Qed.

(** The head operation of a [wfc] code, read from [code_ok]/[stk_ok]. *)
Definition plain_op (op : iop) : Prop :=
  match op with
  | OPgrab _ _ | OPgrabrec _ _ | OPrestart | OPaccumulate | OPupdate => False
  | _ => True
  end.

Lemma rest_plain : forall op k a fn rho stk ea h, rest_ok (mkistate (op :: k) a fn rho stk ea h) -> plain_op op ->
  hinv F c glob h /\ wfc c (length rho) (op :: k) /\ stack_ok c h stk.
Proof.
  intros op k a fn rho stk ea h (Hi & Hc & Hs) Hp. unfold code_ok, stk_ok in *; cbn in *.
  destruct op; try contradiction; auto.
Qed.

Lemma rest_mono_heap : forall k a fn rho stk ea h h' a', heap_le h h' -> hinv F c glob h' ->
  code_ok c h k fn rho -> stk_ok c (mkistate k a fn rho stk ea h) -> rest_ok (mkistate k a' fn rho stk ea h').
Proof.
  intros k a fn rho stk ea h h' a' Hle Hi Hc Hs. split; [exact Hi|]. split; [cbn; eapply code_ok_mono; eauto|].
  unfold stk_ok in *; cbn in *. destruct k as [|op k]; [eapply stack_ok_mono; eauto|].
  destruct op; try (eapply stack_ok_mono; eauto; fail). eapply below_upd_mono; eauto.
Qed.


(** ** Register moves *)

Lemma row_access : forall i k a fn rho stk ea h, row (mkistate (OPaccess i :: k) a fn rho stk ea h).
Proof.
  intros i k a fn rho stk ea h T s' Hr Hd Hs. inv_ds Hd.
  destruct (rest_plain _ _ _ _ _ _ _ _ Hr I) as (Hi & Hw & Hst). inversion Hw; subst.
  step_in Hs. match goal with E : inth i rho = Some _ |- _ => rewrite E in Hs end. injection Hs as <-.
  apply step_ok_same; [eapply ds_value; eauto|apply rest_wfc; assumption].
Qed.

Lemma row_global : forall g k a fn rho stk ea h, row (mkistate (OPgetglobal g :: k) a fn rho stk ea h).
Proof.
  intros g k a fn rho stk ea h T s' Hr Hd Hs. inv_ds Hd.
  destruct (rest_plain _ _ _ _ _ _ _ _ Hr I) as (Hi & Hw & Hst). inversion Hw; subst.
  step_in Hs. destruct (inth g (ic_globals c)) as [v|] eqn:E; [|discriminate]. injection Hs as <-.
  apply step_ok_same; [|apply rest_wfc; assumption].
  eapply ds_value; [|eassumption].
  destruct Hi as (Hwf & Hg & Hh). rewrite inth_nth_error in E.
  assert (Hlt : g < ng c) by (unfold ng; apply nth_error_Some; congruence).
  destruct (gl_slot _ _ _ _ Hg g Hlt) as (l & Hl). unfold gslot in Hl. rewrite E in Hl. injection Hl as ->.
  destruct (gl_obj _ _ _ _ Hg g l ltac:(unfold gslot; exact E)) as [(_ & ov & p & Eo & _)|(_ & Eo)].
  - eapply dv_gthunk. exact Eo.
  - change (Iatom g) with (mkIApps (Iatom g) []). eapply dv_accu; [exact Eo|constructor|constructor].
Qed.

Lemma row_unbind : forall n k a fn rho stk ea h, row (mkistate (OPunbind n :: k) a fn rho stk ea h).
Proof.
  intros n k a fn rho stk ea h T s' Hr Hd Hs. inv_ds Hd. inv_dk.
  destruct (rest_plain _ _ _ _ _ _ _ _ Hr I) as (Hi & Hw & Hst). inversion Hw; subst.
  step_in Hs. match goal with E : idrop n rho = Some _ |- _ => rewrite E in Hs end. injection Hs as <-.
  apply step_ok_same; [eapply ds_value; eauto|].
  apply rest_wfc; [assumption| |assumption].
  match goal with E : idrop n rho = Some ?r |- _ => rewrite (idrop_length _ _ _ _ E) end. assumption.
Qed.

Lemma row_pushret : forall k' k a fn rho stk ea h, row (mkistate (OPpushretaddr k' :: k) a fn rho stk ea h).
Proof.
  intros k' k a fn rho stk ea h T s' Hr Hd Hs.
  destruct (rest_plain _ _ _ _ _ _ _ _ Hr I) as (Hi & Hw & Hst). inversion Hw; subst.
  step_in Hs. injection Hs as <-.
  assert (Hr' : rest_ok (mkistate k a fn rho (Sframe k' fn rho ea :: stk) 0 h)).
  { apply rest_wfc; [assumption|assumption|]. cbn. left. split; assumption. }
  inv_ds Hd.
  - apply step_ok_same; assumption.
  - inv_dk. apply step_ok_same; [eapply ds_value; eauto|exact Hr'].
Qed.

(** ** Allocations *)

Lemma row_closure : forall t k a fn rho stk ea h, row (mkistate (OPclosure t :: k) a fn rho stk ea h).
Proof.
  intros t k a fn rho stk ea h T s' Hr Hd Hs.
  destruct (rest_plain _ _ _ _ _ _ _ _ Hr I) as (Hi & Hw & Hst). inversion Hw; subst.
  step_in Hs. destruct (ih_alloc h (Oclos t rho)) as [l h'] eqn:Ea. injection Hs as <-.
  destruct (hinv_alloc F c glob h _ l h' Hi Ea) as (Hi' & Hle & Hl & _).
  { split; [split; assumption|]. split; intros; discriminate. }
  assert (Hr' : rest_ok (mkistate k (Vblk l) fn rho stk ea h')).
  { apply rest_wfc; [assumption|assumption|]. eapply stack_ok_mono; eauto. }
  inv_ds Hd.
  - apply step_ok_same; [|exact Hr']. eapply ds_value.
    + eapply dv_clos; eauto. eapply dvals_mono; eauto.
    + eapply dk_mono1; eauto.
  - apply step_ok_same; [|exact Hr']. eapply ds_prod_push; eauto.
    + match goal with E : dsubst ?es 0 t = _ |- _ => rewrite <- E end.
      eapply dv_clos; eauto. eapply dvals_mono; eauto.
    + eapply dvals_mono; eauto.
    + eapply dk_mono1; eauto.
Qed.

Lemma row_closurerec : forall mfix i k a fn rho stk ea h, row (mkistate (OPclosurerec mfix i :: k) a fn rho stk ea h).
Proof.
  intros mfix i k a fn rho stk ea h T s' Hr Hd Hs. inv_ds Hd.
  destruct (rest_plain _ _ _ _ _ _ _ _ Hr I) as (Hi & Hw & Hst). inversion Hw; subst.
  step_in Hs. destruct (ih_alloc h (Ofix mfix rho)) as [l h'] eqn:Ea. injection Hs as <-.
  destruct (hinv_alloc F c glob h _ l h' Hi Ea) as (Hi' & Hle & Hl & _).
  { split; [cbn; eapply cwf_fix_any; eauto; lia|]. split; intros; discriminate. }
  apply step_ok_same.
  - eapply ds_value; [eapply dv_fix; eauto; eapply dvals_mono; eauto|eapply dk_mono1; eauto].
  - apply rest_wfc; [assumption|assumption|]. eapply stack_ok_mono; eauto.
Qed.

Lemma row_ctor : forall r k a fn rho stk ea h, row (mkistate (OPctor r :: k) a fn rho stk ea h).
Proof.
  intros r k a fn rho stk ea h T s' Hr Hd Hs. inv_ds Hd.
  destruct (rest_plain _ _ _ _ _ _ _ _ Hr I) as (Hi & Hw & Hst). inversion Hw; subst.
  step_in Hs. destruct (ih_alloc h (Oaccu (Actor r) [])) as [l h'] eqn:Ea. injection Hs as <-.
  destruct (hinv_alloc F c glob h _ l h' Hi Ea) as (Hi' & Hle & Hl & _).
  { split; [exact I|]. split; intros; discriminate. }
  apply step_ok_same.
  - eapply ds_value; [|eapply dk_mono1; eauto]. change (Ictor r) with (mkIApps (Ictor r) []).
    eapply dv_accu; [exact Hl|constructor|constructor].
  - apply rest_wfc; [assumption|assumption|]. eapply stack_ok_mono; eauto.
Qed.

Lemma row_lazy : forall p k a fn rho stk ea h, row (mkistate (OPlazy p :: k) a fn rho stk ea h).
Proof.
  intros p k a fn rho stk ea h T s' Hr Hd Hs. inv_ds Hd.
  destruct (rest_plain _ _ _ _ _ _ _ _ Hr I) as (Hi & Hw & Hst). inversion Hw; subst.
  step_in Hs. destruct (ih_alloc h (Othunk None None p rho)) as [l h'] eqn:Ea. injection Hs as <-.
  match goal with Hes : dvals h rho ?es |- _ =>
    destruct (alloc_thunk F c glob h p rho es l h' Hi ltac:(assumption) Hes Ea) as (Hi' & Hle & Hl) end.
  apply step_ok_same.
  - eapply ds_value; [exact Hl|eapply dk_mono1; eauto].
  - apply rest_wfc; [assumption|assumption|]. eapply stack_ok_mono; eauto.
Qed.

Lemma row_makeswitch : forall ci pars pr brs k a fn rho stk ea h,
  row (mkistate (OPmakeswitch ci pars pr brs :: k) a fn rho stk ea h).
Proof.
  intros ci pars pr brs k a fn rho stk ea h T s' Hr Hd Hs. inv_ds Hd. inv_dk.
  destruct (rest_plain _ _ _ _ _ _ _ _ Hr I) as (Hi & Hw & Hst). inversion Hw; subst.
  step_in Hs. destruct (ih_alloc h (Oaccu (Aswitch ci pars pr a brs rho) [])) as [l h'] eqn:Ea. injection Hs as <-.
  destruct (hinv_alloc F c glob h _ l h' Hi Ea) as (Hi' & Hle & Hl & _).
  { split; [assumption|]. split; intros; discriminate. }
  apply step_ok_same.
  - eapply ds_value; [|eapply dk_mono1; eauto].
    match goal with |- dval _ _ (switch_term ?es _ _ _ ?tv _) =>
      change (switch_term es ci pars pr tv brs) with (mkIApps (switch_term es ci pars pr tv brs) []) end.
    eapply dv_accu; [exact Hl| |constructor]. eapply da_switch; [eapply dval_mono1; eauto|eapply dvals_mono; eauto|assumption].
  - apply rest_wfc; [assumption|assumption|]. eapply stack_ok_mono; eauto.
Qed.

(** ** Constructors, products, argument runs *)

Lemma row_makeblock : forall r pars sz k a fn rho stk ea h, row (mkistate (OPmakeblock r pars sz :: k) a fn rho stk ea h).
Proof.
  intros r pars sz k a fn rho stk ea h T s' Hr Hd Hs.
  destruct (rest_plain _ _ _ _ _ _ _ _ Hr I) as (Hi & Hw & Hst). inversion Hw; subst.
  inv_ds Hd.
  - (* no field *)
    step_in Hs. cbn [Nat.eqb] in Hs. destruct (ih_alloc h (Oblock r pars rho [])) as [l h'] eqn:Ea. injection Hs as <-.
    destruct (hinv_alloc F c glob h _ l h' Hi Ea) as (Hi' & Hle & Hl & _).
    { split; [assumption|]. split; intros; discriminate. }
    apply step_ok_same.
    + match goal with Hes : dvals h rho ?es |- _ =>
        assert (Hv : dval h' (Vblk l) (mkIApps (Ictor r) (map (dsubst es 0) pars)))
          by (rewrite <- (app_nil_r (map (dsubst es 0) pars));
              eapply dv_blk; [exact Hl|eapply dvals_mono; eauto|assumption|constructor]) end.
      eapply ds_value; [exact Hv|eapply dk_mono1; eauto].
    + apply rest_wfc; [assumption|assumption|]. eapply stack_ok_mono; eauto.
  - match goal with H : dk _ _ _ _ (OPmakeblock _ _ _ :: _) _ _ _ _ _ _ |- _ => inversion H; subst end;
      kill_argtail. injection Etail; intros; subst; cbn [length Nat.add] in *.
    step_in Hs. cbn [Nat.eqb length Nat.sub] in Hs. rewrite Nat.sub_0_r in Hs.
    rewrite stack_args_map, idrop_map in Hs.
    destruct (ih_alloc h (Oblock r pars rho (a :: vs))) as [l h'] eqn:Ea. injection Hs as <-.
    destruct (hinv_alloc F c glob h _ l h' Hi Ea) as (Hi' & Hle & Hl & _).
    { split; [assumption|]. split; intros; discriminate. }
    apply step_ok_same.
    + eapply ds_value; [|eapply dk_mono1; eauto]. unfold operands. cbn [map List.rev app].
      eapply dv_blk; [exact Hl|eapply dvals_mono; eauto|assumption|].
      constructor; [eapply dval_mono1; eauto|eapply dvals_mono; eauto].
    + apply rest_wfc; [assumption|assumption|]. apply (stack_ok_mono c h h' _ Hle). apply stack_ok_args in Hst. exact Hst.
Qed.

Lemma row_pusharg : forall k a fn rho stk ea h, row (mkistate (OPpusharg :: k) a fn rho stk ea h).
Proof.
  intros k a fn rho stk ea h T s' Hr Hd Hs.
  destruct (rest_plain _ _ _ _ _ _ _ _ Hr I) as (Hi & Hw & Hst).
  assert (Hwk : wfc c (length rho) k) by (inversion Hw; subst; assumption). clear Hw.
  step_in Hs. injection Hs as <-.
  assert (Hr' : rest_ok (mkistate k a fn rho (Sarg a :: stk) ea h)) by (apply rest_wfc; assumption).
  inv_ds Hd.
  - match goal with Hk : dk _ _ _ _ (OPpusharg :: _) _ _ _ _ _ _ |- _ => inversion Hk; subst end;
      kill_argtail; injection Etail; intros; subst;
      match goal with Hp : Forall _ (_ :: _) |- _ => inversion Hp; subst end;
      (apply step_ok_same; [|exact Hr']);
      (eapply ds_eval; [eassumption|eassumption|]);
      change (Sarg a :: map Sarg ?vs ++ ?st) with (map Sarg (a :: vs) ++ st).
    + eapply dk_mkblock; [eassumption|eassumption|eassumption|constructor; eassumption|cbn; lia|].
      rewrite <- operands_push. eassumption.
    + eapply dk_applyn; [eassumption|eassumption|constructor; eassumption|cbn; lia|lia|].
      rewrite <- operands_push. eassumption.
    + eapply dk_apply; [eassumption|eassumption|constructor; eassumption|cbn; lia|lia|].
      rewrite <- operands_push. eassumption.
    + eapply dk_appterm; [eassumption|eassumption|constructor; eassumption|cbn; lia|lia|].
      rewrite <- operands_push. eassumption.
  - apply step_ok_same; [|exact Hr'].
    eapply ds_eval; [eassumption|eassumption|]. eapply dk_prod; eauto.
Qed.

Lemma row_makeprod : forall na k a fn rho stk ea h, row (mkistate (OPmakeprod na :: k) a fn rho stk ea h).
Proof.
  intros na k a fn rho stk ea h T s' Hr Hd Hs. inv_ds Hd. inv_dk.
  destruct (rest_plain _ _ _ _ _ _ _ _ Hr I) as (Hi & Hw & Hst). inversion Hw; subst.
  step_in Hs. destruct (ih_alloc h (Oprod na a (Vblk lB))) as [l h'] eqn:Ea. injection Hs as <-.
  pose proof (ih_alloc_le h _ l h' (wfh_fresh _ _ _ _ (proj1 Hi)) Ea) as Hle0.
  destruct (hinv_alloc F c glob h _ l h' Hi Ea) as (Hi' & Hle & Hl & _).
  { split; [|split; intros; discriminate]. cbn. do 3 eexists. split; [reflexivity|].
    eapply heap_le_nonthunk; eauto. intros; discriminate. }
  apply step_ok_same.
  - eapply ds_value; [|eapply dk_mono1; eauto]. eapply dv_prod; [exact Hl|eapply dval_mono1; eauto|eapply dval_mono1; eauto].
  - apply rest_wfc; [assumption|assumption|]. eapply stack_ok_mono; eauto.
Qed.

(** ζ: the flag was tested at [OPeval (Ilet …)] and is recorded by [dk_let]. *)
Lemma row_letbind : forall na A k a fn rho stk ea h, row (mkistate (OPletbind na A :: k) a fn rho stk ea h).
Proof.
  intros na A k a fn rho stk ea h T s' Hr Hd Hs. inv_ds Hd. inv_dk.
  match goal with Hz0 : f_zeta F = true |- _ => rename Hz0 into Hz end.
  destruct (rest_plain _ _ _ _ _ _ _ _ Hr I) as (Hi & Hw & Hst). inversion Hw; subst.
  step_in Hs. injection Hs as <-.
  match goal with Hv0 : dval h a ?ta, Hes0 : dvals h rho ?es, Hk0 : dk _ _ _ _ ?k0 _ _ _ _ (Ilet _ _ _ _) _ |- _ =>
    rename Hv0 into Hv; rename Hes0 into Hes; rename Hk0 into Hk end.
  pose proof (dvals_length _ _ _ Hes) as Hl.
  assert (Hred : R (Ilet na ta (dsubst es 0 A) (dsubst es 1 b)) (dsubst (ta :: es) 0 b)).
  { apply ired_step. apply cr_head.
    - replace (dsubst (ta :: es) 0 b) with (isubst [ta] 0 (dsubst es 1 b)).
      + apply ih_zeta. exact Hz.
      + unfold dsubst. rewrite (isubst_compose0 _ [ta] es (dvals_closed _ _ _ Hes)). reflexivity.
    - cbn [iclosed]. rewrite (dval_closed1 _ _ _ Hv).
      rewrite (dsubst_closed es 0 A (dvals_closed _ _ _ Hes)) by (rewrite Nat.add_0_r, <- Hl; assumption).
      rewrite (dsubst_closed es 1 b (dvals_closed _ _ _ Hes)) by (rewrite <- Hl; replace (length rho + 1) with (S (length rho)) by lia; assumption).
      reflexivity. }
  destruct (dk_red_star _ _ _ _ _ _ _ _ _ _ _ _ Hk Hred) as (T' & Hk' & HT).
  eapply step_ok_red; [|exact HT|].
  - eapply ds_eval; [constructor; eassumption|cbn; assumption|]. eapply dk_unbind; [reflexivity|exact Hk'].
  - apply rest_wfc; [assumption| |exact Hst]. cbn. assumption.
Qed.

(** ** Forcing: the read-through and the two-frame update *)

Lemma read_through_sound : forall n h v tv w, hinv F c glob h -> dval h v tv ->
  il_read_through n h v = Some w -> exists tw, dval h w tw /\ R tv tw.
Proof.
  induction n as [|n IH]; intros h v tv w Hi Hv Hr; cbn in Hr; [discriminate|].
  destruct v as [l|l i|]; try (injection Hr as <-; exists tv; split; [assumption|apply ired_refl]).
  destruct (ih_get h l) as [o|] eqn:Eg; try (injection Hr as <-; exists tv; split; [assumption|apply ired_refl]).
  destruct o as [| | |tg [x|] p rho| | |]; try (injection Hr as <-; exists tv; split; [assumption|apply ired_refl]).
  destruct (wfh_ev _ _ _ _ (proj1 Hi) _ _ _ _ _ Eg) as (Tl & tx & H1 & H2 & H3).
  rewrite (dval_fun _ _ _ _ Hv H1).
  destruct (IH h _ _ w Hi H2 Hr) as (tw & Hw' & HR'). exists tw; split; [assumption|eapply ired_trans; eauto].
Qed.

Lemma read_through_end : forall n h v w l, il_read_through n h v = Some w -> w = Vblk l ->
  forall tg x p rho, ih_get h l <> Some (Othunk tg (Some x) p rho).
Proof.
  induction n as [|n IH]; intros h v w l Hr Ew tg x p rho Eg; cbn in Hr; [discriminate|].
  destruct v as [l0|l0 i|]; try (injection Hr as <-; subst; discriminate).
  destruct (ih_get h l0) as [o|] eqn:Eg0; try (injection Hr as <-; subst; injection Ew as ->; congruence).
  destruct o as [| | |tg0 [x0|] p0 rho0| | |];
    try (injection Hr as <-; subst; injection Ew as ->; congruence).
  eapply IH; eauto.
Qed.

Lemma read_through_fix : forall n h w, (forall l tg x p rho, w = Vblk l -> ih_get h l <> Some (Othunk tg (Some x) p rho)) ->
  il_read_through (S n) h w = Some w.
Proof.
  intros n h w H. cbn. destruct w as [l|l i|]; try reflexivity.
  destruct (ih_get h l) as [o|] eqn:Eg; try reflexivity.
  destruct o as [| | |tg [x|] p rho| | |]; try reflexivity. exfalso; eapply H; eauto.
Qed.

Lemma rest_accu : forall k a a' fn rho stk ea h, rest_ok (mkistate k a fn rho stk ea h) ->
  rest_ok (mkistate k a' fn rho stk ea h).
Proof. intros. exact H. Qed.

(** The whole of [il_force], for any resume code whose continuation receives the forced value. *)
Lemma force_ok : forall code a fn rho stk ea h v tv resume T s',
  hinv F c glob h -> dval h v tv -> DK h resume fn rho stk ea tv T ->
  (forall w, il_read_through (il_rt_fuel h) h v = Some w -> below_upd c h w (Sframe resume fn rho ea :: stk)) ->
  rest_ok (mkistate resume a fn rho stk ea h) ->
  il_force (mkistate code a fn rho stk ea h) v resume = Some (IRunning s') -> step_ok s' T.
Proof.
  intros code a fn rho stk ea h v tv resume T s' Hi Hv Hk Hb Hr Hf.
  unfold il_force in Hf. cbn [is_heap is_fn is_env is_stack is_ea] in Hf.
  destruct (il_read_through (il_rt_fuel h) h v) as [w|] eqn:Er; [|discriminate].
  destruct (read_through_sound _ _ _ _ _ Hi Hv Er) as (tw & Hw & HR).
  destruct (dk_red_star _ _ _ _ _ _ _ _ _ _ _ _ Hk HR) as (T2 & Hk2 & HT2).
  apply (step_ok_pre _ _ T2 HT2).
  assert (Hresume : step_ok (mkistate resume w fn rho stk ea h) T2).
  { apply step_ok_same; [eapply ds_value; eauto|apply rest_accu with (a := a); exact Hr]. }
  destruct (deref h w) as [o|] eqn:Ed; [|injection Hf as <-; exact Hresume].
  destruct o as [| | |tg [x|] p rho0| | |]; try (injection Hf as <-; exact Hresume); [discriminate|].
  injection Hf as <-.
  destruct (deref_nonfix _ _ _ _ Ed Hw ltac:(discriminate)) as (l & -> & Eg).
  destruct Hi as (Hwf & Hg & Hh) eqn:Hi'. pose proof (Hh _ _ Eg) as Hp. cbn in Hp.
  assert (Hrest : rest_ok (mkistate (OPeval p :: OPreturn :: nil) (Vblk l) Vdummy rho0
                    (Sframe (OPupdate :: nil) (Vblk l) nil 0 :: Sframe resume fn rho ea :: stk) 0 h)).
  { split; [exact Hi|]. split; [cbn; constructor; [exact Hp|constructor]|].
    unfold stk_ok; cbn. right. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    exact (Hb _ eq_refl). }
  destruct tg as [g|].
  - (* a global thunk: δ fires *)
    pose proof (dval_gthunk_inv _ _ _ _ _ _ _ Eg Hw) as Etw. subst tw.
    pose proof (gl_tag _ _ _ _ Hg _ _ _ _ _ Eg) as Hsl.
    destruct (gl_obj _ _ _ _ Hg _ _ Hsl) as [(Hd & ov & p' & Eo & Ep)|(_ & Eo)]; [|congruence].
    rewrite Eg in Eo. injection Eo as <- <- ->.
    assert (Hdel : R (Iatom g) (dsubst [] 0 p)).
    { unfold dsubst. rewrite isubst_nil, Ep. apply ired_step. apply cr_head; [apply ih_delta; exact Hd|reflexivity]. }
    destruct (dk_red_star _ _ _ _ _ _ _ _ _ _ _ _ Hk2 Hdel) as (T3 & Hk3 & HT3).
    eapply step_ok_red; [|exact HT3|exact Hrest].
    eapply ds_eval; [constructor|exact (cwf_iclosed c _ _ Hp)|].
    apply dk_return. apply dret_zero. eapply dk_update; [exact Eg|exact Hw|exact Hdel|].
    apply dret_zero. exact Hk3.
  - destruct (dval_thunk_inv _ _ _ _ _ _ Eg Hw) as (es & -> & Hes & Hcl).
    apply step_ok_same; [|exact Hrest].
    eapply ds_eval; [exact Hes|exact Hcl|].
    apply dk_return. apply dret_zero. eapply dk_update; [exact Eg|exact Hw|apply ired_refl|].
    apply dret_zero. exact Hk2.
Qed.

Lemma row_update : forall k a fn rho stk ea h, row (mkistate (OPupdate :: k) a fn rho stk ea h).
Proof.
  intros k a fn rho stk ea h T s' Hr Hd Hs. inv_ds Hd. inv_dk.
  destruct Hr as (Hi & _ & Hst). unfold stk_ok in Hst; cbn in Hst, Hi.
  match goal with D : dret _ _ _ _ _ 0 _ _ |- _ =>
    destruct (dret_frame0 _ _ _ _ _ _ _ D) as (code & f & e & n & tl & -> & Hk) end.
  step_in Hs. match goal with G : ih_get h ?l = Some (Othunk _ _ _ _) |- _ => rewrite G in Hs end.
  injection Hs as <-.
  match goal with G : ih_get h ?l = Some (Othunk ?tg ?ov ?p ?e0), HTl : dval h (Vblk ?l) ?Tl,
                  HR : ILDecode.R _ _ _ ?Tl ?t, Hv : dval h a ?t |- _ =>
    destruct (hinv_update F c glob h l tg ov p e0 a Hi G ltac:(exists Tl, t; auto)) as (Hi' & Hle) end.
  apply step_ok_same; [eapply ds_value; [eapply dval_mono1; eauto|eapply dk_mono1; eauto]|].
  destruct Hst as [Hst|(Hrf & Hsl & Hst)].
  - apply rest_pop; [exact Hi'|]. eapply stack_ok_mono; eauto.
  - split; [exact Hi'|]. split; [cbn; eapply code_ok_mono; [eauto|apply Hrf]|].
    destruct Hrf as ((r & t0 & k0 & -> & _) & _). unfold stk_ok; cbn. eapply stack_ok_mono; eauto.
Qed.

Lemma row_force : forall k a fn rho stk ea h, row (mkistate (OPforce :: k) a fn rho stk ea h).
Proof.
  intros k a fn rho stk ea h T s' Hr Hd Hs. inv_ds Hd. inv_dk.
  destruct (rest_plain _ _ _ _ _ _ _ _ Hr I) as (Hi & Hw & Hst). inversion Hw; subst.
  step_in Hs. destruct (il_is_thunk h a).
  - eapply force_ok; [exact Hi|eassumption|eassumption| |apply rest_wfc; assumption|exact Hs].
    intros w _. left. cbn. left. split; assumption.
  - injection Hs as <-. apply step_ok_same; [eapply ds_value; eauto|apply rest_wfc; assumption].
Qed.

(** ** Entering a value *)

Lemma prologue_code_ok : forall h v code rho, hwf c h -> prologue h v = Some (code, rho) ->
  code_ok c h code v rho /\ (forall k', code <> OPupdate :: k').
Proof.
  intros h v code rho Hh Hp. unfold prologue in Hp.
  destruct v as [l|l i|]; [| |discriminate].
  - destruct (ih_get h l) as [o|] eqn:Eg; [|discriminate]. pose proof (Hh _ _ Eg) as Ho.
    destruct o; try discriminate; injection Hp as <- <-; (split; [|intros k' E; discriminate]); cbn; auto.
    destruct Ho as (Hl & Hc). split; [left; do 2 eexists; split; [reflexivity|exact Eg]|]. split; [reflexivity|].
    split; [exact Hc|]. apply cwf_nest. exact Hc.
  - destruct (ih_get h l) as [o|] eqn:Eg; [|discriminate]. pose proof (Hh _ _ Eg) as Ho.
    destruct o as [| |mfix rho0| | | |]; try discriminate.
    destruct (nth_error mfix i) as [d|] eqn:Ed; [|discriminate]. injection Hp as <- <-.
    split; [|intros k' E; discriminate]. cbn in Ho.
    assert (Hb : cwf c (length (fix_comps l (length mfix) ++ rho0)) (fd_body d)).
    { rewrite length_app. unfold fix_comps. rewrite length_map, length_seq. eapply cwf_fix_body; eauto. }
    cbn. split; [right; exists l, i, mfix, rho0, d; auto|].
    split; [exists l, i, mfix, rho0, d; auto|]. split; [reflexivity|]. split; [exact Hb|]. apply cwf_nest. exact Hb.
Qed.

Lemma enter_ok : forall h f tf code rho a vs ts stk' ea T,
  prologue h f = Some (code, rho) -> dval h f tf -> dvals h vs ts ->
  length vs = S ea -> DR h stk' 0 (mkIApps tf ts) T ->
  DS (mkistate code a f rho (map Sarg vs ++ stk') ea h) T.
Proof.
  intros h f tf code rho a vs ts stk' ea T Hp Hf Hvs Hl Hr.
  destruct (prologue_shape _ _ _ _ Hp) as [(t & ->)|[->|[->|(r & t & ->)]]].
  - unfold prologue in Hp. destruct f as [l|l i|]; [| |discriminate].
    + destruct (ih_get h l) as [o|] eqn:Eg; [|discriminate].
      destruct o; try discriminate. injection Hp; intros; subst.
      destruct (dval_clos_inv _ _ _ _ _ Eg Hf) as (es & -> & Hes & Hcl & Hlam).
      destruct (le_lt_dec (nest_arity t) (S ea)) as [Hle|Hlt].
      * eapply ds_grab; eauto.
      * eapply ds_grab_partial; eauto. discriminate.
    + destruct (ih_get h l) as [o|]; [|discriminate]. destruct o; try discriminate.
      destruct (nth_error _ i); discriminate.
  - eapply ds_enter; eauto; intros; discriminate.
  - eapply ds_enter; eauto; intros; discriminate.
  - eapply ds_enter; eauto; intros; discriminate.
Qed.

Lemma enter_step : forall v tv vs ts stk' ea h T s', hinv F c glob h -> stack_ok c h stk' ->
  dval h v tv -> dvals h vs ts -> length vs = S ea -> DR h stk' 0 (mkIApps tv ts) T ->
  ienter v (map Sarg vs ++ stk') ea h = Some (IRunning s') -> step_ok s' T.
Proof.
  intros v tv vs ts stk' ea h T s' Hi Hst Hv Hvs Hl Hr He.
  unfold ienter in He. destruct (prologue h v) as [[code rho]|] eqn:Hp; [|discriminate].
  injection He as <-. apply step_ok_same; [eapply enter_ok; eauto|].
  destruct (prologue_code_ok _ _ _ _ (proj2 (proj2 Hi)) Hp) as (Hc & Hn).
  split; [exact Hi|]. split; [exact Hc|]. unfold stk_ok; cbn.
  destruct code as [|op k]; [apply stack_ok_args; exact Hst|].
  destruct op; try (apply stack_ok_args; exact Hst). exfalso; eapply Hn; reflexivity.
Qed.

(** ** Calls and returns *)

Lemma row_apply : forall n k a fn rho stk ea h, row (mkistate (OPapply n :: k) a fn rho stk ea h).
Proof.
  intros n k a fn rho stk ea h T s' Hr Hd Hs. inv_ds Hd. inv_dk. kill_argtail.
  injection Etail; intros; subst. cbn [length Nat.add] in *.
  destruct (rest_plain _ _ _ _ _ _ _ _ Hr I) as (Hi & Hw & Hst).
  step_in Hs. destruct (il_is_thunk h a).
  - eapply force_ok; [exact Hi|eassumption|eassumption| |exact Hr|exact Hs].
    intros w _. left. cbn. left. split; assumption.
  - eapply (enter_step _ _ _ _ _ (length vs - 1)); [exact Hi|apply stack_ok_args in Hst; exact Hst|eassumption|eassumption|lia|eassumption|].
    exact Hs.
Qed.

Lemma row_applyn : forall n k a fn rho stk ea h, row (mkistate (OPapplyn n :: k) a fn rho stk ea h).
Proof.
  intros n k a fn rho stk ea h T s' Hr Hd Hs. inv_ds Hd. inv_dk. kill_argtail.
  injection Etail; intros; subst. cbn [length Nat.add] in *.
  destruct (rest_plain _ _ _ _ _ _ _ _ Hr I) as (Hi & Hw & Hst).
  step_in Hs. destruct (il_is_thunk h a).
  - eapply force_ok; [exact Hi|eassumption|eassumption| |exact Hr|exact Hs].
    intros w _. left. cbn. left. split; assumption.
  - rewrite <- (length_map Sarg vs), itake_app_len, idrop_app, length_map in Hs.
    inversion Hw; subst.
    eapply (enter_step _ _ _ _ _ (length vs - 1)); [exact Hi| |eassumption|eassumption|lia|apply dret_zero; eassumption|].
    + cbn. left. split; [assumption|]. apply stack_ok_args in Hst; exact Hst.
    + exact Hs.
Qed.

Lemma row_appterm : forall n k a fn rho stk ea h, row (mkistate (OPappterm n :: k) a fn rho stk ea h).
Proof.
  intros n k a fn rho stk ea h T s' Hr Hd Hs. inv_ds Hd. inv_dk. kill_argtail.
  injection Etail; intros; subst. cbn [length Nat.add] in *.
  destruct (rest_plain _ _ _ _ _ _ _ _ Hr I) as (Hi & Hw & Hst).
  step_in Hs. destruct (il_is_thunk h a).
  - eapply force_ok; [exact Hi|eassumption|eassumption| |exact Hr|exact Hs].
    intros w _. left. cbn. left. split; assumption.
  - match goal with D : dret _ _ _ _ _ _ _ _ |- _ =>
      destruct (dret_inv _ _ _ _ _ _ _ _ D) as (vs2 & ts2 & code & f & e & m & tl & -> & Hl2 & Hv2 & Hk) end.
    rewrite app_assoc, <- map_app in Hs, Hst.
    eapply (enter_step _ _ (vs ++ vs2) (ts ++ ts2) _ (ea + length vs - 1)); [exact Hi| |eassumption| |rewrite length_app; lia|apply dret_zero; rewrite mkIApps_app; exact Hk|].
    + apply stack_ok_args in Hst. exact Hst.
    + apply dvals_app; eassumption.
    + exact Hs.
Qed.

Lemma row_return_gen : forall op k a fn rho stk ea h, op = OPreturn \/ op = OPjump ->
  row (mkistate (op :: k) a fn rho stk ea h).
Proof.
  intros op k a fn rho stk ea h Hop T s' Hr Hd Hs.
  assert (Hdk : exists ta, dval h a ta /\ DR h stk ea ta T).
  { destruct Hop as [-> | ->]; inv_ds Hd; inv_dk; eauto. }
  destruct Hdk as (ta & Hv & Hret).
  assert (Hplain : plain_op op) by (destruct Hop as [-> | ->]; exact I).
  destruct (rest_plain _ _ _ _ _ _ _ _ Hr Hplain) as (Hi & Hw & Hst).
  assert (Hs' : (if Nat.ltb 0 ea then
                   if il_is_thunk h a then il_force (mkistate (op :: k) a fn rho stk ea h) a (OPreturn :: nil)
                   else ienter a stk (ea - 1) h
                 else match stk with
                      | Sframe code f e n :: tl => Some (IRunning (mkistate code a f e tl n h))
                      | _ => None
                      end) = Some (IRunning s')).
  { step_in Hs. destruct Hop as [-> | ->]; exact Hs. }
  clear Hs. destruct (Nat.ltb 0 ea) eqn:Ea.
  - apply Nat.ltb_lt in Ea. destruct (il_is_thunk h a).
    + eapply force_ok; [exact Hi|exact Hv|apply dk_return; exact Hret| |apply rest_wfc; [exact Hi|constructor|exact Hst]|exact Hs'].
      intros w _. left. cbn. left. split; [constructor|exact Hst].
    + destruct (dret_inv _ _ _ _ _ _ _ _ Hret) as (vs & ts & code & f & e & n & tl & -> & Hl & Hvs & Hk).
      eapply (enter_step _ _ _ _ _ (ea - 1)); [exact Hi|apply stack_ok_args in Hst; exact Hst|exact Hv|exact Hvs|lia|apply dret_zero; exact Hk|].
      exact Hs'.
  - apply Nat.ltb_ge in Ea. replace ea with 0 in * by lia.
    destruct (dret_frame0 _ _ _ _ _ _ _ Hret) as (code & f & e & n & tl & -> & Hk).
    injection Hs' as <-. apply step_ok_same; [eapply ds_value; eauto|]. apply rest_pop; assumption.
Qed.

(** ** ACCUMULATE and RESTART *)

Lemma ohwf_accu_args : forall h a xs ys, ohwf c h (Oaccu a xs) -> ohwf c h (Oaccu a ys).
Proof. intros h a xs ys H. destruct a; exact H. Qed.

Lemma new_ok_accu : forall h a xs, ohwf c h (Oaccu a xs) -> new_ok F c h (Oaccu a xs).
Proof. intros h a xs H. split; [exact H|]. split; intros; discriminate. Qed.

(** Returning a freshly allocated object to the frame below the arguments. *)
Lemma pop_alloc : forall h o l h' code f e n tl tv T, hinv F c glob h -> ih_alloc h o = (l, h') -> new_ok F c h' o ->
  stack_ok c h (Sframe code f e n :: tl) ->
  (heap_le h h' -> ih_get h' l = Some o -> dval h' (Vblk l) tv) -> DK h code f e tl n tv T ->
  step_ok (mkistate code (Vblk l) f e tl n h') T.
Proof.
  intros h o l h' code f e n tl tv T Hi Ea Ho Hst Hv Hk.
  destruct (hinv_alloc F c glob h _ l h' Hi Ea Ho) as (Hi' & Hle & Hl & _).
  apply step_ok_same; [eapply ds_value; [exact (Hv Hle Hl)|eapply dk_mono1; eauto]|].
  apply rest_pop; [exact Hi'|]. eapply stack_ok_mono; eauto.
Qed.

Lemma row_accumulate : forall k a fn rho stk ea h, row (mkistate (OPaccumulate :: k) a fn rho stk ea h).
Proof.
  intros k a fn rho stk ea h T s' Hr Hd Hs. inv_ds Hd.
  destruct Hr as (Hi & _ & Hst). unfold stk_ok in Hst; cbn in Hst, Hi.
  match goal with Hp : prologue _ _ = Some _, Hf : dval _ fn ?tf, Hl : length ?vs = S ea,
                  Hvs : dvals _ ?vs ?ts, Hret : dret _ _ _ _ _ 0 _ _ |- _ =>
    rename Hp into Hp0; rename Hf into Hf0; rename Hl into Hl0; rename Hvs into Hvs0; rename Hret into Hret0 end.
  destruct (dret_frame0 _ _ _ _ _ _ _ Hret0) as (code & f & e & n & tl & -> & Hk).
  apply stack_ok_args in Hst.
  unfold prologue in Hp0. destruct fn as [l|l i|]; [|destruct (ih_get h l) as [[]|]; try discriminate;
    destruct (nth_error _ i); discriminate|discriminate].
  destruct (ih_get h l) as [o|] eqn:Eg; [|discriminate].
  step_in Hs. change (deref h (Vblk l)) with (ih_get h l) in Hs. rewrite Eg in Hs.
  destruct o as [| | | |r pars prho fs|na vA vB|at0 olds]; try discriminate.
  - (* a block applied: an [Actor] of all its arguments *)
    destruct (ih_allocs h (map (fun p => Othunk None None p prho) pars)) as [ths h1] eqn:Eth.
    destruct (dval_blk_inv _ _ _ _ _ _ _ Eg Hf0) as (es & tfs & -> & Hes & Hcl & Hfs).
    pose proof (proj2 (proj2 Hi) _ _ Eg) as Ho. cbn in Ho.
    destruct (allocs_thunks F c glob _ _ _ _ _ _ Hi Ho Hes Eth) as (Hi1 & Hle1 & Hth). cbn in Hle1.
    rewrite <- Hl0, stack_args_map, idrop_map in Hs.
    destruct (ih_alloc h1 (Oaccu (Actor r) (ths ++ fs ++ vs))) as [l' h'] eqn:Ea. injection Hs as <-.
    eapply pop_alloc; [exact Hi1|exact Ea|apply new_ok_accu; exact I|eapply stack_ok_mono; eauto| |eapply dk_mono1; eauto].
    intros Hle Hl. rewrite <- mkIApps_app, <- app_assoc.
    eapply dv_accu; [exact Hl|constructor|].
    apply dvals_app; [exact (dvals_mono _ _ _ _ Hle Hth)|].
    apply dvals_app; [exact (dvals_mono _ _ _ _ (heap_le_trans _ _ _ Hle1 Hle) Hfs)
                     |exact (dvals_mono _ _ _ _ (heap_le_trans _ _ _ Hle1 Hle) Hvs0)].
  - (* a product applied *)
    rewrite <- Hl0, stack_args_map, idrop_map in Hs.
    destruct (ih_alloc h (Oaccu (Aapp (Vblk l)) vs)) as [l' h'] eqn:Ea. injection Hs as <-.
    eapply pop_alloc; [exact Hi|exact Ea|apply new_ok_accu; exact I|exact Hst| |exact Hk].
    intros Hle Hl. eapply dv_accu; [exact Hl|constructor; eapply dval_mono1; eauto|eapply dvals_mono; eauto].
  - (* an accumulator: extended *)
    destruct (dval_accu_inv _ _ _ _ _ Eg Hf0) as (ta & tolds & -> & Ha & Hos).
    rewrite <- Hl0, stack_args_map, idrop_map in Hs.
    destruct (ih_alloc h (Oaccu at0 (olds ++ vs))) as [l' h'] eqn:Ea. injection Hs as <-.
    pose proof (proj2 (proj2 Hi) _ _ Eg) as Ho.
    eapply pop_alloc; [exact Hi|exact Ea|apply new_ok_accu|exact Hst| |exact Hk].
    + eapply ohwf_mono; [eapply ih_alloc_le; [exact (wfh_fresh _ _ _ _ (proj1 Hi))|exact Ea]|]. eapply ohwf_accu_args; exact Ho.
    + intros Hle Hl. rewrite <- mkIApps_app. eapply dv_accu; [exact Hl|eapply (proj1 (proj2 (dval_mono _ _ Hle))); exact Ha|].
      apply dvals_app; eapply dvals_mono; eauto.
Qed.

Lemma row_restart : forall k a fn rho stk ea h, row (mkistate (OPrestart :: k) a fn rho stk ea h).
Proof.
  intros k a fn rho stk ea h T s' Hr Hd Hs. inv_ds Hd.
  destruct Hr as (Hi & _ & Hst). unfold stk_ok in Hst; cbn in Hst, Hi.
  match goal with Hp : prologue _ _ = Some _, Hf : dval _ fn ?tf, Hl : length ?vs = S ea,
                  Hvs : dvals _ ?vs ?ts, Hret : dret _ _ _ _ _ 0 _ _ |- _ =>
    rename Hp into Hp0; rename Hf into Hf0; rename Hl into Hl0; rename Hvs into Hvs0; rename Hret into Hret0 end.
  unfold prologue in Hp0. destruct fn as [l|l i|]; [|destruct (ih_get h l) as [[]|]; try discriminate;
    destruct (nth_error _ i); discriminate|discriminate].
  destruct (ih_get h l) as [o|] eqn:Eg; [|discriminate].
  destruct o as [|f args skip| | | | |]; try discriminate.
  step_in Hs. change (deref h (Vblk l)) with (ih_get h l) in Hs. rewrite Eg in Hs.
  destruct (prologue h f) as [[code rho']|] eqn:Hpf; [|discriminate].
  destruct (dval_pap_inv _ _ _ _ _ _ Eg Hf0) as (tf0 & targs & -> & Hf & Hargs & Hsk).
  rewrite <- mkIApps_app in Hret0.
  assert (Hst' : stack_ok c h (map Sarg (args ++ vs) ++ stk')).
  { rewrite map_app, <- app_assoc. apply stack_ok_args. exact Hst. }
  assert (Hl' : length (args ++ vs) = S (ea + length args)) by (rewrite length_app; lia).
  destruct (prologue_code_ok _ _ _ _ (proj2 (proj2 Hi)) Hpf) as (Hc & Hn).
  destruct skip.
  - (* re-entry after a passed GRABREC test: the fixpoint step is taken now *)
    pose proof (Hsk eq_refl) as Hsf.
    destruct (wfh_skip _ _ _ _ (proj1 Hi) _ _ _ Eg) as (Hsko & Hfl). destruct (Hfl Hsf) as [Hfix Hbeta].
    destruct Hsf as (lf & i & mfix & rho0 & d & -> & Egf & Ed & Hra & Har).
    unfold prologue in Hpf. rewrite Egf, Ed in Hpf. injection Hpf as <- <-.
    injection Hs as <-.
    destruct Hsko as (lf' & i' & mfix' & rho0' & d' & Ef & Egf' & Ed' & Hctor).
    injection Ef as <- <-. rewrite Egf in Egf'. injection Egf' as <- <-. rewrite Ed in Ed'. injection Ed' as <-.
    destruct (dval_fix_inv _ _ _ _ _ _ Egf Hf) as (es0 & -> & Hi0 & Hes0 & Hcl0).
    pose proof (proj2 (proj2 Hi) _ _ Egf) as Hofix. cbn in Hofix.
    destruct (inth_lt _ args (fd_rarg d) Hra) as (v & Ev).
    destruct (dvals_nth _ _ _ _ _ Hargs Ev) as (tv & Etv & Hv).
    pose proof (is_ctor_dval _ _ _ (Hctor v Ev) Hv) as Hctv.
    set (ES := ifix_subst (fix_dec es0 mfix) ++ es0).
    assert (HES : dvals h (fix_comps lf (length mfix) ++ rho0) ES).
    { apply dvals_app; [eapply dvals_fix_comps; eauto|exact Hes0]. }
    assert (Hcode : code_ok c h (OPgrab (fd_body d) true :: OPeval (nest_body (fd_body d)) :: OPreturn :: nil)
                      (Vfixc lf i) (fix_comps lf (length mfix) ++ rho0)).
    { cbn in Hc. destruct Hc as (Hn1 & _ & _ & Hc1 & Hc2). cbn. auto. }
    assert (Hrest : rest_ok (mkistate (OPgrab (fd_body d) true :: OPeval (nest_body (fd_body d)) :: OPreturn :: nil)
                      a (Vfixc lf i) (fix_comps lf (length mfix) ++ rho0) (map Sarg args ++ map Sarg vs ++ stk')
                      (ea + length args) h)).
    { split; [exact Hi|]. split; [exact Hcode|]. unfold stk_ok; cbn. rewrite app_assoc, <- map_app. exact Hst'. }
    rewrite app_assoc, <- map_app in Hrest |- *.
    destruct (le_lt_dec (nest_arity (fd_body d)) (S (ea + length args))) as [Hle|Hlt].
    + assert (Hred : R (mkIApps (dsubst es0 0 (Ifix mfix i)) (targs ++ ts)) (mkIApps (dsubst ES 0 (fd_body d)) (targs ++ ts))).
      { apply ired_step. eapply fix_red; [exact Hfix|exact Ed|exact (dvals_closed _ _ _ Hes0)| | | |].
        - rewrite <- (dvals_length _ _ _ Hes0). exact Hcl0.
        - rewrite nth_error_app1 by (rewrite <- (dvals_length _ _ _ Hargs); exact Hra). exact Etv.
        - exact Hctv.
        - rewrite forallb_app, (dvals_closed _ _ _ Hargs), (dvals_closed _ _ _ Hvs0). reflexivity. }
      destruct (dret_red_star _ _ _ _ _ _ _ _ _ Hret0 Hred) as (T' & Hret' & HT).
      eapply step_ok_red; [|exact HT|exact Hrest].
      eapply ds_grab; [exact Hle|left; exact Hbeta|exact HES| | |apply dvals_app; eassumption|exact Hret'].
      * rewrite length_app. unfold fix_comps. rewrite length_map, length_seq.
        apply (cwf_iclosed c). eapply cwf_fix_body; eauto.
      * exact Hl'.
    + apply step_ok_same; [|exact Hrest].
      eapply ds_grab_partial; [exact Hlt|exact Hf| |exact Hl'|apply dvals_app; eassumption|exact Hret0].
      intros _. split; [|split; [|split; assumption]].
      * exists lf, i, mfix, rho0, d. repeat split; auto. intros v' Ev'. apply Hctor.
        rewrite inth_app_lt in Ev' by exact Hra. exact Ev'.
      * exists lf, i, mfix, rho0, d. repeat split; auto. rewrite length_app. lia.
  - injection Hs as <-. apply step_ok_same.
    + rewrite app_assoc, <- map_app. eapply enter_ok; [exact Hpf|exact Hf|apply dvals_app; eassumption|exact Hl'|exact Hret0].
    + split; [exact Hi|]. split; [exact Hc|]. unfold stk_ok; cbn. rewrite app_assoc, <- map_app.
      destruct code as [|op k0]; [exact Hst'|]. destruct op; try exact Hst'. exfalso; eapply Hn; reflexivity.
Qed.

(** ** GRAB: β over the nest, a partial application, or (β off) an [Aclos] *)

Lemma row_grab : forall t skip k a fn rho stk ea h, row (mkistate (OPgrab t skip :: k) a fn rho stk ea h).
Proof.
  intros t skip k a fn rho stk ea h T s' Hr Hd Hs.
  destruct Hr as (Hi & Hc & Hst). cbn in Hi, Hc. unfold stk_ok in Hst; cbn in Hst.
  destruct Hc as (Hnest & -> & Hct & Hcb).
  inv_ds Hd.
  - (* enough arguments *)
    match goal with Hle0 : nest_arity t <= S ea, Hes0 : dvals h rho ?es, Hl0 : length ?vs = S ea,
                    Hvs0 : dvals h ?vs ?ts, Hret0 : dret _ _ _ _ _ 0 _ _ |- _ =>
      rename Hle0 into Hle; rename Hes0 into Hes; rename Hl0 into Hl; rename Hvs0 into Hvs; rename Hret0 into Hret end.
    apply stack_ok_args in Hst.
    step_in Hs. destruct (Nat.eqb (nest_arity t) 0 || f_beta F) eqn:Eb.
    + replace (Nat.leb (nest_arity t) (S ea)) with true in Hs by (symmetry; apply Nat.leb_le; exact Hle).
      assert (Hle' : nest_arity t <= length vs) by lia.
      destruct (stack_split _ _ stk' Hle') as (E1 & E2). rewrite E1, E2 in Hs. injection Hs as <-.
      destruct (dvals_split _ (nest_arity t) _ _ Hvs) as (Hv1 & Hv2).
      assert (Hlf : length (firstn (nest_arity t) ts) = nest_arity t)
        by (rewrite length_firstn, <- (dvals_length _ _ _ Hvs); lia).
      assert (Hred : R (mkIApps (dsubst es 0 t) ts)
                       (mkIApps (dsubst (List.rev (firstn (nest_arity t) ts) ++ es) 0 (nest_body t)) (skipn (nest_arity t) ts))).
      { rewrite <- (firstn_skipn (nest_arity t) ts) at 1. apply nest_beta.
        - apply Bool.orb_true_iff in Eb as [Eb|Eb]; [right; apply Nat.eqb_eq in Eb; rewrite Eb; reflexivity|left; exact Eb].
        - symmetry; exact Hlf.
        - exact (dvals_closed _ _ _ Hes).
        - rewrite <- (dvals_length _ _ _ Hes). assumption.
        - rewrite firstn_skipn. exact (dvals_closed _ _ _ Hvs). }
      destruct (dret_red_star _ _ _ _ _ _ _ _ _ Hret Hred) as (T' & Hret' & HT).
      destruct (dret_frame0 _ _ _ _ _ _ _ Hret') as (code & f & e & n & tl & -> & Hk).
      assert (Hlr : length (List.rev (firstn (nest_arity t) vs) ++ rho) = nest_arity t + length rho)
        by (rewrite length_app, length_rev, length_firstn; lia).
      eapply step_ok_red; [|exact HT|].
      * eapply ds_eval; [apply dvals_app; [apply dvals_rev; exact Hv1|exact Hes]|rewrite Hlr; apply (cwf_iclosed c); exact Hcb|].
        apply dk_return. replace (ea + 1 - nest_arity t) with (length (skipn (nest_arity t) vs)) by (rewrite length_skipn; lia).
        eapply dret_push; [exact Hv2|exact Hk].
      * apply rest_wfc; [exact Hi| |apply stack_ok_args; exact Hst].
        rewrite Hlr. constructor; [exact Hcb|constructor].
    + (* β off: an [Aclos] accumulator of the closure, which decodes as the state *)
      apply Bool.orb_false_iff in Eb as [Ea0 Eb]. apply Nat.eqb_neq in Ea0.
      match goal with Hc0 : f_beta F = true \/ _ |- _ => destruct Hc0 as [Hb|[Ha|(l & -> & Egl)]] end;
        [congruence|congruence|].
      rewrite <- Hl, stack_args_map, idrop_map in Hs.
      destruct (dret_frame0 _ _ _ _ _ _ _ Hret) as (code & f & e & n & tl & -> & Hk).
      destruct (ih_alloc h (Oaccu (Aclos (Vblk l)) vs)) as [l' h'] eqn:Ea. injection Hs as <-.
      eapply pop_alloc; [exact Hi|exact Ea|apply new_ok_accu; exact I|exact Hst| |exact Hk].
      intros Hle1 Hl1. eapply dv_accu; [exact Hl1| |eapply dvals_mono; eauto].
      constructor. eapply dval_mono1; [exact Hle1|].
      eapply dv_clos; [exact Egl|apply is_lam_arity; exact Ea0|exact Hes|apply (cwf_iclosed c); exact Hct].
  - (* too few *)
    match goal with Hlt0 : S ea < nest_arity t, Hf0 : dval h fn ?tf, Hsk0 : skip = true -> _, Hl0 : length ?vs = S ea,
                    Hvs0 : dvals h ?vs ?ts, Hret0 : dret _ _ _ _ _ 0 _ _ |- _ =>
      rename Hlt0 into Hlt; rename Hf0 into Hf; rename Hsk0 into Hsk; rename Hl0 into Hl; rename Hvs0 into Hvs;
      rename Hret0 into Hret end.
    apply stack_ok_args in Hst.
    destruct (dret_frame0 _ _ _ _ _ _ _ Hret) as (code & f & e & n & tl & -> & Hk).
    step_in Hs. destruct (Nat.eqb (nest_arity t) 0 || f_beta F) eqn:Eb.
    + replace (Nat.leb (nest_arity t) (S ea)) with false in Hs by (symmetry; apply Nat.leb_gt; exact Hlt).
      rewrite <- Hl, stack_args_map, idrop_map in Hs.
      destruct (ih_alloc h (Opap fn vs skip)) as [l' h'] eqn:Ea. injection Hs as <-.
      pose proof (ih_alloc_le h _ l' h' (wfh_fresh _ _ _ _ (proj1 Hi)) Ea) as Hle0.
      eapply pop_alloc; [exact Hi|exact Ea| |exact Hst| |exact Hk].
      * split; [|split; [intros; discriminate|intros f0 args0 E0; injection E0 as <- <- ->;
                          split; [eapply skip_ok_mono; [exact Hle0|exact (proj1 (Hsk eq_refl))]
                                 |intros _; exact (proj2 (proj2 (Hsk eq_refl)))]]].
        cbn. destruct Hnest as [(l & rho0 & -> & Egl)|(l & i & mfix & rho0 & d & -> & Egl & Ed & Eb')].
        -- left. destruct skip.
           ++ exfalso. destruct (Hsk eq_refl) as (_ & (l1 & i1 & m1 & r1 & d1 & E1 & _) & _). discriminate.
           ++ split; [reflexivity|]. exists l, t, rho0. split; [reflexivity|]. split; [|lia].
              eapply heap_le_nonthunk; eauto. intros; discriminate.
        -- right. exists l, i, mfix, rho0, d. split; [reflexivity|]. split; [eapply heap_le_nonthunk; eauto; intros; discriminate|].
           split; [exact Ed|]. left. subst t. lia.
      * intros Hle1 Hl1. eapply dv_pap; [exact Hl1| |eapply dval_mono1; eauto|eapply dvals_mono; eauto].
        intros E0. eapply skip_full_mono; [exact Hle1|exact (proj1 (proj2 (Hsk E0)))].
    + destruct (ih_alloc h (Oaccu (Aclos fn) vs)) as [l' h'] eqn:Ea.
      rewrite <- Hl, stack_args_map, idrop_map, Ea in Hs. injection Hs as <-.
      eapply pop_alloc; [exact Hi|exact Ea|apply new_ok_accu; exact I|exact Hst| |exact Hk].
      intros Hle1 Hl1. eapply dv_accu; [exact Hl1|constructor; eapply dval_mono1; eauto|eapply dvals_mono; eauto].
Qed.

(** ** PROJ and SWITCH: ι on a constructor application, stuck otherwise *)

Lemma row_proj : forall p k a fn rho stk ea h, row (mkistate (OPproj p :: k) a fn rho stk ea h).
Proof.
  intros p k a fn rho stk ea h T s' Hr Hd Hs. inv_ds Hd. inv_dk.
  match goal with Hv0 : dval h a ?ta, Hk0 : dk _ _ _ _ k _ _ _ _ (Iproj p ?ta) _ |- _ =>
    rename Hv0 into Hv; rename Hk0 into Hk end.
  destruct (rest_plain _ _ _ _ _ _ _ _ Hr I) as (Hi & Hw & Hst). inversion Hw; subst.
  step_in Hs. destruct (il_is_thunk h a).
  { eapply force_ok; [exact Hi|eassumption|constructor; eassumption| |exact Hr|exact Hs].
    intros w _. left. cbn. left. split; assumption. }
  assert (Hstuck : forall l h', ih_alloc h (Oaccu (Aproj p a) []) = (l, h') ->
                     step_ok (mkistate k (Vblk l) fn rho stk ea h') T).
  { intros l h' Ea. destruct (hinv_alloc F c glob h _ l h' Hi Ea (new_ok_accu h' (Aproj p a) [] I)) as (Hi' & Hle & Hl & _).
    apply step_ok_same; [|apply rest_wfc; [exact Hi'|assumption|eapply stack_ok_mono; eauto]].
    eapply ds_value; [|eapply dk_mono1; eauto]. change (Iproj p ta) with (mkIApps (Iproj p ta) []).
    eapply dv_accu; [exact Hl|constructor; eapply dval_mono1; eauto|constructor]. }
  destruct (f_proj F p) eqn:Ep;
    [destruct (ctor_view h a) as [[r n]|] eqn:Ev;
      [destruct (Nat.eqb (cr_ind (mr_rd (ic_mr c)) r) (pr_ind (mr_rd (ic_mr c)) p) && Nat.eqb (cr_c (mr_rd (ic_mr c)) r) 0) eqn:Ec;
        [destruct (ctor_arg h (pr_npars (mr_rd (ic_mr c)) p + pr_arg (mr_rd (ic_mr c)) p) a) as [[v h']|] eqn:Eca|]|]|];
    cbn beta iota zeta in Hs;
    try (destruct (ih_alloc h (Oaccu (Aproj p a) [])) as [l h'] eqn:Ea; injection Hs as <-; apply Hstuck; reflexivity).
  injection Hs as <-.
  destruct (ctor_view_dval _ _ _ _ _ Ev Hv) as (args & -> & _).
  destruct (ctor_arg_ok F c glob _ _ _ _ _ _ _ Hi Hv Eca) as (Hi' & Hle & tw & Etw & Hvw).
  apply andb_prop in Ec as [Ec1 Ec2]. apply Nat.eqb_eq in Ec1, Ec2.
  assert (Hred : R (Iproj p (mkIApps (Ictor r) args)) tw).
  { apply ired_step. apply cr_head; [apply ih_proj; assumption|]. cbn [iclosed]. exact (dval_closed1 _ _ _ Hv). }
  destruct (dk_red_star _ _ _ _ _ _ _ _ _ _ _ _ Hk Hred) as (T' & Hk' & HT).
  eapply step_ok_red; [eapply ds_value; [exact Hvw|eapply dk_mono1; eauto]|exact HT|].
  apply rest_wfc; [exact Hi'|assumption|eapply stack_ok_mono; eauto].
Qed.

Lemma iassum_dctx : forall ctx, iassum (dctx ctx) = iassum ctx.
Proof. induction ctx as [|[na [b|]] ctx IH]; cbn; auto. Qed.

Lemma iclosed_branch_body : forall n ci pars ctx b,
  iclosed n (Icase ci pars (Ictor 0) (Ictor 0) [(ctx, Ictor 0)]) = true -> iclosed (length ctx + n) b = true ->
  iclosed n (Icase ci pars (Ictor 0) (Ictor 0) [(ctx, b)]) = true.
Proof.
  intros n ci pars ctx b H Hb. cbn [iclosed forallb fst snd] in *.
  repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H as [? ?] end.
  repeat (apply andb_true_intro; split); assumption.
Qed.

Lemma row_switch : forall ci pars pr brs bk k a fn rho stk ea h,
  row (mkistate (OPswitch ci pars pr brs bk :: k) a fn rho stk ea h).
Proof.
  intros ci pars pr brs bk k a fn rho stk ea h T s' Hr Hd Hs. inv_ds Hd. inv_dk.
  match goal with Hv0 : dval h a ?ta, Hes0 : dvals h rho ?es, Hsc0 : switch_closed _ _ _ _ _ = true,
                  Hk0 : dk _ _ _ _ bk _ _ _ _ (switch_term _ _ _ _ _ _) _ |- _ =>
    rename Hv0 into Hv; rename Hes0 into Hes; rename Hsc0 into Hsc; rename Hk0 into Hk end.
  destruct (rest_plain _ _ _ _ _ _ _ _ Hr I) as (Hi & Hw & Hst). inversion Hw; subst.
  step_in Hs. destruct (il_is_thunk h a).
  { eapply force_ok; [exact Hi|eassumption|eapply dk_switch; eassumption| |exact Hr|exact Hs].
    intros w _. left. cbn. left. split; assumption. }
  assert (Hstuck : step_ok (mkistate (OPmakeswitch ci pars pr brs :: bk) a fn rho stk ea h) T).
  { apply step_ok_same; [eapply ds_value; [exact Hv|eapply dk_mkswitch; eassumption]|].
    apply rest_wfc; [exact Hi|constructor; assumption|exact Hst]. }
  destruct (f_iota F) eqn:Eio; [|injection Hs as <-; exact Hstuck].
  destruct (ctor_view h a) as [[r n]|] eqn:Ev; [|injection Hs as <-; exact Hstuck].
  destruct (Nat.eqb (cr_ind (mr_rd (ic_mr c)) r) (ci_ind_i ci)) eqn:Ei; [|injection Hs as <-; exact Hstuck].
  destruct (nth_error brs (cr_c (mr_rd (ic_mr c)) r)) as [[ctx b]|] eqn:Eb; [|injection Hs as <-; exact Hstuck].
  destruct (Nat.eqb n (ci_npar_i ci + iassum ctx)) eqn:En; [|injection Hs as <-; exact Hstuck].
  injection Hs as <-. apply Nat.eqb_eq in Ei, En.
  destruct (ctor_view_dval _ _ _ _ _ Ev Hv) as (args & -> & Hlen).
  match goal with Hcw0 : cwf c (length rho) (Icase ci pars pr (Ictor 0) brs) |- _ => rename Hcw0 into Hcw end.
  destruct (cwf_branch c _ _ _ _ _ _ _ _ Hcw Eb) as (Hcw1 & Hcb).
  pose proof (dvals_length _ _ _ Hes) as Hles.
  assert (Hred : R (switch_term es ci pars pr (mkIApps (Ictor r) args) brs)
                   (iiota (ci_npar_i ci) (map (dsubst es 0) pars) args (dctx ctx, dsubst es (length ctx) b))).
  { apply ired_step. apply cr_head.
    - unfold switch_term. apply ih_iota; [exact Eio|exact Ei| |].
      + unfold dbrs. rewrite nth_error_map. unfold rdc. rewrite Eb. reflexivity.
      + cbn [fst]. rewrite iassum_dctx. lia.
    - apply switch_term_closed; [exact (dvals_closed _ _ _ Hes)|rewrite <- Hles; exact Hsc|exact (dval_closed1 _ _ _ Hv)]. }
  destruct (dk_red_star _ _ _ _ _ _ _ _ _ _ _ _ Hk Hred) as (T' & Hk' & HT).
  eapply step_ok_red; [|exact HT|].
  - eapply ds_fields; [exact Hv|unfold is_ctor; rewrite Ev; reflexivity|lia|reflexivity|exact Hes| | |exact Hk'].
    + unfold switch_closed in Hsc. cbn [iclosed] in Hsc.
      repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H as [? ?] end. assumption.
    + apply iclosed_branch_body; [apply (cwf_iclosed c); exact Hcw1|apply (cwf_iclosed c); exact Hcb].
  - apply rest_wfc; [exact Hi| |exact Hst]. apply wfc_bindfields; [exact Hcw1|].
    constructor; [exact Hcb|]. constructor; [lia|]. replace (length ctx + length rho - length ctx) with (length rho) by lia.
    assumption.
Qed.

(** ** The branch prologue: bind the fields and the let thunks *)

Lemma row_bindfields : forall ci pars ctx k a fn rho stk ea h,
  row (mkistate (OPbindfields ci pars ctx :: k) a fn rho stk ea h).
Proof.
  intros ci pars ctx k a fn rho stk ea h T s' Hr Hd Hs. inv_ds Hd.
  match goal with Hv0 : dval h a (mkIApps (Ictor ?r) ?args), Hla0 : length ?args = _,
                  Hes0 : dvals h rho ?es, Hcl0 : iclosed _ (Icase _ _ _ _ [(ctx, ?b)]) = true,
                  Hk0 : dk _ _ _ _ ?bk _ _ _ _ (iiota _ _ _ _) _ |- _ =>
    rename Hv0 into Hv; rename Hla0 into Hla; rename Hes0 into Hes; rename Hcl0 into Hcl; rename Hk0 into Hk end.
  destruct (rest_plain _ _ _ _ _ _ _ _ Hr I) as (Hi & Hw & Hst).
  assert (Hw0 := Hw). inversion Hw0; subst.
  match goal with H1 : cwf c _ (Icase ci pars (Ictor 0) (Ictor 0) _) |- _ => rename H1 into Hcw end.
  match goal with H2 : wfc c (length ctx + length rho) _ |- _ => rename H2 into Hwk end.
  step_in Hs. destruct (ctor_args_from h (ci_npar_i ci) a) as [[fields h1]|] eqn:Ecf; [|discriminate].
  destruct (ctor_args_from_ok F c glob _ _ _ _ _ _ _ Hi Hv Ecf) as (Hi1 & Hle1 & Hf1).
  pose proof (dvals_length _ _ _ Hf1) as Hlf. rewrite length_skipn in Hlf.
  assert (Hlrf : length (List.rev fields) = nassum_c (map snd ctx)) by (rewrite length_rev, nassum_c_map; lia).
  set (S := ictx_subst (map (dsubst es 0) pars) (map (option_map strip) (map snd ctx)) (List.rev (skipn (ci_npar_i ci) args))).
  assert (Hbind : forall parv parts h2 sv h3, hinv F c glob h2 -> heap_le h1 h2 -> dvals h2 parv parts ->
            ctx_scoped c (length parv) (map snd ctx) ->
            ictx_subst parts (map (option_map strip) (map snd ctx)) (List.rev (skipn (ci_npar_i ci) args)) = S ->
            bind_ctx h2 parv (map snd ctx) (List.rev fields) = (sv, h3) ->
            step_ok (mkistate (OPeval b :: OPunbind (length ctx) :: bk) a fn (sv ++ rho) stk ea h3) T).
  { intros parv parts h2 sv h3 Hi2 Hle2 Hp Hsc ES Eb.
    destruct (bind_ctx_ok F c glob _ _ _ _ _ _ _ _ Hi2 Hp (dvals_mono _ _ _ _ Hle2 (dvals_rev _ _ _ Hf1)) Hsc Hlrf Eb)
      as (Hi3 & Hle3 & Hlsv & Hsv). rewrite ES in Hsv. rewrite length_map in Hlsv.
    pose proof (heap_le_trans _ _ _ Hle1 (heap_le_trans _ _ _ Hle2 Hle3)) as Hle.
    pose proof (dvals_length _ _ _ Hsv) as HlS.
    apply step_ok_same.
    - eapply ds_eval; [apply dvals_app; [exact Hsv|eapply dvals_mono; eauto]| |].
      + cbn [iclosed forallb fst snd] in Hcl.
        repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H as [? ?] end.
        rewrite length_app, Hlsv. assumption.
      + eapply dk_unbind; [rewrite <- Hlsv; apply idrop_app|].
        eapply dk_mono1; [exact Hle|]. unfold iiota in Hk. cbn [fst snd] in Hk.
        replace (map snd (dctx ctx)) with (map (option_map strip) (map snd ctx)) in Hk
          by (unfold dctx; rewrite !map_map; reflexivity).
        fold S in Hk. unfold dsubst in Hk |- *. rewrite <- isubst_compose0 by exact (dvals_closed _ _ _ Hes).
        rewrite <- HlS, Hlsv. exact Hk.
    - apply rest_wfc; [exact Hi3| |eapply stack_ok_mono; eauto]. rewrite length_app, Hlsv. exact Hwk. }
  destruct (has_let ctx) eqn:Ehl.
  - destruct (ih_allocs h1 (map (fun p => Othunk None None p rho) pars)) as [parv h2] eqn:Ep.
    destruct (bind_ctx h2 parv (map snd ctx) (List.rev fields)) as [sv h3] eqn:Eb. injection Hs as <-.
    destruct (allocs_thunks F c glob _ _ _ _ _ _ Hi1 (cwf_bindfields_pars c _ _ _ _ Hcw) (dvals_mono _ _ _ _ Hle1 Hes) Ep)
      as (Hi2 & Hle2 & Hp2).
    eapply Hbind; [exact Hi2|exact Hle2|exact Hp2| |reflexivity|exact Eb].
    rewrite (ih_allocs_length _ _ _ _ Ep), length_map. eapply cwf_bindfields_ctx; eauto.
  - destruct (bind_ctx h1 [] (map snd ctx) (List.rev fields)) as [sv h3] eqn:Eb. injection Hs as <-.
    eapply Hbind; [exact Hi1|apply heap_le_refl|constructor| | |exact Eb].
    + apply ctx_scoped_nolet. apply has_let_false. exact Ehl.
    + unfold S. symmetry. apply ictx_subst_nolet. intros d Hdd. apply in_map_iff in Hdd as (d0 & <- & Hd0).
      rewrite (has_let_false _ Ehl _ Hd0). reflexivity.
Qed.

(** ** OPeval: [expand], zero steps (ζ off: an [Alet] accumulator) *)

Lemma expand_ds : forall u k a fn rho stk ea h es T, (forall na d A b, u = Ilet na d A b -> f_zeta F = true) ->
  dvals h rho es -> cwf c (length rho) u ->
  DK h k fn rho stk ea (dsubst es 0 u) T -> DS (mkistate (expand (ic_mr c) u k) a fn rho stk ea h) T.
Proof.
  intros u k a fn rho stk ea h es T Hz Hes Hcw Hk.
  pose proof (dvals_length _ _ _ Hes) as Hles. pose proof (cwf_iclosed c _ _ Hcw) as Hcl.
  destruct u as [i|g|na A B|na A b|na d A b|f x|r|ci pars pr t brs|p t|mfix i|p|p]; cbn [expand].
  - apply (cwf_rel c) in Hcw. destruct (inth_lt _ rho i Hcw) as (v & Ev).
    destruct (dvals_nth _ _ _ _ _ Hes Ev) as (tv & Etv & Hv).
    eapply ds_access; [exact Ev|exact Hv|]. unfold dsubst in Hk. cbn in Hk. rewrite Nat.sub_0_r, Etv in Hk. exact Hk.
  - eapply ds_global. exact Hk.
  - cbn in Hcl. apply andb_prop in Hcl as [HclA HclB].
    eapply ds_prod; [reflexivity|exact Hes| |exact HclA|reflexivity|exact Hk]. cbn. rewrite HclA, HclB. reflexivity.
  - eapply ds_closure; [reflexivity|exact Hes|exact Hcl|exact Hk].
  - cbn in Hcl. repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H as [? ?] end.
    eapply ds_eval; [exact Hes|assumption|]. eapply dk_let; [eapply Hz; reflexivity|exact Hes|assumption|assumption|exact Hk].
  - destruct (spine (Iapp f x)) as [hd args] eqn:Esp.
    destruct (spine_app _ _ _ _ Esp) as (Hhd & Eapp & Hne). rewrite Eapp in Hk, Hcl.
    rewrite dsubst_mkIApps in Hk. rewrite iclosed_mkIApps in Hcl. apply andb_prop in Hcl as [Hclh Hcla].
    assert (Happ : DS (mkistate (app_code hd args k) a fn rho stk ea h) T).
    { destruct (args_split _ Hne) as (l & y & ->).
      rewrite forallb_app in Hcla. apply andb_prop in Hcla as [Hcll Hcly]. cbn in Hcly. rewrite Bool.andb_true_r in Hcly.
      assert (Hpend : Forall (fun p => iclosed (length rho) p = true) (List.rev l ++ [hd])).
      { apply Forall_app. split; [apply Forall_rev; apply Forall_forall; rewrite forallb_forall in Hcll; exact Hcll|].
        constructor; [exact Hclh|constructor]. }
      assert (Hop : app_of (operands es (List.rev l ++ [hd]) (dsubst es 0 y) []) =
                    mkIApps (dsubst es 0 hd) (map (dsubst es 0) (l ++ [y]))).
      { rewrite operands_app_init. cbn. rewrite map_app. reflexivity. }
      assert (Hlen : length (List.rev l ++ [hd]) + length (@nil ilvalue) = length (l ++ [y]))
        by (rewrite !length_app, length_rev; cbn; lia).
      assert (Hn0 : length (l ++ [y]) <> 0) by (rewrite length_app; cbn; lia).
      unfold app_code. destruct (il_tailcall k) eqn:Etc; [|destruct (Nat.leb (length (l ++ [y])) 4)];
        rewrite args_code_argtail; rewrite <- argtail_snoc.
      - eapply ds_eval; [exact Hes|exact Hcly|].
        change stk with (map Sarg [] ++ stk).
        eapply dk_appterm; [exact Hes|exact Hpend|constructor|exact Hlen|exact Hn0|].
        rewrite Hop. eapply tailcall_dret; eauto.
      - eapply ds_eval; [exact Hes|exact Hcly|].
        change stk with (map Sarg [] ++ stk).
        eapply dk_applyn; [exact Hes|exact Hpend|constructor|exact Hlen|exact Hn0|]. rewrite Hop. exact Hk.
      - eapply ds_pushret. eapply ds_eval; [exact Hes|exact Hcly|].
        change (Sframe k fn rho ea :: stk) with (map Sarg [] ++ Sframe k fn rho ea :: stk).
        eapply dk_apply; [exact Hes|exact Hpend|constructor|exact Hlen|exact Hn0|].
        rewrite Hop. apply dret_zero. exact Hk. }
    destruct hd; try exact Happ.
    destruct (Nat.eqb (length args) (mr_npars (ic_mr c) n + mr_arity (ic_mr c) n)); [|exact Happ].
    unfold block_code. set (np := mr_npars (ic_mr c) n).
    rewrite <- (firstn_skipn np args) in Hk, Hcla. rewrite map_app in Hk. rewrite forallb_app in Hcla.
    apply andb_prop in Hcla as [Hclp Hclf].
    destruct (skipn np args) as [|a0 fs] eqn:Esk.
    + eapply ds_mkblock0; [exact Hes|exact Hclp|]. rewrite app_nil_r in Hk. exact Hk.
    + rewrite <- Esk in Hk, Hclf |- *. assert (Hfne : skipn np args <> []) by congruence.
      destruct (args_split _ Hfne) as (l & y & El). rewrite El in Hk, Hclf |- *.
      rewrite forallb_app in Hclf. apply andb_prop in Hclf as [Hcll Hcly]. cbn in Hcly. rewrite Bool.andb_true_r in Hcly.
      rewrite args_code_argtail. eapply ds_eval; [exact Hes|exact Hcly|].
      change stk with (map Sarg [] ++ stk).
      eapply dk_mkblock; [exact Hes| |exact Hclp|constructor| |].
      * apply Forall_rev. apply Forall_forall. rewrite forallb_forall in Hcll. exact Hcll.
      * rewrite length_rev, length_app. cbn. lia.
      * rewrite operands_init. rewrite map_app in Hk. exact Hk.
  - destruct (Nat.eqb (mr_npars (ic_mr c) r + mr_arity (ic_mr c) r) 0).
    + eapply ds_mkblock0; [exact Hes|reflexivity|]. exact Hk.
    + eapply ds_ctor. exact Hk.
  - rewrite dsubst_case in Hk. rewrite iclosed_case_scr in Hcl. apply andb_prop in Hcl as [Hsw Hclt].
    assert (Hsc : switch_closed (length rho) ci pars pr brs = true) by exact Hsw.
    destruct (il_tailcall k).
    + eapply ds_eval; [exact Hes|exact Hclt|]. eapply dk_switch; [exact Hes|exact Hsc|exact Hk].
    + eapply ds_eval; [exact Hes|exact Hclt|]. eapply dk_pushret. eapply dk_switch; [exact Hes|exact Hsc|].
      apply dk_jump. apply dret_zero. exact Hk.
  - eapply ds_eval; [exact Hes|exact Hcl|]. eapply dk_proj. exact Hk.
  - eapply ds_closurerec; [exact (cwf_fix_idx c _ _ _ Hcw)|exact Hes|exact Hcl|exact Hk].
  - eapply ds_lazy; [exact Hes|exact Hcl|exact Hk].
  - eapply ds_eval; [exact Hes|exact Hcl|]. eapply dk_force. exact Hk.
Qed.

Lemma row_eval : forall u k a fn rho stk ea h, row (mkistate (OPeval u :: k) a fn rho stk ea h).
Proof.
  intros u k a fn rho stk ea h T s' Hr Hd Hs. inv_ds Hd.
  match goal with Hes0 : dvals h rho ?es, Hk0 : dk _ _ _ _ k _ _ _ _ (dsubst ?es 0 u) _ |- _ =>
    rename Hes0 into Hes; rename Hk0 into Hk end.
  destruct (rest_plain _ _ _ _ _ _ _ _ Hr I) as (Hi & Hw & Hst).
  assert (Hw' := Hw). inversion Hw'; subst.
  match goal with H1 : cwf c _ u |- _ => rename H1 into Hcw end.
  match goal with H2 : wfc c (length rho) k |- _ => rename H2 into Hwk end.
  assert (Hexp : (forall na d A b, u = Ilet na d A b -> f_zeta F = true) ->
                 step_ok (mkistate (expand (ic_mr c) u k) a fn rho stk ea h) T).
  { intros Hz. apply step_ok_same; [eapply expand_ds; eauto|]. apply rest_wfc; [exact Hi| |exact Hst].
    apply wfc_expand. exact Hw. }
  step_in Hs. destruct u; try (injection Hs as <-; apply Hexp; intros; discriminate).
  destruct (f_zeta F) eqn:Ez; [injection Hs as <-; apply Hexp; intros; reflexivity|].
  destruct (ih_alloc h (Oaccu (Alet a0 u1 u2 u3 rho) [])) as [l h'] eqn:Ea. injection Hs as <-.
  destruct (hinv_alloc F c glob h _ l h' Hi Ea) as (Hi' & Hle & Hl & _).
  { split; [exact Hcw|]. split; intros; discriminate. }
  apply step_ok_same.
  - eapply ds_value; [|eapply dk_mono1; eauto].
    change (dsubst es 0 (Ilet a0 u1 u2 u3)) with (mkIApps (dsubst es 0 (Ilet a0 u1 u2 u3)) []).
    eapply dv_accu; [exact Hl| |constructor]. eapply da_let; [eapply dvals_mono; eauto|].
    exact (cwf_iclosed c _ _ Hcw).
  - apply rest_wfc; [exact Hi'|exact Hwk|eapply stack_ok_mono; eauto].
Qed.

(** ** GRABREC: the fixpoint test *)

Lemma grabrec_inv : forall r t k a fn rho stk ea h T,
  DS (mkistate (OPgrabrec r t :: k) a fn rho stk ea h) T ->
  exists vs ts stk' tf, stk = map Sarg vs ++ stk' /\ length vs = S ea /\ dvals h vs ts /\
    dval h fn tf /\ prologue h fn = Some (OPgrabrec r t :: k, rho) /\ DR h stk' 0 (mkIApps tf ts) T.
Proof.
  intros r t k a fn rho stk ea h T Hd. inv_ds Hd.
  - inv_dk. do 4 eexists; repeat split; eauto.
  - do 4 eexists; repeat split; eauto.
Qed.

Lemma grabrec_body_ok : forall r t k a fn rho vs ts stk' ea h T s' l i mfix rho0 d es0,
  hinv F c glob h -> code_ok c h (OPgrabrec r t :: k) fn rho -> stack_ok c h stk' ->
  fn = Vfixc l i -> ih_get h l = Some (Ofix mfix rho0) -> nth_error mfix i = Some d ->
  r = fd_rarg d -> t = fd_body d -> k = OPgrab t true :: OPeval (nest_body t) :: OPreturn :: nil ->
  rho = fix_comps l (length mfix) ++ rho0 ->
  dvals h rho0 es0 -> iclosed (length rho0) (Ifix mfix i) = true ->
  length vs = S ea -> dvals h vs ts -> DR h stk' 0 (mkIApps (dsubst es0 0 (Ifix mfix i)) ts) T ->
  grabrec_body F r t k (mkistate (OPgrabrec r t :: k) a fn rho (map Sarg vs ++ stk') ea h) = Some (IRunning s') ->
  step_ok s' T.
Proof.
  intros r t k a fn rho vs ts stk' ea h T s' l i mfix rho0 d es0 Hi Hc Hst -> Eg Ed -> -> -> -> Hes0 Hcl0 Hl Hvs Hret Hb.
  cbn in Hc. destruct Hc as (Hnest & _ & _ & Hct & Hcb).
  pose proof (proj2 (proj2 Hi) _ _ Eg) as Hofix. cbn in Hofix.
  set (ES := ifix_subst (fix_dec es0 mfix) ++ es0).
  assert (HES : dvals h (fix_comps l (length mfix) ++ rho0) ES).
  { apply dvals_app; [eapply dvals_fix_comps; eauto|exact Hes0]. }
  unfold grabrec_body in Hb. cbn [is_heap is_stack is_ea is_accu is_fn is_env] in Hb.
  destruct (f_fix F && Nat.leb (fd_rarg d) ea &&
            match stack_val (map Sarg vs ++ stk') (fd_rarg d) with Some v => is_ctor h v | None => false end) eqn:Eu.
  - (* the test passes: the fixpoint step *)
    apply andb_prop in Eu as [Eu Ector]. apply andb_prop in Eu as [Efix Ele]. apply Nat.leb_le in Ele.
    destruct (inth_lt _ vs (fd_rarg d) ltac:(lia)) as (v0 & Ev0).
    rewrite (stack_val_map _ _ _ _ Ev0) in Ector.
    destruct (dvals_nth _ _ _ _ _ Hvs Ev0) as (tv0 & Etv0 & Hv0).
    assert (Hred : R (mkIApps (dsubst es0 0 (Ifix mfix i)) ts) (mkIApps (dsubst ES 0 (fd_body d)) ts)).
    { apply ired_step. eapply fix_red; [exact Efix|exact Ed|exact (dvals_closed _ _ _ Hes0)| |exact Etv0| |].
      - rewrite <- (dvals_length _ _ _ Hes0). exact Hcl0.
      - exact (is_ctor_dval _ _ _ Ector Hv0).
      - exact (dvals_closed _ _ _ Hvs). }
    destruct (dret_red_star _ _ _ _ _ _ _ _ _ Hret Hred) as (T' & Hret' & HT).
    destruct (f_beta F || Nat.eqb (nest_arity (fd_body d)) 0) eqn:Eb.
    + injection Hb as <-.
      assert (Hrest : rest_ok (mkistate (OPgrab (fd_body d) true :: OPeval (nest_body (fd_body d)) :: OPreturn :: nil) a
                         (Vfixc l i) (fix_comps l (length mfix) ++ rho0) (map Sarg vs ++ stk') ea h)).
      { split; [exact Hi|]. split; [cbn; auto|]. unfold stk_ok; cbn. apply stack_ok_args. exact Hst. }
      destruct (le_lt_dec (nest_arity (fd_body d)) (S ea)) as [Hle|Hlt].
      * eapply step_ok_red; [|exact HT|exact Hrest].
        eapply ds_grab; [exact Hle| |exact HES|apply (cwf_iclosed c); exact Hct|exact Hl|exact Hvs|exact Hret'].
        apply Bool.orb_true_iff in Eb as [Eb|Eb]; [left; exact Eb|right; left; apply Nat.eqb_eq; exact Eb].
      * apply step_ok_same; [|exact Hrest].
        eapply ds_grab_partial; [exact Hlt|eapply dv_fix; [exact Eg|apply nth_error_Some; congruence|exact Hes0|exact Hcl0]| |exact Hl|exact Hvs|exact Hret].
        intros _. split; [|split; [|split; [exact Efix|]]].
        -- exists l, i, mfix, rho0, d. repeat split; auto. intros v Ev. rewrite Ev0 in Ev. injection Ev as <-. exact Ector.
        -- exists l, i, mfix, rho0, d. repeat split; auto; lia.
        -- apply Bool.orb_true_iff in Eb as [Eb|Eb]; [exact Eb|apply Nat.eqb_eq in Eb; lia].
    + (* E5b: fix on, β off: the unfolded body as a closure in an [Aclos] *)
      apply Bool.orb_false_iff in Eb as [Eb0 Ea0]. apply Nat.eqb_neq in Ea0.
      destruct (ih_alloc h (Oclos (fd_body d) (fix_comps l (length mfix) ++ rho0))) as [lc h1] eqn:Ea1.
      destruct (hinv_alloc F c glob h _ lc h1 Hi Ea1) as (Hi1 & Hle1 & Hl1 & _).
      { split; [split; [apply is_lam_arity; exact Ea0|exact Hct]|]. split; intros; discriminate. }
      rewrite <- Hl, stack_args_map, idrop_map in Hb.
      destruct (dret_frame0 _ _ _ _ _ _ _ Hret') as (code & f & e & n & tl & -> & Hk).
      destruct (ih_alloc h1 (Oaccu (Aclos (Vblk lc)) vs)) as [l' h2] eqn:Ea2. injection Hb as <-.
      eapply step_ok_pre; [exact HT|].
      eapply pop_alloc; [exact Hi1|exact Ea2|apply new_ok_accu; exact I|eapply stack_ok_mono; [exact Hle1|exact Hst]| |eapply dk_mono1; eauto].
      intros Hle2 Hl2. eapply dv_accu; [exact Hl2| |exact (dvals_mono _ _ _ _ (heap_le_trans _ _ _ Hle1 Hle2) Hvs)].
      constructor. eapply dval_mono1; [exact Hle2|]. eapply dv_clos; [exact Hl1|apply is_lam_arity; exact Ea0| |].
      * exact (dvals_mono _ _ _ _ Hle1 HES).
      * apply (cwf_iclosed c). exact Hct.
  - destruct (Nat.ltb ea (fd_rarg d)) eqn:Elt.
    + (* too few arguments to test *)
      apply Nat.ltb_lt in Elt. rewrite <- Hl, stack_args_map, idrop_map in Hb.
      destruct (dret_frame0 _ _ _ _ _ _ _ Hret) as (code & f & e & n & tl & -> & Hk).
      destruct (ih_alloc h (Opap (Vfixc l i) vs false)) as [l' h'] eqn:Ea. injection Hb as <-.
      pose proof (ih_alloc_le h _ l' h' (wfh_fresh _ _ _ _ (proj1 Hi)) Ea) as Hle0.
      eapply pop_alloc; [exact Hi|exact Ea| |exact Hst| |exact Hk].
      * split; [|split; intros; discriminate]. cbn. right. exists l, i, mfix, rho0, d.
        split; [reflexivity|]. split; [eapply heap_le_nonthunk; eauto; intros; discriminate|]. split; [exact Ed|]. right; lia.
      * intros Hle1 Hl1. eapply dv_pap; [exact Hl1|discriminate| |eapply dvals_mono; eauto].
        eapply dval_mono1; [exact Hle1|]. eapply dv_fix; [exact Eg|apply nth_error_Some; congruence|exact Hes0|exact Hcl0].
    + (* (3): [Afix] of the recursive argument over the arguments below it *)
      apply Nat.ltb_ge in Elt.
      destruct (stack_split (fd_rarg d) vs stk' ltac:(lia)) as (E1 & E2). rewrite E1, E2 in Hb.
      destruct (inth_lt _ vs (fd_rarg d) ltac:(lia)) as (v0 & Ev0).
      rewrite (skipn_inth _ _ _ _ Ev0) in Hb.
      assert (Hlr : length (skipn (S (fd_rarg d)) vs) = ea - fd_rarg d) by (rewrite length_skipn; lia).
      cbn [map app] in Hb. rewrite <- Hlr, stack_args_map, idrop_map in Hb.
      destruct (dret_frame0 _ _ _ _ _ _ _ Hret) as (code & f & e & n & tl & -> & Hk).
      destruct (ih_alloc h (Opap (Vfixc l i) (firstn (fd_rarg d) vs) true)) as [lf h1] eqn:Ea1.
      destruct (ih_alloc h1 (Oaccu (Afix v0 (Vblk lf)) (skipn (S (fd_rarg d)) vs))) as [lb h2] eqn:Ea2.
      injection Hb as <-.
      pose proof (ih_alloc_le h _ lf h1 (wfh_fresh _ _ _ _ (proj1 Hi)) Ea1) as Hle0.
      destruct (hinv_alloc F c glob h _ lf h1 Hi Ea1) as (Hi1 & Hle1 & Hl1 & _).
      { split; [|split; [intros; discriminate|]].
        - cbn. right. exists l, i, mfix, rho0, d. split; [reflexivity|].
          split; [eapply heap_le_nonthunk; eauto; intros; discriminate|]. split; [exact Ed|]. right.
          rewrite length_firstn. lia.
        - intros f0 args0 E0. injection E0 as <- <-. split.
          + exists l, i, mfix, rho0, d. split; [reflexivity|].
            split; [eapply heap_le_nonthunk; eauto; intros; discriminate|]. split; [exact Ed|].
            intros v Ev. rewrite inth_firstn_none in Ev. discriminate.
          + intros (l' & i' & m' & r' & d' & E' & Eg' & Ed' & Hr' & _). exfalso. injection E' as <- <-.
            rewrite (heap_le_nonthunk _ _ _ _ Hle0 Eg ltac:(intros; discriminate)) in Eg'. injection Eg' as <- <-.
            rewrite Ed in Ed'. injection Ed' as <-. rewrite length_firstn in Hr'. lia. }
      destruct (dvals_split _ (fd_rarg d) _ _ Hvs) as (Hv1 & Hv2).
      rewrite (skipn_inth _ _ _ _ Ev0) in Hv2.
      remember (skipn (fd_rarg d) ts) as sk eqn:Esk.
      destruct sk as [|tv0 trest]; inversion Hv2 as [|? ? ? ? Hv0 Hrest]; subst.
      eapply pop_alloc; [exact Hi1|exact Ea2| |eapply stack_ok_mono; [exact Hle1|exact Hst]| |eapply dk_mono1; [exact Hle1|exact Hk]].
      * split; [|split; intros; discriminate]. cbn. exists lf, (Vfixc l i), (firstn (fd_rarg d) vs).
        split; [reflexivity|]. eapply heap_le_nonthunk; [eapply ih_alloc_le; [exact (wfh_fresh _ _ _ _ (proj1 Hi1))|exact Ea2]|exact Hl1|].
        intros; discriminate.
      * intros Hle2 Hl2.
        replace (mkIApps (dsubst es0 0 (Ifix mfix i)) ts)
          with (mkIApps (mkIApps (mkIApps (dsubst es0 0 (Ifix mfix i)) (firstn (fd_rarg d) ts)) [tv0]) trest).
        2: { rewrite <- !mkIApps_app. cbn. rewrite Esk, firstn_skipn. reflexivity. }
        pose proof (heap_le_trans _ _ _ Hle1 Hle2) as Hle.
        eapply dv_accu; [exact Hl2| |eapply dvals_mono; eauto].
        eapply da_fix; [eapply dval_mono1; eauto| |eapply dval_mono1; [exact Hle|eapply dv_fix; [exact Eg|apply nth_error_Some; congruence|exact Hes0|exact Hcl0]]
                       |eapply dvals_mono; eauto].
        eapply heap_le_nonthunk; [exact Hle2|exact Hl1|intros; discriminate].
Qed.

Lemma row_grabrec : forall r t k a fn rho stk ea h, row (mkistate (OPgrabrec r t :: k) a fn rho stk ea h).
Proof.
  intros r t k a fn rho stk ea h T s' Hr Hd Hs.
  destruct (grabrec_inv _ _ _ _ _ _ _ _ _ _ Hd) as (vs & ts & stk' & tf & -> & Hl & Hvs & Hf & Hp & Hret).
  destruct Hr as (Hi & Hc & Hst). cbn in Hi, Hc. unfold stk_ok in Hst; cbn in Hst. apply stack_ok_args in Hst.
  destruct (prologue_fix_inv _ _ _ _ _ _ Hp) as (l & i & mfix & rho0 & d & -> & Eg & Ed & -> & -> & -> & ->).
  destruct (dval_fix_inv _ _ _ _ _ _ Eg Hf) as (es0 & -> & Hi0 & Hes0 & Hcl0).
  rewrite istep_grabrec in Hs.
  destruct (f_fix F && Nat.leb (fd_rarg d) ea) eqn:Efr;
    [|eapply grabrec_body_ok; [exact Hi|exact Hc|exact Hst|reflexivity|exact Eg|exact Ed|reflexivity|reflexivity|reflexivity
                              |reflexivity|exact Hes0|exact Hcl0|exact Hl|exact Hvs|exact Hret|exact Hs]].
  apply andb_prop in Efr as [Efix Ele]. apply Nat.leb_le in Ele.
  destruct (inth_lt _ vs (fd_rarg d) ltac:(lia)) as (v0 & Ev0).
  rewrite (stack_val_map _ _ _ _ Ev0) in Hs.
  destruct (il_is_thunk h v0) eqn:Et;
    [|eapply grabrec_body_ok; [exact Hi|exact Hc|exact Hst|reflexivity|exact Eg|exact Ed|reflexivity|reflexivity|reflexivity
                              |reflexivity|exact Hes0|exact Hcl0|exact Hl|exact Hvs|exact Hret|exact Hs]].
  destruct (il_read_through (il_rt_fuel h) h v0) as [w|] eqn:Er; [|discriminate].
  rewrite (ireplace_map vs stk' (fd_rarg d) w ltac:(lia)) in Hs.
  destruct (dvals_nth _ _ _ _ _ Hvs Ev0) as (tv0 & Etv0 & Hv0).
  destruct (read_through_sound _ _ _ _ _ Hi Hv0 Er) as (tw & Hw & Rw).
  set (vs1 := firstn (fd_rarg d) vs ++ w :: skipn (S (fd_rarg d)) vs) in *.
  set (ts2 := firstn (fd_rarg d) ts ++ tw :: skipn (S (fd_rarg d)) ts).
  assert (Hl1 : length vs1 = S ea).
  { unfold vs1. rewrite length_app, length_firstn, Nat.min_l by lia. cbn [length]. rewrite length_skipn. lia. }
  assert (Hvs1 : dvals h vs1 ts2).
  { destruct (dvals_split _ (fd_rarg d) _ _ Hvs) as (H1 & _).
    destruct (dvals_split _ (S (fd_rarg d)) _ _ Hvs) as (_ & H2).
    apply dvals_app; [exact H1|constructor; assumption]. }
  assert (Ets : ts = firstn (fd_rarg d) ts ++ tv0 :: skipn (S (fd_rarg d)) ts).
  { rewrite <- (firstn_skipn (fd_rarg d) ts) at 1. f_equal.
    apply skipn_inth. rewrite inth_nth_error. exact Etv0. }
  assert (Hred : R (mkIApps (dsubst es0 0 (Ifix mfix i)) ts) (mkIApps (dsubst es0 0 (Ifix mfix i)) ts2)).
  { rewrite Ets at 1. unfold ts2. apply ired_mkIApps_arg. exact Rw. }
  destruct (dret_red_star _ _ _ _ _ _ _ _ _ Hret Hred) as (T2 & Hret2 & HT2).
  apply (step_ok_pre _ _ T2 HT2).
  assert (Hst1 : stack_ok c h (map Sarg vs1 ++ stk')) by (apply stack_ok_args; exact Hst).
  destruct (il_is_thunk h w) eqn:Ewt.
  - (* still unevaluated: force it, resuming at the GRABREC *)
    set (K := OPgrabrec (fd_rarg d) (fd_body d) :: OPgrab (fd_body d) true :: OPeval (nest_body (fd_body d)) :: OPreturn :: nil) in *.
    eapply (force_ok K a (Vfixc l i) (fix_comps l (length mfix) ++ rho0) (map Sarg vs1 ++ stk') ea h w tw K);
      [exact Hi|exact Hw| | | |exact Hs].
    + eapply dk_regrab; [exact Hp|exact Hl1|exact Hvs1|exact Hf|exact Hret2].
    + intros w' Er'. unfold il_rt_fuel in Er'.
      rewrite read_through_fix in Er' by (intros l0 tg x p rho1 E0; exact (read_through_end _ _ _ _ _ Er E0 tg x p rho1)).
      injection Er' as <-. right. split; [|split].
      * split; [do 3 eexists; split; [reflexivity|lia]|exact Hc].
      * intros r' t' k' E0. injection E0 as <- <- <-. apply stack_val_map. unfold vs1. apply inth_replaced. lia.
      * exact Hst1.
    + split; [exact Hi|]. split; [exact Hc|exact Hst1].
  - eapply grabrec_body_ok; [exact Hi|exact Hc|exact Hst|reflexivity|exact Eg|exact Ed|reflexivity|reflexivity|reflexivity
                            |reflexivity|exact Hes0|exact Hcl0|exact Hl1|exact Hvs1|exact Hret2|exact Hs].
Qed.

End Rows.
