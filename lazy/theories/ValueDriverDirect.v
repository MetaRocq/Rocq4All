(* Distributed under the terms of the MIT license. *)
(** * ValueDriverDirect.v — the driver and the hot ops in direct style (WP-U8drv)

    The technique of [ValueTreeEval] (WP-U8perf) for the driver/ops layer:
    a function returns each answer WITH its graph, by structural recursion
    on the accessibility of the call order (Bove–Capretta); [Acc], the
    graphs and the domain proofs are erased by extraction.  The graph is
    [f]'s, so [ValueTreeEngine.ev_fast] plugs these functions into
    [computational_pfix_fast] and its graph lemmas — hence the domain,
    totality and verdict proofs — are unchanged.

    - [dr_d U oracle m P c acc d]: the driver call [Cdr U oracle m P c]
      ([d] its domain), ONE recursive function for the twelve clauses of
      [ValueDriverTree.drbody] (one entry, one copy in the extracted code;
      thirteen since WP-Q Q3/Q7: [Dquot], [Dqnode]).
      The hot clauses are written out in [drbody]'s text, clause for
      clause: a nested driver call is a recursive call on [Acc_inv acc _],
      an op call one of the direct ops below, a fragment of the op table
      ([ot_view], [ot_dinject] through [injT]) the engine's direct fragment
      ([view_d], [dinject_d]); the cold clauses and cold branches
      ([Dsingleton]'s singleton step, [Dquot]'s quotient eliminators,
      [Dqnode], [Dcompare] at a quotient eliminator spine's type, [Dblock],
      [Dframes], [Dargs], the flexible cases of [Deqwhnf], η, the cases of
      [Dneutral] other than [HInd]/[HConstruct]) run [drbody]'s tree itself through
      [PartialDirect.run_t] ([restart_of]), so they follow the driver text
      by construction.
    - the op [whnf_d] ([Cwhnf]: the forcing),
      [apply_d] ([Capply]: the evaluator's [Eapply]), the evaluator block for [Cev]
      (E1: the load's sweep is not a call)
      ([ValueTreeEval.ev_d]); every other op call goes to the executable
      fixed point ([ops_d] = [fast_image] with these as fast answers).
    - fragments [bare_d]/[leaf_d] ([vbare_t]/[vleaf_t]) and [inj_d]
      ([injT]): a fragment function receives the domain of every call its
      tree makes and returns its result with [orec_returns].

    Proof obligations (Program): a call is below the current one, a value
    is the body's answer — by walking the body's tree along the branch
    equations ([inspect]) and the sub-results' graphs ([Ret] patterns),
    [orec_bind] of a fragment by its [orec_returns]; one tactic per kind
    ([dr_obl], [op_obl], [frag_pre]/[frag_post]).

    [f] is any body with [ev_body] on the evaluator calls ([ev_agrees]),
    [drbody O] on the driver calls and [VGTree]'s op bodies on the op
    calls (U7e's [ebody] at [otree]: every hypothesis is [eq_refl]).

    Adding a driver step (a new [drcall] constructor with its [drbody]
    clause, e.g. the quotient step [Dquot] next to [Dsingleton]): nothing
    to do here — [dr_d]'s catch-all branch runs it through [restart_of];
    if the step is hot, one more branch of [dr_d]'s [match] written in
    [drbody]'s text, as the others (its obligations are solved by
    [dr_obl] when the text follows [drbody] clause for clause). *)
From Stdlib Require Import List Bool Program Extraction.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.SafeChecker Require Import TemplateConversion.
From MetaRocq.Template Require TemplateBasicAst.
From MetaRocq.Lazy Require Import PartialLazy PartialDirect ValueSpec ValueCall ValueDriverTree.
From MetaRocq.Lazy Require ValueTreeEval VGTree ValueWhnf LazyReadback LazyFront.
From IL2 Require ILLazyMachine.
From IL2 Require ILLazyTree.

Set Default Goal Selector "!".
Import ListNotations.

(** *** The obligations: a call is below the current one / the answer is
    the body's, by walking [drbody]'s tree along the branch equations and
    the sub-results' graphs ([ValueTreeEval]'s method, with [tlt] and
    [orec_returns] for the fragments run by [run_t]). *)

Ltac hd t := lazymatch t with ?g _ => hd g | _ => t end.
Ltac ctor_term t := let h := hd t in is_constructor h.

Ltac heqs :=
  subst;
  repeat match goal with
  | H : ?a = ?b |- _ =>
      ctor_term b; (tryif ctor_term a then fail else (progress (rewrite H in * )))
  | H : ?a = ?b |- _ =>
      ctor_term a; (tryif ctor_term b then fail else (progress (rewrite <- H in * )))
  end.

(** The sub-results: a variable and its graph (the same call may occur
    with differently written result types, so match [proj1_sig] with its
    type arguments, then merge the variables of one call). *)
Ltac grab1 A Q t :=
  let h := fresh "g" in let y := fresh "y" in
  pose proof (@proj2_sig A Q t) as h; cbv beta in h; set (y := @proj1_sig A Q t) in *; clearbody y.

Ltac merge :=
  repeat match goal with
  | g1 : PartialLazy.graph _ ?x ?a, g2 : PartialLazy.graph _ ?x ?b |- _ =>
      is_var a; tryif constr_eq a b then fail else
      (pose proof (graph_functional _ _ _ _ g1 g2); subst a; clear g1)
  | g1 : orec_returns _ ?t ?a, g2 : orec_returns _ ?t ?b |- _ =>
      is_var a; tryif constr_eq a b then fail else
      (pose proof (returns_det _ _ _ _ g1 g2); subst a; clear g1)
  end.

Ltac grab :=
  repeat match goal with
  | |- context [@proj1_sig ?A ?Q ?t] => grab1 A Q t
  | H : context [@proj1_sig ?A ?Q ?t] |- _ => grab1 A Q t
  end; merge.

Ltac norm := cbn [orec_bind Thunk.Thunk.force Thunk.Thunk.pure]; heqs; cbn [orec_bind Thunk.Thunk.force Thunk.Thunk.pure];
  (* [Dcompare]'s [if negb qA] at [qA := true] ([vqok_t]'s answer, WP-Q Q7) *)
  try (change (negb true) with false; cbn [orec_bind Thunk.Thunk.force Thunk.Thunk.pure]).

(** WP-Q Q7: a rejection ([vreject_t]) on two views that are no quotient
    eliminator spines asks no node check ([vqok_t] answers [Some true] at
    once): it is the plain-view test alone ([vreject_d], the driver's
    rejection before Q7).  [dr_d]'s hot [HInd]/[HConstruct] branches of
    [Dneutral] answer through it. *)
Definition vreject_d (lookup : kername -> option Ast.Env.global_decl) (hK1 hK2 : vview) (r : option bool)
  : option bool :=
  match r with
  | Some false => if vplain (vinductive_g lookup) hK1 && vplain (vinductive_g lookup) hK2 then Some false else None
  | r => r
  end.

Lemma vreject_t_noq O U oracle m P Γv hK1 hK2 r :
  vquot_node (vconstant_g (ot_lookup O P)) hK1 = None -> vquot_node (vconstant_g (ot_lookup O P)) hK2 = None ->
  vreject_t O U oracle m P Γv hK1 hK2 r = o_ret (vreject_d (ot_lookup O P) hK1 hK2 r).
Proof.
  intros e1 e2. unfold vreject_t, vqok_t, vreject_d. rewrite e1, e2.
  destruct r as [[|]|]; [reflexivity| |reflexivity].
  destruct (_ && _); reflexivity.
Qed.

Ltac walk_lt :=
  norm;
  lazymatch goal with
  | |- tlt _ _ (o_rec _ _) => first [apply tlt_top | eapply tlt_rec; [once eassumption | walk_lt]]
  | |- tlt _ _ (o_lazy _ _ _) => first [apply tlt_lazy_top | eapply tlt_lazy; [once eassumption | walk_lt]]
  | |- tlt _ _ (o_tail _ _) => apply tlt_tail
  | |- tlt _ _ (orec_bind _ _) =>
      first [eapply tlt_bind_r; [once eassumption | walk_lt] | apply tlt_bind_l; assumption]
  | |- _ => assumption
  end.

Ltac walk_ret :=
  norm;
  lazymatch goal with
  | |- orec_returns _ (o_ret _) _ => apply returns_ret
  | |- orec_returns _ (o_rec _ _) _ => eapply returns_call; [once eassumption | walk_ret]
  | |- orec_returns _ (o_lazy _ _ _) _ => eapply returns_lazy; [once eassumption | walk_ret]
  | |- orec_returns _ (o_tail _ _) _ => eapply returns_tail; [once eassumption | apply returns_ret]
  | |- orec_returns _ (orec_bind _ _) _ => eapply orec_returns_bind; [once eassumption | walk_ret]
  | |- orec_returns _ (vreject_t _ _ _ _ _ _ _ _ _) _ =>
      rewrite vreject_t_noq by reflexivity; apply returns_ret
  | |- _ => assumption
  end.

(** Local functions stay opaque (their types carry what the obligations
    need); the other local definitions are substituted. *)
Ltac unlet :=
  repeat match goal with
  | x := _ : forall _, _ |- _ => clearbody x
  | x := _ |- _ => subst x
  end.

Ltac frag_pre :=
  intros; unlet; cbv beta iota zeta in *;
  repeat match goal with H : ValueTreeEval.Insp _ _ = _ |- _ => clear H end;
  grab; heqs;
  try match goal with
  | |- domain _ _ =>
      match goal with hd : forall y : ecall, tlt _ y _ -> domain _ y |- _ => apply hd end
  end.

Ltac frag_post := lazymatch goal with |- tlt _ _ _ => walk_lt | |- orec_returns _ _ _ => walk_ret end.

Section Disp.
Variable f : forall c : ecall, lorec ecall eresult (eresult c).
Hypothesis hf_kev : ILLazyTree.kev_agrees f.
(** Packet M: the hook calls answer nothing (ARCH-B gives their bodies). *)
Hypothesis hf_hk : forall kd q, f (Ckhook kd q) = o_ret (hkbot q).
Variable O : optree.
Hypothesis hf_dr : forall U oracle m P c, f (Cdr U oracle m P c) = drbody O U oracle m P c.
Hypothesis hf_whnf : forall P v, f (Cwhnf P v) = VGTree.whnf_body P v.
Hypothesis hf_apply : forall P v vs, f (Capply P v vs) = VGTree.apply_body ILLazyTree.ev_body P v vs.

Local Unset Program Cases.

(** ** The op calls in direct style: [whnf], [apply]; the evaluator block for [Cev]; the executable fixed
    point for the others *)

Lemma lt_of x y : tlt f y (f x) -> partial_lt f y x.
Proof. apply tlt_lt. Qed.

Lemma graph_of x v : orec_returns f (f x) v -> graph f x v.
Proof. exact (orec_returns_graph f x (f x) v). Qed.

Ltac op_unfold := unfold VGTree.whnf_body, VGTree.apply_body.

Ltac op_obl :=
  intros; unlet; cbv beta iota zeta in *;
  repeat match goal with H : ValueTreeEval.Insp _ _ = _ |- _ => clear H end;
  grab; heqs;
  lazymatch goal with
  | |- domain _ _ => eapply lt_preserves_domain; [eassumption|]; apply lt_of;
                     rewrite ?hf_whnf; op_unfold; walk_lt
  | |- partial_lt _ _ _ => apply lt_of; rewrite ?hf_whnf; op_unfold; walk_lt
  | |- PartialLazy.graph _ _ _ => apply graph_of; rewrite ?hf_whnf; op_unfold; walk_ret
  end.

Local Obligation Tactic := op_obl.

Import ValueTreeEval (Insp, inspect).

(** A call's answer with its graph, as a pattern: [match rt (whnf_d P v _)
    with Ret v g => …] binds the graph [g] without an equation that would
    mention the call's proof term (Program generalizes every equation into
    the later obligations; nested proof terms make the definition's
    type-checking blow up).  [ret] is a singleton type, unboxed by
    extraction, and [rt] is inlined. *)
Inductive ret {A : Type} (Q : A -> Prop) : Type := Ret (v : A) (g : Q v).
Arguments Ret {A Q}.
Definition rt {A : Type} {Q : A -> Prop} (s : {v : A | Q v}) : ret Q := Ret (proj1_sig s) (proj2_sig s).
Extraction Inline rt.

Lemma hf_ev : ILLazyTree.ev_agrees f.
Proof. intros F mr c. exact (hf_kev F mr ILLazyMachine.gr_none None c). Qed.

(** The hook calls in direct style (packet M: no answer). *)
Lemma hk_graph kd q : graph f (Ckhook kd q) (hkbot q).
Proof. apply graph_of. rewrite hf_hk. constructor. Qed.

Definition hk_dd kd q (acc : Acc (partial_lt f) (Ckhook kd q)) : {v : hkresult q | graph f (Ckhook kd q) v} :=
  @exist _ _ (hkbot q) (hk_graph kd q).

Definition evk_dd F mr gr kd c (h : domain f (Ckev F mr gr kd c)) : {v : evresult c | graph f (Ckev F mr gr kd c) v} :=
  ValueTreeEval.ev_d f hf_kev hk_dd F mr gr kd c (partial_lt_acc f _ h).

Definition ev_dd F mr c (h : domain f (Cev F mr c)) : {v : evresult c | graph f (Cev F mr c) v} :=
  evk_dd F mr ILLazyMachine.gr_none None c h.

Program Definition whnf_d P v (d : domain f (Cwhnf P v)) : {o : option tvalue | graph f (Cwhnf P v) o} :=
  let w := ILLazyMachine.force_val v in
  match inspect (ILLazyMachine.is_bot w) with
  | Insp true Hb0 => None
  | Insp false Hb0 => Some w
  end.

(** [apply]: the evaluator's [Eapply] block, post-processed ([pdef]). *)
Lemma apply_dom P v vs : domain f (Capply P v vs) -> domain f (Cev (pF P) (pmr P) (Eapply (pp_G P) v vs)).
Proof.
  intros [o h]. apply orec_graph_returns in h. unfold PartialLazy.graph in h.
  rewrite hf_apply in h. unfold VGTree.apply_body in h.
  destruct (orec_returns_bind_inv f _ _ _ h) as (x & hx & _).
  exists x. unfold PartialLazy.graph. rewrite hf_ev. apply (orec_returns_graph f (Cev _ _ _)). exact hx.
Qed.

Lemma apply_graph P v vs x : graph f (Cev (pF P) (pmr P) (Eapply (pp_G P) v vs)) x ->
  graph f (Capply P v vs) (pdef x).
Proof.
  intros h. unfold PartialLazy.graph in *. rewrite hf_apply. unfold VGTree.apply_body.
  rewrite hf_ev in h. apply (orec_returns_graph f (Capply _ _ _)).
  eapply orec_returns_bind; [exact (orec_graph_returns f (Cev _ _ _) _ _ h)|constructor].
Qed.

Definition apply_d P v vs (d : domain f (Capply P v vs)) : {o : option tvalue | graph f (Capply P v vs) o} :=
  let s := ev_dd (pF P) (pmr P) (Eapply (pp_G P) v vs) (apply_dom P v vs d) in
  @exist _ _ (pdef (proj1_sig s)) (apply_graph P v vs _ (proj2_sig s)).

Definition ops_sel (x : ecall) : bool :=
  match x with Ckev _ _ _ _ _ | Cwhnf _ _ | Capply _ _ _ => true | _ => false end.

Definition ops_fast (x : ecall) : ops_sel x = true -> domain f x -> oimage f (f x) :=
  match x as x0 return ops_sel x0 = true -> domain f x0 -> oimage f (f x0) with
  | Ckev F mr gr kd c => fun _ h => evk_dd F mr gr kd c h
  | Cwhnf P v => fun _ h => whnf_d P v h
  | Capply P v vs => fun _ h => apply_d P v vs h
  | _ => fun e _ => False_rect _ (Bool.diff_false_true e)
  end.

Definition ops_d (y : ecall) (dy : domain f y) : {v : eresult y | graph f y v} :=
  fast_image f ops_sel ops_fast y dy.

(** ** The op table's fragments: the view and the declared injection are
    run by [view_d] / [dinject_d], given with their result's
    [orec_returns]; [view_run] / [dinject_run] interpret the table's trees
    ([run_t]), an engine may pass direct-style ones
    ([ValueTreeEngine.pview_d]). *)

Definition view_run P w (hd : forall y, tlt f y (ot_view O P w) -> domain f y)
    : {hw : vview | orec_returns f (ot_view O P w) hw} :=
  run_t f (ot_view O P w) (fun y h => ops_d y (hd y h)).

Definition dinject_run P r j k env (hd : forall y, tlt f y (ot_dinject O P r j k env) -> domain f y)
    : {o : option tvalue | orec_returns f (ot_dinject O P r j k env) o} :=
  run_t f (ot_dinject O P r j k env) (fun y h => ops_d y (hd y h)).

Variable view_d : forall P w, (forall y, tlt f y (ot_view O P w) -> domain f y) ->
  {hw : vview | orec_returns f (ot_view O P w) hw}.
Variable dinject_d : forall P r j k env, (forall y, tlt f y (ot_dinject O P r j k env) -> domain f y) ->
  {o : option tvalue | orec_returns f (ot_dinject O P r j k env) o}.

(** ** Fragments of the driver's bodies in direct style: the leaf test
    [vleaf_t] (two [vbare_t]).  A fragment function receives the domain of
    every call its tree makes ([hd]) and returns its result with
    [orec_returns]. *)

Local Obligation Tactic := frag_pre; unfold vbare_t, whnfT; frag_post.

Program Definition bare_d (P : pprog) (v : tvalue) (hd : forall y, tlt f y (vbare_t O P v) -> domain f y)
    : {o : option nat | orec_returns f (vbare_t O P v) o} :=
  match rt (whnf_d P v _) with
  | Ret (Some w) Hw =>
    match rt (view_d P w (fun y h => _)) with
    | Ret (HLevel l, []) Hv =>
      match rt (ops_d (Cunfold1 P w) _ : {o : option (option tvalue) | graph f (Cunfold1 P w) o}) with
      | Ret (Some None) Hu => Some l
      | Ret _ Hu => None
      end
    | Ret _ Hv => None
    end
  | Ret None Hw => None
  end.

Local Obligation Tactic := frag_pre; unfold vleaf_t; frag_post.

Program Definition leaf_d (P : pprog) (A' : tvalue) (hA : vview) (v1 v2 : tvalue)
    (hd : forall y, tlt f y (vleaf_t O P A' hA v1 v2) -> domain f y)
    : {o : option (option bool) | orec_returns f (vleaf_t O P A' hA v1 v2) o} :=
  match rt (bare_d P v1 _) with
  | Ret o1 H1 =>
    match rt (bare_d P v2 _) with
    | Ret o2 H2 =>
      match inspect o1, inspect o2 with
      | Insp (Some l) E1, Insp (Some l') E2 => Some (if Nat.eqb l l' then Some true else vd6_g (ot_decl_of O P) A' hA)
      | Insp _ E1, Insp _ E2 => None
      end
    end
  end.

Local Obligation Tactic := frag_pre; unfold injT; frag_post.

Program Definition inj_d (P : pprog) (inj : injector) (j k : nat) (env : list tvalue)
    (hd : forall y, tlt f y (injT O P inj j k env) -> domain f y)
    : {o : option tvalue | orec_returns f (injT O P inj j k env) o} :=
  match inspect inj with
  | Insp (IjDecl r) Hi => dinject_d P r j k env (fun y h => _)
  | Insp (IjOf tel) Hi => run_t f (injT O P inj j k env) (fun y h => ops_d y (hd y h))
  end.

(** ** The driver *)

Lemma dr_lt U oracle m P c y : tlt f y (drbody O U oracle m P c) -> partial_lt f y (Cdr U oracle m P c).
Proof. intros h. apply tlt_lt. unfold PartialLazy.graph. rewrite hf_dr. exact h. Qed.

Lemma dr_graph U oracle m P c v : orec_returns f (drbody O U oracle m P c) v -> graph f (Cdr U oracle m P c) v.
Proof. intros h. unfold PartialLazy.graph. rewrite hf_dr. exact (orec_returns_graph f (Cdr U oracle m P c) _ v h). Qed.

Ltac dr_unfold := unfold drbody, bindO, andT, whnfT, applyT, plugT, callR, vqok_t.

Ltac dr_obl :=
  intros; unlet; cbv beta iota in *;
  repeat match goal with H : ValueTreeEval.Insp _ _ = _ |- _ => clear H end;
  grab; heqs;
  lazymatch goal with
  | |- domain _ _ => eapply lt_preserves_domain; [eassumption|]; apply dr_lt; dr_unfold; walk_lt
  | |- partial_lt _ _ _ => apply dr_lt; dr_unfold; walk_lt
  | |- PartialLazy.graph _ _ _ => apply dr_graph; dr_unfold; walk_ret
  end.

Local Obligation Tactic := dr_obl.

Abbreviation dres U oracle m P c := {v : drresult c | graph f (Cdr U oracle m P c) v} (only parsing).

(** The fallback for the clauses (and cold branches) not written out: the
    body run by [run_t], every nested call dispatched (driver calls to
    [dr_d] on [Acc_inv acc _], the others to [ops_d]).  A notation (not a
    local function) so that the extracted [dr_d] allocates no closure for
    it on the hot paths. *)
Abbreviation restart_of dr_d U oracle m P c acc d :=
  (let s := run_t f (drbody O U oracle m P c) (fun y h =>
      match y as y0 return partial_lt f y0 (Cdr U oracle m P c) -> {v : eresult y0 | graph f y0 v} with
      | Cdr U' oracle' m' P' c' => fun h' =>
          dr_d U' oracle' m' P' c' (Acc_inv acc h') (lt_preserves_domain f _ _ d h')
      | y0 => fun h' => ops_d y0 (lt_preserves_domain f _ _ d h')
      end (dr_lt U oracle m P c y h)) in
   @exist _ _ (proj1_sig s) (dr_graph U oracle m P c _ (proj2_sig s))) (only parsing).

Program Fixpoint dr_d U oracle m P (c : drcall) (acc : Acc (partial_lt f) (Cdr U oracle m P c))
    (d : domain f (Cdr U oracle m P c)) {struct acc} : dres U oracle m P c :=
  match c as c0 return c0 = c -> dres U oracle m P c0 with
  | Dreduce Γv delta v => fun Hc =>
    (* ARCH-S: one weak head and one view, handed to [Dquot]/[Dsingleton] and returned *)
    match rt (whnf_d P v _) with
    | Ret (Some w) Hw =>
      match rt (view_d P w (fun y h => _)) with
      | Ret hw Hhw =>
      match inspect delta with
      | Insp true Hd =>
        match inspect (vflex (fst hw)) with
        | Insp (Some _) Hf =>
          match rt (ops_d (Cunfold1 P w) _) with
          | Ret (Some (Some w')) Hu => dr_d U oracle m P (Dreduce Γv delta w') (Acc_inv acc _) _
          | Ret (Some None) Hu =>
            (* the rigid end ([stuck]): the quotient step, then the singleton step *)
            match rt (dr_d U oracle m P (Dquot Γv w hw) (Acc_inv acc _) _) with
            | Ret (Some (Some r)) Hq => dr_d U oracle m P (Dreduce Γv delta r) (Acc_inv acc _) _
            | Ret (Some None) Hq => dr_d U oracle m P (Dsingleton Γv delta w hw) (Acc_inv acc _) _
            | Ret None Hq => None
            end
          | Ret None Hu => None
          end
        | Insp None Hf =>
          match rt (dr_d U oracle m P (Dquot Γv w hw) (Acc_inv acc _) _) with
          | Ret (Some (Some r)) Hq => dr_d U oracle m P (Dreduce Γv delta r) (Acc_inv acc _) _
          | Ret (Some None) Hq => dr_d U oracle m P (Dsingleton Γv delta w hw) (Acc_inv acc _) _
          | Ret None Hq => None
          end
        end
      | Insp false Hd =>
          match rt (dr_d U oracle m P (Dquot Γv w hw) (Acc_inv acc _) _) with
          | Ret (Some (Some r)) Hq => dr_d U oracle m P (Dreduce Γv delta r) (Acc_inv acc _) _
          | Ret (Some None) Hq => dr_d U oracle m P (Dsingleton Γv delta w hw) (Acc_inv acc _) _
          | Ret None Hq => None
          end
      end
      end
    | Ret None Hw => None
    end

  | Dsingleton Γv delta w hK => fun Hc =>
    match inspect hK with
    | Insp (HCase _ _ _ (Some _) _ _ _ [(_, _)], _) Hk =>
        eq_rect_r (fun c1 => dres U oracle m P c1) (restart_of dr_d U oracle m P c acc d) Hc
    | Insp _ Hk => Some (w, hK)
    end

  | Dquot Γv w hK => fun Hc =>
    (* the common answer at a rigid end: no quotient eliminator, [Some None]
       (the eliminators themselves run [drbody]'s text, [restart_of]) *)
    match inspect hK with
    | Insp (HConst _ _, _) Hk =>
      match inspect (ot_decl_of O P w) with
      | Insp (Some (_, Ast.Env.ConstantDecl cb)) Hd =>
        match inspect (vquot_matched cb) with
        | Insp None Hm => Some None
        | Insp (Some _) Hm => eq_rect_r (fun c1 => dres U oracle m P c1) (restart_of dr_d U oracle m P c acc d) Hc
        end
      | Insp _ Hd => Some None
      end
    | Insp _ Hk => Some None
    end

  | Dtypes Γv A B => fun Hc =>
    match inspect (ot_fast O P A B) with
    | Insp true Hq => Some true
    | Insp false Hq => dr_d U oracle m P (Deqappr false Γv A B) (Acc_inv acc _) _
    end

  | Deqappr rec Γv v1 v2 => fun Hc =>
    match rt (dr_d U oracle m P (Dreduce Γv false v1) (Acc_inv acc _) _) with
    | Ret (Some (w1, hK1)) H1 =>
      match rt (dr_d U oracle m P (Dreduce Γv false v2) (Acc_inv acc _) _) with
      | Ret (Some (w2, hK2)) H2 => dr_d U oracle m P (Deqwhnf rec Γv w1 w2 hK1 hK2) (Acc_inv acc _) _
      | Ret None H2 => None
      end
    | Ret None H1 => None
    end

  | Dcompare Γv A s v1 v2 => fun Hc =>
    match inspect (ot_fast O P v1 v2) with
    | Insp true Hq => Some true
    | Insp false Hq =>
    match inspect (Sort.is_sprop s) with
    | Insp true Hs => Some true
    | Insp false Hs =>
    match rt (dr_d U oracle m P (Dreduce Γv true A) (Acc_inv acc _) _) with
    | Ret (Some (A', hA)) HA =>
      match inspect (negb (vplain (vinductive_g (ot_lookup O P)) hA)) with
      | Insp true Hp => None
      | Insp false Hp =>
      (* WP-Q Q7 ([vqok_t]): a quotient eliminator spine's node check runs
         [drbody]'s text *)
      match inspect (vquot_node (vconstant_g (ot_lookup O P)) hA) with
      | Insp (Some _) Hq => eq_rect_r (fun c1 => dres U oracle m P c1) (restart_of dr_d U oracle m P c acc d) Hc
      | Insp None Hq =>
      match rt (leaf_d P A' hA v1 v2 (fun y h => _)) with
      | Ret (Some r) Hl => r
      | Ret None Hl =>
        match inspect hA with
        | Insp (HProd na dom cod, []) Hh =>
          let x := ot_fresh O P #|Γv| in
          match rt (apply_d P v1 [x] _) with
          | Ret (Some w1) H1 =>
            match rt (apply_d P v2 [x] _) with
            | Ret (Some w2) H2 =>
              match rt (apply_d P cod [x] _) with
              | Ret (Some c') H3 => dr_d U oracle m P (Dcompare (dom :: Γv) c' s w1 w2) (Acc_inv acc _) _
              | Ret None H3 => None
              end
            | Ret None H2 => None
            end
          | Ret None H1 => None
          end
        | Insp (HInd i u, K) Hh =>
          match inspect (vdecl_ind_g (ot_decl_of O P) A' i) with
          | Insp (Some (md, id)) Hd =>
            match inspect (template_eta_record id) with
            | Insp true He => vno_reject (dr_d U oracle m P (Deqappr true Γv v1 v2) (Acc_inv acc _) _ : option bool)
            | Insp false He => dr_d U oracle m P (Deqappr false Γv v1 v2) (Acc_inv acc _) _
            end
          | Insp None Hd => None
          end
        | Insp _ Hh => dr_d U oracle m P (Deqappr false Γv v1 v2) (Acc_inv acc _) _
        end
      end
      end
      end
    | Ret None HA => None
    end
    end
    end

  | Dtelescope Γv values tel inj j xs ys => fun Hc =>
    match inspect tel with
    | Insp [] Ht =>
      match inspect xs with
      | Insp [] Hx =>
        match inspect ys with
        | Insp [] Hy => Some true
        | Insp (_ :: _) Hy => Some false
        end
      | Insp (_ :: _) Hx => Some false
      end
    | Insp (dcl :: tel') Ht =>
      match inspect (TemplateBasicAst.decl_body dcl) with
      | Insp (Some _) Hb =>
        match rt (inj_d P inj j #|Γv| values (fun y h => _)) with
        | Ret (Some bv) Hi => dr_d U oracle m P (Dtelescope Γv (bv :: values) tel' inj (S j) xs ys) (Acc_inv acc _) _
        | Ret None Hi => None
        end
      | Insp None Hb =>
        match inspect xs with
        | Insp (x0 :: xs') Hx =>
          match inspect ys with
          | Insp (y0 :: ys') Hy =>
            match rt (inj_d P inj j #|Γv| values (fun y h => _)) with
            | Ret (Some ty) Hi =>
              match rt (dr_d U oracle m P (Dcompare Γv ty
                       (template_relevance_sort dcl.(TemplateBasicAst.decl_name).(binder_relevance)) x0 y0) (Acc_inv acc _) _
                      ) with
              | Ret (Some true) Hq =>
                  dr_d U oracle m P (Dtelescope Γv (x0 :: values) tel' inj (S j) xs' ys') (Acc_inv acc _) _
              | Ret (Some false) Hq => Some false
              | Ret None Hq => None
              end
            | Ret None Hi => None
            end
          | Insp [] Hy => Some false
          end
        | Insp [] Hx => Some false
        end
      end
    end

  | Deqwhnf rec Γv w1 w2 hK1 hK2 => fun Hc =>
      match inspect (vflex (fst hK1)) with
      | Insp None Hf1 =>
        match inspect (vflex (fst hK2)) with
        | Insp None Hf2 => dr_d U oracle m P (Drigid rec Γv w1 w2 hK1 hK2) (Acc_inv acc _) _
        | Insp (Some _) Hf2 => eq_rect_r (fun c1 => dres U oracle m P c1) (restart_of dr_d U oracle m P c acc d) Hc
        end
      | Insp (Some _) Hf1 => eq_rect_r (fun c1 => dres U oracle m P c1) (restart_of dr_d U oracle m P c acc d) Hc
      end

  | Drigid rec Γv w1 w2 hK1 hK2 => fun Hc =>
    match inspect hK1, inspect hK2 with
    | Insp (HSort s1, []) E1, Insp (HSort s2, []) E2 => U.(template_sort_compare) s1 s2
    | Insp (HProd na dom cod, []) E1, Insp (HProd na' dom' cod', []) E2 =>
      match inspect (eqb na.(binder_relevance) na'.(binder_relevance)) with
      | Insp true He =>
        match rt (dr_d U oracle m P (Dtypes Γv dom dom') (Acc_inv acc _) _) with
        | Ret (Some true) Ht =>
          let x := ot_fresh O P #|Γv| in
          match rt (apply_d P cod [x] _) with
          | Ret (Some c1) H1 =>
            match rt (apply_d P cod' [x] _) with
            | Ret (Some c2) H2 => dr_d U oracle m P (Dtypes (dom :: Γv) c1 c2) (Acc_inv acc _) _
            | Ret None H2 => None
            end
          | Ret None H1 => None
          end
        | Ret (Some false) Ht => Some false
        | Ret None Ht => None
        end
      | Insp false He => Some false
      end
    | Insp _ E1, Insp _ E2 =>
      match inspect (rec && xorb (vctor hK1) (vctor hK2)) with
      | Insp true Hr => eq_rect_r (fun c1 => dres U oracle m P c1) (restart_of dr_d U oracle m P c acc d) Hc
      | Insp false Hr => dr_d U oracle m P (Dneutral Γv w1 w2 hK1 hK2) (Acc_inv acc _) _
      end
    end

  | Dneutral Γv w1 w2 hK1 hK2 => fun Hc =>
      (* ARCH-S: [w1] a weak head, no weak head re-taken *)
      match inspect hK1, inspect hK2 with
      | Insp (HInd i u, K1) E1, Insp (HInd i' u', K2) E2 =>
        match inspect (if vsame_g (ot_decl_of O P) w1 w2 then true else eqb i i') with
        | Insp true Hs =>
          match inspect (U.(template_instance_compare) u u') with
          | Insp (Some true) Hu =>
            match inspect (ot_tele O P (DInd w1)) with
            | Insp (Some tel) Ht =>
              match inspect (vsplit_args (vnorm K1)) with
              | Insp (Some a1) Ha1 =>
                match inspect (vsplit_args (vnorm K2)) with
                | Insp (Some a2) Ha2 =>
                    vreject_d (ot_lookup O P) hK1 hK2
                      (dr_d U oracle m P (Dtelescope Γv [] tel (IjDecl (DInd w1)) 0 a1 a2) (Acc_inv acc _) _ : option bool)
                | Insp None Ha2 => vreject_d (ot_lookup O P) hK1 hK2 None
                end
              | Insp None Ha1 => vreject_d (ot_lookup O P) hK1 hK2 None
              end
            | Insp None Ht => vreject_d (ot_lookup O P) hK1 hK2 None
            end
          | Insp (Some false) Hu => vreject_d (ot_lookup O P) hK1 hK2 (Some false)
          | Insp None Hu => vreject_d (ot_lookup O P) hK1 hK2 None
          end
        | Insp false Hs => vreject_d (ot_lookup O P) hK1 hK2 (Some false)
        end
      | Insp (HConstruct i k u, K1) E1, Insp (HConstruct i' k' u', K2) E2 =>
        match inspect (if vsame_g (ot_decl_of O P) w1 w2 then true else eqb i i' && Nat.eqb k k') with
        | Insp true Hs =>
          match inspect (U.(template_instance_compare) u u') with
          | Insp (Some true) Hu =>
            match inspect (ot_tele O P (DCtor w1)) with
            | Insp (Some tel) Ht =>
              match inspect (vsplit_args (vnorm K1)) with
              | Insp (Some a1) Ha1 =>
                match inspect (vsplit_args (vnorm K2)) with
                | Insp (Some a2) Ha2 =>
                    vreject_d (ot_lookup O P) hK1 hK2
                      (dr_d U oracle m P (Dtelescope Γv [] tel (IjDecl (DCtor w1)) 0 a1 a2) (Acc_inv acc _) _ : option bool)
                | Insp None Ha2 => vreject_d (ot_lookup O P) hK1 hK2 None
                end
              | Insp None Ha1 => vreject_d (ot_lookup O P) hK1 hK2 None
              end
            | Insp None Ht => vreject_d (ot_lookup O P) hK1 hK2 None
            end
          | Insp (Some false) Hu => vreject_d (ot_lookup O P) hK1 hK2 (Some false)
          | Insp None Hu => vreject_d (ot_lookup O P) hK1 hK2 None
          end
        | Insp false Hs => vreject_d (ot_lookup O P) hK1 hK2 (Some false)
        end
      | Insp _ E1, Insp _ E2 => eq_rect_r (fun c1 => dres U oracle m P c1) (restart_of dr_d U oracle m P c acc d) Hc
      end

  | c0 => fun Hc => eq_rect_r (fun c1 => dres U oracle m P c1) (restart_of dr_d U oracle m P c acc d) Hc
  end eq_refl.

End Disp.
