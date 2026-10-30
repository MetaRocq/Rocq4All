(** * Closure typing, the generic il2 family (packet W1, [lazy/gates/W-PLAN.md] §3.2–3.4)

    il2 knows no typing.  What it proves once is the induction over the
    evaluator: a family of Type-valued predicates on machine
    configurations ([tfam], indexed by an abstract [X] — at the PCUIC
    instance the pair (term, type) of [ValueTypedRowsEval.ceval]), one
    hypothesis per clause of [eval]/[apply]/[evargs]/[evfields]/
    [mkthunk(s)]/[bind_ctx]/[grab]/[bind_nest]/[enter_fix]/[grabrec]
    ([trows]: "the row's input configuration is in the family ⇒ its
    sub-configurations are, and given that their results are [tf_val], so
    is its output"), and the theorems [eval_typed], [apply_typed],
    [force_val_typed], [whnf_typed], [tlink_typed].

    The rows carry no untyped premise: the untyped invariant
    ([ILLazyInv.ktwf], closedness) is carried by the typed specs
    themselves, and every machine fact the rows need is in their
    statement (the thunks' forcing clause [tk_ok], the case fields
    [case_ok], the branch context [ctx_ok]).  All content is in the
    instance's row proofs (W2).  The family's [R] is [ILLazySound]'s
    abstract reduction; at [gr_none]/[hk_none] and [R := ired_nb] (§16,
    review F1) the untyped side's thunk chains are [ired_nb] chains.

    No cofixpoint rows (W-PLAN §14): the machine has no cofixpoint clause.

    Proof discipline (F-PLAN): no [cbn]/[simpl]/[reflexivity] through a
    machine call; one step is unfolded by [ILLazySound]'s [_S] lemmas and
    the [_0] lemmas below. *)

From Stdlib Require Import List Arith PArith Lia Relations.
From MetaRocq.Utils Require Import MRPrelude All_Forall.
From MetaRocq.Common Require Import BasicAst.
From IL2 Require Import IL ILRed ILMachine ILDecode Thunk ILLazyMachine ILLazyDecode ILLazyInv ILLazySound.
Import ListNotations.

Set Default Goal Selector "!".
Open Scope bool_scope.

Local Arguments Thunk.force : simpl never.
Local Arguments Thunk.delay : simpl never.
Local Arguments Thunk.pure : simpl never.

(** ** 0. One step at fuel [0]: [ILLazyMachine.M]'s [eval_0], [apply_0], …
    (packet F: the machine's equations). *)

(** ** 1. The family *)

(** [tf_eval t env args x]: the configuration [eval t env args] at index
    [x]; [tf_apply v args x]: [apply v args]; [tf_val x v]: a value typed at
    [x]; [tf_nest fn t env rest all skip x]: the β-nest configuration of
    [grab]/[bind_nest] (the register [fn] applied to [all]; [t] in [env]
    still to be applied to [rest]); [tf_slot g v]: a global table slot. *)
Record tfam (X : Type) := {
  tf_eval  : il -> list tvalue -> list tvalue -> X -> Type;
  tf_apply : tvalue -> list tvalue -> X -> Type;
  tf_val   : X -> tvalue -> Type;
  tf_nest  : tvalue -> il -> list tvalue -> list tvalue -> list tvalue -> bool -> X -> Type;
  tf_slot  : gidx -> tvalue -> Type }.
Arguments tf_eval {X}. Arguments tf_apply {X}. Arguments tf_val {X}. Arguments tf_nest {X}. Arguments tf_slot {X}.

(** The machine-side shapes the rows speak of. *)
Section Shapes.
Context {X : Type} (T : tfam X).
Local Abbreviation E := (tf_eval T).
Local Abbreviation V := (tf_val T).

(** [to x' x]: a value at [x'] is one at [x] (W2: [post_rs]). *)
Definition to (x' x : X) : Type := forall v, V x' v -> V x v.

(** A thunk of [p] in [e]: forcing it gives nothing, or a non-thunk value
    typed at every index [p] is evaluated at (§3.3's thunk clause). *)
Definition tk_ok (p : il) (e : list tvalue) (th : Thunk.thunk tvalue) : Type :=
  forall x, E p e [] x ->
    (Thunk.force th = Tbot) + (V x (Thunk.force th) * (is_thunk (Thunk.force th) = false)).

(** [mkthunks ps e]'s result. *)
Definition mk_ok (ps : list il) (e : list tvalue) (vs : list tvalue) : Type :=
  All2 (fun p v => ∑ th, (v = Tthunk (None, p, e) th) * tk_ok p e th) ps vs.

(** [bind_ctx _ parv cx rf]'s result: a let binder is a thunk of its body
    over the context so far and the parameters, an assumption the next
    field. *)
Inductive ctx_ok (parv : list tvalue) : list (aname * option il) -> list tvalue -> list tvalue -> Type :=
| ctx_nil rf : ctx_ok parv [] rf []
| ctx_let na bd cx rf s th : ctx_ok parv cx rf s -> tk_ok bd (s ++ List.rev parv) th ->
    ctx_ok parv ((na, Some bd) :: cx) rf (Tthunk (None, bd, s ++ List.rev parv) th :: s)
| ctx_ass na cx a rf s : ctx_ok parv cx rf s -> ctx_ok parv ((na, None) :: cx) (a :: rf) (a :: s).

(** [case_fields npar sc] (ILLazySound): the fields a branch binds. *)
Definition case_ok (mr : mreadings) (npar : nat) (sc : tvalue) (fields : list tvalue) : Type :=
  match sc with
  | Tblock _ np bt prho fs =>
      if Nat.leb np npar then fields = skipn (npar - np) fs
      else ∑ ths, mk_ok (skipn npar (tblock_pars np bt)) prho ths * (fields = ths ++ fs)
  | Taccu _ cargs => fields = skipn npar cargs
  | _ => fields = []
  end.

(** A typed global table. *)
Definition gtyped (G : gtab) : Type := forall g v, gget G g = Some v -> tf_slot T g v.
End Shapes.

(** ** 2. The rows *)

Section Rows.
Variables (F : flags) (mr : mreadings) (gr : grules) (hk : hooks).
Context {X : Type} (T : tfam X).
Local Abbreviation E := (tf_eval T).
Local Abbreviation Ap := (tf_apply T).
Local Abbreviation V := (tf_val T).
Local Abbreviation N := (tf_nest T).
Local Abbreviation to := (to T).
Local Abbreviation tk_ok := (tk_ok T).
Local Abbreviation mk_ok := (mk_ok T).
Local Abbreviation ctx_ok := (ctx_ok T).
Local Abbreviation case_ok := (case_ok T mr).
Local Abbreviation gtyped := (gtyped T).

(** the field a projection selects *)
Definition pidx (p : gidx) : nat := pr_npars (mr_rd mr) p + pr_arg (mr_rd mr) p.

(** The continuation of a match once its scrutinee is a typed value [sc]. *)
Record case_k (n : nat) (G : gtab) (ci : cinfo) (pars : list il) (pr : il) (brs : list ibranch)
    (env args : list tvalue) (x : X) (sc : tvalue) : Type := {
  ck_iota : forall ctx b fields, iota_br F mr ci brs sc = Some (ctx, b) -> has_let ctx = false ->
    case_ok (ci_npar_i ci) sc fields -> ∑ x', E b (List.rev_append fields env) args x' * to x' x;
  ck_iota_let : forall ctx b fields parv bound, iota_br F mr ci brs sc = Some (ctx, b) -> has_let ctx = true ->
    case_ok (ci_npar_i ci) sc fields -> mk_ok pars env parv -> ctx_ok parv ctx (List.rev fields) bound ->
    ∑ x', E b (bound ++ env) args x' * to x' x;
  ck_sing0 : forall b, iota_br F mr ci brs sc = None -> sing_fires F gr ci brs = Some (0, b) ->
    ∑ x', E b env args x' * to x' x;
  ck_guard : forall k b, gtyped G -> iota_br F mr ci brs sc = None -> sing_fires F gr ci brs = Some (S k, b) ->
    hk_guard hk n G ci pars pr sc brs env = Some true -> ∑ x', E b env args x' * to x' x;
  ck_stuck : iota_br F mr ci brs sc = None -> V x (Taccu (TAswitch ci pars pr sc brs env) args) }.

(** The continuation of a projection once its scrutinee is a typed value [sc]. *)
Record proj_k (p : gidx) (args : list tvalue) (x : X) (sc : tvalue) : Type := {
  pk_par : forall r np bt prho fs q th, proj_fires F mr p sc = true -> sc = Tblock r np bt prho fs ->
    pidx p < np -> nth_error (tblock_pars np bt) (pidx p) = Some q -> tk_ok q prho th ->
    Ap (Tthunk (None, q, prho) th) args x;
  pk_field : forall r np bt prho fs a, proj_fires F mr p sc = true -> sc = Tblock r np bt prho fs ->
    np <= pidx p -> nth_error fs (pidx p - np) = Some a -> Ap a args x;
  pk_accu : forall a0 cargs a, proj_fires F mr p sc = true -> sc = Taccu a0 cargs ->
    nth_error cargs (pidx p) = Some a -> Ap a args x;
  pk_stuck : V x (Taccu (TAproj p sc) args) }.

Record trows : Type := {
  (** [eval], by the code's head *)
  H_rel : forall i env args x v, E (Irel i) env args x -> inth i env = Some v -> Ap v args x;
  H_atom_glob : forall g env args x v, E (Iatom g) env args x -> tf_slot T g v ->
    Ap v args x + ((v = Taccu (TAid g) []) * (quot_pos gr (TAid g) = None) * V x (Taccu (TAid g) args));
  H_atom_free : forall g env args x, E (Iatom g) env args x -> f_delta F g = false ->
    Ap (Taccu (TAid g) []) args x + ((quot_pos gr (TAid g) = None) * V x (Taccu (TAid g) args));
  H_prod : forall na A B env args x, E (Iprod na A B) env args x ->
    (args = []) * ∑ x0, E A env [] x0 *
      (forall vA, vA <> Tbot -> V x0 vA -> V x (Tprod na vA (Tclos (Ilam na A B) env)));
  H_lam : forall na A b env args x, E (Ilam na A b) env args x -> Ap (Tclos (Ilam na A b) env) args x;
  H_let_zeta : forall na d A b env args x, E (Ilet na d A b) env args x -> f_zeta F = true ->
    ∑ x0, E d env [] x0 * (forall vd, vd <> Tbot -> V x0 vd -> ∑ x', E b (vd :: env) args x' * to x' x);
  H_let_accu : forall na d A b env args x, E (Ilet na d A b) env args x -> f_zeta F = false ->
    V x (Taccu (TAlet na d A b env) args);
  H_app : forall f a env args x, E (Iapp f a) env args x -> ctor_head f = None ->
    ∑ x0, E a env [] x0 * (forall va, va <> Tbot -> V x0 va -> ∑ x', E f env (va :: args) x' * to x' x);
  H_ctor_block : forall f a r env args x, E (Iapp f a) env args x -> ctor_head f = Some r ->
    spine_len (Iapp f a) = mr_npars mr r + mr_arity mr r ->
    ∑ xs, All2 (fun t x0 => E t env [] x0) (lastn (mr_arity mr r) (spine_args (Iapp f a))) xs *
      (forall fs, All2 V xs fs ->
         Ap (Tblock r (mr_npars mr r) (Iapp f a) (tblock_env (Iapp f a) (mr_arity mr r) env) fs) args x);
  H_ctor_spine : forall f a r env args x, E (Iapp f a) env args x -> ctor_head f = Some r ->
    spine_len (Iapp f a) <> mr_npars mr r + mr_arity mr r ->
    ∑ xs, All2 (fun t x0 => E t env [] x0) (spine_args (Iapp f a)) xs *
      (forall vs, All2 V xs vs -> ∑ x', E (Ictor r) env (vs ++ args) x' * to x' x);
  H_ctor0 : forall r env args x, E (Ictor r) env args x -> mr_npars mr r + mr_arity mr r = 0 ->
    Ap (Tblock r 0 (Ictor r) [] []) args x;
  H_ctor_accu : forall r env args x, E (Ictor r) env args x -> mr_npars mr r + mr_arity mr r <> 0 ->
    V x (Taccu (TActor r) args);
  H_case : forall n G ci pars pr c brs env args x, E (Icase ci pars pr c brs) env args x ->
    ∑ x0, E c env [] x0 *
      (forall sc, sc <> Tbot -> is_thunk sc = false -> V x0 sc -> case_k n G ci pars pr brs env args x sc);
  H_proj : forall p c env args x, E (Iproj p c) env args x ->
    ∑ x0, E c env [] x0 * (forall sc, sc <> Tbot -> is_thunk sc = false -> V x0 sc -> proj_k p args x sc);
  H_fix : forall mfix i env args x, E (Ifix mfix i) env args x -> Ap (Tfix mfix env i) args x;
  H_ithunk : forall p env args x, E (Ithunk p) env args x ->
    forall th, tk_ok p env th -> Ap (Tthunk (None, p, env) th) args x;
  H_iforce : forall p env args x, E (Iforce p) env args x ->
    ∑ x0, E p env [] x0 * (forall v, v <> Tbot -> V x0 v ->
      (force_val v = Tbot) + ∑ x', Ap (force_val v) args x' * to x' x);
  (** values *)
  H_force : forall x h th, V x (Tthunk h th) -> Thunk.force th <> Tbot -> V x (Thunk.force th);
  (** [apply], by the value's head *)
  H_apply_nil : forall v x, Ap v [] x -> V x v;
  H_apply_thunk : forall h th a args x, Ap (Tthunk h th) (a :: args) x ->
    (Thunk.force th = Tbot) + ∑ x', Ap (Thunk.force th) (a :: args) x' * to x' x;
  H_clos : forall t rho all x, Ap (Tclos t rho) all x -> N (Tclos t rho) t rho all all false x;
  H_pap : forall f pargs skip a args x, Ap (Tpap f pargs skip) (a :: args) x -> Ap f (pargs ++ a :: args) x;
  H_apply_block : forall r np bt prho fs a args x ths, Ap (Tblock r np bt prho fs) (a :: args) x ->
    mk_ok (tblock_pars np bt) prho ths -> V x (Taccu (TActor r) (ths ++ fs ++ a :: args));
  H_apply_prod : forall na vA vB a args x, Ap (Tprod na vA vB) (a :: args) x ->
    V x (Taccu (TAapp (Tprod na vA vB)) (a :: args));
  H_accumulate : forall a0 old a args x, Ap (Taccu a0 old) (a :: args) x -> V x (Taccu a0 (old ++ a :: args));
  H_quot : forall n G a0 old a args x p node fn w m3, gtyped G -> Ap (Taccu a0 old) (a :: args) x ->
    quot_pos gr a0 = Some p -> nth_error (old ++ a :: args) p = Some node ->
    nth_error (old ++ a :: args) 3 = Some fn -> hk_whnf hk n G node = Some w -> quot_mk_arg gr w = Some m3 ->
    ∑ x', Ap fn (m3 :: skipn (S p) (old ++ a :: args)) x' * to x' x;
  (** the β-nest ([grab], [bind_nest]) *)
  H_nest_beta : forall fn na A b env a rest all skip x, f_beta F = true ->
    N fn (Ilam na A b) env (a :: rest) all skip x -> ∑ x', N fn b (a :: env) rest all skip x' * to x' x;
  H_nest_pap : forall fn na A b env all skip x, f_beta F = true ->
    N fn (Ilam na A b) env [] all skip x -> V x (Tpap fn all skip);
  H_nest_body : forall fn t env rest all skip x, is_lam t = false ->
    N fn t env rest all skip x -> ∑ x', E t env rest x' * to x' x;
  H_nest_accu : forall fn na A b env all skip x, f_beta F = false ->
    N fn (Ilam na A b) env all all skip x -> V x (Taccu (TAclos fn) all);
  (** fixpoints ([enter_fix], [grabrec]) *)
  H_fix_force : forall mfix rho i d all h th x, Ap (Tfix mfix rho i) all x -> nth_error mfix i = Some d ->
    nth_error all (fd_rarg d) = Some (Tthunk h th) -> Thunk.force th <> Tbot ->
    ∑ x', Ap (Tfix mfix rho i) (treplace (fd_rarg d) (Thunk.force th) all) x' * to x' x;
  H_fix_unfold : forall mfix rho i d all a x, Ap (Tfix mfix rho i) all x -> nth_error mfix i = Some d ->
    f_fix F = true -> fd_rel_ok d = true -> nth_error all (fd_rarg d) = Some a -> tis_ctor a = true ->
    ∑ x', N (Tfix mfix rho i) (fd_body d) (tfix_env_from mfix rho (length mfix)) all all true x' * to x' x;
  H_fix_accu_clos : forall mfix rho i d all a x, Ap (Tfix mfix rho i) all x -> nth_error mfix i = Some d ->
    f_fix F = true -> fd_rel_ok d = true -> nth_error all (fd_rarg d) = Some a -> tis_ctor a = true ->
    f_beta F = false -> tnest_arity (fd_body d) <> 0 ->
    V x (Taccu (TAclos (Tclos (fd_body d) (tfix_env_from mfix rho (length mfix)))) all);
  H_fix_pap : forall mfix rho i d all x, Ap (Tfix mfix rho i) all x -> nth_error mfix i = Some d ->
    length all <= fd_rarg d -> V x (Tpap (Tfix mfix rho i) all false);
  H_fix_stuck : forall mfix rho i d all recarg x, Ap (Tfix mfix rho i) all x -> nth_error mfix i = Some d ->
    nth_error all (fd_rarg d) = Some recarg -> (f_fix F && fd_rel_ok d && tis_ctor recarg) = false ->
    V x (Taccu (TAfix recarg (Tpap (Tfix mfix rho i) (firstn (fd_rarg d) all) true)) (skipn (S (fd_rarg d)) all)) }.
End Rows.

(** ** 3. The induction *)

Section Typed.
Variables (F : flags) (dA : gidx -> bool) (Ft : flags) (mr : mreadings) (glob : gidx -> il).
Variables (gr : grules) (hk : hooks).

(** [ILLazySound]'s hypotheses, verbatim. *)
Variable R : il -> il -> Prop.
Hypothesis R_refl : forall t, R t t.
Hypothesis R_trans : forall t u v, R t u -> R u v -> R t v.
Hypothesis HR_F : forall t u, ired_nb (mr_rd mr) glob F t u -> R t u.
Hypothesis R_mkIApps_head : forall f f' args, R f f' -> R (mkIApps f args) (mkIApps f' args).
Hypothesis R_app_r : forall f a a', R a a' -> R (Iapp f a) (Iapp f a').
Hypothesis R_case_scr : forall ci pars pr c c' brs, R c c' -> R (Icase ci pars pr c brs) (Icase ci pars pr c' brs).
Hypothesis R_let_d : forall na d d' A b, R d d' -> R (Ilet na d A b) (Ilet na d' A b).
Hypothesis R_prod_l : forall na A A' B, R A A' -> R (Iprod na A B) (Iprod na A' B).
Hypothesis R_proj : forall p c c', R c c' -> R (Iproj p c) (Iproj p c').

Local Abbreviation twf := (ILLazyInv.ktwf F dA Ft mr R).
Local Abbreviation gtab_ok := (ILLazyInv.kgtab_ok F dA Ft mr R).

Hypothesis KR_sing0 : forall es ci pars pr tv brs b,
  sing_fires F gr ci brs = Some (0, b) -> forallb (iclosed 0) es = true ->
  switch_closed (length es) ci pars pr brs = true -> iclosed 0 tv = true ->
  R (switch_term es ci pars pr tv brs) (dsubst es 0 b).
Hypothesis KR_guard : forall n G ci pars pr sc brs env k b,
  hk_guard hk n G ci pars pr sc brs env = Some true -> sing_fires F gr ci brs = Some (S k, b) ->
  gtab_ok G -> twf sc -> is_thunk sc = false -> Forall twf env -> switch_closed (length env) ci pars pr brs = true ->
  forall es tv, tdecs env es -> tdec sc tv -> R (switch_term es ci pars pr tv brs) (dsubst es 0 b).
Hypothesis KR_whnf : forall n G v w, hk_whnf hk n G v = Some w -> gtab_ok G -> twf v ->
  twf w /\ forall T, tdec v T -> exists u, tdec w u /\ R T u.
Hypothesis KR_quot : forall q p mk ts M1 M2 M3 T3,
  quot_pos gr (TAid q) = Some p -> gr_quot gr mk = Some QRmk -> length ts = p -> nth_error ts 3 = Some T3 ->
  forallb (iclosed 0) ts = true -> iclosed 0 M1 = true -> iclosed 0 M2 = true -> iclosed 0 M3 = true ->
  R (mkIApps (Iatom q) (ts ++ [mkIApps (Iatom mk) [M1; M2; M3]])) (Iapp T3 M3).

(** The untyped soundness, at every fuel ([ILLazySound.all_spec_all]). *)
Lemma U : forall n, all_spec F dA Ft mr gr hk R n.
Proof.
  exact (all_spec_all F dA Ft mr glob gr hk R R_refl R_trans HR_F R_mkIApps_head R_app_r R_case_scr
           R_let_d R_prod_l R_proj KR_sing0 KR_guard KR_whnf KR_quot).
Qed.


Context {X : Type} (T : tfam X) (RW : trows F mr gr hk T).
Local Abbreviation E := (tf_eval T).
Local Abbreviation Ap := (tf_apply T).
Local Abbreviation V := (tf_val T).
Local Abbreviation N := (tf_nest T).
Local Abbreviation to := (to T).
Local Abbreviation tk_ok := (tk_ok T).
Local Abbreviation mk_ok := (mk_ok T).
Local Abbreviation ctx_ok := (ctx_ok T).
Local Abbreviation case_ok := (case_ok T mr).
Local Abbreviation gtyped := (gtyped T).
Local Abbreviation pap_ok := (ILLazyInv.pap_ok F).

(** [force_val] keeps the family (row [H_force]). *)
Lemma force_val_typed : forall x v, V x v -> force_val v <> Tbot -> V x (force_val v).
Proof.
  intros x v Hv Hne. destruct v as [| | |[[og p] e] th| | | |]; try exact Hv.
  exact (@H_force F mr gr hk X T RW x _ th Hv Hne).
Qed.

(** The typed specs: [ILLazySound]'s premises, a typed table, the
    configuration in the family; the result typed. *)
Definition t_eval (n : nat) : Type := forall G t env args x,
  gtab_ok G -> Forall twf env -> Forall twf args ->
  iclosed (length env) t = true -> ifix_ok t = true -> gtyped G -> E t env args x ->
  eval F mr gr hk n G t env args <> Tbot -> V x (eval F mr gr hk n G t env args).

Definition t_apply (n : nat) : Type := forall G v args x,
  gtab_ok G -> twf v -> Forall twf args -> gtyped G -> Ap v args x ->
  apply F mr gr hk n G v args <> Tbot -> V x (apply F mr gr hk n G v args).

Definition t_evargs (n : nat) : Type := forall G l env xs vs,
  gtab_ok G -> Forall twf env ->
  forallb (iclosed (length env)) l = true -> forallb ifix_ok l = true -> gtyped G ->
  All2 (fun t x0 => E t env [] x0) l xs -> evargs F mr gr hk n G l env = Some vs -> All2 V xs vs.

Definition t_evfields (n : nat) : Type := forall G t k env acc xs xacc fs,
  gtab_ok G -> Forall twf env -> iclosed (length env) t = true -> ifix_ok t = true -> gtyped G ->
  All2 (fun t x0 => E t env [] x0) (lastn k (spine_args t)) xs -> All2 V xacc acc ->
  evfields F mr gr hk n G t k env acc = Some fs -> All2 V (xs ++ xacc) fs.

Definition t_mkthunk (n : nat) : Type := forall G p e,
  gtab_ok G -> Forall twf e -> iclosed (length e) p = true -> ifix_ok p = true -> gtyped G ->
  ∑ th, (mkthunk F mr gr hk n G p e = Tthunk (None, p, e) th) * tk_ok p e th.

Definition t_mkthunks (n : nat) : Type := forall G ps e,
  gtab_ok G -> Forall twf e -> forallb (iclosed (length e)) ps = true -> forallb ifix_ok ps = true ->
  gtyped G -> mk_ok ps e (mkthunks F mr gr hk n G ps e).

Definition t_bind_ctx (n : nat) : Type := forall G mask parv cx rf,
  gtab_ok G -> Forall twf parv -> Forall twf rf -> length rf = iassum cx ->
  ictx_closed (length parv) (map snd cx) = true -> ctx_fixok cx = true -> gtyped G ->
  ctx_ok parv cx rf (bind_ctx F mr gr hk n G mask parv cx rf).

Definition t_grab (n : nat) : Type := forall G fn t rho all skip x,
  gtab_ok G -> twf fn -> Forall twf rho -> Forall twf all ->
  iclosed (length rho) t = true -> ifix_ok t = true ->
  (f_beta F = false -> is_lam t = true -> exists t' rho', fn = Tclos t' rho') ->
  (f_beta F = true -> length all < tnest_arity t -> pap_ok fn all skip) ->
  gtyped G -> N fn t rho all all skip x ->
  grab F mr gr hk n G fn t rho all skip <> Tbot -> V x (grab F mr gr hk n G fn t rho all skip).

Definition t_bind_nest (n : nat) : Type := forall G fn t env rest all skip x,
  gtab_ok G -> f_beta F = true -> twf fn -> Forall twf env -> Forall twf rest -> Forall twf all ->
  iclosed (length env) t = true -> ifix_ok t = true ->
  (length rest < tnest_arity t -> pap_ok fn all skip) ->
  gtyped G -> N fn t env rest all skip x ->
  bind_nest F mr gr hk n G fn t env rest all skip <> Tbot -> V x (bind_nest F mr gr hk n G fn t env rest all skip).

Definition t_enter_fix (n : nat) : Type := forall G mfix rho i all skip x,
  gtab_ok G -> twf (Tfix mfix rho i) -> Forall twf all ->
  (skip = true -> f_fix F = true /\ f_beta F = true /\
     exists d, nth_error mfix i = Some d /\ fd_rel_ok d = true /\
       exists a, nth_error all (fd_rarg d) = Some a /\ tis_ctor a = true) ->
  gtyped G -> Ap (Tfix mfix rho i) all x ->
  enter_fix F mr gr hk n G (Tfix mfix rho i) mfix rho i all skip <> Tbot ->
  V x (enter_fix F mr gr hk n G (Tfix mfix rho i) mfix rho i all skip).

Definition t_grabrec (n : nat) : Type := forall G mfix rho i d all x,
  gtab_ok G -> twf (Tfix mfix rho i) -> Forall twf all -> nth_error mfix i = Some d ->
  (f_fix F = true -> fd_rel_ok d = true -> forall a, nth_error all (fd_rarg d) = Some a -> is_thunk a = false) ->
  gtyped G -> Ap (Tfix mfix rho i) all x ->
  grabrec F mr gr hk n G (Tfix mfix rho i) d (tfix_env_from mfix rho (length mfix)) all <> Tbot ->
  V x (grabrec F mr gr hk n G (Tfix mfix rho i) d (tfix_env_from mfix rho (length mfix)) all).

Record t_all (n : nat) : Type := {
  ta_eval : t_eval n; ta_apply : t_apply n; ta_evargs : t_evargs n; ta_evfields : t_evfields n;
  ta_mkthunk : t_mkthunk n; ta_mkthunks : t_mkthunks n; ta_bind_ctx : t_bind_ctx n;
  ta_grab : t_grab n; ta_bind_nest : t_bind_nest n; ta_enter_fix : t_enter_fix n; ta_grabrec : t_grabrec n }.

(** *** Fuel [0] *)

Lemma tk_ok_bot : forall p e, tk_ok p e (Thunk.pure Tbot).
Proof. intros p e x _. left. apply Thunk.force_pure. Qed.

Lemma botthunks_typed : forall ps e, mk_ok ps e (botthunks ps e).
Proof.
  induction ps as [|p ps IH]; intros e; cbn [botthunks]; constructor; [|apply IH].
  exists (Thunk.pure Tbot). split; [reflexivity|apply tk_ok_bot].
Qed.

Lemma bind_ctx_bot_typed : forall parv cx rf, length rf = iassum cx -> ctx_ok parv cx rf (bind_ctx_bot parv cx rf).
Proof.
  intros parv. induction cx as [|[na [bd|]] cx IH]; intros rf Hl; cbn [bind_ctx_bot].
  - constructor.
  - cbn [iassum] in Hl. constructor; [apply IH; exact Hl|apply tk_ok_bot].
  - destruct rf as [|a rf]; [discriminate|]. cbn [iassum length] in Hl. constructor. apply IH. lia.
Qed.

Lemma t_all_0 : t_all 0.
Proof.
  split.
  - intros G t env args x _ _ _ _ _ _ _ Hne. rewrite eval_0 in Hne. contradiction.
  - intros G v [|a args] x _ _ _ _ Hx Hne.
    + rewrite apply_nil in Hne |- *. exact (@H_apply_nil F mr gr hk X T RW v x Hx).
    + rewrite apply_0 in Hne. contradiction.
  - intros G [|a l] env xs vs _ _ _ _ _ Hxs Evs.
    + rewrite evargs_nil in Evs. injection Evs as <-. inversion Hxs; subst. constructor.
    + rewrite evargs_0 in Evs. discriminate.
  - intros G t [|k] env acc xs xacc fs _ _ _ _ _ Hxs Hacc Efs.
    + rewrite evfields_O in Efs. injection Efs as <-. rewrite lastn_zero in Hxs.
      inversion Hxs; subst. exact Hacc.
    + rewrite evfields_0 in Efs. discriminate.
  - intros G p e _ _ _ _ _. rewrite mkthunk_0. exists (Thunk.pure Tbot). split; [reflexivity|apply tk_ok_bot].
  - intros G ps e _ _ _ _ _. rewrite mkthunks_0. apply botthunks_typed.
  - intros G mask parv cx rf _ _ _ Hl _ _ _. rewrite bind_ctx_0. apply bind_ctx_bot_typed. exact Hl.
  - unfold t_grab; intros; exfalso; match goal with H : _ <> Tbot |- _ => apply H; apply grab_0 end.
  - unfold t_bind_nest; intros; exfalso; match goal with H : _ <> Tbot |- _ => apply H; apply bind_nest_0 end.
  - unfold t_enter_fix; intros; exfalso; match goal with H : _ <> Tbot |- _ => apply H; apply enter_fix_0 end.
  - unfold t_grabrec; intros; exfalso; match goal with H : _ <> Tbot |- _ => apply H; apply grabrec_0 end.
Qed.

(** *** Thunks, argument and field runs *)

Lemma t_mkthunk_step : forall n, t_all n -> t_mkthunk (S n).
Proof.
  intros n IH G p e HG He Hc Hf HGt. rewrite mkthunk_S.
  exists (Thunk.delay (fun _ => force_val (eval F mr gr hk n G p e nil))). split; [reflexivity|].
  intros x Hx. rewrite Thunk.force_delay.
  destruct (is_bot (force_val (eval F mr gr hk n G p e []))) eqn:Eb; [left; apply is_bot_true; exact Eb|right].
  apply is_bot_false in Eb. pose proof (force_val_bot _ Eb) as Ene.
  pose proof (ta_eval _ IH G p e [] x HG He (Forall_nil _) Hc Hf HGt Hx Ene) as Hv.
  destruct (U n) as (Ue & _). destruct (Ue G p e [] HG He (Forall_nil _) Hc Hf Ene) as [Hw _].
  destruct (force_val_ok F dA Ft mr R R_refl _ Hw Eb) as (_ & Hnt & _).
  split; [exact (force_val_typed _ _ Hv Eb)|exact Hnt].
Qed.

Lemma t_mkthunks_step : forall n, t_all n -> t_mkthunks (S n).
Proof.
  intros n IH G ps e HG He Hc Hf HGt. destruct ps as [|p ps]; [rewrite mkthunks_S_nil; constructor|].
  rewrite mkthunks_S. cbn [forallb] in Hc, Hf. apply andb_prop in Hc as [Hp Hc]. apply andb_prop in Hf as [Hfp Hf].
  constructor; [|exact (ta_mkthunks _ IH G ps e HG He Hc Hf HGt)].
  destruct (ta_mkthunk _ IH G p e HG He Hp Hfp HGt) as (th & -> & Hth). exists th. split; [reflexivity|exact Hth].
Qed.

Lemma t_bind_ctx_step : forall n, t_all n -> t_bind_ctx (S n).
Proof.
  intros n IH G mask parv cx rf HG Hp Hr Hl Hc Hf HGt.
  destruct (U n) as (_ & _ & _ & _ & _ & _ & Ubc & _).
  destruct cx as [|[na [bd|]] cx]; [rewrite bind_ctx_S_nil; constructor| |].
  - rewrite bind_ctx_S_let. cbn [iassum map ictx_closed ctx_fixok snd] in Hl, Hc, Hf.
    apply andb_prop in Hc as [Hc Hb]. apply andb_prop in Hf as [Hfb Hf].
    pose proof (Ubc G (tl mask) parv cx rf HG Hp Hr Hl Hc Hf) as Hs.
    pose proof (ta_bind_ctx _ IH G (tl mask) parv cx rf HG Hp Hr Hl Hc Hf HGt) as Hts.
    set (s := bind_ctx F mr gr hk n G (tl mask) parv cx rf) in *.
    assert (Hes : Forall twf (s ++ List.rev parv)) by (apply List.Forall_app; split; [exact Hs|apply Forall_rev; exact Hp]).
    assert (Hbs : iclosed (length (s ++ List.rev parv)) bd = true).
    { rewrite length_app, length_rev. unfold s. rewrite length_bind_ctx by exact Hl. rewrite ?length_map in Hb. exact Hb. }
    destruct (hd false mask).
    + destruct (ta_mkthunk _ IH G bd (s ++ List.rev parv) HG Hes Hbs Hfb HGt) as (th & -> & Hth).
      constructor; [exact Hts|exact Hth].
    + unfold botthunk. constructor; [exact Hts|apply tk_ok_bot].
  - destruct rf as [|a rf]; [discriminate|]. rewrite bind_ctx_S_ass. cbn [iassum map ictx_closed ctx_fixok snd length] in Hl, Hc, Hf.
    pose proof (Forall_inv_tail Hr) as Hr'. constructor. apply (ta_bind_ctx _ IH); auto.
Qed.

Lemma t_evargs_step : forall n, t_all n -> t_evargs (S n).
Proof.
  intros n IH G l env xs vs HG He Hc Hf HGt Hxs Evs.
  destruct l as [|a l]; [rewrite evargs_nil in Evs; injection Evs as <-; inversion Hxs; constructor|].
  rewrite evargs_S in Evs. cbn [forallb] in Hc, Hf. apply andb_prop in Hc as [Hca Hc]. apply andb_prop in Hf as [Hfa Hf].
  destruct (is_bot (eval F mr gr hk n G a env [])) eqn:Eb; [discriminate|].
  destruct (evargs F mr gr hk n G l env) as [vs'|] eqn:E'; [|discriminate]. injection Evs as <-.
  apply is_bot_false in Eb. inversion Hxs as [|? xa ? xs' Ha Hxs']; subst.
  constructor; [exact (ta_eval _ IH G a env [] xa HG He (Forall_nil _) Hca Hfa HGt Ha Eb)|].
  exact (ta_evargs _ IH G l env xs' vs' HG He Hc Hf HGt Hxs' E').
Qed.

Lemma t_evfields_step : forall n, t_all n -> t_evfields (S n).
Proof.
  intros n IH G t k env acc xs xacc fs HG He Hc Hfx HGt Hxs Hacc Efs.
  destruct k as [|k]; [rewrite evfields_O in Efs; injection Efs as <-; rewrite lastn_zero in Hxs; inversion Hxs; exact Hacc|].
  rewrite evfields_S in Efs. destruct t as [| | | | |f a| | | | | |]; try discriminate.
  cbn [iclosed ifix_ok] in Hc, Hfx. apply andb_prop in Hc as [Hcf Hca]. apply andb_prop in Hfx as [Hff Hfa].
  destruct (is_bot (eval F mr gr hk n G a env [])) eqn:Eb; [discriminate|]. apply is_bot_false in Eb.
  assert (Hk : k <= length (spine_args f)).
  { destruct (U n) as (_ & _ & _ & Uef & _). rewrite <- spine_len_args.
    destruct (Uef G f k env _ fs HG He Hcf Hff Efs) as (vs & _ & _ & Hk & _). exact Hk. }
  rewrite spine_args_app, lastn_snoc in Hxs by exact Hk.
  destruct (All2_app_inv_l _ _ _ _ _ _ Hxs) as (xs1 & xs2 & -> & H1 & H2).
  inversion H2 as [|? xa ? ? Ha H2']; subst. inversion H2'; subst.
  pose proof (ta_eval _ IH G a env [] xa HG He (Forall_nil _) Hca Hfa HGt Ha Eb) as Hva.
  rewrite <- app_assoc. cbn [app].
  exact (ta_evfields _ IH G f k env _ xs1 (xa :: xacc) fs HG He Hcf Hff HGt H1 (All2_cons Hva Hacc) Efs).
Qed.

(** *** The β-nest *)

Lemma t_bind_nest_step : forall n, t_all n -> t_bind_nest (S n).
Proof.
  intros n IH G fn t env rest all skip x HG Hb Hfn Henv Hrest Hall Hc Hf Hpap HGt Hx Hne.
  destruct (is_lam t) eqn:El.
  2:{ rewrite bind_nest_S_nonlam in Hne |- * by exact El.
      destruct (@H_nest_body F mr gr hk X T RW fn t env rest all skip x El Hx) as (x' & Hx' & Hto).
      exact (Hto _ (ta_eval _ IH G t env rest x' HG Henv Hrest Hc Hf HGt Hx' Hne)). }
  destruct t as [| | |na A b| | | | | | | |]; try discriminate. rewrite bind_nest_S in Hne |- *.
  destruct rest as [|a rest].
  - exact (@H_nest_pap F mr gr hk X T RW fn na A b env all skip x Hb Hx).
  - pose proof (Forall_inv Hrest) as Ha. pose proof (Forall_inv_tail Hrest) as Hrest'.
    cbn [iclosed ifix_ok] in Hc, Hf. apply andb_prop in Hc as [_ Hc]. apply andb_prop in Hf as [_ Hf].
    destruct (@H_nest_beta F mr gr hk X T RW fn na A b env a rest all skip x Hb Hx) as (x' & Hx' & Hto).
    apply Hto. refine (ta_bind_nest _ IH G fn b (a :: env) rest all skip x' HG Hb Hfn (Forall_cons _ Ha Henv)
      Hrest' Hall Hc Hf _ HGt Hx' Hne).
    intros Hlt. apply Hpap. cbn [length tnest_arity]. lia.
Qed.

Lemma t_grab_step : forall n, t_all n -> t_grab (S n).
Proof.
  intros n IH G fn t rho all skip x HG Hfn Hrho Hall Hc Hf Hclos Hpap HGt Hx Hne.
  destruct (is_lam t) eqn:El.
  2:{ rewrite grab_S_nonlam in Hne |- * by exact El.
      destruct (@H_nest_body F mr gr hk X T RW fn t rho all all skip x El Hx) as (x' & Hx' & Hto).
      exact (Hto _ (ta_eval _ IH G t rho all x' HG Hrho Hall Hc Hf HGt Hx' Hne)). }
  destruct t as [| | |na A b| | | | | | | |]; try discriminate. rewrite grab_S in Hne |- *.
  destruct (f_beta F) eqn:Hb.
  - exact (ta_bind_nest _ IH G fn (Ilam na A b) rho all all skip x HG Hb Hfn Hrho Hall Hall Hc Hf
      (fun Hlt => Hpap eq_refl Hlt) HGt Hx Hne).
  - exact (@H_nest_accu F mr gr hk X T RW fn na A b rho all skip x Hb Hx).
Qed.

(** *** [apply] *)

Lemma t_apply_step : forall n, t_all n -> t_apply (S n).
Proof.
  intros n IH G v args x HG Hv Hargs HGt Hx Hne.
  destruct args as [|a args].
  { rewrite apply_nil in Hne |- *. exact (@H_apply_nil F mr gr hk X T RW v x Hx). }
  rewrite apply_S in Hne |- *.
  destruct v as [t rho|f pargs skip|mfix rho i|[[og p] e] th|r np bt prho fs|na vA vB|a0 old|].
  - (* closure *)
    assert (Hw : Forall twf rho /\ iclosed (length rho) t = true /\ ifix_ok t = true)
      by (inversion Hv; subst; auto).
    destruct Hw as (Hrho & Hc & Hf).
    refine (ta_grab _ IH G (Tclos t rho) t rho (a :: args) false x HG Hv Hrho Hargs Hc Hf _ _ HGt
      (@H_clos F mr gr hk X T RW t rho (a :: args) x Hx) Hne).
    + intros _ _. exists t, rho. reflexivity.
    + intros Hb Hlt. cbn [ILLazyInv.pap_ok]. auto.
  - (* partial application *)
    assert (Hw : twf f /\ Forall twf pargs /\ pap_ok f pargs skip) by (inversion Hv; subst; auto).
    destruct Hw as (Hwf & Hwp & Hpo).
    assert (Hall : Forall twf (pargs ++ a :: args)) by (apply List.Forall_app; auto).
    pose proof (@H_pap F mr gr hk X T RW f pargs skip a args x Hx) as Hx'.
    destruct f as [t rho|? ? ?|mfix rho i|? ?|? ? ? ? ?|? ? ?|? ?|];
      try (exfalso; cbn [ILLazyInv.pap_ok] in Hpo; exact Hpo).
    + assert (Hsk : skip = false) by (cbn [ILLazyInv.pap_ok] in Hpo; tauto). subst skip.
      assert (Hw : Forall twf rho /\ iclosed (length rho) t = true /\ ifix_ok t = true)
        by (inversion Hwf; subst; auto).
      destruct Hw as (Hrho & Hc & Hf). cbv iota.
      refine (ta_grab _ IH G (Tclos t rho) t rho (pargs ++ a :: args) false x HG Hwf Hrho Hall Hc Hf _ _ HGt
        (@H_clos F mr gr hk X T RW t rho _ x Hx') Hne).
      * intros _ _. exists t, rho. reflexivity.
      * intros Hb Hlt. cbn [ILLazyInv.pap_ok]. auto.
    + refine (ta_enter_fix _ IH G mfix rho i (pargs ++ a :: args) skip x HG Hwf Hall _ HGt Hx' Hne).
      intros ->. cbn [ILLazyInv.pap_ok] in Hpo.
      destruct Hpo as (d & Ed & Hfx & Hrl & Hb & (a' & Ea & Hct) & _).
      split; [exact Hfx|]. split; [exact Hb|]. exists d. split; [exact Ed|]. split; [exact Hrl|].
      exists a'. split; [|exact Hct].
      rewrite nth_error_app1; [exact Ea|]. apply nth_error_Some. congruence.
  - (* fixpoint *)
    exact (ta_enter_fix _ IH G mfix rho i (a :: args) false x HG Hv Hargs (fun H => ltac:(discriminate H)) HGt Hx Hne).
  - (* thunk *)
    assert (Hfb : Thunk.force th <> Tbot) by (intros Hb; rewrite Hb, apply_bot in Hne; contradiction).
    assert (Hw' : twf (Thunk.force th)).
    { inversion Hv as [| | |? ? ? ? He Hog Hth| | |]; subst. destruct Hth as [Hb|(Hw' & _)]; [contradiction|exact Hw']. }
    destruct (@H_apply_thunk F mr gr hk X T RW (og, p, e) th a args x Hx) as [Hb|(x' & Hx' & Hto)]; [contradiction|].
    exact (Hto _ (ta_apply _ IH G _ _ x' HG Hw' Hargs HGt Hx' Hne)).
  - (* block *)
    assert (Hw : Forall twf prho /\ forallb (iclosed (length prho)) (tblock_pars np bt) = true /\
                 forallb ifix_ok (tblock_pars np bt) = true) by (inversion Hv; subst; auto).
    destruct Hw as (Hp & Hcp & Hfp).
    exact (@H_apply_block F mr gr hk X T RW r np bt prho fs a args x _ Hx
             (ta_mkthunks _ IH G (tblock_pars np bt) prho HG Hp Hcp Hfp HGt)).
  - (* product *)
    exact (@H_apply_prod F mr gr hk X T RW na vA vB a args x Hx).
  - (* accumulator *)
    pose proof (@H_accumulate F mr gr hk X T RW a0 old a args x Hx) as Hacc.
    destruct (quot_pos gr a0) as [p|] eqn:Eq; [|exact Hacc].
    destruct (nth_error (old ++ a :: args) p) as [node|] eqn:En; [|exact Hacc].
    destruct (nth_error (old ++ a :: args) 3) as [fn|] eqn:Ef; [|exact Hacc].
    destruct (hk_whnf hk n G node) as [w|] eqn:Ew; [|contradiction].
    destruct (quot_mk_arg gr w) as [m3|] eqn:Em; [|exact Hacc].
    destruct (@H_quot F mr gr hk X T RW n G a0 old a args x p node fn w m3 HGt Hx Eq En Ef Ew Em) as (x' & Hx' & Hto).
    assert (Hall : Forall twf (old ++ a :: args)).
    { apply List.Forall_app. split; [inversion Hv; subst; auto|exact Hargs]. }
    pose proof (Forall_nth_error _ _ _ _ Hall Ef) as Hwf.
    assert (Hrest : Forall twf (m3 :: skipn (S p) (old ++ a :: args))).
    { destruct (quot_mk_arg_some _ _ _ Em) as (mk & m1 & m2 & -> & Hmk).
      destruct (KR_whnf n G node _ Ew HG (Forall_nth_error _ _ _ _ Hall En)) as [Hww _].
      inversion Hww as [| | | | | |? ? _ Hwm]; subst.
      inversion Hwm as [|? ? _ Hwm']; subst. inversion Hwm' as [|? ? _ Hwm'']; subst.
      inversion Hwm'' as [|? ? Hw3 _]; subst.
      constructor; [exact Hw3|apply Forall_skipn'; exact Hall]. }
    exact (Hto _ (ta_apply _ IH G fn _ x' HG Hwf Hrest HGt Hx' Hne)).
  - contradiction.
Qed.

(** *** Fixpoints *)

Lemma t_grabrec_step : forall n, t_all n -> t_grabrec (S n).
Proof.
  intros n IH G mfix rho i d all x HG Hfn Hall Ed Hnt HGt Hx Hne.
  pose proof (ktwf_tfix_env_from F dA Ft mr R mfix rho i (length mfix) Hfn (le_n _)) as Henv.
  assert (Hcb : iclosed (length (tfix_env_from mfix rho (length mfix))) (fd_body d) = true)
    by (inversion Hfn; subst; rewrite length_tfix_env_from; eapply fix_body_closed; eauto).
  assert (Hfb : ifix_ok (fd_body d) = true) by (inversion Hfn; subst; eapply fix_body_ok; eauto).
  rewrite grabrec_S in Hne |- *.
  destruct (nth_error all (fd_rarg d)) as [a|] eqn:En.
  - assert (Hlt : fd_rarg d < length all) by (apply nth_error_Some; congruence).
    assert (Hlt' : (fd_rarg d <? length all) = true) by (apply Nat.ltb_lt; exact Hlt).
    assert (Hle : (length all <=? fd_rarg d) = false) by (apply Nat.leb_gt; exact Hlt).
    rewrite Hlt', Hle in Hne |- *.
    destruct (f_fix F && fd_rel_ok d && true && tis_ctor a) eqn:EA.
    + rewrite Bool.andb_true_r in EA. apply andb_prop in EA as [EA Hct]. apply andb_prop in EA as [Hfx Hrl].
      destruct (f_beta F || (tnest_arity (fd_body d) =? 0)) eqn:EB.
      * destruct (@H_fix_unfold F mr gr hk X T RW mfix rho i d all a x Hx Ed Hfx Hrl En Hct) as (x' & Hx' & Hto).
        apply Hto.
        refine (ta_grab _ IH G (Tfix mfix rho i) (fd_body d) (tfix_env_from mfix rho (length mfix)) all true x'
                  HG Hfn Henv Hall Hcb Hfb _ _ HGt Hx' Hne).
        -- intros Hb Hl. exfalso. rewrite Hb in EB. cbn in EB. apply Nat.eqb_eq in EB.
           apply tnest_arity_lam in Hl. contradiction.
        -- intros Hb Hlt2. cbn [ILLazyInv.pap_ok]. exists d. split; [exact Ed|]. split; [exact Hfx|].
           split; [exact Hrl|]. split; [exact Hb|]. split; [|exact Hlt2]. exists a. auto.
      * apply Bool.orb_false_iff in EB as [Hb Ha0]. apply Nat.eqb_neq in Ha0.
        exact (@H_fix_accu_clos F mr gr hk X T RW mfix rho i d all a x Hx Ed Hfx Hrl En Hct Hb Ha0).
    + rewrite Bool.andb_true_r in EA. exact (@H_fix_stuck F mr gr hk X T RW mfix rho i d all a x Hx Ed En EA).
  - assert (Hge : length all <= fd_rarg d) by (apply nth_error_None; exact En).
    assert (Hlt' : (fd_rarg d <? length all) = false) by (apply Nat.ltb_ge; exact Hge).
    assert (Hle : (length all <=? fd_rarg d) = true) by (apply Nat.leb_le; exact Hge).
    rewrite Hlt', Bool.andb_false_r, Hle in Hne |- *. cbn [andb] in Hne |- *.
    exact (@H_fix_pap F mr gr hk X T RW mfix rho i d all x Hx Ed Hge).
Qed.

Lemma t_enter_fix_step : forall n, t_all n -> t_enter_fix (S n).
Proof.
  intros n IH G mfix rho i all skip x HG Hfn Hall Hskip HGt Hx Hne.
  rewrite enter_fix_S in Hne |- *.
  destruct (nth_error mfix i) as [d|] eqn:Ed; [|contradiction].
  pose proof (ktwf_tfix_env_from F dA Ft mr R mfix rho i (length mfix) Hfn (le_n _)) as Henv.
  assert (Hcb : iclosed (length (tfix_env_from mfix rho (length mfix))) (fd_body d) = true)
    by (inversion Hfn; subst; rewrite length_tfix_env_from; eapply fix_body_closed; eauto).
  assert (Hfb : ifix_ok (fd_body d) = true) by (inversion Hfn; subst; eapply fix_body_ok; eauto).
  destruct skip.
  - (* re-entering a skip pap: the recursive argument is a constructor *)
    assert (Hsk : f_fix F = true /\ f_beta F = true /\ fd_rel_ok d = true /\
                  exists a, nth_error all (fd_rarg d) = Some a /\ tis_ctor a = true).
    { destruct (Hskip eq_refl) as (Hfx & Hb & d' & Ed' & Hrl & Ha). try rewrite Ed in Ed'. injection Ed' as <-. auto. }
    destruct Hsk as (Hfx & Hb & Hrl & Ha).
    destruct (nth_error all (fd_rarg d)) as [a|] eqn:Ea.
    2:{ exfalso. destruct Ha as (a & Ea' & _). congruence. }
    assert (Hct : tis_ctor a = true) by (destruct Ha as (a' & Ea' & Hct); congruence).
    destruct (@H_fix_unfold F mr gr hk X T RW mfix rho i d all a x Hx Ed Hfx Hrl Ea Hct) as (x' & Hx' & Hto).
    apply Hto.
    refine (ta_grab _ IH G (Tfix mfix rho i) (fd_body d) (tfix_env_from mfix rho (length mfix)) all true x'
              HG Hfn Henv Hall Hcb Hfb _ _ HGt Hx' Hne).
    + intros Hb'. exfalso. congruence.
    + intros _ Hlt. cbn [ILLazyInv.pap_ok]. exists d. split; [exact Ed|]. split; [exact Hfx|].
      split; [exact Hrl|]. split; [exact Hb|]. split; [|exact Hlt]. exists a. auto.
  - destruct (f_fix F && fd_rel_ok d && (fd_rarg d <? length all)) eqn:EA.
    + apply andb_prop in EA as [EA Hlt]. apply andb_prop in EA as [Hfx Hrl]. apply Nat.ltb_lt in Hlt.
      destruct (nth_error all (fd_rarg d)) as [a|] eqn:En; [|exfalso; apply nth_error_None in En; lia].
      assert (Hwa : twf a) by exact (Forall_nth_error _ _ _ _ Hall En).
      assert (Hgr : is_thunk a = false ->
        grabrec F mr gr hk n G (Tfix mfix rho i) d (tfix_env_from mfix rho (length mfix)) all <> Tbot ->
        V x (grabrec F mr gr hk n G (Tfix mfix rho i) d (tfix_env_from mfix rho (length mfix)) all)).
      { intros Hna Hne'. refine (ta_grabrec _ IH G mfix rho i d all x HG Hfn Hall Ed _ HGt Hx Hne').
        intros _ _ a' Ea'. rewrite En in Ea'. injection Ea' as <-. exact Hna. }
      destruct a as [| | |[[og p] e] th| | | |]; try (exact (Hgr eq_refl Hne)).
      destruct (is_bot (Thunk.force th)) eqn:Eb; [contradiction|]. apply is_bot_false in Eb.
      assert (Hw' : twf (Thunk.force th) /\ is_thunk (Thunk.force th) = false).
      { inversion Hwa as [| | |? ? ? ? He Hog Hth| | |]; subst.
        destruct Hth as [Hbot|(Hw' & Hnt & _)]; [contradiction|auto]. }
      destruct Hw' as [Hw' Hnt].
      destruct (@H_fix_force F mr gr hk X T RW mfix rho i d all (og, p, e) th x Hx Ed En Eb) as (x' & Hx' & Hto).
      apply Hto.
      refine (ta_grabrec _ IH G mfix rho i d _ x' HG Hfn (Forall_replace _ _ _ _ Hall Hw') Ed _ HGt Hx' Hne).
      intros _ _ a' Ea'. rewrite nth_error_replace in Ea' by exact Hlt. apply Some_inj in Ea'. subst a'. exact Hnt.
    + refine (ta_grabrec _ IH G mfix rho i d all x HG Hfn Hall Ed _ HGt Hx Hne).
      intros Hfx Hrl a' Ea'. exfalso. rewrite Hfx, Hrl in EA. cbn in EA. apply Nat.ltb_ge in EA.
      apply nth_error_None in EA. congruence.
Qed.

(** *** [eval] *)

Lemma twfn : forall m G t env args, gtab_ok G -> Forall twf env -> Forall twf args ->
  iclosed (length env) t = true -> ifix_ok t = true -> eval F mr gr hk m G t env args <> Tbot ->
  twf (eval F mr gr hk m G t env args).
Proof. intros m G t env args HG He Ha Hc Hf Hne. destruct (U m) as (Hev & _). exact (proj1 (Hev G t env args HG He Ha Hc Hf Hne)). Qed.

Lemma quot_pos_nonid : forall a0, (forall q, a0 <> TAid q) -> quot_pos gr a0 = None.
Proof.
  intros a0 Ha. destruct (quot_pos gr a0) as [p|] eqn:Eq; [|reflexivity].
  destruct (quot_pos_some _ _ _ Eq) as (q & Eq' & _). exfalso. exact (Ha q Eq').
Qed.

Lemma apply_accu_noquot : forall n G a0 args, quot_pos gr a0 = None ->
  apply F mr gr hk n G (Taccu a0 []) args <> Tbot -> apply F mr gr hk n G (Taccu a0 []) args = Taccu a0 args.
Proof.
  intros n G a0 [|a args] Eq Hne; [apply apply_nil|].
  destruct n as [|n]; [rewrite apply_0 in Hne; contradiction|].
  rewrite apply_S, Eq. reflexivity.
Qed.

Lemma case_fields_typed : forall n G npar sc, t_all n -> gtab_ok G -> gtyped G -> twf sc ->
  case_ok npar sc (case_fields F mr gr hk n G npar sc).
Proof.
  intros n G npar sc IH HG HGt Hw. unfold ILLazyTyped.case_ok, case_fields.
  destruct sc as [| | | |r np bt prho fs| |a cargs|]; try reflexivity.
  destruct (Nat.leb np npar) eqn:El; [reflexivity|].
  assert (H : Forall twf prho /\ forallb (iclosed (length prho)) (tblock_pars np bt) = true /\
              forallb ifix_ok (tblock_pars np bt) = true) by (inversion Hw; subst; auto).
  destruct H as (Hp & Hcp & Hfp).
  exists (mkthunks F mr gr hk n G (skipn npar (tblock_pars np bt)) prho). split; [|reflexivity].
  apply (ta_mkthunks _ IH); auto; apply forallb_skipn; assumption.
Qed.

Lemma forallb_nth_error : forall {A} (f : A -> bool) l i a, forallb f l = true -> nth_error l i = Some a -> f a = true.
Proof. intros A f l i a H E. apply forallb_forall with (x := a) in H; [exact H|]. eapply nth_error_In; exact E. Qed.

(** *** The dispatch of a match and of a projection once the scrutinee is a value

    [eval_case_S]/[eval_proj_S] with the forced scrutinee abstracted
    ([case_dispatch]/[proj_dispatch] are proof-side names for the right-hand
    sides, not machine definitions). [ValueUnfold.unf] re-enters these
    dispatches with a scrutinee it reduced itself (W3-UNFOLD-PLAN §3). *)
Definition case_dispatch (n : nat) (G : gtab) (ci : cinfo) (pars : list il) (pr : il) (brs : list ibranch)
    (env args : list tvalue) (sc : tvalue) : tvalue :=
  match iota_br F mr ci brs sc with
  | Some (ctx, b) =>
      if has_let ctx then
        eval F mr gr hk n G b (bind_ctx F mr gr hk n G (used_mask ctx (fvs 0 b)) (mkthunks F mr gr hk n G pars env) ctx
                           (List.rev (case_fields F mr gr hk n G (ci_npar_i ci) sc)) ++ env) args
      else eval F mr gr hk n G b (List.rev_append (case_fields F mr gr hk n G (ci_npar_i ci) sc) env) args
  | None =>
      match sing_fires F gr ci brs with
      | Some (nidx, b) =>
          match nidx with
          | O => eval F mr gr hk n G b env args
          | S _ =>
              match hk_guard hk n G ci pars pr sc brs env with
              | Some true => eval F mr gr hk n G b env args
              | Some false => apply F mr gr hk n G (Taccu (TAswitch ci pars pr sc brs env) nil) args
              | None => Tbot
              end
          end
      | None => apply F mr gr hk n G (Taccu (TAswitch ci pars pr sc brs env) nil) args
      end
  end.

Lemma eval_case_S_disp : forall n G ci pars pr c brs env args,
  eval F mr gr hk (S n) G (Icase ci pars pr c brs) env args =
  if is_bot (force_val (eval F mr gr hk n G c env [])) then Tbot else
  case_dispatch n G ci pars pr brs env args (force_val (eval F mr gr hk n G c env [])).
Proof. intros. rewrite eval_case_S. reflexivity. Qed.

Definition proj_dispatch (n : nat) (G : gtab) (p : gidx) (args : list tvalue) (sc : tvalue) : tvalue :=
  if proj_fires F mr p sc then
    match sc with
    | Tblock _ np bt prho fs =>
        if Nat.ltb (pr_npars (mr_rd mr) p + pr_arg (mr_rd mr) p) np then
          match nth_error (tblock_pars np bt) (pr_npars (mr_rd mr) p + pr_arg (mr_rd mr) p) with
          | Some q => apply F mr gr hk n G (mkthunk F mr gr hk n G q prho) args
          | None => apply F mr gr hk n G (Taccu (TAproj p sc) nil) args
          end
        else
          match nth_error fs (pr_npars (mr_rd mr) p + pr_arg (mr_rd mr) p - np) with
          | Some a => apply F mr gr hk n G a args
          | None => apply F mr gr hk n G (Taccu (TAproj p sc) nil) args
          end
    | Taccu _ cargs =>
        match nth_error cargs (pr_npars (mr_rd mr) p + pr_arg (mr_rd mr) p) with
        | Some a => apply F mr gr hk n G a args
        | None => apply F mr gr hk n G (Taccu (TAproj p sc) nil) args
        end
    | _ => apply F mr gr hk n G (Taccu (TAproj p sc) nil) args
    end
  else apply F mr gr hk n G (Taccu (TAproj p sc) nil) args.

Lemma eval_proj_S_disp : forall n G p c env args,
  eval F mr gr hk (S n) G (Iproj p c) env args =
  if is_bot (force_val (eval F mr gr hk n G c env [])) then Tbot else
  proj_dispatch n G p args (force_val (eval F mr gr hk n G c env [])).
Proof. intros. rewrite eval_proj_S. reflexivity. Qed.

(** A stuck accumulator applied by the dispatch (no quotation position). *)
Lemma stuck_typed : forall n G a0 args x, (forall q, a0 <> TAid q) -> V x (Taccu a0 args) ->
  apply F mr gr hk n G (Taccu a0 []) args <> Tbot -> V x (apply F mr gr hk n G (Taccu a0 []) args).
Proof.
  intros n G a0 args x Ha0 Hv Hne'. rewrite (apply_accu_noquot n G a0 args (quot_pos_nonid a0 Ha0) Hne'). exact Hv.
Qed.

(** The match dispatch, typed: [t_eval_step]'s [Icase] branch after its
    scrutinee. [c] is any scrutinee code; only the closedness of the
    parameters and branches is used. *)
Lemma t_case_dispatch : forall n G ci pars pr c brs env args x sc, t_all n -> gtab_ok G -> gtyped G ->
  Forall twf env -> Forall twf args ->
  iclosed (length env) (Icase ci pars pr c brs) = true -> ifix_ok (Icase ci pars pr c brs) = true ->
  twf sc -> case_k F mr gr hk T n G ci pars pr brs env args x sc ->
  case_dispatch n G ci pars pr brs env args sc <> Tbot -> V x (case_dispatch n G ci pars pr brs env args sc).
Proof.
  intros n G ci pars pr c brs env args x sc IH HG HGt Henv Hargs Hc Hf Hwsc K Hne.
  unfold case_dispatch in Hne |- *.
  destruct (iota_br F mr ci brs sc) as [[ctx b]|] eqn:Ei.
  - destruct (iota_br_some F mr _ _ _ _ Ei) as (Hio & Hct & Hind & Ebr & Hn). cbn [fst] in Hn.
    destruct (case_branch_facts _ _ _ _ _ _ _ _ _ Hc Hf Ebr) as (Hpc & Hpf & Hctx & Hctxf & Hcb & Hfb).
    assert (Hmks : mkthunks_spec F dA Ft mr gr hk R n) by (destruct (U n) as (_ & _ & _ & _ & _ & H & _); exact H).
    destruct (case_fields_twf F dA Ft mr gr hk R n G (ci_npar_i ci) _ Hmks HG Hwsc Hct) as [Hwfs Hlfs].
    rewrite Hn in Hlfs. replace (ci_npar_i ci + iassum ctx - ci_npar_i ci) with (iassum ctx) in Hlfs by lia.
    pose proof (case_fields_typed n G (ci_npar_i ci) _ IH HG HGt Hwsc) as Hco.
    set (fields := case_fields F mr gr hk n G (ci_npar_i ci) sc) in *.
    destruct (has_let ctx) eqn:Ehl.
    + pose proof (ta_mkthunks _ IH G pars env HG Henv Hpc Hpf HGt) as Hmk.
      assert (Hwp : Forall twf (mkthunks F mr gr hk n G pars env)) by (apply Hmks; auto).
      assert (Hlr : length (List.rev fields) = iassum ctx) by (rewrite length_rev; exact Hlfs).
      assert (Hctx' : ictx_closed (length (mkthunks F mr gr hk n G pars env)) (map snd ctx) = true)
        by (rewrite length_mkthunks; exact Hctx).
      pose proof (ta_bind_ctx _ IH G (used_mask ctx (fvs 0 b)) _ ctx (List.rev fields) HG Hwp
                    (List.Forall_rev Hwfs) Hlr Hctx' Hctxf HGt) as Hbc.
      destruct (@ck_iota_let F mr gr hk X T _ _ _ _ _ _ _ _ _ _ K ctx b fields _ _ Ei Ehl Hco Hmk Hbc)
        as (x' & HB & Hto).
      apply Hto. refine (ta_eval _ IH G b _ args x' HG _ Hargs _ Hfb HGt HB Hne).
      * apply List.Forall_app. split; [|exact Henv].
        destruct (U n) as (_ & _ & _ & _ & _ & _ & Hbcs & _). apply Hbcs; auto. apply List.Forall_rev. exact Hwfs.
      * rewrite length_app, length_bind_ctx by exact Hlr. exact Hcb.
    + destruct (@ck_iota F mr gr hk X T _ _ _ _ _ _ _ _ _ _ K ctx b fields Ei Ehl Hco) as (x' & HB & Hto).
      apply Hto. refine (ta_eval _ IH G b _ args x' HG _ Hargs _ Hfb HGt HB Hne).
      * rewrite rev_append_rev. apply List.Forall_app. split; [apply List.Forall_rev; exact Hwfs|exact Henv].
      * rewrite rev_append_rev, length_app, length_rev, Hlfs, iassum_nolet by exact Ehl. exact Hcb.
  - pose proof (@ck_stuck F mr gr hk X T _ _ _ _ _ _ _ _ _ _ K Ei) as Hst.
    destruct (sing_fires F gr ci brs) as [[nidx b]|] eqn:Es;
      [|(apply stuck_typed; [intros q; discriminate|exact Hst|exact Hne])].
    pose proof (@ck_sing0 F mr gr hk X T _ _ _ _ _ _ _ _ _ _ K b Ei) as Hs0.
    pose proof (fun k => @ck_guard F mr gr hk X T _ _ _ _ _ _ _ _ _ _ K k b HGt Ei) as Hgd.
    pose proof (sing_fires_brs _ _ _ _ _ _ Es) as Ebrs. subst brs.
    destruct (case_branch_facts _ _ _ _ _ _ 0 [] b Hc Hf eq_refl) as (_ & _ & _ & _ & Hcb & Hfb).
    destruct nidx as [|k].
    + destruct (Hs0 Es) as (x' & HB & Hto). apply Hto.
      exact (ta_eval _ IH G b env args x' HG Henv Hargs Hcb Hfb HGt HB Hne).
    + destruct (hk_guard hk n G ci pars pr sc [([], b)] env)
        as [[|]|] eqn:Eg; [|(apply stuck_typed; [intros q; discriminate|exact Hst|exact Hne])|contradiction].
      destruct (Hgd k Es eq_refl) as (x' & HB & Hto). apply Hto.
      exact (ta_eval _ IH G b env args x' HG Henv Hargs Hcb Hfb HGt HB Hne).
Qed.

(** The projection dispatch, typed: [t_eval_step]'s [Iproj] branch after
    its scrutinee. *)
Lemma t_proj_dispatch : forall n G p args x sc, t_all n -> gtab_ok G -> gtyped G -> Forall twf args ->
  twf sc -> proj_k F mr T p args x sc ->
  proj_dispatch n G p args sc <> Tbot -> V x (proj_dispatch n G p args sc).
Proof.
  intros n G p args x sc IH HG HGt Hargs Hwsc K Hne.
  unfold proj_dispatch in Hne |- *.
  change (pr_npars (mr_rd mr) p + pr_arg (mr_rd mr) p) with (pidx mr p) in *.
  pose proof (@pk_stuck F mr X T _ _ _ _ K) as Hst.
  destruct (proj_fires F mr p sc) eqn:Ep; [|(apply stuck_typed; [intros q; discriminate|exact Hst|exact Hne])].
  destruct sc as [| | | |r np bt prho fs| |a0 cargs|];
    try (apply stuck_typed; [intros q; discriminate|exact Hst|exact Hne]).
  - assert (Hwb : Forall twf prho /\ Forall twf fs /\ forallb (iclosed (length prho)) (tblock_pars np bt) = true /\
                  forallb ifix_ok (tblock_pars np bt) = true) by (inversion Hwsc; subst; auto).
    destruct Hwb as (Hp & Hfs & Hcp & Hfp).
    destruct (pidx mr p <? np) eqn:Elt.
    + destruct (nth_error (tblock_pars np bt) (pidx mr p)) as [q|] eqn:Eq;
        [|(apply stuck_typed; [intros q; discriminate|exact Hst|exact Hne])].
      assert (Hwq : twf (mkthunk F mr gr hk n G q prho)).
      { destruct (U n) as (_ & _ & _ & _ & Hmk & _).
        exact (Hmk G q prho HG Hp (forallb_nth_error _ _ _ _ Hcp Eq) (forallb_nth_error _ _ _ _ Hfp Eq)). }
      destruct (ta_mkthunk _ IH G q prho HG Hp (forallb_nth_error _ _ _ _ Hcp Eq) (forallb_nth_error _ _ _ _ Hfp Eq) HGt)
        as (th & Eth & Htk).
      rewrite Eth in Hne, Hwq |- *.
      exact (ta_apply _ IH G _ args x HG Hwq Hargs HGt
               (@pk_par F mr X T _ _ _ _ K r np bt prho fs q th Ep eq_refl (proj1 (Nat.ltb_lt _ _) Elt) Eq Htk) Hne).
    + destruct (nth_error fs (pidx mr p - np)) as [a|] eqn:Ea;
        [|(apply stuck_typed; [intros q; discriminate|exact Hst|exact Hne])].
      exact (ta_apply _ IH G a args x HG (Forall_nth_error _ _ _ _ Hfs Ea) Hargs HGt
               (@pk_field F mr X T _ _ _ _ K r np bt prho fs a Ep eq_refl (proj1 (Nat.ltb_ge _ _) Elt) Ea) Hne).
  - destruct (nth_error cargs (pidx mr p)) as [a|] eqn:Ea;
      [|(apply stuck_typed; [intros q; discriminate|exact Hst|exact Hne])].
    assert (Hwc : Forall twf cargs) by (inversion Hwsc; subst; auto).
    exact (ta_apply _ IH G a args x HG (Forall_nth_error _ _ _ _ Hwc Ea) Hargs HGt
             (@pk_accu F mr X T _ _ _ _ K a0 cargs a Ep eq_refl Ea) Hne).
Qed.

Lemma t_eval_step : forall n, t_all n -> t_eval (S n).
Proof.
  intros n IH G t env args x HG Henv Hargs Hc Hf HGt Hx Hne.
  assert (Hw0 : forall t' v, iclosed (length env) t' = true -> ifix_ok t' = true ->
            eval F mr gr hk (S n) G t' env [] = v -> v <> Tbot -> twf v).
  { intros t' v Hc' Hf' Ev Hv. subst v. exact (twfn (S n) G t' env [] HG Henv (Forall_nil _) Hc' Hf' Hv). }
  assert (Hstk : forall a0, (forall q, a0 <> TAid q) -> V x (Taccu a0 args) ->
            apply F mr gr hk n G (Taccu a0 []) args <> Tbot -> V x (apply F mr gr hk n G (Taccu a0 []) args)).
  { intros a0 Ha0 Hv Hne'. rewrite (apply_accu_noquot n G a0 args (quot_pos_nonid a0 Ha0) Hne'). exact Hv. }
  destruct t as [i|g|na A B|na A b|na d A b|f a|r|ci pars pr c brs|p c|mfix i|p|p].
  - (* variable *)
    rewrite eval_rel_S in Hne |- *. destruct (inth i env) as [v|] eqn:Ei; [|contradiction].
    exact (ta_apply _ IH G v args x HG (Forall_inth _ _ _ _ Henv Ei) Hargs HGt
             (@H_rel F mr gr hk X T RW i env args x v Hx Ei) Hne).
  - (* atom *)
    rewrite eval_atom_S in Hne |- *. destruct (gget G g) as [v|] eqn:Eg.
    + destruct (kgtab_ok_slot F dA Ft mr R G g v HG Eg) as [Hwv _].
      destruct (@H_atom_glob F mr gr hk X T RW g env args x v Hx (HGt g v Eg)) as [Ha|((Ev & Eq) & Hv)].
      * exact (ta_apply _ IH G v args x HG Hwv Hargs HGt Ha Hne).
      * subst v. rewrite (apply_accu_noquot n G _ args Eq Hne). exact Hv.
    + destruct (f_delta F g) eqn:Ed; [contradiction|].
      destruct (@H_atom_free F mr gr hk X T RW g env args x Hx Ed) as [Ha|(Eq & Hv)].
      * refine (ta_apply _ IH G _ args x HG _ Hargs HGt Ha Hne).
        refine (Hw0 (Iatom g) _ Hc Hf _ _); [|discriminate]. rewrite eval_atom_S, Eg, Ed. apply apply_nil.
      * rewrite (apply_accu_noquot n G _ args Eq Hne). exact Hv.
  - (* product *)
    rewrite eval_prod_S in Hne |- *. cbn [iclosed ifix_ok] in Hc, Hf.
    apply andb_prop in Hc as [HcA _]. apply andb_prop in Hf as [HfA _].
    destruct (is_bot (eval F mr gr hk n G A env [])) eqn:Eb; [contradiction|]. apply is_bot_false in Eb.
    destruct (@H_prod F mr gr hk X T RW na A B env args x Hx) as (Ea & x0 & HA & Hk). subst args.
    rewrite apply_nil. apply Hk; [exact Eb|].
    exact (ta_eval _ IH G A env [] x0 HG Henv (Forall_nil _) HcA HfA HGt HA Eb).
  - (* λ *)
    rewrite eval_lam_S in Hne |- *.
    refine (ta_apply _ IH G _ args x HG _ Hargs HGt (@H_lam F mr gr hk X T RW na A b env args x Hx) Hne).
    refine (Hw0 (Ilam na A b) _ Hc Hf _ _); [|discriminate]. rewrite eval_lam_S. apply apply_nil.
  - (* let *)
    rewrite eval_let_S in Hne |- *. destruct (f_zeta F) eqn:Ez.
    + cbn [iclosed ifix_ok] in Hc, Hf.
      apply andb_prop in Hc as [Hc HcB]. apply andb_prop in Hc as [HcD _].
      apply andb_prop in Hf as [Hf HfB]. apply andb_prop in Hf as [HfD _].
      destruct (is_bot (eval F mr gr hk n G d env [])) eqn:Eb; [contradiction|]. apply is_bot_false in Eb.
      destruct (@H_let_zeta F mr gr hk X T RW na d A b env args x Hx Ez) as (x0 & HD & Hk).
      destruct (Hk _ Eb (ta_eval _ IH G d env [] x0 HG Henv (Forall_nil _) HcD HfD HGt HD Eb)) as (x' & HB & Hto).
      apply Hto.
      exact (ta_eval _ IH G b _ args x' HG
               (Forall_cons _ (twfn n G d env [] HG Henv (Forall_nil _) HcD HfD Eb) Henv)
               Hargs HcB HfB HGt HB Hne).
    + apply Hstk; [intros q; discriminate| |exact Hne].
      exact (@H_let_accu F mr gr hk X T RW na d A b env args x Hx Ez).
  - (* application *)
    rewrite eval_app_S in Hne |- *. destruct (ctor_head f) as [r|] eqn:Eh.
    + destruct (spine_len (Iapp f a) =? mr_npars mr r + mr_arity mr r) eqn:Es.
      * destruct (evfields F mr gr hk n G (Iapp f a) (mr_arity mr r) env []) as [fs|] eqn:Ef; [|contradiction].
        pose proof Es as Es'. apply Nat.eqb_eq in Es'.
        destruct (@H_ctor_block F mr gr hk X T RW f a r env args x Hx Eh Es') as (xs & Hxs & Hk).
        pose proof (ta_evfields _ IH G (Iapp f a) (mr_arity mr r) env [] xs [] fs HG Henv Hc Hf HGt Hxs
                      All2_nil Ef) as Hfs.
        rewrite app_nil_r in Hfs.
        refine (ta_apply _ IH G _ args x HG _ Hargs HGt (Hk fs Hfs) Hne).
        refine (Hw0 (Iapp f a) _ Hc Hf _ _); [|discriminate]. rewrite eval_app_S, Eh, Es, Ef. apply apply_nil.
      * destruct (evargs F mr gr hk n G (snd (spine (Iapp f a))) env) as [vs|] eqn:Ev; [|contradiction].
        pose proof Es as Es'. apply Nat.eqb_neq in Es'.
        destruct (@H_ctor_spine F mr gr hk X T RW f a r env args x Hx Eh Es') as (xs & Hxs & Hk).
        pose proof (spine_args_closed _ _ Hc) as Hcs. pose proof (spine_args_fixok _ Hf) as Hfs.
        destruct (Hk vs (ta_evargs _ IH G _ env xs vs HG Henv Hcs Hfs HGt Hxs Ev)) as (x' & HE & Hto).
        apply Hto.
        assert (Hwv : Forall twf vs).
        { destruct (U n) as (_ & _ & Hea & _). exact (proj1 (Hea G _ env vs HG Henv Hcs Hfs Ev)). }
        exact (ta_eval _ IH G (Ictor r) env (vs ++ args) x' HG Henv (proj2 (List.Forall_app _ _ _) (conj Hwv Hargs))
                 eq_refl eq_refl HGt HE Hne).
    + cbn [iclosed ifix_ok] in Hc, Hf. apply andb_prop in Hc as [Hcf Hca]. apply andb_prop in Hf as [Hff Hfa].
      destruct (is_bot (eval F mr gr hk n G a env [])) eqn:Eb; [contradiction|]. apply is_bot_false in Eb.
      destruct (@H_app F mr gr hk X T RW f a env args x Hx Eh) as (x0 & HA & Hk).
      destruct (Hk _ Eb (ta_eval _ IH G a env [] x0 HG Henv (Forall_nil _) Hca Hfa HGt HA Eb)) as (x' & HF & Hto).
      apply Hto.
      exact (ta_eval _ IH G f env _ x' HG Henv
               (Forall_cons _ (twfn n G a env [] HG Henv (Forall_nil _) Hca Hfa Eb) Hargs) Hcf Hff HGt HF Hne).
  - (* constructor *)
    rewrite eval_ctor_S in Hne |- *. destruct (mr_npars mr r + mr_arity mr r =? 0) eqn:E0.
    + refine (ta_apply _ IH G _ args x HG _ Hargs HGt
                (@H_ctor0 F mr gr hk X T RW r env args x Hx (proj1 (Nat.eqb_eq _ _) E0)) Hne).
      refine (Hw0 (Ictor r) _ Hc Hf _ _); [|discriminate]. rewrite eval_ctor_S, E0. apply apply_nil.
    + apply Hstk; [intros q; discriminate| |exact Hne].
      exact (@H_ctor_accu F mr gr hk X T RW r env args x Hx (proj1 (Nat.eqb_neq _ _) E0)).
  - (* match *)
    rewrite eval_case_S_disp in Hne |- *.
    destruct (is_bot (force_val (eval F mr gr hk n G c env []))) eqn:Eb; [contradiction|].
    apply is_bot_false in Eb.
    pose proof Hc as Hc'. rewrite iclosed_case_scr in Hc'. apply andb_prop in Hc' as [Hsw Hcc].
    pose proof Hf as Hf'. rewrite ifix_ok_case_scr in Hf'. apply andb_prop in Hf' as [Hswf Hfc].
    pose proof (force_val_bot _ Eb) as Eb'.
    assert (Hwsc : twf (force_val (eval F mr gr hk n G c env [])) /\
                   is_thunk (force_val (eval F mr gr hk n G c env [])) = false).
    { destruct (force_val_ok F dA Ft mr R R_refl _ (twfn n G c env [] HG Henv (Forall_nil _) Hcc Hfc Eb') Eb)
        as (Hw1 & Hnt & _). auto. }
    destruct Hwsc as [Hwsc Hnt].
    destruct (@H_case F mr gr hk X T RW n G ci pars pr c brs env args x Hx) as (x0 & Hxc & Hk).
    pose proof (force_val_typed x0 _ (ta_eval _ IH G c env [] x0 HG Henv (Forall_nil _) Hcc Hfc HGt Hxc Eb') Eb)
      as Hvsc.
    exact (t_case_dispatch n G ci pars pr c brs env args x _ IH HG HGt Henv Hargs Hc Hf Hwsc
             (Hk _ Eb Hnt Hvsc) Hne).
  - (* projection *)
    rewrite eval_proj_S_disp in Hne |- *. cbn [iclosed ifix_ok] in Hc, Hf.
    destruct (is_bot (force_val (eval F mr gr hk n G c env []))) eqn:Eb; [contradiction|].
    apply is_bot_false in Eb.
    pose proof (force_val_bot _ Eb) as Eb'.
    assert (Hwsc : twf (force_val (eval F mr gr hk n G c env [])) /\
                   is_thunk (force_val (eval F mr gr hk n G c env [])) = false).
    { destruct (force_val_ok F dA Ft mr R R_refl _ (twfn n G c env [] HG Henv (Forall_nil _) Hc Hf Eb') Eb)
        as (Hw1 & Hnt & _). auto. }
    destruct Hwsc as [Hwsc Hnt].
    destruct (@H_proj F mr gr hk X T RW p c env args x Hx) as (x0 & Hxc & Hk).
    pose proof (force_val_typed x0 _ (ta_eval _ IH G c env [] x0 HG Henv (Forall_nil _) Hc Hf HGt Hxc Eb') Eb)
      as Hvsc.
    exact (t_proj_dispatch n G p args x _ IH HG HGt Hargs Hwsc (Hk _ Eb Hnt Hvsc) Hne).
  - (* fixpoint *)
    rewrite eval_fix_S in Hne |- *.
    refine (ta_apply _ IH G _ args x HG _ Hargs HGt (@H_fix F mr gr hk X T RW mfix i env args x Hx) Hne).
    refine (Hw0 (Ifix mfix i) _ Hc Hf _ _); [|discriminate]. rewrite eval_fix_S. apply apply_nil.
  - (* thunk *)
    rewrite eval_thunk_S in Hne |- *. cbn [iclosed ifix_ok] in Hc, Hf.
    destruct (ta_mkthunk _ IH G p env HG Henv Hc Hf HGt) as (th & Eth & Htk).
    rewrite Eth in Hne |- *.
    refine (ta_apply _ IH G _ args x HG _ Hargs HGt (@H_ithunk F mr gr hk X T RW p env args x Hx th Htk) Hne).
    refine (Hw0 (Ithunk p) _ Hc Hf _ _); [|discriminate]. rewrite eval_thunk_S, Eth. apply apply_nil.
  - (* force *)
    rewrite eval_force_S in Hne |- *. pose proof Hc as Hc0. pose proof Hf as Hf0. cbn [iclosed ifix_ok] in Hc, Hf.
    assert (Ep : force_val (eval F mr gr hk n G p env []) <> Tbot).
    { intros E. rewrite E, apply_bot in Hne. contradiction. }
    pose proof (force_val_bot _ Ep) as Ep'.
    destruct (@H_iforce F mr gr hk X T RW p env args x Hx) as (x0 & HP & Hk).
    destruct (Hk _ Ep' (ta_eval _ IH G p env [] x0 HG Henv (Forall_nil _) Hc Hf HGt HP Ep')) as [Hb|(x' & HA & Hto)];
      [contradiction|].
    apply Hto. refine (ta_apply _ IH G _ args x' HG _ Hargs HGt HA Hne).
    refine (Hw0 (Iforce p) _ Hc0 Hf0 _ Ep). rewrite eval_force_S. apply apply_nil.
Qed.

Lemma t_all_S : forall n, t_all n -> t_all (S n).
Proof.
  intros n IH. constructor.
  - exact (t_eval_step n IH).
  - exact (t_apply_step n IH).
  - exact (t_evargs_step n IH).
  - exact (t_evfields_step n IH).
  - exact (t_mkthunk_step n IH).
  - exact (t_mkthunks_step n IH).
  - exact (t_bind_ctx_step n IH).
  - exact (t_grab_step n IH).
  - exact (t_bind_nest_step n IH).
  - exact (t_enter_fix_step n IH).
  - exact (t_grabrec_step n IH).
Defined.

Theorem t_all_all : forall n, t_all n.
Proof. induction n as [|n IH]; [exact t_all_0|exact (t_all_S n IH)]. Defined.

(** ** 4. The theorems *)

Theorem eval_typed : forall n G t env args x,
  gtab_ok G -> Forall twf env -> Forall twf args ->
  iclosed (length env) t = true -> ifix_ok t = true -> gtyped G -> E t env args x ->
  eval F mr gr hk n G t env args <> Tbot -> V x (eval F mr gr hk n G t env args).
Proof. intros n. exact (ta_eval _ (t_all_all n)). Qed.

Theorem apply_typed : forall n G v args x,
  gtab_ok G -> twf v -> Forall twf args -> gtyped G -> Ap v args x ->
  apply F mr gr hk n G v args <> Tbot -> V x (apply F mr gr hk n G v args).
Proof. intros n. exact (ta_apply _ (t_all_all n)). Qed.

Theorem whnf_typed : forall n G t env x,
  gtab_ok G -> Forall twf env ->
  iclosed (length env) t = true -> ifix_ok t = true -> gtyped G -> E t env [] x ->
  whnf F mr gr hk n G t env <> Tbot -> V x (whnf F mr gr hk n G t env).
Proof.
  intros n G t env x HG Henv Hc Hf HGt Hx Hne. unfold whnf in *.
  apply force_val_typed; [|exact Hne].
  exact (eval_typed n G t env [] x HG Henv (Forall_nil _) Hc Hf HGt Hx (force_val_bot _ Hne)).
Qed.

(** The two dispatches at any fuel ([ValueUnfold.unf]'s re-dispatch). *)
Theorem case_dispatch_typed : forall n G ci pars pr c brs env args x sc, gtab_ok G -> gtyped G ->
  Forall twf env -> Forall twf args ->
  iclosed (length env) (Icase ci pars pr c brs) = true -> ifix_ok (Icase ci pars pr c brs) = true ->
  twf sc -> case_k F mr gr hk T n G ci pars pr brs env args x sc ->
  case_dispatch n G ci pars pr brs env args sc <> Tbot -> V x (case_dispatch n G ci pars pr brs env args sc).
Proof. intros n G ci pars pr c brs env args x sc. exact (t_case_dispatch n G ci pars pr c brs env args x sc (t_all_all n)). Qed.

Theorem proj_dispatch_typed : forall n G p args x sc, gtab_ok G -> gtyped G -> Forall twf args ->
  twf sc -> proj_k F mr T p args x sc ->
  proj_dispatch n G p args sc <> Tbot -> V x (proj_dispatch n G p args sc).
Proof. intros n G p args x sc. exact (t_proj_dispatch n G p args x sc (t_all_all n)). Qed.

(** ** 5. The linked table

    Two rows on the slots, stated over the slot's shape and not its
    construction: a δ slot is any global thunk [Tthunk (Some g, p, e) th]
    whose forcing is typed at every index of [gcode g] (the header [p, e]
    is free, so E2's header [Iatom g, []] fits); a blocked slot is the
    atom. Only [tlink_typed]'s proof looks at [tlink_slot]. *)
Hypothesis HFt_d : forall g, f_delta F g = true -> f_delta Ft g = true.
Hypothesis HdA : forall g, f_delta F g = false -> dA g = false.

Theorem tlink_typed : forall gcode ng mfuel,
  (forall g, gidx_to_nat g < ng -> f_delta F g = true ->
     strip (gcode g) = glob g /\ iscoped (gidx_of_nat ng) 0 (gcode g) = true) ->
  (forall g p e th, gidx_to_nat g < ng -> f_delta F g = true -> tk_ok (gcode g) [] th ->
     tf_slot T g (Tthunk (Some g, p, e) th)) ->
  (forall g, gidx_to_nat g < ng -> f_delta F g = false -> tf_slot T g (Taccu (TAid g) [])) ->
  gtyped (tlink F mr gr hk gcode ng mfuel).
Proof.
  intros gcode ng mfuel Hcode Hslot Hfree. unfold tlink.
  assert (Hgen : forall l G, gtab_ok G -> gtyped G -> (forall g, In g l -> gidx_to_nat g < ng) ->
            gtab_ok (fold_left (fun G g => gset G g (tlink_slot F mr gr hk gcode mfuel G g)) l G) *
            gtyped (fold_left (fun G g => gset G g (tlink_slot F mr gr hk gcode mfuel G g)) l G)).
  { induction l as [|g l IH]; intros G HG HGt Hl; cbn [fold_left]; [split; [exact HG|exact HGt]|].
    assert (Hg : gidx_to_nat g < ng) by (apply Hl; left; reflexivity).
    pose proof (ktlink_slot_ok F dA Ft mr glob gr hk HFt_d R R_refl R_trans HR_F R_mkIApps_head R_app_r
                  R_case_scr R_let_d R_prod_l R_proj KR_sing0 KR_guard KR_whnf KR_quot HdA gcode ng mfuel G g HG Hg
                  (Hcode g Hg)) as [Hsw _].
    apply IH; [| |intros g' Hg'; apply Hl; right; exact Hg'].
    - split.
      + intros g' v Eg. rewrite gget_gset in Eg.
        destruct (Nat.eqb_spec (gidx_to_nat g) (gidx_to_nat g')) as [Heq|Hne].
        * apply gidx_to_nat_inj in Heq. subst g'. injection Eg as <-.
          exact (ktlink_slot_ok F dA Ft mr glob gr hk HFt_d R R_refl R_trans HR_F R_mkIApps_head R_app_r
                  R_case_scr R_let_d R_prod_l R_proj KR_sing0 KR_guard KR_whnf KR_quot HdA gcode ng mfuel G g HG Hg
                  (Hcode g Hg)).
        * exact (proj1 HG g' v Eg).
      + intros g' _ Ed. exact (HdA g' Ed).
    - intros g' v Eg. rewrite gget_gset in Eg.
      destruct (Nat.eqb_spec (gidx_to_nat g) (gidx_to_nat g')) as [Heq|Hne]; [|exact (HGt g' v Eg)].
      apply gidx_to_nat_inj in Heq. subst g'. injection Eg as <-. unfold tlink_slot.
      destruct (f_delta F g) eqn:Ed; [|exact (Hfree g Hg Ed)].
      apply (Hslot g _ _ _ Hg Ed). intros x Hx. rewrite Thunk.force_delay.
      destruct (is_bot (whnf F mr gr hk (pred mfuel) G (gcode g) [])) eqn:Eb; [left; apply is_bot_true; exact Eb|right].
      apply is_bot_false in Eb.
      destruct (Hcode g Hg Ed) as [_ Hsc]. unfold iscoped in Hsc.
      apply andb_prop in Hsc as [Hsc _]. apply andb_prop in Hsc as [Hc Hf].
      split; [exact (whnf_typed (pred mfuel) G (gcode g) [] x HG (Forall_nil _) Hc Hf HGt Hx Eb)|].
      destruct (kwhnf_sound F dA Ft mr glob gr hk R R_refl R_trans HR_F R_mkIApps_head R_app_r
                  R_case_scr R_let_d R_prod_l R_proj KR_sing0 KR_guard KR_whnf KR_quot (pred mfuel) G (gcode g) []
                  HG (Forall_nil _) Hc Hf Eb) as (_ & Hnt & _).
      destruct (whnf F mr gr hk (pred mfuel) G (gcode g) []) eqn:Ew; try reflexivity. exfalso. eapply Hnt; reflexivity. }
  apply Hgen.
  - split; [intros g v Eg; rewrite gget_leaf in Eg; discriminate|intros g _ Ed; exact (HdA g Ed)].
  - intros g v Eg. rewrite gget_leaf in Eg. discriminate.
  - intros g Hg. rewrite gidx_seq_spec in Hg. apply in_map_iff in Hg as (k & <- & Hk).
    apply in_seq in Hk. rewrite gidx_to_of. lia.
Qed.

End Typed.

(** ** 6. The instance without kernel steps, at the non-block fragment

    [ILLazySound] §16's instance: [gr_none], [hk_none], the thunk chains in
    [ired_nb (mr_rd mr) glob Ft] (review F1).  The rows [H_quot] and
    [ck_guard] are vacuous there ([quot_pos gr_none _ = None],
    [hk_guard hk_none _ = None]) but stay fields of [trows]. *)

Section TypedNb.
Variables (F : flags) (dA : gidx -> bool) (Ft : flags) (mr : mreadings) (glob : gidx -> il).
Hypothesis HFt_d : forall g, f_delta F g = true -> f_delta Ft g = true.
Hypothesis HFt_r : forall t u, ired_nb (mr_rd mr) glob F t u -> ired_nb (mr_rd mr) glob Ft t u.
Hypothesis HdA : forall g, f_delta F g = false -> dA g = false.
Local Notation rd := (mr_rd mr).
Local Notation twf := (ILLazyInv.twf_nb F dA Ft mr glob).
Local Notation gtab_ok := (ILLazyInv.gtab_ok_nb F dA Ft mr glob).
Context {X : Type} (T : tfam X) (RW : trows F mr gr_none hk_none T).

Local Ltac none_tac :=
  intros;
  first
  [ apply ired_nb_refl | eapply ired_nb_trans; eassumption | apply HFt_r; assumption
  | apply ired_nb_mkIApps_head; assumption | apply ired_nb_app_r; assumption | apply ired_nb_case_scr; assumption
  | apply ired_nb_let_d; assumption | apply ired_nb_prod_l; assumption | apply ired_nb_proj; assumption
  | match goal with H : sing_fires _ gr_none _ _ = _ |- _ => rewrite sing_fires_none in H; discriminate H end
  | match goal with H : hk_whnf hk_none _ _ _ = _ |- _ => cbn in H; discriminate H end
  | match goal with H : quot_pos gr_none _ = _ |- _ => rewrite quot_pos_none in H; discriminate H end ].

Theorem eval_typed_nb : forall n G t env args x,
  gtab_ok G -> Forall twf env -> Forall twf args ->
  iclosed (length env) t = true -> ifix_ok t = true -> gtyped T G -> tf_eval T t env args x ->
  eval F mr gr_none hk_none n G t env args <> Tbot -> tf_val T x (eval F mr gr_none hk_none n G t env args).
Proof.
  simple refine (@eval_typed F dA Ft mr glob gr_none hk_none (ired_nb rd glob Ft)
                   _ _ _ _ _ _ _ _ _ _ _ _ _ X T RW); none_tac.
Qed.

Theorem apply_typed_nb : forall n G v args x,
  gtab_ok G -> twf v -> Forall twf args -> gtyped T G -> tf_apply T v args x ->
  apply F mr gr_none hk_none n G v args <> Tbot -> tf_val T x (apply F mr gr_none hk_none n G v args).
Proof.
  simple refine (@apply_typed F dA Ft mr glob gr_none hk_none (ired_nb rd glob Ft)
                   _ _ _ _ _ _ _ _ _ _ _ _ _ X T RW); none_tac.
Qed.

Theorem whnf_typed_nb : forall n G t env x,
  gtab_ok G -> Forall twf env ->
  iclosed (length env) t = true -> ifix_ok t = true -> gtyped T G -> tf_eval T t env [] x ->
  whnf F mr gr_none hk_none n G t env <> Tbot -> tf_val T x (whnf F mr gr_none hk_none n G t env).
Proof.
  simple refine (@whnf_typed F dA Ft mr glob gr_none hk_none (ired_nb rd glob Ft)
                   _ _ _ _ _ _ _ _ _ _ _ _ _ X T RW); none_tac.
Qed.

Theorem case_dispatch_typed_nb : forall n G ci pars pr c brs env args x sc, gtab_ok G -> gtyped T G ->
  Forall twf env -> Forall twf args ->
  iclosed (length env) (Icase ci pars pr c brs) = true -> ifix_ok (Icase ci pars pr c brs) = true ->
  twf sc -> case_k F mr gr_none hk_none T n G ci pars pr brs env args x sc ->
  case_dispatch F mr gr_none hk_none n G ci pars pr brs env args sc <> Tbot ->
  tf_val T x (case_dispatch F mr gr_none hk_none n G ci pars pr brs env args sc).
Proof.
  simple refine (@case_dispatch_typed F dA Ft mr glob gr_none hk_none (ired_nb rd glob Ft)
                   _ _ _ _ _ _ _ _ _ _ _ _ _ X T RW); none_tac.
Qed.

Theorem proj_dispatch_typed_nb : forall n G p args x sc, gtab_ok G -> gtyped T G -> Forall twf args ->
  twf sc -> proj_k F mr T p args x sc ->
  proj_dispatch F mr gr_none hk_none n G p args sc <> Tbot ->
  tf_val T x (proj_dispatch F mr gr_none hk_none n G p args sc).
Proof.
  simple refine (@proj_dispatch_typed F dA Ft mr glob gr_none hk_none (ired_nb rd glob Ft)
                   _ _ _ _ _ _ _ _ _ _ _ _ _ X T RW); none_tac.
Qed.

Theorem tlink_typed_nb : forall gcode ng mfuel,
  (forall g, gidx_to_nat g < ng -> f_delta F g = true ->
     strip (gcode g) = glob g /\ iscoped (gidx_of_nat ng) 0 (gcode g) = true) ->
  (forall g p e th, gidx_to_nat g < ng -> f_delta F g = true -> tk_ok T (gcode g) [] th ->
     tf_slot T g (Tthunk (Some g, p, e) th)) ->
  (forall g, gidx_to_nat g < ng -> f_delta F g = false -> tf_slot T g (Taccu (TAid g) [])) ->
  gtyped T (tlink F mr gr_none hk_none gcode ng mfuel).
Proof.
  simple refine (@tlink_typed F dA Ft mr glob gr_none hk_none (ired_nb rd glob Ft)
                   _ _ _ _ _ _ _ _ _ _ _ _ _ X T RW HFt_d HdA); none_tac.
Qed.

End TypedNb.
