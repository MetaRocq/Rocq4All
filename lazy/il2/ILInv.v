(** * ILInv.v — the run invariant: scoping only (DESIGN.md §4.3, §10 M1)

    M1, ported from [model/theories/ILInv.v].  The old [inv] had syntactic
    clauses and one semantic clause, [isafe] (no reduct of the decoded
    term contains an ill-typed stuck shape [bad]): the machine needed
    typing facts (a matched block's size is the branch's arity, GRABREC's
    recursive argument is not a fixpoint, ...).  With C25/E4/E5 every
    inspection site has an accumulator fallback and tests PCUIC's side
    condition itself, so **[isafe], [bad] and [local_ok] are gone**: the
    invariant is the decoding plus scoping.  Also gone: the capture runs
    ([lz_view]/[lz_ok]/[prov], no captures), [site_ok] (no source table),
    [wf_branches] and the arity clauses of [cwf].

    Clauses:
    - [cwf n t]: [iscoped] (IL-closed at [n], fixpoint indices and atoms in
      range) — the machine's scoping of a code term;
    - [wfc n k]: the code register and saved return codes, per operation;
    - [code_ok]: the prologue shapes ([GRAB], [GRABREC], [RESTART],
      [ACCUMULATE], [UPDATE]);
    - [stack_ok]/[stk_ok]: the frame discipline (body, update, regrab);
    - [hwf]: every heap object is scoped (and C1: a product's codomain is a
      λ-closure; an [Afix] points to its partial application);
    - [wf_iheap]: freshness, an evaluated thunk's term reduces to its
      value's decoding (the soundness half of the silent update), the
      skip-paps' recursive argument;
    - [globals_ok]: slot [g] holds a thunk of code [p] with [strip p = glob
      g] when [f_delta F g], an [Aid g] accumulator otherwise;
    - [inv]: all of the above and [dstate]. *)

From Stdlib Require Import List Arith PArith Lia Relations.
From MetaRocq.Common Require Import BasicAst.
From IL2 Require Import IL ILRed ILMachine ILDecode.
Import ListNotations.

Set Default Goal Selector "!".
Open Scope bool_scope.

Section Inv.
Variables (F : flags) (c : ilconfig) (glob : gidx -> il).

Definition rdc : readings := mr_rd (ic_mr c).
Definition ng : nat := length (ic_globals c).

(** ** 1. Code *)

Definition cwf (n : nat) (t : il) : Prop := iscoped (gidx_of_nat ng) n t = true.

Inductive wfc : nat -> icont -> Prop :=
| wfc_nil : forall n, wfc n nil
| wfc_eval : forall n u k, cwf n u -> wfc n k -> wfc n (OPeval u :: k)
| wfc_access : forall n i k, i < n -> wfc n k -> wfc n (OPaccess i :: k)
| wfc_global : forall n g k, gidx_to_nat g < ng -> wfc n k -> wfc n (OPgetglobal g :: k)
| wfc_pusharg : forall n a k, wfc n (OPeval a :: k) -> wfc n (OPpusharg :: OPeval a :: k)
| wfc_letbind : forall n na A k, cwf n A -> wfc (S n) k -> wfc n (OPletbind na A :: k)
| wfc_unbind : forall n j k, j <= n -> wfc (n - j) k -> wfc n (OPunbind j :: k)
| wfc_pushret : forall n k1 k, wfc n k1 -> wfc n k -> wfc n (OPpushretaddr k1 :: k)
| wfc_apply : forall n x k, wfc n (OPapply x :: k)
| wfc_applyn : forall n x k, wfc n k -> wfc n (OPapplyn x :: k)
| wfc_appterm : forall n x k, wfc n (OPappterm x :: k)
| wfc_return : forall n k, wfc n (OPreturn :: k)
| wfc_jump : forall n k, wfc n (OPjump :: k)
| wfc_closure : forall n t k, is_lam t = true -> cwf n t -> wfc n k -> wfc n (OPclosure t :: k)
| wfc_closurerec : forall n mfix i k, cwf n (Ifix mfix i) -> wfc n k -> wfc n (OPclosurerec mfix i :: k)
| wfc_ctor : forall n r k, wfc n k -> wfc n (OPctor r :: k)
| wfc_makeblock : forall n r pars sz k, Forall (cwf n) pars -> wfc n k -> wfc n (OPmakeblock r pars sz :: k)
| wfc_makeprod : forall n na k, wfc n k -> wfc n (OPmakeprod na :: k)
| wfc_bindfields : forall n ci pars ctx k,
    cwf n (Icase ci pars (Ictor gidx_first) (Ictor gidx_first) [(ctx, Ictor gidx_first)]) -> wfc (length ctx + n) k ->
    wfc n (OPbindfields ci pars ctx :: k)
| wfc_proj : forall n p k, wfc n k -> wfc n (OPproj p :: k)
| wfc_switch : forall n ci pars pr brs bk k,
    cwf n (Icase ci pars pr (Ictor gidx_first) brs) -> wfc n bk -> wfc n (OPswitch ci pars pr brs bk :: k)
| wfc_makeswitch : forall n ci pars pr brs k,
    cwf n (Icase ci pars pr (Ictor gidx_first) brs) -> wfc n k -> wfc n (OPmakeswitch ci pars pr brs :: k)
| wfc_lazy : forall n p k, cwf n p -> wfc n k -> wfc n (OPlazy p :: k)
| wfc_force : forall n k, wfc n k -> wfc n (OPforce :: k)
| wfc_stop : forall n k, wfc n (OPstop :: k).

(** [f] is entered at the λ-nest [t]: a closure of [t], or a fixpoint
    component whose body is [t]. *)
Definition fn_nest (h : ilheap) (f : ilvalue) (t : il) : Prop :=
  (exists l rho, f = Vblk l /\ ih_get h l = Some (Oclos t rho)) \/
  (exists l i mfix rho d, f = Vfixc l i /\ ih_get h l = Some (Ofix mfix rho) /\
                          nth_error mfix i = Some d /\ fd_body d = t).

Definition code_ok (h : ilheap) (code : icont) (fn : ilvalue) (rho : list ilvalue) : Prop :=
  match code with
  | OPgrab t _ :: k =>
      fn_nest h fn t /\ k = OPeval (nest_body t) :: OPreturn :: nil /\
      cwf (length rho) t /\ cwf (nest_arity t + length rho) (nest_body t)
  | OPgrabrec r t :: k =>
      fn_nest h fn t /\ (exists l i mfix rho0 d, fn = Vfixc l i /\ ih_get h l = Some (Ofix mfix rho0) /\
                          nth_error mfix i = Some d /\ fd_rarg d = r) /\
      k = OPgrab t true :: OPeval (nest_body t) :: OPreturn :: nil /\
      cwf (length rho) t /\ cwf (nest_arity t + length rho) (nest_body t)
  | OPrestart :: _ | OPaccumulate :: _ | OPupdate :: _ => True
  | _ => wfc (length rho) code
  end.

(** ** 2. The stack: body frames, update frames ([il_force]'s
    [Sframe [OPupdate] w nil 0]), and the regrab frame below an update
    frame (GRABREC forcing its recursive argument) *)

Definition body_frame (code : icont) (e : list ilvalue) : Prop := wfc (length e) code.

Definition regrab_frame (h : ilheap) (code : icont) (f : ilvalue) (e : list ilvalue) (n : nat) : Prop :=
  (exists r t k, code = OPgrabrec r t :: k /\ r <= n) /\ code_ok h code f e.

Definition regrab_slot (code : icont) (tl : list islot) (w : ilvalue) : Prop :=
  forall r t k, code = OPgrabrec r t :: k -> stack_val tl r = Some w.

Fixpoint stack_ok (h : ilheap) (stk : list islot) : Prop :=
  match stk with
  | nil => True
  | Sarg _ :: tl => stack_ok h tl
  | Sframe code f e n :: tl =>
      (body_frame code e /\ stack_ok h tl) \/
      (code = OPupdate :: nil /\ e = nil /\ n = 0 /\
       (stack_ok h tl \/
        match tl with
        | Sframe code' f' e' n' :: tl' =>
            regrab_frame h code' f' e' n' /\ regrab_slot code' tl' f /\ stack_ok h tl'
        | _ => False
        end))
  end.

Definition below_upd (h : ilheap) (w : ilvalue) (tl : list islot) : Prop :=
  stack_ok h tl \/
  match tl with
  | Sframe code' f' e' n' :: tl' => regrab_frame h code' f' e' n' /\ regrab_slot code' tl' w /\ stack_ok h tl'
  | _ => False
  end.

Definition stk_ok (s : istate) : Prop :=
  match is_code s with
  | OPupdate :: _ => below_upd (is_heap s) (is_fn s) (is_stack s)
  | _ => stack_ok (is_heap s) (is_stack s)
  end.

(** ** 3. The heap *)

Definition ohwf (h : ilheap) (o : ilobj) : Prop :=
  match o with
  | Oclos t rho => is_lam t = true /\ cwf (length rho) t
  | Ofix mfix rho => cwf (length rho) (Ifix mfix 0)
  | Othunk _ _ p rho => cwf (length rho) p
  | Oblock _ pars prho _ => Forall (cwf (length prho)) pars
  | Oprod _ _ vB => exists l t rho, vB = Vblk l /\ ih_get h l = Some (Oclos t rho)
  | Opap f args skip =>
      (skip = false /\ exists l t rho, f = Vblk l /\ ih_get h l = Some (Oclos t rho) /\ length args < nest_arity t) \/
      (exists l i mfix rho d, f = Vfixc l i /\ ih_get h l = Some (Ofix mfix rho) /\ nth_error mfix i = Some d /\
                              (length args < nest_arity (fd_body d) \/ length args <= fd_rarg d))
  | Oaccu (Aswitch ci pars pr _ brs rho) _ => cwf (length rho) (Icase ci pars pr (Ictor gidx_first) brs)
  | Oaccu (Alet na d A b rho) _ => cwf (length rho) (Ilet na d A b)
  | Oaccu (Afix _ fp) _ => exists lf f args, fp = Vblk lf /\ ih_get h lf = Some (Opap f args true)
  | Oaccu _ _ => True
  end.

Definition hwf (h : ilheap) : Prop := forall l o, ih_get h l = Some o -> ohwf h o.

Record wf_iheap (h : ilheap) : Prop := {
  wfh_fresh : forall l, (ih_next h <= l)%positive -> ih_get h l = None ;
  (** the soundness half of the silent update: an evaluated thunk's term
      reduces to its value's decoding *)
  wfh_ev : forall l tg v p rho, ih_get h l = Some (Othunk tg (Some v) p rho) ->
     exists Tl tv, dval h (Vblk l) Tl /\ dval h v tv /\ ired rdc glob F Tl tv ;
  wfh_skip : forall l f args, ih_get h l = Some (Opap f args true) ->
     skip_ok h f args /\ (skip_full h f args -> f_fix F = true /\ f_beta F = true)
}.

(** The global slots (§0): one object per atom index, a thunk of [g]'s
    body when δ is on for [g], an [Aid g] accumulator otherwise; distinct
    locations. *)
Definition gslot (g : gidx) (l : iloc) : Prop := nth_error (ic_globals c) (gidx_to_nat g) = Some (Vblk l).

Record globals_ok (h : ilheap) : Prop := {
  gl_slot : forall g, gidx_to_nat g < ng -> exists l, gslot g l ;
  gl_obj  : forall g l, gslot g l ->
     (f_delta F g = true /\ exists ov p, ih_get h l = Some (Othunk (Some g) ov p []) /\ strip p = glob g) \/
     (f_delta F g = false /\ ih_get h l = Some (Oaccu (Aid g) [])) ;
  gl_inj  : forall g g' l, gslot g l -> gslot g' l -> g = g' ;
  (** R4 (C30): a tagged thunk is in its slot *)
  gl_tag  : forall l g ov p rho, ih_get h l = Some (Othunk (Some g) ov p rho) -> gslot g l
}.

(** ** 4. The invariant (no safety clause) *)

Record inv (s : istate) : Prop := mkinv {
  inv_dec  : exists T, dstate rdc glob F c s T ;
  inv_wfh  : wf_iheap (is_heap s) ;
  inv_glob : globals_ok (is_heap s) ;
  inv_hwf  : hwf (is_heap s) ;
  inv_code : code_ok (is_heap s) (is_code s) (is_fn s) (is_env s) ;
  inv_stk  : stk_ok s
}.

(** Runs. *)
Inductive reaches : istate -> istate -> Prop :=
| reaches_refl : forall s, reaches s s
| reaches_step : forall s s1 s', istep_opt F c s = Some (IRunning s1) -> reaches s1 s' -> reaches s s'.

(** The initial hypotheses: the heap is well formed, the globals are in
    place, the environment decodes, the program is scoped. *)
Definition init_ok (t : il) (env : list ilvalue) (h : ilheap) (es : list il) : Prop :=
  wf_iheap h /\ globals_ok h /\ hwf h /\ dvals h env es /\ cwf (length env) t.

(** ** 5. Statements (M1 proof obligations; R5) *)

Lemma cwf_iclosed : forall n t, cwf n t -> iclosed n t = true.
Proof. intros n t H. unfold cwf, iscoped in H. apply andb_prop in H as [H _]. apply andb_prop in H as [H _]. exact H. Qed.

Theorem inv_init : forall t env h es, init_ok t env h es -> inv (il_init t env h).
Proof.
  intros t env h es (Hw & Hg & Hh & Hes & Hc). unfold il_init. constructor; cbn.
  - exists (dsubst es 0 t). eapply ds_eval; [exact Hes|apply cwf_iclosed; exact Hc|]. constructor.
  - exact Hw.
  - exact Hg.
  - exact Hh.
  - constructor; [exact Hc|constructor].
  - exact I.
Qed.

(** [inv_step] is in [ILSim.v]: its decoding half is [sim_step]'s. *)

End Inv.
