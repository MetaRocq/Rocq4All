(** * ILDecode.v — decoding IL-machine states to IL terms (DESIGN.md §4.3)

    M1, ported from [model/theories/ILDecode.v]: values ([dval]/[datom]/
    [dvals]), continuations ([dk]/[dret], one clause per shape [expand]
    produces), states ([dstate], one clause per shape of the code head).
    Every decoding is a closed, [strip]ped term (policy independence:
    [strip] factors the decoding).  What changes:

    - **no source map** ([ilsrcmap] is gone): an atom decodes to [Iatom g],
      an [Actor] to [Ictor r]; a thunk decodes to its payload code closed by
      its environment, *whatever its state* ([dv_thunk] reads the object,
      which [UPDATE] leaves alone: the update is silent, §4.3); a
      global thunk (tagged with its slot) to its atom [Iatom g] (R4, C30);
    - a closure decodes to its λ-nest closed by its environment
      ([dv_clos]), a block to the saturated constructor spine with its
      ghost parameters decoded in their environment ([dv_blk]), a product
      to [Iprod] of the domain and the codomain closure's body ([dv_prod],
      C1), an accumulator to its atom applied to its arguments, with one
      clause per atom ([Aclos]/[Alet]/[Actor]: the head applied to the
      arguments; [Aswitch]: the stuck [Icase]);
    - the continuation clauses gain [OPletbind] (the let's name and type are
      ghost in the code, for the decoding), the product's finisher (the
      codomain closure named, C27), and lose the [LAZY] capture run;
    - the state clauses gain [OPctor], the product's first two steps
      ([ds_prod]/[ds_prod_push], trigger M1-1) and the branch prologue
      [OPbindfields] (after the ι step: [iiota]'s contractum), and
      [OPgrab] reads the λ-nest it carries (unary λ: the domains are in the
      nest, not recoverable from the body).

    The reduction the update frames record is the calculus's [ired rd glob
    F] (a section variable), the relation [il_run_sound F] concludes. *)

From Stdlib Require Import List Arith Lia Relations.
From MetaRocq.Common Require Import BasicAst.
From IL2 Require Import IL ILRed ILMachine.
Import ListNotations.

Set Default Goal Selector "!".
Open Scope bool_scope.

(** Decoding a code term in an environment: [strip], then substitute. *)
Definition dsubst (es : list il) (k : nat) (t : il) : il := isubst es k (strip t).

Definition dctx (ctx : list (aname * option il)) : list (aname * option il) :=
  map (fun d => (fst d, option_map strip (snd d))) ctx.

Definition dbrs (es : list il) (brs : list (list (aname * option il) * il)) : list (list (aname * option il) * il) :=
  map (fun br => (dctx (fst br), dsubst es (length (fst br)) (snd br))) brs.

(** The stuck match: parameters, predicate and branches closed against the
    saved environment, the scrutinee's decoding in place. *)
Definition switch_term (es : list il) (ci : cinfo) (pars : list il) (pr : il) (tv : il)
    (brs : list (list (aname * option il) * il)) : il :=
  Icase ci (map (dsubst es 0) pars) (dsubst es (length (ci_pnames ci)) pr) tv (dbrs es brs).

(** The scoping of a switch's code (the scrutinee is not code). *)
Definition switch_closed (n : nat) (ci : cinfo) (pars : list il) (pr : il)
    (brs : list (list (aname * option il) * il)) : bool :=
  iclosed n (Icase ci pars pr (Ictor gidx_first) brs).

Section Decode.
Variables (rd : readings) (glob : gidx -> il) (F : flags).

Local Definition R : il -> il -> Prop := ired rd glob F.

(** A partial application built after a passed [GRABREC] test ([skip =
    true]) is a value only when it holds the recursive argument (the one
    [GRABREC]'s case (3) builds is reachable only through [Afix]). *)
Definition skip_full (h : ilheap) (f : ilvalue) (args : list ilvalue) : Prop :=
  exists l i mfix rho d, f = Vfixc l i /\ ih_get h l = Some (Ofix mfix rho) /\
    nth_error mfix i = Some d /\ fd_rarg d < length args /\ nest_arity (fd_body d) <> 0.

(** ** 1. Values *)

Inductive dval (h : ilheap) : ilvalue -> il -> Prop :=
| dv_clos : forall l t rho es,
    ih_get h l = Some (Oclos t rho) -> is_lam t = true ->
    dvals h rho es -> iclosed (length rho) t = true ->
    dval h (Vblk l) (dsubst es 0 t)
| dv_pap : forall l f args skip tf ts,
    ih_get h l = Some (Opap f args skip) -> (skip = true -> skip_full h f args) ->
    dval h f tf -> dvals h args ts ->
    dval h (Vblk l) (mkIApps tf ts)
| dv_fix : forall l i mfix rho es,
    ih_get h l = Some (Ofix mfix rho) -> i < length mfix ->
    dvals h rho es -> iclosed (length rho) (Ifix mfix i) = true ->
    dval h (Vfixc l i) (dsubst es 0 (Ifix mfix i))
(** §4.3: whatever the state — the object keeps its code *)
| dv_thunk : forall l ov p rho es,
    ih_get h l = Some (Othunk None ov p rho) ->
    dvals h rho es -> iclosed (length rho) p = true ->
    dval h (Vblk l) (dsubst es 0 p)
(** R4 (C30): a global thunk decodes to its atom, whatever its state (δ
    fires at its force) *)
| dv_gthunk : forall l g ov p rho,
    ih_get h l = Some (Othunk (Some g) ov p rho) ->
    dval h (Vblk l) (Iatom g)
| dv_blk : forall l r pars prho fs es ts,
    ih_get h l = Some (Oblock r pars prho fs) ->
    dvals h prho es -> forallb (iclosed (length prho)) pars = true -> dvals h fs ts ->
    dval h (Vblk l) (mkIApps (Ictor r) (map (dsubst es 0) pars ++ ts))
(** C1: the codomain field is a λ-closure ([ILInv.hwf]) *)
| dv_prod : forall l na vA vB tA na' A' B',
    ih_get h l = Some (Oprod na vA vB) ->
    dval h vA tA -> dval h vB (Ilam na' A' B') ->
    dval h (Vblk l) (Iprod na tA B')
| dv_accu : forall l a args ta ts,
    ih_get h l = Some (Oaccu a args) ->
    datom h a ta -> dvals h args ts ->
    dval h (Vblk l) (mkIApps ta ts)

with datom (h : ilheap) : ilatom -> il -> Prop :=
| da_id : forall g, datom h (Aid g) (Iatom g)
| da_ctor : forall r, datom h (Actor r) (Ictor r)
| da_clos : forall v t, dval h v t -> datom h (Aclos v) t
| da_let : forall na d A b rho es,
    dvals h rho es -> iclosed (length rho) (Ilet na d A b) = true ->
    datom h (Alet na d A b rho) (dsubst es 0 (Ilet na d A b))
| da_fix : forall r lf f args tr tf ts,
    dval h r tr -> ih_get h lf = Some (Opap f args true) ->
    dval h f tf -> dvals h args ts ->
    datom h (Afix r (Vblk lf)) (mkIApps (mkIApps tf ts) [tr])
| da_proj : forall p v t, dval h v t -> datom h (Aproj p v) (Iproj p t)
| da_switch : forall ci pars pr v brs rho tv es,
    dval h v tv -> dvals h rho es -> switch_closed (length rho) ci pars pr brs = true ->
    datom h (Aswitch ci pars pr v brs rho) (switch_term es ci pars pr tv brs)
| da_app : forall v t, dval h v t -> datom h (Aapp v) t

with dvals (h : ilheap) : list ilvalue -> list il -> Prop :=
| dvs_nil : dvals h nil nil
| dvs_cons : forall v vs t ts, dval h v t -> dvals h vs ts -> dvals h (v :: vs) (t :: ts).

Scheme dval_ind' := Induction for dval Sort Prop
  with datom_ind' := Induction for datom Sort Prop
  with dvals_ind' := Induction for dvals Sort Prop.
Combined Scheme dval_mutind from dval_ind', datom_ind', dvals_ind'.

Lemma dvals_length : forall h vs ts, dvals h vs ts -> length vs = length ts.
Proof. induction 1; cbn; auto. Qed.

Lemma dvals_app : forall h vs1 vs2 ts1 ts2, dvals h vs1 ts1 -> dvals h vs2 ts2 -> dvals h (vs1 ++ vs2) (ts1 ++ ts2).
Proof. induction 1; intros; cbn; auto. constructor; auto. Qed.

Lemma dvals_rev : forall h vs ts, dvals h vs ts -> dvals h (List.rev vs) (List.rev ts).
Proof. induction 1; cbn; [constructor|]. apply dvals_app; auto. repeat constructor; auto. Qed.

Lemma dvals_nth : forall h vs ts i v, dvals h vs ts -> inth i vs = Some v -> exists t, nth_error ts i = Some t /\ dval h v t.
Proof.
  intros h vs ts i v H; revert i; induction H; intros i Hi; destruct i; cbn in *; try discriminate.
  - injection Hi as <-. eauto.
  - auto.
Qed.

(** ** 2. Heap growth: allocation, and [UPDATE] rewriting a thunk's value
    field (which the decoding does not read) *)

Definition obj_le (o o' : ilobj) : Prop :=
  o = o' \/ exists tg ov ov' p rho, o = Othunk tg ov p rho /\ o' = Othunk tg ov' p rho.

Definition heap_le (h h' : ilheap) : Prop :=
  forall l o, ih_get h l = Some o -> exists o', ih_get h' l = Some o' /\ obj_le o o'.

(** ** 3. The code: argument runs *)

Fixpoint argtail (pend : list il) (fin : icont) : icont :=
  match pend with
  | nil => fin
  | a :: l => OPpusharg :: OPeval a :: argtail l fin
  end.

(** The operands of a finisher, accumulator first: the pending arguments
    (as terms of the site), the hole, the values already pushed. *)
Definition operands (es : list il) (pend : list il) (t : il) (ts : list il) : list il :=
  List.rev (map (dsubst es 0) pend) ++ t :: ts.

Definition app_of (L : list il) : il :=
  match L with nil => Ictor gidx_first | f :: args => mkIApps f args end.

(** ** 4. Continuations *)

Inductive dk (h : ilheap) : icont -> ilvalue -> list ilvalue -> list islot -> nat -> il -> il -> Prop :=
| dk_stop : forall k fn rho t, dk h (OPstop :: k) fn rho nil 0 t t
| dk_return : forall k fn rho stk ea t T, dret h stk ea t T -> dk h (OPreturn :: k) fn rho stk ea t T
| dk_jump : forall k fn rho stk ea t T, dret h stk ea t T -> dk h (OPjump :: k) fn rho stk ea t T
| dk_unbind : forall n k fn rho rho' stk ea t T,
    idrop n rho = Some rho' -> dk h k fn rho' stk ea t T -> dk h (OPunbind n :: k) fn rho stk ea t T
(** [expand (Ilet na d A b) k = OPeval d :: OPletbind na A :: OPeval b :: OPunbind 1 :: k] *)
| dk_let : forall na A b k fn rho es stk ea t T,
    f_zeta F = true ->
    dvals h rho es -> iclosed (length rho) A = true -> iclosed (S (length rho)) b = true ->
    dk h k fn rho stk ea (Ilet na t (dsubst es 0 A) (dsubst es 1 b)) T ->
    dk h (OPletbind na A :: OPeval b :: OPunbind 1 :: k) fn rho stk ea t T
| dk_pushret : forall k' rest fn rho stk ea t T,
    dk h rest fn rho (Sframe k' fn rho ea :: stk) 0 t T -> dk h (OPpushretaddr k' :: rest) fn rho stk ea t T
| dk_switch : forall ci pars pr brs bk k fn rho es stk ea t T,
    dvals h rho es -> switch_closed (length rho) ci pars pr brs = true ->
    dk h bk fn rho stk ea (switch_term es ci pars pr t brs) T ->
    dk h (OPswitch ci pars pr brs bk :: k) fn rho stk ea t T
| dk_mkswitch : forall ci pars pr brs bk fn rho es stk ea t T,
    dvals h rho es -> switch_closed (length rho) ci pars pr brs = true ->
    dk h bk fn rho stk ea (switch_term es ci pars pr t brs) T ->
    dk h (OPmakeswitch ci pars pr brs :: bk) fn rho stk ea t T
| dk_proj : forall p k fn rho stk ea t T,
    dk h k fn rho stk ea (Iproj p t) T -> dk h (OPproj p :: k) fn rho stk ea t T
| dk_force : forall k fn rho stk ea t T, dk h k fn rho stk ea t T -> dk h (OPforce :: k) fn rho stk ea t T
(** the update frame: the identity, plus the soundness obligation (the
    thunk's term reduces to the hole) *)
| dk_update : forall k l tg ov p e0 rho stk t T Tl,
    ih_get h l = Some (Othunk tg ov p e0) -> dval h (Vblk l) Tl -> R Tl t ->
    dret h stk 0 t T -> dk h (OPupdate :: k) (Vblk l) rho stk 0 t T
(** C1: the codomain closure is on the stack, the domain in the hole;
    R4 (C27): the closure object is named ([ILInv.ohwf]'s [Oprod] clause) *)
| dk_prod : forall na k fn rho vB lB t0 rho0 na' A' B' stk ea t T,
    vB = Vblk lB -> ih_get h lB = Some (Oclos t0 rho0) ->
    dval h vB (Ilam na' A' B') -> dk h k fn rho stk ea (Iprod na t B') T ->
    dk h (OPmakeprod na :: k) fn rho (Sarg vB :: stk) ea t T
(** the finishers of an argument run *)
| dk_mkblock : forall pend r pars n k fn rho es vs ts stk0 ea t T,
    dvals h rho es -> Forall (fun p => iclosed (length rho) p = true) pend ->
    forallb (iclosed (length rho)) pars = true ->
    dvals h vs ts -> length pend + S (length vs) = n ->
    dk h k fn rho stk0 ea (mkIApps (Ictor r) (map (dsubst es 0) pars ++ operands es pend t ts)) T ->
    dk h (argtail pend (OPmakeblock r pars n :: k)) fn rho (map Sarg vs ++ stk0) ea t T
| dk_applyn : forall pend n k fn rho es vs ts stk0 ea t T,
    dvals h rho es -> Forall (fun p => iclosed (length rho) p = true) pend ->
    dvals h vs ts -> length pend + length vs = n -> n <> 0 ->
    dk h k fn rho stk0 ea (app_of (operands es pend t ts)) T ->
    dk h (argtail pend (OPapplyn n :: k)) fn rho (map Sarg vs ++ stk0) ea t T
| dk_apply : forall pend n k fn rho es vs ts stk0 t T,
    dvals h rho es -> Forall (fun p => iclosed (length rho) p = true) pend ->
    dvals h vs ts -> length pend + length vs = n -> n <> 0 ->
    dret h stk0 0 (app_of (operands es pend t ts)) T ->
    dk h (argtail pend (OPapply n :: k)) fn rho (map Sarg vs ++ stk0) 0 t T
| dk_appterm : forall pend n k fn rho es vs ts stk0 ea t T,
    dvals h rho es -> Forall (fun p => iclosed (length rho) p = true) pend ->
    dvals h vs ts -> length pend + length vs = n -> n <> 0 ->
    dret h stk0 ea (app_of (operands es pend t ts)) T ->
    dk h (argtail pend (OPappterm n :: k)) fn rho (map Sarg vs ++ stk0) ea t T
(** [GRABREC] as a resume address (its recursive argument was forced): the
    whole term is the fixpoint applied to the stack; the hole does not
    occur *)
| dk_regrab : forall r tb k' fn rho vs ts stk' ea tf t T,
    prologue h fn = Some (OPgrabrec r tb :: k', rho) ->
    length vs = S ea -> dvals h vs ts -> dval h fn tf ->
    dret h stk' 0 (mkIApps tf ts) T ->
    dk h (OPgrabrec r tb :: k') fn rho (map Sarg vs ++ stk') ea t T

with dret (h : ilheap) : list islot -> nat -> il -> il -> Prop :=
| dret_frame : forall vs ts code f e n tl ea t T,
    length vs = ea -> dvals h vs ts -> dk h code f e tl n (mkIApps t ts) T ->
    dret h (map Sarg vs ++ Sframe code f e n :: tl) ea t T.

Scheme dk_ind' := Induction for dk Sort Prop
  with dret_ind' := Induction for dret Sort Prop.
Combined Scheme dk_mutind from dk_ind', dret_ind'.

(** ** 5. States *)

(** A partial application built at [OPgrab _ true] has a constructor
    application in the recursive position if it has one at all (E5a). *)
Definition skip_ok (h : ilheap) (f : ilvalue) (args : list ilvalue) : Prop :=
  exists l i mfix rho d, f = Vfixc l i /\ ih_get h l = Some (Ofix mfix rho) /\
    nth_error mfix i = Some d /\
    (forall v, inth (fd_rarg d) args = Some v -> is_ctor h v = true).

Inductive dstate (c : ilconfig) : istate -> il -> Prop :=
| ds_eval : forall u k a fn rho stk ea h es T,
    dvals h rho es -> iclosed (length rho) u = true ->
    dk h k fn rho stk ea (dsubst es 0 u) T ->
    dstate c (mkistate (OPeval u :: k) a fn rho stk ea h) T
| ds_access : forall i k a fn rho stk ea h v tv T,
    inth i rho = Some v -> dval h v tv -> dk h k fn rho stk ea tv T ->
    dstate c (mkistate (OPaccess i :: k) a fn rho stk ea h) T
| ds_global : forall g k a fn rho stk ea h T,
    dk h k fn rho stk ea (Iatom g) T ->
    dstate c (mkistate (OPgetglobal g :: k) a fn rho stk ea h) T
| ds_closure : forall t k a fn rho stk ea h es T,
    is_lam t = true -> dvals h rho es -> iclosed (length rho) t = true ->
    dk h k fn rho stk ea (dsubst es 0 t) T ->
    dstate c (mkistate (OPclosure t :: k) a fn rho stk ea h) T
| ds_closurerec : forall mfix i k a fn rho stk ea h es T,
    i < length mfix -> dvals h rho es -> iclosed (length rho) (Ifix mfix i) = true ->
    dk h k fn rho stk ea (dsubst es 0 (Ifix mfix i)) T ->
    dstate c (mkistate (OPclosurerec mfix i :: k) a fn rho stk ea h) T
| ds_ctor : forall r k a fn rho stk ea h T,
    dk h k fn rho stk ea (Ictor r) T ->
    dstate c (mkistate (OPctor r :: k) a fn rho stk ea h) T
| ds_mkblock0 : forall r pars k a fn rho stk ea h es T,
    dvals h rho es -> forallb (iclosed (length rho)) pars = true ->
    dk h k fn rho stk ea (mkIApps (Ictor r) (map (dsubst es 0) pars)) T ->
    dstate c (mkistate (OPmakeblock r pars 0 :: k) a fn rho stk ea h) T
| ds_lazy : forall p k a fn rho stk ea h es T,
    dvals h rho es -> iclosed (length rho) p = true ->
    dk h k fn rho stk ea (dsubst es 0 p) T ->
    dstate c (mkistate (OPlazy p :: k) a fn rho stk ea h) T
| ds_pushret : forall k' rest a fn rho stk ea h T,
    dstate c (mkistate rest a fn rho (Sframe k' fn rho ea :: stk) 0 h) T ->
    dstate c (mkistate (OPpushretaddr k' :: rest) a fn rho stk ea h) T
| ds_value : forall k a fn rho stk ea h ta T,
    dval h a ta -> dk h k fn rho stk ea ta T ->
    dstate c (mkistate k a fn rho stk ea h) T
(** C1, the product's first two steps (trigger M1-1: the codomain closure
    is named while it is in the accumulator, so [dk_prod]'s [Oclos] (C27)
    is re-established at [OPpusharg]; the old [dk_prod_cod] continuation
    clause could not say it, a continuation does not see the accumulator):
    the codomain closure about to be allocated, then in the accumulator *)
| ds_prod : forall t na A k a fn rho stk ea h es na' A0 B' T,
    is_lam t = true -> dvals h rho es -> iclosed (length rho) t = true -> iclosed (length rho) A = true ->
    dsubst es 0 t = Ilam na' A0 B' ->
    dk h k fn rho stk ea (Iprod na (dsubst es 0 A) B') T ->
    dstate c (mkistate (OPclosure t :: OPpusharg :: OPeval A :: OPmakeprod na :: k) a fn rho stk ea h) T
| ds_prod_push : forall na A k a l t0 rho0 fn rho stk ea h es na' A0 B' T,
    a = Vblk l -> ih_get h l = Some (Oclos t0 rho0) -> dval h a (Ilam na' A0 B') ->
    dvals h rho es -> iclosed (length rho) A = true ->
    dk h k fn rho stk ea (Iprod na (dsubst es 0 A) B') T ->
    dstate c (mkistate (OPpusharg :: OPeval A :: OPmakeprod na :: k) a fn rho stk ea h) T
(** the branch prologue, after the ι step: [iiota]'s contractum *)
| ds_fields : forall ci pars ctx b n bk a r args fn rho es stk ea h T,
    dval h a (mkIApps (Ictor r) args) -> is_ctor h a = true ->
    length args = ci_npar_i ci + iassum ctx -> n = length ctx ->
    dvals h rho es -> forallb (iclosed (length rho)) pars = true ->
    iclosed (length rho) (Icase ci pars (Ictor gidx_first) (Ictor gidx_first) [(ctx, b)]) = true ->
    dk h bk fn rho stk ea
       (iiota (ci_npar_i ci) (map (dsubst es 0) pars) args (dctx ctx, dsubst es (length ctx) b)) T ->
    dstate c (mkistate (OPbindfields ci pars ctx :: OPeval b :: OPunbind n :: bk) a fn rho stk ea h) T
(** enough arguments: the λ-nest the [GRAB] carries, in the environment —
    for a fixpoint component, after [GRABREC]'s fix step *)
| ds_grab : forall t skip a fn rho es vs ts stk' ea h T,
    nest_arity t <= S ea ->
    (f_beta F = true \/ nest_arity t = 0 \/ exists l, fn = Vblk l /\ ih_get h l = Some (Oclos t rho)) ->
    dvals h rho es -> iclosed (length rho) t = true ->
    length vs = S ea -> dvals h vs ts ->
    dret h stk' 0 (mkIApps (dsubst es 0 t) ts) T ->
    dstate c (mkistate (OPgrab t skip :: OPeval (nest_body t) :: OPreturn :: nil)
                       a fn rho (map Sarg vs ++ stk') ea h) T
(** too few: the function is what [fn] decodes to, and no step is taken *)
| ds_grab_partial : forall t skip a fn tf rho vs ts stk' ea h T,
    S ea < nest_arity t -> dval h fn tf ->
    (skip = true -> skip_ok h fn vs /\ skip_full h fn vs /\ f_fix F = true /\ f_beta F = true) ->
    length vs = S ea -> dvals h vs ts ->
    dret h stk' 0 (mkIApps tf ts) T ->
    dstate c (mkistate (OPgrab t skip :: OPeval (nest_body t) :: OPreturn :: nil)
                       a fn rho (map Sarg vs ++ stk') ea h) T
(** a fixpoint component, a partial application or an accumulator (a
    block or a product: [OPaccumulate]), entered *)
| ds_enter : forall code rho a fn tf vs ts stk' ea h T,
    prologue h fn = Some (code, rho) ->
    (forall t skip k', code <> OPgrab t skip :: k') ->
    (forall u k', code <> OPeval u :: k') ->
    length vs = S ea -> dvals h vs ts -> dval h fn tf ->
    dret h stk' 0 (mkIApps tf ts) T ->
    dstate c (mkistate code a fn rho (map Sarg vs ++ stk') ea h) T.

(** ** 5b. Helper lemmas (M1 proofs) *)

Lemma dvals_app_inv : forall h vs1 vs2 ts, dvals h (vs1 ++ vs2) ts ->
  exists ts1 ts2, ts = ts1 ++ ts2 /\ dvals h vs1 ts1 /\ dvals h vs2 ts2.
Proof.
  intros h vs1; induction vs1 as [|v vs1 IH]; intros vs2 ts H; cbn in H.
  - exists nil, ts; repeat split; auto; constructor.
  - inversion H as [|v0 vs0 t0 ts0 Hv Hvs]; subst.
    destruct (IH _ _ Hvs) as (a & b & -> & Ha & Hb).
    exists (t0 :: a), b; repeat split; auto; constructor; auto.
Qed.

Lemma dvals_split : forall h n vs ts, dvals h vs ts ->
  dvals h (firstn n vs) (firstn n ts) /\ dvals h (skipn n vs) (skipn n ts).
Proof.
  intros h n vs ts H. revert n.
  induction H as [|v vs t ts Hv Hvs IH]; intros [|n]; cbn.
  - split; constructor.
  - split; constructor.
  - split; [constructor|constructor; assumption].
  - destruct (IH n); split; [constructor|]; assumption.
Qed.

Lemma dvals_nth_error : forall h vs ts i v, dvals h vs ts -> nth_error vs i = Some v ->
  exists t, nth_error ts i = Some t /\ dval h v t.
Proof.
  intros h vs ts i v H; revert i; induction H; intros i Hi; destruct i; cbn in *; try discriminate.
  - injection Hi as <-. eauto.
  - auto.
Qed.

Lemma dsubst_closed : forall es k t, forallb (iclosed 0) es = true ->
  iclosed (length es + k) t = true -> iclosed k (dsubst es k t) = true.
Proof. intros es k t Hes Ht. unfold dsubst. apply isubst_iclosed; [exact Hes|]. rewrite iclosed_strip. exact Ht. Qed.

Lemma dsubst_case : forall es ci pars pr c brs,
  dsubst es 0 (Icase ci pars pr c brs) = switch_term es ci pars pr (dsubst es 0 c) brs.
Proof.
  intros. unfold dsubst, switch_term, dbrs, dctx. cbn [strip isubst]. rewrite !map_map, Nat.add_0_r.
  f_equal. apply map_ext. intros [ctx b]. cbn. rewrite length_map, Nat.add_0_r. reflexivity.
Qed.

Lemma iclosed_case_scr : forall k ci P Q C B,
  iclosed k (Icase ci P Q C B) = iclosed k (Icase ci P Q (Ictor gidx_first) B) && iclosed k C.
Proof.
  intros. cbn [iclosed].
  destruct (forallb (iclosed k) P), (iclosed _ Q), (iclosed k C); cbn; rewrite ?Bool.andb_false_r, ?Bool.andb_true_r; reflexivity.
Qed.

Lemma switch_term_closed : forall es ci pars pr brs tv, forallb (iclosed 0) es = true ->
  switch_closed (length es) ci pars pr brs = true -> iclosed 0 tv = true ->
  iclosed 0 (switch_term es ci pars pr tv brs) = true.
Proof.
  intros es ci pars pr brs tv Hes Hc Htv. unfold switch_closed in Hc.
  pose proof (dsubst_closed es 0 _ Hes ltac:(rewrite Nat.add_0_r; exact Hc)) as H.
  rewrite dsubst_case in H. unfold switch_term in H |- *.
  rewrite iclosed_case_scr in H |- *. apply andb_prop in H as [H _]. rewrite H, Htv. reflexivity.
Qed.

Lemma dsubst_mkIApps : forall es k f args,
  dsubst es k (mkIApps f args) = mkIApps (dsubst es k f) (map (dsubst es k) args).
Proof. intros. unfold dsubst. rewrite strip_mkIApps, isubst_mkIApps, map_map. reflexivity. Qed.

(** *** Heap growth *)

Lemma heap_le_refl : forall h, heap_le h h.
Proof. intros h l o H; exists o; split; [assumption|left; reflexivity]. Qed.

Lemma heap_le_trans : forall h1 h2 h3, heap_le h1 h2 -> heap_le h2 h3 -> heap_le h1 h3.
Proof.
  intros h1 h2 h3 H12 H23 l o H. destruct (H12 l o H) as (o2 & E2 & L2).
  destruct (H23 l o2 E2) as (o3 & E3 & L3). exists o3; split; [assumption|].
  destruct L2 as [<-|(tg & ov & ov' & p & rho & -> & ->)]; [assumption|].
  destruct L3 as [<-|(tg' & a & b & p' & rho' & E & ->)].
  - right; do 5 eexists; split; reflexivity.
  - injection E; intros; subst. right; do 5 eexists; split; reflexivity.
Qed.

Lemma heap_le_nonthunk : forall h h' l o, heap_le h h' -> ih_get h l = Some o ->
  (forall tg ov p rho, o <> Othunk tg ov p rho) -> ih_get h' l = Some o.
Proof.
  intros h h' l o Hle Hg Hn. destruct (Hle l o Hg) as (o' & E & [<-|L]); [assumption|].
  destruct L as (tg & ov & _ & p & rho & -> & _). exfalso; eapply Hn; reflexivity.
Qed.

Lemma heap_le_thunk : forall h h' l tg ov p rho, heap_le h h' -> ih_get h l = Some (Othunk tg ov p rho) ->
  exists ov', ih_get h' l = Some (Othunk tg ov' p rho).
Proof.
  intros h h' l tg ov p rho Hle Hg. destruct (Hle l _ Hg) as (o' & E & [<-|L]); [eauto|].
  destruct L as (tg' & a & b & p' & rho' & E1 & ->). injection E1; intros; subst. eauto.
Qed.

Lemma skip_full_mono : forall h h' f args, heap_le h h' -> skip_full h f args -> skip_full h' f args.
Proof.
  intros h h' f args Hle (l & i & mfix & rho & d & -> & Hg & Hi & Hr & Ha).
  exists l, i, mfix, rho, d. repeat split; auto. eapply heap_le_nonthunk; eauto; congruence.
Qed.

(** ** 6. Statements (M1 proof obligations; R5)

    Every decoding is closed; the decoding is a function of the heap;
    heap growth preserves it; reducing the hole reduces the whole (the
    context lemma, with the update frame's obligation carried along). *)

Theorem dval_closed : forall h,
  (forall v t, dval h v t -> iclosed 0 t = true) /\
  (forall a t, datom h a t -> iclosed 0 t = true) /\
  (forall vs ts, dvals h vs ts -> forallb (iclosed 0) ts = true).
Proof.
  intros h.
  apply (dval_mutind h (fun v t _ => iclosed 0 t = true) (fun a t _ => iclosed 0 t = true)
                       (fun vs ts _ => forallb (iclosed 0) ts = true)); intros;
    repeat match goal with H : dvals _ ?rho ?es |- _ =>
      lazymatch goal with E : length rho = length es |- _ => fail | _ => pose proof (dvals_length _ _ _ H) end end;
    cbn [iclosed forallb]; rewrite ?iclosed_mkIApps, ?forallb_app, ?forallb_map;
    repeat match goal with H : ?x = true |- context [?x] => rewrite H end; cbn [andb iclosed]; rewrite ?Bool.andb_true_r; try reflexivity.
  all: try solve [apply dsubst_closed; [assumption|]; rewrite Nat.add_0_r; congruence].
  all: try solve [cbn [forallb]; repeat match goal with H : ?x = true |- context [?x] => rewrite H end;
                  rewrite ?Bool.andb_true_r; reflexivity].
  all: try solve [apply switch_term_closed; auto; match goal with E : length _ = length _ |- _ => rewrite <- E end;
                  assumption].
  all: try solve [match goal with H : iclosed 0 (Ilam _ _ _) = true |- _ =>
                    cbn in H; apply andb_prop in H as [_ H]; rewrite H; reflexivity end].
  all: apply forallb_forall; intros p Hp; apply dsubst_closed; [assumption|];
    rewrite forallb_forall in *; rewrite Nat.add_0_r;
    match goal with E : length _ = length _ |- _ => rewrite <- E end; auto.
Qed.

Lemma dval_closed1 : forall h v t, dval h v t -> iclosed 0 t = true.
Proof. intros h. exact (proj1 (dval_closed h)). Qed.

Lemma dvals_closed : forall h vs ts, dvals h vs ts -> forallb (iclosed 0) ts = true.
Proof. intros h. exact (proj2 (proj2 (dval_closed h))). Qed.

Theorem dval_det : forall h,
  (forall v t, dval h v t -> forall t', dval h v t' -> t = t') /\
  (forall a t, datom h a t -> forall t', datom h a t' -> t = t') /\
  (forall vs ts, dvals h vs ts -> forall ts', dvals h vs ts' -> ts = ts').
Proof.
  intro h.
  apply (dval_mutind h
    (fun v t _ => forall t', dval h v t' -> t = t')
    (fun a t _ => forall t', datom h a t' -> t = t')
    (fun vs ts _ => forall ts', dvals h vs ts' -> ts = ts'));
    intros; match goal with H : _ h _ _ |- _ => inversion H; subst end;
    repeat match goal with
           | H1 : ih_get h ?l = Some _, H2 : ih_get h ?l = Some _ |- _ =>
               rewrite H1 in H2; injection H2; intros; subst; clear H2
           end;
    try congruence;
    repeat match goal with
           | IH : forall t', dvals h ?vs t' -> ?ts = t', H : dvals h ?vs ?ts' |- _ =>
               apply IH in H; subst
           | IH : forall t', dval h ?v t' -> ?t = t', H : dval h ?v ?t' |- _ =>
               apply IH in H; try (injection H; intros); subst
           | IH : forall t', datom h ?a t' -> ?t = t', H : datom h ?a ?t' |- _ =>
               apply IH in H; subst
           end; reflexivity.
Qed.

Lemma dval_fun : forall h v t t', dval h v t -> dval h v t' -> t = t'.
Proof. intros h v t t' H H'. exact (proj1 (dval_det h) v t H t' H'). Qed.

Lemma dvals_fun : forall h vs ts ts', dvals h vs ts -> dvals h vs ts' -> ts = ts'.
Proof. intros h vs ts ts' H H'. exact (proj2 (proj2 (dval_det h)) vs ts H ts' H'). Qed.

Theorem dval_mono : forall h h', heap_le h h' ->
  (forall v t, dval h v t -> dval h' v t) /\
  (forall a t, datom h a t -> datom h' a t) /\
  (forall vs ts, dvals h vs ts -> dvals h' vs ts).
Proof.
  intros h h' Hle.
  apply (dval_mutind h (fun v t _ => dval h' v t) (fun a t _ => datom h' a t)
                       (fun vs ts _ => dvals h' vs ts));
    intros; try (econstructor; eauto; fail);
    try (econstructor; [eapply heap_le_nonthunk; [eassumption|eassumption|congruence]|..]; eauto; fail);
    try (eapply dv_pap; [eapply heap_le_nonthunk; [eassumption|eassumption|congruence]|..];
         eauto; intro; eapply skip_full_mono; eauto; fail);
    try (eapply da_fix; [|eapply heap_le_nonthunk; [eassumption|eassumption|congruence]|..]; eauto; fail).
  - destruct (heap_le_thunk _ _ _ _ _ _ _ Hle e) as (ov' & E). eapply dv_thunk; eauto.
  - destruct (heap_le_thunk _ _ _ _ _ _ _ Hle e) as (ov' & E). eapply dv_gthunk; eauto.
Qed.

Lemma dval_mono1 : forall h h' v t, heap_le h h' -> dval h v t -> dval h' v t.
Proof. intros h h' v t Hle. exact (proj1 (dval_mono h h' Hle) v t). Qed.

Lemma dvals_mono : forall h h' vs ts, heap_le h h' -> dvals h vs ts -> dvals h' vs ts.
Proof. intros h h' vs ts Hle. exact (proj2 (proj2 (dval_mono h h' Hle)) vs ts). Qed.

(** The hole of a finisher: an argument of an application spine. *)
Lemma app_of_red : forall pre ts t t', R t t' -> R (app_of (pre ++ t :: ts)) (app_of (pre ++ t' :: ts)).
Proof.
  intros pre ts t t' H. destruct pre as [|f pre]; cbn.
  - apply ired_mkIApps_head. exact H.
  - apply ired_mkIApps_arg. exact H.
Qed.

Theorem dk_red : forall h,
  (forall k fn rho stk ea t T, dk h k fn rho stk ea t T ->
     forall t', R t t' -> exists T', dk h k fn rho stk ea t' T' /\ R T T') /\
  (forall stk ea t T, dret h stk ea t T ->
     forall t', R t t' -> exists T', dret h stk ea t' T' /\ R T T').
Proof.
  intro h. apply dk_mutind.
  - (* stop *) intros k fn rho t t' Ht. exists t'; split; [constructor|exact Ht].
  - (* return *) intros k fn rho stk ea t T _ IH t' Ht.
    destruct (IH t' Ht) as (T' & H1 & H2). exists T'; split; [constructor|]; auto.
  - (* jump *) intros k fn rho stk ea t T _ IH t' Ht.
    destruct (IH t' Ht) as (T' & H1 & H2). exists T'; split; [constructor|]; auto.
  - (* unbind *) intros n k fn rho rho' stk ea t T E _ IH t' Ht.
    destruct (IH t' Ht) as (T' & H1 & H2). exists T'; split; [econstructor; eauto|]; auto.
  - (* let *) intros na A b k fn rho es stk ea t T Hz Hd HA Hb _ IH t' Ht.
    destruct (IH (Ilet na t' (dsubst es 0 A) (dsubst es 1 b))) as (T' & H1 & H2).
    { apply ired_let_d. exact Ht. }
    exists T'; split; [econstructor; eauto|]; auto.
  - (* pushret *) intros k' rest fn rho stk ea t T _ IH t' Ht.
    destruct (IH t' Ht) as (T' & H1 & H2). exists T'; split; [constructor|]; auto.
  - (* switch *) intros ci pars pr brs bk k fn rho es stk ea t T Hd Hc _ IH t' Ht.
    destruct (IH (switch_term es ci pars pr t' brs)) as (T' & H1 & H2).
    { apply ired_case_scr. exact Ht. }
    exists T'; split; [econstructor; eauto|]; auto.
  - (* mkswitch *) intros ci pars pr brs bk fn rho es stk ea t T Hd Hc _ IH t' Ht.
    destruct (IH (switch_term es ci pars pr t' brs)) as (T' & H1 & H2).
    { apply ired_case_scr. exact Ht. }
    exists T'; split; [econstructor; eauto|]; auto.
  - (* proj *) intros p k fn rho stk ea t T _ IH t' Ht.
    destruct (IH (Iproj p t')) as (T' & H1 & H2); [apply ired_proj; exact Ht|].
    exists T'; split; [constructor|]; auto.
  - (* force *) intros k fn rho stk ea t T _ IH t' Ht.
    destruct (IH t' Ht) as (T' & H1 & H2). exists T'; split; [constructor|]; auto.
  - (* update *) intros k l tg ov p e0 rho stk t T Tl Hg Hl Hr _ IH t' Ht.
    destruct (IH t' Ht) as (T' & H1 & H2). exists T'; split; [|auto].
    econstructor; eauto. eapply ired_trans; eauto.
  - (* prod *) intros na k fn rho vB lB t0 rho0 na' A' B' stk ea t T EB Hg HB _ IH t' Ht.
    destruct (IH (Iprod na t' B')) as (T' & H1 & H2); [apply ired_prod_l; exact Ht|].
    exists T'; split; [econstructor; eauto|]; auto.
  - (* mkblock *) intros pend r pars n k fn rho es vs ts stk0 ea t T Hd Hp Hpars Hv Hn _ IH t' Ht.
    destruct (IH (mkIApps (Ictor r) (map (dsubst es 0) pars ++ operands es pend t' ts))) as (T' & H1 & H2).
    { unfold operands. rewrite !app_assoc. apply ired_mkIApps_arg. exact Ht. }
    exists T'; split; [econstructor; eauto|]; auto.
  - (* applyn *) intros pend n k fn rho es vs ts stk0 ea t T Hd Hp Hv Hn Hn0 _ IH t' Ht.
    destruct (IH (app_of (operands es pend t' ts))) as (T' & H1 & H2); [apply app_of_red; exact Ht|].
    exists T'; split; [econstructor; eauto|]; auto.
  - (* apply *) intros pend n k fn rho es vs ts stk0 t T Hd Hp Hv Hn Hn0 _ IH t' Ht.
    destruct (IH (app_of (operands es pend t' ts))) as (T' & H1 & H2); [apply app_of_red; exact Ht|].
    exists T'; split; [econstructor; eauto|]; auto.
  - (* appterm *) intros pend n k fn rho es vs ts stk0 ea t T Hd Hp Hv Hn Hn0 _ IH t' Ht.
    destruct (IH (app_of (operands es pend t' ts))) as (T' & H1 & H2); [apply app_of_red; exact Ht|].
    exists T'; split; [econstructor; eauto|]; auto.
  - (* regrab: the hole does not occur *)
    intros r tb k' fn rho vs ts stk' ea tf t T Hp Hl Hv Hf Hr _ t' Ht.
    exists T; split; [econstructor; eauto|apply ired_refl].
  - (* frame *) intros vs ts code f e n tl ea t T Hl Hv _ IH t' Ht.
    destruct (IH (mkIApps t' ts)) as (T' & H1 & H2); [apply ired_mkIApps_head; exact Ht|].
    exists T'; split; [eapply dret_frame; eauto|auto].
Qed.

Lemma dk_red_star : forall h k fn rho stk ea t T t',
  dk h k fn rho stk ea t T -> R t t' -> exists T', dk h k fn rho stk ea t' T' /\ R T T'.
Proof. intros h k fn rho stk ea t T t' H Hr. exact (proj1 (dk_red h) _ _ _ _ _ _ _ H t' Hr). Qed.

Lemma dret_red_star : forall h stk ea t T t',
  dret h stk ea t T -> R t t' -> exists T', dret h stk ea t' T' /\ R T T'.
Proof. intros h stk ea t T t' H Hr. exact (proj2 (dk_red h) _ _ _ _ H t' Hr). Qed.

(** ** 7. Heap growth preserves the continuations and the prologues *)

Lemma prologue_mono : forall h h' fn x, heap_le h h' -> prologue h fn = Some x -> prologue h' fn = Some x.
Proof.
  intros h h' fn x Hle Hp. unfold prologue in *.
  destruct fn as [l|l i|]; [| |discriminate];
    (destruct (ih_get h l) as [o|] eqn:Eg; [|discriminate]);
    (destruct o; try discriminate);
    (rewrite (heap_le_nonthunk h h' l _ Hle Eg) by (intros; discriminate)); exact Hp.
Qed.

Lemma dk_mono : forall h h', heap_le h h' ->
  (forall k fn rho stk ea t T, dk h k fn rho stk ea t T -> dk h' k fn rho stk ea t T) /\
  (forall stk ea t T, dret h stk ea t T -> dret h' stk ea t T).
Proof.
  intros h h' Hle.
  pose proof (dval_mono1 h h') as Mv. pose proof (dvals_mono h h') as Mvs.
  apply dk_mutind; intros; try (econstructor; eauto; fail);
    try (eapply dk_regrab; eauto; eapply prologue_mono; eauto; fail).
  - destruct (heap_le_thunk _ _ _ _ _ _ _ Hle e) as (ov' & E). eapply dk_update; eauto.
  - eapply dk_prod; eauto. eapply heap_le_nonthunk; eauto. intros; discriminate.
Qed.

Lemma dk_mono1 : forall h h' k fn rho stk ea t T, heap_le h h' ->
  dk h k fn rho stk ea t T -> dk h' k fn rho stk ea t T.
Proof. intros h h' k fn rho stk ea t T Hle. exact (proj1 (dk_mono h h' Hle) k fn rho stk ea t T). Qed.

Lemma dret_mono : forall h h' stk ea t T, heap_le h h' -> dret h stk ea t T -> dret h' stk ea t T.
Proof. intros h h' stk ea t T Hle. exact (proj2 (dk_mono h h' Hle) stk ea t T). Qed.

Lemma skip_ok_mono : forall h h' f args, heap_le h h' -> skip_ok h f args -> skip_ok h' f args.
Proof.
  intros h h' f args Hle (l & i & mfix & rho & d & -> & Hg & Hi & Hc).
  exists l, i, mfix, rho, d. repeat split; auto.
  - eapply heap_le_nonthunk; eauto; congruence.
  - intros v Hv. specialize (Hc v Hv). unfold is_ctor, ctor_view, deref in *.
    destruct v as [lv|lv j|]; [| |discriminate];
      (destruct (ih_get h lv) as [o|] eqn:Eo; [|discriminate]);
      (destruct o as [| | | |r0 pars0 prho0 fs0| |a0 args0]; try discriminate);
      (rewrite (heap_le_nonthunk h h' lv _ Hle Eo) by (intros; discriminate)); exact Hc.
Qed.

End Decode.
