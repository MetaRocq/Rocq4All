(* Distributed under the terms of the MIT license. *)
(** * ValueCall.v — the call type of the fuel-free engines (WP-U7a, [LAZY_URP_NOFUEL.md] §1.2)

    One call type [ecall] and its result types [eresult] for BOTH engines
    (lazy: the [VG*] operations at δ off; eager: the [Value*] operations at
    δ on), the fuel-free program [pprog], and the fuel-0 table [ebot] for
    [PartialLazyFuel.f_fuel].  No bodies here: [ebody : forall c, lorec
    ecall eresult (eresult c)] is assembled by U7e from U7b (evaluator),
    U7c (ops, front end) and U7d (driver).

    ** Which recursion points are calls
    A constructor exists for every function that PEELS fuel in the fuelled
    engines (§0.1: K1–K3), with that function's arguments minus the fuel:
    - [Ckev F mr gr hd c]: the evaluator's eleven functions
      ([ILLazyMachine] [eval] ... [grabrec]); [F]/[mr]/[gr] are its section
      variables (the engines run it at [vF P] and, for [vp_Gon]/[unfold1],
      at [lp_F]), [hd] the data of its hook calls (ARCH-A, below); packet M:
      [Cev F mr c] is [Ckev F mr gr_none None c], the call the engines make
      until ARCH-B gives the front's readings;
    - (E1: no call for the front end's search: the sweep
      [LazyFront.sweep] is a structural walk, computed inside [Cload]);
    - [Cload]: the entry of the load run ([vload]; [delta] selects the
      instance: [false] lazy [VGInstance.vload false], [true] eager
      [ValueInstance.vload]);
    - [Cul] ([VGUnfold1.vul]), and the
      fuelled op entry points [Cwhnf] ([vwhnfc]), [Cunfold1], [Capply]
      ([vapply]), [Cplug] ([vplug]); an op body dispatches on
      [pp_delta P] (lazy [VG*] / eager [Value*]);
    - [Cdr U oracle m P c]: the driver's thirteen functions
      ([ValueDriverBlock.vreduce] ... [vargs]; WP-Q Q3 adds [vquot], Q7 [vqnode]) in the section context
      [universes]/[oracle]/[P] ([declarations] is unused by the block).
    Functions that do NOT peel fuel are tree fragments, not calls (a
    structural [Fixpoint] or a [Definition] returning a [lorec] tree, used
    with [orec_bind]): [whnf] (= [force_val] of an [Eeval] call), [tlink]
    (a fold whose slots are [o_lazy LTop] calls), [ValueUnfold.unf],
    [inject]/[dinject]/[view]/[vsusp] (their suspensions at the
    program fuel are [o_lazy LTop] calls of [Eeval]),
    [ValueDeclCache.dc_build], [vbranches]/[vcase_step]/[vcase_frame] (with
    their function arguments as tree-valued functions).  The bodies may
    still make any of these a call; then the fragment's fuel shifts by one
    (list such shifts in the packet's header, §1.3).

    ** Fuel-free data
    - [pprog]: [VGInstance.vprog] without [vp_fuel] and the erased
      equations ([vp_Gon_eq], [vp_G_eq], [vp_dc_eq]); the eager program
      ([ValueInstance.vprog]) is a [pprog] with [pp_delta = true] and
      [pp_Gon := pp_G] ([strip_lazy], [strip_eager]).
    - [Dframes] has no fuel argument: [ValueDriverBlock.vframes]' [m] is a
      fuel (the plug's, [L.plug m]).  WP-U7d: instead it carries [pl], the
      plugs of the prefixes of the walked value's raw frames as DEFERRED
      calls ([o_lazy LDepth (Cplug ...)]) created by the caller
      ([vneutral]) at the depth [m] the fuelled block plugs at, so that the
      fuel interpretation equals [vframes] literally
      ([ValueDriverTreeEq.plugs_ok], [Rsim]'s [s_frames]).
    - [vtelescope]'s injector is first-order ([injector]): [IjOf tel] is
      [inj_of tel], [IjDecl r] is [L.dinject P r] (the only two shapes the
      block passes).

    [ebot c]: the fuelled function's answer at fuel [0] (the clauses
    [ILLazyMachine] reads no fuel for: [apply _ v nil = v], [evargs _ nil
    = Some nil], [evfields _ _ 0 = Some acc], [botthunk(s)],
    [bind_ctx_bot]; [Tbot]/[None] elsewhere).  The
    packet that writes a constructor's body owns its [ebot] clause.

    ** WP-U7c changes (the op packet; bodies in [VGTree])
    - NEW constructor [Cdc decls P0 F mr G q] ([dcq]: an entry or one
      field of [ValueDeclCache.dc_build]'s cache on the table [G]): the
      cache stores one suspension per entry and per field whose
      computation makes evaluator suspensions ([susp]), so each is a
      deferred call; [eresult]: [dcqresult q]; [ebot]: [dcqbot q].
    - [ebot] clauses of the op calls, so that the op equalities are
      literal at every depth: [Cwhnf] = [pwhnf0] ([vwhnfc 0] = force;
      C0 deleted [Cloop]/[ploop1]/[psettled] with the cofixpoint loop), [Capply] = [pdef] of the evaluator's fuel-0 [apply],
      [Cplug] = [pplug evbot] ([vplug 0]), [Cunfold1] = [Some None] at δ
      on ([vunfold1c]), [None] at δ off. *)
From Stdlib Require Import List PArith.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require TemplateConversion.
From IL2 Require Thunk GIdx IL ILRed ILMachine ILLazyMachine ILDecode.
From MetaRocq.Lazy Require LazyFront LazyReadback ValueDeclCache ValueSpec VGInstance ValueInstance.
From MetaRocq.Lazy Require ValueOrigin ValueWhnf VGSteps.
Import ListNotations.

Set Default Goal Selector "!".

Abbreviation tvalue := ILLazyMachine.tvalue.
Abbreviation gtab := ILLazyMachine.gtab.

(** ** The program *)

Record pprog : Type := mkpprog {
  pp_P     : LazyFront.lazy_prog;
  pp_decls : Ast.Env.global_declarations;
  pp_ctx   : Ast.Env.context;           (** the loaded context *)
  pp_goal  : Ast.term;
  pp_delta : bool;                      (** the instance: [false] lazy ([VG*]), [true] eager ([Value*]) *)
  pp_Gon   : gtab;                      (** the δ-on link table (lazy [unfold1]); eager: [pp_G] *)
  pp_G     : gtab;                      (** the link table at the machine flags *)
  pp_dc    : ValueDeclCache.dcache      (** the declaration cache *)
}.

Definition strip_lazy (P : VGInstance.vprog) : pprog :=
  {| pp_P := VGInstance.vp_P P; pp_decls := VGInstance.vp_decls P; pp_ctx := VGInstance.vp_ctx P;
     pp_goal := VGInstance.vp_goal P; pp_delta := VGInstance.vp_delta P;
     pp_Gon := VGInstance.vp_Gon P; pp_G := VGInstance.vp_G P; pp_dc := VGInstance.vp_dc P |}.

Definition strip_eager (P : ValueInstance.vprog) : pprog :=
  {| pp_P := ValueInstance.vp_P P; pp_decls := ValueInstance.vp_decls P; pp_ctx := ValueInstance.vp_ctx P;
     pp_goal := ValueInstance.vp_goal P; pp_delta := true;
     pp_Gon := ValueInstance.vp_G P; pp_G := ValueInstance.vp_G P; pp_dc := ValueInstance.vp_dc P |}.

(** ** The evaluator's calls

    Packet F: defined in [ILLazyMachine] (§3b, the machine's own call
    universe), re-exported here under their former names. *)

Abbreviation evcall := ILLazyMachine.evcall.
Abbreviation Eeval := ILLazyMachine.Eeval.
Abbreviation Eevargs := ILLazyMachine.Eevargs.
Abbreviation Eevfields := ILLazyMachine.Eevfields.
Abbreviation Emkthunk := ILLazyMachine.Emkthunk.
Abbreviation Emkthunks := ILLazyMachine.Emkthunks.
Abbreviation Ebind_ctx := ILLazyMachine.Ebind_ctx.
Abbreviation Eapply := ILLazyMachine.Eapply.
Abbreviation Egrab := ILLazyMachine.Egrab.
Abbreviation Ebind_nest := ILLazyMachine.Ebind_nest.
Abbreviation Eenter_fix := ILLazyMachine.Eenter_fix.
Abbreviation Egrabrec := ILLazyMachine.Egrabrec.
Abbreviation Egeval := ILLazyMachine.Egeval.
Abbreviation evresult := ILLazyMachine.evresult.

(** ** The driver's calls ([ValueDriverBlock.vreduce] ... [vargs], fuel removed) *)

Abbreviation vview := (ValueSpec.vhead tvalue * list (ValueSpec.vframe tvalue))%type.

(** [vtelescope]'s injector, first-order. *)
Inductive injector : Type :=
| IjOf   (tel : Ast.Env.context)            (** [inj_of tel] *)
| IjDecl (r : ValueSpec.dref tvalue).       (** [L.dinject P r] *)

Inductive drcall : Type :=
| Dreduce    (Γv : list tvalue) (delta : bool) (v : tvalue)
| Dquot      (Γv : list tvalue) (w : tvalue) (hK : vview)         (** WP-Q Q3: [ValueDriverBlock.vquot]; ARCH-S: [hK] *)
| Dsingleton (Γv : list tvalue) (delta : bool) (w : tvalue) (hK : vview) (** D7 (§2.14 U4): [delta]; ARCH-S: [hK] *)
| Dqnode     (Γv : list tvalue) (a : tvalue)                       (** WP-Q Q7: [ValueDriverBlock.vqnode] *)
| Dcompare   (Γv : list tvalue) (A : tvalue) (s : sort) (v1 v2 : tvalue)
| Dtypes     (Γv : list tvalue) (A B : tvalue)
| Dtelescope (Γv : list tvalue) (values : list tvalue) (tel : Ast.Env.context) (inj : injector) (j : nat)
               (xs ys : list tvalue)
| Deqappr    (rec : bool) (Γv : list tvalue) (v1 v2 : tvalue)       (** WP-U7f3b D1: [rec] *)
| Deqwhnf    (rec : bool) (Γv : list tvalue) (w1 w2 : tvalue) (hK1 hK2 : vview)   (** ARCH-S: the views *)
| Drigid     (rec : bool) (Γv : list tvalue) (w1 w2 : tvalue) (hK1 hK2 : vview)
| Dneutral   (Γv : list tvalue) (w1 w2 : tvalue) (hK1 hK2 : vview)
| Dblock     (Γv : list tvalue) (m1 m2 : list (aname * tvalue * nat * tvalue))
| Dframes    (Γv : list tvalue) (w : tvalue) (Kw Kr : list (ValueSpec.vframe tvalue)) (ty cur : tvalue)
               (K1 K2 : list (ValueSpec.vframe tvalue)) (pl : list (Thunk.Thunk.thunk (option tvalue)))
| Dargs      (Γv : list tvalue) (ty cur : tvalue) (xs ys : list tvalue).

Definition drresult (c : drcall) : Type :=
  match c with
  | Dreduce _ _ _ | Dsingleton _ _ _ _ => option (tvalue * vview)   (** ARCH-S: the weak head and its view *)
  | Dquot _ _ _ => option (option tvalue)
  | Dargs _ _ _ _ _ => option (option (tvalue * tvalue))
  | _ => option bool
  end.

(** ** The declaration cache's deferred computations (WP-U7c)

    [ValueDeclCache.dc_build] stores one suspension per entry, and an entry
    one suspension per telescope / declared-type field (WP-KP review 3.4),
    whose computations make suspensions of the evaluator ([susp]).  A
    suspension whose computation makes calls is a deferred call: [Cdc]
    is the entry ([DQentry]) or one field of it, of the cache built on the
    link table [G] at the flags [F]/[mr]. *)
Inductive dcq : Type :=
| DQentry (h : ValueDeclCache.hdl)
| DQtel   (h : ValueDeclCache.hdl)
| DQrec   (h : ValueDeclCache.hdl)
| DQty    (h : ValueDeclCache.hdl)
| DQprojs (h : ValueDeclCache.hdl).

Definition dcqresult (q : dcq) : Type :=
  match q with
  | DQentry _ => ValueDeclCache.dentry
  | DQtel _ | DQrec _ => option (Ast.Env.context * list ValueDeclCache.dcode)
  | DQty _ => option ValueDeclCache.dcode
  | DQprojs _ => list ValueDeclCache.dcode
  end.

(** ** The machine's hook calls (ARCH-A)

    [ILLazyMachine.eval] calls two hooks outward (Rocq's [!conv] in
    [case_inversion], Lean's [whnf] in [quot_reduce_rec]); in the tree form
    they are calls [Ckhook hd q] whose bodies the assembly gives (ARCH-B:
    the driver's guard at mode 0 and its δ-on weak head).  [hkdesc] is the
    data those bodies need, carried by the machine's calls [Ckev] and
    passed unchanged: the driver's section parameters and its context of
    values (the parameters of a [Cdr] call and the [Γv] of its rows);
    [None]: no data (packet M: the calls at [gr_none], whose hooks are
    never called). *)
Record hkdesc : Type := mkhkdesc {
  hd_U      : TemplateConversion.template_universe_comparison;
  hd_oracle : kername + nat -> kername + nat -> bool;
  hd_m      : bool;
  hd_P      : pprog;
  hd_ctx    : list tvalue
}.

Abbreviation hkcall := ILLazyMachine.hkcall.
Abbreviation HKguard := ILLazyMachine.HKguard.
Abbreviation HKwhnf := ILLazyMachine.HKwhnf.
Abbreviation hkresult := ILLazyMachine.hkresult.
Abbreviation hkbot := ILLazyMachine.hkbot.

(** ** All calls *)

Inductive ecall : Type :=
| Cload     (delta : bool) (decls : Ast.Env.global_declarations) (Γ : Ast.Env.context) (ts : list Ast.term)
| Cwhnf     (P : pprog) (v : tvalue)
| Cunfold1  (P : pprog) (v : tvalue)
| Cul       (P : pprog) (v : tvalue)
| Capply    (P : pprog) (v : tvalue) (vs : list tvalue)
| Cplug     (P : pprog) (K : list (ValueSpec.vframe tvalue)) (h : tvalue)
| Cdc       (decls : Ast.Env.global_declarations) (P0 : LazyFront.lazy_prog) (F : ILRed.flags)
            (mr : ILMachine.mreadings) (G : gtab) (q : dcq)
| Cdr       (U : TemplateConversion.template_universe_comparison)
            (oracle : kername + nat -> kername + nat -> bool) (m : bool) (P : pprog) (c : drcall)
            (** WP-U7f3b (§2.6 D2): [m] the guard privilege: [true] the entry
                block (singleton guard = a [Dtypes] call at [m = false]),
                [false] the guard's block (singleton guard = the fast test) *)
(** The evaluator ([ILLazyMachine.eval] ... [grabrec], the readings [gr]
    and the hooks' data [hd], ARCH-A) and its hook calls. *)
| Ckev      (F : ILRed.flags) (mr : ILMachine.mreadings) (gr : ILLazyMachine.grules) (hd : option hkdesc) (c : evcall)
| Ckhook    (hd : option hkdesc) (q : hkcall).

Definition eresult (c : ecall) : Type :=
  match c with
  | Cload _ _ _ _ => option (pprog * list tvalue)
  | Cwhnf _ _ | Cul _ _ | Capply _ _ _ | Cplug _ _ _ => option tvalue
  | Cunfold1 _ _ => option (option tvalue)
  | Cdc _ _ _ _ _ q => dcqresult q
  | Cdr _ _ _ _ c => drresult c
  | Ckev _ _ _ _ c => evresult c
  | Ckhook _ q => hkresult q
  end.

(** Packet M: the evaluator's call without readings and hook data, the one
    the engines make ([ILLazyMachine.gr_none]: no kernel step fires, no hook
    is called). *)
Abbreviation Cev F mr c := (Ckev F mr ILLazyMachine.gr_none None c).

(** ** The fuel-0 table *)

Abbreviation evbot := ILLazyMachine.evbot.

Definition drbot (c : drcall) : drresult c :=
  match c return drresult c with
  | Dreduce _ _ _ | Dsingleton _ _ _ _ => None
  | Dquot _ _ _ => None
  | Dqnode _ _ => None
  | Dargs _ _ _ _ _ => None
  | Dcompare _ _ _ _ _ | Dtypes _ _ _ | Dtelescope _ _ _ _ _ _ _ | Deqappr _ _ _ _ | Deqwhnf _ _ _ _ _ _
  | Drigid _ _ _ _ _ _ | Dneutral _ _ _ _ _ | Dblock _ _ _ | Dframes _ _ _ _ _ _ _ _ _ => None
  end.

(** WP-U7c: the op calls' fuel-0 clauses.  They make the op equalities
    literal at every depth ([VGTree], [ValueTree]): [vwhnfc 0] is the
    forcing ([pwhnf0]; C0: no cofixpoint loop after it); [vapply 0] and
    [vplug 0] are the evaluator's fuel-0 clauses ([evbot]) post-processed. *)
Definition pF (P : pprog) : ILRed.flags :=
  if pp_delta P then LazyFront.lp_F (pp_P P) else ValueOrigin.nodelta (LazyFront.lp_F (pp_P P)).

Definition pmr (P : pprog) : ILMachine.mreadings := LazyFront.lp_mr (pp_P P).

Definition pwhnf0 (P : pprog) (v : tvalue) : option tvalue :=
  let w := ILLazyMachine.force_val v in if ILLazyMachine.is_bot w then None else Some w.

Definition pdef (w : tvalue) : option tvalue := if ILLazyMachine.is_bot w then None else Some w.

(** [VGSteps.plug_frame]/[vplug] with the evaluator as a parameter [ev]
    (at the program's flags; [whnf] is [force_val] of an [Eeval]). *)
Definition pplug_frame (ev : forall c : evcall, evresult c) (P : pprog) (Fr : ValueSpec.vframe tvalue)
    (h : tvalue) : tvalue :=
  let G := pp_G P in
  match Fr with
  | ValueSpec.FApp args => ev (Eapply G h args)
  | ValueSpec.FProj p =>
      ILLazyMachine.force_val (ev (Eeval G (IL.Iproj (LazyFront.tb_proj (LazyFront.lp_tb (pp_P P)) p) (IL.Irel 0)) [h] []))
  | ValueSpec.FFix fp => ev (Eapply G fp [h])
  | ValueSpec.FCase _ _ _ _ _ pred _ =>
      match VGSteps.case_code pred with
      | Some (ci, pars, pr, brs, rho) =>
          match LazyReadback.trbws rho with
          | Some es => ILLazyMachine.force_val
                         (ev (Eeval G (ILDecode.dsubst es 0 (IL.Icase ci pars pr (IL.Irel #|rho|) brs)) [h] []))
          | None => ILLazyMachine.Tbot
          end
      | None => ILLazyMachine.Tbot
      end
  end.

Fixpoint pplug (ev : forall c : evcall, evresult c) (P : pprog) (K : list (ValueSpec.vframe tvalue)) (h : tvalue)
  : option tvalue :=
  match K with
  | [] => Some h
  | Fr :: K => let w := pplug_frame ev P Fr h in if ILLazyMachine.is_bot w then None else pplug ev P K w
  end.

Definition dcqbot (q : dcq) : dcqresult q :=
  match q return dcqresult q with
  | DQentry _ => ValueDeclCache.de_empty
  | DQtel _ | DQrec _ | DQty _ => None
  | DQprojs _ => []
  end.

Definition ebot (c : ecall) : eresult c :=
  match c return eresult c with
  | Cload _ _ _ _ => None
  | Cwhnf P v => pwhnf0 P v
  | Cul _ _ => None
  | Capply P v vs => pdef (evbot (Eapply (pp_G P) v vs))
  | Cplug P K h => pplug evbot P K h
  | Cunfold1 P _ => if pp_delta P then Some None else None
  | Cdc _ _ _ _ _ q => dcqbot q
  | Cdr _ _ _ _ c => drbot c
  | Ckev _ _ _ _ c => evbot c
  | Ckhook _ q => hkbot q
  end.
