(* Distributed under the terms of the MIT license. *)
(** * ValueDriverBlock.v — the value-level conversion driver, as a functor
    over the OPERATIONS of the value engine ([ValueSpec.VALUE_OPS])

    WP-V7 step 1.  This is Part 2 of [ValueDriverSound.v] (WP-V4) and its
    entry point [value_compare], moved VERBATIM: [ValueDriverSound (L :
    VALUE_ENGINE)] does [Include ValueDriverBlock L] at the place the text
    stood, so every proof about [D.vcompare]/[D.value_compare] is about
    this text.  Why a functor of its own: the block uses only operations
    ([L.value], [L.prog], [load], [apply], [inject], [fresh], [whnf],
    [unfold1], [view], [head], [plug], [fast]); an application of a functor
    over [VALUE_ENGINE] is extracted as an OCaml functor whose parameter
    signature is extracted whole, clauses included, which extraction
    refuses ([case_of] is a [Type]-annotated product of [Prop]s).  The
    extraction instances are [ValueDriverLazy.BL]/[ValueDriverEager.BE]
    ([ValueDriverBlock LazyValueM]/[EagerValueM]), tied to the proved
    applications by reflexivity ([value_compare_block_lazy]/[_eager]). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAlphaAdmissible PCUICClosedTyp
  PCUICWfUniverses PCUICGlobalEnv PCUICAnnotatedProjection PCUICWeakeningEnvTyp PCUICAnnotatedTypingUnique
  PCUICLiftSubst PCUICConversionBoundary PCUICCtxInst PCUICSubstitution PCUICContextSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction PCUICComputationalNormalSound PCUICDeepNormalDeterminism
  PCUICNormalSound PCUICComputationalNormalComparison PCUICNormalComplete.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations
  TemplateConversionSimulations PCUICConversionCongruence TemplateConversionAgreements
  TemplateConversionVerdicts TemplateConversionPartial.
From MetaRocq.Common Require Environment.
From MetaRocq.LazyLegacy Require TemplateConversionFuel TemplateConversionFoundationsFuel
  TemplateConversionSimulationsFuel TemplateConversionAgreementsFuel TemplateConversionVerdictsFuel.
Import TemplateConversion TemplateConversionFuel
  TemplateConversionFoundations.TemplateConversionTranslation
  TemplateConversionFoundations.TemplateConversionComparison
  TemplateConversionFoundationsFuel.TemplateConversionComparison
  TemplateConversionSimulations.TemplateConversionSimulation
  TemplateConversionSimulationsFuel.TemplateConversionSimulation PCUICConversionCongruence
  TemplateConversionAgreements.TemplateConversionPositive
  TemplateConversionAgreementsFuel.TemplateConversionPositive
  TemplateConversionVerdicts.TemplateConversionWorkerPositive
  TemplateConversionVerdictsFuel.TemplateConversionWorkerPositive.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp.
From MetaRocq.Lazy Require Import EngineSpec ValueSpec.
From IL2 Require Thunk ILLazyMachine.
From MetaRocq.Lazy Require LazyFront ValueDeclCache.
From MetaRocq.Lazy Require Import PartialLazy PartialLazyFuel ValueCall ValueDriverTree.
From Stdlib Require Import Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.


(** WP-U7f3b (§2.6 D2): the singleton step's guard (the comparison of the
    motive at the stored indices and scrutinee with the branch's type) is a
    parameter of the block.  The two blocks used: [VGuard0] (the fast test,
    [None] otherwise: no recursion) and [VGuard1] (the [vtypes] of the block
    over [VGuard0]), so a guard nested inside a guard falls back (LIMIT); the
    entry block is [ValueDriverBlock L (VGuard1 L)].  (The plan's Section
    parameter, as a functor parameter: the proof functors then take it as a
    module too and their statements stay as they are.) *)
Module Type VGUARD (L : VALUE_OPS).
Parameter guard : template_universe_comparison -> (kername + nat -> kername + nat -> bool) -> L.prog ->
  nat -> list L.value -> L.value -> L.value -> option bool.
End VGUARD.

Local Close Scope type_scope.

(** ** F2: shared lemmas of the derived block and the tree equality
    (moved from [ValueDriverTreeEq]) *)
Section Interp.
Context (top r : forall c : ecall, eresult c).

Lemma interp_mapT {X Y} (g : X -> lorec ecall eresult (option Y)) (h : X -> option Y) (l : list X) :
  (forall x, interp top r (g x) = h x) -> interp top r (mapT g l) = monad_map h l.
Proof.
  intros Hg. induction l as [|x l IH]; cbn; [reflexivity|].
  unfold bindO. rewrite interp_bind, Hg. destruct (h x); cbn; [|reflexivity].
  rewrite interp_bind, IH. destruct (monad_map h l); reflexivity.
Qed.
End Interp.


Definition vblock_types_f (vtypes : list tvalue -> tvalue -> tvalue -> option bool) (Γv : list tvalue) :=
  fix types (ds es : list (aname * tvalue * nat * tvalue)) : option bool :=
      match ds, es with
      | [], [] => Some true
      | (na, ty, r, _) :: ds, (na', ty', r', _) :: es =>
        if Nat.eqb r r' && eqb na.(binder_relevance) na'.(binder_relevance) then
          template_and (vtypes Γv ty ty') (fun _ => types ds es)
        else Some false
      | _, _ => Some false
      end.

Definition vblock_bodies_f (vcompare : list tvalue -> tvalue -> sort -> tvalue -> tvalue -> option bool)
  (apply : tvalue -> list tvalue -> option tvalue) (Γv' xs : list tvalue) :=
  fix bodies (ds es : list (aname * tvalue * nat * tvalue)) : option bool :=
      match ds, es with
      | [], [] => Some true
      | (na, ty, _, b) :: ds, (_, _, _, b') :: es =>
        match apply b xs with Some v1 =>
        match apply b' xs with Some v2 =>
        template_and (vcompare Γv' ty (template_relevance_sort na.(binder_relevance)) v1 v2) (fun _ => bodies ds es)
        | None => None end | None => None end
      | _, _ => Some false
      end.

Lemma nth_error_map_seq {X} (g : nat -> X) j k i : i < k -> nth_error (map g (seq j k)) i = Some (g (j + i)).
Proof.
  revert j i; induction k as [|k IH]; intros j i Hi; [lia|].
  destruct i as [|i]; cbn; [f_equal; f_equal; lia|].
  rewrite IH; [|lia]. f_equal. f_equal. lia.
Qed.

Lemma vapp_run_app K a b : vapp_run K = (a, b) -> a ++ b = K.
Proof.
  revert a b; induction K as [|F K IH]; intros a b E; cbn in E.
  - inversion E; reflexivity.
  - destruct F; try (inversion E; reflexivity).
    destruct (vapp_run K) as [a' b'] eqn:E'. inversion E; subst. cbn. f_equal. apply IH; reflexivity.
Qed.

(** WP-U7e: [ops_agree]'s [decl_of]/[tele] agree pointwise (the fuel-free
    readings take the declaration cache's fallback entry at a dummy
    suspension, which these two fields never read); the helpers that take
    [decl_of] as a function are extensional. *)
Lemma vsame_g_ext d d' : (forall w, d w = d' w) -> forall w1 w2, vsame_g d w1 w2 = vsame_g d' w1 w2.
Proof. intros H w1 w2. unfold vsame_g. rewrite !H. reflexivity. Qed.
Lemma vkey_same_g_ext d d' : (forall w, d w = d' w) -> forall w1 w2 k1 k2, vkey_same_g d w1 w2 k1 k2 = vkey_same_g d' w1 w2 k1 k2.
Proof. intros H w1 w2 k1 k2. unfold vkey_same_g. rewrite (vsame_g_ext d d' H). reflexivity. Qed.
Lemma vdecl_ind_g_ext d d' : (forall w, d w = d' w) -> forall w i, vdecl_ind_g d w i = vdecl_ind_g d' w i.
Proof. intros H w i. unfold vdecl_ind_g. rewrite H. reflexivity. Qed.
(** WP-Q Q3: the [Quot.mk] test reads [decl_of]. *)
Lemma vquot_mk_g_ext d d' : (forall w, d w = d' w) -> forall a ha, vquot_mk_g d a ha = vquot_mk_g d' a ha.
Proof. intros H a ha. unfold vquot_mk_g. rewrite H. reflexivity. Qed.

Lemma firstn_prefix_one {X} (Kw Kr : list X) : firstn #|Kw ++ firstn 1 Kr| (Kw ++ Kr) = Kw ++ firstn 1 Kr.
Proof.
  induction Kw as [|x Kw IH]; cbn; [destruct Kr; reflexivity|]. f_equal. exact IH.
Qed.


(** ** F2: the rows, derived from [ValueDriverTree.drbody]

    The fuelled rows [vreduce] ... [vargs] below are no longer hand-written
    fixpoints: each is [DrFuel.dr_fuel] at its call, the generic derived
    fuel [f_depth_ext] ([PartialLazyFuel]) of one body over the calls
    [bcall]:
    - [BD c]: a driver call; its body is the tree's [drbody] at the ops [OP]
      ([O_L] in the block; the program tag [Pt0] is a phantom, [O_L] ignores it), its
      calls embedded by [bembed] ([lmap]);
    - [BT ...]: the telescope row with its injector as a function (the
      tree's [Dtelescope] carries the first-order [injector]; [bembed] reads
      it as [bij_sem]), so that [vtelescope] keeps its type; its body
      [btel_body] is the tree's [Dtelescope] clause;
    - [BX x]: a foreign call, answered at depth [n] by [bext]: [L]'s ops at
      fuel [n], the guard [G.guard .. n] (the mode-[false] [Dtypes] call).
    [dr_fuel] is sealed ([DRFUEL]): the rows unfold only through their
    [_0]/[_S] equations, whose right-hand sides are the old clauses. *)
Inductive bcall : Type :=
| BD (c : drcall)
| BT (Γv values : list tvalue) (tel : Ast.Env.context)
     (inj : nat -> nat -> list tvalue -> option tvalue) (j : nat) (xs ys : list tvalue)
| BX (x : ecall).

Definition bres (x : bcall) : Type :=
  match x with BD c => drresult c | BT _ _ _ _ _ _ _ => option bool | BX y => eresult y end.

Definition bembed (ijs : injector -> nat -> nat -> list tvalue -> option tvalue) (x : ecall) : bcall :=
  match x with
  | Cdr _ _ true _ c =>
      match c with
      | Dtelescope Γv values tel ij j xs ys => BT Γv values tel (ijs ij) j xs ys
      | c => BD c
      end
  | x => BX x
  end.

Definition bembed_H (ijs : injector -> nat -> nat -> list tvalue -> option tvalue) (x : ecall) : bres (bembed ijs x) = eresult x.
Proof.
  destruct x; try reflexivity.
  match goal with |- context [Cdr _ _ ?b _ ?c] => destruct b; [destruct c|] end; reflexivity.
Defined.

(** The phantom program tag (any [pprog]; [O_L] reads none). *)
Definition Pt0 : pprog :=
  let P0 := LazyFront.mk_lazy_prog [] [] (fun _ => false) (Ast.tRel 0) in
  mkpprog P0 [] [] (Ast.tRel 0) false (@ILLazyMachine.PLeaf tvalue) (@ILLazyMachine.PLeaf tvalue)
    (ValueDeclCache.dc_build [] P0 (fun c => ILLazyMachine.Tclos c [])).

(** The tree's [Dtelescope] clause, its injector a function. *)
Definition btel_body (Γv values : list tvalue) (tel : Ast.Env.context)
    (inj : nat -> nat -> list tvalue -> option tvalue) (j : nat) (xs ys : list tvalue)
  : lorec bcall bres (option bool) :=
  match tel with
  | [] => o_ret (match xs, ys with [], [] => Some true | _, _ => Some false end)
  | d :: tel =>
    match d.(TemplateBasicAst.decl_body) with
    | Some _ =>
      match inj j #|Γv| values with
      | Some bv => o_rec (BT Γv (bv :: values) tel inj (S j) xs ys) o_ret
      | None => o_ret None
      end
    | None =>
      match xs, ys with
      | x :: xs, y :: ys =>
        match inj j #|Γv| values with
        | Some ty =>
          o_rec (BD (Dcompare Γv ty (template_relevance_sort d.(TemplateBasicAst.decl_name).(binder_relevance)) x y))
            (fun b : option bool => match b with
              | Some true => o_rec (BT Γv (x :: values) tel inj (S j) xs ys) o_ret
              | Some false => o_ret (Some false)
              | None => o_ret None
              end)
        | None => o_ret None
        end
      | _, _ => o_ret (Some false)
      end
    end
  end.

Definition dr_body (OP : optree) (ijs : injector -> nat -> nat -> list tvalue -> option tvalue)
    (U : template_universe_comparison) (oracle : kername + nat -> kername + nat -> bool) (x : bcall) : lorec bcall bres (bres x) :=
  match x return lorec bcall bres (bres x) with
  | BD c => lmap (bembed ijs) (bembed_H ijs) (drbody OP U oracle true Pt0 c)
  | BT Γv values tel inj j xs ys => btel_body Γv values tel inj j xs ys
  | BX y => o_ret (ebot y)
  end.

Definition bbot (x : bcall) : bres x :=
  match x return bres x with BD c => drbot c | BT _ _ _ _ _ _ _ => None | BX y => ebot y end.

Definition bown (x : bcall) : bool := match x with BX _ => false | _ => true end.

Definition bext (ext : nat -> forall y : ecall, eresult y) (n : nat) (x : bcall) : bres x :=
  match x return bres x with BX y => ext n y | x => bbot x end.

Module Type DRFUEL.
Parameter dr_fuel : optree -> (injector -> nat -> nat -> list tvalue -> option tvalue) ->
  (nat -> forall y : ecall, eresult y) -> template_universe_comparison -> (kername + nat -> kername + nat -> bool) ->
  nat -> forall x : bcall, bres x.
Axiom dr_fuel_0 : forall OP ijs ext U oracle x, dr_fuel OP ijs ext U oracle 0 x = bbot x.
Axiom dr_fuel_S : forall OP ijs ext U oracle n x, dr_fuel OP ijs ext U oracle (S n) x =
  interp bbot (rtab bown (bext ext) (dr_fuel OP ijs ext U oracle n) n) (dr_body OP ijs U oracle x).
End DRFUEL.

Module DrFuel : DRFUEL.
Definition dr_fuel (OP : optree) (ijs : injector -> nat -> nat -> list tvalue -> option tvalue)
  (ext : nat -> forall y : ecall, eresult y) (U : template_universe_comparison)
  (oracle : kername + nat -> kername + nat -> bool) : nat -> forall x : bcall, bres x :=
  f_depth_ext (dr_body OP ijs U oracle) bbot bown (bext ext) bbot.
Lemma dr_fuel_0 OP ijs ext U oracle x : dr_fuel OP ijs ext U oracle 0 x = bbot x.
Proof. reflexivity. Qed.
Lemma dr_fuel_S OP ijs ext U oracle n x : dr_fuel OP ijs ext U oracle (S n) x =
  interp bbot (rtab bown (bext ext) (dr_fuel OP ijs ext U oracle n) n) (dr_body OP ijs U oracle x).
Proof. reflexivity. Qed.
End DrFuel.

Local Open Scope type_scope.
Module ValueDriverBlock (L : VALUE_OPS with Definition value := ILLazyMachine.tvalue) (G : VGUARD L).

(** ** The driver, over [VALUE_OPS]

    The block of plan §2.3, function by function as WP-V1's prototype
    ([lv-V1]'s [ValueDriver.v], written on the instance's own types), but
    on [VALUE_ENGINE]'s operations only, so that its soundness is a
    functor.  Where the prototype uses an instance operation the interface
    does not have, the functor uses the interface's equivalent ([inject]
    for a value built from a term, [apply] of a closure for a value built
    from code and an environment, [fresh] for a level's value, [plug] for
    an accumulator built on a neutral); see the packet's table.  [None] is
    undecided; the branches this version leaves undecided are marked
    LIMIT and listed in the packet. *)
Abbreviation vview := (vhead L.value * list (vframe L.value))%type.

(** The block's instances of the derived rows' parameters: [L]'s ops as a
    table ([O_L]), the injector's reading ([bij_sem]), and the foreign
    calls at depth [n] ([rLx]). *)
Definition bij_sem (P : L.prog) (ij : injector) : nat -> nat -> list L.value -> option L.value :=
  match ij with
  | IjOf tel => fun j d env =>
      match nth_error tel j with Some decl => L.inject P d env (decl_term decl) | None => None end
  | IjDecl rf => L.dinject P rf
  end.

Definition O_L (P : L.prog) : optree := {|
  ot_inject := fun _ d env t => o_ret (L.inject P d env t);
  ot_dinject := fun _ rf j d env => o_ret (L.dinject P rf j d env);
  ot_view := fun _ w => o_ret (L.view P w);
  ot_fresh := fun _ => L.fresh P;
  ot_head := fun _ => L.head P;
  ot_lookup := fun _ => L.lookup P;
  ot_decl_of := fun _ => L.decl_of P;
  ot_tele := fun _ => L.tele P;
  ot_fast := fun _ => L.fast P |}.

(** The foreign calls at depth [n]. *)
Definition rLx (U : template_universe_comparison) (oracle : kername + nat -> kername + nat -> bool)
    (P : L.prog) (n : nat) (x : ecall) : eresult x :=
  match x return eresult x with
  | Cdr _ _ false _ (Dtypes Γv A B) => G.guard U oracle P n Γv A B
  | Cwhnf _ v => L.whnf n P v
  | Capply _ v vs => L.apply n P v vs
  | Cunfold1 _ v => L.unfold1 n P v
  | Cplug _ K h => L.plug n P K h
  | x => ebot x
  end.


Section Driver.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Context (oracle : kername + nat -> kername + nat -> bool) (P : L.prog).
Local Notation "'let*' x ':=' a 'in' b" :=
 (match a with Some x => b | None => None end) (at level 10, x pattern, a at level 100, b at level 200).
Local Notation "x &&? y" := (template_and x (fun _ => y)) (at level 45, right associativity).

(** The kernel's flex heads: a constant (`ConstKey`) or a variable
    (`RelKey`); [unfold1] decides whether it unfolds. *)
Definition vflex (h : vhead L.value) : option (kername + nat) :=
  match h with HConst c _ => Some (inl c) | HLevel l => Some (inr l) | _ => None end.

Definition vkey_eqb (k k' : kername + nat) : bool :=
  match k, k' with
  | inl c, inl c' => eqb c c' | inr l, inr l' => Nat.eqb l l' | _, _ => false
  end.

(** WP-KP item 2 (v6.15): declaration views.  [inj_of tel]: the injector
    of a telescope's entries computed at use ([inject] of the [j]-th
    entry's term), the cold callers' injector; the hot callers pass the
    instance's [dinject] of a declaration reference, equal to it on the
    telescope's indices ([dinject_tele]). *)
Definition inj_of (tel : Ast.Env.context) (j d : nat) (env : list L.value) : option L.value :=
  match nth_error tel j with Some decl => L.inject P d env (decl_term decl) | None => None end.

(** The inductive body at a value's [HInd i _]/[HConstruct i _ _] head,
    read through the value's own declaration ([decl_of]; equal to
    [template_inductive declarations i] by [decl_of_eq]). *)
Definition vdecl_ind (w : L.value) (i : inductive)
  : option (Ast.Env.mutual_inductive_body * Ast.Env.one_inductive_body) :=
  match L.decl_of P w with
  | Some (_, Ast.Env.InductiveDecl md) =>
    option_map (fun id => (md, id)) (nth_error md.(Ast.Env.ind_bodies) i.(inductive_ind))
  | _ => None
  end.

(** The inductive body of [i] read through the program's declarations
    ([lookup]; equal to [template_inductive declarations i] by
    [lookup_eq]): the cold callers' lookup (case steps and frames, the
    singleton step, the plain-frame and let checks), where no value
    carries the declaration (kernel: `lookup_mind` in the environment). *)
Definition vinductive (i : inductive)
  : option (Ast.Env.mutual_inductive_body * Ast.Env.one_inductive_body) :=
  let* d := L.lookup P i.(inductive_mind) in
  match d with
  | Ast.Env.InductiveDecl md => option_map (fun id => (md, id)) (nth_error md.(Ast.Env.ind_bodies) i.(inductive_ind))
  | _ => None
  end.

(** Head equality by handle first (the kernel's physical equality of keys
    before the name comparison): [true] means equal keys ([decl_handle]);
    [false] leaves the decision to the name comparison. *)
Definition vsame (w1 w2 : L.value) : bool :=
  match L.decl_of P w1, L.decl_of P w2 with
  | Some (r, _), Some (r', _) => Pos.eqb r r'
  | _, _ => false
  end.

(** [vkey_eqb] with the handle shortcut on two constants. *)
Definition vkey_same (w1 w2 : L.value) (k k' : kername + nat) : bool :=
  match k, k' with
  | inl c, inl c' => if vsame w1 w2 then true else eqb c c'
  | _, _ => vkey_eqb k k'
  end.

(** The value of the type of level [l] (de Bruijn index [#|Γv| - 1 - l]). *)
Definition level_type (Γv : list L.value) (l : nat) : option L.value := nth_error Γv (#|Γv| - 1 - l).

(** The projections of a record value ([template_record_projections]),
    built by [inject] of [tProj p (tRel 0)] closed by the value. *)
Definition vprojs (d : nat) (ind : inductive) (npars count : nat) (v : L.value) : option (list L.value) :=
  monad_map (fun k => L.inject P d [v] (Ast.tProj (mkProjection ind npars k) (Ast.tRel 0))) (seq 0 count).

(** Consecutive application frames merged (the view may split one
    spine over several accumulators). *)
Fixpoint vnorm (K : list (vframe L.value)) : list (vframe L.value) :=
  match K with
  | [] => []
  | FApp xs :: K =>
    match vnorm K with
    | FApp ys :: K' => FApp (xs ++ ys) :: K'
    | K' => FApp xs :: K'
    end
  | F :: K => F :: vnorm K
  end.

Definition vsplit_args (K : list (vframe L.value)) : option (list L.value) :=
  match K with [] => Some [] | [FApp a] => Some a | _ => None end.

(** The raw frames a normalised frame stands for ([vframes] walks [vnorm]
    of the view's frames, the plug needs the view's own): a maximal run of
    application frames for a (merged) application frame, one frame
    otherwise; the consumed frames and the rest. *)
Fixpoint vapp_run (K : list (vframe L.value)) : list (vframe L.value) * list (vframe L.value) :=
  match K with
  | FApp xs :: K => let '(a, b) := vapp_run K in (FApp xs :: a, b)
  | _ => ([], K)
  end.

Definition vconsume (F : vframe L.value) (K : list (vframe L.value)) : list (vframe L.value) * list (vframe L.value) :=
  match F with FApp _ => vapp_run K | _ => (firstn 1 K, skipn 1 K) end.

(** The singleton step's symbolic data (plan §2.5): the parameters,
    indices and fields as de Bruijn indices into an environment of values,
    so that the declared terms are injected closed by that environment. *)
Definition vrels (m off : nat) : list Ast.term := map (fun i => Ast.tRel (off + m - 1 - i)) (seq 0 m).

(** The fresh levels of [o] binders entered at depth [d], innermost first. *)
Definition vfresh_env (d o : nat) : list L.value := List.rev (map (fun j => L.fresh P (d + j)) (seq 0 o)).

Definition vno_lets (ctx : Ast.Env.context) : bool :=
  forallb (fun d => match d.(TemplateBasicAst.decl_body) with None => true | Some _ => false end) ctx.

(** C4: a let-free case frame (its inductive's parameters, indices and
    every constructor's fields; [plug_prefix_holds] asks [frames_letfree],
    v6.9).  No longer read by [vsingleton] (D5′ drop, WP-urp-u8fix:
    [plug_holds] takes [frames_decoded]). *)
Definition vframe_lets_ok
  (ind : inductive -> option (Ast.Env.mutual_inductive_body * Ast.Env.one_inductive_body))
  (F : vframe L.value) : bool :=
  match F with
  | FCase ci _ _ _ _ _ _ =>
    match ind ci.(ci_ind) with
    | Some (md, id) =>
      vno_lets md.(Ast.Env.ind_params) && vno_lets id.(Ast.Env.ind_indices)
        && forallb (fun cd => vno_lets cd.(Ast.Env.cstr_args)) id.(Ast.Env.ind_ctors)
    | None => false
    end
  | _ => true
  end.

(** The types of a branch's fields (innermost first), each injected at its
    own depth, closed by the fresh levels of the fields outside it and the
    parameters. *)
Fixpoint vfield_types (d : nat) (pars : list L.value) (fields : Ast.Env.context) : option (list L.value) :=
  match fields with
  | [] => Some []
  | dcl :: rest =>
    let* ty := L.inject P (d + #|rest|) (vfresh_env d #|rest| ++ List.rev pars) dcl.(TemplateBasicAst.decl_type) in
    let* tys := vfield_types d pars rest in
    Some (ty :: tys)
  end.

(** The neutral case comparison's data ([template_compare_neutral]'s
    [tCase] branch with stored indices, on values).  The types of the
    predicate context, injected as [vfield_types] injects a branch's
    fields: [template_predicate_context] at the parameters as variables. *)
Definition vpred_types (d : nat) (ci : case_info) (u : Instance.t) (md : Ast.Env.mutual_inductive_body)
  (id : Ast.Env.one_inductive_body) (pars : list L.value) (pn : list aname) : option (list L.value) :=
  let* pctx := template_predicate_context ci md id
    {| Ast.puinst := u; Ast.pparams := vrels #|pars| 0; Ast.pcontext := pn;
       Ast.preturn := Ast.tRel 0; Ast.pinvert := None |} in
  vfield_types d pars pctx.

(** A branch's fields' types and its type ([template_branch_application]):
    the return clause at the constructor's indices and the constructor
    applied to the parameters and the fields, under the fields (the
    singleton step's guard, at constructor [k]). *)
Definition vbranch_type (n d : nat) (ci : case_info) (u : Instance.t) (md : Ast.Env.mutual_inductive_body)
  (cd : Ast.Env.constructor_body) (k : nat) (pars : list L.value) (pred : L.value) (names : list aname)
  : option (list L.value * L.value) :=
  let m := #|pars| in
  let* fields := template_fields_context ci.(ci_ind) u md cd (vrels m 0) names in
  let kf := #|fields| in
  let* tys := vfield_types d pars fields in
  let* values := template_parameter_values md u (vrels m 0) in
  let envR := vfresh_env d kf ++ List.rev pars in
  let* idx := monad_map (fun t => L.inject P (d + kf) envR (Ast.subst values kf
    (Ast.subst (template_inductive_subst ci.(ci_ind) u md)
      (#|md.(Ast.Env.ind_params)| + kf) (subst_instance u t)))) cd.(Ast.Env.cstr_indices) in
  let* cstr := L.inject P (d + kf) envR (Ast.mkApps (Ast.tConstruct ci.(ci_ind) k u)
    (map (Ast.lift kf 0) (vrels m 0) ++ template_context_arguments fields 0)) in
  let* vr := L.apply n P pred (idx ++ [cstr]) in
  Some (tys, vr).

(** The branches ([template_compare_case_branches_at]): each pair of
    closures entered at the fresh levels of the branch's fields, compared
    at the branch's type. *)
Definition vbranches (cmp : list L.value -> L.value -> sort -> L.value -> L.value -> option bool)
  (n : nat) (Γv : list L.value) (ci : case_info) (u : Instance.t) (md : Ast.Env.mutual_inductive_body)
  (ctors : list Ast.Env.constructor_body) (pars : list L.value) (pred : L.value) :=
  fix branches (k : nat) (bs1 bs2 : list (list aname * L.value)) {struct bs1} : option bool :=
  match bs1, bs2 with
  | [], [] => Some true
  | (names, b1) :: bs1, (_, b2) :: bs2 =>
    let* cd := nth_error ctors k in
    let* (tys, vty) := vbranch_type n #|Γv| ci u md cd k pars pred names in
    let ys := map (fun j => L.fresh P (#|Γv| + j)) (seq 0 #|tys|) in
    let* v1 := L.apply n P b1 ys in
    let* v2 := L.apply n P b2 ys in
    cmp (tys ++ Γv) vty (template_relevance_sort ci.(ci_relevance)) v1 v2 &&? branches (S k) bs1 bs2
  | _, _ => Some false
  end.

(** Two case heads with stored indices ([template_compare_neutral]'s
    [tCase] branch, [Some indices, Some indices']): the instances, the
    parameters and indices along the inductive's telescope, the
    scrutinees at the left node, the return clauses as types under the
    predicate context, the branches at their types; then the frames, at
    the case's type (the return clause at the indices and the scrutinee).
    The comparison functions are the block's, at the step's fuel.
    LIMIT: let-bound parameters, indices or constructor fields answer
    [None] (the closures are entered at assumption contexts only, v6.3
    C4). *)
Definition vcase_step
  (tel : list L.value -> list L.value -> Ast.Env.context -> (nat -> nat -> list L.value -> option L.value) ->
     nat -> list L.value -> list L.value -> option bool)
  (cmp : list L.value -> L.value -> sort -> L.value -> L.value -> option bool)
  (typs : list L.value -> L.value -> L.value -> option bool)
  (frames : list L.value -> nat -> L.value -> list (vframe L.value) -> list (vframe L.value) ->
     L.value -> L.value -> list (vframe L.value) -> list (vframe L.value) -> option bool)
  (n : nat) (Γv : list L.value)
  (ci : case_info) (u : Instance.t) (pars inv : list L.value) (pn : list aname) (pred c : L.value)
  (brs : list (list aname * L.value))
  (ci' : case_info) (u' : Instance.t) (pars' inv' : list L.value) (pred' c' : L.value)
  (brs' : list (list aname * L.value)) (m : nat) (w : L.value) (K1 K2 : list (vframe L.value)) : option bool :=
  if eqb ci ci' then
    let* (md, id) := vinductive ci.(ci_ind) in
    if vno_lets md.(Ast.Env.ind_params) && vno_lets id.(Ast.Env.ind_indices)
       && forallb (fun cd => vno_lets cd.(Ast.Env.cstr_args)) id.(Ast.Env.ind_ctors) then
      let d := #|Γv| in
      universes.(template_instance_compare) u u' &&?
      tel Γv [] (template_inductive_telescope u md id) (inj_of (template_inductive_telescope u md id)) 0
        (pars ++ inv) (pars' ++ inv') &&?
      (let* ity := L.inject P d (List.rev (pars ++ inv))
          (Ast.mkApps (Ast.tInd ci.(ci_ind) u) (vrels (#|pars| + #|inv|) 0)) in
       cmp Γv ity (subst_instance u id.(Ast.Env.ind_sort)) c c' &&?
       (let* ptys := vpred_types d ci u md id pars pn in
        let xs := map (fun j => L.fresh P (d + j)) (seq 0 #|ptys|) in
        let* r1 := L.apply n P pred xs in
        let* r2 := L.apply n P pred' xs in
        typs (ptys ++ Γv) r1 r2 &&?
        vbranches cmp n Γv ci u md id.(Ast.Env.ind_ctors) pars pred 0 brs brs' &&?
        (let* ty := L.apply n P pred (inv ++ [c]) in
         frames Γv m w [] K1 ty (L.head P w) (vnorm K1) (vnorm K2))))
    else None
  else Some false.

(** Two case frames with stored indices ([convert_stacks]' `Zcase` pair,
    `conversion.ml:838-854`): [vcase_step] without the scrutinees, which
    are the two spines already compared; the type after the frame is the
    return clause at the indices and the spine's value [cur], and the new
    [cur] is the head of the left value [w] plugged into the raw frames
    walked so far, this one included (the kernel's `zip` of the consumed
    stack; [plug_prefix_holds] at the plug's fuel [m], at which [w] is its
    own weak head).  LIMIT: as [vcase_step]. *)
Definition vcase_frame
  (tel : list L.value -> list L.value -> Ast.Env.context -> (nat -> nat -> list L.value -> option L.value) ->
     nat -> list L.value -> list L.value -> option bool)
  (cmp : list L.value -> L.value -> sort -> L.value -> L.value -> option bool)
  (typs : list L.value -> L.value -> L.value -> option bool)
  (frames : list L.value -> nat -> L.value -> list (vframe L.value) -> list (vframe L.value) ->
     L.value -> L.value -> list (vframe L.value) -> list (vframe L.value) -> option bool)
  (n : nat) (Γv : list L.value) (m : nat) (w : L.value) (Kw Kr : list (vframe L.value)) (cur : L.value)
  (ci : case_info) (u : Instance.t) (pars inv : list L.value) (pn : list aname) (pred : L.value)
  (brs : list (list aname * L.value))
  (ci' : case_info) (u' : Instance.t) (pars' inv' : list L.value) (pred' : L.value)
  (brs' : list (list aname * L.value)) (K1 K2 : list (vframe L.value)) : option bool :=
  if eqb ci ci' then
    let* (md, id) := vinductive ci.(ci_ind) in
    if vno_lets md.(Ast.Env.ind_params) && vno_lets id.(Ast.Env.ind_indices)
       && forallb (fun cd => vno_lets cd.(Ast.Env.cstr_args)) id.(Ast.Env.ind_ctors) then
      let d := #|Γv| in
      universes.(template_instance_compare) u u' &&?
      tel Γv [] (template_inductive_telescope u md id) (inj_of (template_inductive_telescope u md id)) 0
        (pars ++ inv) (pars' ++ inv') &&?
      (let* ptys := vpred_types d ci u md id pars pn in
       let xs := map (fun j => L.fresh P (d + j)) (seq 0 #|ptys|) in
       let* r1 := L.apply n P pred xs in
       let* r2 := L.apply n P pred' xs in
       typs (ptys ++ Γv) r1 r2 &&?
       vbranches cmp n Γv ci u md id.(Ast.Env.ind_ctors) pars pred 0 brs brs' &&?
       (let* ty := L.apply n P pred (inv ++ [cur]) in
        let Kw' := Kw ++ firstn 1 Kr in
        let* cur' := L.plug m P Kw' (L.head P w) in
        frames Γv m w Kw' (skipn 1 Kr) ty cur' K1 K2))
    else None
  else Some false.

(** WP-V5: a view on which a rejection is issued: no irrelevant case at
    the head (the singleton step may still apply to it after δ, and its
    stuckness is not tracked) and no fixpoint frame or case frame without
    stored indices (the LIMIT frames, whose holes the spec does not tie to
    the recursive argument).  Rejections on other views answer [None]. *)
Definition vplain_frame
  (ind : inductive -> option (Ast.Env.mutual_inductive_body * Ast.Env.one_inductive_body))
  (F : vframe L.value) : bool :=
  match F with
  | FFix _ => false
  | FApp [] => false   (* [fr_app] allows an empty frame: it hides the head's shape *)
  | FCase _ _ _ None _ _ _ => false
  | FCase ci _ _ (Some _) _ _ _ =>
    (* the spec's [fr_case] has no relevance premise: an [FCase] frame on
       an irrelevant inductive may stand for a singleton-reducible case *)
    match ind ci.(ci_ind) with
    | Some (_, id) => match id.(Ast.Env.ind_relevance) with Relevant => true | Irrelevant => false end
    | None => false
    end
  | _ => true
  end.

(** ** Quotients (LAZY_URP_NOFUEL §2.14 U4/U5, WP-Q Q3)

    The arguments of the leading application frames of a view ([vapp_run]'s
    first half; the view may split one spine over several frames): the
    eliminator's arguments, as [decompose_app]'s in Template's
    [p_application_step]. *)
Definition vframe_args (F : vframe L.value) : list L.value := match F with FApp xs => xs | _ => [] end.

Definition vapp_args (K : list (vframe L.value)) : list L.value := concat (map vframe_args K).

(** The matched position of a quotient eliminator (Lean's [quot_reduce_rec]
    [mk_pos]: 5 for [Quot.lift], 4 for [Quot.ind]; Template's
    [p_application_step]), keyed on the declared KIND, not the name. *)
Definition vquot_matched (cb : Ast.Env.constant_body) : option nat :=
  match cb.(Ast.Env.cst_quot) with
  | Some Environment.QuotLift => Some 5
  | Some Environment.QuotInd => Some 4
  | _ => None
  end.

(** The constant body of [c] read through the program's declarations
    ([lookup]; the cold lookup of the rejection's node test, which sees
    views only). *)
Definition vconstant (c : kername) : option Ast.Env.constant_body :=
  match L.lookup P c with Some (Ast.Env.ConstantDecl cb) => Some cb | _ => None end.

(** The matched node of a quotient eliminator spine (WP-Q Q7, LAZY_URP_NOFUEL
    §2.14 U5 Q-R2): a view [(HConst c _, K)] whose constant has kind
    [QuotLift] ([QuotInd]) and whose leading application frames carry at
    least six (five) arguments gives the sixth (fifth), the argument the
    quotient rules match on; [None] on any other view.  Such a spine is
    either a redex [vquot] steps, or STUCK: then PR #8's [whne] has it by
    [dn_whne_quot_*_stuck] only (the node [whne] and no [Quot.mk] spine;
    [dn_whne_app] asks [quot_eliminator_headb = false]), which the
    rejection's node test ([vqnode]) establishes. *)
Definition vquot_node (cst : kername -> option Ast.Env.constant_body) (hK : vview) : option L.value :=
  match hK with
  | (HConst c _, K) =>
    match cst c with
    | Some cb =>
      match vquot_matched cb with
      | Some k => nth_error (vapp_args (fst (vapp_run K))) k
      | None => None
      end
    | None => None
    end
  | _ => None
  end.

(** The matched node after its weak head: a [Quot.mk] spine with exactly
    three arguments (upstream's [p_quot_mk_spine]: [decompose_app], head of
    kind [QuotMk], [[_; _; m3]]) gives its third argument.  The kind is read
    through the node's own declaration ([decl_of], as the eliminator's). *)
Definition vquot_mk (a : L.value) (ha : vview) : option L.value :=
  match ha with
  | (HConst _ _, Ka) =>
    match vsplit_args (vnorm Ka), L.decl_of P a with
    | Some [_; _; m3], Some (_, Ast.Env.ConstantDecl cb) =>
      match cb.(Ast.Env.cst_quot) with Some Environment.QuotMk => Some m3 | _ => None end
    | _, _ => None
    end
  | _ => None
  end.

(** A plain head: not an irrelevant case.  (A fixpoint head is plain: v6.12's
    [vo_fix] records [fix_lead_ok], so neither a δ-redex nor an irrelevant
    case hides at its recursive argument.  WP-Q Q7: a quotient eliminator
    spine is plain; its rejections ask the node test, [vreject].) *)
Definition vplain_head (h : vhead L.value) (K : list (vframe L.value)) : bool :=
  match h with
  | HCase _ _ _ _ _ _ _ _ => false
  | _ => true
  end.

Definition vplain
  (ind : inductive -> option (Ast.Env.mutual_inductive_body * Ast.Env.one_inductive_body))
  (hK : vhead L.value * list (vframe L.value)) : bool :=
  vplain_head (fst hK) (snd hK) && forallb (vplain_frame ind) (snd hK).

(** WP-Q Q7: the head of a matched node after its weak head on which the
    stuck rules apply: a neutral head (a level, a fixpoint, a constant not
    of kind [QuotMk]: upstream's [quot_mk_spineb = false]; a [Quot.mk]
    node of a typed eliminator has exactly three arguments, so its kind
    alone decides), not a sort, product, abstraction, inductive,
    constructor, cofixpoint or case (whose terms are not [whne], or not
    plain). *)
Definition vnode_head (cst : kername -> option Ast.Env.constant_body) (h : vhead L.value) : bool :=
  match h with
  | HLevel _ | HFix _ _ => true
  | HConst c _ =>
    match cst c with
    | Some cb => match cb.(Ast.Env.cst_quot) with Some Environment.QuotMk => false | _ => true end
    | None => true
    end
  | _ => false
  end.

(** WP-Q Q7: the node test of a view, over the node check [qnode]
    ([vqnode] at the caller's fuel): [Some true] when the view is no
    quotient eliminator spine, else [qnode] of its matched node. *)
Definition vqok (qnode : L.value -> option bool) (hK : vview) : option bool :=
  match vquot_node vconstant hK with
  | Some a => qnode a
  | None => Some true
  end.

(** WP-V5: a rejection stands only on two plain views; WP-Q Q7 (§2.14 U5,
    Q-R2): and only when each view that is a quotient eliminator spine has
    a matched node whose weak head is a stuck neutral ([vqok]/[vqnode]):
    then the spine is PR #8's neutral ([dn_whne_quot_*_stuck]) and is
    compared as one, as Lean's kernel compares the spine [whnf_core]
    returns when [quot_reduce_rec] fails, and upstream's checker the spine
    with the reduced node. *)
Definition vreject (qnode : L.value -> option bool) (hK1 hK2 : vview) (r : option bool) : option bool :=
  match r with
  | Some false =>
    if vplain vinductive hK1 && vplain vinductive hK2 then
      match vqok qnode hK1, vqok qnode hK2 with
      | Some true, Some true => Some false
      | _, _ => None
      end
    else None
  | r => r
  end.

(** WP-U7f3b (§2.6 D1): at an η-record type a rejection is not issued
    ([None]): two neutrals with different heads, or with the same head and
    different arguments, may still be convertible by η (an empty record, a
    record of proofs).  The kernel rejects there; the split step decides. *)
Definition vno_reject (r : option bool) : option bool :=
  match r with Some false => None | r => r end.

(** D1 (§2.6 addendum 4, the kernel's finiteness guard of
    [eta_expand_ind_stack], [cClosure.ml:955]): no record η at a coinductive
    record; [negb (isCoFinite r)], as the measure's [peta]. *)
Definition vnot_cofinite (r : recursivity_kind) : bool := match r with CoFinite => false | _ => true end.

(** D1: a constructor head (the kernel's [FConstruct]). *)
Definition vctor (hK : vview) : bool := match fst hK with HConstruct _ _ _ => true | _ => false end.

(** §2.6 addendum 4: the values of the constructor's parameter prefix
    (assumptions and lets, outermost first in [tel]), in [vtelescope]'s
    order (innermost first): the constructor's parameter arguments [xs] at
    the assumptions, the injected bodies at the lets, as [vtelescope]
    itself fills them.  No comparison. *)
Fixpoint vprefill (inj : nat -> nat -> list L.value -> option L.value) (d j : nat)
  (values : list L.value) (tel : Ast.Env.context) (xs : list L.value) : option (list L.value) :=
  match tel with
  | [] => Some values
  | decl :: tel =>
    match decl.(TemplateBasicAst.decl_body) with
    | Some _ => let* bv := inj j d values in vprefill inj d (S j) (bv :: values) tel xs
    | None => match xs with x :: xs => vprefill inj d (S j) (x :: values) tel xs | [] => None end
    end
  end.

(** D1: the kernel's record η against a constructor ([conversion.ml]'s
    [eta_expand_ind_stack], in [eqappr]'s [(FConstruct, _)]/[(_, FConstruct)]
    cases, after the unfolding attempts): the FIELDS of the constructor [wc]
    against the projections of the other side [wo], along the fields part
    of the constructor's declared telescope, its parameter prefix
    pre-filled from the constructor's own parameters ([vprefill]; the
    kernel's [eta_expand_ind_stack] likewise returns the arguments past the
    parameters).  §2.6 addendum 4: no side swap, [left] says where the
    constructor is ([true]: fields on the left, projections on the right).
    Only an acceptance is kept ([None] otherwise; the comparison runs at an
    η-record type, where no rejection is issued anyway). *)
Definition veta
  (tel : list L.value -> list L.value -> Ast.Env.context -> (nat -> nat -> list L.value -> option L.value) ->
     nat -> list L.value -> list L.value -> option bool)
  (Γv : list L.value) (left : bool) (wc wo : L.value) (hKc : vview) : option bool :=
  match hKc with
  | (HConstruct i _ _, K) =>
    let* (md, id) := vdecl_ind wc i in
    if template_eta_record id && vnot_cofinite md.(Ast.Env.ind_finite) then
      let* tl := L.tele P (DCtor wc) in
      let* a := vsplit_args (vnorm K) in
      let* p := vprojs #|Γv| i md.(Ast.Env.ind_npars) #|id.(Ast.Env.ind_projs)| wo in
      let* pv := vprefill (L.dinject P (DCtor wc)) #|Γv| 0 [] (firstn #|md.(Ast.Env.ind_params)| tl)
        (firstn md.(Ast.Env.ind_npars) a) in
      let f := skipn md.(Ast.Env.ind_npars) a in
      match tel Γv pv (skipn #|md.(Ast.Env.ind_params)| tl) (L.dinject P (DCtor wc)) #|md.(Ast.Env.ind_params)|
        (if left then f else p) (if left then p else f) with
      | Some true => Some true
      | _ => None
      end
    else None
  | _ => None
  end.

(** D3: a constructor without fields (the kernel's [case_inversion]). *)
Definition vno_fields (ctx : Ast.Env.context) : bool := match ctx with [] => true | _ => false end.

(** D6 (§2.6 addendum 2): a bare assumption level, the kernel's [FRel]
    with an empty stack that does not unfold: [Some l] when the weak head
    of [v] views as [(HLevel l, [])] and [unfold1] declines (no body). *)
Definition vbare (n : nat) (v : L.value) : option nat :=
  match L.whnf n P v with
  | Some w =>
    match L.view P w with
    | (HLevel l, []) => match L.unfold1 n P w with Some None => Some l | _ => None end
    | _ => None
    end
  | None => None
  end.

(** D6: two distinct bare levels at the type [A'] (its view [hA]): rejected
    at a sort, a non-η-record inductive, a level or (WP-Q Q7) a constant
    head — an opaque type such as [Quot α r], or a stuck quotient
    eliminator spine, which [vcompare] admits only with a stuck node — (no
    η there: the kernel's [(FRel n, FRel m)]); [None] at a product, an
    η-record or any other head (η could equate them). *)
Definition vd6 (A' : L.value) (hA : vview) : option bool :=
  match hA with
  | (HSort _, _) | (HLevel _, _) | (HConst _ _, _) => Some false
  | (HInd i _, _) =>
    match vdecl_ind A' i with
    | Some (_, id) => if template_eta_record id then None else Some false
    | None => None
    end
  | _ => None
  end.

(** D6: the leaf of [vcompare] on two bare levels ([None]: not a leaf). *)
Definition vleaf (n : nat) (A' : L.value) (hA : vview) (v1 v2 : L.value) : option (option bool) :=
  match vbare n v1, vbare n v2 with
  | Some l, Some l' => Some (if Nat.eqb l l' then Some true else vd6 A' hA)
  | _, _ => None
  end.

(** WP-V5: two frames of different kinds (none a LIMIT frame). *)
Definition vframe_kind (F : vframe L.value) : nat :=
  match F with FApp _ => 0 | FCase _ _ _ _ _ _ _ => 1 | FProj _ => 2 | FFix _ => 3 end.

(** The plug thunks of [vframes]' spine at plug fuel [m] ([Dframes] carries them). *)
Definition plugs_of (m : nat) (w : L.value) (Kf : list (vframe L.value)) : list (Thunk.Thunk.thunk (option tvalue)) :=
  map (fun i => Thunk.Thunk.delay (fun _ => L.plug m P (firstn i Kf) (L.head P w))) (seq 0 (S #|Kf|)).


(** The driver's weak head ([Dreduce]): [whnf], then at δ on the δ loop
    (one δ or cofixpoint-under-projection step at a time, until [unfold1]
    answers rigid; WP-U7f3b D4: δ on flex views only, the kernel's
    [whd_stack] then [unfold_ref_with_args]); on the rigid weak head the
    driver's own steps ([stuck]): the quotient step ([vquot], WP-Q Q3), then
    the singleton step ([vsingleton], plan §2.5), each followed by the loop
    at the SAME [delta] (D7, LAZY_URP_NOFUEL §2.14 U4: the singleton step also
    runs at δ on, as Rocq's [whd_all]; the quotient step in both modes, as
    Lean's [whnf_core]).  Order: Lean takes the quotient step in [whnf_core]
    BEFORE δ; here it is taken on the δ loop's rigid end.  The two orders
    agree: a quotient eliminator has no body ([on_quot_decl]), so [unfold1]
    answers rigid on its spine, and a δ step never applies to a spine the
    quotient step applies to.  ARCH-S (lazy/gates/ARCH-PLAN.md §3): the
    answer is the weak head WITH its view, taken once here ([hK]) and handed
    to [vquot]/[vsingleton] and to the caller (the kernel's [whd_stack]
    returns [(hd, stk)]): one weak head and one view per stuck point. *)
Definition vreduce (fuel : nat) (Γv : list L.value) (delta : bool) (v : L.value) : option (L.value * vview) :=
  DrFuel.dr_fuel (O_L P) (bij_sem P) (rLx universes oracle P) universes oracle fuel (BD (Dreduce Γv delta v)).

(** The quotient step (LAZY_URP_NOFUEL §2.14 U4; Lean's [quot_reduce_rec],
    upstream Template's [p_quot_step]) on the weak head [w]: a constant of
    kind [QuotLift] ([QuotInd]) applied, in its leading application frames,
    to at least six (five) arguments, the binder of the matched argument
    declared [Relevant] ([template_quot_relevance], upstream Template's read
    of the eliminator's declared type; [Relevant] on every well-formed
    environment, [quot_schema_matched_binder]); the matched argument is
    reduced by the driver's full weak head ([vreduce _ _ true], Lean's
    [whnf]); if it is a [Quot.mk] spine with three arguments ([vquot_mk]),
    the reduct is the fourth argument applied to [Quot.mk]'s third and the
    arguments after the matched one, plugged under the frames beyond the
    application frames ([K']: projection, case, fixpoint-argument frames —
    the step fires under any frames, as the kernel's and as [vsingleton]).
    Answers: [Some (Some r)] stepped ([r] the plugged reduct, which
    [vreduce] reduces again at its [delta]); [Some None] no step (not an
    eliminator, too few arguments, an irrelevant or undeclared binder, or a
    STUCK node: §2.14 U5, the spine is kept as it is, as Lean's
    [quot_reduce_rec]; WP-Q Q7: its rejections ask [vqnode]); [None]
    unknown (fuel).  The shape of
    [vsingleton] (ARCH-S: [w] a weak head and [hK] its view, from [vreduce];
    the view's frames plugged), with the loop on the reduct left to [vreduce] (WP-Q Q3,
    the executor's choice: [Dreduce]'s rows stay as they are, and [Dquot]
    needs no [delta]).  Deviations: (i) no [is_propositional] test on the
    [Quot.mk] node's codomain sort and no node relevance test beyond the
    declared binder (the Template syntax has no annotations; the certificate
    rule's side conditions are derived from typing in the Sound, §2.14 U6),
    as upstream Template; (ii) Template's [p_quot_step] answers [None] when
    the binder read fails ([let*]) and keeps the reduced node in the stuck
    spine; here both are [Some None] on the spine as it is (no decline;
    WP-Q Q7: no re-plug, as Lean's kernel, see [vqnode]); the frames plugged
    are any frames ([plug_suffix_holds] over [frames_decoded], as
    [vsingleton]'s [plug_holds] after the D5′ drop, WP-urp-u8fix).  At δ off
    the node is still reduced at δ ON (Lean's [whnf] inside [whnf_core]): the
    one place the two modes interact. *)
Definition vquot (fuel : nat) (Γv : list L.value) (w : L.value) (hK : vview) : option (option L.value) :=
  DrFuel.dr_fuel (O_L P) (bij_sem P) (rLx universes oracle P) universes oracle fuel (BD (Dquot Γv w hK)).

(** WP-Q Q7 (LAZY_URP_NOFUEL §2.14 U5, Q-R2): the node check of a stuck
    quotient eliminator spine, asked by a rejection ([vreject]) and by a
    type-directed decision ([vcompare]) on a view that is such a spine
    ([vqok]).  The matched node [a] is reduced by the driver's full weak
    head ([vreduce _ _ true], Lean's [whnf (args[mk_pos])], as [vquot]);
    [Some true] when that weak head is a neutral that is no [Quot.mk] spine
    ([vnode_head]) on a plain view whose own eliminator spine, if any, has a
    node that passes the check again: then the spine is PR #8's neutral
    ([dn_whne_quot_*_stuck] from the node's [whne]).  [Some false]: no
    such neutral (a [Quot.mk] node, which [vquot] would have stepped; a
    non-neutral head, impossible at the node's type [Quot α r]; a non-plain
    node, the WP-V5 LIMIT); [None]: fuel.  Lean's kernel reads the node's
    [whnf] each time [whnf_core] meets the spine ([quot_reduce_rec]) and
    keeps the spine as it is when it is stuck; so does [vquot] ([Some None]
    on the spine as it is: re-plugging the reduced node would not be
    visible here, the spec ties no view of a plugged value to the values
    plugged), and the rejection reads the node's weak head again (a forced
    value: il2's [force_val] returns at once). *)
Definition vqnode (fuel : nat) (Γv : list L.value) (a : L.value) : option bool :=
  DrFuel.dr_fuel (O_L P) (bij_sem P) (rLx universes oracle P) universes oracle fuel (BD (Dqnode Γv a)).

(** The singleton step on an irrelevant case with one constructor, one
    branch and elimination into any sort ([template_case_step]'s
    [Irrelevant] branch): the guard compares the motive at the stored
    indices and scrutinee with the branch's type under the branch's fields;
    if accepted, the branch at the field projections ([make_projections]),
    plugged under the frames, reduced again.  LIMIT: let-bound parameters,
    indices or fields of the singleton's own inductive answer [None]; a
    let-bearing case frame among the frames plugged no longer does (D5′
    dropped, WP-urp-u8fix).  WP-U7f3b (§2.6): the
    guard is the block's parameter [G.guard] (D2), and the constructor has
    no fields (D3, the kernel's [case_inversion], [cClosure.ml:2004-2027]:
    "no binders / lets at all in the unique branch"; [None] otherwise), under
    any frames (the kernel's [knr] steps under any stack; D5 dropped,
    LAZY_URP_NOFUEL §2.13).  D7 (LAZY_URP_NOFUEL §2.14 U4, WP-Q Q3): at
    either [delta]; the reduct is reduced again at the same [delta]. *)
Definition vsingleton (fuel : nat) (Γv : list L.value) (delta : bool) (w : L.value) (hK : vview) : option (L.value * vview) :=
  DrFuel.dr_fuel (O_L P) (bij_sem P) (rLx universes oracle P) universes oracle fuel (BD (Dsingleton Γv delta w hK)).

(** [ccnv] at a type ([template_compare_with] + [template_compare_step]). *)
Definition vcompare (fuel : nat) (Γv : list L.value) (A : L.value) (s : sort) (v1 v2 : L.value) : option bool :=
  DrFuel.dr_fuel (O_L P) (bij_sem P) (rLx universes oracle P) universes oracle fuel (BD (Dcompare Γv A s v1 v2)).

(** Types as types ([template_compare_types]): their type is a sort, so
    neither η nor record η applies. *)
Definition vtypes (fuel : nat) (Γv : list L.value) (A B : L.value) : option bool :=
  DrFuel.dr_fuel (O_L P) (bij_sem P) (rLx universes oracle P) universes oracle fuel (BD (Dtypes Γv A B)).

(** [template_compare_telescope] on values: each argument at its
    declaration's type under the left values before it.  WP-KP item 2:
    the entries' values come from the injector [inj] at the entry's index
    [j] in the telescope walked from the start ([inj_of tel] = the old
    [inject] of the entry's term; the hot callers pass [dinject] of a
    declaration reference, the cached translation). *)
Definition vtelescope (fuel : nat) (Γv : list L.value) (values : list L.value) (tel : Ast.Env.context) (inj : nat -> nat -> list L.value -> option L.value) (j : nat) (xs ys : list L.value) : option bool :=
  DrFuel.dr_fuel (O_L P) (bij_sem P) (rLx universes oracle P) universes oracle fuel (BT Γv values tel inj j xs ys).

(** [eqappr]: both sides at δ off (driver heads stepped), then [eqwhnf].
    WP-U7f3b D1: [rec] (the comparison runs at an η-record type, the two
    sides at that common type) enables record η against a constructor
    ([veta]) in [veqwhnf]/[vrigid]. *)
Definition veqappr (fuel : nat) (rec : bool) (Γv : list L.value) (v1 v2 : L.value) : option bool :=
  DrFuel.dr_fuel (O_L P) (bij_sem P) (rLx universes oracle P) universes oracle fuel (BD (Deqappr rec Γv v1 v2)).

(** [eqwhnf]'s lazy δ ([conversion.ml:440-481], [:583-603]).  One δ step
    on a side ([unfold1]) answers [Some (Some r)] (stepped; [r] is the loop
    on the reduct, at δ off), [Some None] (rigid: [unfold1] declined) or
    [None] (unknown: fuel).  Two flex heads with the same key compare
    their stacks first; on anything but [Some true] the oracle's side is
    stepped (the other if it is rigid); two rigid flex heads are compared
    as neutrals.  A flex head against a rigid one is stepped one δ at a
    time and the loop re-dispatches, as the kernel's [unfold_ref_with_args]
    then [eqappr] (WP-V5: V4's full δ to the end, [vfinal], is gone); if
    the flex side is rigid the answer is [Some false] (the kernel's
    [raise NotConvertible]; η is type-directed in [vcompare]).  An unknown
    step is [None], never a rejection (WP-V5). *)
Definition veqwhnf (fuel : nat) (rec : bool) (Γv : list L.value) (w1 w2 : L.value) (hK1 hK2 : vview) : option bool :=
  DrFuel.dr_fuel (O_L P) (bij_sem P) (rLx universes oracle P) universes oracle fuel (BD (Deqwhnf rec Γv w1 w2 hK1 hK2)).

(** [eqwhnf]'s rigid cases ([compare_heads]): sorts, products, else the
    neutral comparison. *)
Definition vrigid (fuel : nat) (rec : bool) (Γv : list L.value) (w1 w2 : L.value) (hK1 hK2 : vview) : option bool :=
  DrFuel.dr_fuel (O_L P) (bij_sem P) (rLx universes oracle P) universes oracle fuel (BD (Drigid rec Γv w1 w2 hK1 hK2)).

(** [convert_stacks]: the heads, then the frames from the head outwards,
    the arguments at the domains of the head's type.  Inductives and
    constructors are saturated nodes (PCUIC [tInd]/[tConstruct] carry their
    arguments): their arguments walk the declared telescope, as
    [cumul_Ind]/[cumul_Construct] compare them. *)
Definition vneutral (fuel : nat) (Γv : list L.value) (w1 w2 : L.value) (hK1 hK2 : vview) : option bool :=
  DrFuel.dr_fuel (O_L P) (bij_sem P) (rLx universes oracle P) universes oracle fuel (BD (Dneutral Γv w1 w2 hK1 hK2)).

(** Two recursive blocks ([template_compare_recursive_block]): the types
    as types, then each body entered with [#|mfix|] fresh levels, at its
    type lifted over the block. *)
Definition vblock (fuel : nat) (Γv : list L.value) (m1 m2 : list (aname * L.value * nat * L.value)) : option bool :=
  DrFuel.dr_fuel (O_L P) (bij_sem P) (rLx universes oracle P) universes oracle fuel (BD (Dblock Γv m1 m2)).

(** The frames of two neutral spines, from the head outwards; [ty] is the
    type of the spine so far and [cur] its value.  [w] is the left value
    whose (normalised) frames [K1] are walked, [Kw] its raw view frames
    walked so far and [Kr] the rest ([vnorm Kr = K1]); [m] the fuel at
    which [w] is its own weak head (the plug's, [vcase_frame]). *)
Definition vframes (fuel : nat) (Γv : list L.value) (m : nat) (w : L.value) (Kw Kr : list (vframe L.value)) (ty cur : L.value) (K1 K2 : list (vframe L.value)) : option bool :=
  DrFuel.dr_fuel (O_L P) (bij_sem P) (rLx universes oracle P) universes oracle fuel (BD (Dframes Γv w Kw Kr ty cur K1 K2 (plugs_of m w (Kw ++ Kr)))).

(** The arguments of an application frame at the products of [ty]:
    [Some (Some (ty', cur'))] all convertible, with the type and value
    after them; [Some None] a pair is not. *)
Definition vargs (fuel : nat) (Γv : list L.value) (ty cur : L.value) (xs ys : list L.value) : option (option (L.value * L.value)) :=
  DrFuel.dr_fuel (O_L P) (bij_sem P) (rLx universes oracle P) universes oracle fuel (BD (Dargs Γv ty cur xs ys)).

(** [vtelescope]'s equation (its body is [btel_body], not [drbody]). *)
Lemma vtelescope_S n (Γv : list L.value) (values : list L.value) (tel : Ast.Env.context) (inj : nat -> nat -> list L.value -> option L.value) (j : nat) (xs ys : list L.value) : vtelescope (S n) Γv values tel inj j xs ys =
    match tel with
    | [] => match xs, ys with [], [] => Some true | _, _ => Some false end
    | d :: tel =>
      match d.(TemplateBasicAst.decl_body) with
      | Some _ => let* bv := inj j #|Γv| values in vtelescope n Γv (bv :: values) tel inj (S j) xs ys
      | None =>
        match xs, ys with
        | x :: xs, y :: ys =>
          let* ty := inj j #|Γv| values in
          vcompare n Γv ty (template_relevance_sort d.(TemplateBasicAst.decl_name).(binder_relevance)) x y &&?
          vtelescope n Γv (x :: values) tel inj (S j) xs ys
        | _, _ => Some false
        end
      end
    end.
Proof.
  unfold vtelescope at 1. rewrite DrFuel.dr_fuel_S. cbn [dr_body]. unfold L.value in *.
  destruct tel as [|d tel]; [reflexivity|]. cbn [btel_body].
  destruct (TemplateBasicAst.decl_body d); [destruct (inj j #|Γv| values); reflexivity|].
  destruct xs as [|x xs], ys as [|y ys]; try reflexivity.
  destruct (inj j #|Γv| values); [|reflexivity]. cbn [interp rtab bown]. unfold template_and.
  change (DrFuel.dr_fuel (O_L P) (bij_sem P) (rLx universes oracle P) universes oracle n (BD (Dcompare ?a ?b ?c ?d ?e))) with (vcompare n a b c d e).
  destruct (vcompare n _ _ _ _ _) as [[]|]; reflexivity.
Qed.


(** ** F2: the simulation of the body against the rows at one depth

    For any op record [O] whose ops agree with [L]'s ([ops_ok]) and any
    call table [r] that answers the depth-[n] calls as the rows at [n]
    ([Rsim n r]), the body [drbody O .. c] interprets as the row's old
    clause ([t_reduce] ... [t_args]).  At [O_L] and the rows' own table
    these are the rows' [_S] equations; [ValueDriverTreeEq] uses them for
    the tree's fuel interpretation. *)
Definition injector_sem (ij : injector) : nat -> nat -> list L.value -> option L.value := bij_sem P ij.
Lemma f_injof tel : @eq (nat -> nat -> list tvalue -> option tvalue) (injector_sem (IjOf tel)) (inj_of tel). Proof. reflexivity. Qed.
Lemma f_injdecl rf : @eq (nat -> nat -> list tvalue -> option tvalue) (injector_sem (IjDecl rf)) (L.dinject P rf). Proof. reflexivity. Qed.

Definition plugs_ok (m : nat) (w : tvalue) (Kf : list (vframe tvalue)) (pl : list (Thunk.Thunk.thunk (option tvalue))) : Prop :=
  forall i, i <= #|Kf| -> exists th, nth_error pl i = Some th /\ Thunk.Thunk.force th = L.plug m P (firstn i Kf) (L.head P w).

Section SimCtx.
Context (O : optree) (Pt : pprog) (gm : bool) (top : forall c : ecall, eresult c).

Record ops_ok : Prop := {
  ag_inject : forall r d env t, interp top r (ot_inject O Pt d env t) = L.inject P d env t;
  ag_dinject : forall r rf j d env, interp top r (ot_dinject O Pt rf j d env) = L.dinject P rf j d env;
  ag_view : forall r w, interp top r (ot_view O Pt w) = L.view P w;
  ag_fresh : ot_fresh O Pt = L.fresh P;
  ag_head : ot_head O Pt = L.head P;
  ag_lookup : ot_lookup O Pt = L.lookup P;
  ag_decl_of : forall w, ot_decl_of O Pt w = L.decl_of P w;
  ag_tele : forall rf, ot_tele O Pt rf = L.tele P rf;
  ag_fast : ot_fast O Pt = L.fast P
}.

Record Rsim (n : nat) (r : forall c, eresult c) : Prop := {
  s_whnf : forall v, r (Cwhnf Pt v) = L.whnf n P v;
  s_apply : forall v vs, r (Capply Pt v vs) = L.apply n P v vs;
  s_unfold1 : forall v, r (Cunfold1 Pt v) = L.unfold1 n P v;
  s_plug : forall K h, r (Cplug Pt K h) = L.plug n P K h;
  s_reduce : forall Γv δ v, r (Cdr universes oracle gm Pt (Dreduce Γv δ v)) = vreduce n Γv δ v;
  s_quot : forall Γv w hK, r (Cdr universes oracle gm Pt (Dquot Γv w hK)) = vquot n Γv w hK;
  s_singleton : forall Γv δ w hK, r (Cdr universes oracle gm Pt (Dsingleton Γv δ w hK)) = vsingleton n Γv δ w hK;
  s_qnode : forall Γv a, r (Cdr universes oracle gm Pt (Dqnode Γv a)) = vqnode n Γv a;
  s_compare : forall Γv A s v1 v2, r (Cdr universes oracle gm Pt (Dcompare Γv A s v1 v2)) = vcompare n Γv A s v1 v2;
  s_types : forall Γv A B, r (Cdr universes oracle gm Pt (Dtypes Γv A B)) = vtypes n Γv A B;
  s_telescope : forall Γv values tel inj j xs ys, r (Cdr universes oracle gm Pt (Dtelescope Γv values tel inj j xs ys)) =
    vtelescope n Γv values tel (injector_sem inj) j xs ys;
  s_eqappr : forall rec Γv v1 v2, r (Cdr universes oracle gm Pt (Deqappr rec Γv v1 v2)) = veqappr n rec Γv v1 v2;
  s_eqwhnf : forall rec Γv w1 w2 hK1 hK2, r (Cdr universes oracle gm Pt (Deqwhnf rec Γv w1 w2 hK1 hK2)) = veqwhnf n rec Γv w1 w2 hK1 hK2;
  s_rigid : forall rec Γv w1 w2 hK1 hK2, r (Cdr universes oracle gm Pt (Drigid rec Γv w1 w2 hK1 hK2)) = vrigid n rec Γv w1 w2 hK1 hK2;
  s_neutral : forall Γv w1 w2 hK1 hK2, r (Cdr universes oracle gm Pt (Dneutral Γv w1 w2 hK1 hK2)) = vneutral n Γv w1 w2 hK1 hK2;
  s_block : forall Γv m1 m2, r (Cdr universes oracle gm Pt (Dblock Γv m1 m2)) = vblock n Γv m1 m2;
  s_frames : forall Γv w Kw Kr ty cur K1 K2 pl m, plugs_ok m w (Kw ++ Kr) pl ->
    r (Cdr universes oracle gm Pt (Dframes Γv w Kw Kr ty cur K1 K2 pl)) = vframes n Γv m w Kw Kr ty cur K1 K2;
  s_args : forall Γv ty cur xs ys, r (Cdr universes oracle gm Pt (Dargs Γv ty cur xs ys)) = vargs n Γv ty cur xs ys
}.

(** Folding the block's helpers into the tree's (shared) ones. *)
Lemma f_vinductive : vinductive = vinductive_g (L.lookup P). Proof. reflexivity. Qed.
Lemma f_vdecl_ind : vdecl_ind = vdecl_ind_g (L.decl_of P). Proof. reflexivity. Qed.
Lemma f_vsame : vsame = vsame_g (L.decl_of P). Proof. reflexivity. Qed.
Lemma f_vkey_same : vkey_same = vkey_same_g (L.decl_of P). Proof. reflexivity. Qed.
Lemma f_vfresh_env : vfresh_env = vfresh_env_g (L.fresh P). Proof. reflexivity. Qed.
Lemma f_vd6 : vd6 = vd6_g (L.decl_of P). Proof. reflexivity. Qed.
Lemma f_vconstant : vconstant = vconstant_g (L.lookup P). Proof. reflexivity. Qed.
Lemma f_vquot_mk : vquot_mk = vquot_mk_g (L.decl_of P). Proof. reflexivity. Qed.
Lemma f_vflex : vflex = ValueDriverTree.vflex. Proof. reflexivity. Qed.
Lemma f_vkey_eqb : vkey_eqb = ValueDriverTree.vkey_eqb. Proof. reflexivity. Qed.
Lemma f_level_type : level_type = ValueDriverTree.level_type. Proof. reflexivity. Qed.
Lemma f_vnorm : vnorm = ValueDriverTree.vnorm. Proof. reflexivity. Qed.
Lemma f_vsplit_args : vsplit_args = ValueDriverTree.vsplit_args. Proof. reflexivity. Qed.
Lemma f_vapp_run : vapp_run = ValueDriverTree.vapp_run. Proof. reflexivity. Qed.
Lemma f_vrels : vrels = ValueDriverTree.vrels. Proof. reflexivity. Qed.
Lemma f_vno_lets : vno_lets = ValueDriverTree.vno_lets. Proof. reflexivity. Qed.
Lemma f_vframe_lets_ok : vframe_lets_ok = ValueDriverTree.vframe_lets_ok. Proof. reflexivity. Qed.
Lemma f_vplain_frame : vplain_frame = ValueDriverTree.vplain_frame. Proof. reflexivity. Qed.
Lemma f_vplain : vplain = ValueDriverTree.vplain. Proof. reflexivity. Qed.
Lemma f_vframe_kind : vframe_kind = ValueDriverTree.vframe_kind. Proof. reflexivity. Qed.
Lemma f_vno_reject : vno_reject = ValueDriverTree.vno_reject. Proof. reflexivity. Qed.
Lemma f_vctor : vctor = ValueDriverTree.vctor. Proof. reflexivity. Qed.
Lemma f_vno_fields : vno_fields = ValueDriverTree.vno_fields. Proof. reflexivity. Qed.
Lemma f_vframe_args : vframe_args = ValueDriverTree.vframe_args. Proof. reflexivity. Qed.
Lemma f_vapp_args : vapp_args = ValueDriverTree.vapp_args. Proof. reflexivity. Qed.
Lemma f_vquot_matched : vquot_matched = ValueDriverTree.vquot_matched. Proof. reflexivity. Qed.
Lemma f_vquot_node : vquot_node = ValueDriverTree.vquot_node. Proof. reflexivity. Qed.
Lemma f_vnode_head : vnode_head = ValueDriverTree.vnode_head. Proof. reflexivity. Qed.
Lemma f_vplain_head : vplain_head = ValueDriverTree.vplain_head. Proof. reflexivity. Qed.

Ltac folds := rewrite ?f_vinductive, ?f_vdecl_ind, ?f_vsame, ?f_vkey_same, ?f_vfresh_env,
  ?f_vflex, ?f_vkey_eqb, ?f_level_type, ?f_vnorm, ?f_vsplit_args, ?f_vapp_run, ?f_vrels, ?f_vno_lets,
  ?f_vframe_lets_ok, ?f_vplain_frame, ?f_vplain, ?f_vframe_kind, ?f_vno_reject, ?f_vctor, ?f_vno_fields,
  ?f_vframe_args, ?f_vapp_args, ?f_vquot_matched, ?f_vquot_node, ?f_vnode_head, ?f_vplain_head, ?f_vconstant, ?f_vquot_mk.


Section N.
Context (Hag : ops_ok) (n : nat) (r : forall c, eresult c) (R : Rsim n r).
(** WP-U7f3b D2: the tree's guard at mode [gm] reads as [G]. *)
Hypothesis Rg : forall Γv A B, interp top r (guardT O universes oracle gm Pt Γv A B) = G.guard universes oracle P n Γv A B.

Ltac agree := repeat rewrite (ag_fresh Hag); repeat rewrite (ag_head Hag); repeat rewrite (ag_lookup Hag); repeat rewrite (vsame_g_ext _ _ (ag_decl_of Hag)); repeat rewrite (vkey_same_g_ext _ _ (ag_decl_of Hag)); repeat rewrite (vdecl_ind_g_ext _ _ (ag_decl_of Hag)); repeat rewrite (vquot_mk_g_ext _ _ (ag_decl_of Hag)); repeat rewrite (ag_decl_of Hag); repeat rewrite (ag_tele Hag); repeat rewrite (ag_fast Hag).

Ltac rs R := repeat rewrite (s_whnf _ _ R); repeat rewrite (s_apply _ _ R); repeat rewrite (s_unfold1 _ _ R); repeat rewrite (s_plug _ _ R); repeat rewrite (s_reduce _ _ R); repeat rewrite (s_quot _ _ R); repeat rewrite (s_singleton _ _ R); repeat rewrite (s_qnode _ _ R); repeat rewrite (s_compare _ _ R); repeat rewrite (s_types _ _ R); repeat rewrite (s_telescope _ _ R); repeat rewrite (s_eqappr _ _ R); repeat rewrite (s_eqwhnf _ _ R); repeat rewrite (s_rigid _ _ R); repeat rewrite (s_neutral _ _ R); repeat rewrite (s_block _ _ R); repeat rewrite (s_args _ _ R).
Ltac ag := repeat rewrite (ag_inject Hag); repeat rewrite (ag_dinject Hag); repeat rewrite (ag_view Hag).
Ltac push := unfold bindO, andT, whnfT, applyT, plugT, callR, template_and; cbn [interp orec_bind injector_sem]; unfold L.value.
Ltac noint e := lazymatch e with context [interp] => fail | _ => idtac end.
Ltac dfirst := unfold L.value in *; rewrite ?f_injof, ?f_injdecl; first
  [ match goal with |- ?L = _ => match L with context [match ?e with _ => _ end] => noint e; let E := fresh "E" in destruct e eqn:E end end
  | match goal with |- context [match ?e with _ => _ end] => noint e; let E := fresh "E" in destruct e eqn:E end ].

Lemma interp_mkplugs Q h K j k :
  interp top r (mkplugs Q h K j k) = map (fun i => Thunk.Thunk.delay (A := option tvalue) (fun _ => r (Cplug Q (firstn i K) h))) (seq j k).
Proof.
  revert j; induction k as [|k IH]; intros j; [reflexivity|].
  cbn [mkplugs interp lsel]. rewrite interp_bind, IH. reflexivity.
Qed.

Lemma plugs_ok_mk w K : plugs_ok n w K (interp top r (plugsT O Pt w K)).
Proof.
  unfold plugsT. rewrite interp_mkplugs. intros i Hi.
  eexists; split; [apply nth_error_map_seq; lia|].
  cbn. rewrite (s_plug _ _ R), (ag_head Hag). reflexivity.
Qed.

Lemma plugs_ok_eq m w Kf Kf' pl : plugs_ok m w Kf pl -> Kf = Kf' -> plugs_ok m w Kf' pl.
Proof. intros H ->. exact H. Qed.

Lemma plugs_ok_case m w Kw Kr pl : plugs_ok m w (Kw ++ Kr) pl ->
  exists th, nth_error pl #|Kw ++ firstn 1 Kr| = Some th /\
    Thunk.Thunk.force th = L.plug m P (Kw ++ firstn 1 Kr) (L.head P w).
Proof.
  intros H. destruct (H #|Kw ++ firstn 1 Kr|) as (th & E & F).
  - rewrite !length_app. destruct Kr; cbn; lia.
  - exists th. split; [exact E|]. rewrite F, firstn_prefix_one. reflexivity.
Qed.

Ltac pl_tac := first [ apply plugs_ok_mk
  | eassumption
  | eapply plugs_ok_eq; [eassumption|]; rewrite <- ?app_assoc; f_equal; symmetry;
    first [ apply firstn_skipn | match goal with E : ValueDriverTree.vapp_run _ = (_, _) |- _ => apply (vapp_run_app _ _ _ E) end ] ].
Ltac frw := try (erewrite (s_frames _ _ R) by pl_tac).

Lemma injT_sim inj j d env : interp top r (injT O Pt inj j d env) = injector_sem inj j d env.
Proof. destruct inj; cbn; [destruct nth_error; [apply (ag_inject Hag)|reflexivity]|apply (ag_dinject Hag)]. Qed.
Lemma vprojs_sim d ind npars count v : interp top r (vprojs_t O Pt d ind npars count v) = vprojs d ind npars count v.
Proof. unfold vprojs_t, vprojs. apply interp_mapT. intros k. apply (ag_inject Hag). Qed.
Lemma vfield_types_sim d pars fields : interp top r (vfield_types_t O Pt d pars fields) = vfield_types d pars fields.
Proof.
  induction fields as [|dcl rest IH]; [reflexivity|].
  simpl vfield_types. cbn [vfield_types_t]. folds. agree. unfold bindO. rewrite interp_bind, (ag_inject Hag).
  destruct L.inject; cbn; [|reflexivity]. rewrite interp_bind, IH. destruct vfield_types; reflexivity.
Qed.
Lemma vpred_types_sim d ci u md id pars pn : interp top r (vpred_types_t O Pt d ci u md id pars pn) = vpred_types d ci u md id pars pn.
Proof. unfold vpred_types_t, vpred_types. folds. destruct template_predicate_context; [apply vfield_types_sim|reflexivity]. Qed.
Lemma mapT_inj (G : Ast.term -> Ast.term) d env l :
  interp top r (mapT (fun t => ot_inject O Pt d env (G t)) l) = monad_map (fun t => L.inject P d env (G t)) l.
Proof. apply interp_mapT. intros t. apply (ag_inject Hag). Qed.
Lemma mapT_inj' d env l : interp top r (mapT (ot_inject O Pt d env) l) = monad_map (L.inject P d env) l.
Proof. apply interp_mapT. intros t. apply (ag_inject Hag). Qed.

Ltac reqs := repeat match goal with H : ?x = _ |- context [?x] => progress rewrite H end.
Ltac sim3 extra := repeat (progress (push; rewrite ?interp_bind; ag; agree; rewrite ?injT_sim, ?vprojs_sim, ?vfield_types_sim, ?vpred_types_sim;
   rewrite ?mapT_inj, ?mapT_inj'; rs R; extra; push; reqs) || dfirst); try reflexivity.

Lemma vbranch_type_sim d ci u md cd k pars pred names :
  interp top r (vbranch_type_t O Pt d ci u md cd k pars pred names) = vbranch_type n d ci u md cd k pars pred names.
Proof. unfold vbranch_type_t, vbranch_type. folds. agree. sim3 idtac. Qed.

Lemma vbranches_sim Γv ci u md ctors pars pred : forall bs1 k bs2,
  interp top r (vbranches_t O universes oracle gm Pt Γv ci u md ctors pars pred k bs1 bs2) =
  vbranches (vcompare n) n Γv ci u md ctors pars pred k bs1 bs2.
Proof.
  unfold vbranches. induction bs1 as [|[names b1] bs1 IH]; intros k bs2; destruct bs2 as [|[names2 b2] bs2]; try reflexivity.
  cbn [vbranches_t]. folds. agree. sim3 ltac:(rewrite ?vbranch_type_sim, ?IH).
Qed.

Lemma vblock_types_sim Γv : forall ds es,
  interp top r (vblock_types_t universes oracle gm Pt Γv ds es) = vblock_types_f (vtypes n) Γv ds es.
Proof.
  unfold vblock_types_f. induction ds as [|[[[na ty] rr] b] ds IH]; intros es; destruct es as [|[[[na' ty'] rr'] b'] es]; try reflexivity.
  cbn [vblock_types_t]. sim3 ltac:(rewrite ?IH).
Qed.

Lemma vblock_bodies_sim Γv' xs : forall ds es,
  interp top r (vblock_bodies_t universes oracle gm Pt Γv' xs ds es) = vblock_bodies_f (vcompare n) (fun b xs => L.apply n P b xs) Γv' xs ds es.
Proof.
  unfold vblock_bodies_f. induction ds as [|[[[na ty] rr] b] ds IH]; intros es; destruct es as [|[[[na' ty'] rr'] b'] es]; try reflexivity.
  cbn [vblock_bodies_t]. sim3 ltac:(rewrite ?IH).
Qed.


Lemma vcase_step_sim Γv ci u pars inv pn pred c brs ci' u' pars' inv' pred' c' brs' w K1 K2 pl m :
  plugs_ok m w K1 pl ->
  interp top r (vcase_step_t O universes oracle gm Pt Γv ci u pars inv pn pred c brs ci' u' pars' inv' pred' c' brs' w K1 K2 pl) =
  vcase_step (vtelescope n) (vcompare n) (vtypes n)
    (vframes n) n Γv ci u pars inv pn pred c brs ci' u' pars' inv' pred' c' brs' m w K1 K2.
Proof.
  intros H. unfold vcase_step_t, vcase_step. folds. agree. sim3 ltac:(rewrite ?vbranches_sim; frw).
Qed.

Lemma vcase_frame_sim Γv w Kw Kr cur ci u pars inv pn pred brs ci' u' pars' inv' pred' brs' K1 K2 pl m :
  plugs_ok m w (Kw ++ Kr) pl ->
  interp top r (vcase_frame_t O universes oracle gm Pt Γv w Kw Kr cur ci u pars inv pn pred brs ci' u' pars' inv' pred' brs' K1 K2 pl) =
  vcase_frame (vtelescope n) (vcompare n) (vtypes n)
    (vframes n) n Γv m w Kw Kr cur ci u pars inv pn pred brs ci' u' pars' inv' pred' brs' K1 K2.
Proof.
  intros H. destruct (plugs_ok_case _ _ _ _ _ H) as (th & Hn & Hf).
  unfold vcase_frame_t, vcase_frame. folds. agree. sim3 ltac:(rewrite ?vbranches_sim, ?Hn, ?Hf; frw). Qed.


(** WP-Q Q7: the node test and the rejection. *)
Lemma vqok_sim Γv hK : interp top r (vqok_t O universes oracle gm Pt Γv hK) = vqok (vqnode n Γv) hK.
Proof. unfold vqok_t, vqok. folds. agree. destruct vquot_node; cbn [interp callR]; [exact (s_qnode _ _ R _ _)|reflexivity]. Qed.
Lemma vreject_sim Γv hK1 hK2 res : interp top r (vreject_t O universes oracle gm Pt Γv hK1 hK2 res) =
  vreject (vqnode n Γv) hK1 hK2 res.
Proof.
  unfold vreject_t, vreject. folds. agree. destruct res as [[]|]; try reflexivity.
  destruct (_ && _); [|reflexivity]. rewrite !interp_bind, !vqok_sim. reflexivity.
Qed.



(** WP-Q Q3: the quotient step. *)
(** WP-Q Q7: the node check. *)

(** WP-U7f3b D6: the bare-level leaf. *)
Lemma vbare_sim v : interp top r (vbare_t O Pt v) = vbare n v.
Proof. unfold vbare_t, vbare. folds. agree. sim3 idtac. Qed.
Lemma vleaf_sim A' hA v1 v2 : interp top r (vleaf_t O Pt A' hA v1 v2) = vleaf n A' hA v1 v2.
Proof.
  unfold vleaf_t, vleaf. rewrite interp_bind, vbare_sim, interp_bind, vbare_sim.
  destruct (vbare n v1), (vbare n v2); cbn [interp]; try reflexivity.
  unfold vd6_g, vd6. rewrite f_vdecl_ind. destruct hA as [[] K]; try reflexivity.
  rewrite (vdecl_ind_g_ext _ _ (ag_decl_of Hag)). reflexivity.
Qed.

(** WP-U7f3b D1: record η against a constructor. *)
Lemma vprefill_sim rf d : forall tel j values xs,
  interp top r (vprefill_t O Pt rf d j values tel xs) = vprefill (L.dinject P rf) d j values tel xs.
Proof.
  induction tel as [|dcl tel IH]; intros j values xs; [reflexivity|].
  cbn [vprefill_t vprefill]. destruct TemplateBasicAst.decl_body.
  - unfold bindO. rewrite interp_bind, (ag_dinject Hag). destruct L.dinject; cbn [interp]; [apply IH|reflexivity].
  - destruct xs; [reflexivity|apply IH].
Qed.
Lemma veta_sim Γv left wc wo hK : interp top r (veta_t O universes oracle gm Pt Γv left wc wo hK) =
  veta (vtelescope n) Γv left wc wo hK.
Proof.
  unfold veta_t, veta, vnot_cofinite, ValueDriverTree.vnot_cofinite. folds. agree. destruct hK as [[] K]; try reflexivity.
  sim3 ltac:(rewrite ?vprefill_sim).
Qed.
Lemma t_reduce (Γv : list L.value) (delta : bool) (v : L.value) :
  interp top r (drbody O universes oracle gm Pt (Dreduce Γv delta v)) =
    let* w := L.whnf n P v in
    (* ARCH-S: the ONE view of this weak head, handed to the driver's steps
       and returned with it (the kernel's [whd_stack] returns [(hd, stk)]) *)
    let hK := L.view P w in
    let stuck (_ : unit) :=
      match vquot n Γv w hK with
      | Some (Some r) => vreduce n Γv delta r
      | Some None => vsingleton n Γv delta w hK
      | None => None
      end in
    if delta then
      match vflex (fst hK) with
      | Some _ =>
        match L.unfold1 n P w with
        | Some (Some w') => vreduce n Γv delta w'
        | Some None => stuck tt
        | None => None
        end
      | None => stuck tt
      end
    else stuck tt.
Proof using Hag R Rg. cbn [drbody]. folds. agree. sim3 idtac.
Qed.

Lemma t_quot (Γv : list L.value) (w : L.value) (hK : vview) :
  interp top r (drbody O universes oracle gm Pt (Dquot Γv w hK)) =
    (* ARCH-S: [w] is a weak head ([is_whnf]) and [hK] its view, from [vreduce] *)
    match hK with
    | (HConst _ u, K) =>
      match L.decl_of P w with
      | Some (_, Ast.Env.ConstantDecl cb) =>
        match vquot_matched cb with
        | None => Some None
        | Some matched =>
          let '(apps, K') := vapp_run K in
          let args := vapp_args apps in
          match nth_error args matched with
          | None => Some None                                (* too few arguments: no step *)
          | Some a =>
            match TemplateConversionPartial.TemplatePartial.template_quot_relevance cb u matched with
            | Some Relevant =>
              match vreduce n Γv true a with                 (* Lean's [whnf (args[mk_pos])] *)
              | None => None
              | Some (a', ha) =>
                match vquot_mk a' ha, nth_error args 3 with
                | Some m3, Some fn =>
                  (* the reduct under the frames beyond the application run, any
                     of them (as [vsingleton] after the D5′ drop) *)
                  match L.apply n P fn (m3 :: skipn (S matched) args) with
                  | None => None
                  | Some r =>
                    match L.plug n P K' r with
                    | None => None
                    | Some r' => Some (Some r')
                    end
                  end
                | _, _ => Some None                          (* stuck node (U5; Q7: [vqnode]) *)
                end
              end
            | _ => Some None                                 (* irrelevant or no binder: stuck *)
            end
          end
        end
      | _ => Some None
      end
    | _ => Some None
    end.
Proof using Hag R Rg. cbn [drbody]. folds. agree. cbn [nth_error]. sim3 idtac.
Qed.

Lemma t_qnode (Γv : list L.value) (a : L.value) :
  interp top r (drbody O universes oracle gm Pt (Dqnode Γv a)) =
    let* (a', ha) := vreduce n Γv true a in
    if vnode_head vconstant (fst ha) && vplain vinductive ha then
      match vquot_node vconstant ha with
      | Some b => vqnode n Γv b
      | None => Some true
      end
    else Some false.
Proof using Hag R Rg. cbn [drbody]. folds. agree. sim3 idtac.
Qed.

Lemma t_singleton (Γv : list L.value) (delta : bool) (w : L.value) (hK : vview) :
  interp top r (drbody O universes oracle gm Pt (Dsingleton Γv delta w hK)) =
    (* ARCH-S: [w] is a weak head ([is_whnf], which [plug_holds] (VL5) reads)
       and [hK] its view, from [vreduce]: no weak head re-taken *)
    match hK with
    | (HCase ci u pars (Some inv) pn pred c [(names, b)], K) =>
      let* (md, id) := vinductive ci.(ci_ind) in
      match id.(Ast.Env.ind_relevance), id.(Ast.Env.ind_ctors), id.(Ast.Env.ind_kelim) with
      | Irrelevant, [cd], IntoAny =>
        if vno_lets md.(Ast.Env.ind_params) && vno_lets id.(Ast.Env.ind_indices)
           && vno_fields cd.(Ast.Env.cstr_args) then
          let m := #|pars| in
          let ninv := #|inv| in
          let d := #|Γv| in
          (* the guard, under the branch's fields *)
          let* fields := template_fields_context ci.(ci_ind) u md cd (vrels m 0) names in
          let k := #|fields| in
          let* tys := vfield_types d pars fields in
          let* values := template_parameter_values md u (vrels m 0) in
          let envR := vfresh_env d k ++ List.rev pars in
          let* idx := monad_map (fun t => L.inject P (d + k) envR (Ast.subst values k
            (Ast.subst (template_inductive_subst ci.(ci_ind) u md)
              (#|md.(Ast.Env.ind_params)| + k) (subst_instance u t)))) cd.(Ast.Env.cstr_indices) in
          let* cstr := L.inject P (d + k) envR (Ast.mkApps (Ast.tConstruct ci.(ci_ind) 0 u)
            (map (Ast.lift k 0) (vrels m 0) ++ template_context_arguments fields 0)) in
          let* vl := L.apply n P pred (inv ++ [c]) in
          let* vr := L.apply n P pred (idx ++ [cstr]) in
          (* ARCH-K: an index-free singleton steps without any conversion
             (Rocq's [case_inversion]: [Array.is_empty indices → Some v]; the
             spec's guard follows from typing, [Red1aKNoIdx.rk_guard_noidx]) *)
          let* guard := match id.(Ast.Env.ind_indices) with
                        | [] => Some true
                        | _ => G.guard universes oracle P n (tys ++ Γv) vl vr
                        end in
          (* unified-import e75a09764: the singleton rule also needs every
             field to be a proof (template_case_step's check) *)
          if template_constructor_fields_are_proofs cd && guard then
            (* the reduct: the branch at the fields' projections *)
            let envP := c :: List.rev inv ++ List.rev pars in
            let parsP := vrels m (S ninv) in
            let* fieldsP := template_fields_context ci.(ci_ind) u md cd parsP names in
            let pP := {| Ast.puinst := u; Ast.pparams := parsP; Ast.pcontext := pn;
                         Ast.preturn := Ast.tRel 0; Ast.pinvert := Some (vrels ninv 1) |} in
            let projs := template_make_projections ci pP (Ast.tRel 0)
              (map TemplateBasicAst.decl_name cd.(Ast.Env.cstr_args)) #|fieldsP| fieldsP in
            let* pvs := monad_map (L.inject P d envP) projs in
            let* r := L.apply n P b (List.rev pvs) in
            (* the reduct under the view's frames, any of them (D5′ drop:
               the kernel's [knr] keeps the stack after [FCaseInvert]) *)
            let* r' := L.plug n P K r in
            vreduce n Γv delta r'
          else Some (w, hK)
        else None
      | _, _, _ => Some (w, hK)
      end
    | _ => Some (w, hK)
    end.
Proof using Hag R Rg. cbn [drbody]. folds. agree. sim3 ltac:(rewrite ?Rg).
Qed.

Lemma t_compare (Γv : list L.value) (A : L.value) (s : sort) (v1 v2 : L.value) :
  interp top r (drbody O universes oracle gm Pt (Dcompare Γv A s v1 v2)) =
    if L.fast P v1 v2 then Some true else
    if Sort.is_sprop s then Some true else
    let* (A', hA) := vreduce n Γv true A in
    (* WP-V5 LIMIT: no type-directed decision on a non-plain type (an
       irrelevant case head, which could still reduce to a product or a
       record type; a hidden recursive argument; an empty frame); WP-Q Q7:
       a quotient eliminator spine is a type only with a stuck node
       ([vqok]: then PR #8's neutral, [dn_whne_quot_*_stuck]) *)
    if negb (vplain vinductive hA) then None else
    let* qA := vqok (vqnode n Γv) hA in
    if negb qA then None else
    (* WP-U7f3b D6 (§2.6 addendum 2): two bare assumption levels, by level
       equality (the kernel's [(FRel n, FRel m)] with empty stacks) *)
    match vleaf n A' hA v1 v2 with
    | Some r => r
    | None =>
    match hA with
    | (HProd na dom cod, []) =>
      let x := L.fresh P #|Γv| in
      let* w1 := L.apply n P v1 [x] in
      let* w2 := L.apply n P v2 [x] in
      let* c := L.apply n P cod [x] in
      vcompare n (dom :: Γv) c s w1 w2
    | (HInd i u, K) =>
      let* (md, id) := vdecl_ind A' i in
      (* WP-U7f3b D1: record η only against a constructor ([veta]): the
         ordinary path with [rec], no rejection at an η-record type *)
      if template_eta_record id then vno_reject (veqappr n true Γv v1 v2)
      else veqappr n false Γv v1 v2
    | _ => veqappr n false Γv v1 v2
    end
    end.
Proof using Hag R Rg. cbn [drbody]. folds. agree. sim3 ltac:(rewrite ?vleaf_sim, ?vqok_sim).
Qed.

Lemma t_types (Γv : list L.value) (A B : L.value) :
  interp top r (drbody O universes oracle gm Pt (Dtypes Γv A B)) =
    if L.fast P A B then Some true else veqappr n false Γv A B.
Proof using Hag R Rg. cbn [drbody]. folds. agree. sim3 idtac.
Qed.

Lemma t_telescope (Γv : list L.value) (values : list L.value) (tel : Ast.Env.context) (inj : injector) (j : nat) (xs ys : list L.value) :
  interp top r (drbody O universes oracle gm Pt (Dtelescope Γv values tel inj j xs ys)) =
  vtelescope (S n) Γv values tel (injector_sem inj) j xs ys.
Proof using Hag R Rg. rewrite vtelescope_S. cbn [drbody]. folds. agree. sim3 idtac. Qed.

Lemma t_eqappr (rec : bool) (Γv : list L.value) (v1 v2 : L.value) :
  interp top r (drbody O universes oracle gm Pt (Deqappr rec Γv v1 v2)) =
    let* (w1, hK1) := vreduce n Γv false v1 in
    let* (w2, hK2) := vreduce n Γv false v2 in
    veqwhnf n rec Γv w1 w2 hK1 hK2.
Proof using Hag R Rg. cbn [drbody]. folds. agree. sim3 idtac.
Qed.

Lemma t_eqwhnf (rec : bool) (Γv : list L.value) (w1 w2 : L.value) (hK1 hK2 : vview) :
  interp top r (drbody O universes oracle gm Pt (Deqwhnf rec Γv w1 w2 hK1 hK2)) =
    let left _ := match L.unfold1 n P w1 with
      | Some (Some w1') => Some (Some (let* (w1'', hK1'') := vreduce n Γv false w1' in veqwhnf n rec Γv w1'' w2 hK1'' hK2))
      | Some None => Some None
      | None => None end in
    let right _ := match L.unfold1 n P w2 with
      | Some (Some w2') => Some (Some (let* (w2'', hK2'') := vreduce n Γv false w2' in veqwhnf n rec Γv w1 w2'' hK1 hK2''))
      | Some None => Some None
      | None => None end in
    (* WP-KP item 3b / ARCH-S: the two views, taken once by [vreduce] and
       passed down (the kernel's [eqappr] receives [appr1]/[appr2]) *)
    match vflex (fst hK1), vflex (fst hK2) with
    | Some k1, Some k2 =>
      let unfold_one _ :=
        match (if oracle k1 k2 then left tt else right tt) with
        | Some (Some r) => r
        | Some None => match (if oracle k1 k2 then right tt else left tt) with
          | Some (Some r) => r
          | Some None => vneutral n Γv w1 w2 hK1 hK2
          | None => None
          end
        | None => None
        end in
      if vkey_same w1 w2 k1 k2 then
        match vneutral n Γv w1 w2 hK1 hK2 with Some true => Some true | _ => unfold_one tt end
      else unfold_one tt
    | Some _, None =>
      match left tt with
      | Some (Some r) => r
      | Some None => if rec && vctor hK2 then veta (vtelescope n) Γv false w2 w1 hK2 else vreject (vqnode n Γv) hK1 hK2 (Some false)
      | None => None end
    | None, Some _ =>
      match right tt with
      | Some (Some r) => r
      | Some None => if rec && vctor hK1 then veta (vtelescope n) Γv true w1 w2 hK1 else vreject (vqnode n Γv) hK1 hK2 (Some false)
      | None => None end
    | None, None => vrigid n rec Γv w1 w2 hK1 hK2
    end.
Proof using Hag R Rg. cbn [drbody]. folds. agree. sim3 ltac:(rewrite ?veta_sim, ?vreject_sim).
  all: unfold vreject; folds; agree; reqs; reflexivity.
Qed.

Lemma t_rigid (rec : bool) (Γv : list L.value) (w1 w2 : L.value) (hK1 hK2 : vview) :
  interp top r (drbody O universes oracle gm Pt (Drigid rec Γv w1 w2 hK1 hK2)) =
    match hK1, hK2 with
    | (HSort s1, []), (HSort s2, []) => universes.(template_sort_compare) s1 s2
    | (HProd na dom cod, []), (HProd na' dom' cod', []) =>
      if eqb na.(binder_relevance) na'.(binder_relevance) then
        vtypes n Γv dom dom' &&?
        (let x := L.fresh P #|Γv| in
         let* c1 := L.apply n P cod [x] in
         let* c2 := L.apply n P cod' [x] in
         vtypes n (dom :: Γv) c1 c2)
      else Some false
    | _, _ =>
      (* WP-U7f3b D1: a constructor against a non-constructor rigid head *)
      if rec && xorb (vctor hK1) (vctor hK2) then
        (if vctor hK1 then veta (vtelescope n) Γv true w1 w2 hK1 else veta (vtelescope n) Γv false w2 w1 hK2)
      else vneutral n Γv w1 w2 hK1 hK2
    end.
Proof using Hag R Rg. cbn [drbody]. folds. agree. sim3 ltac:(rewrite ?veta_sim).
Qed.

Lemma t_neutral (Γv : list L.value) (w1 w2 : L.value) (hK1 hK2 : vview) :
  interp top r (drbody O universes oracle gm Pt (Dneutral Γv w1 w2 hK1 hK2)) =
    (* ARCH-S: [w1] is a weak head ([is_whnf]); [vframes] plugs its head
       into the frames walked ([plug_prefix_holds], VL5', which reads the
       frames of a weak head) without re-taking it; [hK1], [hK2]: the views
       of [w1], [w2] *)
    vreject (vqnode n Γv) hK1 hK2 match hK1, hK2 with
    | (HLevel l, K1), (HLevel l', K2) =>
      if Nat.eqb l l' then
        let* ty := level_type Γv l in
        vframes n Γv n w1 [] K1 ty (L.head P w1) (vnorm K1) (vnorm K2)
      else Some false
    | (HConst c u, K1), (HConst c' u', K2) =>
      if (if vsame w1 w2 then true else eqb c c') then
        universes.(template_instance_compare) u u' &&?
        (let* (_, d) := L.decl_of P w1 in
         match d with
         | Ast.Env.ConstantDecl _ =>
           let* ty := L.dinject P (DConstTy w1) 0 #|Γv| [] in
           (* the spine's value starts at the head value (kernel: the
              `FFlex (ConstKey _)` fconstr itself), as for a fixpoint *)
           vframes n Γv n w1 [] K1 ty (L.head P w1) (vnorm K1) (vnorm K2)
         | _ => None
         end)
      else Some false
    | (HInd i u, K1), (HInd i' u', K2) =>
      if (if vsame w1 w2 then true else eqb i i') then
        universes.(template_instance_compare) u u' &&?
        (let* tel := L.tele P (DInd w1) in
         let* a1 := vsplit_args (vnorm K1) in
         let* a2 := vsplit_args (vnorm K2) in
         vtelescope n Γv [] tel (L.dinject P (DInd w1)) 0 a1 a2)
      else Some false
    | (HConstruct i k u, K1), (HConstruct i' k' u', K2) =>
      if (if vsame w1 w2 then true else eqb i i' && Nat.eqb k k') then
        universes.(template_instance_compare) u u' &&?
        (let* tel := L.tele P (DCtor w1) in
         let* a1 := vsplit_args (vnorm K1) in
         let* a2 := vsplit_args (vnorm K2) in
         vtelescope n Γv [] tel (L.dinject P (DCtor w1)) 0 a1 a2)
      else Some false
    | (HSort s1, []), (HSort s2, []) => universes.(template_sort_compare) s1 s2
    | (HFix m1 i1, K1), (HFix m2 i2, K2) | (HCoFix m1 i1, K1), (HCoFix m2 i2, K2) =>
      if Nat.eqb i1 i2 then
        vblock n Γv m1 m2 &&?
        (let* d := nth_error m1 i1 in
         let '(_, ty, _, _) := d in
         vframes n Γv n w1 [] K1 ty (L.head P w1) (vnorm K1) (vnorm K2))
      else Some false
    | (HCase ci u pars (Some inv) pn pred c brs, K1), (HCase ci' u' pars' (Some inv') _ pred' c' brs', K2) =>
      vcase_step (vtelescope n) (vcompare n) (vtypes n) (vframes n) n Γv
        ci u pars inv pn pred c brs ci' u' pars' inv' pred' c' brs' n w1 K1 K2
    | _, _ => Some false
      (* WP-V5: mismatched heads (kept by [vreject] only on plain views: a
         case head, a case head without stored indices, a fixpoint frame
         answer [None]) *)
    end.
Proof using Hag R Rg. cbn [drbody]. folds. agree. sim3 ltac:(try (erewrite vcase_step_sim by pl_tac); frw; rewrite ?vreject_sim).
Qed.

Lemma t_block (Γv : list L.value) (m1 m2 : list (aname * L.value * nat * L.value)) :
  interp top r (drbody O universes oracle gm Pt (Dblock Γv m1 m2)) =
    let fix types (ds es : list (aname * L.value * nat * L.value)) : option bool :=
      match ds, es with
      | [], [] => Some true
      | (na, ty, r, _) :: ds, (na', ty', r', _) :: es =>
        if Nat.eqb r r' && eqb na.(binder_relevance) na'.(binder_relevance) then
          vtypes n Γv ty ty' &&? types ds es
        else Some false
      | _, _ => Some false
      end in
    let xs := map (fun i => L.fresh P (#|Γv| + i)) (seq 0 #|m1|) in
    let Γv' := List.rev (map (fun '(_, ty, _, _) => ty) m1) ++ Γv in
    let fix bodies (ds es : list (aname * L.value * nat * L.value)) : option bool :=
      match ds, es with
      | [], [] => Some true
      | (na, ty, _, b) :: ds, (_, _, _, b') :: es =>
        let* v1 := L.apply n P b xs in
        let* v2 := L.apply n P b' xs in
        vcompare n Γv' ty (template_relevance_sort na.(binder_relevance)) v1 v2 &&? bodies ds es
      | _, _ => Some false
      end in
    types m1 m2 &&? bodies m1 m2.
Proof using Hag R Rg. transitivity (template_and (vblock_types_f (vtypes n) Γv m1 m2)
    (fun _ => vblock_bodies_f (vcompare n) (fun b xs => L.apply n P b xs)
       (List.rev (map (fun '(_, ty, _, _) => ty) m1) ++ Γv) (map (fun i => L.fresh P (#|Γv| + i)) (seq 0 #|m1|)) m1 m2)); [|reflexivity].
  cbn [drbody]. agree. unfold andT. rewrite interp_bind, vblock_types_sim.
  destruct vblock_types_f as [[]|]; cbn [interp template_and]; [rewrite vblock_bodies_sim| |]; reflexivity.
Qed.

Lemma t_frames (Γv : list L.value) (m : nat) (w : L.value) (Kw Kr : list (vframe L.value)) (ty cur : L.value) (K1 K2 : list (vframe L.value)) (pl : list (Thunk.Thunk.thunk (option tvalue))) : plugs_ok m w (Kw ++ Kr) pl ->
  interp top r (drbody O universes oracle gm Pt (Dframes Γv w Kw Kr ty cur K1 K2 pl)) =
    match K1, K2 with
    | [], [] => Some true
    | FApp xs :: K1, FApp ys :: K2 =>
      if Nat.eqb #|xs| #|ys| then
        match vargs n Γv ty cur xs ys with
        | Some (Some (ty', cur')) =>
          let '(Ks, Kr') := vapp_run Kr in vframes n Γv m w (Kw ++ Ks) Kr' ty' cur' K1 K2
        | Some None => Some false
        | None => None
        end
      else Some false
    | FProj p :: K1, FProj q :: K2 =>
      if eqb p q then
        let* (ty', hty) := vreduce n Γv true ty in
        match hty with
        | (HInd i u, K) =>
          let* args := vsplit_args (vnorm K) in
          let* (md, id) := vdecl_ind ty' i in
          let* pd := nth_error id.(Ast.Env.ind_projs) p.(proj_arg) in
          let* pty := L.dinject P (DProjTy ty' p.(proj_arg)) 0 #|Γv|
                        (cur :: List.rev (firstn p.(proj_npars) args)) in
          let* cur' := L.inject P #|Γv| [cur] (Ast.tProj p (Ast.tRel 0)) in
          vframes n Γv m w (Kw ++ firstn 1 Kr) (skipn 1 Kr) pty cur' K1 K2
        | _ => None
        end
      else Some false
    | FCase ci u pars (Some inv) pn pred brs :: K1, FCase ci' u' pars' (Some inv') _ pred' brs' :: K2 =>
      vcase_frame (vtelescope n) (vcompare n) (vtypes n) (vframes n) n Γv m w Kw Kr cur
        ci u pars inv pn pred brs ci' u' pars' inv' pred' brs' K1 K2
    | [], _ :: _ | _ :: _, [] => Some false
    | F :: _, G :: _ =>
      if vplain_frame vinductive F && vplain_frame vinductive G && negb (Nat.eqb (vframe_kind F) (vframe_kind G))
      then Some false else None
      (* WP-V5: spines of different lengths or frames of different kinds
         are rejected ([vreject] keeps it on plain views only).
         LIMIT: fixpoint frames ([FFix fixapp]: the type of [tApp f x] needs
         a value of the type of [fixapp], which neither the frame nor
         [frames_of] provides — the application's domain and codomain are
         the derivation's annotations; obtaining it means inferring the type
         of [fixapp]'s own spine, a typed walk of its arguments the kernel's
         untyped `convert_stacks` never does); case frames without stored
         indices; mismatched frames *)
    end.
Proof using Hag R Rg. intros H. cbn [drbody]. folds. agree. sim3 ltac:(try (erewrite vcase_frame_sim by pl_tac); frw).
Qed.

Lemma t_args (Γv : list L.value) (ty cur : L.value) (xs ys : list L.value) :
  interp top r (drbody O universes oracle gm Pt (Dargs Γv ty cur xs ys)) =
    match xs, ys with
    | [], [] => Some (Some (ty, cur))
    | x :: xs, y :: ys =>
      let* (ty', hty) := vreduce n Γv true ty in
      match hty with
      | (HProd na dom cod, []) =>
        match vcompare n Γv dom (template_relevance_sort na.(binder_relevance)) x y with
        | Some true =>
          let* ty2 := L.apply n P cod [x] in
          let* cur2 := L.apply n P cur [x] in
          vargs n Γv ty2 cur2 xs ys
        | Some false => Some None
        | None => None
        end
      | _ => None
      end
    | _, _ => Some None
    end.
Proof using Hag R Rg. cbn [drbody]. folds. agree. sim3 idtac.
Qed.

End N.
End SimCtx.

(** ** F2: the rows' equations

    At [O_L] and the rows' own call table ([rB n]: the derived fuel at depth
    [n], the foreign calls at [n]), [Rsim] holds at every depth ([RsimL]),
    so the [t_*] lemmas give each row's [_S] equation, whose right-hand side
    is the row's old fixpoint clause (as stated by [t_*]). *)
Definition tB : forall c : ecall, eresult c := fun x => rcast (bembed (bij_sem P)) (bembed_H (bij_sem P)) (bbot (bembed (bij_sem P) x)).
Definition rB (n : nat) : forall c : ecall, eresult c :=
  fun x => rcast (bembed (bij_sem P)) (bembed_H (bij_sem P)) (rtab bown (bext (rLx universes oracle P)) (DrFuel.dr_fuel (O_L P) (bij_sem P) (rLx universes oracle P) universes oracle n) n (bembed (bij_sem P) x)).

Lemma dr_unf n c : DrFuel.dr_fuel (O_L P) (bij_sem P) (rLx universes oracle P) universes oracle (S n) (BD c) = interp tB (rB n) (drbody (O_L P) universes oracle true Pt0 c).
Proof. rewrite DrFuel.dr_fuel_S. cbn [dr_body]. rewrite interp_lmap. reflexivity. Qed.

Lemma opsL : ops_ok (O_L P) Pt0 tB.
Proof. constructor; reflexivity. Qed.

Lemma RgL n Γv A B : interp tB (rB n) (guardT (O_L P) universes oracle true Pt0 Γv A B) = G.guard universes oracle P n Γv A B.
Proof. reflexivity. Qed.

Lemma plugs_of_ok m w Kf : plugs_ok m w Kf (plugs_of m w Kf).
Proof.
  intros i Hi. eexists; split; [unfold plugs_of; apply nth_error_map_seq; exact (proj2 (Nat.lt_succ_r _ _) Hi)|].
  rewrite Thunk.Thunk.force_delay. reflexivity.
Qed.

Lemma RsimL n : Rsim Pt0 true n (rB n).
Proof.
  induction n as [|n IH]; constructor; try (intros; reflexivity);
    intros Γv w Kw Kr ty cur K1 K2 pl m H.
  - change (DrFuel.dr_fuel (O_L P) (bij_sem P) (rLx universes oracle P) universes oracle 0 (BD (Dframes Γv w Kw Kr ty cur K1 K2 pl)) =
      DrFuel.dr_fuel (O_L P) (bij_sem P) (rLx universes oracle P) universes oracle 0 (BD (Dframes Γv w Kw Kr ty cur K1 K2 (plugs_of m w (Kw ++ Kr))))).
    rewrite !DrFuel.dr_fuel_0. reflexivity.
  - change (DrFuel.dr_fuel (O_L P) (bij_sem P) (rLx universes oracle P) universes oracle (S n) (BD (Dframes Γv w Kw Kr ty cur K1 K2 pl)) =
      DrFuel.dr_fuel (O_L P) (bij_sem P) (rLx universes oracle P) universes oracle (S n) (BD (Dframes Γv w Kw Kr ty cur K1 K2 (plugs_of m w (Kw ++ Kr))))).
    rewrite !dr_unf.
    rewrite (t_frames (O_L P) Pt0 true tB opsL n (rB n) IH (RgL n) Γv m w Kw Kr ty cur K1 K2 pl H).
    rewrite (t_frames (O_L P) Pt0 true tB opsL n (rB n) IH (RgL n) Γv m w Kw Kr ty cur K1 K2 _ (plugs_of_ok m w (Kw ++ Kr))).
    reflexivity.
Qed.

(** The [_0] equations. *)
Lemma vreduce_0 (Γv : list L.value) (delta : bool) (v : L.value) : vreduce 0 Γv delta v = None.
Proof. unfold vreduce. rewrite DrFuel.dr_fuel_0. reflexivity. Qed.
Lemma vquot_0 (Γv : list L.value) (w : L.value) (hK : vview) : vquot 0 Γv w hK = None.
Proof. unfold vquot. rewrite DrFuel.dr_fuel_0. reflexivity. Qed.
Lemma vqnode_0 (Γv : list L.value) (a : L.value) : vqnode 0 Γv a = None.
Proof. unfold vqnode. rewrite DrFuel.dr_fuel_0. reflexivity. Qed.
Lemma vsingleton_0 (Γv : list L.value) (delta : bool) (w : L.value) (hK : vview) : vsingleton 0 Γv delta w hK = None.
Proof. unfold vsingleton. rewrite DrFuel.dr_fuel_0. reflexivity. Qed.
Lemma vcompare_0 (Γv : list L.value) (A : L.value) (s : sort) (v1 v2 : L.value) : vcompare 0 Γv A s v1 v2 = None.
Proof. unfold vcompare. rewrite DrFuel.dr_fuel_0. reflexivity. Qed.
Lemma vtypes_0 (Γv : list L.value) (A B : L.value) : vtypes 0 Γv A B = None.
Proof. unfold vtypes. rewrite DrFuel.dr_fuel_0. reflexivity. Qed.
Lemma vtelescope_0 (Γv : list L.value) (values : list L.value) (tel : Ast.Env.context) (inj : nat -> nat -> list L.value -> option L.value) (j : nat) (xs ys : list L.value) : vtelescope 0 Γv values tel inj j xs ys = None.
Proof. unfold vtelescope. rewrite DrFuel.dr_fuel_0. reflexivity. Qed.
Lemma veqappr_0 (rec : bool) (Γv : list L.value) (v1 v2 : L.value) : veqappr 0 rec Γv v1 v2 = None.
Proof. unfold veqappr. rewrite DrFuel.dr_fuel_0. reflexivity. Qed.
Lemma veqwhnf_0 (rec : bool) (Γv : list L.value) (w1 w2 : L.value) (hK1 hK2 : vview) : veqwhnf 0 rec Γv w1 w2 hK1 hK2 = None.
Proof. unfold veqwhnf. rewrite DrFuel.dr_fuel_0. reflexivity. Qed.
Lemma vrigid_0 (rec : bool) (Γv : list L.value) (w1 w2 : L.value) (hK1 hK2 : vview) : vrigid 0 rec Γv w1 w2 hK1 hK2 = None.
Proof. unfold vrigid. rewrite DrFuel.dr_fuel_0. reflexivity. Qed.
Lemma vneutral_0 (Γv : list L.value) (w1 w2 : L.value) (hK1 hK2 : vview) : vneutral 0 Γv w1 w2 hK1 hK2 = None.
Proof. unfold vneutral. rewrite DrFuel.dr_fuel_0. reflexivity. Qed.
Lemma vblock_0 (Γv : list L.value) (m1 m2 : list (aname * L.value * nat * L.value)) : vblock 0 Γv m1 m2 = None.
Proof. unfold vblock. rewrite DrFuel.dr_fuel_0. reflexivity. Qed.
Lemma vframes_0 (Γv : list L.value) (m : nat) (w : L.value) (Kw Kr : list (vframe L.value)) (ty cur : L.value) (K1 K2 : list (vframe L.value)) : vframes 0 Γv m w Kw Kr ty cur K1 K2 = None.
Proof. unfold vframes. rewrite DrFuel.dr_fuel_0. reflexivity. Qed.
Lemma vargs_0 (Γv : list L.value) (ty cur : L.value) (xs ys : list L.value) : vargs 0 Γv ty cur xs ys = None.
Proof. unfold vargs. rewrite DrFuel.dr_fuel_0. reflexivity. Qed.

(** The [_S] equations: the right-hand side is the row's old clause (the
    statement of [t_*] at [n]); [vtelescope_S] is above. *)
Definition vreduce_S n (Γv : list L.value) (delta : bool) (v : L.value) : vreduce (S n) Γv delta v = _ :=
  eq_trans (dr_unf n (Dreduce Γv delta v)) (t_reduce (O_L P) Pt0 true tB opsL n (rB n) (RsimL n) (RgL n) Γv delta v).
Definition vquot_S n (Γv : list L.value) (w : L.value) (hK : vview) : vquot (S n) Γv w hK = _ :=
  eq_trans (dr_unf n (Dquot Γv w hK)) (t_quot (O_L P) Pt0 true tB opsL n (rB n) (RsimL n) (RgL n) Γv w hK).
Definition vqnode_S n (Γv : list L.value) (a : L.value) : vqnode (S n) Γv a = _ :=
  eq_trans (dr_unf n (Dqnode Γv a)) (t_qnode (O_L P) Pt0 true tB opsL n (rB n) (RsimL n) (RgL n) Γv a).
Definition vsingleton_S n (Γv : list L.value) (delta : bool) (w : L.value) (hK : vview) : vsingleton (S n) Γv delta w hK = _ :=
  eq_trans (dr_unf n (Dsingleton Γv delta w hK)) (t_singleton (O_L P) Pt0 true tB opsL n (rB n) (RsimL n) (RgL n) Γv delta w hK).
Definition vcompare_S n (Γv : list L.value) (A : L.value) (s : sort) (v1 v2 : L.value) : vcompare (S n) Γv A s v1 v2 = _ :=
  eq_trans (dr_unf n (Dcompare Γv A s v1 v2)) (t_compare (O_L P) Pt0 true tB opsL n (rB n) (RsimL n) (RgL n) Γv A s v1 v2).
Definition vtypes_S n (Γv : list L.value) (A B : L.value) : vtypes (S n) Γv A B = _ :=
  eq_trans (dr_unf n (Dtypes Γv A B)) (t_types (O_L P) Pt0 true tB opsL n (rB n) (RsimL n) (RgL n) Γv A B).
Definition veqappr_S n (rec : bool) (Γv : list L.value) (v1 v2 : L.value) : veqappr (S n) rec Γv v1 v2 = _ :=
  eq_trans (dr_unf n (Deqappr rec Γv v1 v2)) (t_eqappr (O_L P) Pt0 true tB opsL n (rB n) (RsimL n) (RgL n) rec Γv v1 v2).
Definition veqwhnf_S n (rec : bool) (Γv : list L.value) (w1 w2 : L.value) (hK1 hK2 : vview) : veqwhnf (S n) rec Γv w1 w2 hK1 hK2 = _ :=
  eq_trans (dr_unf n (Deqwhnf rec Γv w1 w2 hK1 hK2)) (t_eqwhnf (O_L P) Pt0 true tB opsL n (rB n) (RsimL n) (RgL n) rec Γv w1 w2 hK1 hK2).
Definition vrigid_S n (rec : bool) (Γv : list L.value) (w1 w2 : L.value) (hK1 hK2 : vview) : vrigid (S n) rec Γv w1 w2 hK1 hK2 = _ :=
  eq_trans (dr_unf n (Drigid rec Γv w1 w2 hK1 hK2)) (t_rigid (O_L P) Pt0 true tB opsL n (rB n) (RsimL n) (RgL n) rec Γv w1 w2 hK1 hK2).
Definition vneutral_S n (Γv : list L.value) (w1 w2 : L.value) (hK1 hK2 : vview) : vneutral (S n) Γv w1 w2 hK1 hK2 = _ :=
  eq_trans (dr_unf n (Dneutral Γv w1 w2 hK1 hK2)) (t_neutral (O_L P) Pt0 true tB opsL n (rB n) (RsimL n) (RgL n) Γv w1 w2 hK1 hK2).
Definition vblock_S n (Γv : list L.value) (m1 m2 : list (aname * L.value * nat * L.value)) : vblock (S n) Γv m1 m2 = _ :=
  eq_trans (dr_unf n (Dblock Γv m1 m2)) (t_block (O_L P) Pt0 true tB opsL n (rB n) (RsimL n) (RgL n) Γv m1 m2).
Definition vframes_S n (Γv : list L.value) (m : nat) (w : L.value) (Kw Kr : list (vframe L.value)) (ty cur : L.value) (K1 K2 : list (vframe L.value)) : vframes (S n) Γv m w Kw Kr ty cur K1 K2 = _ :=
  eq_trans (dr_unf n (Dframes Γv w Kw Kr ty cur K1 K2 (plugs_of m w (Kw ++ Kr))))
    (t_frames (O_L P) Pt0 true tB opsL n (rB n) (RsimL n) (RgL n) Γv m w Kw Kr ty cur K1 K2 _ (plugs_of_ok m w (Kw ++ Kr))).
Definition vargs_S n (Γv : list L.value) (ty cur : L.value) (xs ys : list L.value) : vargs (S n) Γv ty cur xs ys = _ :=
  eq_trans (dr_unf n (Dargs Γv ty cur xs ys)) (t_args (O_L P) Pt0 true tB opsL n (rB n) (RsimL n) (RgL n) Γv ty cur xs ys).

(** ** The rows' tie to any fuelled reading of the body (used by
    [ValueDriverTreeEq]): a call table [r'] that answers the ops at [S n]
    and every row call by the body over [r], where [r] simulates the rows
    at [n], simulates them at [S n]; at depth [0] the rows are [None]. *)
Lemma Rsim_0 Pt gm (r : forall c : ecall, eresult c)
  (Hw : forall v, r (Cwhnf Pt v) = L.whnf 0 P v) (Ha : forall v vs, r (Capply Pt v vs) = L.apply 0 P v vs)
  (Hu : forall v, r (Cunfold1 Pt v) = L.unfold1 0 P v) (Hp : forall K h, r (Cplug Pt K h) = L.plug 0 P K h)
  (Hd : forall c, r (Cdr universes oracle gm Pt c) = drbot c) :
  Rsim Pt gm 0 r.
Proof.
  constructor; intros; first [apply Hw | apply Ha | apply Hu | apply Hp | rewrite Hd; symmetry].
  - apply vreduce_0.
  - apply vquot_0.
  - apply vsingleton_0.
  - apply vqnode_0.
  - apply vcompare_0.
  - apply vtypes_0.
  - apply vtelescope_0.
  - apply veqappr_0.
  - apply veqwhnf_0.
  - apply vrigid_0.
  - apply vneutral_0.
  - apply vblock_0.
  - apply vframes_0.
  - apply vargs_0.
Qed.

Lemma Rsim_step O Pt gm top n (r r' : forall c : ecall, eresult c) (Hag : ops_ok O Pt top) (R : Rsim Pt gm n r)
  (Rg : forall Γv A B, interp top r (guardT O universes oracle gm Pt Γv A B) = G.guard universes oracle P n Γv A B)
  (Hw : forall v, r' (Cwhnf Pt v) = L.whnf (S n) P v) (Ha : forall v vs, r' (Capply Pt v vs) = L.apply (S n) P v vs)
  (Hu : forall v, r' (Cunfold1 Pt v) = L.unfold1 (S n) P v) (Hp : forall K h, r' (Cplug Pt K h) = L.plug (S n) P K h)
  (Hd : forall c, r' (Cdr universes oracle gm Pt c) = interp top r (drbody O universes oracle gm Pt c)) :
  Rsim Pt gm (S n) r'.
Proof.
  constructor; intros; first [apply Hw | apply Ha | apply Hu | apply Hp | rewrite Hd].
  - rewrite (t_reduce O Pt gm top Hag n r R Rg). symmetry. apply vreduce_S.
  - rewrite (t_quot O Pt gm top Hag n r R Rg). symmetry. apply vquot_S.
  - rewrite (t_singleton O Pt gm top Hag n r R Rg). symmetry. apply vsingleton_S.
  - rewrite (t_qnode O Pt gm top Hag n r R Rg). symmetry. apply vqnode_S.
  - rewrite (t_compare O Pt gm top Hag n r R Rg). symmetry. apply vcompare_S.
  - rewrite (t_types O Pt gm top Hag n r R Rg). symmetry. apply vtypes_S.
  - apply (t_telescope O Pt gm top Hag n r R Rg).
  - rewrite (t_eqappr O Pt gm top Hag n r R Rg). symmetry. apply veqappr_S.
  - rewrite (t_eqwhnf O Pt gm top Hag n r R Rg). symmetry. apply veqwhnf_S.
  - rewrite (t_rigid O Pt gm top Hag n r R Rg). symmetry. apply vrigid_S.
  - rewrite (t_neutral O Pt gm top Hag n r R Rg). symmetry. apply vneutral_S.
  - rewrite (t_block O Pt gm top Hag n r R Rg). symmetry. apply vblock_S.
  - rewrite (t_frames O Pt gm top Hag n r R Rg _ _ _ _ _ _ _ _ _ _ H). symmetry. apply vframes_S.
  - rewrite (t_args O Pt gm top Hag n r R Rg). symmetry. apply vargs_S.
Qed.



(** The entry point: the term-level fast test, proof irrelevance, ONE
    load of the problem (the type, both sides and the context's types, at
    depth [#|Γ|]: [value_goals], as the prototype), then [vcompare]. *)
Definition value_goals (Γ : Ast.Env.context) (A t u : Ast.term) : list Ast.term :=
  A :: t :: u :: mapi (fun j d => Ast.lift (S j) 0 d.(TemplateBasicAst.decl_type)) Γ.
End Driver.

(** Unfolding the rows once (consumers that used to [simpl] through the
    fixpoint): the [_0] and [_S] equations. *)
Ltac vrows := rewrite ?vreduce_0, ?vquot_0, ?vsingleton_0, ?vqnode_0, ?vcompare_0, ?vtypes_0, ?vtelescope_0, ?veqappr_0, ?veqwhnf_0, ?vrigid_0, ?vneutral_0, ?vblock_0, ?vframes_0, ?vargs_0, ?vreduce_S, ?vquot_S, ?vsingleton_S, ?vqnode_S, ?vcompare_S, ?vtypes_S, ?vtelescope_S, ?veqappr_S, ?veqwhnf_S, ?vrigid_S, ?vneutral_S, ?vblock_S, ?vframes_S, ?vargs_S.
Ltac vrows_in H := rewrite ?vreduce_0, ?vquot_0, ?vsingleton_0, ?vqnode_0, ?vcompare_0, ?vtypes_0, ?vtelescope_0, ?veqappr_0, ?veqwhnf_0, ?vrigid_0, ?vneutral_0, ?vblock_0, ?vframes_0, ?vargs_0, ?vreduce_S, ?vquot_S, ?vsingleton_S, ?vqnode_S, ?vcompare_S, ?vtypes_S, ?vtelescope_S, ?veqappr_S, ?veqwhnf_S, ?vrigid_S, ?vneutral_S, ?vblock_S, ?vframes_S, ?vargs_S in H.

Definition value_compare (declarations : Ast.Env.global_declarations)
  (universes : template_universe_comparison) (oracle : kername + nat -> kername + nat -> bool)
  (fuel : nat) (Γ : Ast.Env.context) (A : Ast.term) (s : sort) (t u : Ast.term) : option bool :=
  if TemplateSyntacticComparison.template_syntax_equal fuel t u then Some true else
  if Sort.is_sprop s then Some true else
  match L.load fuel declarations Γ (value_goals Γ A t u) with
  | Some (P, vA :: vt :: vu :: hyps) => vcompare universes oracle P fuel hyps vA s vt vu
  | _ => None
  end.

End ValueDriverBlock.

(** The two guards of §2.6 D2.  [VGuard0]: the cheapest sound test on
    values, the fast test ([fast_decode]), else [None] (LIMIT).  (The plan
    names [vsame]; [vsame] compares only the declaration handles of the two
    heads, not the arguments, so it is no conversion test.) *)
Module VGuard0 (L : VALUE_OPS) <: VGUARD L.
Definition guard (universes : template_universe_comparison) (oracle : kername + nat -> kername + nat -> bool)
  (P : L.prog) (n : nat) (Γv : list L.value) (A B : L.value) : option bool :=
  if L.fast P A B then Some true else None.
End VGuard0.

(** [VGuard1]: the types comparison of the block whose own guard is [VGuard0]. *)
Module VGuard1 (L : VALUE_OPS with Definition value := ILLazyMachine.tvalue) <: VGUARD L.
Module G0 := VGuard0 L.
Module D0 := ValueDriverBlock L G0.
Definition guard := D0.vtypes.
End VGuard1.
