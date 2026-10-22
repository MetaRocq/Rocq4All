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
  TemplateConversionVerdicts.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation
  TemplateConversionFoundations.TemplateConversionComparison
  TemplateConversionSimulations.TemplateConversionSimulation PCUICConversionCongruence
  TemplateConversionAgreements.TemplateConversionPositive
  TemplateConversionVerdicts.TemplateConversionWorkerPositive.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp.
From MetaRocq.Lazy Require Import EngineSpec ValueSpec.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.


Module ValueDriverBlock (L : VALUE_OPS).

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
  | Some (r, _), Some (r', _) => Nat.eqb r r'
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

(** C4: a case frame the driver plugs is on a let-free inductive (its
    parameters, indices and every constructor's fields; [plug_holds] and
    [plug_prefix_holds] ask [frames_letfree], v6.9). *)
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

(** A plain head: not an irrelevant case.  (A fixpoint head is plain:
    v6.12's [vo_fix] records [fix_lead_ok], so neither a δ-redex nor an
    irrelevant case hides at its recursive argument.) *)
Definition vplain_head (h : vhead L.value) (K : list (vframe L.value)) : bool :=
  match h with
  | HCase _ _ _ _ _ _ _ _ => false
  | _ => true
  end.

Definition vplain
  (ind : inductive -> option (Ast.Env.mutual_inductive_body * Ast.Env.one_inductive_body))
  (hK : vhead L.value * list (vframe L.value)) : bool :=
  vplain_head (fst hK) (snd hK) && forallb (vplain_frame ind) (snd hK).

(** WP-V5: a rejection stands only on two plain views. *)
Definition vreject (hK1 hK2 : vview) (r : option bool) : option bool :=
  match r with
  | Some false => if vplain vinductive hK1 && vplain vinductive hK2 then Some false else None
  | r => r
  end.

(** WP-V5: two frames of different kinds (none a LIMIT frame). *)
Definition vframe_kind (F : vframe L.value) : nat :=
  match F with FApp _ => 0 | FCase _ _ _ _ _ _ _ => 1 | FProj _ => 2 | FFix _ => 3 end.

Fixpoint vreduce (fuel : nat) (Γv : list L.value) (delta : bool) (v : L.value) {struct fuel} : option L.value :=
  match fuel with
  | 0 => None
  | S n =>
    let* w := L.whnf n P v in
    if delta then
      (* full weak head: one δ (or cofixpoint-under-projection) step at a
         time, until [unfold1] answers rigid *)
      match L.unfold1 n P w with
      | Some (Some w') => vreduce n Γv delta w'
      | Some None => Some w
      | None => None
      end
    else vsingleton n Γv w   (* the singleton step (plan §2.5) *)
  end

(** The singleton step on an irrelevant case with one constructor, one
    branch and elimination into any sort ([template_case_step]'s
    [Irrelevant] branch): the guard compares the motive at the stored
    indices and scrutinee with the branch's type under the branch's fields;
    if accepted, the branch at the field projections ([make_projections]),
    plugged under the frames, reduced again.  LIMIT: let-bound parameters,
    indices or fields answer [None], and so does a let-bearing case frame
    among the frames plugged (C4, [vframe_lets_ok]). *)
with vsingleton (fuel : nat) (Γv : list L.value) (w : L.value) {struct fuel} : option L.value :=
  match fuel with
  | 0 => None
  | S n =>
    (* the weak head again at this step's own fuel: [plug_holds] (VL5)
       reads the frames of a value that is its own weak head at the plug's
       fuel, and a weak head at a different fuel has only the same meaning
       ([whnf_mono]); on a forced value this is il2's [force_val] returning
       at once (the kernel's [whd_stack] is idempotent too) *)
    let* w0 := L.whnf n P w in
    match L.view P w0 with
    | (HCase ci u pars (Some inv) pn pred c [(names, b)], K) =>
      let* (md, id) := vinductive ci.(ci_ind) in
      match id.(Ast.Env.ind_relevance), id.(Ast.Env.ind_ctors), id.(Ast.Env.ind_kelim) with
      | Irrelevant, [cd], IntoAny =>
        if vno_lets md.(Ast.Env.ind_params) && vno_lets id.(Ast.Env.ind_indices)
           && vno_lets cd.(Ast.Env.cstr_args) then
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
          let* guard := vtypes n (tys ++ Γv) vl vr in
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
            (* C4: the frames plugged are let-free cases (VL5, v6.9) *)
            if forallb (vframe_lets_ok vinductive) K then
              let* r' := L.plug n P K r in
              vreduce n Γv false r'
            else None
          else Some w
        else None
      | _, _, _ => Some w
      end
    | _ => Some w
    end
  end

(** [ccnv] at a type ([template_compare_with] + [template_compare_step]). *)
with vcompare (fuel : nat) (Γv : list L.value) (A : L.value) (s : sort) (v1 v2 : L.value) {struct fuel}
  : option bool :=
  match fuel with
  | 0 => None
  | S n =>
    if L.fast P v1 v2 then Some true else
    if Sort.is_sprop s then Some true else
    let* A' := vreduce n Γv true A in
    (* WP-V5 LIMIT: no type-directed decision on a non-plain type (an
       irrelevant case head, which could still reduce to a product or a
       record type; a hidden recursive argument; an empty frame) *)
    let hA := L.view P A' in
    if negb (vplain vinductive hA) then None else
    match hA with
    | (HProd na dom cod, []) =>
      let x := L.fresh P #|Γv| in
      let* w1 := L.apply n P v1 [x] in
      let* w2 := L.apply n P v2 [x] in
      let* c := L.apply n P cod [x] in
      vcompare n (dom :: Γv) c s w1 w2
    | (HInd i u, K) =>
      let* (md, id) := vdecl_ind A' i in
      if template_eta_record id then
        let* tel := L.tele P (DRec A') in
        let* args := vsplit_args K in
        let* p1 := vprojs #|Γv| i md.(Ast.Env.ind_npars) #|id.(Ast.Env.ind_projs)| v1 in
        let* p2 := vprojs #|Γv| i md.(Ast.Env.ind_npars) #|id.(Ast.Env.ind_projs)| v2 in
        vtelescope n Γv [] tel (L.dinject P (DRec A')) 0 (args ++ p1) (args ++ p2)
      else veqappr n Γv v1 v2
    | _ => veqappr n Γv v1 v2
    end
  end

(** Types as types ([template_compare_types]): their type is a sort, so
    neither η nor record η applies. *)
with vtypes (fuel : nat) (Γv : list L.value) (A B : L.value) {struct fuel} : option bool :=
  match fuel with
  | 0 => None
  | S n => if L.fast P A B then Some true else veqappr n Γv A B
  end

(** [template_compare_telescope] on values: each argument at its
    declaration's type under the left values before it.  WP-KP item 2:
    the entries' values come from the injector [inj] at the entry's index
    [j] in the telescope walked from the start ([inj_of tel] = the old
    [inject] of the entry's term; the hot callers pass [dinject] of a
    declaration reference, the cached translation). *)
with vtelescope (fuel : nat) (Γv : list L.value) (values : list L.value) (tel : Ast.Env.context)
    (inj : nat -> nat -> list L.value -> option L.value) (j : nat)
    (xs ys : list L.value) {struct fuel} : option bool :=
  match fuel with
  | 0 => None
  | S n =>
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
    end
  end

(** [eqappr]: both sides at δ off (driver heads stepped), then [eqwhnf]. *)
with veqappr (fuel : nat) (Γv : list L.value) (v1 v2 : L.value) {struct fuel} : option bool :=
  match fuel with
  | 0 => None
  | S n =>
    let* w1 := vreduce n Γv false v1 in
    let* w2 := vreduce n Γv false v2 in
    veqwhnf n Γv w1 w2
  end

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
with veqwhnf (fuel : nat) (Γv : list L.value) (w1 w2 : L.value) {struct fuel} : option bool :=
  match fuel with
  | 0 => None
  | S n =>
    let left _ := match L.unfold1 n P w1 with
      | Some (Some w1') => Some (Some (let* w1'' := vreduce n Γv false w1' in veqwhnf n Γv w1'' w2))
      | Some None => Some None
      | None => None end in
    let right _ := match L.unfold1 n P w2 with
      | Some (Some w2') => Some (Some (let* w2'' := vreduce n Γv false w2' in veqwhnf n Γv w1 w2''))
      | Some None => Some None
      | None => None end in
    (* WP-KP item 3b: the two views taken once here and passed down
       (the kernel's [eqappr] receives [appr1]/[appr2]) *)
    let hK1 := L.view P w1 in
    let hK2 := L.view P w2 in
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
      match left tt with Some (Some r) => r | Some None => vreject hK1 hK2 (Some false) | None => None end
    | None, Some _ =>
      match right tt with Some (Some r) => r | Some None => vreject hK1 hK2 (Some false) | None => None end
    | None, None => vrigid n Γv w1 w2 hK1 hK2
    end
  end

(** [eqwhnf]'s rigid cases ([compare_heads]): sorts, products, else the
    neutral comparison. *)
with vrigid (fuel : nat) (Γv : list L.value) (w1 w2 : L.value) (hK1 hK2 : vview) {struct fuel} : option bool :=
  match fuel with
  | 0 => None
  | S n =>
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
    | _, _ => vneutral n Γv w1 w2 hK1 hK2
    end
  end

(** [convert_stacks]: the heads, then the frames from the head outwards,
    the arguments at the domains of the head's type.  Inductives and
    constructors are saturated nodes (PCUIC [tInd]/[tConstruct] carry their
    arguments): their arguments walk the declared telescope, as
    [cumul_Ind]/[cumul_Construct] compare them. *)
with vneutral (fuel : nat) (Γv : list L.value) (w1 w2 : L.value) (hK1 hK2 : vview) {struct fuel} : option bool :=
  match fuel with
  | 0 => None
  | S n =>
    (* the left side again at this step's own fuel, as [vsingleton] does:
       [vframes] plugs the left head into the frames walked
       ([plug_prefix_holds], VL5'), which reads the frames of a value that
       is its own weak head at the plug's fuel; on a forced value this is
       il2's [force_val] returning at once (the kernel's [whd_stack] is
       idempotent) *)
    let* w1 := L.whnf n P w1 in
    (* [hK1], [hK2]: the views of [w1], [w2]; the re-taken weak head of
       [w1] is [w1] itself ([whnf_fix]), so its view is [hK1] *)
    vreject hK1 hK2 match hK1, hK2 with
    | (HLevel l, K1), (HLevel l', K2) =>
      if Nat.eqb l l' then
        let* ty := level_type Γv l in
        let* cur := L.inject P #|Γv| [] (Ast.tRel (#|Γv| - 1 - l)) in
        vframes n Γv n w1 [] K1 ty cur (vnorm K1) (vnorm K2)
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
    end
  end

(** Two recursive blocks ([template_compare_recursive_block]): the types
    as types, then each body entered with [#|mfix|] fresh levels, at its
    type lifted over the block. *)
with vblock (fuel : nat) (Γv : list L.value) (m1 m2 : list (aname * L.value * nat * L.value)) {struct fuel}
  : option bool :=
  match fuel with
  | 0 => None
  | S n =>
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
    types m1 m2 &&? bodies m1 m2
  end

(** The frames of two neutral spines, from the head outwards; [ty] is the
    type of the spine so far and [cur] its value.  [w] is the left value
    whose (normalised) frames [K1] are walked, [Kw] its raw view frames
    walked so far and [Kr] the rest ([vnorm Kr = K1]); [m] the fuel at
    which [w] is its own weak head (the plug's, [vcase_frame]). *)
with vframes (fuel : nat) (Γv : list L.value) (m : nat) (w : L.value) (Kw Kr : list (vframe L.value))
    (ty cur : L.value) (K1 K2 : list (vframe L.value)) {struct fuel}
  : option bool :=
  match fuel with
  | 0 => None
  | S n =>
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
        let* ty' := vreduce n Γv true ty in
        match L.view P ty' with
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
    end
  end

(** The arguments of an application frame at the products of [ty]:
    [Some (Some (ty', cur'))] all convertible, with the type and value
    after them; [Some None] a pair is not. *)
with vargs (fuel : nat) (Γv : list L.value) (ty cur : L.value) (xs ys : list L.value) {struct fuel}
  : option (option (L.value * L.value)) :=
  match fuel with
  | 0 => None
  | S n =>
    match xs, ys with
    | [], [] => Some (Some (ty, cur))
    | x :: xs, y :: ys =>
      let* ty' := vreduce n Γv true ty in
      match L.view P ty' with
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
    end
  end.

(** The entry point: the term-level fast test, proof irrelevance, ONE
    load of the problem (the type, both sides and the context's types, at
    depth [#|Γ|]: [value_goals], as the prototype), then [vcompare]. *)
Definition value_goals (Γ : Ast.Env.context) (A t u : Ast.term) : list Ast.term :=
  A :: t :: u :: mapi (fun j d => Ast.lift (S j) 0 d.(TemplateBasicAst.decl_type)) Γ.
End Driver.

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
