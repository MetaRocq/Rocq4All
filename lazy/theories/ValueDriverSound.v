(* Distributed under the terms of the MIT license. *)
(** * WP-V4: soundness of the value-level conversion driver

    THE value-level driver: a functor over [ValueSpec.VALUE_ENGINE] (spec
    v6).  Part 1 is the invariant ("every value the driver holds is
    [holds] of a typed term at the driver's context") and its preservation
    by each engine operation the driver calls; Part 2 the block; Part 3
    the level facts, proved in [ValueDriverSound{A,B,C}.v] and assembled in
    [ValueDriverVerdict.v]. *)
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

(** ** Part 1 — the invariant and the operations

    Spec v6 states every clause under the instance's representation
    invariant [holds P Γ v t] (WP-V4's G1–G3 and WP-V2's G4/G5 are in the
    spec now); the driver's invariant is [holds] for every value it holds,
    and [vctx_ok] for its context of types. *)
Module ValueDriverSound (L : VALUE_ENGINE).

Section Invariant.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).

Let env : @L.spec_env cf Σ declarations := (wfΣ, (hInj, translated)).
Local Abbreviation origin := (@L.origin cf Σ declarations).
Local Abbreviation holds := (@L.holds cf Σ declarations).
Local Abbreviation holds_clos := (@L.holds_clos cf Σ declarations).

Lemma assumptions_vass na s A : assumptions [vass na s A].
Proof. constructor; [reflexivity|constructor]. Qed.

(** Weakening by one binder ([holds_lift]). *)
Lemma holds_lift1 P {Γ v t na s A}
  (held : holds P Γ v t) (wf : wf_local Σ (Γ ,, vass na s A)) :
  holds P (Γ ,, vass na s A) v (lift0 1 t).
Proof. exact (L.holds_lift env P Γ [vass na s A] v t held (assumptions_vass _ _ _) wf). Qed.

Lemma holds_decode P {Γ v t} (held : holds P Γ v t) : L.decode P #|Γ| v = Some (trans t).
Proof. exact (L.holds_means P Γ v t held). Qed.

(** A weak-head value: a fixed point of [whnf] (M2's premise of the view clauses). *)
Definition whnfd (P : L.prog) (v : L.value) : Prop := exists m, L.whnf m P v = Some v.

(** Transitivity of the conversion certificates the operations return. *)
Lemma value_trans_chain {Γ t u v A}
  (first : cumulSpec0 typing Σ Γ Conv t u A) (second : cumulSpec0 typing Σ Γ Conv u v A) :
  cumulSpec0 typing Σ Γ Conv t v A.
Proof.
  eapply cumul_Trans; [|exact first|exact second].
  exact (typing_closed_context (wfΣ := wfΣ) (cumul_typing wfΣ _ Conv _ _ _ first).1).
Qed.

Lemma origin_before {P Γ t u A v'}
  (first : cumulSpec0 typing Σ Γ Conv t u A) (rest : origin P Γ u A v') :
  origin P Γ t A v'.
Proof.
  destruct rest as [w [held converted]]. exists w. split; [exact held|].
  exact (value_trans_chain first converted).
Qed.

(** [whnf] keeps the invariant (VL1, its head shape dropped). *)
Lemma whnf_conv n P {Γ t A v v'}
  (typed : typing Σ Γ t A) (held : holds P Γ v t)
  (computed : L.whnf n P v = Some v') : ∥ origin P Γ t A v' ∥.
Proof.
  destruct (L.whnf_holds env n P Γ t A v v' typed held computed) as [[u [m [c _]]]].
  sq. exists u. exact (m, c).
Qed.

(** One [unfold1] step keeps the invariant. *)
Lemma unfold1_conv n P {Γ t A v v'}
  (typed : typing Σ Γ t A) (held : holds P Γ v t)
  (computed : L.unfold1 n P v = Some (Some v')) : ∥ origin P Γ t A v' ∥.
Proof.
  destruct (L.unfold1_holds env n P Γ t A v v' typed held computed) as [[u [m [c _]]]].
  sq. exists u. exact (m, c).
Qed.

(** [fresh]: the binder entered at depth [#|Γ|] is [tRel 0]. *)
Lemma holds_fresh P {Γ na s A v t}
  (held : holds P Γ v t) (wf : wf_local Σ (Γ ,, vass na s A)) :
  holds P (Γ ,, vass na s A) (L.fresh P #|Γ|) (tRel 0).
Proof. exact (L.fresh_holds P Γ na s A (L.holds_ctx P Γ v t held) wf). Qed.

(** η on a value: a function value applied to the fresh level of its
    depth means the η-expansion's body. *)
Lemma eta_apply n P {Γ na sa sb A B t s v w}
  (sorted : typing Σ Γ (tProd na sa sb A B) (tSort s))
  (typed : typing Σ Γ t (tProd na sa sb A B))
  (held : holds P Γ v t)
  (computed : L.apply n P v [L.fresh P #|Γ|] = Some w) :
  ∥ origin P (Γ ,, vass na sa A)
      (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 t) (tRel 0)) B w ∥.
Proof.
  destruct (eta_expansion_typing (sq wfΣ) (sq sorted) (sq typed)) as [body].
  pose proof (wf := typing_wf_local body).
  exact (L.apply_holds env n P (Γ ,, vass na sa A) (lift0 1 t)
    [mk_app_annot na sa sb (lift0 1 A) (lift 1 1 B) (tRel 0)] B v [L.fresh P #|Γ|] w
    body (holds_lift1 P held wf) ltac:(constructor; [exact (holds_fresh P held wf)|constructor]) computed).
Qed.

(** A closure of one binder entered at the fresh level ([closure_enter_holds]). *)
Lemma closure_fresh1 n P {Γ na s A c B T w}
  (clos : holds_clos P Γ c [vass na s A] B) (wf : wf_local Σ (Γ ,, vass na s A))
  (typed : typing Σ (Γ ,, vass na s A) B T)
  (computed : L.apply n P c [L.fresh P #|Γ|] = Some w) :
  ∥ origin P (Γ ,, vass na s A) B T w ∥.
Proof.
  assert (args : L.fresh_args P #|Γ| [vass na s A] = [L.fresh P #|Γ|]).
  { unfold L.fresh_args. cbn. now rw Nat.add_0_r. }
  rw -args in computed.
  exact (L.closure_enter_holds env n P Γ [vass na s A] c B T w clos (assumptions_vass _ _ _) wf typed computed).
Qed.

(** The conversion certificates compose: a step on each side and a
    conversion of the results (at any type of the left result). *)
Lemma conv_chain {Γ t t' u u' T U T'}
  (lt : cumulSpec0 typing Σ Γ Conv t t' T) (ru : cumulSpec0 typing Σ Γ Conv u u' U)
  (mid : cumulSpec0 typing Σ Γ Conv t' u' T') : cumulSpec0 typing Σ Γ Conv t u T.
Proof.
  pose proof (t'T := (cumul_typing wfΣ _ Conv _ _ _ lt).2).
  pose proof (midT := conv_retarget (wfΣ := wfΣ) mid t'T).
  pose proof (u'T := (cumul_typing wfΣ _ Conv _ _ _ midT).2).
  pose proof (back := conv_retarget (wfΣ := wfΣ) (cumul_Sym _ _ _ Conv _ _ _ ru) u'T).
  exact (value_trans_chain lt (value_trans_chain midT back)).
Qed.

(** [env_lets] grows by an assumption (its value is not constrained). *)
Lemma env_lets_vass P d Δ vals x na s A :
  L.env_lets P d Δ vals -> L.env_lets P d (Δ ,, vass na s A) (x :: vals).
Proof.
  intros h i decl b hn hb. destruct i as [|i].
  - cbn in hn. injection hn as <-. discriminate hb.
  - exact (h i decl b hn hb).
Qed.

Lemma env_lets_nil P d vals : L.env_lets P d [] vals.
Proof. intros [|i] decl b hn; discriminate hn. Qed.

Lemma env_lets_vdef P d Δ vals bv na s b A :
  L.env_lets P d Δ vals -> L.inject P d vals (trans b) = Some bv ->
  L.env_lets P d (Δ ,, vdef na s b A) (bv :: vals).
Proof.
  intros h inj i decl b' hn hb. destruct i as [|i].
  - cbn in hn. injection hn as <-. cbn in hb. injection hb as <-. cbn. now rw inj.
  - exact (h i decl b' hn hb).
Qed.

Lemma env_holds_of_Forall2 P Γ Δ vals s :
  Forall2 (fun v t => holds P Γ v t) vals s -> (@L.env_holds cf Σ declarations P Γ Δ vals s).
Proof.
  intro h. split; [exact (Forall2_length h)|].
  intros i d v t _ _ hv ht.
  induction h as [|v0 t0 vals s h0 h ih] in i, hv, ht |- *; [destruct i; discriminate hv|].
  destruct i as [|i]; cbn in hv, ht.
  - injection hv as <-. injection ht as <-. exact h0.
  - exact (ih i hv ht).
Qed.

Lemma env_holds_cons P Γ Δ vals s d x a :
  @L.env_holds cf Σ declarations P Γ Δ vals s -> (decl_body d = None -> holds P Γ x a) ->
  @L.env_holds cf Σ declarations P Γ (Δ ,, d) (x :: vals) (a :: s).
Proof.
  intros [len h] hx. split; [cbn; lia|].
  intros [|i] d' v t hd hb hv ht; cbn in hd, hv, ht.
  - injection hd as <-. injection hv as <-. injection ht as <-. exact (hx hb).
  - exact (h i d' v t hd hb hv ht).
Qed.

(** Typing moved along a conversion of types ([type_Cumul]). *)
Lemma typing_conv_type {Γ t A A' s}
  (typed : typing Σ Γ t A) (conv : cumulSpec0 typing Σ Γ Conv A A' (tSort s)) : typing Σ Γ t A'.
Proof. exact (type_Cumul _ _ _ _ _ _ typed (cumul_typing wfΣ _ Conv _ _ _ conv).2 conv). Qed.

(** The driver's context of values: entry [i] is the type of [tRel i]. *)
Definition vctx_ok (P : L.prog) (Γv : list L.value) (Γ : context) : Prop :=
  L.ctx_ok declarations P Γ /\ (#|Γv| = #|Γ|) /\
  (forall i v decl, nth_error Γv i = Some v -> nth_error Γ i = Some decl ->
    ∥ ∑ U s, holds P Γ v U × cumulSpec0 typing Σ Γ Conv (lift0 (S i) decl.(decl_type)) U (tSort s) ∥).

(** Weakening a conversion by one assumption. *)
Lemma cumul_lift1 {Γ na s A M N T}
  (wf : wf_local Σ (Γ ,, vass na s A)) (c : cumulSpec0 typing Σ Γ Conv M N T) :
  cumulSpec0 typing Σ (Γ ,, vass na s A) Conv (lift0 1 M) (lift0 1 N) (lift0 1 T).
Proof.
  pose proof (cl := typing_closed_context (wfΣ := wfΣ) (cumul_typing wfΣ _ Conv _ _ _ c).1).
  exact (weakening_cumulSpec0 (wfΣ := wfΣ) (Γ := Γ) (Γ' := []) (Γ'' := [vass na s A]) wf cl c).
Qed.

(** An entry held at a term convertible to its type, at a context of
    assumptions ([vctx_ok], [inject_holds]'s origin form). *)
Lemma vctx_ok_push_origin P {Γv Γ dom na sa A U s}
  (ok : vctx_ok P Γv Γ) (held : holds P Γ dom U) (conv : cumulSpec0 typing Σ Γ Conv A U (tSort s))
  (wf : wf_local Σ (Γ ,, vass na sa A)) :
  vctx_ok P (dom :: Γv) (Γ ,, vass na sa A).
Proof.
  destruct ok as [cok [same entries]]. split; [exact (L.ctx_ok_push P Γ na sa A cok)|].
  split; [cbn; lia|].
  intros [|i] v decl; cbn [nth_error].
  - intros [= <-] [= <-]. cbn [decl_type vass]. sq. exists (lift0 1 U), s.
    split; [exact (holds_lift1 P held wf)|exact (cumul_lift1 wf conv)].
  - intros fv fd. destruct (entries _ _ _ fv fd) as [[U' [s' [h c]]]].
    pose proof (c1 := cumul_lift1 wf c). cbn [lift] in c1.
    rw (simpl_lift (decl_type decl) (S i) 0 1 0 ltac:(lia) ltac:(lia)) in c1.
    sq. exists (lift0 1 U'), s'.
    split; [exact (holds_lift1 P h wf)|exact c1].
Qed.

Lemma vctx_ok_push P {Γv Γ dom na sa A}
  (ok : vctx_ok P Γv Γ) (held : holds P Γ dom A) (wf : wf_local Σ (Γ ,, vass na sa A)) :
  vctx_ok P (dom :: Γv) (Γ ,, vass na sa A).
Proof.
  pose proof (hA := unlift_TypUniv (All_local_env_tip wf).2).
  exact (vctx_ok_push_origin P ok held (cumul_Refl typing Σ Γ Conv A _ hA) wf).
Qed.

(** The view of a product: its domain is held, its codomain is a held
    closure ([view_holds]: the view is the term's own). *)
Lemma vprod_view P {Γ : context} {U v na dom cod}
  (held : holds P Γ v U) (fixed : whnfd P v) (viewed : L.view P v = (HProd na dom cod, [])) :
  exists sa sb A B, U = tProd na sa sb A B /\ holds P Γ dom A /\
    holds_clos P Γ cod [vass na sa A] B.
Proof.
  destruct fixed as [m fixed].
  destruct (L.view_holds env m P Γ v U _ _ held fixed viewed) as [[vo] _].
  depelim vo.
  1: { inversion h0; subst. inversion f; subst. now exists sA, sB, A, B0. }
  all: try (destruct vs; discriminate); discriminate.
Qed.

End Invariant.

(** ** Part 2 — the driver, over [VALUE_ENGINE]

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
Definition vframe_lets_ok (F : vframe L.value) : bool :=
  match F with
  | FCase ci _ _ _ _ _ _ =>
    match template_inductive declarations ci.(ci_ind) with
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
  (tel : list L.value -> list L.value -> Ast.Env.context -> list L.value -> list L.value -> option bool)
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
    let* (md, id) := template_inductive declarations ci.(ci_ind) in
    if vno_lets md.(Ast.Env.ind_params) && vno_lets id.(Ast.Env.ind_indices)
       && forallb (fun cd => vno_lets cd.(Ast.Env.cstr_args)) id.(Ast.Env.ind_ctors) then
      let d := #|Γv| in
      universes.(template_instance_compare) u u' &&?
      tel Γv [] (template_inductive_telescope u md id) (pars ++ inv) (pars' ++ inv') &&?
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
  (tel : list L.value -> list L.value -> Ast.Env.context -> list L.value -> list L.value -> option bool)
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
    let* (md, id) := template_inductive declarations ci.(ci_ind) in
    if vno_lets md.(Ast.Env.ind_params) && vno_lets id.(Ast.Env.ind_indices)
       && forallb (fun cd => vno_lets cd.(Ast.Env.cstr_args)) id.(Ast.Env.ind_ctors) then
      let d := #|Γv| in
      universes.(template_instance_compare) u u' &&?
      tel Γv [] (template_inductive_telescope u md id) (pars ++ inv) (pars' ++ inv') &&?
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
Definition vplain_frame (F : vframe L.value) : bool :=
  match F with
  | FFix _ => false
  | FApp [] => false   (* [fr_app] allows an empty frame: it hides the head's shape *)
  | FCase _ _ _ None _ _ _ => false
  | FCase ci _ _ (Some _) _ _ _ =>
    (* the spec's [fr_case] has no relevance premise: an [FCase] frame on
       an irrelevant inductive may stand for a singleton-reducible case *)
    match template_inductive declarations ci.(ci_ind) with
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

Definition vplain (hK : vhead L.value * list (vframe L.value)) : bool :=
  vplain_head (fst hK) (snd hK) && forallb vplain_frame (snd hK).

(** WP-V5: a rejection stands only on two plain views. *)
Definition vreject (v1 v2 : L.value) (r : option bool) : option bool :=
  match r with
  | Some false => if vplain (L.view P v1) && vplain (L.view P v2) then Some false else None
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
      let* (md, id) := template_inductive declarations ci.(ci_ind) in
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
            if forallb vframe_lets_ok K then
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
    if negb (vplain (L.view P A')) then None else
    match L.view P A' with
    | (HProd na dom cod, []) =>
      let x := L.fresh P #|Γv| in
      let* w1 := L.apply n P v1 [x] in
      let* w2 := L.apply n P v2 [x] in
      let* c := L.apply n P cod [x] in
      vcompare n (dom :: Γv) c s w1 w2
    | (HInd i u, K) =>
      let* (md, id) := template_inductive declarations i in
      if template_eta_record id then
        let* cd := nth_error id.(Ast.Env.ind_ctors) 0 in
        let* args := vsplit_args K in
        let* p1 := vprojs #|Γv| i md.(Ast.Env.ind_npars) #|id.(Ast.Env.ind_projs)| v1 in
        let* p2 := vprojs #|Γv| i md.(Ast.Env.ind_npars) #|id.(Ast.Env.ind_projs)| v2 in
        vtelescope n Γv [] (template_constructor_telescope i u md cd) (args ++ p1) (args ++ p2)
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
    declaration's type under the left values before it ([inject]). *)
with vtelescope (fuel : nat) (Γv : list L.value) (values : list L.value) (tel : Ast.Env.context)
    (xs ys : list L.value) {struct fuel} : option bool :=
  match fuel with
  | 0 => None
  | S n =>
    match tel with
    | [] => match xs, ys with [], [] => Some true | _, _ => Some false end
    | d :: tel =>
      match d.(TemplateBasicAst.decl_body) with
      | Some b => let* bv := L.inject P #|Γv| values b in vtelescope n Γv (bv :: values) tel xs ys
      | None =>
        match xs, ys with
        | x :: xs, y :: ys =>
          let* ty := L.inject P #|Γv| values d.(TemplateBasicAst.decl_type) in
          vcompare n Γv ty (template_relevance_sort d.(TemplateBasicAst.decl_name).(binder_relevance)) x y &&?
          vtelescope n Γv (x :: values) tel xs ys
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
    match vflex (fst (L.view P w1)), vflex (fst (L.view P w2)) with
    | Some k1, Some k2 =>
      let unfold_one _ :=
        match (if oracle k1 k2 then left tt else right tt) with
        | Some (Some r) => r
        | Some None => match (if oracle k1 k2 then right tt else left tt) with
          | Some (Some r) => r
          | Some None => vneutral n Γv w1 w2
          | None => None
          end
        | None => None
        end in
      if vkey_eqb k1 k2 then
        match vneutral n Γv w1 w2 with Some true => Some true | _ => unfold_one tt end
      else unfold_one tt
    | Some _, None =>
      match left tt with Some (Some r) => r | Some None => vreject w1 w2 (Some false) | None => None end
    | None, Some _ =>
      match right tt with Some (Some r) => r | Some None => vreject w1 w2 (Some false) | None => None end
    | None, None => vrigid n Γv w1 w2
    end
  end

(** [eqwhnf]'s rigid cases ([compare_heads]): sorts, products, else the
    neutral comparison. *)
with vrigid (fuel : nat) (Γv : list L.value) (w1 w2 : L.value) {struct fuel} : option bool :=
  match fuel with
  | 0 => None
  | S n =>
    match L.view P w1, L.view P w2 with
    | (HSort s1, []), (HSort s2, []) => universes.(template_sort_compare) s1 s2
    | (HProd na dom cod, []), (HProd na' dom' cod', []) =>
      if eqb na.(binder_relevance) na'.(binder_relevance) then
        vtypes n Γv dom dom' &&?
        (let x := L.fresh P #|Γv| in
         let* c1 := L.apply n P cod [x] in
         let* c2 := L.apply n P cod' [x] in
         vtypes n (dom :: Γv) c1 c2)
      else Some false
    | _, _ => vneutral n Γv w1 w2
    end
  end

(** [convert_stacks]: the heads, then the frames from the head outwards,
    the arguments at the domains of the head's type.  Inductives and
    constructors are saturated nodes (PCUIC [tInd]/[tConstruct] carry their
    arguments): their arguments walk the declared telescope, as
    [cumul_Ind]/[cumul_Construct] compare them. *)
with vneutral (fuel : nat) (Γv : list L.value) (w1 w2 : L.value) {struct fuel} : option bool :=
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
    vreject w1 w2 match L.view P w1, L.view P w2 with
    | (HLevel l, K1), (HLevel l', K2) =>
      if Nat.eqb l l' then
        let* ty := level_type Γv l in
        let* cur := L.inject P #|Γv| [] (Ast.tRel (#|Γv| - 1 - l)) in
        vframes n Γv n w1 [] K1 ty cur (vnorm K1) (vnorm K2)
      else Some false
    | (HConst c u, K1), (HConst c' u', K2) =>
      if eqb c c' then
        universes.(template_instance_compare) u u' &&?
        (let* d := template_lookup declarations c in
         match d with
         | Ast.Env.ConstantDecl cb =>
           let* ty := L.inject P #|Γv| [] (subst_instance u cb.(Ast.Env.cst_type)) in
           let* cur := L.inject P #|Γv| [] (Ast.tConst c u) in
           vframes n Γv n w1 [] K1 ty cur (vnorm K1) (vnorm K2)
         | _ => None
         end)
      else Some false
    | (HInd i u, K1), (HInd i' u', K2) =>
      if eqb i i' then
        universes.(template_instance_compare) u u' &&?
        (let* (md, id) := template_inductive declarations i in
         let* a1 := vsplit_args (vnorm K1) in
         let* a2 := vsplit_args (vnorm K2) in
         vtelescope n Γv [] (template_inductive_telescope u md id) a1 a2)
      else Some false
    | (HConstruct i k u, K1), (HConstruct i' k' u', K2) =>
      if eqb i i' && Nat.eqb k k' then
        universes.(template_instance_compare) u u' &&?
        (let* (md, cd) := template_constructor declarations i k in
         let* a1 := vsplit_args (vnorm K1) in
         let* a2 := vsplit_args (vnorm K2) in
         vtelescope n Γv [] (template_constructor_telescope i u md cd) a1 a2)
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
          let* (md, id) := template_inductive declarations i in
          let* pd := nth_error id.(Ast.Env.ind_projs) p.(proj_arg) in
          let* pty := L.inject P #|Γv| (cur :: List.rev (firstn p.(proj_npars) args))
                        (subst_instance u pd.(Ast.Env.proj_type)) in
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
      if vplain_frame F && vplain_frame G && negb (Nat.eqb (vframe_kind F) (vframe_kind G))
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

Lemma vreject_true declarations P v1 v2 r :
  vreject declarations P v1 v2 r = Some true -> r = Some true.
Proof.
  unfold vreject. destruct r as [[]|]; try easy.
  destruct (vplain _ _ && vplain _ _); discriminate.
Qed.

Lemma decodes_app P d xs ys :
  L.decodes P d (xs ++ ys) =
  match L.decodes P d xs, L.decodes P d ys with Some a, Some b => Some (a ++ b) | _, _ => None end.
Proof.
  unfold L.decodes. induction xs as [|x xs ih]; cbn.
  - destruct (monad_map (L.decode P d) ys); reflexivity.
  - destruct (L.decode P d x); [|reflexivity]. rw ih.
    destruct (monad_map (L.decode P d) xs), (monad_map (L.decode P d) ys); reflexivity.
Qed.

(** [vnorm] does not change the meaning of the frames. *)
Lemma decode_frames_vnorm P d K x : L.decode_frames P d (vnorm K) x = L.decode_frames P d K x.
Proof.
  induction K as [|F K ih] in x |- *; [reflexivity|].
  destruct F as [xs| | |].
  2,3,4: change (vnorm (?F :: K)) with (F :: vnorm K); cbn [L.decode_frames];
    destruct (L.decode_frame _ _ _ x); [apply ih|reflexivity].
  change (vnorm (FApp xs :: K)) with
    (match vnorm K with FApp ys :: K' => FApp (xs ++ ys) :: K' | K' => FApp xs :: K' end).
  transitivity (match L.decodes P d xs with
    | Some a => L.decode_frames P d (vnorm K) (Ast.mkApps x a) | None => None end).
  2:{ cbn [L.decode_frames L.decode_frame]. destruct (L.decodes P d xs); cbn; [apply ih|reflexivity]. }
  destruct (vnorm K) as [|[ys| | |] K'] eqn:nk;
    cbn [L.decode_frames L.decode_frame]; destruct (L.decodes P d xs) as [a|] eqn:da; cbn [option_map]; try reflexivity.
  all: rw decodes_app da; destruct (L.decodes P d ys) as [b|]; cbn [option_map]; try reflexivity.
  now rw AstUtils.mkApps_app.
Qed.

(** The raw frames of a normalised frame ([vconsume]): a merged
    application frame is a maximal application run, any other frame is
    itself. *)
Definition fapp_headed {V} (K : list (vframe V)) : Prop := match K with FApp _ :: _ => True | _ => False end.

Lemma vnorm_fapp_headed (K : list (vframe L.value)) : fapp_headed K -> fapp_headed (vnorm K).
Proof.
  destruct K as [|[xs| | |] K]; cbn; try contradiction. intros _.
  destruct (vnorm K) as [|[ys| | |] K']; exact I.
Qed.

Lemma vapp_run_not_headed (K : list (vframe L.value)) : ~ fapp_headed K -> vapp_run K = ([], K).
Proof. destruct K as [|[xs| | |] K]; cbn; try reflexivity. intro n. exfalso. exact (n I). Qed.

Lemma vnorm_app_inv (K : list (vframe L.value)) xs K1 : vnorm K = FApp xs :: K1 ->
  fst (vapp_run K) ++ snd (vapp_run K) = K /\ vnorm (snd (vapp_run K)) = K1.
Proof.
  induction K as [|G K ih] in xs, K1 |- *; [discriminate|].
  destruct G as [ys| | |]; cbn [vnorm vapp_run]; try discriminate.
  destruct (vapp_run K) as [a b] eqn:run. cbn [fst snd].
  destruct (vnorm K) as [|[zs| | |] K'] eqn:nk; intros [= _ <-].
  all: try solve [rw (vapp_run_not_headed K) in run;
    [intro h; pose proof (h' := vnorm_fapp_headed K h); rw nk in h'; exact h'|];
    injection run as <- <-; split; [reflexivity|exact nk]].
  destruct (ih zs K' eq_refl) as [e1 e2]. cbn [fst snd] in e1, e2.
  split; [cbn [app]; f_equal; exact e1|exact e2].
Qed.

Lemma vnorm_other_inv (K : list (vframe L.value)) F K1 : vnorm K = F :: K1 -> ~ fapp_headed [F] ->
  K = F :: skipn 1 K /\ vnorm (skipn 1 K) = K1.
Proof.
  destruct K as [|G K]; [discriminate|]. intros e n.
  destruct G as [ys| | |].
  - exfalso. apply n. pose proof (h := vnorm_fapp_headed (FApp ys :: K) I). rw e in h. exact h.
  - cbn [vnorm] in e. injection e as <- <-. now split.
  - cbn [vnorm] in e. injection e as <- <-. now split.
  - cbn [vnorm] in e. injection e as <- <-. now split.
Qed.

Definition value_compare (declarations : Ast.Env.global_declarations)
  (universes : template_universe_comparison) (oracle : kername + nat -> kername + nat -> bool)
  (fuel : nat) (Γ : Ast.Env.context) (A : Ast.term) (s : sort) (t u : Ast.term) : option bool :=
  if TemplateSyntacticComparison.template_syntax_equal fuel t u then Some true else
  if Sort.is_sprop s then Some true else
  match L.load fuel declarations Γ (value_goals Γ A t u) with
  | Some (P, vA :: vt :: vu :: hyps) => vcompare declarations universes oracle P fuel hyps vA s vt vu
  | _ => None
  end.

(** ** Part 3 — the level facts: one per function of the block, at one
    budget, on values meaning typed terms (the value-level analogue of
    [TemplateConversionLevelSpec]); [vsound_at fuel] collects them, and
    every fact at [S n] follows from [vsound_at n] (the proof files). *)
Section Levels.
Context {cf : checker_flags} {Σ : global_env_ext} (declarations : Ast.Env.global_declarations)
  (oracle : kername + nat -> kername + nat -> bool) (P : L.prog).
Local Abbreviation universes := (template_constraint_universes Σ).
Local Abbreviation vctx_ok := (@vctx_ok cf Σ declarations).
Local Abbreviation whnfd := whnfd.

Definition lv_reduce (fuel : nat) : Prop :=
  forall delta Γ Γv t A v v', vctx_ok P Γv Γ ->
  typing Σ Γ t A -> @L.holds cf Σ declarations P Γ v t ->
  vreduce declarations universes oracle P fuel Γv delta v = Some v' ->
  ∥ @L.origin cf Σ declarations P Γ t A v' ∥ /\ whnfd P v'.

(** The singleton step on a weak head ([vsingleton], plan §2.5): its answer
    is a weak head meaning a term convertible to the input's. *)
Definition lv_singleton (fuel : nat) : Prop :=
  forall Γ Γv t A w w', vctx_ok P Γv Γ ->
  typing Σ Γ t A -> @L.holds cf Σ declarations P Γ w t -> whnfd P w ->
  vsingleton declarations universes oracle P fuel Γv w = Some w' ->
  ∥ @L.origin cf Σ declarations P Γ t A w' ∥ /\ whnfd P w'.

Definition lv_terms (compare : list L.value -> L.value -> sort -> L.value -> L.value -> option bool) : Prop :=
  forall Γ Γv A s r t u vA vt vu, vctx_ok P Γv Γ ->
  typing Σ Γ A (tSort s) -> Sort.is_sprop r = Sort.is_sprop s ->
  typing Σ Γ t A -> typing Σ Γ u A ->
  @L.holds cf Σ declarations P Γ vA A -> @L.holds cf Σ declarations P Γ vt t -> @L.holds cf Σ declarations P Γ vu u ->
  compare Γv vA r vt vu = Some true -> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.

(** An untyped comparison: accepted values are convertible at every type
    of the left one ([level_neutrals]). *)
Definition lv_neutrals (cmp : list L.value -> L.value -> L.value -> option bool) : Prop :=
  forall Γ Γv t u T U vt vu, vctx_ok P Γv Γ ->
  typing Σ Γ t T -> typing Σ Γ u U ->
  @L.holds cf Σ declarations P Γ vt t -> @L.holds cf Σ declarations P Γ vu u ->
  cmp Γv vt vu = Some true -> ∥ cumulSpec0 typing Σ Γ Conv t u T ∥.

(** On weak-head values (the loop of [veqwhnf]). *)
Definition lv_wneutrals (cmp : list L.value -> L.value -> L.value -> option bool) : Prop :=
  forall Γ Γv t u T U vt vu, vctx_ok P Γv Γ -> whnfd P vt -> whnfd P vu ->
  typing Σ Γ t T -> typing Σ Γ u U ->
  @L.holds cf Σ declarations P Γ vt t -> @L.holds cf Σ declarations P Γ vu u ->
  cmp Γv vt vu = Some true -> ∥ cumulSpec0 typing Σ Γ Conv t u T ∥.

(** The same, read through the views of two values. *)
Definition lv_views (cmp : list L.value -> L.value -> L.value -> option bool) : Prop :=
  forall Γ Γv t u T U w1 w2, vctx_ok P Γv Γ -> whnfd P w1 -> whnfd P w2 ->
  typing Σ Γ t T -> typing Σ Γ u U ->
  @L.holds cf Σ declarations P Γ w1 t -> @L.holds cf Σ declarations P Γ w2 u ->
  cmp Γv w1 w2 = Some true -> ∥ cumulSpec0 typing Σ Γ Conv t u T ∥.

(** [template_compare_prefix_sound] on values. *)
Definition lv_telescope (fuel : nat) : Prop :=
  forall Γ Γv tel Δ s s' args args' ws ws' vals xs ys, vctx_ok P Γv Γ ->
  ∥ PCUICSubstCongr.conv_subslet2 (Σ := Σ) Γ s s' Δ Δ ∥ ->
  ∥ wf_local Σ (Γ ,,, Δ ,,, List.rev tel) ∥ ->
  ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args ws (subst_telescope s 0 tel) ∥ ->
  ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args' ws' (subst_telescope s' 0 tel) ∥ ->
  @L.env_holds cf Σ declarations P Γ Δ vals s ->
  L.env_lets P #|Γ| Δ vals ->
  Forall2 (fun v t => @L.holds cf Σ declarations P Γ v t) xs ws ->
  Forall2 (fun v t => @L.holds cf Σ declarations P Γ v t) ys ws' ->
  vtelescope declarations universes oracle P fuel Γv vals (trans_local tel) xs ys = Some true ->
  ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args args' (subst_telescope s 0 tel) ∥.

(** The arguments of two application spines, at the products of a type of
    the left function ([template_compare_argument_spine_accepts]). *)
Definition lv_args (fuel : nat) : Prop :=
  forall Γ Γv f g F zs1 zs2 T U ty cur xs ys ty' cur', vctx_ok P Γv Γ ->
  typing Σ Γ f F -> @L.holds cf Σ declarations P Γ ty F -> cumulSpec0 typing Σ Γ Conv f g F ->
  typing Σ Γ (mkApps f zs1) T -> typing Σ Γ (mkApps g zs2) U ->
  Forall2 (fun v t => @L.holds cf Σ declarations P Γ v t) xs (map aa_arg zs1) ->
  Forall2 (fun v t => @L.holds cf Σ declarations P Γ v t) ys (map aa_arg zs2) ->
  vargs declarations universes oracle P fuel Γv ty cur xs ys = Some (Some (ty', cur')) ->
  forall c, @L.holds cf Σ declarations P Γ cur c -> cumulSpec0 typing Σ Γ Conv f c F ->
  ∥ cumulSpec0 typing Σ Γ Conv (mkApps f zs1) (mkApps g zs2) T ∥ /\
  exists T' c', @L.holds cf Σ declarations P Γ ty' T' /\ ∥ typing Σ Γ (mkApps f zs1) T' ∥ /\
    @L.holds cf Σ declarations P Γ cur' c' /\ ∥ cumulSpec0 typing Σ Γ Conv (mkApps f zs1) c' T' ∥.

(** The application frames of two neutral spines. *)
Fixpoint vfapps (K : list (vframe L.value)) : option (list L.value) :=
  match K with
  | [] => Some []
  | FApp xs :: K => option_map (app xs) (vfapps K)
  | _ :: _ => None
  end.

(** A head the frame walk plugs into: not a saturated node (an inductive
    or a constructor carries its arguments, not frames). *)
Definition rigid_head (h : vhead L.value) : Prop :=
  match h with HInd _ _ | HConstruct _ _ _ => False | _ => True end.

(** A walked case frame passed [vcase_frame]'s let-freeness test (C4):
    the plugged case frames are on let-free inductives. *)
Definition vlet_free (F : vframe L.value) : Prop := vframe_lets_ok declarations F = true.

(** The left value of a frame walk: its own weak head at the plug's fuel
    [m], holding the whole left term [t], its raw view frames the walked
    [Kw] (let-free case frames) followed by the rest [Kr]. *)
Definition vwalk (Γ : context) (m : nat) (w : L.value) (Kw Kr : list (vframe L.value)) (t : term) : Prop :=
  L.whnf m P w = Some w /\ @L.holds cf Σ declarations P Γ w t /\
  snd (L.view P w) = Kw ++ Kr /\ rigid_head (fst (L.view P w)) /\ Forall vlet_free Kw.

(** The frames of two neutral spines: [x1]/[x2] are the PCUIC partial
    spines so far (convertible), [ty] holds a type of [x1] and [cur] a
    term convertible to it; the frames are the terms' own ([frames_of]);
    the left frames [K1] are the normalised rest [Kr] of the raw frames of
    the left value [w], which holds the left term. *)
Definition lv_frames (fuel : nat) : Prop :=
  forall Γ Γv m w Kw Kr ty cur K1 K2 x1 x2 F c t u T U, vctx_ok P Γv Γ ->
  vframes declarations universes oracle P fuel Γv m w Kw Kr ty cur K1 K2 = Some true ->
  vwalk Γ m w Kw Kr t -> vnorm Kr = K1 ->
  typing Σ Γ x1 F -> @L.holds cf Σ declarations P Γ ty F -> cumulSpec0 typing Σ Γ Conv x1 x2 F ->
  @L.holds cf Σ declarations P Γ cur c -> cumulSpec0 typing Σ Γ Conv x1 c F ->
  ∥ @L.frames_of cf Σ declarations P Γ x1 K1 t ∥ -> ∥ @L.frames_of cf Σ declarations P Γ x2 K2 u ∥ ->
  typing Σ Γ t T -> typing Σ Γ u U ->
  ∥ cumulSpec0 typing Σ Γ Conv t u T ∥.

(** A walk starts at the view. *)
Lemma vwalk_start Γ m w t h K :
  L.whnf m P w = Some w -> @L.holds cf Σ declarations P Γ w t -> L.view P w = (h, K) -> rigid_head h ->
  vwalk Γ m w [] K t.
Proof. intros f hw v r. unfold vwalk. rw v. cbn [fst snd app]. now repeat split. Qed.

(** A step of the walk: frames move from the rest to the walked. *)
Lemma vwalk_step Γ m w Kw Ks Kr t : Forall vlet_free Ks ->
  vwalk Γ m w Kw (Ks ++ Kr) t -> vwalk Γ m w (Kw ++ Ks) Kr t.
Proof.
  intros lf [f [hw [v [r a]]]]. unfold vwalk. rw -app_assoc.
  repeat split; try assumption. apply Forall_forall. intros x hx. apply in_app_or in hx as [hx|hx].
  - exact (proj1 (Forall_forall _ _) a x hx).
  - exact (proj1 (Forall_forall _ _) lf x hx).
Qed.

(** Application runs have no case frame. *)
Lemma vapp_run_let_free K : Forall vlet_free (fst (vapp_run K)).
Proof.
  induction K as [|[xs| | |] K ih]; cbn; try constructor.
  destruct (vapp_run K) as [a b]. cbn in ih |- *. constructor; [reflexivity|exact ih].
Qed.

(** [vsound_at] (all level facts at one budget) is assembled in
    [ValueDriverVerdict.v], with part B's [lv_block]. *)
End Levels.

End ValueDriverSound.
