(* Distributed under the terms of the MIT license. *)
(** * VGInstance.v — the flag-generic copy of [ValueInstance.v] (WP-V2 §14, D1)

    [vprog] carries [vp_delta] (true: the eager engine, δ on; false: the
    lazy engine, δ off); every machine run of the instance is at
    [vF P] ([lp_F], or [nodelta lp_F]).  [vctx_ok] and the front-end facts
    are unchanged: they speak of the δ-on SOURCE program ([front_ok] at
    [lp_F]); machine results at [vF P] are lifted to [lp_F] by
    [ired_mono_flags] ([vF_le]).  The original header follows.

    ValueInstance.v — WP-V2': V2's theorems as spec v6's invariant clauses

    The instance's [ctx_ok]/[holds] (plan §2.2) on V2's own copies of the
    engine operations ([vprog], [vload], [vfresh], [vwhnf'], [vdec]: WP-V1
    had not committed its v6 operations when this ran), and the clauses
    [holds_ctx], [holds_means], [ctx_ok_load], [ctx_ok_push], [holds_lift],
    [load_holds], [fresh_holds], [whnf_holds], [whnf_idem], each stated as
    in [ValueSpec.v] v6 with ONE difference, the spec gap G7 (packet
    WP-V2.md §7): [ctx_ok] is indexed by the environment's declarations
    and [holds] by [cf], [Σ] and the declarations, and [holds_lift] takes
    [spec_env].  v6 makes them [Parameter]s outside [Section Spec], so they
    cannot mention [Σ]; but a value loaded from ONE environment held in
    ANOTHER that translates differently makes [whnf_holds] false. *)

From Stdlib Require Import List Arith Lia Relations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICClosedTyp PCUICWeakeningTyp.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalInjectivity.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require IL ILRed ILMachine ILDecode ILLazyMachine ILLazyDecode ILLazyInv ILLazySound.
From MetaRocq.Lazy Require EngineSpec LazyFront LazyEngine LazyReadback LazyReadbackFacts LazyReflect
  LazyFrontOk LazyFrontFacts LazyFrontEnv LazyFrontTotal LazyEngineProofs LazyEngineImpl OriginSyntactic ValueDepth.
From MetaRocq.PCUIC Require PCUICLiftSubst.
From IL2 Require Thunk.
From MetaRocq.Lazy Require Import ValueOrigin ValueRep VGNbDefs.
From MetaRocq.Lazy Require VGNbRed ValueDeclCache.
From MetaRocq.Lazy Require Red1aRename Red1aCtx Normalization.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
From MetaRocq.Lazy Require ValueTyped ValueTypedReadback ValueTypedWeaken ValueTypedRowsEval ValueTypedMain ValueTypedInst.
(** [ValueTyped]'s imports reset [existT]'s implicit arguments; the instance files use the legacy ones. *)
#[local] Arguments existT [A]%_type_scope P%_function_scope x _.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** ** The instance's definitions (V2's copies; WP-V1 re-targets them) *)

Definition vlink (F : ILRed.flags) (n : nat) (P : LazyFront.lazy_prog) : ILLazyMachine.gtab :=
  ILLazyMachine.tlink F (LazyFront.lp_mr P) ILLazyMachine.gr_none ILLazyMachine.hk_none (LazyFront.lp_gcode P) (LazyFront.lp_ng P) n.

(** WP-V6a: [vp_Gon], the δ-ON link table of the program (built once, at
    [load], with the load fuel; its slots are suspensions memoised by
    [Thunk]: each constant's δ-on weak head is computed at its first use
    and shared by every later [unfold1] — the kernel's [ref_value_cache],
    il2's [g_val]).  [vp_Gon_eq] (erased) pins it to its definition. *)
(** WP-KP item 2: the suspension of a closed code at the machine flags
    on a link table; the declaration cache's shared suspensions
    ([ValueDeclCache]) are these, on the program's own table. *)
Definition vsusp0 (F : ILRed.flags) (mr : ILMachine.mreadings) (n : nat) (G : ILLazyMachine.gtab) (c : IL.il)
  : ILLazyMachine.tvalue :=
  ILLazyMachine.Tthunk (None, c, []) (Thunk.Thunk.delay (fun _ => ILLazyMachine.whnf F mr ILLazyMachine.gr_none ILLazyMachine.hk_none n G c [])).

(** WP-KP item 2: [vp_dc], the declaration cache (per constructor entry
    and atom: the declaration, the declared telescopes and the codes of
    the declared terms, [ValueDeclCache.dc_build]), built at [load] as one
    unforced suspension per entry, pinned by [vp_dc_eq] (erased), as
    [vp_Gon]. *)
Record vprog : Type := mkvprog' {
  vp_P     : LazyFront.lazy_prog;
  vp_decls : Ast.Env.global_declarations;
  vp_ctx   : Ast.Env.context;          (** the loaded context ([Γ0(P)]) *)
  vp_fuel  : nat;
  vp_goal  : Ast.term;
  vp_delta : bool;                     (** the machine's δ: true = eager, false = lazy *)
  vp_Gon   : ILLazyMachine.gtab;
  vp_Gon_eq : vp_Gon = vlink (LazyFront.lp_F vp_P) vp_fuel vp_P;
  vp_G     : ILLazyMachine.gtab;
  vp_G_eq  : vp_G = vlink (if vp_delta then LazyFront.lp_F vp_P else ValueOrigin.nodelta (LazyFront.lp_F vp_P)) vp_fuel vp_P;
  vp_dc    : ValueDeclCache.dcache;
  vp_dc_eq : vp_dc = ValueDeclCache.dc_build vp_decls vp_P
               (vsusp0 (if vp_delta then LazyFront.lp_F vp_P else ValueOrigin.nodelta (LazyFront.lp_F vp_P))
                  (LazyFront.lp_mr vp_P) vp_fuel vp_G)
}.

(** WP-V7 fix 3: [vp_G], the link table at the machine flags ([vF], below),
    built once at [load] with the load fuel, as [vp_Gon]: every operation
    (the goals' and [inject]'s suspensions, [apply], [plug], the cofixpoint
    step's thunk) runs on it, so a constant's slot is forced once per
    program and shared by all operations (il2's [g_val], the kernel's
    [ref_value_cache]), where each operation used to link a fresh table.
    [vp_G_eq] (erased) pins it ([vp_G_vF]). *)
(** WP-KP review 3.1: the table at the machine flags is linked once ([let G])
    and shared by [vp_G] and the declaration cache's suspensions, so the
    cache's declared types unfold constants in [vp_G]'s δ memo (one table
    per program, the kernel's one [Table]); the [eq_refl]s hold by ζ. *)
Notation mkvprog P0 d Γ n g delta := (let G := vlink (if delta then LazyFront.lp_F P0 else ValueOrigin.nodelta (LazyFront.lp_F P0)) n P0 in
  mkvprog' P0 d Γ n g delta (vlink (LazyFront.lp_F P0) n P0) eq_refl G eq_refl
  (ValueDeclCache.dc_build d P0
     (vsusp0 (if delta then LazyFront.lp_F P0 else ValueOrigin.nodelta (LazyFront.lp_F P0)) (LazyFront.lp_mr P0) n G)) eq_refl).

(** The machine flags of a program: the source program's flags, δ off
    when [vp_delta] is false. *)
Definition vF (P : vprog) : ILRed.flags :=
  if vp_delta P then LazyFront.lp_F (vp_P P) else ValueOrigin.nodelta (LazyFront.lp_F (vp_P P)).

Lemma vp_G_vF P : vp_G P = vlink (vF P) (vp_fuel P) (vp_P P).
Proof. exact (vp_G_eq P). Qed.

Lemma vF_le P : ValueOrigin.flags_le (vF P) (LazyFront.lp_F (vp_P P)).
Proof. unfold vF. destruct (vp_delta P); [apply flags_le_refl|apply nodelta_le]. Qed.

Lemma vF_on P : vp_delta P = true -> vF P = LazyFront.lp_F (vp_P P).
Proof. unfold vF. intros ->. reflexivity. Qed.

Lemma vF_off P : vp_delta P = false -> vF P = ValueOrigin.nodelta (LazyFront.lp_F (vp_P P)).
Proof. unfold vF. intros ->. reflexivity. Qed.

Lemma vF_delta P g : ILRed.f_delta (vF P) g = true -> ILRed.f_delta (LazyFront.lp_F (vp_P P)) g = true.
Proof. apply (vF_le P). Qed.

(** WP-V6a (G-mix): the instance's values are [twf (vF P) (f_delta (vF P))
    (lp_F)]: machine flags and blocked atoms of the mode, thunks at the
    program's δ-on flags (a δ-on run's thunks: [unfold1]).  A machine run
    at [vF P] reduces at [lp_F]; the machine flags are [lp_F]'s up to δ. *)
Lemma vF_ired P mr glob : forall t u, ILRed.ired (ILMachine.mr_rd mr) glob (vF P) t u ->
  ILRed.ired (ILMachine.mr_rd mr) glob (LazyFront.lp_F (vp_P P)) t u.
Proof. apply ired_mono_flags, vF_le. Qed.

(** The same in the non-block fragment ([twf_nb]'s reducts). *)
Lemma vF_ired_nb P mr glob : forall t u, ILRed.ired_nb (ILMachine.mr_rd mr) glob (vF P) t u ->
  ILRed.ired_nb (ILMachine.mr_rd mr) glob (LazyFront.lp_F (vp_P P)) t u.
Proof. exact (ValueTypedInst.ired_nb_mono_flags _ glob _ _ (vF_le P)). Qed.

Lemma vF_nd P : nodelta (vF P) = nodelta (LazyFront.lp_F (vp_P P)).
Proof. unfold vF. destruct (vp_delta P); reflexivity. Qed.

Lemma vF_dA P g : ILRed.f_delta (LazyFront.lp_F (vp_P P)) g = false -> ILRed.f_delta (vF P) g = false.
Proof. unfold vF. destruct (vp_delta P); [exact id|reflexivity]. Qed.

(** [load] over a goal LIST: WP-B1's front end runs ONCE on the goals
    packed as the arguments of a sort ([goal_of]: a syntactic carrier,
    never evaluated, never typed); each goal's value is the THUNK of its
    own code ([vthunk], plan §2.2's [inject] shape at an empty
    environment). *)
Definition goal_of (ts : list Ast.term) : Ast.term :=
  match ts with [] => Ast.tSort Sort.type0 | _ => Ast.tApp (Ast.tSort Sort.type0) ts end.

Definition vcode (P : LazyFront.lazy_prog) (d : Ast.Env.global_declarations) (t : Ast.term) : IL.il :=
  LazyFront.trans_at d (LazyFront.lp_tb P) (LazyFront.front_level d) LazyFront.lazy_policy 0 t.

Definition vthunk (F : ILRed.flags) (n : nat) (P : LazyFront.lazy_prog) (c : IL.il) : ILLazyMachine.tvalue :=
  ILLazyMachine.Tthunk (None, c, [])
    (Thunk.Thunk.delay (fun _ => ILLazyMachine.whnf F (LazyFront.lp_mr P) ILLazyMachine.gr_none ILLazyMachine.hk_none n (vlink F n P) c [])).

(** The suspension of a code on the stored table (fix 3); [vsthunk_eq]:
    [vthunk] at the program's fuel. *)
Definition vsthunk (P : vprog) (c : IL.il) : ILLazyMachine.tvalue :=
  ILLazyMachine.Tthunk (None, c, [])
    (Thunk.Thunk.delay (fun _ => ILLazyMachine.whnf (vF P) (LazyFront.lp_mr (vp_P P)) ILLazyMachine.gr_none ILLazyMachine.hk_none (vp_fuel P) (vp_G P) c [])).

Lemma vsthunk_eq P c : vsthunk P c = vthunk (vF P) (vp_fuel P) (vp_P P) c.
Proof. unfold vsthunk, vthunk. rewrite vp_G_vF. reflexivity. Qed.

(** The goals' codes read off the packed goal's code (WP-KP integration):
    [lp_code] already holds every goal's translation, as the arguments of
    [goal_of]'s application, each under [LazyFront.delay]; [vload] takes
    them from there instead of translating each goal a second time
    ([goal_codes_eq]: they are [vcode]'s).  Kernel: one [mk_clos] per
    goal. *)
Fixpoint il_spine (c : IL.il) (acc : list IL.il) : list IL.il :=
  match c with IL.Iapp f a => il_spine f (a :: acc) | _ => acc end.

Definition undelay (b : bool) (c : IL.il) : IL.il :=
  if b then match c with IL.Ithunk p => p | _ => c end else c.

Definition goal_codes (ts : list Ast.term) (code : IL.il) : list IL.il :=
  map (fun tc => undelay (LazyFront.lazy_policy (fst tc)) (snd tc)) (combine ts (il_spine code [])).

Lemma il_spine_mkIApps f cs acc : il_spine (IL.mkIApps f cs) acc = il_spine f (cs ++ acc).
Proof. revert f acc. induction cs as [|a cs IH]; intros f acc; [reflexivity|]. cbn. now rewrite IH. Qed.

Lemma goal_codes_eq n d Γ ts P0 : LazyEngine.reduce_front n d Γ (goal_of ts) = Some P0 ->
  goal_codes ts (LazyFront.lp_code P0) = map (vcode P0 d) ts.
Proof.
  unfold LazyEngine.reduce_front, LazyFront.lazy_front.
  destruct (LazyFront.lp_ok _); [|discriminate]. intros E. injection E as <-.
  set (P := LazyFront.mk_lazy_prog _ _ _ _).
  assert (code : LazyFront.lp_code P =
    LazyFront.trans_at d (LazyFront.lp_tb P) (LazyFront.front_level d) LazyFront.lazy_policy 0 (goal_of ts))
    by reflexivity.
  rewrite code. unfold vcode. clearbody P. clear code.
  destruct ts as [|t ts]; [reflexivity|]. unfold goal_of, LazyFront.front_level.
  set (tr := LazyFront.trans_at d (LazyFront.lp_tb P) (S #|d|) LazyFront.lazy_policy 0).
  change (tr (Ast.tApp (Ast.tSort Sort.type0) (t :: ts))) with
    (IL.mkIApps (tr (Ast.tSort Sort.type0)) (map (fun a => LazyFront.delay LazyFront.lazy_policy a (tr a)) (t :: ts))).
  unfold goal_codes. rewrite il_spine_mkIApps, app_nil_r.
  change (il_spine (tr (Ast.tSort Sort.type0)) ?l) with l.
  generalize (t :: ts) as l. clear t ts.
  induction l as [|a l IH]; [reflexivity|]. cbn [map combine]. rewrite IH. f_equal.
  cbn [fst snd]. unfold undelay, LazyFront.delay. destruct (LazyFront.lazy_policy a); reflexivity.
Qed.

Definition vload (delta : bool) (n : nat) (d : Ast.Env.global_declarations) (Γ : Ast.Env.context) (ts : list Ast.term)
  : option (vprog * list ILLazyMachine.tvalue) :=
  match LazyEngine.reduce_front n d Γ (goal_of ts) with
  | Some P0 => let P := mkvprog P0 d Γ n (goal_of ts) delta in
               Some (P, map (vsthunk P) (goal_codes ts (LazyFront.lp_code P0)))
  | None => None
  end.

Lemma vload_eq delta n d Γ ts : vload delta n d Γ ts =
  match LazyEngine.reduce_front n d Γ (goal_of ts) with
  | Some P0 => let P := mkvprog P0 d Γ n (goal_of ts) delta in
               Some (P, map (fun t => vthunk (vF P) n P0 (vcode P0 d t)) ts)
  | None => None
  end.
Proof.
  unfold vload. destruct (LazyEngine.reduce_front n d Γ (goal_of ts)) as [P0|] eqn:E; [|reflexivity].
  rewrite (goal_codes_eq _ _ _ _ _ E), map_map.
  reflexivity. (* the stored table of a [mkvprog] is [vlink] by computation *)
Qed.

Lemma vload_inv delta n d Γ ts P vs : vload delta n d Γ ts = Some (P, vs) ->
  exists P0, LazyEngine.reduce_front n d Γ (goal_of ts) = Some P0 /\ P = mkvprog P0 d Γ n (goal_of ts) delta /\
    vs = map (fun t => vthunk (vF P) n P0 (vcode P0 d t)) ts.
Proof.
  rewrite vload_eq. destruct (LazyEngine.reduce_front n d Γ (goal_of ts)) as [P0|]; [|discriminate].
  intros E. injection E as <- <-. eauto.
Qed.

(** WP-GIDX: the binary atom bound read as a number. *)
Lemma vngi_nat P0 : GIdx.gidx_to_nat (LazyFront.lp_ngi P0) = LazyFront.lp_ng P0.
Proof. rewrite (LazyFront.lp_ngi_eq P0). apply GIdx.gidx_to_of. Qed.

Definition vtbd (P : vprog) (d : nat) : LazyFront.tables :=
  ValueDepth.tb_at (LazyFront.lp_tb (vp_P P)) (LazyFront.lp_ngi (vp_P P)) (d - #|vp_ctx P|).

Definition vL (P : vprog) (d : nat) : LazyFront.leaf -> Prop :=
  ValueDepth.L_at (LazyFrontFacts.tbl_mem (LazyFront.lp_lists (vp_P P))) (d - #|vp_ctx P|).

Definition vfresh (P : vprog) (d : nat) : ILLazyMachine.tvalue :=
  ILLazyMachine.Taccu (ILLazyMachine.TAid (GIdx.gidx_add_nat (LazyFront.lp_ngi (vp_P P)) (d - #|vp_ctx P|))) [].

(** v6's [whnf] has no δ flag: forcing (a thunk forces at its creation flags). *)
Definition vwhnf' (n : nat) (P : vprog) (v : ILLazyMachine.tvalue) : option ILLazyMachine.tvalue := vwhnf true n v.

Definition vdec (P : vprog) (d : nat) (v : ILLazyMachine.tvalue) : option Ast.term := vdecode (vtbd P) d v.

(** [ctx_ok]: the program is a front end's answer at its recorded context
    in these declarations, and [Γ] is that context extended by assumptions. *)
Definition vctx_ok (decls : Ast.Env.global_declarations) (P : vprog) (Γ : context) : Prop :=
  vp_decls P = decls /\
  LazyEngine.reduce_front (vp_fuel P) (vp_decls P) (vp_ctx P) (vp_goal P) = Some (vp_P P) /\
  exists Γ0 Δ, Γ = Γ0 ,,, Δ /\ trans_local Γ0 = vp_ctx P /\ assumptions Δ.

(** The environment the witness chain of a held value is read in
    (WP-V2 §15, R1-nb): δ on, the program's; δ off, the body-stripped one
    (a δ-free chain, the kernel's conversion at [RedFlags] without δ). *)
Definition renvb (b : bool) (Σ : global_env_ext) (Γ : context) : global_env_ext * context :=
  if b then (Σ, Γ) else (nb Σ, nbc Γ).

Definition renv (P : vprog) (Σ : global_env_ext) (Γ : context) : global_env_ext * context :=
  renvb (vp_delta P) Σ Γ.

(** [ValueRep.rep_t] with the chain read in [renvb b] (typing stays at [Σ, Γ]). *)
Definition rep_k {cf : checker_flags} {gc : GuardChecker} (b : bool) (Σ : global_env_ext) (decls : Ast.Env.global_declarations)
  (Γ : context) (tb : LazyFront.tables) (L : LazyFront.leaf -> Prop) (v : ILLazyMachine.tvalue) (t : term) : Type :=
  ∑ r B, (ILLazyDecode.tdec v (canon (decls := decls) tb (trans r)) /\
          Forall L (LazyFront.leaves_at (LazyFront.front_level decls) decls 0 (trans r))) ×
    typing Σ Γ r B × reds_a (renvb b Σ Γ).1 (renvb b Σ Γ).2 r t.

Lemma reds_renv_incl {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) b {Γ t u} :
  reds_a (renvb b Σ Γ).1 (renvb b Σ Γ).2 t u -> reds_a Σ Γ t u.
Proof. destruct b; cbn; [exact id|exact (VGNbRed.reds_nb_incl' wfΣ)]. Qed.

Lemma rep_k_rep {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) b {decls Γ tb L v t} :
  rep_k b Σ decls Γ tb L v t -> rep_t (Σ := Σ) (decls := decls) Γ tb L v t.
Proof.
  intros (r & B & HdL & hr & rt). exists r, B. split; [exact HdL|]. split; [exact hr|exact (reds_renv_incl wfΣ b rt)].
Qed.

Lemma rep_k_on {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} {decls Γ tb L v t} :
  rep_t (Σ := Σ) (decls := decls) Γ tb L v t -> rep_k true Σ decls Γ tb L v t.
Proof. exact id. Qed.

(** [holds]'s witness (W3-HOLDS-PLAN A1, the rb-pin, as ValueInstance's):
    the value is closure-typed ([ValueTyped.vty]) at [r : B] by a derivation
    [h], and the held [t] IS the structural readback [rb h] of [h]
    ([ValueTypedReadback.rb]: [trbw_rb] makes it the code the machine reads
    back, typed at [B] and convertible to [r]).  The pin is what the view
    needs (plan §0: the frames rebuild [t] syntactically); [rb] rather than
    [r] because [trbw] β-reduces paps of λ-nests (A1).  No reduction chain
    and no witness context. *)
Definition vwit {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext)
  (P : vprog) (Γ : context) (v : ILLazyMachine.tvalue) (t : term) : Type :=
  ∑ r B (h : ValueTyped.vty Σ (vp_decls P) (vtbd P) (vL P) Γ v r B), ValueTypedReadback.rb h = t.

(** The values' invariant: the machine at [vF P], blocked atoms of the
    mode, thunks reducing at [lp_F] in the non-block fragment. *)
Abbreviation vtwf P := (ILLazyInv.twf_nb (vF P) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P))
  (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P))).

(** [holds] (plan §2.2): the invariant at the value's flags, the typed witness, and the decode. *)
Definition vholds {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (decls : Ast.Env.global_declarations)
  (P : vprog) (Γ : context) (v : ILLazyMachine.tvalue) (t : term) : Prop :=
  vctx_ok decls P Γ /\ vtwf P v /\ ∥ vwit Σ P Γ v t ∥ /\ vdec P #|Γ| v = Some (trans t).

(** [vtwf] gives V2's [twf] (the reducts' relation weakens). *)
Lemma vtwf_twf P v : vtwf P v ->
  ILLazyInv.twf (vF P) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P)) v.
Proof. exact (ILLazyInv.ktwf_rel _ _ _ _ _ _ (ILRed.ired_nb_ired _ _ _) v). Qed.

(** What a consumer at [Γ] reads: a typed witness convertible to [t], with its code and leaves. *)
Lemma rep_c_conv {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ) {P Γ v t} :
  vtwf P v -> vwit Σ P Γ v t ->
  ∥ ∑ r B, (ILLazyDecode.tdec v (canon (decls := vp_decls P) (vtbd P #|Γ|) (trans r)) /\
          Forall (vL P #|Γ|) (LazyFront.leaves_at (LazyFront.front_level (vp_decls P)) (vp_decls P) 0 (trans r))) ×
    typing Σ Γ r B × cumulSpec0 typing Σ Γ Conv r t B ∥.
Proof.
  intros Hw (r & B & h & <-).
  destruct (ValueTypedReadback.trbw_rb wfΣ hInj _ _ _ _ _ h (vtwf_twf P v Hw)) as [(_ & _ & c & _)].
  constructor. exists r, B. split; [split|split].
  - exact (ValueTyped.vty_tdec wfΣ h).
  - exact (ValueTyped.vty_leaves h).
  - exact (ValueTyped.vty_typing wfΣ hInj h).
  - exact c.
Qed.

(** The witness, typed: the held [t = rb h] is typed at [B] and
    convertible to the index [r] ([trbw_rb]).  This is the pre-pin [vwit]
    (W3b-1), which the consumers that only need the typed witness read. *)
Lemma vwit_typed {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ) {P Γ v t} :
  vtwf P v -> ∥ vwit Σ P Γ v t ∥ ->
  ∥ ∑ r B, ValueTyped.vty Σ (vp_decls P) (vtbd P) (vL P) Γ v r B × typing Σ Γ t B × cumulSpec0 typing Σ Γ Conv r t B ∥.
Proof.
  intros Hw [(r & B & h & <-)].
  destruct (ValueTypedReadback.trbw_rb wfΣ hInj _ _ _ _ _ h (vtwf_twf P v Hw)) as [(_ & ht & c & _)].
  constructor. exists r, B. exact (h, (ht, c)).
Qed.

(** A suspension with the empty environment reads back as its witness: [rb]
    of [vty_thunk] is [subst0 (rbs hs) t0] with [rbs hs = s = []], of
    [vty_gthunk] its index, and [vty_cumul] keeps both. *)
Lemma rbs_nil {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} {decls tbd Ld Γ vs s Δ}
  (hs : ValueTyped.vtys Σ decls tbd Ld Γ vs s Δ) : vs = [] -> (ValueTypedReadback.rbs hs = []) × (s = []).
Proof. destruct hs; [intros _; split; reflexivity|discriminate|discriminate]. Qed.

Lemma rb_nil_env {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} {decls tbd Ld Γ v r B}
  (h : ValueTyped.vty Σ decls tbd Ld Γ v r B) :
  forall og p th, v = ILLazyMachine.Tthunk (og, p, []) th -> ValueTypedReadback.rb h = r.
Proof.
  induction h; intros og0 p0 th0 E; try discriminate.
  - injection E; intros; subst.
    match goal with hs : ValueTyped.vtys _ _ _ _ _ _ ?s _ |- _ =>
      destruct (rbs_nil hs Logic.eq_refl) as [e1 e2];
      change (subst0 (ValueTypedReadback.rbs hs) t0 = subst0 s t0); rewrite e1, e2; reflexivity end.
  - reflexivity.
  - exact (IHh og0 p0 th0 E).
Qed.

(** ** Bridges to [ValueOrigin]'s sections *)

Lemma vtbd_eq P (Γ0 : context) : trans_local Γ0 = vp_ctx P -> tbd (vp_P P) Γ0 = vtbd P.
Proof.
  intros E. unfold tbd, vtbd. rewrite (LazyFront.lp_ngi_eq (vp_P P)). assert (#|Γ0| = #|vp_ctx P|) as ->; [|reflexivity].
  rewrite <- E. unfold trans_local. now rewrite length_map.
Qed.

Lemma vL_eq P (Γ0 : context) : trans_local Γ0 = vp_ctx P ->
  Ld Γ0 (LazyFrontFacts.tbl_mem (LazyFront.lp_lists (vp_P P))) = vL P.
Proof.
  intros E. unfold Ld, vL. assert (#|Γ0| = #|vp_ctx P|) as ->; [|reflexivity].
  rewrite <- E. unfold trans_local. now rewrite length_map.
Qed.

Section Facts.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  {decls : Ast.Env.global_declarations}
  (translated : StagedAgree.env_agree Σ.1.(declarations) decls).

Variables (P : vprog) (Γ0 : context).
Hypothesis Er : LazyEngine.reduce_front (vp_fuel P) decls (vp_ctx P) (vp_goal P) = Some (vp_P P).
Hypothesis Ec : trans_local Γ0 = vp_ctx P.

Local Abbreviation P0 := (vp_P P).
Local Abbreviation L0 := (LazyFrontFacts.tbl_mem (LazyFront.lp_lists P0)).

Lemma f_FF : LazyFrontFacts.front_facts decls (vp_ctx P) (vp_goal P) P0.
Proof. exact (LazyEngineProofs.reduce_front_facts _ _ _ _ _ Er). Qed.

Lemma f_mr : ILMachine.mr_rd (LazyFront.lp_mr P0) = LazyFront.lp_rd P0.
Proof. exact (LazyFrontFacts.fo_mr _ _ _ _ f_FF). Qed.

Lemma f_ng : forall a, L0 (LazyFront.Latom a) -> GIdx.gidx_to_nat (LazyFront.tb_atom (LazyFront.lp_tb P0) a) < LazyFront.lp_ng P0.
Proof. exact (LazyFrontFacts.fo_atom_lt _ _ _ _ f_FF). Qed.

Lemma f_body : forall g, LazyFront.lp_ng P0 <= GIdx.gidx_to_nat g -> LazyFront.lp_body P0 g = None.
Proof.
  intros g Hg. rewrite (LazyFrontFacts.fo_body _ _ _ _ f_FF). destruct (Nat.ltb_spec (GIdx.gidx_to_nat g) (LazyFront.lp_ng P0)); [lia|reflexivity].
Qed.

(** WP-GIDX: the fresh atoms past the table have no body. *)
Lemma f_body_add : forall k, LazyFront.lp_body P0 (GIdx.gidx_add_nat (LazyFront.lp_ngi P0) k) = None.
Proof. intros k. apply f_body. rewrite GIdx.gidx_to_nat_add, (LazyFront.lp_ngi_eq P0), GIdx.gidx_to_of. lia. Qed.

Lemma f_F : LazyFront.lp_F P0 = LazyFront.lazy_flags (LazyFront.lp_body P0).
Proof. exact (LazyFrontFacts.fo_F _ _ _ _ f_FF). Qed.

(** The machine flags keep every rule but δ. *)
Lemma f_vbeta : ILRed.f_beta (vF P) = true.
Proof. unfold vF. destruct (vp_delta P); cbn; rewrite f_F; reflexivity. Qed.
Lemma f_vzeta : ILRed.f_zeta (vF P) = true.
Proof. unfold vF. destruct (vp_delta P); cbn; rewrite f_F; reflexivity. Qed.
Lemma f_viota : ILRed.f_iota (vF P) = true.
Proof. unfold vF. destruct (vp_delta P); cbn; rewrite f_F; reflexivity. Qed.
Lemma f_vfix : ILRed.f_fix (vF P) = true.
Proof. unfold vF. destruct (vp_delta P); cbn; rewrite f_F; reflexivity. Qed.
Lemma f_vproj p : ILRed.f_proj (vF P) p = true.
Proof. unfold vF. destruct (vp_delta P); cbn; rewrite f_F; reflexivity. Qed.

(** The global table at the machine flags is well formed (δ on: the
    front end's [gcode] facts, as [LazyEngineProofs.link_ok]; δ off: no
    δ slot). *)
Lemma f_vlink n : ILLazyInv.gtab_ok_nb (vF P) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr P0) (LazyFront.lp_glob P0) (vlink (vF P) n P0).
Proof.
  apply ILLazySound.tlink_ok_nb; [exact (vF_delta P)|exact (vF_ired_nb P _ _)|exact (fun g h => h)|]. intros g _ Hd.
  exact (LazyFrontFacts.fo_gcode_ok _ _ _ _ f_FF g (vF_delta P g Hd)).
Qed.

(** Fix 3: the stored table is [f_vlink]'s at the program's fuel. *)
Lemma f_vG : ILLazyInv.gtab_ok_nb (vF P) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr P0) (LazyFront.lp_glob P0) (vp_G P).
Proof. rewrite vp_G_vF. exact (f_vlink (vp_fuel P)). Qed.

(** WP-V6a: the δ-on link table, at the δ-on machine flags, with the
    mode's blocked atoms. *)
Lemma f_gon : ILLazyInv.gtab_ok_nb (LazyFront.lp_F P0) (ILRed.f_delta (vF P)) (LazyFront.lp_F P0)
  (LazyFront.lp_mr P0) (LazyFront.lp_glob P0) (vp_Gon P).
Proof.
  rewrite (vp_Gon_eq P).
  apply ILLazySound.tlink_ok_nb; [exact (fun g h => h)|exact (fun t u h => h)|exact (vF_dA P)|]. intros g _ Hd.
  exact (LazyFrontFacts.fo_gcode_ok _ _ _ _ f_FF g Hd).
Qed.

Hypothesis wfΓ0 : wf_local Σ Γ0.

Lemma f_EF : LazyFrontOk.env_front decls (trans_local Γ0).
Proof. exact (LazyEngineImpl.front_env wfΣ translated (LazyEngineImpl.EnvRawWf.env_raw_of wfΣ translated) Γ0 wfΓ0). Qed.

Lemma f_FO : LazyFrontOk.front_ok decls (trans_local Γ0) (LazyFront.front_level decls) (LazyFront.lp_tb P0)
  (LazyFront.lp_rd P0) (LazyFront.lp_glob P0) (LazyFront.lp_F P0) (LazyFront.lp_body P0) L0.
Proof. pose proof f_EF as H. rewrite Ec in H |- *. exact (LazyEngineProofs.reduce_front_ok _ _ _ _ _ H Er). Qed.

Lemma f_HE : LazyFrontEnv.env_ok decls.
Proof. exact (LazyFrontOk.env_front_env_ok _ _ f_EF). Qed.

End Facts.

Lemma vctx_len {decls P Γ} : vctx_ok decls P Γ -> #|vp_ctx P| <= #|Γ|.
Proof.
  intros (_ & _ & Γ0 & Δ & -> & Ec & _). rewrite <- Ec, app_context_length. unfold trans_local. rewrite length_map. lia.
Qed.

(** ** Machine results at flags below the program's

    [rep_of_ired_a] with the value well formed (and the run) at [F' ≤ F]:
    the reflection runs at [F] after [ired_mono_flags].  The normality of
    a readback at [F] or [nodelta F]: δ on, D3's [ihnf] at [F] directly;
    δ off, [ihnf_nodelta_split], then [canon_whnf_ihnf] or [iflex_flex]
    (V2's Parts 7–8). *)

Section CoreG.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  {decls : Ast.Env.global_declarations}
  (translated : StagedAgree.env_agree Σ.1.(declarations) decls).

Local Abbreviation lvl := (LazyFront.front_level decls).

Variables (Γ : context) (tb : LazyFront.tables) (rd : ILRed.readings) (glob : GIdx.gidx -> IL.il) (F : ILRed.flags)
  (body : GIdx.gidx -> option Ast.term) (L : LazyFront.leaf -> Prop) (mr : ILMachine.mreadings).
Hypothesis FO : LazyFrontOk.front_ok decls (trans_local Γ) lvl tb rd glob F body L.
Hypothesis Emr : ILMachine.mr_rd mr = rd.

Theorem readback_whnf' (b : bool) {w B x} :
  typing Σ Γ w B -> Forall L (LazyFront.leaves_at lvl decls 0 (trans w)) ->
  ILLazyInv.twf (if b then F else nodelta F) (ILRed.f_delta (if b then F else nodelta F)) F mr glob x -> ILLazyInv.is_thunk x = false ->
  LazyReadback.trbw x = Some (canon (decls := decls) tb (trans w)) ->
  ∥ EngineSpec.whnf_s Σ Γ w + vflex_head Σ Γ w ∥.
Proof.
  intros hw HL Hw Ht Hu.
  pose proof (LazyFrontOk.fo_flags _ _ _ _ _ _ _ _ _ FO) as EF.
  assert (Hih : LazyReadbackFacts.ihnf (ILMachine.mr_rd mr) (if b then F else nodelta F) (canon (decls := decls) tb (trans w))).
  { refine (LazyReadbackFacts.trbw_hnf _ _ _ _ mr glob _ _ _ (fun g h => h) eq_refl (fun p => eq_refl) x _ Hw Ht Hu); destruct b; cbn; rewrite EF; reflexivity. }
  rewrite Emr in Hih. destruct b.
  - destruct (canon_whnf_ihnf wfΣ hInj translated Γ tb rd glob F body L FO hw HL Hih) as [H].
    constructor. left. exact H.
  - destruct (ihnf_nodelta_split rd F _ Hih) as [Hi|Hfl].
    + destruct (canon_whnf_ihnf wfΣ hInj translated Γ tb rd glob F body L FO hw HL Hi) as [H].
      constructor. left. exact H.
    + destruct (iflex_flex wfΣ translated Γ tb rd glob F body L FO _ Hfl w B hw HL eq_refl) as [H].
      constructor. right. exact H.
Qed.

End CoreG.

(** ** The clauses *)

Section Spec.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.

#[using="gcc"] Definition spec_env : Type :=
  wf Σ × Property1 Σ ×
  StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations.

Local Abbreviation holds := (vholds Σ declarations).
Local Abbreviation ctx_ok := (vctx_ok declarations).

Theorem holds_ctx : forall P Γ v t, holds P Γ v t -> ctx_ok P Γ.
Proof. intros P Γ v t [H _]. exact H. Qed.

Theorem holds_means : forall P Γ v t, holds P Γ v t -> vdec P #|Γ| v = Some (trans t).
Proof. intros P Γ v t [_ (_ & _ & H)]. exact H. Qed.

Theorem ctx_ok_load : forall delta n Γ ts P vs,
  vload delta n declarations (trans_local Γ) (map trans ts) = Some (P, vs) -> ctx_ok P Γ.
Proof.
  intros delta n Γ ts P vs E. destruct (vload_inv _ _ _ _ _ _ _ E) as (P0 & Er & -> & _).
  split; [reflexivity|]. split; [exact Er|].
  exists Γ, []. split; [reflexivity|]. split; [reflexivity|constructor].
Qed.

Theorem ctx_ok_push : forall P Γ na s A, ctx_ok P Γ -> ctx_ok P (Γ ,, vass na s A).
Proof.
  intros P Γ na s A (Ed & Er & Γ0 & Δ & -> & Ec & HΔ). split; [exact Ed|]. split; [exact Er|].
  exists Γ0, (vass na s A :: Δ). split; [reflexivity|]. split; [exact Ec|]. constructor; [reflexivity|exact HΔ].
Qed.

(** [whnf_idem]: a forced well-formed value is not a thunk. *)
Theorem whnf_idem : forall P Γ t n v v',
  holds P Γ v t -> vwhnf' n P v = Some v' -> vwhnf' n P v' = Some v'.
Proof.
  intros P Γ t n v v' [_ (Htw & _)] Hw. unfold vwhnf', vwhnf in *.
  destruct (ILLazyMachine.is_bot (ILLazyMachine.force_val v)) eqn:Eb; [discriminate|]. injection Hw as <-.
  destruct (ILLazySound.force_val_sound_nb _ _ _ _ _ v Htw (ILLazySound.is_bot_false _ Eb)) as (_ & Hnt & _).
  pose proof (LazyEngineProofs.not_thunk _ Hnt) as Ht.
  destruct (ILLazyMachine.force_val v); cbn in Ht, Eb |- *; try discriminate; reflexivity.
Qed.

(** [fresh_holds]: the level atom has no body ([twa_id]) and reads back
    as [tRel 0] through [tb_at_level]. *)
Theorem fresh_holds : forall P Γ na s A,
  ctx_ok P Γ -> wf_local Σ (Γ ,, vass na s A) ->
  holds P (Γ ,, vass na s A) (vfresh P #|Γ|) (tRel 0).
Proof.
  intros P Γ na s A Hc wfx. pose proof (vctx_len Hc) as Hle. pose proof Hc as (Ed & Er & _).
  split; [exact (ctx_ok_push P Γ na s A Hc)|].
  set (k := (#|Γ ,, vass na s A| - #|vp_ctx P|)).
  assert (Ek : k = S (#|Γ| - #|vp_ctx P|)) by (unfold k; cbn; lia).
  assert (Eg : LazyFront.tb_atom (vtbd P #|Γ ,, vass na s A|) (LazyFront.AHyp 0) = GIdx.gidx_add_nat (LazyFront.lp_ngi (vp_P P)) (#|Γ| - #|vp_ctx P|)).
  { unfold vtbd. fold k. rewrite ValueDepth.tb_at_binder by lia. f_equal. lia. }
  split; [|split].
  - constructor; [|constructor]. constructor. unfold vF. destruct (vp_delta P); [|reflexivity].
    rewrite (f_F P Er). cbn. rewrite (f_body_add P Er). reflexivity.
  - assert (ht : typing Σ (Γ ,, vass na s A) (tRel 0) (lift0 1 (decl_type (vass na s A))))
      by (apply type_Rel; [exact wfx|reflexivity]).
    constructor. exists (tRel 0), (lift0 1 (decl_type (vass na s A))).
    (* the witness is built first, then [rb] computes on it *)
    unshelve eexists. 1: {
    change (tRel 0) with (mkApps (tRel 0) []). unfold vfresh.
    apply ValueTyped.vty_accu; [|constructor|exact ht].
    apply (ValueTyped.va_id _ _ _ _ _ _ _ (lift0 1 (decl_type (vass na s A)))); [reflexivity| |exact ht].
    split; [|split].
    + unfold ValueTyped.tsd. cbn [mkApps trans]. rewrite LazyReflect.tr_rel. cbn [Nat.ltb]. rewrite Nat.sub_0_r, Eg.
      reflexivity.
    + cbn [mkApps trans]. rewrite LazyReflect.lv_rel. cbn. constructor; [|constructor]. unfold vL. fold k. cbn. left. lia.
    + reflexivity. }
    reflexivity.
  - unfold vdec, vdecode. cbn. rewrite GIdx.gidx_ltb_spec, GIdx.gidx_to_nat_add.
    destruct (Nat.ltb_spec (GIdx.gidx_to_nat (LazyFront.lp_ngi (vp_P P)) + (#|Γ| - #|vp_ctx P|)) (GIdx.gidx_to_nat (LazyFront.lp_ngi (vp_P P)))); [lia|].
    rewrite GIdx.gidx_diff_spec, GIdx.gidx_to_nat_add. cbn. do 2 f_equal. lia.
Qed.

(** [load_holds]: [load_rep1] + [load_means1]'s argument, per goal of the
    list (its leaves are leaves of the packed goal; its code is scoped
    since the packed code is). *)
Section Goal.
Hypothesis HS : spec_env.
Variables (delta : bool) (n : nat) (Γ : context) (g : Ast.term) (P0 : LazyFront.lazy_prog).
Hypothesis Er : LazyEngine.reduce_front n declarations (trans_local Γ) g = Some P0.
Local Abbreviation P := (mkvprog P0 declarations (trans_local Γ) n g delta).
Local Abbreviation L0 := (LazyFrontFacts.tbl_mem (LazyFront.lp_lists P0)).

Lemma goal_holds t A : typing Σ Γ t A ->
  Forall L0 (LazyFront.leaves_at (LazyFront.front_level declarations) declarations 0 (trans t)) ->
  IL.iscoped (GIdx.gidx_of_nat (LazyFront.lp_ng P0)) 0 (vcode P0 declarations (trans t)) = true ->
  holds P Γ (vthunk (vF P) n P0 (vcode P0 declarations (trans t))) t.
Proof.
  destruct HS as (wfΣ & hInj & translated). intros ht HL Hs.
  pose proof (wf_local_closed_context (typing_wf_local ht)) as _.
  pose proof (typing_wf_local ht) as wfΓ.
  assert (Hc : ctx_ok P Γ).
  { split; [reflexivity|]. split; [exact Er|]. exists Γ, []. split; [reflexivity|]. split; [reflexivity|constructor]. }
  pose proof (f_FO wfΣ translated P Γ Er eq_refl wfΓ) as FO0. cbn [vp_P] in FO0.
  destruct (prog_at_ext P0 Γ L0 (f_HE wfΣ translated Γ wfΓ) FO0 (f_mr P Er) (f_ng P Er) (f_body P Er) [] (Forall_nil _))
    as [FO Emr].
  cbn [app_context app] in FO.
  pose proof (vtbd_eq P Γ eq_refl) as Etb. pose proof (vL_eq P Γ eq_refl) as EL. cbn [vp_P vp_decls] in Etb, EL.
  assert (Hcl : IL.iclosed 0 (vcode P0 declarations (trans t)) = true /\ IL.ifix_ok (vcode P0 declarations (trans t)) = true).
  { unfold IL.iscoped in Hs. apply andb_prop in Hs as [Hs _]. apply andb_prop in Hs as [H1 H2]. auto. }
  assert (Ecode : IL.strip (vcode P0 declarations (trans t)) = canon (decls := declarations) (tbd P0 Γ #|Γ|) (trans t)).
  { unfold vcode. rewrite LazyReflect.strip_tr. unfold canon, tbd. rewrite Nat.sub_diag.
    rewrite <- (PCUICLiftSubst.lift0_id t 0) at 2. rewrite OriginSyntactic.tred_trans_lift.
    symmetry. apply (ValueDepth.tr_lift2 declarations (f_HE wfΣ translated Γ wfΓ) _ _ (ValueDepth.tb_at_agree _ _ 0)).
    apply ValueDepth.tb_at_lift. }
  assert (HL' : Forall (Ld Γ L0 #|Γ|) (LazyFront.leaves_at (LazyFront.front_level declarations) declarations 0 (trans t))).
  { apply Forall_forall. intros l Hl'. unfold Ld. rewrite Nat.sub_diag. apply L_at_0.
    exact (proj1 (Forall_forall _ _) HL l Hl'). }
  assert (Hd : ILLazyDecode.tdec (vthunk (vF P) n P0 (vcode P0 declarations (trans t))) (canon (decls := declarations) (tbd P0 Γ #|Γ|) (trans t))).
  { rewrite <- Ecode. unfold vthunk.
    replace (IL.strip (vcode P0 declarations (trans t))) with (ILDecode.dsubst [] 0 (vcode P0 declarations (trans t)))
      by (unfold ILDecode.dsubst; apply IL.isubst_nil).
    constructor; [constructor|]. exact (proj1 Hcl). }
  pose proof (f_vlink P Er n) as Hgt.
  split; [exact Hc|]. cbn [vp_P vp_decls]. split; [|split].
  - unfold vthunk.
    constructor; [constructor|split; [exact (proj1 Hcl)|exact (proj2 Hcl)]|].
    rewrite Thunk.Thunk.force_delay.
    set (w := ILLazyMachine.whnf _ _ ILLazyMachine.gr_none ILLazyMachine.hk_none _ _ _ _).
    destruct (ILLazyMachine.is_bot w) eqn:Eb.
    + left. destruct w; try discriminate. reflexivity.
    + right. pose proof (ILLazySound.is_bot_false _ Eb) as Hne.
      destruct (ILLazySound.whnf_sound_nb _ _ _ _ _ (vF_ired_nb _ _ _) n _ _ [] Hgt
        (Forall_nil _) (proj1 Hcl) (proj2 Hcl) Hne) as (Hw & Hnt & Hdw).
      split; [exact Hw|]. split; [exact (LazyEngineProofs.not_thunk _ Hnt)|].
      intros T HT. inversion HT as [| | |p0 e0 th0 es Hes Hc0 E1 E2| | | |]; subst.
      inversion Hes; subst. exact (Hdw [] ILLazyDecode.tds_nil).
  - constructor. exists t, A.
    assert (Hty : ValueTypedMain.gtyped_at (Σ := Σ) declarations (ValueTypedInst.itbd (trans_local Γ) P0)
                    (ValueTypedInst.iLd (trans_local Γ) P0) (Γ ,,, []) (vlink (vF P) n P0)).
    { unfold vlink. apply (ValueTypedInst.loaded_vt_tlink wfΣ hInj translated n Γ g P0 Er wfΓ
        (vF P) (ILRed.f_delta (vF P)) (LazyFront.lp_F P0) (LazyFront.lp_glob P0)
        (vF_delta P) (vF_delta P) (vF_ired_nb P _ _) (fun g0 h => h) [] (LazyFront.lp_ng P0) n (Forall_nil _)).
      intros g0 _ Hd0. exact (LazyFrontFacts.fo_gcode_ok _ _ _ _ (f_FF P Er) g0 (vF_delta P g0 Hd0)). }
    assert (Hcode : ValueTyped.code_at declarations (vtbd P) (vL P) Γ #|@nil context_decl| (vcode P0 declarations (trans t)) t).
    { split; [|split].
      - cbn [length]. unfold ValueTyped.tsd. rewrite Ecode, <- Etb. reflexivity.
      - cbn [length vp_decls]. rewrite <- EL. exact HL'.
      - unfold vcode. apply ValueTypedInst.nmh_trans_at. }
    pose proof (ValueTypedInst.loaded_vsusp_vty wfΣ hInj translated n Γ g P0 Er wfΓ
        (vF P) (ILRed.f_delta (vF P)) (LazyFront.lp_F P0) (LazyFront.lp_glob P0)
        (vF_ired_nb P _ _) Γ n (vlink (vF P) n P0) (vcode P0 declarations (trans t)) []
        [] [] t A Hgt (Forall_nil _) (proj1 Hcl) (proj2 Hcl) Hty ltac:(constructor) Hcode ht) as Hv.
    rewrite !PCUICLiftSubst.subst_empty in Hv. exists Hv. exact (rb_nil_env Hv None _ _ Logic.eq_refl).
  - unfold vdec, vdecode. rewrite <- Etb. unfold vthunk.
    rewrite LazyReadbackFacts.trbw_thunk, LazyReadbackFacts.trbws_nil.
    replace (ILDecode.dsubst [] 0 (vcode P0 declarations (trans t))) with (canon (decls := declarations) (tbd P0 Γ #|Γ|) (trans t)).
    + f_equal. exact (canon_back wfΣ translated Γ _ _ _ _ _ _ FO ht HL').
    + rewrite <- Ecode. unfold ILDecode.dsubst. symmetry. apply IL.isubst_nil.
Qed.

End Goal.

Lemma iscoped_args ng (h : IL.il) (args : list IL.il) a : IL.iscoped ng 0 (IL.mkIApps h args) = true -> In a args ->
  IL.iscoped ng 0 a = true.
Proof.
  unfold IL.iscoped. rewrite IL.iclosed_mkIApps, LazyFrontTotal.ifix_ok_mkIApps. intros H Ha.
  apply andb_prop in H as [H Hat]. apply andb_prop in H as [Hc Hf].
  apply andb_prop in Hc as [_ Hc]. apply andb_prop in Hf as [_ Hf].
  rewrite forallb_forall in Hc, Hf, Hat. rewrite (Hc a Ha), (Hf a Ha). cbn. apply forallb_forall. intros g Hg.
  apply Hat. apply LazyFrontTotal.atoms_of_mkIApps. right. eauto.
Qed.

Lemma iscoped_delay ng π a p : IL.iscoped ng 0 (LazyFront.delay π a p) = true -> IL.iscoped ng 0 p = true.
Proof. unfold LazyFront.delay. destruct (π a); [|auto]. unfold IL.iscoped. cbn. auto. Qed.

Lemma Forall2_map_typed {X} (R : X -> term -> Prop) (f : term -> X) Γ : forall ts As,
  All2 (fun t A => typing Σ Γ t A) ts As -> (forall t A, In t ts -> typing Σ Γ t A -> R (f t) t) ->
  Forall2 R (map f ts) ts.
Proof.
  induction 1 as [|t A ts As ht _ IH]; intros H; cbn; constructor.
  - exact (H t A (or_introl eq_refl) ht).
  - apply IH. intros t' A' Ht' ht'. exact (H t' A' (or_intror Ht') ht').
Qed.

Theorem load_holds : spec_env -> forall delta n Γ ts As P vs,
  All2 (fun t A => typing Σ Γ t A) ts As ->
  vload delta n declarations (trans_local Γ) (map trans ts) = Some (P, vs) ->
  Forall2 (fun v t => holds P Γ v t) vs ts.
Proof.
  intros HS delta n Γ ts As P vs HT E. destruct (vload_inv _ _ _ _ _ _ _ E) as (P0 & Er & -> & ->).
  pose proof (f_FF (mkvprog P0 declarations (trans_local Γ) n (goal_of (map trans ts)) delta) Er) as FF. cbn in FF.
  assert (Hmem : forall t, In t ts -> forall l, In l (LazyFront.leaves_at (LazyFront.front_level declarations) declarations 0 (trans t)) ->
            LazyFrontFacts.tbl_mem (LazyFront.lp_lists P0) l).
  { intros t Ht l Hl. apply (LazyFrontFacts.fo_mem_goal _ _ _ _ FF). destruct ts as [|t0 ts0]; [destruct Ht|].
    change (goal_of (map trans (t0 :: ts0))) with (Ast.tApp (Ast.tSort Sort.type0) (map trans (t0 :: ts0))).
    rewrite LazyReflect.lv_app. apply in_or_app. right.
    apply in_concat. exists (LazyFront.leaves_at (LazyFront.front_level declarations) declarations 0 (trans t)).
    split; [|exact Hl]. rewrite map_map. apply (in_map (fun x => LazyFront.leaves_at (LazyFront.front_level declarations) declarations 0 (trans x))). exact Ht. }
  assert (Hsc : forall t, In t ts -> IL.iscoped (GIdx.gidx_of_nat (LazyFront.lp_ng P0)) 0 (vcode P0 declarations (trans t)) = true).
  { intros t Ht. pose proof (LazyFrontFacts.fo_scoped _ _ _ _ FF) as Hs. rewrite (LazyFrontFacts.fo_code _ _ _ _ FF) in Hs.
    destruct ts as [|t0 ts0]; [destruct Ht|].
    change (goal_of (map trans (t0 :: ts0))) with (Ast.tApp (Ast.tSort Sort.type0) (map trans (t0 :: ts0))) in Hs.
    rewrite LazyReflect.tr_app in Hs.
    apply (iscoped_delay _ LazyFront.lazy_policy (trans t)).
    apply (iscoped_args _ _ _ _ Hs). rewrite map_map.
    apply (in_map (fun x => LazyFront.delay LazyFront.lazy_policy (trans x) (LazyFront.trans_at declarations (LazyFront.lp_tb P0) (LazyFront.front_level declarations) LazyFront.lazy_policy 0 (trans x)))). exact Ht. }
  clear E. rewrite map_map. apply (Forall2_map_typed _ _ Γ ts As HT). intros t A Ht ht.
  apply (goal_holds HS delta n Γ _ P0 Er t A ht); [|exact (Hsc t Ht)].
  apply Forall_forall. exact (Hmem t Ht).
Qed.

(** The program's facts at a context it knows. *)
Lemma inst_at0 : spec_env -> forall P Γ,
  ctx_ok P Γ -> wf_local Σ Γ ->
  LazyFrontOk.front_ok declarations (trans_local Γ) (LazyFront.front_level declarations) (vtbd P #|Γ|) (LazyFront.lp_rd (vp_P P))
    (LazyFront.lp_glob (vp_P P)) (LazyFront.lp_F (vp_P P)) (LazyFront.lp_body (vp_P P)) (vL P #|Γ|) /\
  ILMachine.mr_rd (LazyFront.lp_mr (vp_P P)) = LazyFront.lp_rd (vp_P P).
Proof.
  intros (wfΣ & hInj & translated) P Γ (Ed & Er & Γ0 & Δ & -> & Ec & HΔ) wfΓ. rewrite Ed in Er.
  pose proof (wf_local_app_l _ _ _ wfΓ) as wfΓ0.
  destruct (prog_at_ext (vp_P P) Γ0 _ (f_HE wfΣ translated Γ0 wfΓ0) (f_FO wfΣ translated P Γ0 Er Ec wfΓ0)
    (f_mr P Er) (f_ng P Er) (f_body P Er) Δ HΔ) as [FO Emr].
  rewrite (vtbd_eq P Γ0 Ec), (vL_eq P Γ0 Ec) in FO. split; assumption.
Qed.

(** The typed machine at a context the program knows ([ValueTypedInst]'s
    loaded instance at the program's loaded context [Γ0], [vctx_ok]). *)
Lemma vty_force_at : spec_env -> forall P Γ v r B, ctx_ok P Γ -> wf_local Σ Γ ->
  ValueTyped.vty Σ (vp_decls P) (vtbd P) (vL P) Γ v r B -> ILLazyMachine.force_val v <> ILLazyMachine.Tbot ->
  ∥ ∑ r', ValueTyped.vty Σ (vp_decls P) (vtbd P) (vL P) Γ (ILLazyMachine.force_val v) r' B × cumulSpec0 typing Σ Γ Conv r r' B ∥.
Proof.
  intros (wfΣ & hInj & translated) P Γ v r B (Ed & Er & Γ0 & Δ & EΓ & Ec & _) wfΓ.
  subst Γ. pose proof (wf_local_app_l _ _ _ wfΓ) as wfΓ0.
  destruct P as [P0 d c fu g dl Gon HGon G HG dc Hdc]; cbn [vp_decls vp_ctx vp_P vp_fuel vp_goal] in *. subst d c.
  intros h Hne. constructor.
  exact (ValueTypedInst.loaded_vt_force_val wfΣ hInj translated fu Γ0 g P0 Er wfΓ0 (LazyFront.lp_F P0) _ v r B h Hne).
Qed.

(** The machine table at a context the program knows: well formed in the
    non-block fragment ([f_vG]) and typed ([ValueTypedInst.loaded_vt_tlink];
    [vctx_ok]'s [Δ] has no bodies). *)
Lemma vty_G_at : spec_env -> forall P Γ, ctx_ok P Γ -> wf_local Σ Γ ->
  ILLazyInv.gtab_ok_nb (vF P) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P))
    (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P)) (vp_G P) /\
  ∥ ValueTypedMain.gtyped_at (Σ := Σ) (vp_decls P) (vtbd P) (vL P) Γ (vp_G P) ∥.
Proof.
  intros (wfΣ & hInj & translated) P Γ (Ed & Er & Γ0 & Δ & EΓ & Ec & HΔ) wfΓ.
  rewrite Ed in Er. split; [exact (f_vG P Er)|].
  pose proof (f_FF P Er) as FF.
  constructor. subst Γ. pose proof (wf_local_app_l _ _ _ wfΓ) as wfΓ0. rewrite vp_G_vF.
  pose proof (vF_delta P) as HdP. pose proof (vF_ired_nb P (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P))) as HrP.
  revert HdP HrP FF. rewrite <- Ed.
  destruct P as [P0 d c fu g dl Gon HGon G HG dc Hdc]; cbn [vF vp_decls vp_ctx vp_P vp_fuel vp_goal vp_G vp_delta] in *. subst d c.
  intros HdP HrP FF. unfold vlink.
  apply (ValueTypedInst.loaded_vt_tlink wfΣ hInj translated fu Γ0 g P0 Er wfΓ0
    _ _ (LazyFront.lp_F P0) (LazyFront.lp_glob P0)
    HdP HdP HrP (fun g0 h => h) Δ (LazyFront.lp_ng P0) fu
    (proj1 (ValueTypedInst.assumptions_Forall_nobody Δ) HΔ)).
  intros g0 _ Hd0. exact (LazyFrontFacts.fo_gcode_ok _ _ _ _ FF g0 (HdP g0 Hd0)).
Qed.

(** [apply] at the machine table, typed ([ValueTypedInst.loaded_vt_apply]). *)
Lemma vty_apply_at : spec_env -> forall m P Γ v vs T R, ctx_ok P Γ -> wf_local Σ Γ ->
  vtwf P v -> Forall (vtwf P) vs ->
  ValueTypedRowsEval.capply (Σ := Σ) (vp_decls P) (vtbd P) (vL P) Γ v vs T R ->
  ILLazyMachine.apply (vF P) (LazyFront.lp_mr (vp_P P)) ILLazyMachine.gr_none ILLazyMachine.hk_none m (vp_G P) v vs
    <> ILLazyMachine.Tbot ->
  ∥ ∑ t', ValueTyped.vty Σ (vp_decls P) (vtbd P) (vL P) Γ
      (ILLazyMachine.apply (vF P) (LazyFront.lp_mr (vp_P P)) ILLazyMachine.gr_none ILLazyMachine.hk_none m (vp_G P) v vs)
      t' R × cumulSpec0 typing Σ Γ Conv T t' R ∥.
Proof.
  intros HS m P Γ v vs T R Hc wfΓ hv hvs hca hne.
  destruct (vty_G_at HS P Γ Hc wfΓ) as [hG [hGt]].
  destruct HS as (wfΣ & hInj & translated).
  destruct Hc as (Ed & Er & Γ0 & Δ & EΓ & Ec & _).
  subst Γ. pose proof (wf_local_app_l _ _ _ wfΓ) as wfΓ0.
  pose proof (vF_ired_nb P (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P))) as HrP.
  revert hv hvs hca hne hG hGt HrP.
  destruct P as [P0 d c fu g dl Gon HGon G HG dc Hdc]; cbn [vF vp_decls vp_ctx vp_P vp_fuel vp_goal vp_G vp_delta] in *. subst d c.
  intros hv hvs hca hne hG hGt HrP.
  constructor.
  exact (ValueTypedInst.loaded_vt_apply wfΣ hInj translated fu Γ0 g P0 Er wfΓ0
    _ _ (LazyFront.lp_F P0) (LazyFront.lp_glob P0) HrP _ m G v vs T R hG hv hvs hGt hca hne).
Qed.

(** [whnf] at the program's table, typed ([ValueTypedInst.loaded_vt_whnf]),
    at the machine flags [vF P] (the twin of [ValueInstance.vty_whnf_at]). *)
Lemma vty_whnf_at : spec_env -> forall m P Γ c env T R, ctx_ok P Γ -> wf_local Σ Γ ->
  Forall (vtwf P) env ->
  IL.iclosed #|env| c = true -> IL.ifix_ok c = true ->
  ValueTypedRowsEval.ceval (Σ := Σ) (vp_decls P) (vtbd P) (vL P) Γ c env [] T R ->
  ILLazyMachine.whnf (vF P) (LazyFront.lp_mr (vp_P P)) ILLazyMachine.gr_none ILLazyMachine.hk_none m (vp_G P) c env
    <> ILLazyMachine.Tbot ->
  ∥ ∑ t', ValueTyped.vty Σ (vp_decls P) (vtbd P) (vL P) Γ
      (ILLazyMachine.whnf (vF P) (LazyFront.lp_mr (vp_P P)) ILLazyMachine.gr_none ILLazyMachine.hk_none m (vp_G P) c env)
      t' R × cumulSpec0 typing Σ Γ Conv T t' R ∥.
Proof.
  intros HS m P Γ c env T R Hc wfΓ henv hcl hfx hce hne.
  destruct (vty_G_at HS P Γ Hc wfΓ) as [hG [hGt]].
  destruct HS as (wfΣ & hInj & translated).
  destruct Hc as (Ed & Er & Γ0 & Δ & EΓ & Ec & _).
  subst Γ. pose proof (wf_local_app_l _ _ _ wfΓ) as wfΓ0.
  pose proof (vF_ired_nb P (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P))) as HrP.
  revert henv hce hne hG hGt HrP.
  destruct P as [P0 d c0 fu g dl Gon HGon G HG dc Hdc]; cbn [vF vp_decls vp_ctx vp_P vp_fuel vp_goal vp_G vp_delta] in *. subst d c0.
  intros henv hce hne hG hGt HrP.
  constructor.
  exact (ValueTypedInst.loaded_vt_whnf wfΣ hInj translated fu Γ0 g P0 Er wfΓ0
    _ _ (LazyFront.lp_F P0) (LazyFront.lp_glob P0) HrP _ m G c env T R hG henv hcl hfx hGt hce hne).
Qed.

(** [eval] at the program's table, typed ([ValueTypedInst.loaded_vt_eval]),
    at the machine flags [vF P] (the twin of [ValueInstance.vty_eval_at]). *)
Lemma vty_eval_at : spec_env -> forall m P Γ c env args T R, ctx_ok P Γ -> wf_local Σ Γ ->
  Forall (vtwf P) env -> Forall (vtwf P) args ->
  IL.iclosed #|env| c = true -> IL.ifix_ok c = true ->
  ValueTypedRowsEval.ceval (Σ := Σ) (vp_decls P) (vtbd P) (vL P) Γ c env args T R ->
  ILLazyMachine.eval (vF P) (LazyFront.lp_mr (vp_P P)) ILLazyMachine.gr_none ILLazyMachine.hk_none m (vp_G P) c env args
    <> ILLazyMachine.Tbot ->
  ∥ ∑ t', ValueTyped.vty Σ (vp_decls P) (vtbd P) (vL P) Γ
      (ILLazyMachine.eval (vF P) (LazyFront.lp_mr (vp_P P)) ILLazyMachine.gr_none ILLazyMachine.hk_none m (vp_G P) c env args)
      t' R × cumulSpec0 typing Σ Γ Conv T t' R ∥.
Proof.
  intros HS m P Γ c env args T R Hc wfΓ henv hargs hcl hfx hce hne.
  destruct (vty_G_at HS P Γ Hc wfΓ) as [hG [hGt]].
  destruct HS as (wfΣ & hInj & translated).
  destruct Hc as (Ed & Er & Γ0 & Δ & EΓ & Ec & _).
  subst Γ. pose proof (wf_local_app_l _ _ _ wfΓ) as wfΓ0.
  pose proof (vF_ired_nb P (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P))) as HrP.
  revert henv hargs hce hne hG hGt HrP.
  destruct P as [P0 d c0 fu g dl Gon HGon G HG dc Hdc]; cbn [vF vp_decls vp_ctx vp_P vp_fuel vp_goal vp_G vp_delta] in *. subst d c0.
  intros henv hargs hce hne hG hGt HrP.
  constructor.
  exact (ValueTypedInst.loaded_vt_eval wfΣ hInj translated fu Γ0 g P0 Er wfΓ0
    _ _ (LazyFront.lp_F P0) (LazyFront.lp_glob P0) HrP _ m G c env args T R hG henv hargs hcl hfx hGt hce hne).
Qed.

(** A closure-typed well-formed value holds of the structural readback
    [rb h] of its derivation ([ValueTypedReadback.trbw_rb]: the machine's
    readback is the code of [rb h]; the decode by [canon_back]). *)
Lemma holds_of_vty_full : spec_env -> forall P Γ w r B, ctx_ok P Γ -> wf_local Σ Γ ->
  vtwf P w -> forall h : ValueTyped.vty Σ (vp_decls P) (vtbd P) (vL P) Γ w r B,
  ∥ holds P Γ w (ValueTypedReadback.rb h) × cumulSpec0 typing Σ Γ Conv r (ValueTypedReadback.rb h) B ×
    LazyReadback.trbw w = Some (canon (decls := declarations) (vtbd P #|Γ|) (trans (ValueTypedReadback.rb h))) ×
    typing Σ Γ (ValueTypedReadback.rb h) B ×
    Forall (vL P #|Γ|) (LazyFront.leaves_at (LazyFront.front_level declarations) declarations 0 (trans (ValueTypedReadback.rb h))) ∥.
Proof.
  intros HS P Γ w r B Hc wfΓ Hw h. pose proof HS as (wfΣ & hInj & translated). pose proof Hc as (Ed & _).
  destruct (inst_at0 HS P Γ Hc wfΓ) as [FO _].
  destruct (ValueTypedReadback.trbw_rb wfΣ hInj _ _ _ _ _ h (vtwf_twf P w Hw)) as [(Hx & hu & c & HLu)].
  set (u := ValueTypedReadback.rb h) in *.
  rewrite Ed in Hx, HLu. unfold ValueTyped.tsd in Hx.
  constructor. split; [|split; [exact c|split; [exact Hx|split; [exact hu|exact HLu]]]].
  split; [exact Hc|]. split; [exact Hw|]. split.
  - constructor. exists r, B, h. reflexivity.
  - unfold vdec, vdecode. rewrite Hx. f_equal. exact (canon_back wfΣ translated Γ _ _ _ _ _ _ FO hu HLu).
Qed.

(** The [ValueInstance] shapes of [holds_of_vty_full]. *)
Lemma holds_of_vty_rb : spec_env -> forall P Γ w r B, ctx_ok P Γ -> wf_local Σ Γ ->
  vtwf P w -> forall h : ValueTyped.vty Σ (vp_decls P) (vtbd P) (vL P) Γ w r B,
  holds P Γ w (ValueTypedReadback.rb h) /\
  ∥ typing Σ Γ (ValueTypedReadback.rb h) B × cumulSpec0 typing Σ Γ Conv r (ValueTypedReadback.rb h) B ∥.
Proof.
  intros HS P Γ w r B Hc wfΓ Hw h. pose proof HS as (wfΣ & hInj & translated). pose proof Hc as (Ed & _).
  destruct (inst_at0 HS P Γ Hc wfΓ) as [FO _].
  destruct (ValueTypedReadback.trbw_rb wfΣ hInj _ _ _ _ _ h (vtwf_twf P w Hw)) as [(Hx & hu & c & HLu)].
  remember (ValueTypedReadback.rb h) as u eqn:Eu.
  rewrite Ed in Hx, HLu. unfold ValueTyped.tsd in Hx.
  split; [|constructor; exact (hu, c)].
  split; [exact Hc|]. split; [exact Hw|]. split.
  - constructor. exists r, B, h. exact (eq_sym Eu).
  - unfold vdec, vdecode. rewrite Hx. f_equal. exact (canon_back wfΣ translated Γ _ _ _ _ _ _ FO hu HLu).
Qed.

Lemma holds_of_vty : spec_env -> forall P Γ w r B, ctx_ok P Γ -> wf_local Σ Γ ->
  vtwf P w -> ValueTyped.vty Σ (vp_decls P) (vtbd P) (vL P) Γ w r B ->
  ∥ ∑ u, holds P Γ w u × cumulSpec0 typing Σ Γ Conv r u B ∥.
Proof.
  intros HS P Γ w r B Hc wfΓ Hw h. destruct (holds_of_vty_rb HS P Γ w r B Hc wfΓ Hw h) as [Hh [(_ & c)]].
  constructor. exists (ValueTypedReadback.rb h). exact (Hh, c).
Qed.

(** [vty] under weakening by assumptions past the loaded context
    ([ValueTypedWeaken.vty_weaken] at [k0 := #|vp_ctx P|]). *)
Lemma vty_lift_at : spec_env -> forall P Γ Δ v r B, ctx_ok P Γ -> wf_local Σ (Γ ,,, Δ) ->
  ValueTyped.vty Σ (vp_decls P) (vtbd P) (vL P) Γ v r B ->
  ValueTyped.vty Σ (vp_decls P) (vtbd P) (vL P) (Γ ,,, Δ) v (lift0 #|Δ| r) (lift0 #|Δ| B).
Proof.
  intros (wfΣ & hInj & translated) P Γ Δ v r B Hc wfx h.
  pose proof (vctx_len Hc) as Hle.
  assert (HE : LazyFrontEnv.env_ok (vp_decls P)).
  { destruct Hc as (Ed & _ & Γ0 & Δ0 & EΓ & _). rewrite Ed. subst Γ. exact (f_HE wfΣ translated Γ0 (wf_local_app_l _ _ _ (wf_local_app_l _ _ _ wfx))). }
  exact (ValueTypedWeaken.vty_weaken wfΣ HE #|vp_ctx P|
    (fun k m hk => ValueTypedWeaken.tb_at_shift_ok _ _ _ k m hk)
    (fun k m l hk => ValueTypedWeaken.L_at_shift_ok _ _ k m l hk) Hle wfx h).
Qed.

(** [vty_lift_at] with the readback: the weakened witness reads back to
    the weakened readback ([ValueTypedWeaken.vty_lift_rb]). *)
Lemma vty_lift_rb_at : spec_env -> forall P Γ Δ v r B, ctx_ok P Γ -> wf_local Σ (Γ ,,, Δ) ->
  forall h : ValueTyped.vty Σ (vp_decls P) (vtbd P) (vL P) Γ v r B,
  ∑ h' : ValueTyped.vty Σ (vp_decls P) (vtbd P) (vL P) (Γ ,,, Δ) v (lift0 #|Δ| r) (lift0 #|Δ| B),
    ValueTypedReadback.rb h' = lift0 #|Δ| (ValueTypedReadback.rb h).
Proof.
  intros (wfΣ & hInj & translated) P Γ Δ v r B Hc wfx h.
  pose proof (vctx_len Hc) as Hle.
  assert (HE : LazyFrontEnv.env_ok (vp_decls P)).
  { destruct Hc as (Ed & _ & Γ0 & Δ0 & EΓ & _). rewrite Ed. subst Γ. exact (f_HE wfΣ translated Γ0 (wf_local_app_l _ _ _ (wf_local_app_l _ _ _ wfx))). }
  exact (ValueTypedWeaken.vty_lift_rb wfΣ HE #|vp_ctx P|
    (fun k m hk => ValueTypedWeaken.tb_at_shift_ok _ _ _ k m hk)
    (fun k m l hk => ValueTypedWeaken.L_at_shift_ok _ _ k m l hk) Hle wfx h).
Qed.

(** [whnf_holds]: forcing; the typed machine types the forced value
    ([vty_force_at]), its readback is a typed term convertible to the
    witness ([holds_of_vty]), and the answer's readback is [whnf_s] or a
    flex head ([readback_whnf']). *)
Theorem whnf_holds : spec_env -> forall n P Γ t A v v',
  typing Σ Γ t A -> holds P Γ v t ->
  vwhnf' n P v = Some v' ->
  ∥ ∑ u, holds P Γ v' u × cumulSpec0 typing Σ Γ Conv t u A × (EngineSpec.whnf_s Σ Γ u + vflex_head Σ Γ u) ∥.
Proof.
  intros HS n P Γ t A v v' ht [Hc (Htw & [(r & B & h & <-)] & Hdec)] Hw.
  pose proof HS as (wfΣ & hInj & translated).
  pose proof (typing_wf_local ht) as wfΓ.
  destruct (ValueTypedReadback.trbw_rb wfΣ hInj _ _ _ _ _ h (vtwf_twf P v Htw)) as [(_ & _ & crt & _)].
  destruct (inst_at0 HS P Γ Hc wfΓ) as [FO Emr].
  unfold vwhnf', vwhnf in Hw.
  destruct (ILLazyMachine.is_bot (ILLazyMachine.force_val v)) eqn:Eb; [discriminate|]. injection Hw as <-.
  pose proof (ILLazySound.is_bot_false _ Eb) as Hne.
  destruct (ILLazySound.force_val_sound_nb _ _ _ _ _ v Htw Hne) as (Hw' & Hnt & _).
  destruct (vty_force_at HS P Γ v r B Hc wfΓ h Hne) as [(r1 & h1 & c1)].
  destruct (holds_of_vty_full HS P Γ _ r1 B Hc wfΓ Hw' h1) as [(Hu & c2 & Hx & hu & HLu)].
  destruct (readback_whnf' wfΣ hInj translated Γ _ _ _ _ _ _ _ FO Emr (vp_delta P) hu HLu (vtwf_twf P _ Hw')
    (LazyEngineProofs.not_thunk _ Hnt) Hx) as [Hnf].
  pose proof (ValueTypedSubst.conv_trans wfΣ (ValueTypedSubst.conv_sym crt) (ValueTypedSubst.conv_trans wfΣ c1 c2)) as ctu.
  constructor. exists (ValueTypedReadback.rb h1). split; [exact Hu|split; [exact (ValueTypedSubst.conv_at wfΣ ctu ht)|exact Hnf]].
Qed.

(** [holds_lift] (G1): the witness weakened ([weakening]), its reduction
    weakened step by step (M-a, [Red1aRename.red1a_lift0] on typed terms). *)
Theorem holds_lift : spec_env -> forall P Γ Δ v t,
  holds P Γ v t -> assumptions Δ -> wf_local Σ (Γ ,,, Δ) ->
  holds P (Γ ,,, Δ) v (lift0 #|Δ| t).
Proof.
  intros HS P Γ Δ v t [Hc (Htw & [(r & B & h & <-)] & Hd)] HΔ wfx.
  pose proof HS as (wfΣ & hInj & translated).
  destruct (vty_lift_rb_at HS P Γ Δ v r B Hc wfx h) as (hx & Exr).
  set (t := ValueTypedReadback.rb h) in *. clearbody t.
  pose proof Hc as (Ed & Er & Γ0 & Δ0 & EΓ & Ec & HΔ0). rewrite Ed in Er. subst Γ.
  pose proof (wf_local_app_l _ _ _ (wf_local_app_l _ _ _ wfx)) as wfΓ0.
  set (HE := f_HE wfΣ translated Γ0 wfΓ0).
  assert (Hc' : ctx_ok P (Γ0 ,,, Δ0 ,,, Δ)).
  { split; [exact Ed|]. split; [rewrite Ed; exact Er|]. exists Γ0, (Δ0 ,,, Δ).
    split; [unfold app_context; apply app_assoc|]. split; [exact Ec|]. unfold app_context; apply List.Forall_app; split; assumption. }
  destruct (inst_at0 HS P _ Hc (wf_local_app_l _ _ _ wfx)) as [FO Emr].
  destruct (inst_at0 HS P _ Hc' wfx) as [FO' _].
  assert (Ek : #|Γ0 ,,, Δ0 ,,, Δ| - #|vp_ctx P| = (#|Δ| + (#|Γ0 ,,, Δ0| - #|vp_ctx P|))%nat).
  { rewrite <- Ec, !app_context_length. unfold trans_local. rewrite length_map. lia. }
  (* the code at depth d is the code of the lifted term at depth d + #|Δ| *)
  assert (Ecode : forall w, canon (decls := declarations) (vtbd P #|Γ0 ,,, Δ0|) (trans w) =
                  canon (decls := declarations) (vtbd P #|Γ0 ,,, Δ0 ,,, Δ|) (trans (lift0 #|Δ| w))).
  { intros w. unfold canon, vtbd. rewrite Ek, OriginSyntactic.tred_trans_lift. symmetry.
    exact (ValueDepth.tr_lift2 declarations HE _ _ (ValueDepth.tb_at_agree2 _ _ _ _) _ _ _ _ _ _
      (ValueDepth.tb_at_shift (LazyFront.lp_tb (vp_P P)) (LazyFront.lp_ngi (vp_P P)) _ #|Δ|)). }
  assert (Hleaves : forall w, Forall (vL P #|Γ0 ,,, Δ0|) (LazyFront.leaves_at (LazyFront.front_level declarations) declarations 0 (trans w)) ->
    Forall (vL P #|Γ0 ,,, Δ0 ,,, Δ|) (LazyFront.leaves_at (LazyFront.front_level declarations) declarations 0 (trans (lift0 #|Δ| w)))).
  { intros w HLw. unfold vL. rewrite Ek, OriginSyntactic.tred_trans_lift, (ValueDepth.lv_lift_sh declarations HE _ _ 0).
    apply LazyReflect.Forall_map_intro. apply Forall_forall. intros l Hl. apply ValueDepth.L_at_shift.
    exact (proj1 (Forall_forall _ _) HLw l Hl). }
  split; [exact Hc'|]. split; [exact Htw|]. split.
  - constructor. exists (lift0 #|Δ| r), (lift0 #|Δ| B), hx. exact Exr.
  - (* the decode, one level deeper *)
    unfold vdec, vdecode in Hd |- *.
    destruct (LazyReadback.trbw v) as [x|] eqn:Ex; [|discriminate]. injection Hd as Hd.
    destruct (ValueTypedReadback.vty_readback wfΣ hInj _ _ _ _ _ h (vtwf_twf P _ Htw) Ex) as [(w & -> & hw & _ & HLw)].
    rewrite Ed in HLw |- *. unfold ValueTyped.tsd in Hd |- *. rewrite Ed in Hd.
    change (LazyFront.trans_at declarations (vtbd P #|Γ0 ,,, Δ0|) (LazyFront.front_level declarations) LazyFront.strict_policy 0 (trans w))
      with (canon (decls := declarations) (vtbd P #|Γ0 ,,, Δ0|) (trans w)) in Hd |- *.
    rewrite (canon_back wfΣ translated _ _ _ _ _ _ _ FO hw HLw) in Hd.
    pose proof (weakening Σ _ Δ w B wfΣ wfx hw) as hw'.
    rewrite Ecode, (canon_back wfΣ translated _ _ _ _ _ _ _ FO' hw' (Hleaves w HLw)).
    f_equal. rewrite !OriginSyntactic.tred_trans_lift, Hd. reflexivity.
Qed.

(** [holds_conv_ctx] (C2, M-c): the witness reduction stays in its own
    context [Γr]; only the conversion to it is extended. *)
Theorem holds_conv_ctx : spec_env -> forall P Γ Γ' v t,
  holds P Γ v t -> ctx_ok P Γ' -> wf_local Σ Γ' -> conv_ctx Σ Γ' Γ ->
  holds P Γ' v t.
Proof.
  intros HS P Γ Γ' v t [Hc (Htw & [(r & B & h & <-)] & Hd)] Hc' wΓ' hc.
  pose proof HS as (wfΣ & _ & _).
  pose proof (Red1aCtx.conv_ctx_length hc) as El.
  split; [exact Hc'|]. split; [exact Htw|]. split; [|rewrite El; exact Hd].
  destruct (ValueTypedWeaken.vty_cc_rb wfΣ (conv_ctx_cumul_ctx hc) wΓ' El h) as (h' & e).
  constructor. exists r, B, h'. exact e.
Qed.

End Spec.
