(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import List Bool PeanoNat.
From Partial Require Import Partial.
Import ListNotations.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Template Require Ast TemplateSyntaxSummary.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateDirectCheck.
From MetaRocq.SafeChecker Require TemplateLNKernelConversion TemplateLNKernelTyping
  TemplateLNNatShortcut TemplateNatOracleRegistry TemplateLNReferenceLeaves TemplateLNKernelReadback.
From MetaRocq.Pipeline Require Import LNReplayPolicy.

Module K := TemplateLNKernelReadback.TemplateLNKernelReadback.
Module C := TemplateLNKernelConversion.TemplateLNKernelConversion.
Module T := TemplateLNKernelTyping.TemplateLNKernelTyping.
Module N := TemplateLNNatShortcut.TemplateLNNatShortcut.
Module R := TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.

(** The keys below contain all mathematical arguments of the three operations.
    Native scope and staging further distinguish these keys. A valid closing
    evidence is uniquely determined by the locals and presence of the hint. *)
Record inference_input := Inference {
  declarations : Ast.Env.global_declarations;
  universes : template_universe_comparison;
  policy : R.conversion_policy;
  valid_sort : Sort.t -> bool;
  valid_instance : universes_decl -> Instance.t -> bool;
  guard : T.recursive_guard;
  size : nat; depth : nat; raw : Ast.term; carried : option Ast.term;
  locals : K.context; has_closing : bool
}.

Definition infer q := T.infer_open (declarations q) (universes q) (policy q)
  (valid_sort q) (valid_instance q) (guard q) (size q) (depth q) (raw q) (carried q)
  (locals q) (if has_closing q then Some (exist (K.close_context (locals q)) eq_refl) else None).

Lemma infer_key_exact d u p vs vi g s depth raw carried locals
    (hint : option {closed : Ast.Env.context | closed = K.close_context locals}) :
  T.infer_open d u p vs vi g s depth raw carried locals hint =
  infer (Inference d u p vs vi g s depth raw carried locals (if hint is Some _ then true else false)).
Proof.
  destruct hint as [[closed E]|]; [subst closed|]; reflexivity.
Qed.

Record exposure_input := Exposure {
  exp_decls : Ast.Env.global_declarations; exp_univ : template_universe_comparison;
  exp_unfolds : kername -> bool; exp_locals : K.context;
  exp_rel : relevance; exp_subject : K.term
}.
Definition expose q := C.expose_cached (exp_decls q) (exp_univ q) (exp_unfolds q)
  (exp_locals q) (exp_rel q) (exp_subject q).

Record comparison_input := Comparison {
  cmp_guard : T.recursive_guard; fuel : nat; cmp_decls : Ast.Env.global_declarations; cmp_univ : template_universe_comparison;
  cmp_unfolds : kername -> bool; cmp_sort : Sort.t -> bool;
  cmp_instance : universes_decl -> Instance.t -> bool; cmp_locals : K.context;
  left : K.term; right : K.term
}.
Definition compare q := N.run_short_sorted_cumul (cmp_guard q) (fuel q) (cmp_decls q) (cmp_univ q)
  (cmp_unfolds q) (cmp_sort q) (cmp_instance q) (cmp_locals q) (left q) (right q).
Lemma hinted_key_exact q hint valid :
  N.run_short_sorted_cumul_hinted (cmp_guard q) (fuel q) (cmp_decls q) (cmp_univ q)
    (cmp_unfolds q) (cmp_sort q) (cmp_instance q) hint valid
    (cmp_locals q) (left q) (right q) = compare q.
Proof. apply N.run_short_sorted_cumul_hinted_exact. Qed.

(** A logical interpretation of the native key fields. Environment and
    context identifiers denote immutable values inside the owning scope.
    Parameter tags distinguish the types erased by the OCaml Obj.repr calls. *)
Inductive identity :=
| EnvironmentId (d : Ast.Env.global_declarations) (u : template_universe_comparison)
| ContextId (locals : K.context)
| ClosedId (closed : Ast.Env.context).
Inductive parameter :=
| Unfolds (f : kername -> bool) | Relevance (r : relevance) | Fuel (n : nat)
| ValidSort (f : Sort.t -> bool) | ValidInstance (f : universes_decl -> Instance.t -> bool)
| Policy (p : R.conversion_policy) | Guard (g : T.recursive_guard).
Definition logical_key := @request unit identity parameter nat Ast.term.
Definition logical_request := @Request unit identity parameter nat Ast.term.
Definition exposure_key q : logical_key := logical_request tt
  (EnvironmentId (exp_decls q) (exp_univ q)) (ContextId (exp_locals q))
  [Unfolds (exp_unfolds q); Relevance (exp_rel q)] None (K.syntax (exp_subject q)) None.
Definition comparison_key q : logical_key := logical_request tt
  (EnvironmentId (cmp_decls q) (cmp_univ q)) (ContextId (cmp_locals q))
  [Guard (cmp_guard q); Fuel (fuel q); Unfolds (cmp_unfolds q); ValidSort (cmp_sort q); ValidInstance (cmp_instance q)]
  None (K.syntax (left q)) (Some (K.syntax (right q))).
Definition inference_key q : logical_key := logical_request tt
  (EnvironmentId (declarations q) (universes q)) (ContextId (locals q))
  [Policy (policy q); ValidSort (valid_sort q); ValidInstance (valid_instance q); Guard (guard q)]
  (Some ((size q,depth q), if has_closing q then Some (ClosedId (K.close_context (locals q))) else None))
  (raw q) (carried q).

Lemma exposure_key_inj x y : exposure_key x = exposure_key y -> x = y.
Proof. destruct x as [d u f c r [t]], y as [d' u' f' c' r' [t']]; unfold exposure_key, logical_request; cbn; intro E; injection E; intros; subst; try discriminate; reflexivity. Qed.
Lemma comparison_key_inj x y : comparison_key x = comparison_key y -> x = y.
Proof. destruct x as [g n d u f vs vi c [l] [r]], y as [g' n' d' u' f' vs' vi' c' [l'] [r']];
  unfold comparison_key, logical_request; cbn; intro E; injection E; intros; subst; try discriminate; reflexivity. Qed.
Lemma inference_key_inj x y : inference_key x = inference_key y -> x = y.
Proof.
  destruct x as [d u p vs vi g s h r a c []], y as [d' u' p' vs' vi' g' s' h' r' a' c' []];
    unfold inference_key, logical_request; cbn; intro E; injection E; intros; subst; try discriminate; reflexivity.
Qed.

(** Full and shortcut producers have distinct constructors. The shortcut
    operation itself decides Nat-only vs full from the declarations. *)
Inductive producer := Full (boolean : inductive) | Shortcut.
Record registration_input := Registration {
  reg_decls : Ast.Env.global_declarations; reg_univ : template_universe_comparison;
  reg_sort : Sort.t -> bool; reg_instance : universes_decl -> Instance.t -> bool;
  reg_nat : inductive; reg_producer : producer
}.
Definition register q :=
  match reg_producer q with
  | Full boolean => TemplateNatOracleRegistry.oracle_registration (reg_decls q)
      (reg_univ q) (reg_sort q) (reg_instance q) (reg_nat q) boolean
  | Shortcut => N.shortcut_register (reg_decls q) (reg_univ q) (reg_sort q)
      (reg_instance q) (reg_nat q)
  end.

(** Storage may contain only successful observations of this particular
    reference. For a history of completions, arbitrary clears and evictions,
    every hit is indistinguishable from independently demanding the partial
    result. In particular a hit at a previously undefined request is impossible. *)
Section Exact.
  Context {Q A : Type} (f : Q -> partial A).
  Definition observed q a := hasdef (f q) a.

  Lemma hit_exact eq_key (sound_keys : sound eq_key) table q a :
    history (observed) eq_key table -> table q = Some a ->
    hasdef (f q) a.
  Proof. intros H E. apply (history_valid _ _ sound_keys _ H q a E). Qed.

  (** Interpreting a hit as an immediately completed partial computation
      preserves both definedness and every returned value, including at a
      request for which the reference diverges. *)
  Lemma partial_replay_exact eq_key (sound_keys : sound eq_key) table q verify :
    history observed eq_key table ->
    partial_eq (replay (option_map (@p_ret A) (table q)) verify (fun _ : unit => f q)
      (fun _ s => s) (fun s => s) (fun _ _ s => s) (fun a _ => a) tt)
      (f q).
  Proof.
    intro H. destruct (table q) as [a|] eqn:E; cbn [option_map replay]; try reflexivity.
    destruct verify; [reflexivity|]. destruct (hit_exact _ sound_keys _ _ _ H E) as [D V].
    split.
    - split; [intros _; exact D|intros _; exact I].
    - intros p q'. symmetry. exact (V q').
  Qed.

  Lemma run_exact {S} eq_key (sound_keys : sound eq_key) table q verify (reference : S -> A) store hit check s :
    history observed eq_key table ->
    (forall s', observed q (reference s')) ->
    observed q (replay (table q) verify reference store hit check (fun a _ => a) s).
  Proof. intros H. apply replay_observed. exact (history_valid _ _ sound_keys _ H). Qed.
  (** A complete call either observes the reference (miss, recomputation or
      bypass), or returns the answer at a cache hit. Clears and evictions may
      intervene between calls. A miss may decline to retain its answer. *)
  Section Traces.
    Variable eq_key : Q -> Q -> bool.
    Hypothesis keys_sound : sound eq_key.
    Inductive calls : (Q -> option A) -> list (Q * A) -> Prop :=
    | begin_calls : calls (fun _ => None) []
    | forget_calls t t' log : calls t log ->
        (forall k a, t' k = Some a -> t k = Some a) -> calls t' log
    | reference_call t log q a owner_matches full keep :
        calls t log -> observed q a ->
        calls (retain owner_matches full keep (fun _ _ => None)
          (fun ans t' => insert eq_key t' q ans) a t) ((q,a)::log)
    | cached_call t log q a : calls t log -> t q = Some a -> calls t ((q,a)::log).

    Theorem calls_exact t log : calls t log ->
      history observed eq_key t /\ Forall (fun entry => observed (fst entry) (snd entry)) log.
    Proof.
      induction 1 as [|t t' log C [H L] F|t log q a owner full keep C [H L] O|t log q a C [H L] E].
      - split; constructor.
      - split; [eapply evict; eassumption|assumption].
      - split; [apply retain_history; assumption|constructor; assumption].
      - split; [assumption|constructor; [exact (hit_exact _ keys_sound _ _ _ H E)|assumption]].
    Qed.
  End Traces.
End Exact.

Section InterpretedKeys.
  Variables (id_eq : identity -> identity -> bool)
    (param_eq : parameter -> parameter -> bool) (term_eq : Ast.term -> Ast.term -> bool).
  Hypotheses (id_sound : sound id_eq) (param_sound : sound param_eq) (term_sound : sound term_eq).
  Definition key_matches : logical_key -> logical_key -> bool :=
    matches (fun _ _ : unit => true) id_eq param_eq Nat.eqb term_eq.
  Lemma key_matches_sound : sound key_matches.
  Proof.
    apply matches_sound; auto.
    - intros [] []; reflexivity.
    - intros x y. now rewrite Nat.eqb_eq.
  Qed.
  Definition on_key {Q} (encode : Q -> logical_key) x y := key_matches (encode x) (encode y).
  Lemma on_key_sound {Q} (encode : Q -> logical_key) :
    (forall x y, encode x = encode y -> x = y) -> sound (on_key encode).
  Proof. intros I x y E. apply I, key_matches_sound, E. Qed.

  Definition exposure_replay {S : Type} := @run_exact _ _ expose S (on_key exposure_key)
    (on_key_sound _ exposure_key_inj).
  Definition inference_replay {S : Type} := @run_exact _ _ infer S (on_key inference_key)
    (on_key_sound _ inference_key_inj).
  Definition comparison_replay {S : Type} := @run_exact _ _ compare S (on_key comparison_key)
    (on_key_sound _ comparison_key_inj).
  Definition exposure_partial_eq := @partial_replay_exact _ _ expose (on_key exposure_key)
    (on_key_sound _ exposure_key_inj).
  Definition inference_partial_eq := @partial_replay_exact _ _ infer (on_key inference_key)
    (on_key_sound _ inference_key_inj).
  Definition comparison_partial_eq := @partial_replay_exact _ _ compare (on_key comparison_key)
    (on_key_sound _ comparison_key_inj).
  Definition exposure_trace := @calls_exact _ _ expose (on_key exposure_key)
    (on_key_sound _ exposure_key_inj).
  Definition inference_trace := @calls_exact _ _ infer (on_key inference_key)
    (on_key_sound _ inference_key_inj).
  Definition comparison_trace := @calls_exact _ _ compare (on_key comparison_key)
    (on_key_sound _ comparison_key_inj).
End InterpretedKeys.
Inductive reg_parameter :=
| RegDecls (d : Ast.Env.global_declarations) | RegUniverses (u : template_universe_comparison)
| RegSort (f : Sort.t -> bool) | RegInstance (f : universes_decl -> Instance.t -> bool).
Definition reg_key q : registration_key reg_parameter inductive :=
  let shortcut := match reg_producer q with Full _ => false | Shortcut => true end in
  let boolean := match reg_producer q with Full b => b | Shortcut => TemplateNatOracleProposal.oracle_boolean (reg_nat q) end in
  RegistrationKey _ _ ((shortcut,(RegSort (reg_sort q), RegInstance (reg_instance q))), None)
    (RegDecls (reg_decls q)) (RegUniverses (reg_univ q)) (reg_nat q) boolean.
Lemma reg_key_inj x y : reg_key x = reg_key y -> x = y.
Proof.
  destruct x as [d u s i n [b|]], y as [d' u' s' i' n' [b'|]];
    unfold reg_key; intro E; injection E; intros; subst; try discriminate; reflexivity.
Qed.
Section Registration.
  Variable ptr : reg_parameter -> reg_parameter -> bool.
  Variable name_eq : inductive -> inductive -> bool.
  Definition same_registration x y := registration_matches ptr name_eq (reg_key x) (reg_key y).
  Lemma same_registration_sound : sound ptr -> sound name_eq -> sound same_registration.
  Proof. intros P N x y E. apply reg_key_inj, (registration_matches_sound _ _ P N), E. Qed.
  Definition registration_replay (P : sound ptr) (N : sound name_eq) :=
    @hit_exact _ _ register same_registration (same_registration_sound P N).
  Definition registration_partial_eq (P : sound ptr) (N : sound name_eq) :=
    @partial_replay_exact _ _ register same_registration (same_registration_sound P N).
End Registration.

(** When a native summary reports an exact cutoff, the old supportedness
    predicate gives precisely its threshold. Noncanonical terms never pass.
    The existing representation pass may conservatively return unknown. *)
Lemma canonical_threshold term k :
  TemplateSyntaxSummary.summary_canonical (TemplateSyntaxSummary.syntax_summary term) = true ->
  TemplateSyntaxSharing.syntax_supported k term =
    closed_at (Some (TemplateSyntaxSummary.summary_bound (TemplateSyntaxSummary.syntax_summary term))) k.
Proof.
  intro H. rewrite <- TemplateSyntaxSummary.syntax_summary_exact.
  unfold TemplateSyntaxSummary.summary_check. now rewrite H.
Qed.

Lemma outside_name_lookup_exact (ctx : K.context) name :
  outer_lookup (Nat.eqb 0) Nat.pred ctx name = K.lookup ctx name.
Proof. apply outer_lookup_exact. Qed.

From MetaRocq.Utils Require bytestring.
From Stdlib Require Import Lia.
Module BS := bytestring.String.

(** The comparator is required to agree with the represented bytes only
    where both are present. No offset past the shorter slice is accessed. *)
Lemma slice_prefix_exact a b same :
  (forall j x y, nth_error (BS.print a) j = Some x ->
                 nth_error (BS.print b) j = Some y ->
                 same j = Byte.eqb x y) ->
  slice_prefix same (length (BS.print a)) (length (BS.print b)) =
    BS.prefix a b.
Proof.
  revert b same. induction a as [|x a IH]; intros [|y b] same H; try reflexivity.
  apply Bool.eq_true_iff_eq. rewrite slice_prefix_spec. simpl.
  specialize (IH b (fun j => same (S j)) (fun j => H (S j))).
  rewrite <- IH. rewrite <- Bool.andb_lazy_alt, Bool.andb_true_iff, slice_prefix_spec.
  specialize (H 0 x y eq_refl eq_refl).
  split.
  - intros [L E]. repeat split; try lia.
    + rewrite <- H. apply E. lia.
    + intros j Hj. apply E. lia.
  - intros [E [L F]]. split; [lia | intros [|j] Hj].
    + now rewrite H.
    + apply F. lia.
Qed.

(** The bounded argument probe is total. A previously computed result
    for the same arguments replays exactly, for both Boolean values.
    The existing request matching theorem covers equality of components. *)
Lemma argument_replay_exact env us targeted limited deep depth Γ t u
    (known : option bool) (verify : bool)
    (store : bool -> unit -> unit) (hit : unit -> unit)
    (check : bool -> bool -> unit -> unit) :
  let answer := T.compare_type_arguments env us targeted limited deep depth Γ t u in
  (forall b, known = Some b -> b = answer) ->
  replay known verify (fun _ => answer) store hit check (fun b _ => b) tt = answer.
Proof.
  intros answer valid. destruct known as [b|]; [|reflexivity].
  destruct verify; [reflexivity|now apply valid].
Qed.

From MetaRocq.UntypedSafeChecker Require OracleWhnfEvaluator.
From MetaRocq.SafeChecker Require TemplateLNSameHeadShortcut.
Module GuardedReplay.
Module G := TemplateLNSameHeadShortcut.TemplateLNSameHeadShortcut.

(** Fix one policy within a staged declaration. The native lookup must
    establish identity of all four parameters before reusing a result. *)
Section Policy.
Context (ds : Ast.Env.global_declarations) (us : template_universe_comparison)
  (keep : kername -> bool)
  (rule : (Ast.Env.context -> Ast.term -> option Ast.term) ->
          Ast.Env.context -> Ast.term -> OracleWhnfEvaluator.rule_answer).

Definition key := (nat * Ast.Env.context * Ast.term)%type.
Definition answer (k : key) :=
  G.guarded_rule_eval ds us keep rule (fst (fst k)) (snd (fst k)) (snd k).
Definition completed k a := a = answer k.

(** The local evaluator computes the answer at the requested fuel,
    including zero and declined probes. *)
Lemma root_exact n ctx t :
  completed (n,ctx,t) (G.guarded_rule_cached ds us tt (G.keep_word_chunk keep) rule n ctx t).
Proof. reflexivity. Qed.

(** A hash selects a single slot. Only the last completed entry matters,
    even if some other key previously occupied that slot. No assumption
    about the hash or completeness of the key comparison is needed. *)
Theorem replay_exact eq_key
    (sound : forall x y : key, eq_key x y = true -> x = y)
    (entry : option (key * option Ast.term)) (k : key) verify store hit check :
  (forall j a, entry = Some (j, a) -> completed j a) ->
  replay (last_lookup eq_key entry k) verify (fun _ => answer k)
    store hit check (fun a _ => a) tt = answer k.
Proof.
  intro H. change (completed k
    (replay (last_lookup eq_key entry k) verify (fun _ => answer k)
      store hit check (fun a _ => a) tt)).
  eapply replay_observed.
  - exact (history_valid _ _ sound _ (last_history _ _ entry H)).
  - intros. reflexivity.
Qed.
End Policy.
End GuardedReplay.

Module RenamingReplay.
(** Fixing this triple chooses a single function on indices. The cutoff
    still varies within the traversal, even for the same source subtree. *)
Section Action.
Context (closing : bool) (size count : nat).
Definition key := (nat * Ast.term)%type.
Definition answer (k : key) :=
  K.map_free (K.indexed_action closing size count) (fst k) (snd k).
Definition completed k a := a = answer k.

Lemma subtree_exact depth raw :
  completed (depth,raw)
    (K.map_free_skipping tt tt (K.indexed_action closing size count) depth raw).
Proof. apply K.map_free_skipping_exact. Qed.

Theorem replay_exact eq_key
    (sound : forall x y : key, eq_key x y = true -> x = y)
    table (k : key) verify store hit check :
  history completed eq_key table ->
  replay (table k) verify (fun _ => answer k) store hit check
    (fun a _ => a) tt = answer k.
Proof.
  intro H. change (completed k
    (replay (table k) verify (fun _ => answer k) store hit check
      (fun a _ => a) tt)).
  eapply replay_observed.
  - exact (history_valid _ _ sound _ H).
  - intros. reflexivity.
Qed.
Theorem replay_at_exact {T : Type} eq_key
    (sound : forall x y : key, eq_key x y = true -> x = y)
    table (k : key) verify (store : T -> key -> Ast.term -> unit -> unit)
    destination check :
  history completed eq_key table ->
  replay_at (table k) verify (fun _ => answer k) store destination k check
    (fun a _ => a) tt = answer k.
Proof. rewrite replay_at_eq. now apply (replay_exact eq_key sound). Qed.
End Action.
End RenamingReplay.

From MetaRocq.Pipeline Require RecentIntern.
From MetaRocq.TemplatePCUIC Require TemplateSyntaxEquality.

(** Syntax IDs for requests in this scope. Intermediate allocations, even
    for unrelated terms, cannot change the meaning of an existing ID.
    No condition on typing contexts follows from equality of IDs. *)
Module CanonicalSyntax.
  Module C := RecentIntern.Canonical.
  Definition index := @C.index Ast.term.
  Definition intern := @C.intern Ast.term TemplateSyntaxEquality.eqb_template_term.

  Lemma same_spec (x y : Ast.term) :
    TemplateSyntaxEquality.eqb_template_term x y = true <-> x = y.
  Proof.
    destruct (TemplateSyntaxEquality.eqb_template_term_spec x y).
    - split; auto.
    - split; [discriminate|contradiction].
  Qed.

  Inductive extends : index -> index -> Prop :=
  | stay s : extends s s
  | push s t u x i : extends s t -> intern t x = (i,u) -> extends s u.

  Lemma preserve s t : extends s t -> C.valid s ->
    C.valid t /\ forall i x, C.decode s i = Some x -> C.decode t i = Some x.
  Proof.
    intros path start. induction path as [s|s t u x i path ih added].
    - split; auto.
    - destruct (ih start) as [ok old].
      destruct (C.intern_exact _ same_spec _ _ _ _ ok added) as [good [_ stable]].
      split; [exact good|]. intros. apply stable. now apply old.
  Qed.

  Theorem ids_exact s t u v x y i j :
    C.valid s -> intern s x = (i,t) -> extends t u -> intern u y = (j,v) ->
    (i = j <-> x = y).
  Proof.
    intros ok left path right.
    destruct (C.intern_exact _ same_spec _ _ _ _ ok left) as [okt [a _]].
    destruct (preserve _ _ path okt) as [oku stable].
    destruct (C.intern_exact _ same_spec _ _ _ _ oku right) as [okv [b keep]].
    exact (C.identity_exact v i j x y okv (keep i x (stable i x a)) b).
  Qed.
End CanonicalSyntax.

Module DirectSubstitutionReplay.
  Module D := RecentIntern.DirectSubst.

  (** [i] may be selected by any function, including a colliding ID
      imported from another replay. Only a completed substitution for
      this exact request may be returned. *)
  Lemma replay_exact slots i e a k t sa st :
    D.sound Ast.subst slots -> slots i = Some e ->
    (sa = true -> a = D.args e) -> (st = true -> t = D.subject e) ->
    D.hit sa st k (D.depth e) = true ->
    D.answer e = Ast.subst a k t.
  Proof.
    intros ok found. exact (D.hit_exact Ast.subst e a k t sa st (ok i e found)).
  Qed.
End DirectSubstitutionReplay.

(** A universe assignment cannot affect these leaves. An empty
    assignment alone is insufficient for a polymorphic reference. *)
Definition instance_inert (t : Ast.term) : bool :=
  match t with
  | Ast.tRel _ | Ast.tVar _ | Ast.tConst _ [] | Ast.tInd _ []
  | Ast.tConstruct _ _ [] => true
  | _ => false
  end.

Lemma instance_inert_exact u t :
  instance_inert t = true -> Ast.subst_instance_constr u t = t.
Proof.
  destruct t; cbn [instance_inert]; try discriminate; try reflexivity;
    match goal with
    | |- (match ?xs with _ => _ end) = true -> _ =>
        destruct xs; [reflexivity | discriminate]
    end.
Qed.

Module InstArgumentReplay.
  Definition insert k :=
    inst_arg k (Ast.closedn 0) (Ast.lift k 0).

  Lemma insert_exact k a : insert k a = Ast.lift k 0 a.
  Proof.
    apply inst_arg_exact.
    - intros ->. apply TemplateSyntaxSharing.syntax_zero_lift.
    - apply TemplateSyntaxSharing.syntax_closed_lift.
  Qed.

  Lemma select_exact (args : list Ast.term) get k i :
    (forall j, j < length args -> nth_error args j = Some (get j)) ->
    inst_select (length args) get k i Ast.tRel (Ast.closedn 0) (Ast.lift k 0) =
    Ast.subst args k (Ast.tRel i).
  Proof.
    intros read. unfold inst_select. rewrite inst_index_exact by exact read.
    cbn [Ast.subst]. destruct (k <=? i); [|reflexivity].
    destruct (nth_error args (i-k)); [apply insert_exact|reflexivity].
  Qed.

  (** Small relative variables have an exact successor bound. A table
      miss, including a saturated bound, leaves the general lift in charge. *)
  Lemma shifted_rel_exact (table : nat -> option Ast.term) k i bound result :
    (forall n t, table (S n) = Some t -> t = Ast.tRel n) ->
    bound = S i ->
    table (bound + k) = Some result ->
    result = Ast.lift k 0 (Ast.tRel i).
  Proof.
    intros valid -> hit. rewrite Nat.add_comm, Nat.add_succ_r in hit.
    exact (valid _ _ hit).
  Qed.

  Lemma inst_at_exact {V S K} (get : V -> nat -> Ast.term) vector
      (args : list Ast.term) k i keep shifted
      (lift : S -> K -> K -> Ast.term -> Ast.term) state depth zero :
    (forall j, j < length args -> nth_error args j = Some (get vector j)) ->
    (forall j, j <= i -> keep (Ast.tRel i) i j = Ast.tRel j) ->
    (forall a r, shifted k a = Some r -> r = Ast.lift k 0 a) ->
    (forall a, lift state depth zero a = Ast.lift k 0 a) ->
    inst_at get vector (length args) k i keep (Ast.tRel i) shifted lift state depth zero =
    Ast.subst args k (Ast.tRel i).
  Proof.
    intros read kept shift lifted. unfold inst_at.
    rewrite inst_index_exact by exact read. cbn [Ast.subst].
    destruct (k <=? i); [|apply kept; reflexivity].
    destruct (nth_error args (i-k)) as [a|]; [|apply kept; lia].
    destruct (k =? 0) eqn:E.
    - apply Nat.eqb_eq in E. subst k. symmetry.
      apply TemplateSyntaxSharing.syntax_zero_lift.
    - destruct (shifted k a) eqn:hit; [eapply shift; exact hit | apply lifted].
  Qed.

  (** When the producer supplies a closed argument vector the whole
      traversal can use identity insertion, at every binder depth. *)
  Lemma closed_vector (args : list Ast.term) get k i :
    (forall j, j < length args -> nth_error args j = Some (get j)) ->
    Forall (fun a => Ast.closedn 0 a = true) args ->
    inst_index (length args) get k i Ast.tRel (fun a => a) =
    Ast.subst args k (Ast.tRel i).
  Proof.
    intros read closed. rewrite inst_index_exact by exact read.
    cbn [Ast.subst]. destruct (k <=? i); [|reflexivity].
    destruct (nth_error args (i-k)) as [a|] eqn:E; [|reflexivity].
    symmetry. apply TemplateSyntaxSharing.syntax_closed_lift.
    rewrite Forall_forall in closed. apply closed. eapply nth_error_In, E.
  Qed.

  (** A closed application supplies a closed argument vector. This also
      covers variables bound inside each argument, such as a lambda. *)
  Lemma application_args f args :
    Ast.closedn 0 (Ast.tApp f args) = true ->
    Forall (fun a => Ast.closedn 0 a = true) args.
  Proof.
    cbn [Ast.closedn]. rewrite andb_true_iff, forallb_forall, Forall_forall.
    intros [_ ok]. exact ok.
  Qed.

  (** [beta_spine] normalizes each previous argument with [subst [] 0]
      while peeling lambdas. For canonical closed arguments this preserves
      the vector's closedness, including after a restart with no older
      arguments. No closedness of the lambda body is required. *)
  Lemma beta_vector newest older :
    TemplateSyntaxSharing.syntax_supported 0 newest = true ->
    Forall (fun a => Ast.closedn 0 a = true) (newest :: older) ->
    Forall (fun a => Ast.closedn 0 a = true)
      (TemplateSyntaxSharing.shared_subst [] 0 newest :: older).
  Proof.
    intros canonical closed.
    change (Forall (fun a => Ast.closedn 0 a = true) (Ast.subst [] 0 newest :: older)).
    rewrite (TemplateSyntaxSharing.syntax_supported_subst [] 0 newest canonical).
    exact closed.
  Qed.
End InstArgumentReplay.

From MetaRocq.SafeChecker Require Import TemplateConversionPartial TemplateConversionVerdicts TemplateBetaSpine.

Module DelayedSpineReplay.
  Import TemplateConversionLocalModel.
  Module D := DelayedSpine.
  Module P := TemplatePartial.

  Definition codomain t :=
    match t with Ast.tProd _ _ b => Some b | _ => None end.
  Definition subst s t := TemplateSyntaxSharing.shared_subst s 0 t.
  Definition normalized (s : list Ast.term) := map (subst []) s = s.
  Definition ready (s : list Ast.term) := normalized (tl s).

  Lemma push_ready a s : ready s -> ready (D.push subst a s).
  Proof.
    destruct s as [|x xs]; [reflexivity|].
    change (normalized xs -> normalized (subst [] x :: xs)).
    unfold normalized. simpl map. intros ->.
    change (Ast.subst [] 0 (Ast.subst [] 0 x) :: xs = Ast.subst [] 0 x :: xs).
    rewrite beta_norm_idem. reflexivity.
  Qed.

  Lemma push_exact a s body : ready s ->
    D.force subst (D.push subst a s) body =
    subst [a] (match s with [] => body | _ => Ast.subst s 1 body end).
  Proof.
    destruct s as [|x xs]; [reflexivity|].
    intro normalized_tail. change (map (Ast.subst [] 0) xs = xs) in normalized_tail.
    change (Ast.subst (a :: Ast.subst [] 0 x :: xs) 0 body =
      Ast.subst [a] 0 (Ast.subst (x :: xs) 1 body)).
    rewrite (beta_subst_subst [a] (x :: xs) 0 1 body eq_refl).
    simpl map. rewrite normalized_tail. reflexivity.
  Qed.

  Section Execution.
    Context {ds us} {model : template_local_model ds us}.
    Local Abbreviation run := template_local_exec.
    Local Abbreviation action := (P.action Ast.term).

    Lemma bind_congr (tree : action) (f g : Ast.term -> action) r :
      (forall v, run (f v) r <-> run (g v) r) ->
      (run (P.action_bind tree f) r <-> run (P.action_bind tree g) r).
    Proof.
      intro same. unfold P.action_bind. split; (intro trace;
        destruct (template_local_bind_inv _ _ _ trace) as [v [before after]];
        eapply template_local_bind; [exact before|];
        destruct v; simpl in after |- *; try exact after; now apply same).
    Qed.

    Lemma product_step Γ na dom body (f : Ast.term -> action) r :
      let prod := Ast.tProd na dom body in
      run (P.action_bind (P.call_whnf Γ prod) f) r <-> run (f prod) r.
    Proof.
      intros prod.
      assert (done : template_local_call (request_whnf Γ prod) (Some prod)).
      { apply (template_local_returns_graph (request_whnf Γ prod) eq_refl). apply template_local_ret. }
      unfold P.action_bind, P.call_whnf. split.
      - intro trace. destruct (template_local_bind_inv _ _ _ trace) as [v [before after]].
        destruct (template_local_rec_inv _ _ _ before) as [x [seen returned]].
        apply template_local_ret_inv in returned. subst v.
        rewrite (template_local_functional _ _ _ seen done) in after. exact after.
      - intro trace. eapply template_local_bind.
        + eapply template_local_rec; [exact done|apply template_local_ret].
        + exact trace.
    Qed.

    Lemma pending_exact Γ args : forall s body r, ready s ->
      run (D.apply_pending codomain subst (P.call_whnf Γ)
        (@P.action_bind _ _) (@P.lift_option _) s body args) r <->
      run (P.p_apply_type P.call_whnf Γ (D.force subst s body) args) r.
    Proof.
      induction args as [|a rest ih]; intros s body r ok; [reflexivity|].
      cbn [D.apply_pending P.p_apply_type].
      destruct (codomain body) as [b|] eqn:shape.
      - destruct body; cbn [codomain] in shape; try discriminate. injection shape as <-.
        rewrite (ih _ _ r (push_ready a s ok)), push_exact by exact ok.
        destruct s; cbn [D.force subst TemplateSyntaxSharing.shared_subst
          TemplateSyntaxSharing.syntax_equal Ast.subst]; rewrite product_step; reflexivity.
      - apply bind_congr. intro v. destruct v; try reflexivity.
        apply (ih [a] _ r eq_refl).
    Qed.

    Theorem delayed_exact Γ body args r :
      run (D.apply_pending codomain subst (P.call_whnf Γ)
        (@P.action_bind _ _) (@P.lift_option _) [] body args) r <->
      run (P.p_apply_type P.call_whnf Γ body args) r.
    Proof. apply (pending_exact Γ args [] body r eq_refl). Qed.

    Theorem eager_exact head Γ body args r :
      run (D.apply_eager codomain subst (head Γ)
        (@P.action_bind _ _) (@P.lift_option _) body args) r <->
      run (P.p_apply_type head Γ body args) r.
    Proof.
      induction args as [|a rest ih] in body |- *; [reflexivity|].
      cbn [D.apply_eager P.p_apply_type]. apply bind_congr. intro v.
      destruct v; try reflexivity. apply ih.
    Qed.
  End Execution.
End DelayedSpineReplay.

(** Empty substitution normalizes application nodes, independently of
    depth. A canonical spine therefore needs no normalization even when
    it contains free indices. This applies to both beta and product spines. *)
Module EmptySpineReplay.
  Lemma depth d j t : Ast.subst [] d t = Ast.subst [] j t.
  Proof.
    induction t in d, j |- * using TemplateSyntaxEquality.term_forall_list_rect;
      cbn [Ast.subst]; beta_solve idtac.
    destruct (d <=? n), (j <=? n); try reflexivity;
      destruct (n - d), (n - j); cbn; now rewrite Nat.sub_0_r.
  Qed.

  Lemma canonical_exact t k :
    TemplateSyntaxSummary.summary_canonical (TemplateSyntaxSummary.syntax_summary t) = true ->
    Ast.subst [] k t = t.
  Proof.
    intro ok.
    rewrite (depth k (TemplateSyntaxSummary.summary_bound
      (TemplateSyntaxSummary.syntax_summary t)) t).
    apply TemplateSyntaxSharing.syntax_supported_subst.
    rewrite (canonical_threshold t _ ok).
    apply Nat.leb_refl.
  Qed.
End EmptySpineReplay.

From MetaRocq.Pipeline Require DelayedReduction.
Module ReductionReplay.
  Import TemplateConversionLocalModel.
  Module D := DelayedReduction.
  Module P := TemplatePartial.

  Section Execution.
    Context {ds us} {model : template_local_model ds us}.
    Local Abbreviation run := template_local_exec.
    Local Abbreviation action := (P.action Ast.term).

    Lemma whnf Γ t r :
      run (P.call_whnf Γ t) r <-> run (P.whnf_step ds us Γ t) r.
    Proof.
      split.
      - intro e. destruct (template_local_rec_inv _ _ _ e) as [v [call ret]].
        apply template_local_ret_inv in ret. subst v.
        exact (template_local_graph_returns (request_whnf Γ t) eq_refl r call).
      - intro e. eapply template_local_rec.
        + exact (template_local_returns_graph (request_whnf Γ t) eq_refl r e).
        + apply template_local_ret.
    Qed.

    Lemma lambda_step Γ na A b a rest r :
      run (P.call_whnf Γ (Ast.tApp (Ast.tLambda na A b) (a :: rest))) r <->
      run (P.call_whnf Γ (beta_spine a [] b rest)) r.
    Proof.
      rewrite whnf. cbn [P.whnf_step].
      assert (done : template_local_call (request_whnf Γ (Ast.tLambda na A b))
                       (Some (Ast.tLambda na A b))).
      { apply (template_local_returns_graph (request_whnf Γ (Ast.tLambda na A b)) eq_refl).
        apply template_local_ret. }
      unfold P.action_bind. split.
      - intro e. destruct (template_local_bind_inv _ _ _ e) as [v [before after]].
        destruct (template_local_rec_inv _ _ _ before) as [x [seen returned]].
        apply template_local_ret_inv in returned. subst v.
        rewrite (template_local_functional _ _ _ seen done) in after. exact after.
      - intro e. eapply template_local_bind.
        + eapply template_local_rec; [exact done|apply template_local_ret].
        + exact e.
    Qed.

    Lemma suspend_exact Γ : forall s body r,
      run (D.suspend Γ s body) r <->
      run (P.call_whnf Γ (Ast.subst s 0 body)) r.
    Proof.
      fix ih 2. intros s body r.
      destruct body as [ | | | | t kind A | | | na x A b | f args | | | | | | | | | | | | | ];
        try reflexivity.
      - rewrite (whnf Γ (Ast.subst _ _ _)). exact (ih s t r).
      - rewrite (whnf Γ (Ast.subst _ _ _)).
        change (run (D.suspend Γ (Ast.subst s 0 x :: D.norm s) b) r <->
          run (P.call_whnf Γ (Ast.subst [Ast.subst s 0 x] 0 (Ast.subst s 1 b))) r).
        rewrite (beta_subst_subst [Ast.subst s 0 x] s 0 1 b eq_refl). exact (ih (Ast.subst s 0 x :: D.norm s) b r).
      - destruct f as [ | | | | | | na A b | | | | | | | | | | | | | | | ]; try reflexivity.
        destruct args as [|a rest]; [reflexivity|].
        change (run (D.suspend Γ s (Ast.tApp (Ast.tLambda na A b) (a :: rest))) r <->
          run (P.call_whnf Γ (Ast.tApp (Ast.tLambda na (Ast.subst s 0 A) (Ast.subst s 1 b))
             (Ast.subst s 0 a :: map (Ast.subst s 0) rest))) r).
        rewrite lambda_step, (beta_spine_subst _ _ [] s b eq_refl).
        destruct rest; [exact (ih (Ast.subst s 0 a :: D.norm s) b r)|reflexivity].
    Qed.

    Lemma beta_exact Γ args : forall a older b r,
      run (D.beta Γ a older b args) r <->
      run (P.call_whnf Γ (beta_spine a older b args)) r.
    Proof.
      induction args as [|x rest ih]; intros a older b r.
      - exact (suspend_exact Γ (a :: older) b r).
      - destruct b; try reflexivity. apply ih.
    Qed.
    Lemma apply_exact Γ f args r :
      run (D.apply_head ds us Γ f args) r <->
      run (P.p_application_step ds us Γ f args) r.
    Proof.
      destruct f; try reflexivity. destruct args; [reflexivity|]. apply beta_exact.
    Qed.

    Lemma case_exact Γ ci p c brs r :
      run (D.case_head ds us Γ ci p c brs) r <->
      run (P.whnf_step ds us Γ (Ast.tCase ci p c brs)) r.
    Proof.
      unfold D.case_head.
      destruct (TemplateConversion.template_inductive ds (ci_ind ci)) as [[md id]|] eqn:decl.
      2: { cbn [P.whnf_step]. unfold P.p_case_step. rewrite decl. reflexivity. }
      destruct (Ast.Env.ind_relevance id) eqn:rel; [|reflexivity].
      cbn [P.whnf_step]. unfold P.p_case_step. rewrite decl.
      cbn [P.action_bind P.lift_option PFix.orec_bind]. rewrite rel.
      apply DelayedSpineReplay.bind_congr. intro v.
      destruct (AstUtils.decompose_app v) as [f args].
      destruct f; try reflexivity.
      repeat match goal with
      | |- context [if ?x then _ else _] => destruct x; try reflexivity
      | |- context [P.action_bind (P.lift_option ?o) _] =>
          destruct o; cbn [P.action_bind P.lift_option PFix.orec_bind]; try reflexivity
      | |- context [match ?o with Some _ => _ | None => _ end] =>
          destruct o; try reflexivity
      end.
      apply suspend_exact.
    Qed.

    Theorem reduce_exact Γ t r :
      run (D.reduce ds us Γ t) r <-> run (P.whnf_step ds us Γ t) r.
    Proof.
      destruct t; try reflexivity.
      - cbn [D.reduce P.whnf_step]. apply DelayedSpineReplay.bind_congr.
        intro v. destruct (AstUtils.decompose_app v). apply apply_exact.
      - apply case_exact.
    Qed.

    (** Equivalence concerns the returned answer, including failure.
        The delayed tree may make fewer recursive requests. *)
    Theorem step_exact q (r : template_response q) :
      run (D.step ds us q) r <-> run (P.step ds us q) r.
    Proof.
      unfold D.step. destruct (D.enabled tt); [|reflexivity].
      destruct q; try reflexivity. apply reduce_exact.
    Qed.
  End Execution.
End ReductionReplay.

(** Reconstruct a nonempty application with a rigid head directly from
    its transformed children. A probe may return any exact representative,
    independently of the hash, slot, or prior contents of the table. *)
Module ApplicationReplay.
  Definition rigid (f : Ast.term) :=
    match f with
    | Ast.tConst _ _ | Ast.tConstruct _ _ _ | Ast.tInd _ _ => true
    | _ => false
    end.

  (** At depth zero a selected variable is replaced verbatim, including
      when the replacement itself is open. *)
  Lemma argument_exact (args : list Ast.term) get i :
    (forall j, j < length args -> nth_error args j = Some (get j)) ->
    i < length args -> get i = Ast.subst args 0 (Ast.tRel i).
  Proof.
    intros read in_range. cbn [Ast.subst]. rewrite Nat.sub_0_r, read by exact in_range.
    symmetry. apply TemplateSyntaxSharing.syntax_zero_lift.
  Qed.

  Lemma unchanged_exact args x :
    TemplateSyntaxSummary.summary_canonical (TemplateSyntaxSummary.syntax_summary x) = true ->
    TemplateSyntaxSummary.summary_bound (TemplateSyntaxSummary.syntax_summary x) = 0 ->
    Ast.subst args 0 x = x.
  Proof.
    intros ok bound. apply TemplateSyntaxSharing.syntax_supported_subst.
    rewrite (canonical_threshold x _ ok), bound. reflexivity.
  Qed.

  (** The native summary is a hint. Missing or oversized bounds always
      use the recursive witness. For a relative variable, an exact bound
      is one larger than its array index. *)
  Definition child (size : nat) (get : nat -> Ast.term)
      (recurse : Ast.term -> Ast.term) (hint : option nat) (t : Ast.term) :=
    match hint with
    | Some 0 => t
    | Some (S i) =>
        match t with
        | Ast.tRel _ => if i <? size then get i else recurse t
        | _ => recurse t
        end
    | None => recurse t
    end.

  Lemma child_exact args get recurse hint t :
    (forall j, j < length args -> nth_error args j = Some (get j)) ->
    recurse t = Ast.subst args 0 t ->
    (forall bound, hint = Some bound ->
       TemplateSyntaxSummary.summary_canonical (TemplateSyntaxSummary.syntax_summary t) = true /\
       TemplateSyntaxSummary.summary_bound (TemplateSyntaxSummary.syntax_summary t) = bound) ->
    child (length args) get recurse hint t = Ast.subst args 0 t.
  Proof.
    intros read rec_ok known. destruct hint as [[|i]|]; [ | |exact rec_ok].
    - destruct (known 0 eq_refl) as [ok zero]. cbn [child]. symmetry. now apply unchanged_exact.
    - destruct (known (S i) eq_refl) as [_ bound].
      destruct t as [j| | | | | | | | | | | | | | | | | | | | | ]; try exact rec_ok.
      change (S j = S i) in bound. injection bound as same. subst j.
      cbn [child]. destruct (i <? length args) eqn:lt; [|exact rec_ok].
      apply argument_exact; [exact read|now apply Nat.ltb_lt].
  Qed.

  Definition agrees eq read base limit f (old : Ast.term) :=
    match old with
    | Ast.tApp g ys => (eq g f && AppSpine.matches_from eq read limit base ys)%bool
    | _ => false
    end.

  Theorem application_exact (s : list Ast.term) f x xs (transform : Ast.term -> Ast.term)
      (read : nat -> Ast.term) base limit eq get next build put i fuel :
    let ys := map transform (x :: xs) in
    rigid f = true ->
    (forall t, In t (x :: xs) -> transform t = Ast.subst s 0 t) ->
    (forall a b, eq a b = true -> a = b) ->
    base + length ys = limit ->
    (forall j, j < length ys -> nth_error ys j = Some (read (base+j))) ->
    build tt = Ast.tApp f ys ->
    (forall j t, put j t = t) ->
    AppSpine.probe get next (agrees eq read base limit f) build put i fuel =
      Ast.subst s 0 (Ast.tApp f (x :: xs)).
  Proof.
    intros ys head mapped sound size contents fresh insert.
    transitivity (Ast.tApp f ys).
    - apply AppSpine.probe_exact; [exact fresh| |exact insert].
      intros old hit. destruct old; cbn [agrees] in hit; try discriminate.
      apply andb_true_iff in hit as [hf hx]. f_equal.
      + now apply sound.
      + eapply AppSpine.matches_exact; eauto.
    - unfold ys. rewrite (map_ext_in transform (Ast.subst s 0) _ mapped).
      destruct f; try discriminate; reflexivity.
  Qed.
End ApplicationReplay.

From Stdlib Require Import ZArith.

(** A completed node records the positions read by its subtree. This
    relation also allows a conservative full read for unknown forms,
    overflow and spill-table hits. Child hits use the same relation as
    fresh computations, so replay can be nested. *)
Module SubstitutionReadReplay.
  Import SubstReads.
  Definition valid (k : nat) (t : Ast.term) (m : Z) :=
    forall s r, agrees m s r -> Ast.subst s k t = Ast.subst r k t.

  Lemma all_read k t : valid k t (-1).
  Proof. intros s r H. now rewrite (full _ _ H). Qed.

  Lemma supported k t :
    TemplateSyntaxSharing.syntax_supported k t = true -> valid k t 0.
  Proof.
    intros ok s r _. now rewrite (TemplateSyntaxSharing.syntax_supported_subst s k t ok),
      (TemplateSyntaxSharing.syntax_supported_subst r k t ok).
  Qed.

  Lemma rel k i :
    valid k (Ast.tRel i) (if k <=? i then (2 ^ Z.of_nat (i-k))%Z else 0%Z).
  Proof.
    intros s r [size read]. cbn [Ast.subst]. destruct (k <=? i); [|reflexivity].
    rewrite (read (i-k)), size; [reflexivity|apply Z.pow2_bits_true; lia].
  Qed.

  Definition combine (ms : list Z) := fold_right Z.lor 0%Z ms.
  Lemma children k xs ms : Forall2 (valid k) xs ms ->
    forall s r, agrees (combine ms) s r ->
    map (Ast.subst s k) xs = map (Ast.subst r k) xs.
  Proof.
    induction 1 as [|x m xs ms ok rest ih]; intros s r read; [reflexivity|].
    destruct (join _ _ _ _ read) as [head tail].
    cbn [map]. now rewrite (ok s r head), (ih s r tail).
  Qed.

  Lemma application k f xs m ms : valid k f m -> Forall2 (valid k) xs ms ->
    valid k (Ast.tApp f xs) (Z.lor m (combine ms)).
  Proof.
    intros head args s r H. destruct (join _ _ _ _ H) as [hf hx].
    cbn [Ast.subst]. now rewrite (head s r hf), (children k xs ms args s r hx).
  Qed.

  Lemma binder k na a b m n : valid k a m -> valid (S k) b n ->
    valid k (Ast.tLambda na a b) (Z.lor m n) /\
    valid k (Ast.tProd na a b) (Z.lor m n).
  Proof.
    intros A B. split; intros s r H; destruct (join _ _ _ _ H) as [L R];
      cbn [Ast.subst]; now rewrite (A s r L), (B s r R).
  Qed.

  Lemma let_in k na v a b u m n :
    valid k v u -> valid k a m -> valid (S k) b n ->
    valid k (Ast.tLetIn na v a b) (Z.lor u (Z.lor m n)).
  Proof.
    intros V A B s r H. destruct (join _ _ _ _ H) as [value rest].
    destruct (join _ _ _ _ rest) as [L R].
    cbn [Ast.subst]. now rewrite (V s r value), (A s r L), (B s r R).
  Qed.

  Lemma cast k v kind a u m :
    valid k v u -> valid k a m -> valid k (Ast.tCast v kind a) (Z.lor u m).
  Proof.
    intros V A s r H. destruct (join _ _ _ _ H) as [L R].
    cbn [Ast.subst]. now rewrite (V s r L), (A s r R).
  Qed.

  Lemma projection k p t m : valid k t m -> valid k (Ast.tProj p t) m.
  Proof. intros T s r H. cbn [Ast.subst]. now rewrite (T s r H). Qed.

  (** The native accumulator reserves the sign bit. Reading an index
      beyond the remaining bits conservatively records a full read. *)
  Lemma bounded_rel limit k i :
    valid k (Ast.tRel i)
      (if k <=? i then
         if i - k <? limit then (2 ^ Z.of_nat (i-k))%Z else (-1)%Z
       else 0%Z).
  Proof.
    pose proof (rel k i) as H. destruct (k <=? i); [|exact H].
    destruct (i-k <? limit); [exact H|apply all_read].
  Qed.

  (** An accumulator may contain dependencies of other subterms. Merging
      a completed child's mask keeps both sets of dependencies valid. *)
  Lemma merge k t m j u n : valid k t m -> valid j u n ->
    valid k t (Z.lor m n) /\ valid j u (Z.lor m n).
  Proof.
    intros left right. split; intros s r H;
      destruct (join _ _ _ _ H) as [L R]; [apply left|apply right]; assumption.
  Qed.

  Theorem replay_exact k t m same tail s r result :
    (forall x y, same x y = true -> x = y) ->
    (forall x y, tail x y = true -> x = y) ->
    valid k t m -> result = Ast.subst s k t ->
    compatible same tail m s r = true -> result = Ast.subst r k t.
  Proof.
    intros eq eqs ok -> hit. apply ok. eapply compatible_exact; eauto.
  Qed.
End SubstitutionReadReplay.

From MetaRocq.SafeChecker Require TemplateLNFastConversion TemplateLNSameHeadShortcut TemplateConversionPartial.
From MetaRocq.TemplatePCUIC Require TemplateSyntaxEquality.
Module FastReplay.
Module F := TemplateLNFastConversion.FastConversion.

(** A declaration fixes both policies. Native tables also distinguish
    staging. History records normal returns only, with arbitrary eviction
    between requests. A negative comparison is an inconclusive probe. *)
Section Policy.
Context (ds : Ast.Env.global_declarations) (us : template_universe_comparison).

Definition comparison_key := (nat * Ast.Env.context * Ast.term * Ast.term)%type.
Definition comparison (k : comparison_key) :=
  let '(fuel, Γ, t, u) := k in F.deq ds us (F.ordering ds) tt fuel Γ t u.
Definition head_key := (bool * Ast.Env.context * Ast.term)%type.
Definition head (k : head_key) :=
  let '(unfold_first, Γ, t) := k in
  if unfold_first then F.delta ds us Γ t else F.whnf_core ds us Γ t.

Lemma exact_history {K A : Type} (answer : K -> A) eq_key
    (sound : forall k j, eq_key k j = true -> k = j)
    table k verify store hit check :
  history (fun q a => a = answer q) eq_key table ->
  replay (table k) verify (fun _ : unit => answer k) store hit check
    (fun a _ => a) tt = answer k.
Proof.
  intro H. eapply (replay_observed (fun q a => a = answer q)).
  - exact (history_valid _ _ sound _ H).
  - intros. reflexivity.
Qed.

Definition comparison_replay_exact := exact_history comparison.
Definition head_replay_exact := exact_history head.
(** A completed direct comparison can be replayed at any fuel covering
    its observed recursive calls. This statement includes failed siblings,
    since short-circuit evaluation can inspect them before succeeding.
    A call which saw zero fuel has no such certificate. *)

Definition request := (Ast.Env.context * Ast.term * Ast.term)%type.
Definition answer (fuel : nat) (k : request) :=
  let '(Γ,t,u) := k in comparison (fuel, Γ,t,u).

Definition layer (next : request -> bool) (k : request) :=
  let '(Γ,t,u) := k in
  let cmp := fun Δ x y => next (Δ,x,y) in
  let x := F.whnf_core ds us Γ t in let y := F.whnf_core ds us Γ u in
  (if F.direct then TemplateConversionPartial.template_partial_shortcut t u
   else TemplateSyntaxEquality.eqb_template_term t u) ||
  TemplateLNSameHeadShortcut.TemplateLNSameHeadShortcut.proof_argument ds Γ t ||
  (F.quick ds us cmp Γ x y || (F.direct && F.compare_sorts ds us cmp Γ x y) ||
   F.lazy_delta ds us (F.ordering ds) cmp Γ x y || (F.direct && F.retry ds us cmp Γ x y)).

Lemma unroll n k : answer (S n) k = layer (answer n) k.
Proof. destruct k as [[Γ t] u]. reflexivity. Qed.

(** [children] describes the results observed at this node. Its defining
    property is that replaying these responses fixes the local result.
    Native code tracks only the maximum required height of this tree. *)
Inductive completed : nat -> request -> bool -> Prop :=
| completed_step (bound : nat) k b (children : request -> bool -> Prop) :
    (forall next, (forall j v, children j v -> next j = v) -> layer next k = b) ->
    (forall j v, children j v -> exists need, need <= bound /\ completed need j v) ->
    completed (S bound) k b.

Lemma completed_exact fuel need k b :
  completed need k b -> need <= fuel -> answer fuel k = b.
Proof.
  revert need k b. induction fuel as [|fuel IH]; intros need k b H le;
    destruct H as [bound k b children result calls]; [inversion le|].
  rewrite unroll. apply result. intros j v child.
  destruct (calls _ _ child) as [n [below done]].
  eapply IH; [exact done|]. eapply Nat.le_trans; [exact below|].
  exact (le_S_n _ _ le).
Qed.

Lemma positive_replay_exact eq_key
    (sound : forall k j : request, eq_key k j = true -> k = j)
    table k need fuel :
  history (fun q n => completed n q true) eq_key table ->
  table k = Some need -> need <= fuel -> answer fuel k = true.
Proof.
  intros H found bound.
  exact (completed_exact _ _ _ _ (history_valid _ _ sound _ H _ _ found) bound).
Qed.
End Policy.
End FastReplay.
