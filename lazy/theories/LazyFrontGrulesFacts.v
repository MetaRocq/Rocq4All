(* Distributed under the terms of the MIT license. *)
(** * LazyFrontGrulesFacts.v — what [LazyFrontGrules.front_grules] reads (ARCH-B, front part)

    The k-machine's readings ([IL2.ILLazyMachine.grules]) built by the front
    ([LazyFrontGrules.front_grules]) agree with the declarations, from three
    sides:

    1. **The declarations** ([sing_body_spec], [quot_role_spec]): the
       Template data each reading stands for.
    2. **The driver** (§2, §4): the readings test exactly what today's
       driver tests before its two steps — [ValueDriverTree]'s [vno_lets],
       [vno_fields], [vquot_matched] and upstream's
       [template_quot_relevance] verbatim ([sing_body_driver],
       [quot_role_pos]); on the fuelled driver ([ValueDriverBlock], a
       functor, §4): [vsingleton] steps only on a case whose inductive
       reads a singleton shape and never on one that reads none
       ([vsingleton_step_reading], [vsingleton_no_reading]); [vquot] steps
       only on an eliminator whose declaration reads [QRlift]/[QRind] at
       its matched position, and its [Quot.mk] node reads [QRmk]
       ([vquot_step_reading], [vquot_mk_reading], [vquot_no_reading]).
       The index-free test of the driver ([ind_indices = []], ARCH-K) is
       the machine's [ss_nidx = 0] ([sing_body_nidx]).
    3. **PCUIC** (§5): a singleton reading of a declared inductive is the
       shape of [irrelevant_case_data] / Rocq's [should_invert_case]
       (Irrelevant, one constructor without fields, every elimination
       allowed, no lets; [ss_nidx] the number of declared indices), and
       conversely ([sing_decl_declared], [sing_decl_of_declared]); a
       quotient reading is the declared kind of the retroknowledge's
       constant, and on a well-formed environment the relevance filter
       drops no eliminator ([quot_role_declared], [quot_atom_declared],
       [quot_atom_of_declared]).

    The tables (§3): the reading of a table entry is the reading of the
    entry's declaration ([front_gr_sing_ind], [front_gr_quot_atom]); off the
    lists nothing ([front_gr_sing_of], [front_gr_quot_of]); the machine's
    two tests in these terms ([front_sing_fires], [front_quot_pos],
    [front_quot_mk]); a singleton's cases are frozen
    ([case_view_sing], [cinfo_sing_frozen]); with no reading at all the
    machine's tests are [gr_none]'s ([front_grules_none]). *)

From Stdlib Require Import List Arith Lia PArith Bool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Common Require Environment.
From MetaRocq.Template Require Import Ast TemplateBasicAst.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionPartial.
From IL2 Require Import IL ILRed ILMachine Thunk ILLazyMachine.
From MetaRocq.Lazy Require Import LazyIndex LazyFront LazyFrontFacts LazyFrontGrules.
Import ListNotations.

Module T := Ast.
Module E := Ast.Env.
Module B := TemplateBasicAst.

Set Default Goal Selector "!".
Open Scope bool_scope.

Local Abbreviation qrel cb u k := (TemplateConversionPartial.TemplatePartial.template_quot_relevance cb u k).

(** ** 1. The declarations *)

Lemma sing_body_spec md id ss : sing_body md id = Some ss <->
  id.(E.ind_relevance) = Irrelevant /\ (exists cd, id.(E.ind_ctors) = [cd] /\ cd.(E.cstr_args) = []) /\
  id.(E.ind_kelim) = IntoAny /\ lz_no_lets md.(E.ind_params) = true /\ lz_no_lets id.(E.ind_indices) = true /\
  ss = mksing md.(E.ind_npars) #|id.(E.ind_indices)|.
Proof.
  unfold sing_body. split.
  - intros H. destruct (E.ind_relevance id) eqn:Er; try discriminate H.
    destruct (E.ind_ctors id) as [|cd [|]] eqn:Ec; try discriminate H.
    destruct (E.ind_kelim id) eqn:Ek; try discriminate H.
    destruct (lz_no_lets (E.ind_params md)) eqn:E1; try discriminate H.
    destruct (lz_no_lets (E.ind_indices id)) eqn:E2; try discriminate H.
    destruct (E.cstr_args cd) eqn:Ea; try discriminate H.
    injection H as <-. repeat split; auto. exists cd. auto.
  - intros (Er & (cd & Ec & Ea) & Ek & E1 & E2 & ->). rewrite Er, Ec, Ek, E1, E2, Ea. reflexivity.
Qed.

Lemma sing_body_nidx md id ss : sing_body md id = Some ss -> (ss_nidx ss = 0 <-> id.(E.ind_indices) = []).
Proof.
  intros (_ & _ & _ & _ & _ & ->)%sing_body_spec. cbn [ss_nidx].
  destruct (E.ind_indices id); cbn; split; congruence.
Qed.

Lemma sing_body_npars md id ss : sing_body md id = Some ss -> ss_npars ss = md.(E.ind_npars).
Proof. intros (_ & _ & _ & _ & _ & ->)%sing_body_spec. reflexivity. Qed.

(** The driver's further test ([template_case_step]'s proof check) holds. *)
Lemma sing_body_fields md id ss cd : sing_body md id = Some ss -> id.(E.ind_ctors) = [cd] ->
  TemplateConversion.template_constructor_fields_are_proofs cd = true.
Proof.
  intros (_ & (cd' & Ec & Ea) & _)%sing_body_spec E. rewrite Ec in E. injection E as <-.
  unfold TemplateConversion.template_constructor_fields_are_proofs. rewrite Ea. reflexivity.
Qed.

Lemma quot_role_spec cb u r : quot_role cb u = Some r <->
  match r with
  | QRmk => cb.(E.cst_quot) = Some Environment.QuotMk
  | QRlift => cb.(E.cst_quot) = Some Environment.QuotLift /\ qrel cb u 5 = Some Relevant
  | QRind => cb.(E.cst_quot) = Some Environment.QuotInd /\ qrel cb u 4 = Some Relevant
  end.
Proof.
  unfold quot_role. destruct (E.cst_quot cb) as [[]|];
    [| |destruct (qrel cb u 5) as [[]|] eqn:E|destruct (qrel cb u 4) as [[]|] eqn:E|];
    destruct r; split; intros H; try congruence; try (destruct H; congruence); split; reflexivity.
Qed.

(** ** 2. The driver's tests: [LazyFrontGrulesDriver] (kept apart so that the
    typed machine, which reads §5, does not import the driver). *)

Definition role_pos (r : option qrole) : option nat :=
  match r with Some QRlift => Some 5 | Some QRind => Some 4 | _ => None end.

(** [vquot_mk]'s kind test. *)
Lemma quot_role_mk cb u : quot_role cb u = Some QRmk <-> cb.(E.cst_quot) = Some Environment.QuotMk.
Proof. exact (quot_role_spec cb u QRmk). Qed.

(** ** 3. The tables *)

Lemma sing_decl_frozen Σ i b b' : sing_decl Σ (i, b) = sing_decl Σ (i, b').
Proof. reflexivity. Qed.

(** A singleton's cases are frozen ([case_view] builds contexts only for a
    [Relevant] inductive): its [ci_ind_i] is the alias, on which ι never
    fires, so [ILLazyMachine]'s T1 is the only rule for it. *)
Lemma case_view_sing Σ ci p brs b : sing_decl Σ (ci.(ci_ind), b) <> None -> case_view Σ ci p brs = None.
Proof.
  unfold sing_decl, case_view. cbn [fst]. destruct (lz_inductive Σ (ci_ind ci)) as [[md id]|]; [|reflexivity].
  intros H. destruct (sing_body md id) as [ss|] eqn:Es; [|congruence].
  apply sing_body_spec in Es as (-> & _). reflexivity.
Qed.

Lemma cinfo_sing_frozen Σ tb ci p brs b : sing_decl Σ (ci.(ci_ind), b) <> None ->
  cinfo_of tb ci p (is_frozen (case_view Σ ci p brs)) = cinfo_of tb ci p true /\
  ci_ind_i (cinfo_of tb ci p true) = tb_ind tb ci.(ci_ind) true.
Proof. intros H. rewrite (case_view_sing Σ ci p brs b H). split; reflexivity. Qed.

Section Front.
Variables (Σ : E.global_declarations) (Ls : lists).
Local Abbreviation tb := (lazy_tables Ls).
Local Abbreviation gr := (front_grules Σ Ls).

Lemma front_gr_sing_nth k :
  gr_sing gr k = match nth_error (l_inds Ls) (gidx_to_nat k) with Some x => sing_decl Σ x | None => None end.
Proof.
  unfold front_grules; cbn [gr_sing]. rewrite get_or_of, nth_error_map.
  destruct (nth_error (l_inds Ls) (gidx_to_nat k)); [apply Thunk.force_delay|apply Thunk.force_pure].
Qed.

Lemma front_gr_quot_nth g :
  gr_quot gr g = match nth_error (l_atoms Ls) (gidx_to_nat g) with Some a => quot_atom Σ a | None => None end.
Proof.
  unfold front_grules; cbn [gr_quot]. rewrite get_or_of, nth_error_map.
  destruct (nth_error (l_atoms Ls) (gidx_to_nat g)); [apply Thunk.force_delay|apply Thunk.force_pure].
Qed.

(** Totality: every index reads; off the lists, nothing. *)
Lemma front_gr_sing_of k : gr_sing gr k =
  if Nat.ltb (gidx_to_nat k) (length (l_inds Ls)) then sing_decl Σ (tb_ind_of tb k) else None.
Proof.
  rewrite front_gr_sing_nth, tb_ind_of_nth. destruct (Nat.ltb_spec (gidx_to_nat k) (length (l_inds Ls))) as [H|H].
  - destruct (nth_error (l_inds Ls) (gidx_to_nat k)) eqn:E; [reflexivity|apply nth_error_None in E; lia].
  - rewrite (proj2 (nth_error_None _ _) H). reflexivity.
Qed.

Lemma front_gr_quot_of g : gr_quot gr g =
  if Nat.ltb (gidx_to_nat g) (length (l_atoms Ls)) then quot_atom Σ (tb_atom_of tb g) else None.
Proof.
  rewrite front_gr_quot_nth, tb_atom_of_nth. destruct (Nat.ltb_spec (gidx_to_nat g) (length (l_atoms Ls))) as [H|H].
  - destruct (nth_error (l_atoms Ls) (gidx_to_nat g)) eqn:E; [reflexivity|apply nth_error_None in E; lia].
  - rewrite (proj2 (nth_error_None _ _) H). reflexivity.
Qed.

(** On the table's entries: the entry's declaration. *)
Lemma front_gr_sing_ind i b : In (i, b) (l_inds Ls) -> gr_sing gr (tb_ind tb i b) = sing_decl Σ (i, b).
Proof.
  intros H. rewrite front_gr_sing_nth. cbn [lazy_tables tb_ind].
  rewrite (find_or_in eq_ind eq_ind_iff ikey), gidx_to_of, (index_of_nth _ eq_ind_iff) by exact H. reflexivity.
Qed.

Lemma front_gr_quot_atom a : In a (l_atoms Ls) -> gr_quot gr (tb_atom tb a) = quot_atom Σ a.
Proof.
  intros H. rewrite front_gr_quot_nth, tb_atom_mem, gidx_to_of, (index_of_nth _ eqb_latom_iff) by exact H. reflexivity.
Qed.

(** The machine's T1 test ([sing_fires]) on the front's readings. *)
Lemma front_sing_fires F ci brs nidx b : sing_fires F gr ci brs = Some (nidx, b) <->
  f_iota F = true /\ ci_rel_i ci = Relevant /\ brs = [([], b)] /\
  gidx_to_nat (ci_ind_i ci) < length (l_inds Ls) /\
  exists md id ss, lz_inductive Σ (fst (tb_ind_of tb (ci_ind_i ci))) = Some (md, id) /\
    sing_body md id = Some ss /\ nidx = #|id.(E.ind_indices)|.
Proof.
  unfold sing_fires. rewrite front_gr_sing_of. unfold sing_decl. split.
  - destruct (f_iota F) eqn:Ei; [|discriminate]. destruct (ci_rel_i ci) eqn:Er; [|discriminate].
    destruct (Nat.ltb_spec (gidx_to_nat (ci_ind_i ci)) (length (l_inds Ls))) as [Hl|Hl]; [|discriminate].
    destruct (lz_inductive Σ (fst (tb_ind_of tb (ci_ind_i ci)))) as [[md id]|] eqn:El; [|discriminate].
    destruct (sing_body md id) as [ss|] eqn:Es; [|discriminate].
    destruct brs as [|[[|] b'] [|]]; try discriminate. intros H. injection H as <- <-.
    repeat split; auto. exists md, id, ss. repeat split; auto.
    apply sing_body_spec in Es as (_ & _ & _ & _ & _ & ->). reflexivity.
  - intros (-> & -> & -> & Hl & md & id & ss & El & Es & ->).
    rewrite (proj2 (Nat.ltb_lt _ _) Hl), El, Es. apply sing_body_spec in Es as (_ & _ & _ & _ & _ & ->). reflexivity.
Qed.

Lemma front_quot_mk g : gr_quot gr g = Some QRmk <->
  gidx_to_nat g < length (l_atoms Ls) /\
  exists c u cb, tb_atom_of tb g = AConst c u /\ lz_lookup Σ c = Some (E.ConstantDecl cb) /\
    cb.(E.cst_quot) = Some Environment.QuotMk.
Proof.
  rewrite front_gr_quot_of.
  destruct (Nat.ltb_spec (gidx_to_nat g) (length (l_atoms Ls))) as [Hl|Hl].
  - unfold quot_atom. destruct (tb_atom_of tb g) as [| |c u|] eqn:Ea;
      try (split; [discriminate|intros (_ & c' & u' & cb & H & _); discriminate H]).
    destruct (lz_lookup Σ c) as [[cb|md]|] eqn:Ec;
      try (split; [discriminate|intros (_ & c' & u' & cb' & H & H' & _); injection H as <- <-; rewrite Ec in H'; discriminate H']).
    rewrite quot_role_mk. split.
    + intros H. split; [exact Hl|]. exists c, u, cb. auto.
    + intros (_ & c' & u' & cb' & H & H' & H''). injection H as <- <-. rewrite Ec in H'. injection H' as <-. exact H''.
  - split; [discriminate|intros [H _]; lia].
Qed.

(** No reading on the lists: the machine's tests are [gr_none]'s. *)
Lemma front_grules_none :
  (forall x, In x (l_inds Ls) -> sing_decl Σ x = None) -> (forall a, In a (l_atoms Ls) -> quot_atom Σ a = None) ->
  (forall k, gr_sing gr k = None) /\ (forall g, gr_quot gr g = None) /\
  (forall F ci brs, sing_fires F gr ci brs = sing_fires F gr_none ci brs) /\
  (forall a, quot_pos gr a = quot_pos gr_none a) /\ (forall w, quot_mk_arg gr w = quot_mk_arg gr_none w).
Proof.
  intros Hs Hq.
  assert (S0 : forall k, gr_sing gr k = None).
  { intros k. rewrite front_gr_sing_nth. destruct (nth_error (l_inds Ls) (gidx_to_nat k)) eqn:E; [|reflexivity].
    apply Hs. eapply nth_error_In. exact E. }
  assert (Q0 : forall g, gr_quot gr g = None).
  { intros g. rewrite front_gr_quot_nth. destruct (nth_error (l_atoms Ls) (gidx_to_nat g)) eqn:E; [|reflexivity].
    apply Hq. eapply nth_error_In. exact E. }
  split; [exact S0|]. split; [exact Q0|]. split; [|split].
  - intros F ci brs. unfold sing_fires. rewrite S0. reflexivity.
  - intros a. destruct a; cbn [quot_pos]; try reflexivity. rewrite Q0. reflexivity.
  - intros w. unfold quot_mk_arg.
    repeat first [rewrite Q0; reflexivity
                 |match goal with |- match ?x with _ => _ end = _ => destruct x; try reflexivity end].
Qed.

End Front.

(** ** 4. The fuelled driver: [LazyFrontGrulesDriver]. *)

(** ** 5. PCUIC: the kernel's shapes

    The front reads the Template declarations the engines compare in;
    [StagedAgree.env_agree] ties them to the PCUIC environment.  A
    singleton reading is Rocq's [should_invert_case] shape on the
    declaration (and [irrelevant_case_data]'s [ic_relevance],
    [ic_elimination], [ic_one_constructor], with no field and no let), and
    every such declaration reads one; a quotient reading is the declared
    kind of the retroknowledge's constant, and on a well-formed environment
    every declared eliminator reads its role (the relevance filter is the
    schema's: [quot_schema_matched_binder]). *)

From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICLiftSubst PCUICGuard.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversionFoundations TemplateConversionPartialProofs.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonInduction.
From MetaRocq.Lazy Require StagedAgree.

Lemma lz_no_lets_trans Δ : lz_no_lets (trans_local Δ) = true <-> assumption_context Δ.
Proof.
  induction Δ as [|[na [b|] A s0] Δ ih]; cbn.
  - split; [intros _; constructor|reflexivity].
  - split; [discriminate|intros h; inversion h].
  - rewrite ih. split; [intros h; constructor; exact h|intros h; inversion h; assumption].
Qed.

Lemma length_trans_local Δ : #|trans_local Δ| = #|Δ|.
Proof. unfold trans_local. apply length_map. Qed.

Lemma lz_lookup_template ds kn : lz_lookup ds kn = TemplateConversion.template_lookup ds kn.
Proof. induction ds as [|[n d] ds IH]; cbn; [reflexivity|]. destruct (eqb n kn); [reflexivity|exact IH]. Qed.

Lemma lz_inductive_template ds ind : lz_inductive ds ind = TemplateConversion.template_inductive ds ind.
Proof.
  unfold lz_inductive, TemplateRed.tred_inductive, TemplateConversion.template_inductive.
  change (TemplateRed.tred_lookup ds) with (lz_lookup ds). rewrite lz_lookup_template.
  destruct (TemplateConversion.template_lookup ds _); reflexivity.
Qed.

(** Every elimination allowed is [IntoAny]. *)
Lemma allowed_all_any (k : option allowed_eliminations) :
  (forall s, is_allowed_ind_elimination k s) <-> k = Some IntoAny.
Proof.
  split.
  - intros h. specialize (h Sort.type0). destruct k as [[]|]; cbn in h; try discriminate h. reflexivity.
  - intros -> s. reflexivity.
Qed.

(** The shape, through the translation of one declaration. *)
Lemma sing_body_trans {kn md id rmd rid ss u0} :
  trans_minductive_body kn md = Some rmd ->
  trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)| u0 id = Some rid ->
  sing_body rmd rid = Some ss <->
  id.(ind_relevance) = Irrelevant /\ (exists cdecl, id.(ind_ctors) = [cdecl] /\ cdecl.(cstr_args) = []) /\
  (forall s, is_allowed_ind_elimination id.(ind_kelim) s) /\
  assumption_context md.(ind_params) /\ assumption_context id.(ind_indices) /\
  ss = mksing md.(ind_npars) #|id.(ind_indices)|.
Proof.
  intros hb hi. unfold trans_minductive_body in hb.
  destruct (map_option_out _) as [bodies|]; [|discriminate hb]. injection hb as <-.
  unfold trans_one_ind_body in hi. destruct (ind_kelim id) as [k|] eqn:hk; [|discriminate hi].
  injection hi as <-. rewrite sing_body_spec. cbn [E.ind_relevance E.ind_ctors E.ind_kelim E.ind_params E.ind_indices E.ind_npars].
  rewrite allowed_all_any, !lz_no_lets_trans, length_trans_local. split.
  - intros (hr & (cd & hc & ha) & -> & h1 & h2 & ->). split; [exact hr|]. split; [|auto].
    destruct (ind_ctors id) as [|cdecl [|]]; cbn in hc; try discriminate hc. injection hc as hc.
    exists cdecl. split; [reflexivity|]. subst cd. cbn [trans_constructor_body E.cstr_args] in ha.
    apply (f_equal (@List.length _)) in ha. unfold abstract_block_context in ha.
    rewrite mapi_length, length_trans_local in ha. destruct (cstr_args cdecl); [reflexivity|discriminate ha].
  - intros (hr & (cdecl & hc & ha) & he & h1 & h2 & ->). injection he as ->.
    split; [exact hr|]. split; [|auto]. rewrite hc. eexists. split; [reflexivity|].
    cbn [trans_constructor_body E.cstr_args]. rewrite ha. reflexivity.
Qed.

Section Pcuic.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} (wfΣ : wf Σ)
  {declarations : E.global_declarations}
  (agree : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations).

(** A singleton reading of a declared inductive: the kernel's shape. *)
Lemma sing_decl_declared {ind md id b ss} : declared_inductive Σ ind md id ->
  sing_decl declarations (ind, b) = Some ss ->
  id.(ind_relevance) = Irrelevant /\ (exists cdecl, id.(ind_ctors) = [cdecl] /\ cdecl.(cstr_args) = []) /\
  (forall s, is_allowed_ind_elimination id.(ind_kelim) s) /\
  assumption_context md.(ind_params) /\ assumption_context id.(ind_indices) /\
  ss_npars ss = md.(ind_npars) /\ ss_nidx ss = #|id.(ind_indices)|.
Proof.
  intros hd hs. unfold sing_decl in hs. cbn [fst] in hs. rewrite lz_inductive_template in hs.
  destruct (StagedAgree.agree_declared_inductive_sum wfΣ agree hd) as [[rmd [rid [[hb hi] hl]]]|pending].
  - rewrite hl in hs. apply (sing_body_trans hb hi) in hs as (h1 & h2 & h3 & h4 & h5 & ->). cbn. auto 7.
  - rewrite (StagedAgree.pending_inductive_none pending) in hs. discriminate hs.
Qed.

(** Conversely, every declared inductive of that shape reads it. *)
Lemma sing_decl_of_declared {ind md id b cdecl} : declared_inductive Σ ind md id ->
  id.(ind_relevance) = Irrelevant -> id.(ind_ctors) = [cdecl] -> cdecl.(cstr_args) = [] ->
  (forall s, is_allowed_ind_elimination id.(ind_kelim) s) ->
  assumption_context md.(ind_params) -> assumption_context id.(ind_indices) ->
  sing_decl declarations (ind, b) = Some (mksing md.(ind_npars) #|id.(ind_indices)|).
Proof.
  intros hd hr hc ha he h1 h2. unfold sing_decl. cbn [fst]. rewrite lz_inductive_template.
  assert (hk : ind_kelim id <> None) by (apply allowed_all_any in he; rewrite he; discriminate).
  destruct (StagedAgree.agree_declared_inductive wfΣ agree hd hk) as [rmd [rid [[hb hi] hl]]].
  rewrite hl. apply (sing_body_trans hb hi). split; [exact hr|]. split; [exists cdecl; auto|]. auto.
Qed.

Definition role_kind (r : qrole) : Environment.quot_kind :=
  match r with QRmk => Environment.QuotMk | QRlift => Environment.QuotLift | QRind => Environment.QuotInd end.

Definition kind_role (k : Environment.quot_kind) : option qrole :=
  match k with
  | Environment.QuotMk => Some QRmk | Environment.QuotLift => Some QRlift | Environment.QuotInd => Some QRind
  | Environment.QuotType => None
  end.

(** On a well-formed environment a declared constant's role is its kind:
    the eliminators' matched binder is the schema's relevant [q]. *)
Lemma quot_role_declared {c decl k} u : declared_constant Σ c decl -> decl.(cst_quot) = Some k ->
  quot_role (trans_constant_body decl) u = kind_role k.
Proof.
  intros hd hk. unfold quot_role. cbn [trans_constant_body E.cst_quot]. rewrite hk.
  destruct k; try reflexivity.
  all: unfold TemplateConversionPartial.TemplatePartial.template_quot_relevance; cbn [trans_constant_body E.cst_type].
  all: rewrite <- TemplateConversionFoundations.TemplateConversionTranslation.trans_subst_instance,
         TemplateConversionFoundations.TemplateConversionContexts.trans_telescope_binder.
  all: destruct (PCUICNormalComparisonInduction.quot_eliminator_schema wfΣ hd hk I) as [q [m [e [dq [_ [_ hs]]]]]].
  all: rewrite hs.
  - rewrite (TemplateConversionPartialProofs.TemplateConversionPartialEndpoint.quot_schema_matched_binder
               q m e Environment.QuotLift 5 u eq_refl). reflexivity.
  - rewrite (TemplateConversionPartialProofs.TemplateConversionPartialEndpoint.quot_schema_matched_binder
               q m e Environment.QuotInd 4 u eq_refl). reflexivity.
Qed.

(** A quotient reading of a constant atom: a declared constant of that kind. *)
Lemma quot_atom_declared c u r : quot_atom declarations (AConst c u) = Some r ->
  ∑ decl, declared_constant Σ c decl × (decl.(cst_quot) = Some (role_kind r)).
Proof.
  unfold quot_atom. rewrite lz_lookup_template.
  destruct (TemplateConversion.template_lookup declarations c) as [rd|] eqn:hl; [|discriminate].
  destruct (StagedAgree.agree_lookup_back wfΣ agree c rd hl) as [d [hf ht]].
  destruct d as [decl|md]; cbn [trans_global_decl] in ht.
  - injection ht as <-. intros hr. exists decl. split; [apply declared_constant_from_gen; exact hf|].
    apply quot_role_spec in hr. cbn [trans_constant_body E.cst_quot] in hr.
    destruct r; [exact hr|exact (proj1 hr)|exact (proj1 hr)].
  - destruct (trans_minductive_body c md); cbn in ht; [|discriminate ht]. injection ht as <-. discriminate.
Qed.

(** Conversely, every declared constant reads its kind's role. *)
Lemma quot_atom_of_declared c u decl k : declared_constant Σ c decl -> decl.(cst_quot) = Some k ->
  quot_atom declarations (AConst c u) = kind_role k.
Proof.
  intros hd hk. unfold quot_atom. rewrite lz_lookup_template, (StagedAgree.agree_declared_constant wfΣ agree c decl hd).
  exact (quot_role_declared u hd hk).
Qed.

Lemma quot_atom_none_declared c u decl : declared_constant Σ c decl -> decl.(cst_quot) = None ->
  quot_atom declarations (AConst c u) = None.
Proof.
  intros hd hk. unfold quot_atom. rewrite lz_lookup_template, (StagedAgree.agree_declared_constant wfΣ agree c decl hd).
  unfold quot_role. cbn [trans_constant_body E.cst_quot]. rewrite hk. reflexivity.
Qed.

End Pcuic.

(** The machine's T1 test on the front's readings, in the kernel's terms:
    ι on, a [Relevant] case, the unique branch binding nothing, and the
    case's inductive of [should_invert_case]'s shape with [nidx] its
    declared indices. *)
Lemma front_sing_fires_declared {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} (wfΣ : wf Σ)
  {declarations} (agree : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations)
  Ls F ci brs nidx b md id :
  sing_fires F (front_grules declarations Ls) ci brs = Some (nidx, b) ->
  declared_inductive Σ (fst (tb_ind_of (lazy_tables Ls) (ci_ind_i ci))) md id ->
  f_iota F = true /\ ci_rel_i ci = Relevant /\ brs = [([], b)] /\
  id.(ind_relevance) = Irrelevant /\ (exists cdecl, id.(ind_ctors) = [cdecl] /\ cdecl.(cstr_args) = []) /\
  (forall s, is_allowed_ind_elimination id.(ind_kelim) s) /\
  assumption_context md.(ind_params) /\ assumption_context id.(ind_indices) /\ nidx = #|id.(ind_indices)|.
Proof.
  intros hf hd. pose proof hf as hf'.
  apply front_sing_fires in hf as (hi & hr & hb & hl & rmd & rid & ss & hlook & hs & ->).
  assert (hsd : sing_decl declarations (tb_ind_of (lazy_tables Ls) (ci_ind_i ci)) = Some ss).
  { unfold sing_decl. rewrite hlook. exact hs. }
  destruct (tb_ind_of (lazy_tables Ls) (ci_ind_i ci)) as [ind fr] eqn:he. cbn [fst] in hd, hlook.
  destruct (sing_decl_declared wfΣ agree hd hsd) as (h1 & h2 & h3 & h4 & h5 & _ & h7).
  rewrite lz_inductive_template in hlook.
  destruct (StagedAgree.agree_declared_inductive_sum wfΣ agree hd) as [[rmd' [rid' [[hb' hi'] hl']]]|pending].
  - rewrite hl' in hlook. injection hlook as <- <-.
    unfold trans_one_ind_body in hi'. destruct (ind_kelim id); [|discriminate hi']. injection hi' as <-.
    cbn [E.ind_indices]. rewrite length_trans_local. auto 10.
  - rewrite (StagedAgree.pending_inductive_none pending) in hlook. discriminate hlook.
Qed.
