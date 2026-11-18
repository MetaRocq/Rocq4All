(** * Decision F stage 3, layer 1 (run 59): the decidable checks over the born table

    The gate-side checks that a gate reading the born keys (decision F,
    stage 3) evaluates, computed once through a shared record built on top
    of [NestedMvpShare.mvp_share] (the inner keys, the old keys and the old
    originals are reused; only the born pass, the born copies and the born
    block are added).  NOT read by any gate yet: the consumers (constructor
    typing of a born-copy reference, the τ side) are the next layer, see the
    run 59 RESUME block of [NESTED_MODEL_HANDOFF.md].

    - [mvp_rec_fields_okb_b]: the recursive-field check of a container
      copy, where a fixed field that the born pass turns into a born-copy
      reference ([mvp_born_at] gives [Some]) is accepted like a recursive
      field (design §5: a born field is typed like a [mk_rec] field of the
      copy it references).
    - [mvp_container_capb_bsh]: the per-entry capture check
      ([mvp_container_capb_sh]) with that recursive-field check, read on the
      born block and the entry's own telescope.
    - [mvp_copy_capb_bsh], [mvp_copies_validb_bsh]: the copy conjuncts over
      the born table; [mvp_born_okb_bsh]: closure + both.

    Equations: [mvp_bshare_mt] (the shared born block is [mvp_compile_born]),
    [mvp_bshare_T] (its table is [mvp_btab_born]). *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations
  NestedSupportedTarget NestedMvpCompile NestedMvpInfer NestedMvpConv NestedMvpCvLead NestedMvpTarget NestedMvpShare
  NestedMvpShareChecks NestedMvpBorn.

Import PCUICEnvironment.

Section BornChecks.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).

(** ** The shared born record *)
Record mvp_bshared := {
  bsh_sh : mvp_shared ;
  bsh_T : mvp_btab ;
  bsh_cps : list nested_body_view ;
  bsh_mt : mutual_inductive_body }.

Definition mvp_bshare_of (sh : mvp_shared) : mvp_bshared :=
  let ik := sh.(msh_ik) in
  let keys := sh.(msh_keys) in
  let T := mvp_born_pass Σ target md Σ (mvp_btab0 Σ kn target md ik keys) keys in
  let cps := mvp_copies_T Σ target md ik keys T in
  {| bsh_sh := sh ; bsh_T := T ; bsh_cps := cps ;
     bsh_mt := nested_declaration_block target md.(ind_universes) (mvp_params md) sh.(msh_origs) cps |}.

Definition mvp_bshare : mvp_bshared := mvp_bshare_of (mvp_share Σ kn target md).

Lemma mvp_bshare_T : bsh_T mvp_bshare = mvp_btab_born Σ kn target md.
Proof.
  rewrite /mvp_btab_born /mvp_btab_init /mvp_bkeys /mvp_btab0 map_map map_id. reflexivity.
Qed.

Lemma mvp_bshare_cps : bsh_cps mvp_bshare = mvp_copies_born Σ kn target md.
Proof. reflexivity. Qed.

Lemma mvp_bshare_mt : bsh_mt mvp_bshare = mvp_compile_born Σ kn target md.
Proof.
  rewrite /mvp_bshare /mvp_bshare_of /mvp_compile_born. cbn [bsh_mt].
  rewrite mvp_share_origs. reflexivity.
Qed.

(** ** The born index-instance check (run 62)

    A born field becomes the reference [mvp_born_ref] to the copy of its
    key [k'], with arguments the capture variables [map tRel (rev cs)]
    followed by the index arguments [skipn npars' r2] of the normalised
    occurrence.  Their expected types are the index telescope of the born
    copy, i.e. the container's indices INSTANTIATED AT THE NORMALISED
    uniform arguments [k'.2] (copy references, target terms).  A check on
    the container side (as [mvp_lead_instb_g] for [mk_rec] fields) types
    the indices against the telescope instantiated at the UNnormalised
    arguments, which is not convertible in the target environment to the
    copy telescope (a container occurrence and the reference to its copy
    are distinct inductives); see the run 62 RESUME block.  The decidable
    check of run 62 is therefore the degenerate instance check: the born
    container body has NO index ([is_nil ind_indices]); then the index
    part of the reference is empty and the copy's index telescope is
    empty, and only the capture arguments remain to be typed.  It restricts
    only the new born acceptance ([mvp_born_okb_bsh], not read by any gate). *)
Definition mvp_born_ixb (r : option (mvp_btab * inductive * mvp_key * list term)) : bool :=
  match r with
  | Some (_, ind', _, _) =>
    match mvp_bcontainer Σ ind' with Some (_, b) => is_nil b.(ind_indices) | None => false end
  | None => false
  end.

Lemma mvp_born_ixb_some r : mvp_born_ixb r -> isSome r.
Proof. by destruct r as [[[[]]]|]. Qed.

(** Inversion of a born key. *)
Lemma mvp_born_key_inv d cty t ind' k' cs bs : mvp_born_key Σ target d cty t = Some (ind', k', cs, bs) ->
  exists u args c b, t = tInd ind' u args /\ mvp_bcontainer Σ ind' = Some (c, b) /\
    #|args| = c.(ind_npars) + #|b.(ind_indices)| /\ cs = mvp_occ_captures Σ d t /\
    mvp_born_binders cty 0 (List.rev cs) = Some bs /\
    k' = (ind'.(inductive_mind), u, map (mvp_abstract cs d) (firstn c.(ind_npars) args)).
Proof.
  rewrite /mvp_born_key. destruct t as [| | | | | | | | | | ind u args| | | | | | |]; try discriminate.
  destruct (inductive_mind ind == target); [discriminate|].
  destruct (mvp_bcontainer Σ ind) as [[c b]|] eqn:ec; [|discriminate].
  destruct (mvp_icontainer c && _ && _ && _) eqn:hc; [|discriminate].
  destruct mvp_born_binders as [bs'|] eqn:eb; [|discriminate].
  intros [= <- <- <- <-]. move/andP: hc => [/andP [/andP [_ hl] _] _].
  exists u, args, c, b. repeat split; try reflexivity; try assumption. exact (proj1 (Nat.eqb_eq _ _) hl).
Qed.

(** Inversion of a born field: the reference arguments are the capture
    variables followed by the normalised index arguments. *)
Lemma mvp_born_field_inv T d cty t T' ind' k' idx :
  mvp_born_field Σ target md T d cty t = Some (T', ind', k', idx) ->
  exists u args cs bs c b, t = tInd ind' u args /\
    mvp_born_key Σ target d cty (tInd ind' u (mvp_born_norms Σ target md T d cty args).2) = Some (ind', k', cs, bs) /\
    mvp_bcontainer Σ ind' = Some (c, b) /\
    #|(mvp_born_norms Σ target md T d cty args).2| = c.(ind_npars) + #|b.(ind_indices)| /\
    mvp_born_binders cty 0 (List.rev cs) = Some bs /\
    T' = mvp_badd k' bs (mvp_born_norms Σ target md T d cty args).1 /\
    idx = map tRel (List.rev cs) ++ skipn c.(ind_npars) (mvp_born_norms Σ target md T d cty args).2.
Proof.
  rewrite /mvp_born_field. destruct no_ind_occ; [discriminate|].
  destruct t as [| | | | | | | | | | ind u args| | | | | | |]; try discriminate.
  destruct (inductive_mind ind == target); [discriminate|].
  destruct mvp_born_key as [[[[ind0 k0] cs] bs]|] eqn:ek; [|discriminate].
  destruct (mvp_bcontainer Σ ind0) as [[c b0]|] eqn:ec; [|discriminate].
  intros [= <- <- <- <-].
  destruct (mvp_born_key_inv _ _ _ _ _ _ _ ek) as (u' & args' & c' & b & [= <- <- <-] & ec' & hl & _ & hb & _).
  rewrite ec in ec'. injection ec' as <- <-.
  exists u, args, cs, bs, c, b0. repeat split; try reflexivity; assumption.
Qed.

Lemma mvp_born_binders_length cty l : forall p bs, mvp_born_binders cty p l = Some bs -> #|bs| = #|l|.
Proof.
  induction l as [|i l IH]; intros p bs; cbn; [by intros [= <-]|].
  destruct (cty i); [|discriminate]. destruct mvp_born_binders as [bs'|] eqn:e; [|discriminate].
  intros [= <-]. cbn. f_equal. exact (IH _ _ e).
Qed.

(** Soundness of the index-instance check: the born container body has no
    index, the reference arguments are exactly the capture variables, one
    per binder of the born telescope, and the copy's index telescope is
    empty. *)
Lemma mvp_born_field_noix T d cty t T' ind' k' idx :
  mvp_born_field Σ target md T d cty t = Some (T', ind', k', idx) ->
  mvp_born_ixb (Some (T', ind', k', idx)) ->
  exists cs bs c b, mvp_bcontainer Σ ind' = Some (c, b) /\ b.(ind_indices) = [] /\
    mvp_copy_indices k' b = [] /\ idx = map tRel (List.rev cs) /\
    mvp_born_binders cty 0 (List.rev cs) = Some bs /\ #|bs| = #|cs| /\ T' = mvp_badd k' bs (mvp_born_norms Σ target md T d cty (match t with tInd _ _ args => args | _ => [] end)).1.
Proof.
  intros h. destruct (mvp_born_field_inv _ _ _ _ _ _ _ _ h) as (u & args & cs & bs & c & b & -> & ek & ec & hl & hb & eT & ei).
  intros hi. have hn : is_nil b.(ind_indices) by move: hi; rewrite /mvp_born_ixb ec.
  destruct (ind_indices b) eqn:eb; [|discriminate].
  exists cs, bs, c, b. split; [exact ec|split; [exact eb|split; [by rewrite /mvp_copy_indices eb|]]].
  split; [rewrite ei skipn_all2; [cbn in hl; lia|]; by rewrite app_nil_r|].
  split; [exact hb|split; [rewrite (mvp_born_binders_length _ _ _ _ hb); apply List.length_rev|exact eT]].
Qed.

Lemma mvp_born_at_noix T C cmd k kc Tc q tc T' ind' k' idx :
  mvp_born_at Σ target md T C cmd k kc Tc q tc = Some (T', ind', k', idx) ->
  mvp_born_ixb (Some (T', ind', k', idx)) ->
  mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q tc = mk_fixed /\
  exists cs bs c b, mvp_bcontainer Σ ind' = Some (c, b) /\ b.(ind_indices) = [] /\
    mvp_copy_indices k' b = [] /\ idx = map tRel (List.rev cs) /\
    mvp_born_binders (mvp_born_capty Σ target k kc C cmd Tc q) 0 (List.rev cs) = Some bs /\ #|bs| = #|cs|.
Proof.
  rewrite /mvp_born_at. destruct mvp_classify; try discriminate. intros h hi. split; [reflexivity|].
  destruct (mvp_born_field_noix _ _ _ _ _ _ _ _ h hi) as (cs & bs & c & b & h1 & h2 & h3 & h4 & h5 & h6 & _).
  exists cs, bs, c, b. repeat split; assumption.
Qed.

(** ** The recursive-field check with born fields *)
Section RecB.
Context (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (kc : list nested_binder) (Tc : context).
Let classify q t := mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q t.

Definition mvp_rec_field_oldb (q : nat) (t : term) : bool :=
  no_ind_occ C t || match classify q t with mk_fixed => false | _ => true end.

Fixpoint mvp_rec_fields_okb_b (q : nat) (F : context) : bool :=
  match F with
  | [] => true
  | d :: F =>
    (if mvp_rec_field_oldb q d.(decl_type) then true
     else mvp_born_ixb (mvp_born_at Σ target md T C cmd k kc Tc q d.(decl_type))) &&
    mvp_rec_fields_okb_b (S q) F
  end.

Lemma mvp_rec_fields_okb_b_of q F : mvp_rec_fields_okb C cmd q F -> mvp_rec_fields_okb_b q F.
Proof.
  induction F as [|d F IH] in q |- *; [done|]. cbn.
  move/andP => [h1 h2]. apply/andP; split; [|exact (IH _ h2)].
  rewrite /mvp_rec_field_oldb. by rewrite h1.
Qed.
End RecB.

Definition mvp_rec_ctors_okb_b (T : mvp_btab) (k : mvp_key) (kc : list nested_binder) (cmd : mutual_inductive_body) : bool :=
  mvp_ctors_allb cmd (fun Tc => mvp_rec_fields_okb_b T k.1.1 cmd k kc Tc 0 Tc).

(** ** The per-entry capture check *)
Definition mvp_container_capb_atl_bsh (T : mvp_btab) (ue : option LevelSet.t) (k : mvp_key)
  (cmd : mutual_inductive_body) (mt : mutual_inductive_body) (caps : list nested_binder) : bool :=
  if closedu_instance 0 k.1.2 then
  if mvp_args_capb_mt ue Σ target md mt caps k cmd then
  if mvp_rec_ctors_okb_b T k caps cmd then
  if mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0) then
  if mvp_lead_yb mvp_yx Σ k.1.1 cmd then
  if mvp_copy_indices_wb mvp_wx (mvp_copy_cv Σ) ue Σ k cmd then
    if mvp_beta_key_okb_y ue Σ target md mvp_yx (mvp_beta_alt_mt ue Σ target md mt caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd then true
    else if mvp_bx then
      mvp_beta_key_okb_wyl ue Σ target md mvp_yx (mvp_beta_alt_mt ue Σ target md mt caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd
    else false
  else false else false else false else false else false else false.

Definition mvp_container_capb_bsh (T : mvp_btab) (k : mvp_key) (cmd mt : mutual_inductive_body) (caps : list nested_binder) : bool :=
  if mvp_container_capb_atl_bsh T None k cmd mt caps then true
  else mvp_container_capb_atl_bsh T (Some (mvp_levels md cmd)) k cmd mt caps.

Lemma mvp_ctors_allb_impl cmd (p p' : context -> bool) :
  (forall c, p c -> p' c) -> mvp_ctors_allb cmd p -> mvp_ctors_allb cmd p'.
Proof.
  intros h a. apply (proj2 (mvp_ctors_allb_spec cmd _)). intros b c hb hc.
  apply h. exact (proj1 (mvp_ctors_allb_spec cmd _) a b c hb hc).
Qed.

Lemma mvp_container_capb_atl_bsh_of T ue k cmd mt caps :
  mvp_container_capb_atl_sh ue Σ k cmd target md mt caps -> mvp_container_capb_atl_bsh T ue k cmd mt caps.
Proof.
  rewrite /mvp_container_capb_atl_sh /mvp_container_capb_atl_bsh /mvp_rec_ctors_okb_b.
  destruct closedu_instance; [|done]. destruct mvp_args_capb_mt; [|done].
  destruct (mvp_ctors_allb cmd (mvp_rec_fields_okb k.1.1 cmd 0)) eqn:hr; [|done].
  rewrite (mvp_ctors_allb_impl cmd _ _ (fun Tc => mvp_rec_fields_okb_b_of T k.1.1 cmd k caps Tc 0 Tc) hr).
  exact id.
Qed.

Lemma mvp_container_capb_bsh_of T k cmd mt caps :
  mvp_container_capb_sh Σ k cmd target md mt caps -> mvp_container_capb_bsh T k cmd mt caps.
Proof.
  rewrite /mvp_container_capb_sh /mvp_container_capb_bsh.
  destruct (mvp_container_capb_atl_sh None _ _ _ _ _ _ _) eqn:h1.
  - by rewrite (mvp_container_capb_atl_bsh_of T _ _ _ _ _ h1).
  - intros h2. destruct mvp_container_capb_atl_bsh; [done|]. exact (mvp_container_capb_atl_bsh_of T _ _ _ _ _ h2).
Qed.

(** ** The copy conjuncts over the born table *)
Definition mvp_copy_capb_bsh (b : mvp_bshared) : bool :=
  forallb (fun e : mvp_key * list nested_binder => match mvp_container Σ e.1 with
    | Some cmd => mvp_container_capb_bsh b.(bsh_T) e.1 cmd b.(bsh_mt) e.2
    | None => true end) b.(bsh_T) &&
  mvp_copies_recb_sh target md #|b.(bsh_sh).(msh_origs)| b.(bsh_cps) &&
  mvp_caps_closedb_k Σ kn target md b.(bsh_sh).(msh_ik).

Definition mvp_copies_validb_bsh (b : mvp_bshared) : bool :=
  mvp_caps_okb_sh Σ kn target md b.(bsh_sh).(msh_ik) b.(bsh_sh).(msh_tbl) &&
  mvp_copies_validb_in kn target b.(bsh_mt) #|b.(bsh_sh).(msh_origs)| (mvp_npars md) b.(bsh_cps).

Definition mvp_born_okb_bsh (b : mvp_bshared) : bool :=
  if mvp_born_closedb Σ target md b.(bsh_T) then
  if mvp_copies_validb_bsh b then mvp_copy_capb_bsh b else false else false.

End BornChecks.
