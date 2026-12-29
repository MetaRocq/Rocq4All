(* Distributed under the terms of the MIT license. *)
(** A finite collection of open recursive blocks. Selection compares
    recursive paths and rigid parts of the annotated blocks. Substituting
    a method cannot change the obligations chosen for its family. *)
From Stdlib Require Import ssreflect ssrbool Bool Lia Permutation.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICRecursionSyntaxLemmas PCUICGuardSpecification PCUICGuardObligations PCUICInstDef PCUICSigmaCalculus
  PCUICSize PCUICInduction PCUICInstConv PCUICRecursionSyntax PCUICUnivSubst
  PCUICGuardCorrectSpec PCUICFixObligation PCUICContextInsertion PCUICLiftSubst
  PCUICBodyWeakeningEnv PCUICReflect PCUICAnnotationSkeleton PCUICNamelessDef.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape
  PCUICGuardCorrectProofs PCUICFixShapeSkeleton PCUICFixShapeInst PCUICFixShapeAlpha
  PCUICFixShapeUnivSubst PCUICStructuralGuardCorrect PCUICNestedStructural
  PCUICStructuralGuard PCUICListMethodCorrect TemplateStructuralGuard TemplateStructuralGuardTyping.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification.
From MetaRocq.PCUIC.ElimGuard Require Import PCUICFixElimGuardCorrect.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShapeNameless.
From MetaRocq.PCUIC Require Import PCUICEquality PCUICPositivityDefault PCUICCumulativitySpec.
From MetaRocq.PCUIC Require Import PCUICClosed PCUICContextSubst PCUICRenameConv
  PCUICFixObligationSubst PCUICWeakeningEnvTyp PCUICInstTyp PCUICUnivSubstitutionConv PCUICUnivSubstitutionTyp PCUICGlobalEnv.

From MetaRocq.SetModel Require Import Nonrecursive AmbientMethods.
Import AmbientMethods.
Set Default Goal Selector "!".

Module BlockIndex.

(** Record a bounded prefix of the paths to recursive references.
    Truncation can only cause a collision, never justify a call. *)
Fixpoint calls fuel k n t : list nat :=
  match fuel with
  | 0 => []
  | S m =>
    if noccur_plain_idx k n t then [] else
    match t with
    | tRel i => [0;i]
    | tLambda _ _ _ _ _ b => 1 :: calls m (S k) n b
    | tApp _ _ _ _ _ f x => 2 :: calls m k n f ++ 3 :: calls m k n x
    | tLetIn _ _ v _ b _ => 4 :: calls m k n v ++ 5 :: calls m (S k) n b
    | tCase _ _ a bs =>
        6 :: calls m k n a ++ List.concat
          (map (fun b => 7 :: calls m (#|b.(bcontext)| + k) n b.(bbody)) bs)
    | _ => [8]
    end
  end.

Lemma calls_inst fuel k n t σ :
  calls fuel k n (inst (up (k+n) σ) t) = calls fuel k n t.
Proof.
  induction fuel as [|m ih] in k,t |- *; [reflexivity|].
  cbn [calls]. rw Nonrecursive.free_inst.
  destruct (noccur_plain_idx k n t) eqn:free; [reflexivity|].
  destruct t; cbn [inst]; try reflexivity.
  - cbn in free. apply orb_false_iff in free as [_ bound]. unfold up. now rw bound.
  - now rw inst_up_up ih.
  - now rw inst_up_up !ih.
  - now rw !ih.
  - rw ih map_map. do 3 f_equal. apply List.map_ext. intro br.
    cbn [map_branch_shift map_branch bcontext bbody]. now rw inst_up_up Nat.add_assoc ih.
Qed.

Definition key fuel (mf : mfixpoint) :=
  map (fun d => (d.(rarg), calls fuel 0 #|mf| d.(dbody))) mf.
Definition index fuel mf := key fuel (nl_mfix (trim mf)).
Definition tag fuel p := key fuel (nl_mfix (source p)).

Lemma calls_su fuel k n t u :
  calls fuel k n (subst_instance u t) = calls fuel k n t.
Proof.
  induction fuel as [|m ih] in k,t |- *; [reflexivity|].
  cbn [calls]. rw Nonrecursive.free_su.
  destruct (noccur_plain_idx k n t); [reflexivity|].
  destruct t; cbn; try reflexivity.
  - now rw ih.
  - now rw !ih.
  - now rw !ih.
  - rw ih map_map. do 3 f_equal. apply List.map_ext. intro br.
    cbn [map_branch bcontext bbody]. now rw ih.
Qed.

Lemma index_inst fuel mf σ : index fuel (inst_mfix mf σ) = index fuel mf.
Proof.
  unfold index. rw !trim_names nl_block_inst.
  unfold trim, key, inst_mfix. rw !length_map !map_map.
  apply List.map_ext. intro d. unfold ClosedBlock.canonical_def, map_def, map_def_su.
  cbn [dbody rarg]. now rw (calls_inst fuel 0).
Qed.

Lemma index_su fuel mf u : index fuel (subst_instance_mfix mf u) = index fuel mf.
Proof.
  unfold index. rw trim_su nl_block_su.
  unfold key, subst_instance_mfix. rw length_map map_map.
  apply List.map_ext. intro d. apply f_equal with (f:=fun l => (rarg d,l)).
  apply calls_su.
Qed.

Lemma key_plug fuel p b :
  key fuel (nl_mfix (plug p b)) = tag fuel p.
Proof.
  unfold tag, plug, fill. rw nl_block_inst nl_block_su.
  unfold key, inst_mfix, nl_mfix, subst_instance_mfix. rw !length_map !map_map.
  apply List.map_ext_in. intros d hd.
  unfold map_def_anon, map_def, map_def_su. cbn [dtype rarg dbody].
  now rw (calls_inst fuel 0) calls_su.
Qed.

Lemma index_match fuel p mf : matches p mf -> index fuel mf = tag fuel p.
Proof. intros [b same]. unfold index. now rw same key_plug. Qed.

Definition entry := (family * context)%type.
(** Compare the rigid parts of open types and bodies. Substitution
    may replace a variable by any term, but preserves an existing
    product, application, abstraction, let, case or rigid head. *)
Inductive pattern :=
| Hole
| Head (symbol : term)
| Arrow (dom cod : pattern)
| Apply (fn arg : pattern)
| Lam (dom body : pattern)
| LetIn (value body : pattern)
| Cases (discr branches : pattern).

Fixpoint describe t :=
  match t with
  | tProd _ _ _ a b => Arrow (describe a) (describe b)
  | tApp _ _ _ _ _ f x => Apply (describe f) (describe x)
  | tLambda _ _ _ a _ b => Lam (describe a) (describe b)
  | tLetIn _ _ a _ b _ => LetIn (describe a) (describe b)
  | tCase _ _ c bs => Cases (describe c)
      (fold_right Apply (Head (tRel 0)) (map (fun b => describe b.(bbody)) bs))
  | tInd i _ _ => Head (tInd i [] [])
  | tConstruct i j _ _ => Head (tConstruct i j [] [])
  | tConst k _ => Head (tConst k [])
  | tSort _ => Head (tSort Sort.type0)
  | _ => Hole
  end.

Fixpoint compatible (x y : pattern) : bool :=
  match x,y with
  | Hole,_ | _,Hole => true
  | Head a, Head b => a == b
  | Cases a b, Cases c d
  | Lam a b, Lam c d | LetIn a b, LetIn c d
  | Arrow a b, Arrow c d | Apply a b, Apply c d =>
      compatible a c && compatible b d
  | _,_ => false
  end.

Lemma compatible_sym x y : compatible x y = compatible y x.
Proof.
  induction x in y |- *; destruct y; cbn [compatible]; try reflexivity;
    try now rw IHx1 IHx2.
  apply Bool.eq_true_iff_eq. split; intro h; apply eqb_eq in h; subst; apply eqb_refl.
Qed.

Definition refines a b :=
  compatible a b = true /\ forall x, compatible x b = true -> compatible x a = true.

Lemma refines_apply a b c d :
  refines a c -> refines b d -> refines (Apply a b) (Apply c d).
Proof.
  intros [ac ha] [bd hb]. split.
  - cbn [compatible]. now rw ac bd.
  - intros []; cbn [compatible]; auto.
Qed.

Lemma refines_instance t u σ :
  refines (describe t) (describe (inst σ (subst_instance u t))).
Proof.
  induction t in σ |- * using term_forall_list_ind;
    cbn [describe inst subst_instance subst_instance_constr].
  all: try solve [split; [reflexivity|intros []; reflexivity]].
  all: try solve [split; [cbn [compatible]; apply eqb_refl|auto]].
  all: try match goal with h : tCaseBrsProp _ _ |- _ =>
    match goal with |- refines (Cases _ ?old) (Cases _ ?new) =>
      have br : refines old new by
        (clear -h u σ; induction h as [|b bs [_ hb] h ih]; [split; [apply eqb_refl|auto]|];
         apply refines_apply; [apply hb|exact ih])
    end
  end.
  all: split;
    [cbn [compatible]; apply andb_true_iff; split;
      match goal with
      | ih : forall _, refines _ _ |- _ => exact (proj1 (ih _))
      | ih : refines _ _ |- _ => exact (proj1 ih)
      end
    |intros []; cbn [compatible]; try reflexivity; try exact (fun h => h);
     rw !andb_true_iff; intros [a b]; split;
      match goal with
      | ih : forall _, refines _ _ |- _ => eapply (proj2 (ih _)); eassumption
      | ih : refines _ _ |- _ => eapply (proj2 ih); eassumption
      end].
Qed.

Definition fixed_term t := closedn 0 t && closedu 0 t.
Definition overlap a b :=
  compatible (describe a) (describe b) &&
    (negb (fixed_term a && fixed_term b) || (a == b)).

Lemma fixed_instance b u σ :
  fixed_term b = true -> inst σ (subst_instance u b) = b.
Proof.
  intros [local univ]%andb_prop.
  now rw (closedu_subst_instance _ _ univ) (inst_closed0 _ _ local).
Qed.

Lemma overlap_sym a b : overlap a b = overlap b a.
Proof.
  unfold overlap. rw compatible_sym.
  have e : (a == b) = (b == a).
  { apply Bool.eq_true_iff_eq. split; intro h; apply eqb_eq in h; subst; apply eqb_refl. }
  now rw e (andb_comm (fixed_term a)).
Qed.

Lemma overlap_instance t u σ : overlap t (inst σ (subst_instance u t)) = true.
Proof.
  unfold overlap. rw (proj1 (refines_instance t u σ)). destruct (fixed_term t) eqn:cl; [|reflexivity].
  now rw (fixed_instance _ u σ cl) cl eqb_refl.
Qed.

Lemma overlap_back a b u σ :
  overlap a (inst σ (subst_instance u b)) = true -> overlap a b = true.
Proof.
  destruct (fixed_term b) eqn:cl; [now rw (fixed_instance _ u σ cl)|].
  unfold overlap. rw cl andb_false_r. intros [h _]%andb_prop.
  now rw (proj2 (refines_instance b u σ) _ h).
Qed.

Fixpoint overlaps (xs ys : list term) :=
  match xs,ys with
  | [],[] => true
  | a::xs,b::ys => overlap a b && overlaps xs ys
  | _,_ => false
  end.

Lemma overlaps_sym xs ys : overlaps xs ys = overlaps ys xs.
Proof.
  induction xs in ys |- *; destruct ys; try reflexivity.
  cbn [overlaps]. now rw overlap_sym IHxs.
Qed.

(** The whole fixpoint gives an exact comparison on closed blocks.
    For open blocks also compare each type and body, where recursive
    binders lift the ambient substitution. *)
Definition fields (mf : mfixpoint) :=
  tFix mf 0 :: List.concat (map (fun d => [d.(dtype); d.(dbody)]) mf).
Definition nameless_fields mf := fields (nl_mfix mf).
Definition candidates fuel blocks mf :=
  filter (fun e : entry => tag fuel e.1 == index fuel mf) blocks.
Definition entry_fields (e : entry) := nameless_fields (source e.1).
Definition by_fields mf (e : entry) := overlaps (entry_fields e) (nameless_fields (trim mf)).

Definition specializes (a b : term) := exists u σ, b = inst σ (subst_instance u a).

Lemma fields_match p mf : matches p mf ->
  Forall2 specializes (nameless_fields (source p)) (nameless_fields (trim mf)).
Proof.
  intros [b same]. unfold nameless_fields. rw same. unfold plug, fill.
  rw nl_block_inst nl_block_su.
  generalize (nl_mfix (source p)) as xs. intros xs.
  set (σ := fun i => nl (supply (method_mask p) b.2 i)).
  constructor.
  - exists b.1, σ. reflexivity.
  - unfold inst_mfix, subst_instance_mfix. rw !length_map !map_map.
    generalize #|xs| as n. intros n.
    induction xs as [|d rest ih]; [constructor|].
    cbn [map List.concat app]. constructor; [exists b.1, σ; reflexivity|].
    constructor; [exists b.1, (up n σ); reflexivity|exact ih].
Qed.

Lemma by_fields_match p hint mf : matches p mf -> by_fields mf (p,hint) = true.
Proof.
  intro h. unfold by_fields, entry_fields. cbn [fst].
  induction (fields_match _ _ h) as [|a b xs ys [u [σ ->]] rest ih]; [reflexivity|].
  cbn [overlaps]. now rw overlap_instance ih.
Qed.

Lemma by_fields_back p mf e : matches p mf ->
  by_fields mf e = true -> overlaps (entry_fields e) (nameless_fields (source p)) = true.
Proof.
  intro h. unfold by_fields. generalize (entry_fields e) as zs.
  induction (fields_match _ _ h) as [|a b xs ys [u [σ ->]] rest ih];
    intros [|z zs]; cbn [overlaps]; try exact (fun h => h).
  intros [ab more]%andb_prop. apply andb_true_iff. split; [eapply overlap_back|apply ih]; eassumption.
Qed.

(** Even for a hand-built registry, a unique match today must remain
    unique after any substitution. Check the selected source against
    the entire group before returning it. *)
Definition rivals (e other : entry) := overlaps (entry_fields other) (entry_fields e).
Definition separated (e other : entry) :=
  negb (rivals e other) || (entry_fields other == entry_fields e).

Definition singleton (xs : list entry) :=
  match xs with [x] => Some x | _ => None end.

Definition choose group mf :=
  match singleton (filter (by_fields mf) group) with
  | Some e => if forallb (separated e) group then Some e else None
  | None => None
  end.

Definition select fuel blocks mf := choose (candidates fuel blocks mf) mf.

Lemma select_in fuel blocks mf e : select fuel blocks mf = Some e -> In e blocks.
Proof.
  unfold select, choose, candidates.
  set (l := filter _ (filter _ blocks)). intros h.
  assert (sub : forall x, In x l -> In x blocks).
  { intros x hx. apply filter_In in hx as [hx _]. apply filter_In in hx as [hx _]. exact hx. }
  clearbody l. destruct l as [|x [|]]; cbn in h; try discriminate.
  destruct forallb; [|discriminate]. injection h as <-. apply sub. now left.
Qed.

Lemma select_match fuel blocks p hint mf mf' :
  select fuel blocks mf = Some (p,hint) -> matches p mf -> matches p mf' ->
  select fuel blocks mf' = Some (p,hint).
Proof.
  unfold select, candidates. intros sel a b.
  rw (index_match fuel p _ b) -(index_match fuel p _ a).
  fold (candidates fuel blocks mf) in *.
  set (group := candidates fuel blocks mf) in *.
  unfold choose in *.
  destruct (singleton (filter (by_fields mf) group)) as [e|] eqn:one; [|discriminate].
  destruct (forallb (separated e) group) eqn:ok; [|discriminate]. injection sel as ->.
  have test : forall x, In x group -> by_fields mf' x = by_fields mf x.
  { intros x hx. rw forallb_forall in ok. specialize (ok _ hx).
    unfold separated, rivals in ok. apply orb_prop in ok as [disjoint|same].
    - apply negb_true_iff in disjoint.
      change (overlaps (entry_fields x) (nameless_fields (source p)) = false) in disjoint. apply Bool.eq_true_iff_eq.
      split; intro h; exfalso; [apply (by_fields_back _ _ _ b) in h|apply (by_fields_back _ _ _ a) in h];
        congruence.
    - apply eqb_eq in same. unfold by_fields. rw same.
      exact (eq_trans (by_fields_match _ hint _ b) (eq_sym (by_fields_match _ hint _ a))). }
  have same : filter (by_fields mf') group = filter (by_fields mf) group.
  { apply List.filter_ext_in. exact test. }
  now rw same one ok.
Qed.

Local Lemma singleton_permutation (xs ys : list entry) :
  Permutation xs ys ->
  singleton xs = singleton ys.
Proof.
  intro h. destruct xs as [|x [|y xs]].
  - now apply Permutation_nil in h as ->.
  - now apply Permutation_length_1_inv in h as ->.
  - apply Permutation_length in h. destruct ys as [|? [|]]; cbn in h; try lia. reflexivity.
Qed.

Lemma select_permutation fuel blocks blocks' mf :
  Permutation blocks blocks' ->
  select fuel blocks mf = select fuel blocks' mf.
Proof.
  intro perm. unfold select, choose.
  have same : Permutation (candidates fuel blocks mf) (candidates fuel blocks' mf).
  { unfold candidates. now apply Permutation_filter. }
  rw (singleton_permutation _ _ (Permutation_filter (by_fields mf) same)).
  destruct (singleton _) as [e|]; [|reflexivity].
  have test : forallb (separated e) (candidates fuel blocks mf) =
              forallb (separated e) (candidates fuel blocks' mf).
  { apply Bool.eq_true_iff_eq. rw !forallb_forall. split; intros h x hx; apply h.
    - exact (Permutation_in _ (Permutation_sym same) hx).
    - exact (Permutation_in _ same hx). }
  now rw test.
Qed.

(** Prepare all sources before checking any definitions. Report a missing
    method or ambiguous key instead of silently dropping a source. *)
Fixpoint prepare_all (fuel : nat) (sources : list (mfixpoint * context)) : option (list entry) :=
  match sources with
  | [] => Some []
  | (mf,ctx) :: rest =>
    match prepare_many fuel #|ctx| mf, prepare_all fuel rest with
    | Some p, Some entries =>
        if existsb (fun e : entry =>
          (tag fuel e.1 == tag fuel p) &&
          rivals (p,ctx) e) entries
        then None else Some ((p,ctx) :: entries)
    | _,_ => None
    end
  end.

(** A successful registry contains exactly one candidate compatible
    with each of its sources, even before specializing the source. *)
Lemma isolated fuel sources entries p hint mf :
  prepare_all fuel sources = Some entries ->
  In (p,hint) entries -> matches p mf ->
  filter (rivals (p,hint)) (candidates fuel entries mf) = [(p,hint)].
Proof.
  intros ready member h. unfold candidates. rw (index_match fuel p _ h).
  have self : rivals (p,hint) (p,hint) = true :=
    by_fields_back _ _ _ h (by_fields_match _ hint _ h).
  induction sources as [|[blk Γ] rest ih] in entries,ready,member |- *.
  - injection ready as <-. contradiction.
  - cbn [prepare_all] in ready.
    destruct (prepare_many fuel #|Γ| blk) as [q|]; [|discriminate].
    destruct (prepare_all fuel rest) as [tail|] eqn:ok; [|discriminate].
    destruct (existsb _ tail) eqn:clear; [discriminate|]. injection ready as <-.
    have apart : forall e, In e tail ->
        (tag fuel e.1 == tag fuel q) && rivals (q,Γ) e = false.
    { intros e he. destruct ((tag fuel e.1 == tag fuel q) && rivals (q,Γ) e) eqn:bad;
        [|reflexivity].
      exfalso. apply Bool.not_true_iff_false in clear. apply clear.
      apply existsb_exists. now exists e. }
    destruct member as [[= -> ->]|member].
    + cbn [filter fst]. rw eqb_refl. cbn [filter]. rw self. f_equal.
      destruct (filter _ (filter _ tail)) as [|x xs] eqn:xs_eq; [reflexivity|].
      have hx : In x (x :: xs) by now left.
      rw -xs_eq in hx. apply filter_In in hx as [hx r]. apply filter_In in hx as [hx t].
      specialize (apart _ hx). now rw t r in apart.
    + cbn [filter fst]. destruct (tag fuel q == tag fuel p) eqn:eq.
      * apply eqb_eq in eq. specialize (apart _ member).
        cbn [fst] in apart. rw eq eqb_refl in apart. cbn in apart.
        have diff : rivals (p,hint) (q,Γ) = false.
        { unfold rivals. rw overlaps_sym. exact apart. }
        cbn [filter]. rw diff. now apply ih.
      * now apply ih.
Qed.

Theorem select_prepared fuel sources entries p hint mf :
  prepare_all fuel sources = Some entries ->
  In (p,hint) entries -> matches p mf ->
  select fuel entries mf = Some (p,hint).
Proof.
  intros prepared member h. have one := isolated _ _ _ _ _ _ prepared member h.
  unfold select, choose. set (group := candidates fuel entries mf) in *.
  have prune : forall xs, filter (by_fields mf) xs =
      filter (by_fields mf) (filter (rivals (p,hint)) xs).
  { induction xs as [|x xs ih]; [reflexivity|]. cbn [filter].
    destruct (rivals (p,hint) x) eqn:test.
    - cbn [filter]. now rw -ih.
    - destruct (by_fields mf x) eqn:hit; [|exact ih].
      have clash : rivals (p,hint) x = true := by_fields_back _ _ _ h hit. congruence. }
  have safe : forallb (separated (p,hint)) group = true.
  { rw forallb_forall. intros x hx. unfold separated.
    destruct (rivals (p,hint) x) eqn:test; [|reflexivity].
    have mem : In x (filter (rivals (p,hint)) group) by now apply filter_In.
    rw one in mem. destruct mem as [<-|[]]. now rw eqb_refl orb_true_r. }
  rw (prune group) one. cbn [filter]. rw (by_fields_match _ hint _ h).
  cbn [singleton]. now rw safe.
Qed.

(** Successful selection separates entire substitution families.
    Two distinct entries with a common instance would require the
    very same lookup to return two different results. *)
Theorem common_instance fuel sources entries p Γ q Δ mf :
  prepare_all fuel sources = Some entries ->
  In (p,Γ) entries -> In (q,Δ) entries ->
  matches p mf -> matches q mf -> (p,Γ) = (q,Δ).
Proof.
  intros ok a b x y.
  pose proof (select_prepared _ _ _ _ _ _ ok a x).
  pose proof (select_prepared _ _ _ _ _ _ ok b y). congruence.
Qed.

Theorem selects_source fuel sources entries mf Γ :
  prepare_all fuel sources = Some entries -> In (mf,Γ) sources ->
  exists p, select fuel entries mf = Some (p,Γ) /\ matches p mf.
Proof.
  intro prepared. intros member.
  have hit : exists p, In (p,Γ) entries /\ matches p mf.
  { induction sources as [|[blk ctx] rest ih] in entries,prepared,member |- *; [contradiction|].
    cbn [prepare_all] in prepared.
    destruct (prepare_many fuel #|ctx| blk) as [p|] eqn:ok; [|discriminate].
    destruct (prepare_all fuel rest) as [tail|] eqn:tailok; [|discriminate].
    destruct (existsb _ tail); [discriminate|]. injection prepared as <-.
    destruct member as [[= -> ->]|member].
    - exists p. split; [now left|exact (prepared_matches _ _ _ _ ok)].
    - destruct (ih tail eq_refl member) as [q [inside h]]. exists q. split; [now right|exact h]. }
  destruct hit as [p [inside h]]. exists p. split; [|exact h].
  exact (select_prepared _ _ _ _ _ _ prepared inside h).
Qed.

(** Both traversals consume one unit at each step. The syntax size is
    an upper bound even when local contexts and annotations are present. *)
Local Lemma first_site_ext {X} (f g : X -> option (list step)) xs :
  (forall x, In x xs -> f x = g x) -> first_site f xs = first_site g xs.
Proof.
  induction xs as [|x xs rec]; [reflexivity|]. intro h. cbn [first_site].
  now rw (h x (or_introl eq_refl)) (rec (fun y hy => h y (or_intror hy))).
Qed.

Local Lemma branch_bound bs b : In b bs ->
    size b.(bbody) < list_size (branch_size size) bs.
Proof.
  intros h. apply In_nth_error in h as [i e].
  have bound := nth_error_size (branch_size size) e.
  eapply Nat.le_lt_trans; [|exact bound]. unfold branch_size. lia.
Qed.

Lemma search_bound n t m : size t <= n -> size t <= m ->
  (forall k, locate n k t = locate m k t) /\
  (forall k r, calls n k r t = calls m k r t).
Proof.
  have pos : forall u, 0 < size u by (intro u; destruct u; apply Nat.lt_0_succ).
  induction n as [|n ih] in t,m |- *; destruct m as [|m]; try solve [have h := pos t; lia].
  intros hn hm. split.
  - intros k. destruct t; cbn [locate size] in *; try reflexivity.
    all: repeat match goal with
    | |- context [locate ?fuel ?j ?u] =>
      progress rw (proj1 (ih u m ltac:(lia) ltac:(lia)) j)
    end; try reflexivity.
    f_equal. apply first_site_ext. intros b hit.
    have h := branch_bound _ _ hit. apply (proj1 (ih b.(bbody) m ltac:(lia) ltac:(lia))).
  - intros k r. cbn [calls]. destruct (noccur_plain_idx k r t); [reflexivity|].
    destruct t; cbn [size] in *; try reflexivity.
    all: repeat match goal with
    | |- context [calls ?fuel ?j ?q ?u] =>
      progress rw (proj2 (ih u m ltac:(lia) ltac:(lia)) j q)
    end; try reflexivity.
    do 3 f_equal. apply List.map_ext_in. intros b hit.
    have h := branch_bound _ _ hit. f_equal.
    apply (proj2 (ih b.(bbody) m ltac:(lia) ltac:(lia))).
Qed.

Definition budget (sources : list (mfixpoint * context)) :=
  fold_right (fun input n => Nat.max (mfixpoint_size size input.1) n) 0 sources.

Lemma member_bound sources mf Γ d :
  In (mf,Γ) sources -> In d mf ->
  size d.(dtype) <= budget sources /\ size d.(dbody) <= budget sources.
Proof.
  intros src member. apply In_nth_error in member as [i hit].
  have h := nth_error_size (def_size size) hit. unfold def_size at 1 in h.
  induction sources as [|[a b] rest ih]; [contradiction|].
  change (size (dtype d) <= Nat.max (mfixpoint_size size a) (budget rest) /\
          size (dbody d) <= Nat.max (mfixpoint_size size a) (budget rest)).
  destruct src as [[= -> ->]|src].
  - unfold mfixpoint_size. lia.
  - specialize (ih src). lia.
Qed.

Definition build sources :=
  let fuel := budget sources in
  option_map (fun entries => (fuel,entries)) (prepare_all fuel sources).
End BlockIndex.

From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets AutomaticNested
  GuardInst PositivityInst NestedCertificate ReplayCases ReplayDepth CandidateTyping.
From MetaRocq.SafeChecker Require Import TemplateDirectCheckEliminations TemplateConversionFoundations
  TemplateGuardReadback TemplateRecursiveWellformed TemplateStaged TemplateRecovery
  TemplateCheckCompleteness TemplateDirectInductiveCorrectness.
From MetaRocq.Template Require Ast TemplateSyntaxSharing.
From MetaRocq.TemplatePCUIC Require TemplateSyntaxEquality.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SetModel Require Import ReplayWitness NestedReadback.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require Import TemplateDirectCheck TemplateRecursiveTyping
  TemplateConversion TemplateDirectConversionModel TemplateConversionEnvironmentModel
  TemplateConversionTwoContexts TemplateBidirectional.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateLeanGuard TemplateDirectListGuard.
From Equations Require Import Equations.
Import TemplateConversionContexts.

Module MultipleBlocks (Import Z : IZFU) (Import C : ChoiceOp Z).
Module P := MethodInstances Z C.
Module D := P.D.
Module F := P.F.
Import BlockIndex FixShape.

Section Registry.
Variable fuel : nat.
Variable blocks : list entry.
Local Abbreviation pick := (select fuel blocks).

(** Reserve the whole call path, including any type specializations.
    A failed reconstruction or ambiguous selection must never cause a
    switch to another obligation generator. *)
Definition reserved mf :=
  match candidates fuel blocks mf with [] => false | _ => true end.
Lemma reserved_inst mf σ : reserved (inst_mfix mf σ) = reserved mf.
Proof. unfold reserved, candidates. now rw index_inst. Qed.
Lemma reserved_su mf u : reserved (subst_instance_mfix mf u) = reserved mf.
Proof. unfold reserved, candidates. now rw index_su. Qed.
Lemma reserved_raise mf mf' (h : raised_mfix mf mf') : reserved mf' = reserved mf.
Proof. unfold reserved, candidates, index. now rw (trim_raise _ _ h). Qed.

Definition registered Σ mf :=
  exists p hint, pick mf = Some (p,hint) /\ P.source_ready p hint Σ = true /\ matches p mf.

Definition accepts (Σ : global_env_ext) mf :=
  if reserved mf then registered Σ mf else F.fallbackb Σ mf = true.

Definition obligations Σ mf :=
  if reserved mf then match pick mf with
  | Some (p,_) => P.obligations p Σ mf
  | None => [annotation_mismatch]
  end else F.fallback_obs Σ mf.

Definition checker : GuardChecker :=
  {| guard := fun k Σ _ mf =>
       match k with Fix => accepts Σ mf | CoFix => False end;
     guard_obligations := obligations;
     guard_depth := fun _ d => MetaRocq.PCUIC.PCUICGuardDepth.def_depth d |}.
Local Existing Instance checker.

Lemma keep p hint mf mf' :
  pick mf = Some (p,hint) -> matches p mf -> matches p mf' ->
  pick mf' = Some (p,hint).
Proof. apply select_match. Qed.

Lemma move Σ Σ' mf mf' :
  registered Σ mf ->
  (forall p hint, P.source_ready p hint Σ = true -> P.source_ready p hint Σ' = true) ->
  (forall p, matches p mf -> matches p mf') ->
  registered Σ' mf'.
Proof.
  intros [p [hint [sel [ok m]]]] ready matching.
  exists p,hint. have changed := matching p m.
  exact (conj (keep p hint _ _ sel m changed) (conj (ready p hint ok) changed)).
Qed.

Lemma lookup (Σ Σ' : global_env_ext) mf : inductive_lookup_agree Σ.1 Σ'.1 ->
  accepts Σ mf -> accepts Σ' mf /\ obligations Σ' mf = obligations Σ mf.
Proof.
  intro agree. unfold accepts, obligations. destruct (reserved mf).
  2: exact (F.fallback_lookup Σ Σ' mf agree).
  intros [p [hint [sel [ok m]]]].
  destruct (P.lookup p hint Σ Σ' mf agree ok) as [yes same].
  split; [now exists p,hint|]. now rw sel.
Qed.

Lemma pending Σ kn md mf (Σ' : global_env_ext) :
  answers_alike (arities_env Σ kn md).1 Σ'.1 lookup_ind ->
  (forall c, (c == kn) = false -> lookup_env Σ'.1 c = lookup_env Σ.1 c) ->
  accepts (arities_env Σ kn md) mf ->
  accepts Σ' mf /\ obligations Σ' mf = obligations (arities_env Σ kn md) mf.
Proof.
  intros alike agree. unfold accepts, obligations. destruct (reserved mf).
  2: exact (F.fallback_pending _ _ _ _ _ alike agree).
  intros [p [hint [sel [ok m]]]].
  destruct (P.pending p hint Σ kn md mf Σ' agree ok) as [yes same].
  split; [now exists p,hint|]. now rw sel.
Qed.

Lemma instantiation {cf : checker_flags} {pc : PositivityCriterion} (Σ : global_env_ext)
    (well : wf Σ) Γ mf σ :
  accepts Σ mf ->
  All (on_obligation (typing Σ) Γ) (obligations Σ mf) ->
  obligations Σ (inst_mfix mf σ) = map (inst_ob σ) (obligations Σ mf).
Proof.
  unfold accepts, obligations. rw reserved_inst. destruct (reserved mf).
  2: { intro ok. exact (proj2 (F.fallback_inst Σ well mf σ ok) Γ). }
  intros [p [hint [sel [ok m]]]].
  rw (keep _ _ _ _ sel m (matches_inst p mf σ m)) sel.
  exact (P.instantiation p hint Σ Γ mf σ ok).
Qed.

(** Every registered source is settled, so that the depth of a member
    does not change under substitution. *)
Definition steady_blocks := forallb (fun e : entry => P.steady e.1) blocks.

Theorem correct (cf : checker_flags) (steady_registry : steady_blocks = true) :
  @GuardCheckerCorrect cf checker.
Proof.
  constructor.
  - constructor.
    + intros Σ Γ mf mf' h ok.
      change (accepts Σ mf) in ok. change (accepts Σ mf').
      unfold accepts in *. rw (reserved_raise _ _ h). destruct (reserved mf).
      2: exact (proj1 (F.fallback_raise Σ mf mf' h ok)).
      refine (move _ _ _ _ ok (fun _ _ x => x) _).
      intros p [b same]. exists b. now rw (trim_raise _ _ h).
    + intros Σ Γ mf mf' i same ok. have e := nl_upto_names_gen _ _ _ same.
      change (tFix (nl_mfix mf) i = tFix (nl_mfix mf') i) in e. injection e as e.
      have r : reserved mf' = reserved mf.
      { unfold reserved, candidates, index. now rw !trim_names e. }
      change (accepts Σ mf) in ok. change (accepts Σ mf').
      unfold accepts in *. rw r. destruct (reserved mf).
      2: exact (@guard_eq_term cf F.fallback (F.fallback_correct cf) Fix Σ Γ mf mf' i same ok).
      refine (move _ _ _ _ ok (fun _ _ x => x) _).
      intros p [b eq]. exists b. rw trim_names -e -trim_names. exact eq.
    + intros Σ Σ' Γ mf [_ keep' _ _] ok.
      exact (proj1 (lookup Σ Σ' mf (fun k md => keep' k _) ok)).
    + intros Σ kn md Γ mf _ ok.
      exact (proj1 (pending Σ kn md mf Σ (answers_alike_arities _ _ _) (fun _ _ => eq_refl) ok)).
    + intros flags Σ Γ Γ' mf _ ok. exact ok.
    + intros flags Σ Γ mf u decl _ ok.
      change (accepts Σ mf) in ok. change (accepts (Σ.1,decl) (subst_instance_mfix mf u)).
      unfold accepts in *. rw reserved_su. destruct (reserved mf).
      2: exact (proj1 (F.fallback_su (gc:=checker) Σ mf u decl ok)).
      apply (move _ _ _ _ ok); [|exact (fun p => matches_su p mf u)].
      intros p hint ready. exact (proj1 (P.lookup p hint Σ (Σ.1,decl) mf (fun _ _ h => h) ready)).
    + intros flags pc Σ well Γ Δ mf σ _ ok.
      change (accepts Σ mf) in ok. change (accepts Σ (inst_mfix mf σ)).
      unfold accepts in *. rw reserved_inst. destruct (reserved mf).
      2: exact (proj1 (F.fallback_inst Σ well mf σ ok)).
      exact (move _ _ _ _ ok (fun _ _ x => x) (fun p => matches_inst p mf σ)).
    + intros flags pc Q Σ well Γ Δ mf f _ ok. rw rename_mfix_inst.
      change (accepts Σ mf) in ok. change (accepts Σ (inst_mfix mf (ren f))).
      unfold accepts in *. rw reserved_inst. destruct (reserved mf).
      2: exact (proj1 (F.fallback_inst Σ well mf (ren f) ok)).
      exact (move _ _ _ _ ok (fun _ _ x => x) (fun p => matches_inst p mf (ren f))).
  - constructor; intros; contradiction.
  - constructor.
    + intros Σ Σ' Γ mf [agree _] ok _. exact (proj2 (lookup Σ Σ' mf agree ok)).
    + intros Σ kn md Γ mf _ ok. exact (proj2 (pending Σ kn md mf Σ (answers_alike_arities _ _ _) (fun _ _ => eq_refl) ok)).
    + intros Σ kn md md' Γ mf ok.
      refine (proj2 (pending Σ kn md mf (arities_env Σ kn md') (answers_alike_arities_swap _ _ _ _) _ ok)).
      intros c other. change ((if c == kn then Some (InductiveDecl (arities_decl md'))
                               else lookup_env Σ.1 c) = lookup_env Σ.1 c). now rw other.
    + intros Σ Γ mf u decl ok.
      change (All (on_obligation (@typing cf checker Σ) Γ) (obligations Σ mf) -> obligations (Σ.1,decl) (subst_instance_mfix mf u) =
         map (si_ob u) (obligations Σ mf)).
      change (accepts Σ mf) in ok. unfold accepts in ok. unfold obligations.
      rw reserved_su. destruct (reserved mf).
      2: exact (proj2 (F.fallback_su (gc:=checker) Σ mf u decl ok) cf Γ).
      destruct ok as [p [hint [sel [ok m]]]]. rw (keep _ _ _ _ sel m (matches_su p mf u m)) sel.
      exact (P.universe_change p hint Σ Γ mf u decl ok).
    + intros pc Σ well Γ mf σ ok ty. exact (instantiation Σ well Γ mf σ ok ty).
    + intros pc Σ well Γ mf f ok ty. rw rename_mfix_inst. exact (instantiation Σ well Γ mf _ ok ty).
    + intros Σ Γ mf mf' ok raised.
      change (obligations Σ mf' = obligations Σ mf).
      change (accepts Σ mf) in ok. unfold accepts in ok. unfold obligations.
      rw (reserved_raise _ _ raised). destruct (reserved mf).
      2: exact (proj2 (F.fallback_raise Σ mf mf' raised ok)).
      destruct ok as [p [hint [sel [ok m]]]].
      have m' : matches p mf' by unfold matches; now rw (trim_raise _ _ raised).
      rw (keep _ _ _ _ sel m m') sel. unfold P.obligations.
      now rw (trim_raise _ _ raised).
    + intros; reflexivity.
    + intros; reflexivity.
    + intros Σ Γ mf u decl ok. exact (MetaRocq.PCUIC.PCUICGuardDepth.def_depth_si mf u).
    + intros pc Σ well Γ mf σ ok ty. cbn.
      change (accepts Σ mf) in ok. unfold accepts in ok.
      change (All (on_obligation (@typing cf checker Σ) Γ) (obligations Σ mf)) in ty.
      unfold obligations in ty. destruct (reserved mf).
      2: exact (F.fallback_depth_inst (gc:=checker) Σ mf σ ok Γ ty).
      destruct ok as [p [hint [sel [_ m]]]].
      have st : P.steady p = true.
      { unfold steady_blocks in steady_registry. rw forallb_forall in steady_registry.
        exact (steady_registry _ (select_in _ _ _ _ sel)). }
      rw (P.depth_matches p _ st (matches_inst _ _ σ m)).
      now rw (P.depth_matches p _ st m).
    + intros Σ Γ mf f ok. exact (MetaRocq.PCUIC.PCUICGuardDepth.def_depth_rename mf f).
    + intros Σ Γ mf mf' ok raised. exact (MetaRocq.PCUIC.PCUICGuardDepth.def_depth_raise mf mf' raised).
    + intros pc Σ well Γ mf ok _. exact (MetaRocq.PCUIC.PCUICGuardDepth.def_depth_shape mf).
Qed.

Lemma body_stable (cf : checker_flags) : @GuardBodyStable cf checker.
Proof.
  intros b Σ Σ' Γ mf agree _ accepted. destruct b; [|exact accepted].
  exact (proj1 (lookup Σ Σ' mf (ba_inductive _ _ agree) accepted)).
Qed.

Import D D.L P.A.B.U.

(** The semantic argument for a selected family uses typing in the
    combined guard throughout, including nested fixpoints in a method. *)
Lemma solution {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) g
    (env : guard_environment (cf:=cf) Σ g) Γ mf (hp : @fix_prems cf checker Σ g Γ mf) :
  Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
    exS (list ZFSet) (uniqueS (fix_sol #|mf| (fix_tys g v γ mf) (fix_bods g v γ mf)))).
Proof.
  have ok : accepts Σ mf := hp.2.1.
  unfold accepts in ok. destruct (reserved mf) eqn:route.
  2: {
    unfold F.fallbackb in ok. destruct (skeleton_accepted Σ.1 mf) eqn:old.
    - have premises : D.structural_prems (gc:=checker) Σ g Γ mf.
      { destruct hp as (ctx & gd & ty & bd & wff & obs & dobs).
        refine (ctx, (gd, (ty, (bd, (wff, (_, dobs)))))).
        cbn [guard_obligations checker] in obs.
        unfold obligations, F.fallback_obs in obs. now rw route old in obs. }
      apply (D.structural_solution_of_environment (gc:=checker) Σ g env Γ mf (fun d => le_n _) premises).
      intros obs bf. destruct (D.fix_prems_obligations_real _ _ _ _ premises) as [obs' ho].
      exact (D.kernel_fix_checks_ok Σ.1 mf obs' _ _ _ ho (D.bf_map _ _ _ bf)
        (D.bf_lookup _ _ _ bf) (D.bf_kn_eq _ _ _ bf)).
    - refine (F.closed_solution Σ g env Γ mf hp ok (fun d => le_n _) _).
      change (@guard_obligations F.closed_replay Σ mf = obligations Σ mf).
      unfold obligations, F.fallback_obs. now rw route old.
  }
  destruct (pick mf) as [[p hint]|] eqn:sel.
  - have same : @guard_obligations checker Σ mf = P.obligations p Σ mf.
    { change (obligations Σ mf = P.obligations p Σ mf). unfold obligations. now rw route sel. }
    refine (P.solution p hint Σ g env Γ mf hp (fun d => le_n _) same _ _ (P.exact_form p Σ g Γ mf hp same)).
    destruct ok as [q [ctx [hit [ready _]]]]. rw sel in hit. now inversion hit; subst.
  - exfalso. destruct ok as [p [hint [hit _]]]. congruence.
Qed.

Definition nested_guard_solves {cf : checker_flags} {pc : PositivityCriterion} (spines : bool) :
  @D.GuardSolves cf checker pc spines.
Proof.
  constructor.
  - intros Σ g _ env _ Γ mf hp. exact (solution Σ g env Γ mf hp).
  - intros Σ g _ Γ mf [_ [impossible _]]. exact impossible.
Defined.

Definition semantic_sound {cf : checker_flags} {pc : PositivityCriterion} :
  D.semantic_guard_sound cf checker pc :=
  nested_guard_solves true.

Definition env_model_production {cf : checker_flags} :=
  @D.whole_env_model cf checker (nested_guard_solves (pc:=D.postel_positivity_criterion) false).
Definition typing_model_production {cf : checker_flags} :=
  @D.whole_typing_model cf checker (nested_guard_solves (pc:=D.postel_positivity_criterion) false).
Definition consistency_production {cf : checker_flags} :=
  @D.whole_consistency cf checker (nested_guard_solves (pc:=D.postel_positivity_criterion) false).
Definition empty_inductive_production {cf : checker_flags} :=
  @D.whole_empty_inductive cf checker (nested_guard_solves (pc:=D.postel_positivity_criterion) false).

Theorem solutions {cf : checker_flags} :
  guard_solutions_at (base:=structural_guard_checker) checker.
Proof.
  intros Σ φ hm hpb hbm hu nd Γ mf hp.
  have wf0 := wf_univs (cf:=cf) (gc:=structural_guard_checker)
    (pc:=@pcuic_positivity_criterion cf structural_guard_checker) _ Retroknowledge.empty hu.
  pose proof (@gm_guard_environment cf structural_guard_checker
    (@pcuic_positivity_criterion cf structural_guard_checker) _ (fun _ _ _ => True)
    (fun _ _ _ _ => I) Σ _ φ _ (env_gm _ hm) wf0 eq_refl) as env.
  exact (solution (Σ,φ) _ env Γ mf hp).
Qed.

Definition model {cf : checker_flags} :=
  @direct_model_for cf checker (fun _ _ _ h => h) (fun _ d => le_n _) solutions.
Definition consistency {cf : checker_flags} :=
  @direct_consistency_for cf checker (fun _ _ _ h => h) (fun _ d => le_n _) solutions.
Definition empty_inductive {cf : checker_flags} :=
  @direct_empty_for cf checker (fun _ _ _ h => h) (fun _ d => le_n _) solutions.

Section Certificates.
Context {cf : checker_flags}.
Hypothesis steady_registry : steady_blocks = true.
Local Instance laws : GuardCheckerCorrect := correct cf steady_registry.

Definition verified Σ mf :=
  if reserved mf then match pick mf with
  | Some (p,hint) =>
      P.source_ready p hint Σ &&
      (tFix (trim mf) 0 == tFix (plug p (decode p (trim mf))) 0)
  | None => false
  end else F.fallbackb Σ mf.

Lemma verified_sound Σ mf : verified Σ mf = true -> accepts Σ mf.
Proof.
  unfold verified, accepts. destruct (reserved mf); [|trivial]. destruct (pick mf) as [[p hint]|] eqn:sel; [|discriminate].
  intros [ready eq]%andb_true_iff. exists p,hint. split; [exact sel|].
  split; [exact ready|]. exists (decode p (trim mf)). apply eqb_eq in eq.
  apply f_equal. now injection eq.
Qed.

(** The typed domain obligations of verified blocks are a premise of the
    typing statements below: the certificate does not replay them. *)
Hypothesis domains : forall (Σ : global_env_ext) Γ mf, wf_local Σ Γ -> verified Σ mf = true ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mf) Γ) mf ->
  All (on_obligation (typing Σ) Γ) (guard_obligations Σ mf) ->
  All (fun ob => Σ ⨾ Γ ,,, fix_context mf ,,, ob_ctx ob ⊢ ob_term ob : ob_type ob)
    (domain_obligations Σ mf).

Definition check (Σ : global_env_ext) Γ mf :=
  wf_fixpoint Σ mf && verified Σ mf &&
  match ReplayCases.remaining Σ Γ mf (obligations Σ mf) with [] => true | _ => false end.

Lemma members Σ Γ mf :
  wf_local Σ Γ ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mf ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mf) Γ) mf ->
  check Σ Γ mf = true ->
  forall i d, nth_error mf i = Some d -> Σ ⨾ Γ ⊢ tFix mf i : d.(dtype).
Proof.
  unfold check. intros local sigs defs [[shape ok]%andb_true_iff rest]%andb_true_iff i d sel.
  refine (type_Fix Σ Γ mf i d local _ sel (All_def_type_c_of sigs)
    (All_def_body_c_of defs) shape _ _).
  - exact (verified_sound Σ mf ok).
  - refine (ReplayCases.complete Σ Γ mf (obligations Σ mf) local defs _).
    destruct (ReplayCases.remaining _ _ _ _); [constructor|discriminate].
  - refine (domains Σ Γ mf local ok defs _).
    refine (ReplayCases.complete Σ Γ mf (obligations Σ mf) local defs _).
    destruct (ReplayCases.remaining _ _ _ _); [constructor|discriminate].
Qed.

Theorem witness Σ ds Γ mf :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mf ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mf) Γ) mf ->
  check Σ Γ mf = true ->
  direct_recursive_witness_at (Σ:=Σ) (NestedCertificate.run Σ ds) Γ false
    (map template_erased_definition mf).
Proof.
  intros sigs defs done initial erased local _ _ _.
  constructor. exists mf. split; [symmetry; exact erased|exact (members Σ Γ mf local sigs defs done)].
Qed.

Context {pc : PositivityCriterion} {pst : PositivityStable}.
Theorem witness_inst (Σ : global_env_ext) {wfΣ : wf Σ} ds Γ Δ σ mf :
  wf_local Σ Γ -> Σ ⨾ Δ ⊢s σ : Γ ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mf ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mf) Γ) mf ->
  check Σ Γ mf = true ->
  direct_recursive_witness_at (Σ:=Σ) (NestedCertificate.run Σ ds) Δ false
    (map template_erased_definition (inst_mfix mf σ)).
Proof.
  intros local sub sigs defs done initial erased dst _ _ _.
  constructor. exists (inst_mfix mf σ). split; [symmetry; exact erased|].
  intros i d selected. unfold inst_mfix in selected. rw nth_error_map in selected.
  destruct (nth_error mf i) as [decl|] eqn:sel; [|discriminate].
  inversion selected; subst d.
  exact (type_inst dst sub (members Σ Γ mf local sigs defs done i decl sel)).
Qed.

(** The local constraint entailment comes from the kernel's consistent
    instance premise. Transport one representative for the whole block. *)
Theorem witness_universes (Σ : global_env_ext) {wfΣ : wf_ext_wk Σ} ds Γ mf u univs :
  consistent_instance_ext (Σ.1,univs) Σ.2 u ->
  wf_local Σ Γ ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mf ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mf) Γ) mf ->
  check Σ Γ mf = true ->
  direct_recursive_witness_at (Σ:=(Σ.1,univs)) (NestedCertificate.run (Σ.1,univs) ds)
    (subst_instance u Γ) false (map template_erased_definition (subst_instance_mfix mf u)).
Proof.
  intros consistent local sigs defs done initial erased _ _ _ _.
  constructor. exists (subst_instance_mfix mf u). split; [symmetry; exact erased|].
  intros i d selected. unfold subst_instance_mfix in selected. rw nth_error_map in selected.
  destruct (nth_error mf i) as [decl|] eqn:sel; [|discriminate].
  inversion selected; subst d.
  exact (typing_subst_instance (wfΣ:=wfΣ) consistent
    (members Σ Γ mf local sigs defs done i decl sel)).
Qed.

(** Use the shape check on the actual source and recover one common
    representative before selecting any member. The family check is on
    that representative, so other annotations of the input may differ. *)
Theorem from_annotation (Σ : global_env_ext) ds Γ src out (well : wf Σ) inj norm cmp
    (tr : staged_declarations_translation Σ.1.(declarations) ds)
    (trace : checked_reannotation (fun Σ _ _ Γ _ out =>
        verified Σ out = true /\
        ReplayCases.remaining Σ Γ out (obligations Σ out) = [])
      Σ ds false Γ src out well inj norm cmp)
    (same : template_guard_view Σ ds src = map template_erased_definition out) :
    direct_recursive_witness_at (Σ:=Σ) (NestedCertificate.run Σ ds) Γ false
      (template_guard_view Σ ds src).
Proof.
  intros initial erased local types bodies accepted.
  destruct trace as [[[[ready empty] derivation] sigs] defs].
  apply andb_true_iff in accepted as [_ formed]. rw same in formed.
  pose proof (direct_wf_fixpoint_sound well inj norm tr sigs defs formed) as shape.
  constructor. exists out. split; [now rw erased|].
  apply (members Σ Γ out local sigs defs).
  unfold check. change (wf_fixpoint Σ out = true) in shape.
  now rw shape ready empty.
Qed.

(** Check a list of typed representatives in the current context.
    Compare the entire erased block, including all member bodies. *)
Definition certifies Σ Γ choices raw :=
  existsb (fun out =>
    TemplateSyntaxEquality.eqb_template_term (Ast.tFix (map template_erased_definition out) 0)
      (Ast.tFix raw 0) && check Σ Γ out) choices.

Definition typed_choice (Σ : global_env_ext) Γ out :=
  All (on_def_type (lift_typing1 (typing Σ)) Γ) out ×
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context out) Γ) out.

Definition certified_run Σ ds Γ choices co ctx raw :=
  NestedCertificate.run Σ ds co ctx raw && negb co && certifies Σ Γ choices raw.

Theorem certified_witness Σ ds Γ choices raw :
  All (typed_choice Σ Γ) choices -> certifies Σ Γ choices raw = true ->
  direct_recursive_witness_at (Σ:=Σ) (NestedCertificate.run Σ ds) Γ false raw.
Proof.
  intros typed ok initial erased local _ _ _.
  apply existsb_exists in ok as [out [present ok]].
  apply andb_prop in ok as [same valid].
  destruct (TemplateSyntaxEquality.eqb_template_term_spec
    (Ast.tFix (map template_erased_definition out) 0) (Ast.tFix raw 0)) as [eq|]; [|discriminate].
  injection eq as eq. destruct (All_In _ _ _ present typed) as [[sigs defs]].
  constructor. exists out. split; [now rw erased|exact (members Σ Γ out local sigs defs valid)].
Qed.

Theorem certified_blocks Σ ds Γ choices :
  All (typed_choice Σ Γ) choices ->
  forall co raw, direct_recursive_witness_at (Σ:=Σ)
    (certified_run Σ ds Γ choices) Γ co raw.
Proof.
  intros typed co raw initial erased local sigs defs.
  unfold certified_run. intros [[run fixonly]%andb_prop ok]%andb_prop.
  destruct co; [discriminate|].
  exact (certified_witness Σ ds Γ choices raw typed ok initial erased local sigs defs run).
Qed.

(** The executable version accepts untrusted annotations. Check erasure
    first so unrelated candidates never trigger a typing or guard check. *)
Definition validates Σ Γ choices raw :=
  existsb (fun out =>
    if TemplateSyntaxEquality.eqb_template_term (Ast.tFix (map template_erased_definition out) 0)
         (Ast.tFix raw 0)
    then CandidateTyping.certificate Σ (fun _ => verified Σ) (size (tFix out 0)) Γ out
    else false) choices.

Definition validated_run Σ ds Γ choices co ctx raw :=
  NestedCertificate.run Σ ds co ctx raw && negb co && validates Σ Γ choices raw.

Theorem validated_witness Σ ds Γ choices raw :
  validates Σ Γ choices raw = true ->
  direct_recursive_witness_at (Σ:=Σ) (NestedCertificate.run Σ ds) Γ false raw.
Proof.
  intros ok initial erased local _ _ _.
  apply existsb_exists in ok as [out [_ ok]].
  destruct (TemplateSyntaxEquality.eqb_template_term_spec
    (Ast.tFix (map template_erased_definition out) 0) (Ast.tFix raw 0)) as [eq|]; [|discriminate].
  injection eq as eq. constructor. exists out.
  split; [now rw erased|].
  exact (CandidateTyping.certificate_sound Σ (fun _ => verified Σ)
    (fun _ => verified_sound Σ) (domains Σ) _ Γ out local ok).
Qed.

Theorem validated_blocks Σ ds Γ choices co raw :
  direct_recursive_witness_at (Σ:=Σ) (validated_run Σ ds Γ choices) Γ co raw.
Proof.
  intros initial erased local sigs defs [[run fixonly]%andb_prop ok]%andb_prop.
  destruct co; [discriminate|].
  exact (validated_witness Σ ds Γ choices raw ok initial erased local sigs defs run).
Qed.

(** Reconstruct annotations from the erased block and the current
    PCUIC prefix. Validation remains part of acceptance. *)
Definition automatic_run (Σ : global_env_ext) ds Γ :=
  NestedReadback.run Σ (fun _ => verified Σ) ds Γ.

Theorem automatic_blocks Σ ds Γ co raw :
  direct_recursive_witness_at (Σ:=Σ) (automatic_run Σ ds Γ) Γ co raw.
Proof.
  exact (NestedReadback.blocks Σ (fun _ => verified Σ)
    (fun _ => verified_sound Σ) (domains Σ) ds Γ co raw).
Qed.

(** Characterize coverage of the unmodified executable. The
    representative may differ in its annotations. Outstanding obligations
    require proofs when the executable discharger is incomplete. *)
Definition covers (Σ : global_env_ext) Γ raw :=
  exists out, map template_erased_definition out = raw /\
    ∥ typed_choice Σ Γ out ∥ /\ wf_fixpoint Σ out /\ fix_guard Σ Γ out /\
    ∥ All (on_obligation (typing Σ) Γ)
        (ReplayCases.remaining Σ Γ out (guard_obligations Σ out)) ∥ /\
    ∥ All (fun ob => Σ ⨾ Γ ,,, fix_context out ,,, ob_ctx ob ⊢ ob_term ob : ob_type ob)
        (domain_obligations Σ out) ∥.

Lemma covers_of_typing (Σ : global_env_ext) Γ out i A :
  Σ ⨾ Γ ⊢ tFix out i : A -> covers Σ Γ (map template_erased_definition out).
Proof.
  intro h. depind h; [|eauto..].
  eexists. split; [reflexivity|]. split.
  - constructor. split; [now apply All_def_type_of_c|now apply All_def_body_of_c].
  - split; [assumption|]. split; [assumption|].
    split; constructor; [now apply ReplayCases.remaining_of_all|assumption].
Qed.

Lemma representative_iff (Σ : global_env_ext) Γ initial :
  wf_local Σ Γ -> initial <> [] ->
  (direct_recursive_representative (Σ := Σ) Γ false initial <->
   covers Σ Γ (map template_erased_definition initial)).
Proof.
  intros local ne. split.
  - intros [[out [same ready]]]. rw -same. destruct out as [|d rest].
    + destruct initial; [contradiction|discriminate].
    + exact (covers_of_typing Σ Γ _ 0 _ (ready 0 d eq_refl)).
  - intros [out [same [[[sigs defs]] [shape [gd [[pending] [doms]]]]]]].
    constructor. exists out. split; [exact same|]. intros i d sel.
    exact (type_Fix Σ Γ out i d local gd sel (All_def_type_c_of sigs)
      (All_def_body_c_of defs) shape (ReplayCases.complete Σ Γ out _ local defs pending) doms).
Qed.

Local Existing Instance lean_template_guard.

Definition coverage : Prop :=
  forall (Σ : global_env_ext) ds, wf Σ ->
    staged_declarations_translation Σ.1.(declarations) ds ->
    forall Γ initial, wf_local Σ Γ -> initial <> [] ->
      typed_choice Σ Γ initial ->
      NestedCertificate.run Σ ds false (trans_local Γ) (map template_erased_definition initial) = true ->
      covers Σ Γ (map template_erased_definition initial).

Theorem kernel_blocks_iff : direct_kernel_blocks <-> coverage.
Proof.
  split.
  - intros all Σ ds well tr Γ initial local ne [sigs defs] ok.
    apply (proj1 (representative_iff Σ Γ initial local ne)).
    exact (all Σ ds well tr Γ false _ initial eq_refl local sigs defs ok).
  - intros recover Σ ds well tr Γ co raw initial <- local sigs defs ok.
    destruct co; [discriminate|].
    destruct initial as [|d rest].
    + constructor. exists []. split; [reflexivity|intros [] ?; discriminate].
    + apply (proj2 (representative_iff Σ Γ (d :: rest) local ltac:(discriminate))).
      exact (recover Σ ds well tr Γ (d :: rest) local ltac:(discriminate) (sigs,defs) ok).
Qed.

Theorem coverage_from_checks
    (recover : forall (Σ : global_env_ext) ds, wf Σ ->
      staged_declarations_translation Σ.1.(declarations) ds ->
      forall Γ initial, wf_local Σ Γ -> initial <> [] ->
        typed_choice Σ Γ initial ->
        NestedCertificate.run Σ ds false (trans_local Γ) (map template_erased_definition initial) = true ->
        exists choices, ∥ All (typed_choice Σ Γ) choices ∥ /\
          certifies Σ Γ choices (map template_erased_definition initial) = true) :
  coverage.
Proof.
  intros Σ ds well tr Γ initial local ne [sigs defs] ok.
  destruct (recover Σ ds well tr Γ initial local ne (sigs,defs) ok) as [choices [[typed] valid]].
  apply (proj1 (representative_iff Σ Γ initial local ne)).
  exact (certified_witness Σ ds Γ choices _ typed valid initial eq_refl local sigs defs ok).
Qed.

Section Inference.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Context {Σ : global_env_ext} (well : wf Σ)
    (inj : DeepTypeCtorInjStatement Σ) (norm : TypingCertificates.DeepNormalizationIn Σ)
    (cmp : DeclarativeComparisonInjectivity Σ) {declarations}
    `{signature_backend : direct_signature_backend declarations}
    `{backend : template_split_backend declarations (template_universes Σ)}
    (translated : direct_environment_contract Σ declarations signature_backend)
    (conversion : direct_conversion_contract Σ declarations backend).

Theorem inference ds Γ choices inputs n
    (typed : All (typed_choice Σ Γ) choices)
    (local : wf_local Σ Γ)
    (types : All (fun i => direct_inference_correct (Σ := Σ) Γ
      i.1.(TemplateBasicAst.dtype) (i.2.1 tt)) inputs)
    (bodies : forall Ξ, wf_local Σ (Γ ,,, Ξ) ->
      All (fun i => direct_check_contract (Σ := Σ) (Γ ,,, Ξ)
        i.1.(TemplateBasicAst.dbody) (i.2.2 (trans_local (Γ ,,, Ξ)))) inputs) :
  direct_inference_correct (Σ := Σ) Γ (Ast.tFix (direct_recursive_definitions inputs) n)
    (direct_recursive declarations (template_universes Σ) (certified_run Σ ds Γ choices)
       (trans_local Γ) false inputs n).
Proof.
  exact (ReplayWitness.direct_recursive_correct_at well inj norm cmp translated conversion
    (certified_run Σ ds Γ choices) Γ false inputs n
    (certified_blocks Σ ds Γ choices typed false _) local types bodies).
Qed.

(** A successful certificate also justifies running the original
    executable on the same input without changing its decision. *)
Theorem original_inference ds Γ choices inputs n
    (typed : All (typed_choice Σ Γ) choices)
    (certified : certifies Σ Γ choices (direct_recursive_definitions inputs) = true)
    (local : wf_local Σ Γ)
    (types : All (fun i => direct_inference_correct (Σ := Σ) Γ
      i.1.(TemplateBasicAst.dtype) (i.2.1 tt)) inputs)
    (bodies : forall Ξ, wf_local Σ (Γ ,,, Ξ) ->
      All (fun i => direct_check_contract (Σ := Σ) (Γ ,,, Ξ)
        i.1.(TemplateBasicAst.dbody) (i.2.2 (trans_local (Γ ,,, Ξ)))) inputs) :
  direct_inference_correct (Σ := Σ) Γ (Ast.tFix (direct_recursive_definitions inputs) n)
    (direct_recursive declarations (template_universes Σ) (NestedCertificate.run Σ ds)
       (trans_local Γ) false inputs n).
Proof.
  exact (ReplayWitness.direct_recursive_correct_at well inj norm cmp translated conversion
    (NestedCertificate.run Σ ds) Γ false inputs n
    (certified_witness Σ ds Γ choices _ typed certified) local types bodies).
Qed.

Theorem automatic_inference ds Γ inputs n
    (local : wf_local Σ Γ)
    (types : All (fun i => direct_inference_correct (Σ := Σ) Γ
      i.1.(TemplateBasicAst.dtype) (i.2.1 tt)) inputs)
    (bodies : forall Ξ, wf_local Σ (Γ ,,, Ξ) ->
      All (fun i => direct_check_contract (Σ := Σ) (Γ ,,, Ξ)
        i.1.(TemplateBasicAst.dbody) (i.2.2 (trans_local (Γ ,,, Ξ)))) inputs) :
  direct_inference_correct (Σ := Σ) Γ (Ast.tFix (direct_recursive_definitions inputs) n)
    (direct_recursive declarations (template_universes Σ) (automatic_run Σ ds Γ)
       (trans_local Γ) false inputs n).
Proof.
  exact (ReplayWitness.direct_recursive_correct_at well inj norm cmp translated conversion
    (automatic_run Σ ds Γ) Γ false inputs n
    (automatic_blocks Σ ds Γ false _) local types bodies).
Qed.

Theorem validated_inference ds Γ choices inputs n
    (local : wf_local Σ Γ)
    (types : All (fun i => direct_inference_correct (Σ := Σ) Γ
      i.1.(TemplateBasicAst.dtype) (i.2.1 tt)) inputs)
    (bodies : forall Ξ, wf_local Σ (Γ ,,, Ξ) ->
      All (fun i => direct_check_contract (Σ := Σ) (Γ ,,, Ξ)
        i.1.(TemplateBasicAst.dbody) (i.2.2 (trans_local (Γ ,,, Ξ)))) inputs) :
  direct_inference_correct (Σ := Σ) Γ (Ast.tFix (direct_recursive_definitions inputs) n)
    (direct_recursive declarations (template_universes Σ) (validated_run Σ ds Γ choices)
       (trans_local Γ) false inputs n).
Proof.
  exact (ReplayWitness.direct_recursive_correct_at well inj norm cmp translated conversion
    (validated_run Σ ds Γ choices) Γ false inputs n
    (validated_blocks Σ ds Γ choices false _) local types bodies).
Qed.

(** A successful certificate also justifies running the original
    executable on the same input without changing its decision. *)
Theorem validated_original_inference ds Γ choices inputs n
    (certified : validates Σ Γ choices (direct_recursive_definitions inputs) = true)
    (local : wf_local Σ Γ)
    (types : All (fun i => direct_inference_correct (Σ := Σ) Γ
      i.1.(TemplateBasicAst.dtype) (i.2.1 tt)) inputs)
    (bodies : forall Ξ, wf_local Σ (Γ ,,, Ξ) ->
      All (fun i => direct_check_contract (Σ := Σ) (Γ ,,, Ξ)
        i.1.(TemplateBasicAst.dbody) (i.2.2 (trans_local (Γ ,,, Ξ)))) inputs) :
  direct_inference_correct (Σ := Σ) Γ (Ast.tFix (direct_recursive_definitions inputs) n)
    (direct_recursive declarations (template_universes Σ) (NestedCertificate.run Σ ds)
       (trans_local Γ) false inputs n).
Proof.
  exact (ReplayWitness.direct_recursive_correct_at well inj norm cmp translated conversion
    (NestedCertificate.run Σ ds) Γ false inputs n
    (validated_witness Σ ds Γ choices _ certified) local types bodies).
Qed.
End Inference.

End Certificates.

Theorem environment {cf : checker_flags} (steady_registry : steady_blocks = true) sprop :
  @coverage cf (@pcuic_positivity_criterion cf checker) -> sprop = use_sprop ->
  @direct_kernel_assumptions cf checker (@pcuic_positivity_criterion cf checker)
    (@comparison_positivity_stable cf checker (correct cf steady_registry)) ->
  @direct_kernel_environment_certificate checker lean_template_guard sprop.
Proof.
  intros recover flags kernel.
  exact (@certify_direct_blocks checker lean_template_guard sprop cf (correct cf steady_registry)
    (proj2 kernel_blocks_iff recover) flags kernel).
Qed.

End Registry.
End MultipleBlocks.
