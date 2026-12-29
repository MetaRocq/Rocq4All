(* Distributed under the terms of the MIT license. *)
(** Each ambient parameter may be replaced independently. Keep the recursive
    structure fixed and substitute into the open typing obligations. *)
From Stdlib Require Import ssreflect ssrbool Bool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICPrimitive PCUICRecursionSyntaxLemmas PCUICGuardSpecification PCUICGuardObligations PCUICInstDef PCUICSigmaCalculus
  PCUICInduction PCUICInstConv PCUICRecursionSyntax PCUICUnivSubst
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
  PCUICFixObligationSubst PCUICWeakeningEnvTyp PCUICInstTyp.

From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
Set Default Goal Selector "!".

From MetaRocq.SetModel Require Nonrecursive.

Module AmbientMethods.
Import FixShape ClosedBlock.

Definition trim := map canonical_def.
Lemma trim_inst mf σ :
  trim (inst_mfix mf σ) = trim (inst_mfix (trim mf) σ).
Proof.
  unfold trim, inst_mfix. rw !map_map length_map. apply List.map_ext.
  intros [na A b r s]. unfold canonical_def, map_def, map_def_su. cbn.
  rw strip_up_s_inst. now destruct (RecursionSyntax.strip_up_s A s).
Qed.

Lemma trim_su mf u :
  trim (subst_instance_mfix mf u) = subst_instance_mfix (trim mf) u.
Proof.
  unfold trim, subst_instance_mfix. rw !map_map. apply List.map_ext.
  intros [na A b r s]. unfold canonical_def, map_def_su. cbn. now rw strip_su.
Qed.

Lemma trim_names mf : nl_mfix (trim mf) = trim (nl_mfix mf).
Proof.
  unfold trim, nl_mfix. rw !map_map. apply List.map_ext.
  intros [na A b r s]. unfold canonical_def, map_def_anon. cbn.
  induction A in s |- *; try reflexivity. apply IHA.
Qed.

Lemma trim_raise mf mf' : raised_mfix mf mf' -> trim mf' = trim mf.
Proof. exact (raised_mfix_map canonical_def mf mf' (fun _ _ => eq_refl)). Qed.

Lemma nl_block_inst mf σ :
  nl_mfix (inst_mfix mf σ) = inst_mfix (nl_mfix mf) (fun i => nl (σ i)).
Proof.
  unfold nl_mfix, inst_mfix. rw !map_map length_map. apply List.map_ext.
  intro d. unfold map_def, map_def_su, map_def_anon. cbn. f_equal.
  - apply nl_inst.
  - apply nl_inst_gen, nl_up. reflexivity.
Qed.

Lemma nl_block_su mf u :
  nl_mfix (subst_instance_mfix mf u) = subst_instance_mfix (nl_mfix mf) u.
Proof.
  unfold nl_mfix, subst_instance_mfix. rw !map_map. apply List.map_ext.
  intro d. unfold map_def_su, map_def_anon. cbn. now rw !nl_subst_instance.
Qed.

(** The mask selects the ambient variables recovered by the decoder.
    Unused positions get a closed, universe-invariant default. Preparation
    checks that masking them leaves the entire annotated source intact. *)
Definition supply (method_mask : nat -> bool) (b : nat -> term) i :=
  if method_mask i then b i else tSort Sort.type0.
Definition fill mf method_mask b := inst_mfix mf (supply method_mask b).
(** The leading product survives substitution, so a substitution
    cannot expose a new outer [tUp] at a canonical signature. *)
Definition product_signature (d : BasicAst.def sort term) :=
  match d.(dtype) with tProd _ _ _ _ _ => true | _ => false end.

(** Follow the source, ignoring any new terms introduced at variables.
    Only direct universe arguments can provide an inverse to substitution.
    PCUIC leaves case predicate and branch contexts unchanged under
    both substitutions. Only the moving fields are relevant here. *)
Definition sort_slots (s : sort) : Instance.t :=
  match s with Sort.sType a => [a] | _ => [] end.

Fixpoint slot_list {A : Type} (read : A -> A -> Instance.t) (src out : list A) : Instance.t :=
  match src,out with
  | x :: xs, y :: ys => read x y ++ slot_list read xs ys
  | _,_ => []
  end.

Definition def_slots (read : term -> term -> Instance.t)
    (d e : BasicAst.def sort term) :=
  sort_slots e.(dsort) ++ read d.(dtype) e.(dtype) ++ read d.(dbody) e.(dbody).

Fixpoint term_slots (src out : term) {struct src} : Instance.t :=
  match src,out with
  | tEvar _ args, tEvar _ args' => slot_list term_slots args args'
  | tPrim p, tPrim q =>
      match p.π2, q.π2 with
      | primArrayModel a, primArrayModel b =>
          b.(array_universe) :: (term_slots a.(array_type) b.(array_type) ++
          term_slots a.(array_default) b.(array_default) ++
          slot_list term_slots a.(array_value) b.(array_value))
      | _,_ => []
      end
  | tSort _, tSort s => sort_slots s
  | tConst _ _, tConst _ ui => ui
  | tInd _ _ args, tInd _ ui args'
  | tConstruct _ _ _ args, tConstruct _ _ ui args' => ui ++ slot_list term_slots args args'
  | tUp _ _ a, tUp s t a' => sort_slots s ++ sort_slots t ++ term_slots a a'
  | tUpA a _ b, tUpA a' s b' => sort_slots s ++ term_slots a a' ++ term_slots b b'
  | tProd _ _ _ a b, tProd _ s t a' b' =>
      sort_slots s ++ sort_slots t ++ term_slots a a' ++ term_slots b b'
  | tLambda _ _ _ a b c, tLambda _ s t a' b' c' =>
      sort_slots s ++ sort_slots t ++ term_slots a a' ++ term_slots b b' ++ term_slots c c'
  | tApp _ _ _ a b f x, tApp _ s t a' b' f' x' =>
      sort_slots s ++ sort_slots t ++ term_slots a a' ++ term_slots b b' ++
      term_slots f f' ++ term_slots x x'
  | tLetIn _ _ a b c d, tLetIn _ s a' b' c' d' =>
      sort_slots s ++ term_slots a a' ++ term_slots b b' ++ term_slots c c' ++ term_slots d d'
  | tCase _ p c bs, tCase _ q c' bs' =>
      q.(puinst) ++ sort_slots q.(psort) ++ slot_list term_slots p.(pparams) q.(pparams) ++
      slot_list term_slots p.(pindices) q.(pindices) ++ term_slots p.(preturn) q.(preturn) ++
      term_slots c c' ++ slot_list (fun b b' => term_slots b.(bbody) b'.(bbody)) bs bs'
  | tProj _ _ args _ c, tProj _ ui args' s c' =>
      ui ++ sort_slots s ++ slot_list term_slots args args' ++ term_slots c c'
  | tFix ds _, tFix es _ | tCoFix ds _, tCoFix es _ => slot_list (def_slots term_slots) ds es
  | tStr _ _ e, tStr _ _ e' => term_slots e e'
  | _,_ => []
  end.

Definition collect_levels := slot_list (def_slots term_slots).

(** Repeated levels and fixed arguments need not follow declaration
    order. Read the corresponding output position of each level
    variable. The complete reconstruction check rejects missing levels. *)
Fixpoint read_level (a : Universe.t) (keys vals : Instance.t) : Universe.t :=
  match keys,vals with
  | k :: ks,v :: vs => if k == a then v else read_level a ks vs
  | _,_ => Universe.zero
  end.

(** A block may use only the last of several declared levels. *)
Definition level_count (keys : Instance.t) : nat :=
  fold_right (fun k n =>
    match Universe.get_is_level k with
    | Some (Level.lvar i) => Nat.max (S i) n
    | _ => n
    end) 0 keys.

Definition levels (src out : mfixpoint) : Instance.t :=
  let keys := collect_levels src src in
  let vals := collect_levels src out in
  map (fun i => read_level (Universe.of_level (Level.lvar i)) keys vals) (seq 0 (level_count keys)).

Lemma sort_slots_su s u :
  sort_slots (subst_instance_sort u s) = subst_instance u (sort_slots s).
Proof. now destruct s. Qed.

Lemma slots_map {A} (read : A -> A -> Instance.t) (xs : list A) (f g : A -> A) (u : Instance.t) :
  All (fun x => read x (f (g x)) = subst_instance u (read x x)) xs ->
  slot_list read xs (map f (map g xs)) = subst_instance u (slot_list read xs xs).
Proof.
  intro h. induction h as [|x xs p h IHh]; [reflexivity|]. cbn [slot_list map].
  rw p IHh. symmetry. apply map_app.
Qed.

Lemma slots_instance t u σ :
  term_slots t (inst σ (subst_instance u t)) = subst_instance u (term_slots t t).
Proof.
  have app_su : forall (a b : Instance.t),
    subst_instance u (a ++ b) = subst_instance u a ++ subst_instance u b
    by intros; apply map_app.
  induction t in σ |- * using term_forall_list_ind; try reflexivity;
    cbn [term_slots inst subst_instance subst_instance_constr puinst psort preturn pparams pindices map_predicate
         map_predicate_shift subst_instance_instance] in *;
    repeat match goal with
    | ih : forall _, term_slots _ _ = _ |- _ => rw ih
    | _ => rw app_su
    | _ => rw sort_slots_su
    end; try reflexivity.
  all: try match goal with h : tPrimProp _ ?p |- _ =>
         destruct p as [? []]; try reflexivity;
         destruct h as [ty [d vals]]; cbn; rw ty d; f_equal; rw !map_app end.
  all: try match goal with h : tCasePredProp _ _ _ |- _ =>
         destruct h as [params [indices [_ ret]]]; rw ret end.
  all: repeat match goal with |- _ ++ _ = _ ++ _ => f_equal end.
  all: apply slots_map; solve_all.
  all: unfold def_slots; cbn [dtype dbody dsort map_def map_def_su];
    now rw !app_su sort_slots_su a b.
Qed.

Lemma collect_fill mf m b u :
  collect_levels mf (fill (subst_instance_mfix mf u) m b) = subst_instance u (collect_levels mf mf).
Proof. exact (slots_instance (tFix mf 0) u (supply m b)). Qed.

Lemma read_level_su a keys vals u :
  read_level a keys (subst_instance u vals) = subst_instance u (read_level a keys vals).
Proof.
  have zero : Universe.zero = subst_instance u Universe.zero.
  { symmetry. apply closedu_subst_instance_universe. reflexivity. }
  induction keys as [|k ks ih] in vals |- *; destruct vals; try exact zero.
  cbn. destruct (k == a); [reflexivity|apply ih].
Qed.

Lemma levels_fill mf m b u :
  levels mf (fill (subst_instance_mfix mf u) m b) = subst_instance u (levels mf mf).
Proof.
  unfold levels. rw collect_fill /subst_instance /subst_instance_instance map_map.
  apply List.map_ext. intro i. apply read_level_su.
Qed.

Lemma block_two u v mf :
  subst_instance_mfix (subst_instance_mfix mf v) u = subst_instance_mfix mf v@[u].
Proof. pose proof (subst_instance_two u v (tFix mf 0)) as h. now injection h. Qed.

Record family := {
  source : mfixpoint;
  method_mask : nat -> bool;
  decoder : mfixpoint -> nat -> term;
  read_fill : forall u b i, supply method_mask (decoder (fill (subst_instance_mfix source u) method_mask b)) i = supply method_mask b i;
  normalized : trim source = source;
  signatures : forallb product_signature source = true;
  level_identity : subst_instance_mfix source (levels source source) = source
}.

(** A site identifies an occurrence of an ambient variable. The decoder
    follows the same path in an instance, then removes all intervening
    binders. Exact reconstruction of the whole block checks the other
    occurrences as well. *)
Inductive step := UnderLambda | InBranch (i : nat) | Function | Argument | UnderLet
  | Domain | Codomain.
Definition next k (t : term) s : option (nat * term) :=
  match s, t with
  | Domain, tProd _ _ _ A _ | Domain, tLambda _ _ _ A _ _ => Some (k,A)
  | Codomain, tProd _ _ _ _ B => Some (S k,B)
  | UnderLambda, tLambda _ _ _ _ _ body
  | UnderLet, tLetIn _ _ _ _ body _ => Some (S k, body)
  | Function, tApp _ _ _ _ _ f _ => Some (k, f)
  | Argument, tApp _ _ _ _ _ _ x => Some (k, x)
  | InBranch i, tCase _ _ _ bs =>
      option_map (fun br => (#|br.(bcontext)| + k, br.(bbody))) (nth_error bs i)
  | _, _ => None
  end.

Fixpoint follow k t path :=
  match path with
  | [] => Some (k,t)
  | s :: more =>
    match next k t s with Some (j,u) => follow j u more | _ => None end
  end.
Definition at_site (signature : bool) i path (mf : mfixpoint) :=
  match nth_error mf i with
  | Some d => if signature then follow 0 d.(dtype) path else follow #|mf| d.(dbody) path
  | _ => None
  end.
Definition read_method signature i path mf :=
  match at_site signature i path mf with
  | Some (k,t) => remove_binders k 0 t
  | None => tRel 0
  end.

Lemma follow_inst path k t j σ a :
  follow k t path = Some (j,tRel (j+a)) ->
  follow k (inst (up k σ) t) path = Some (j,lift0 j (σ a)).
Proof.
  induction path as [|s path ih] in k,t |- *.
  - cbn [follow]. intros [= -> ->]. cbn [inst]. unfold up. have le : Nat.leb j (j+a) = true by apply Nat.leb_le; lia.
    have sub : j+a-j = a by lia. rw le sub.
    exact (f_equal (fun x => Some (j,x)) (eq_sym (lift0_rename j (σ a)))).
  - cbn [follow]. intro h. destruct s,t; cbn [next] in h; try discriminate.
    + cbn [next inst]. rw inst_up_up. exact (ih _ _ h).
    + cbn [inst next]. rw nth_error_map. match type of h with
      | context [nth_error ?bs ?i] => destruct (nth_error bs i) as [br|]; [|discriminate]
      end.
      cbn [option_map map_branch_shift map_branch bcontext bbody]. rw inst_up_up. exact (ih _ _ h).
    + exact (ih _ _ h).
    + exact (ih _ _ h).
    + cbn [next inst]. rw inst_up_up. exact (ih _ _ h).
    + exact (ih _ _ h).
    + exact (ih _ _ h).
    + cbn [inst next]. rw inst_up_up. exact (ih _ _ h).
Qed.

Lemma read_method_fill mf signature i path k a :
  at_site signature i path mf = Some (k,tRel (k+a)) ->
  forall σ, read_method signature i path (inst_mfix mf σ) = σ a.
Proof.
  intros found b. unfold read_method, at_site, inst_mfix in *.
  rw nth_error_map length_map. destruct (nth_error mf i) as [d|]; [|discriminate].
  cbn [option_map map_def map_def_su dbody].
  destruct signature; cbn [dtype map_def map_def_su] in found |- *.
  - rw -(inst_ext _ _ (up_0 b) d.(dtype)) (follow_inst _ _ _ _ b a found).
    apply remove_binders_lift.
  - rw (follow_inst _ _ _ _ b a found). apply remove_binders_lift.
Qed.

(** Search follows computational subterms. Only a successful lookup in
    the source is trusted, so a failed search simply leaves no family. *)
Fixpoint first_site {X} (f : X -> option (list step)) (xs : list X) :=
  match xs with
  | [] => None
  | x :: rest =>
    match f x with
    | Some path => Some (0,path)
    | None => option_map (fun p => (S p.1,p.2)) (first_site f rest)
    end
  end.

Fixpoint locate fuel k t : option (list step) :=
  match fuel with
  | 0 => None
  | S n =>
    match t with
    | tRel j => if k == j then Some [] else None
    | tProd _ _ _ A B =>
      match locate n k A with
      | Some path => Some (Domain :: path)
      | None => option_map (cons Codomain) (locate n (S k) B)
      end
    | tLambda _ _ _ A _ body =>
      match locate n k A with
      | Some path => Some (Domain :: path)
      | None => option_map (cons UnderLambda) (locate n (S k) body)
      end
    | tLetIn _ _ _ _ body _ => option_map (cons UnderLet) (locate n (S k) body)
    | tApp _ _ _ _ _ f x =>
      match locate n k f with
      | Some path => Some (Function :: path)
      | None => option_map (cons Argument) (locate n k x)
      end
    | tCase _ _ _ bs =>
      option_map (fun p => InBranch p.1 :: p.2)
        (first_site (fun br => locate n (#|br.(bcontext)| + k) br.(bbody)) bs)
    | _ => None
    end
  end.

Definition find_site fuel (mf : mfixpoint) a :=
  match first_site (fun d => locate fuel a d.(dtype)) mf with
  | Some site => Some (true,site)
  | None => option_map (fun site => (false,site))
      (first_site (fun d => locate fuel (#|mf| + a) d.(dbody)) mf)
  end.

Definition located fuel mf a :=
  match find_site fuel mf a with
  | Some (signature,(i,path)) =>
    match at_site signature i path mf with
    | Some (k,t) => t == tRel (k+a)
    | None => false
    end
  | None => false
  end.

Definition read_slot fuel mf out a :=
  match find_site fuel mf a with
  | Some (signature,(i,path)) => read_method signature i path out
  | None => tRel 0
  end.

Definition used fuel count mf i := Nat.ltb i count && located fuel mf i.

Lemma follow_su path k t j a u :
  follow k t path = Some (j,tRel (j+a)) ->
  follow k (subst_instance u t) path = Some (j,tRel (j+a)).
Proof.
  induction path as [|s path ih] in k,t |- *.
  - cbn [follow]. intros [= -> ->]. reflexivity.
  - cbn [follow]. intro h. destruct s,t; cbn [next] in h; try discriminate;
      try exact (ih _ _ h).
    cbn. rw nth_error_map. match type of h with
    | context [nth_error ?bs ?i] => destruct (nth_error bs i) as [br|]; [|discriminate]
    end. exact (ih _ _ h).
Qed.

Lemma at_site_su mf signature i path k a u :
  at_site signature i path mf = Some (k,tRel (k+a)) ->
  at_site signature i path (subst_instance_mfix mf u) = Some (k,tRel (k+a)).
Proof.
  unfold at_site, subst_instance_mfix. rw nth_error_map length_map.
  destruct (nth_error mf i) as [d|]; [|discriminate].
  destruct signature; apply follow_su.
Qed.

Lemma read_slots fuel count mf u b i :
  let mask := used fuel count mf in
  supply mask (read_slot fuel mf (fill (subst_instance_mfix mf u) mask b)) i = supply mask b i.
Proof.
  cbn zeta. unfold supply at 1 2. destruct (used fuel count mf i) eqn:ok; [|reflexivity].
  have active := ok. unfold used in ok. apply andb_prop in ok as [_ ok].
  unfold read_slot. unfold located in ok. destruct (find_site fuel mf i) as [[signature [m path]]|]; [|discriminate].
  destruct (at_site signature m path mf) as [[k t]|] eqn:site; [|discriminate].
  apply eqb_eq in ok. subst t.
  unfold fill. rw (read_method_fill _ signature m path k i (at_site_su _ _ _ _ _ _ u site)).
  unfold supply. now rw active.
Qed.

(** A maximum need not determine either of its operands. If a level
    cannot be read directly, parameterize the whole universe expression
    instead. Equal expressions share one slot. Only the positions moved
    by PCUIC universe substitution are abstracted. *)
Section AbstractLevels.
Variable keys : Instance.t.

Fixpoint slot_index (a : Universe.t) (xs : Instance.t) : nat :=
  match xs with
  | [] => 0
  | x :: rest => if a == x then 0 else S (slot_index a rest)
  end.

Definition abstract_level (a : Universe.t) :=
  if closedu_universe 0 a then a
  else Universe.of_level (Level.lvar (slot_index a keys)).

Definition abstract_sort (s : sort) :=
  match s with Sort.sType a => Sort.sType (abstract_level a) | _ => s end.

Fixpoint abstract_term (c : term) : term :=
  match c with
  | tRel _ | tVar _ | tNat _ _ => c
  | tStr n p e => tStr n p (abstract_term e)
  | tEvar ev args => tEvar ev (List.map abstract_term args)
  | tUp s s' A => tUp (abstract_sort s) (abstract_sort s') (abstract_term A)
  | tUpA T s' f => tUpA (abstract_term T) (abstract_sort s') (abstract_term f)
  | tSort s => tSort (abstract_sort s)
  | tConst c u' => tConst c (List.map abstract_level u')
  | tInd i u' args =>
      tInd i (List.map abstract_level u') (List.map abstract_term args)
  | tConstruct ind k u' args =>
      tConstruct ind k (List.map abstract_level u')
        (List.map abstract_term args)
  | tLambda na sA sB T C M =>
      tLambda na (abstract_sort sA) (abstract_sort sB)
        (abstract_term T) (abstract_term C)
        (abstract_term M)
  | tApp na sA sB A B f v =>
      tApp na (abstract_sort sA) (abstract_sort sB)
        (abstract_term A) (abstract_term B)
        (abstract_term f) (abstract_term v)
  | tProd na sA sB A B =>
      tProd na (abstract_sort sA) (abstract_sort sB)
        (abstract_term A) (abstract_term B)
  | tLetIn na sB b ty b' T =>
      tLetIn na (abstract_sort sB)
        (abstract_term b) (abstract_term ty)
        (abstract_term b') (abstract_term T)
  | tCase ind p c brs =>
    let p' := map_predicate (List.map abstract_level) abstract_sort
                abstract_term abstract_term id p in
    let brs' := List.map (map_branch abstract_term id) brs in
    tCase ind p' (abstract_term c) brs'
  | tProj p ui pars s c =>
      tProj p (List.map abstract_level ui)
        (List.map abstract_term pars)
        (abstract_sort s) (abstract_term c)
  | tFix mfix idx =>
    let mfix' := List.map (map_def_su abstract_sort
                             abstract_term abstract_term) mfix in
    tFix mfix' idx
  | tCoFix mfix idx =>
    let mfix' := List.map (map_def_su abstract_sort
                             abstract_term abstract_term) mfix in
    tCoFix mfix' idx
  | tPrim p => tPrim (mapu_prim abstract_level abstract_term p)
  end.

Definition abstract_block (mf : mfixpoint) :=
  map (map_def_su abstract_sort abstract_term abstract_term) mf.
End AbstractLevels.

Definition prepare_direct (fuel count : nat) (mf : mfixpoint) : option family.
Proof.
  pose (mask := used fuel count mf).
  destruct (tFix (fill mf mask tRel) 0 == tFix mf 0); [|exact None].
  destruct (tFix (trim mf) 0 == tFix mf 0) eqn:canonical; [|exact None].
  destruct (forallb product_signature mf) eqn:cl; [|exact None].
  destruct (tFix (subst_instance_mfix mf (levels mf mf)) 0 == tFix mf 0) eqn:recovered; [|exact None].
  refine (Some {| source := mf; method_mask := mask; decoder := read_slot fuel mf;
                  read_fill := read_slots fuel count mf;
                  normalized := _; signatures := cl; level_identity := _ |}).
  - apply eqb_eq in canonical. now injection canonical.
  - apply eqb_eq in recovered. now injection recovered.
Defined.

Definition actuals := (Instance.t * (nat -> term))%type.
Definition decode p mf : actuals := (levels (source p) mf, decoder p mf).
Definition plug p (b : actuals) := fill (subst_instance_mfix (source p) b.1) (method_mask p) b.2.

(** Verify the original block is a specialization before registering
    the generalized source. The guard checks Replay on that source. *)
Definition prepare_candidate fuel count mf :=
  match prepare_direct fuel count mf with
  | Some p => Some p
  | None => prepare_direct fuel count (abstract_block (collect_levels mf mf) mf)
  end.

Definition prepare_many fuel count mf :=
  match prepare_candidate fuel count mf with
  | Some p =>
    if tFix (trim mf) 0 == tFix (plug p (decode p (trim mf))) 0
    then Some p else None
  | None => None
  end.

Definition prepare fuel := prepare_many fuel 1.
Definition instance_of p (b : actuals) := subst_instance b.1 (levels (source p) (source p)).

Lemma recovered_source p b :
  subst_instance_mfix (source p) (instance_of p b) = subst_instance_mfix (source p) b.1.
Proof. unfold instance_of. now rw -block_two level_identity. Qed.
Definition matches p mf := exists b, nl_mfix (trim mf) = nl_mfix (plug p b).

Lemma prepared_matches fuel count mf p :
  prepare_many fuel count mf = Some p -> matches p mf.
Proof.
  unfold prepare_many. destruct (prepare_candidate fuel count mf) as [q|]; [|discriminate].
  destruct (_ == _) eqn:same; [|discriminate]. intros [= <-].
  apply eqb_eq in same. injection same as same.
  exists (decode q (trim mf)). now apply f_equal.
Qed.

Lemma supply_inst mask b σ i :
  inst σ (supply mask b i) = supply mask (fun j => inst σ (b j)) i.
Proof. unfold supply. now destruct (mask i). Qed.

Lemma supply_su mask b (u : Instance.t) i :
  subst_instance u (supply mask b i) = supply mask (fun j => subst_instance u (b j)) i.
Proof.
  unfold supply. destruct (mask i); [reflexivity|].
  apply closedu_subst_instance. reflexivity.
Qed.

Lemma plug_inst p b σ : inst_mfix (plug p b) σ = plug p (b.1,fun i => inst σ (b.2 i)).
Proof.
  pose (t := tFix (subst_instance_mfix (source p) b.1) 0).
  have e := inst_assoc t (supply (method_mask p) b.2) σ.
  have H := inst_ext _ _ (supply_inst (method_mask p) b.2 σ) t.
  pose proof (eq_trans e H) as same. now injection same.
Qed.

Lemma plug_su p b u :
  subst_instance_mfix (plug p b) u = plug p (b.1@[u],fun i => subst_instance u (b.2 i)).
Proof.
  pose (t := tFix (subst_instance_mfix (source p) b.1) 0).
  have e := inst_subst_instance u t (supply (method_mask p) b.2).
  pose proof (inst_ext _ _ (supply_su (method_mask p) b.2 u) t@[u]) as H.
  pose proof (eq_trans (eq_sym e) H) as same. unfold plug. cbn [fst snd].
  rw -block_two. now injection same.
Qed.

Lemma normalize p b : trim (plug p b) = plug p b.
Proof.
  unfold plug, fill, inst_mfix, trim, subst_instance_mfix. rw !map_map.
  apply List.map_ext_in. intros [na A body r s] hd.
  have cl := signatures p. rw forallb_forall in cl. specialize (cl _ hd).
  destruct A; try discriminate; reflexivity.
Qed.

Lemma matches_inst p mf σ : matches p mf -> matches p (inst_mfix mf σ).
Proof.
  intros [b same]. exists (b.1,fun i => inst σ (b.2 i)).
  rw trim_inst -plug_inst trim_names nl_block_inst same -nl_block_inst
    -trim_names plug_inst normalize. reflexivity.
Qed.

Lemma matches_su p mf u : matches p mf -> matches p (subst_instance_mfix mf u).
Proof.
  intros [b same]. exists (b.1@[u],fun i => subst_instance u (b.2 i)).
  now rw trim_su -plug_su !nl_block_su same.
Qed.

(** A stricter universe-closure check retained for fixed entries. *)
Definition stable_entry := fixed_ob.
Definition steps obs σ := map (inst_ob σ) obs.

(** The telescope of an obligation can itself depend on ambient terms.
    Substitute through its declarations as well as the final judgment. *)
Lemma context_su u σ Δ :
  inst_context (subst_instance u ∘ σ) (subst_instance u Δ) =
  subst_instance u (inst_context σ Δ).
Proof.
  have cons : forall d (Γ : context), subst_instance u (d :: Γ) =
    (map_decl_su (subst_instance u) (subst_instance u) d :: subst_instance u Γ)
    by reflexivity.
  induction Δ as [|d Δ ih]; [reflexivity|].
  rw cons !inst_context_snoc cons ih. apply f_equal with (f:=fun d => d :: subst_instance u (inst_context σ Δ)).
  have len : #|subst_instance u Δ| = #|Δ| by apply length_map.
  rw len. destruct d as [na [t|] A s]; unfold map_decl, map_decl_su; cbn;
    f_equal; try match goal with |- Some _ = Some _ => apply f_equal end;
    rw -inst_subst_instance; apply inst_ext, Upn_subst_instance.
Qed.

Lemma steps_ext obs b b' :
  (forall i, b i = b' i) -> steps obs b = steps obs b'.
Proof.
  intro h. unfold steps. apply List.map_ext. intro o.
  unfold inst_ob. f_equal.
  - exact (inst_context_ext _ _ h _ _ eq_refl).
  - apply inst_ext, up_ext. exact h.
  - apply inst_ext, up_ext. exact h.
Qed.

Lemma steps_inst obs b σ :
  steps obs (fun i => inst σ (b i)) = map (inst_ob σ) (steps obs b).
Proof.
  unfold steps. rw map_map. apply List.map_ext. intros [Δ t A s].
  unfold inst_ob. cbn [ob_ctx ob_term ob_type ob_sort].
  rw inst_context_compose inst_context_length !inst_assoc.
  f_equal; symmetry; apply inst_ext, up_up_assoc.
Qed.

Lemma steps_su obs b u (i : Instance.t) :
  steps (map (si_ob (i@[u] : Instance.t)) obs) (fun j => subst_instance u (b j)) =
  map (si_ob u) (steps (map (si_ob i) obs) b).
Proof.
  unfold steps. rw !map_map. apply List.map_ext. intros [Δ t A s].
  unfold inst_ob, si_ob. cbn [ob_ctx ob_term ob_type ob_sort].
  rw -subst_instance_two_context -!subst_instance_two -subst_instance_univ_two -context_su.
  rw -!inst_subst_instance. have len : #|Δ@[i]@[u]| = #|Δ@[i]| by apply length_map.
  rw len. f_equal; apply inst_ext, upn_subst_instance.
Qed.

End AmbientMethods.

From MetaRocq.SetModel Require Import SetTheory SetLogic ModelPCUICLemmas ModelSets AutomaticNested
  GuardInst PositivityInst NestedCertificate ReplayCases ReplayDepth.
From MetaRocq.SafeChecker Require Import TemplateDirectCheckEliminations TemplateConversionFoundations
  TemplateGuardReadback TemplateRecursiveWellformed TemplateStaged TemplateRecovery
  TemplateCheckCompleteness TemplateDirectInductiveCorrectness.
Import TemplateConversionContexts.

Module MethodInstances (Import Z : IZFU) (Import C : ChoiceOp Z).
Module A := AutomaticNested Z C.
Module F := A.F.
Module D := A.D.
Import AmbientMethods FixShape.
Set Default Goal Selector "!".

Section Policy.
Variable p : family.
Variable context_hint : context.

(** Replay is run exactly on the open source. Neither the decision nor
    the obligations depend on the head form of the supplied method. *)
Definition original := F.lookup_replay ReplayDepth.bound.
Definition source_entries Σ := @guard_obligations original Σ (source p).
Definition source_ready Σ :=
  F.lookup_replayb ReplayDepth.bound Σ context_hint (source p).
Definition project Σ mf :=
  let b := decode p mf in
  if tFix mf 0 == tFix (plug p b) 0 then steps (map (si_ob b.1) (source_entries Σ)) (supply (method_mask p) b.2) else [annotation_mismatch].
Definition obligations Σ mf := project Σ (trim mf).
Definition checker : GuardChecker :=
  {| guard := fun k Σ _ mf =>
       match k with Fix => source_ready Σ = true /\ matches p mf | CoFix => False end;
     guard_obligations := obligations;
     guard_depth := fun _ d => MetaRocq.PCUIC.PCUICGuardDepth.def_depth d |}.

Lemma project_plug Σ b : project Σ (plug p b) =
  steps (map (si_ob (instance_of p b)) (source_entries Σ)) (supply (method_mask p) b.2).
Proof.
  have h := read_fill p b.1 b.2.
  have lv : (decode p (plug p b)).1 = instance_of p b by apply levels_fill.
  have eq : plug p (decode p (plug p b)) = plug p b.
  { unfold plug at 1. rw lv recovered_source.
    pose proof (inst_ext _ _ h (tFix (subst_instance_mfix (source p) b.1) 0)) as e.
    now injection e. }
  unfold project. cbn zeta. rw eq eqb_refl lv. apply steps_ext. exact h.
Qed.

Lemma observed {cf : checker_flags} {gc : GuardChecker} Σ Γ mf :
  All (on_obligation (@typing cf gc Σ) Γ) (obligations Σ mf) ->
  trim mf = plug p (decode p (trim mf)).
Proof.
  unfold obligations, project. cbn zeta. destruct (_ == _) eqn:h.
  - apply eqb_eq in h. now injection h.
  - inversion 1 as [|? ? [typed _] rest]. exact (False_rect _ (typing_annotation_mismatch typed)).
Qed.

Lemma transfer (Σ Σ' : global_env_ext) mf :
  (forall h, F.major_hint ReplayDepth.bound Σ (source p) = Some h ->
      F.M.replay_data Σ' (source p) = F.M.replay_data Σ (source p)) ->
  source_ready Σ = true -> source_ready Σ' = true /\ obligations Σ' mf = obligations Σ mf.
Proof.
  intros keep. unfold source_ready. intro ok.
  destruct (F.lookup_replay_transfer _ _ Σ' _ _ keep ok) as [yes same].
  change (source_entries Σ' = source_entries Σ) in same. unfold obligations, project. now rw same yes.
Qed.

Lemma lookup (Σ Σ' : global_env_ext) mf : inductive_lookup_agree Σ.1 Σ'.1 ->
  source_ready Σ = true -> source_ready Σ' = true /\ obligations Σ' mf = obligations Σ mf.
Proof.
  intros keep. apply transfer. intros h hint. unfold F.major_hint in hint.
  destruct (F.M.replay_data Σ (source p)) as [[[kn md] u]|] eqn:data; [|discriminate].
  exact (F.replay_data_kept _ _ _ _ _ _ keep data).
Qed.

Lemma pending Σ kn md mf (Σ' : global_env_ext) :
  (forall c, (c == kn) = false -> lookup_env Σ'.1 c = lookup_env Σ.1 c) ->
  source_ready (arities_env Σ kn md) = true ->
  source_ready Σ' = true /\ obligations Σ' mf = obligations (arities_env Σ kn md) mf.
Proof.
  intro other. apply transfer. intros h.
  unfold F.major_hint, F.M.replay_data.
  destruct (F.M.major_type (source p) 0); try discriminate.
  match goal with |- context [lookup_env (arities_env _ _ _).1 ?c] =>
    change (lookup_env (arities_env Σ kn md).1 c) with
      (if c == kn then Some (InductiveDecl (arities_decl md)) else lookup_env Σ.1 c);
    destruct (c == kn) eqn:cmp; [|now rw (other _ cmp)] end.
  destruct md as [fin n r pars bodies univs variance]. destruct bodies; discriminate.
Qed.

Local Existing Instance checker.
Lemma instantiation {cf : checker_flags} {gc : GuardChecker} Σ Γ mf σ :
  source_ready Σ = true ->
  All (on_obligation (@typing cf gc Σ) Γ) (obligations Σ mf) ->
  obligations Σ (inst_mfix mf σ) = map (inst_ob σ) (obligations Σ mf).
Proof.
  intros _ ty.
  have e := observed _ _ _ ty.
  unfold obligations. rw trim_inst e plug_inst normalize !project_plug.
  rw -(steps_inst _ _ σ). apply steps_ext. intro i. symmetry. apply supply_inst.
Qed.

Lemma universe_change {cf : checker_flags} {gc : GuardChecker} Σ Γ mf u decl :
  source_ready Σ = true ->
  All (on_obligation (@typing cf gc Σ) Γ) (obligations Σ mf) ->
  obligations (Σ.1,decl) (subst_instance_mfix mf u) = map (si_ob u) (obligations Σ mf).
Proof.
  intros ok ty.
  rw (proj2 (lookup Σ (Σ.1,decl) _ (fun _ _ h => h) ok)).
  have e := observed _ _ _ ty.
  unfold obligations. rw trim_su e plug_su !project_plug.
  unfold instance_of. cbn [fst snd]. rw -subst_instance_two_instance -(steps_su _ _ u).
  apply steps_ext. intro i. symmetry. apply supply_su.
Qed.

(** The depth of a member is the depth of its source definition as soon
    as the source is settled in the sense of [Nonrecursive.Nonrecursive.settled]. *)
Definition steady :=
  forallb (fun d : def sort term => Nonrecursive.Nonrecursive.settled 0 d.(dbody) d.(dtype)) (source p).

Lemma depth_trim mf :
  map MetaRocq.PCUIC.PCUICGuardDepth.def_depth (trim mf) =
  map MetaRocq.PCUIC.PCUICGuardDepth.def_depth mf.
Proof.
  unfold trim. rw map_map. apply List.map_ext. intros [na A b r s].
  unfold MetaRocq.PCUIC.PCUICGuardDepth.def_depth, MetaRocq.SafeChecker.GuardChecker.PCUICNestedStructural.ClosedBlock.canonical_def. cbn.
  destruct b; try reflexivity. cbn. f_equal.
  induction A in s |- *; try reflexivity. cbn. apply IHA.
Qed.

Lemma head_prod_nl T : head_prod (nl T) = option_map nl (head_prod T).
Proof. induction T; try reflexivity. cbn. exact IHT. Qed.

Lemma matched_depth_nl b : forall T,
  MetaRocq.PCUIC.PCUICGuardDepth.matched_depth (nl b) (nl T) =
  MetaRocq.PCUIC.PCUICGuardDepth.matched_depth b T.
Proof.
  induction b; intro T; try reflexivity. cbn. rw head_prod_nl.
  destruct (head_prod T); cbn; [now rw IHb3|reflexivity].
Qed.

Lemma depth_nl mf :
  map MetaRocq.PCUIC.PCUICGuardDepth.def_depth (nl_mfix mf) =
  map MetaRocq.PCUIC.PCUICGuardDepth.def_depth mf.
Proof.
  unfold nl_mfix. rw map_map. apply List.map_ext. intros [na A b r s].
  exact (matched_depth_nl b A).
Qed.

Lemma depth_plug b : steady = true ->
  map MetaRocq.PCUIC.PCUICGuardDepth.def_depth (plug p b) =
  map MetaRocq.PCUIC.PCUICGuardDepth.def_depth (source p).
Proof.
  intro ok. unfold plug, fill, inst_mfix, subst_instance_mfix. rw !map_map.
  unfold steady in ok. rw forallb_forall in ok.
  apply List.map_ext_in. intros [na A b0 r s] hd. specialize (ok _ hd). cbn in ok.
  unfold MetaRocq.PCUIC.PCUICGuardDepth.def_depth. cbn.
  rw (Nonrecursive.Nonrecursive.settled_depth (subst_instance b.1 b0) 0 (subst_instance b.1 A) _ _
    (fun i (h : i < 0) => False_rect _ (Nat.nlt_0_r _ h))).
  - now rw Nonrecursive.Nonrecursive.settled_su.
  - apply MetaRocq.PCUIC.PCUICGuardDepth.matched_depth_si.
Qed.

Lemma depth_matches mf : steady = true -> matches p mf ->
  map MetaRocq.PCUIC.PCUICGuardDepth.def_depth mf =
  map MetaRocq.PCUIC.PCUICGuardDepth.def_depth (source p).
Proof.
  intros ok [b same]. rw -(depth_plug b ok) -(depth_nl (plug p b)) -same depth_nl depth_trim.
  reflexivity.
Qed.

Theorem correct (cf : checker_flags) (steady_source : steady = true) :
  @GuardCheckerCorrect cf checker.
Proof.
  constructor.
  - constructor.
    + intros Σ Γ mf mf' h [ok [b same]]. split; [exact ok|].
      exists b. now rw (trim_raise _ _ h).
    + intros Σ Γ mf mf' i same [ok [b eq]]. split; [exact ok|].
      have e := nl_upto_names_gen _ _ _ same.
      change (tFix (nl_mfix mf) i = tFix (nl_mfix mf') i) in e. injection e as e.
      exists b. rw trim_names -e -trim_names. exact eq.
    + intros Σ Σ' Γ mf [_ keep _ _] [ok gd].
      exact (conj (proj1 (lookup Σ Σ' mf (fun k md => keep k _) ok)) gd).
    + intros Σ kn md Γ mf _ [ok gd].
      exact (conj (proj1 (pending Σ kn md mf Σ (fun _ _ => eq_refl) ok)) gd).
    + intros flags Σ Γ Γ' mf _ ok. exact ok.
    + intros flags Σ Γ mf u decl _ [ok gd].
      exact (conj (proj1 (lookup Σ (Σ.1,decl) mf (fun _ _ h => h) ok)) (matches_su _ _ _ gd)).
    + intros flags pc Σ well Γ Δ mf σ _ [ok gd]. exact (conj ok (matches_inst _ _ _ gd)).
    + intros flags pc P Σ well Γ Δ mf f _ [ok gd]. rw rename_mfix_inst.
      exact (conj ok (matches_inst _ _ _ gd)).
  - constructor; intros; contradiction.
  - constructor.
    + intros Σ Σ' Γ mf [keep _] [ok _] _. exact (proj2 (lookup Σ Σ' mf keep ok)).
    + intros Σ kn md Γ mf _ [ok _]. exact (proj2 (pending Σ kn md mf Σ (fun _ _ => eq_refl) ok)).
    + intros Σ kn md md' Γ mf [ok _].
      refine (proj2 (pending Σ kn md mf (arities_env Σ kn md') _ ok)).
      intros c other. change ((if c == kn then Some (InductiveDecl (arities_decl md'))
                               else lookup_env Σ.1 c) = lookup_env Σ.1 c). now rw other.
    + intros Σ Γ mf u decl [ok _] ty. exact (universe_change Σ Γ mf u decl ok ty).
    + intros pc Σ well Γ mf σ [ok _] ty. exact (instantiation Σ Γ mf σ ok ty).
    + intros pc Σ well Γ mf f [ok _] ty. rw rename_mfix_inst. exact (instantiation Σ Γ mf _ ok ty).
    + intros Σ Γ mf mf' ok raised. change (obligations Σ mf' = obligations Σ mf).
      unfold obligations. now rw (trim_raise _ _ raised).
    + intros; reflexivity.
    + intros; reflexivity.
    + intros Σ Γ mf u decl ok. exact (MetaRocq.PCUIC.PCUICGuardDepth.def_depth_si mf u).
    + intros pc Σ well Γ mf σ [_ gd] _. cbn.
      rw (depth_matches _ steady_source (matches_inst _ _ σ gd)).
      now rw (depth_matches _ steady_source gd).
    + intros Σ Γ mf f ok. exact (MetaRocq.PCUIC.PCUICGuardDepth.def_depth_rename mf f).
    + intros Σ Γ mf mf' ok raised. exact (MetaRocq.PCUIC.PCUICGuardDepth.def_depth_raise mf mf' raised).
    + intros pc Σ well Γ mf ok _. exact (MetaRocq.PCUIC.PCUICGuardDepth.def_depth_shape mf).
Qed.

Lemma body_stable (cf : checker_flags) : @GuardBodyStable cf checker.
Proof.
  intros b Σ Σ' Γ mf agree _ accepted. destruct b; [|exact accepted].
  exact (conj (proj1 (lookup Σ Σ' mf (ba_inductive _ _ agree) (proj1 accepted))) (proj2 accepted)).
Qed.

Import D D.L F.M ClosedBlock.

(** At the level of recursive equations, instantiation acts on the
    ambient environment and leaves the recursive table untouched. *)
Lemma fix_inst g v γ mf σ l :
  fix_sol #|inst_mfix mf σ| (fix_tys g v γ (inst_mfix mf σ))
    (fix_bods g v γ (inst_mfix mf σ)) l ->
  fix_sol #|mf| (fix_tys g v (fun i => interp g v γ (σ i)) mf)
    (fix_bods g v (fun i => interp g v γ (σ i)) mf) l.
Proof.
  unfold inst_mfix. rw length_map. apply fix_sol_ext.
  - unfold fix_tys. rw map_map. apply map_eqS, All_refl. intros d. constructor. apply interp_inst.
  - unfold fix_bods. rw length_map map_map.
    apply nth_map_fun_ext, All_refl. intros d. constructor. intros vals.
    refine (trans (interp_inst _ _ _ _ _) _). apply interp_ext. apply interp_up.
Qed.

Lemma fix_inst_back g v γ mf σ l :
  fix_sol #|mf| (fix_tys g v (fun i => interp g v γ (σ i)) mf)
    (fix_bods g v (fun i => interp g v γ (σ i)) mf) l ->
  fix_sol #|inst_mfix mf σ| (fix_tys g v γ (inst_mfix mf σ))
    (fix_bods g v γ (inst_mfix mf σ)) l.
Proof.
  unfold inst_mfix. rw length_map. apply fix_sol_ext.
  - unfold fix_tys. rw map_map. apply sym, map_eqS, All_refl. intros d. constructor. apply interp_inst.
  - unfold fix_bods. rw length_map map_map. intros k vals. apply sym. revert k vals.
    apply nth_map_fun_ext, All_refl. intros d. constructor. intros vals.
    refine (trans (interp_inst _ _ _ _ _) _). apply interp_ext. apply interp_up.
Qed.

Lemma head_inst g v t : forall σ γ,
  headok g v γ (inst σ t) -> headok g v (fun i => interp g v γ (σ i)) t.
Proof.
  induction t; intros σ γ h; cbn [inst headok] in h |- *; try exact ttS.
  - apply IHt. exact h.
  - destruct h as [dom cod]. split; [exact (IHt1 _ _ dom)|].
    intros a ha.
    destruct (cod a (transpS (fun X => a ∈ X) (sym (interp_inst _ _ _ _ _)) ha)) as [mem hd].
    split.
    + refine (transpS (fun x => x ∈ _) _ mem).
      refine (trans (interp_inst _ _ _ _ _) _). apply interp_ext, interp_up1.
    + refine (headok_ext _ _ _ _ _ _ (IHt2 _ _ hd)). apply interp_up1.
  - refine (headok_ext _ _ _ _ _ _ (IHt3 _ _ h)).
    intros [|j]; [exact (interp_inst _ _ _ _ _)|exact (interp_up1 g v σ γ _ (S j))].
  - exact (IHt3 _ _ h).
  - destruct h as [l [hl hu]]. exists l. split; [exact (fix_inst g v γ mfix σ l hl)|].
    intros l' hl'. apply hu. exact (fix_inst_back g v γ mfix σ l' hl').
  - exact (IHt2 _ _ h).
Qed.

Lemma fix_su g v γ mf u l (ok : genv_ok g) :
  fix_sol #|subst_instance_mfix mf u| (fix_tys g v γ (subst_instance_mfix mf u))
    (fix_bods g v γ (subst_instance_mfix mf u)) l ->
  fix_sol #|mf| (fix_tys g (subst_instance_valuation u v) γ mf)
    (fix_bods g (subst_instance_valuation u v) γ mf) l.
Proof.
  unfold subst_instance_mfix. rw length_map. apply fix_sol_ext.
  - unfold fix_tys. rw map_map. apply map_eqS, All_refl. intros d. constructor.
    apply interp_subst_instance, ok.
  - unfold fix_bods. rw length_map map_map.
    apply nth_map_fun_ext, All_refl. intros d. constructor. intros vals.
    apply interp_subst_instance, ok.
Qed.

Lemma fix_su_back g v γ mf u l (ok : genv_ok g) :
  fix_sol #|mf| (fix_tys g (subst_instance_valuation u v) γ mf)
    (fix_bods g (subst_instance_valuation u v) γ mf) l ->
  fix_sol #|subst_instance_mfix mf u| (fix_tys g v γ (subst_instance_mfix mf u))
    (fix_bods g v γ (subst_instance_mfix mf u)) l.
Proof.
  unfold subst_instance_mfix. rw length_map. apply fix_sol_ext.
  - unfold fix_tys. rw map_map. apply sym, map_eqS, All_refl. intros d. constructor.
    apply interp_subst_instance, ok.
  - unfold fix_bods. rw length_map map_map.
    intros k vs. apply sym. revert k vs. apply nth_map_fun_ext, All_refl. intros d. constructor. intros vals.
    apply interp_subst_instance, ok.
Qed.

Lemma head_su g v t u γ (ok : genv_ok g) :
  headok g v γ t@[u] -> headok g (subst_instance_valuation u v) γ t.
Proof.
  induction t in γ |- *; intros h; cbn in h |- *; try exact ttS.
  - apply IHt. exact h.
  - destruct h as [dom cod]. split; [exact (IHt1 _ dom)|].
    intros a ha.
    destruct (cod a (transpS (fun X => a ∈ X) (sym (interp_subst_instance _ _ _ _ _ ok)) ha)) as [mem hd].
    split.
    + unfold interp_sort in mem. rw subst_instance_sort_val' in mem.
      exact (transpS (fun x => x ∈ _) (interp_subst_instance _ _ _ _ _ ok) mem).
    + exact (IHt2 _ hd).
  - refine (headok_ext _ _ _ _ _ _ (IHt3 _ h)). apply scons_ext; [apply interp_subst_instance, ok|intros; reflexivity].
  - apply IHt3. exact h.
  - destruct h as [l [hl hu]]. exists l. split; [exact (fix_su g v γ mfix u l ok hl)|].
    intros l' hl'. apply hu. exact (fix_su_back g v γ mfix u l' ok hl').
  - apply IHt2. exact h.
Qed.

Lemma type_at mf k :
  fdty (trim mf) k = RecursionSyntax.strip_up (fdty mf k).
Proof.
  unfold trim, fdty. rw nth_error_map. destruct (nth_error mf k); [|reflexivity].
  cbn [canonical_def dtype]. apply RecursionSyntax.strip_up_s_fst.
Qed.

Lemma replay_trim Σ mf : replay_data Σ (trim mf) = replay_data Σ mf.
Proof.
  assert (ar : nargs (trim mf) 0 = nargs mf 0).
  { unfold nargs, trim. rw nth_error_map. now destruct (nth_error mf 0). }
  unfold replay_data, major_type. rw ar type_at.
  destruct (nargs mf 0) as [|n]; [reflexivity|].
  cbn [FixShape.strip_prods RecursionSyntax.strip_prods]. now rw RecursionSyntax.strip_up_idem.
Qed.

(** Only the inductive head of the major is needed. The fixed arguments,
    indices and result type may all depend on the ambient substitution. *)
Lemma replay_plug Σ b kn md ui :
  replay_data Σ (source p) = Some (kn,md,ui) ->
  replay_data Σ (plug p b) = Some (kn,md,ui@[b.1]).
Proof.
  unfold replay_data, major_type, nargs, fdty, plug, fill, inst_mfix, subst_instance_mfix.
  rw !nth_error_map. destruct (nth_error (source p) 0) as [d|]; [|discriminate].
  cbn [option_map map_def map_def_su dtype rarg].
  destruct (FixShape.strip_prods (S d.(rarg)) d.(dtype)) as [[[|[na val ty s] Δ] T]|] eqn:prod;
    try discriminate.
  rw (strip_prods_inst _ _ _ _ _ (strip_prods_si b.1 _ _ _ _ prod)) inst_context_snoc.
  destruct ty; try discriminate. cbn.
  match goal with |- context [lookup_env _ ?k] => destruct (lookup_env Σ.1 k) as [[|decl]|]; try discriminate end.
  intros [= <- <- <-]. reflexivity.
Qed.

Lemma entries_at {cf : checker_flags} {gc : GuardChecker} Σ g Γ mf (hp : @fix_prems cf gc Σ g Γ mf)
    (same : @guard_obligations gc Σ mf = obligations Σ mf)
    (ok : genv_ok g) b (form : trim mf = plug p b) v γ
    (hv : satisfies v (global_ext_constraints Σ)) (hγ : sat_ctx g v γ Γ) :
  @entries original Σ g (source p) (subst_instance_valuation (instance_of p b) v) (fun i => interp g v γ (supply (method_mask p) b.2 i)).
Proof.
  intros i ob hit.
  have obs := hp.2.2.2.2.2.1.
  rw same in obs. unfold obligations in obs. rw form project_plug in obs.
  have found : nth_error (steps (map (si_ob (instance_of p b)) (source_entries Σ))
        (supply (method_mask p) b.2)) i =
        Some (inst_ob (supply (method_mask p) b.2) (si_ob (instance_of p b) ob)).
  { unfold steps, source_entries. now rw !nth_error_map hit. }
  destruct (All_nth_error _ _ _ _ _ obs found) as [ht _].
  destruct (tpx_tp Σ g ht) as [_ [_ both]].
  destruct (box2_fst both) as [mem].
  rw ob_lambda_inst ob_pi_inst ob_lambda_si ob_pi_si in mem.
  exact (transp2S (fun x y => x ∈ y)
    (trans (interp_inst _ _ _ _ _) (interp_subst_instance _ _ _ _ _ ok))
    (trans (interp_inst _ _ _ _ _) (interp_subst_instance _ _ _ _ _ ok)) (mem v γ hv hγ)).
Qed.

Lemma data_at Σ mf b (form : trim mf = plug p b) kn md ui :
    replay_data Σ (source p) = Some (kn,md,ui) -> replay_data Σ mf = Some (kn,md,ui@[b.1]).
Proof. rw -(replay_trim Σ mf) form. apply replay_plug. Qed.

Lemma justified {cf : checker_flags} {gc0 : GuardChecker} {gc : GuardChecker} (Σ : global_env_ext) g
    (env : guard_environment (cf:=cf) (gc:=gc0) Σ g) Γ mf (hp : @fix_prems cf gc Σ g Γ mf)
    (same : @guard_obligations gc Σ mf = obligations Σ mf)
    (ready : source_ready Σ = true)
    b (form : trim mf = plug p b) v γ
    (hv : satisfies v (global_ext_constraints Σ)) (hγ : sat_ctx g v γ Γ) :
    nested_block g (subst_instance_valuation (instance_of p b) v) (fun i => interp g v γ (supply (method_mask p) b.2 i)) (source p).
Proof.
  have ok := ready.
  unfold source_ready in ok.
  unfold F.lookup_replayb, replay_guardb in ok.
  destruct (F.major_hint _ _ _) as [h|] eqn:hint; [|discriminate].
  destruct (replay_data Σ (source p)) as [[[kn md] u]|] eqn:hd.
  2: { unfold F.major_hint in hint. now rw hd in hint. }
  refine (@checked_replay_at cf _ original Σ g env (source p) context_hint h kn md u
    hd ok _ _ _ (induction_subst Σ u (instance_of p b) v hv)
    (entries_at Σ g Γ mf hp same (ge_ok Σ g env) b form v γ hv hγ)).
  exact (replay_finite _ _ _ _ _ hp.2.2.2.2.1 (data_at Σ mf b form _ _ _ hd)).
Qed.

Lemma body_at mf k : fdbody (trim mf) k = fdbody mf k.
Proof. unfold trim, fdbody. rw nth_error_map. now destruct (nth_error mf k). Qed.

Lemma instantiated_type mf σ k :
    fdty (inst_mfix mf σ) k = inst σ (fdty mf k) \/ #|mf| <= k.
Proof.
  unfold inst_mfix, fdty. rw nth_error_map.
  destruct (nth_error mf k) eqn:e; [now left|right; now apply nth_error_None].
Qed.

(** The domain facts of a member are those of its source: the reading of
    an instantiated block is the reading of the source at the values of
    the supplied methods. *)
Lemma dom_sem_inst_back g v m : forall T b inner σ τ γ E δ E',
    strip_lambdas m b = Some inner -> RecursionSyntax.relprods m T ->
    (forall i, interp g v γ (σ i) ≡ δ i) -> (forall i, interp g v E (τ i) ≡ E' i) ->
    dom_sem g v m (inst σ T) γ E (inst τ b) -> dom_sem g v m T δ E' b.
Proof.
  induction m as [|m IH]; intros T b inner σ τ γ E δ E' hs hr hσ hτ h; [exact ttS|].
  destruct (strip_lambdas_S _ _ _ hs) as (na & s1 & s2 & AL & BL & b' & -> & hs').
  cbn [RecursionSyntax.relprods] in hr. cbn [dom_sem] in h |- *. rw strip_up_inst in h.
  destruct (RecursionSyntax.strip_up T); try discriminate hr.
  apply andb_prop in hr as [_ hr']. cbn [inst RecursionSyntax.strip_up] in h.
  assert (eσ : forall t, interp g v γ (inst σ t) ≡ interp g v δ t).
  { intros t. exact (trans (interp_inst _ _ _ _ _) (interp_ext _ _ _ _ _ hσ)). }
  assert (eτ : forall t, interp g v E (inst τ t) ≡ interp g v E' t).
  { intros t. exact (trans (interp_inst _ _ _ _ _) (interp_ext _ _ _ _ _ hτ)). }
  intros a ha.
  assert (hσ' : forall i, interp g v (scons a γ) (up 1 σ i) ≡ scons a δ i).
  { intros i. refine (trans (interp_up1 _ _ _ _ _ _) _). destruct i; [reflexivity|exact (hσ i)]. }
  assert (hτ' : forall i, interp g v (scons a E) (up 1 τ i) ≡ scons a E' i).
  { intros i. refine (trans (interp_up1 _ _ _ _ _ _) _). destruct i; [reflexivity|exact (hτ i)]. }
  assert (e1 : forall t, interp g v (scons a E) (inst (up 1 τ) t) ≡ interp g v (scons a E') t).
  { intros t. exact (trans (interp_inst _ _ _ _ _) (interp_ext _ _ _ _ _ hτ')). }
  destruct (h a (transpS (fun X => a ∈ X) (sym (eσ _)) ha)) as [h1 [h2 h3]].
  split; [exact (transpS (fun X => a ∈ X) (eτ _) h1)|]. split.
  - intros hp. destruct (h2 hp) as [x y]. split.
    + exact (transp2S (fun x y => x ∈ y) (e1 _) (e1 _) x).
    + exact (transpS (fun X => X ⊂ oneS) (e1 _) y).
  - exact (IH _ _ _ _ _ _ _ _ _ hs' hr' hσ' hτ' h3).
Qed.

Lemma dom_sem_su_back g v u : genv_ok g ->
  forall m t body γ E, dom_sem g v m (subst_instance u t) γ E (subst_instance u body) ->
    dom_sem g (subst_instance_valuation u v) m t γ E body.
Proof.
  intros hg.
  assert (si : forall t γ, interp g v γ (subst_instance u t) ≡ interp g (subst_instance_valuation u v) γ t).
  { intros t γ. exact (interp_subst_instance g v u t γ hg). }
  induction m as [|m IH]; intros t body γ E h; [exact ttS|].
  cbn [dom_sem] in h |- *. rw strip_up_subst_instance in h.
  destruct body; try exact h. destruct (RecursionSyntax.strip_up t); try exact h.
  cbn in h. intros a ha. destruct (h a (transpS (fun X => a ∈ X) (sym (si _ _)) ha)) as [h1 [h2 h3]].
  split; [exact (transpS (fun X => a ∈ X) (si _ _) h1)|]. split.
  - intros hp. rw is_propositional_subst_instance in h2. destruct (h2 hp) as [x y]. split.
    + exact (transp2S (fun x y => x ∈ y) (si _ _) (si _ _) x).
    + exact (transpS (fun X => X ⊂ oneS) (si _ _) y).
  - exact (IH _ _ _ _ h3).
Qed.

Lemma solution {cf : checker_flags} {gc0 : GuardChecker} {gc : GuardChecker} (Σ : global_env_ext) g
    (env : guard_environment (cf:=cf) (gc:=gc0) Σ g) Γ mf (hp : @fix_prems cf gc Σ g Γ mf)
    (hdepth : forall d, MetaRocq.PCUIC.PCUICGuardDepth.def_depth d <= @guard_depth gc Σ d)
    (same : @guard_obligations gc Σ mf = obligations Σ mf)
    (ready : source_ready Σ = true) b
    (form : trim mf = plug p b) :
  Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
    exS (list ZFSet) (uniqueS (fix_sol #|mf| (fix_tys g v γ mf) (fix_bods g v γ mf)))).
Proof.
  constructor. intros v γ hv hγ.
  pose (σ := supply (method_mask p) b.2). pose (δ := fun i => interp g v γ (σ i)).
  pose (i := instance_of p b). pose (w := subst_instance_valuation i v).
  have ok := ge_ok Σ g env.
  have form' : trim mf = inst_mfix (subst_instance_mfix (source p) i) σ.
  { unfold i. rw recovered_source. exact form. }
  have len : #|source p| = #|mf|.
  { have e := f_equal (@length _) form'. unfold trim, inst_mfix, subst_instance_mfix in e. now rw !length_map in e. }
  have types : forall k, k < #|source p| ->
    inst σ (fdty (source p) k)@[i] = RecursionSyntax.strip_up (fdty mf k).
  { intros k hk. rw -(type_at mf k) form'. unfold fdty, inst_mfix, subst_instance_mfix. rw !nth_error_map.
    destruct (nth_error _ k) eqn:e; [reflexivity|apply nth_error_None in e; lia]. }
  have bodies : forall k, k < #|source p| ->
      inst (up #|source p| σ) (fdbody (source p) k)@[i] = fdbody mf k.
  { intros k hk. rw -(body_at mf k) form'. unfold fdbody, inst_mfix, subst_instance_mfix. rw !nth_error_map length_map.
    destruct (nth_error _ k) eqn:e; [reflexivity|apply nth_error_None in e; lia]. }
  assert (ty : forall k, k < #|source p| ->
      interp g w δ (fdty (source p) k) ≡ interp g v γ (fdty mf k)).
  { intros k hk. refine (trans (sym (interp_subst_instance g v i _ δ ok)) _).
    refine (trans (sym (interp_inst g v σ _ γ)) _).
    rw (types k hk). apply F.interp_strip. }
  assert (head : forall k, k < #|source p| -> headok g w δ (fdty (source p) k)).
  { intros k hk. apply (head_su g v _ i δ ok), (head_inst g v _ σ γ). rw (types k hk). apply F.head_strip.
    exact (typed_fix_headok Σ g Γ mf hp.2.2.1 v γ hv hγ k (eq_rect _ (lt k) hk _ len)). }
  assert (body : forall l, #|l| = #|source p| ->
      (forall k, k < #|source p| -> nth k l ∅ ∈ interp g w δ (fdty (source p) k)) ->
      forall k, k < #|source p| ->
        interp g w (ctx_env #|source p| (List.rev l) δ) (fdbody (source p) k) ∈
          interp g w δ (fdty (source p) k)).
  { intros l hl mem k hk.
    assert (equal : interp g v (ctx_env #|mf| (List.rev l) γ) (fdbody mf k) ≡
      interp g w (ctx_env #|source p| (List.rev l) δ) (fdbody (source p) k)).
    { rw -(bodies k hk) -len. refine (trans (interp_inst _ _ _ _ _) _).
      refine (trans _ (interp_subst_instance g v i _ _ ok)). apply interp_ext, interp_up. }
    refine (transp2S (fun x y => x ∈ y) equal (sym (ty k hk))
      (typed_fix_bodies Σ g Γ mf hp.2.2.2.1 v γ hv hγ l _ _ k _)); try lia.
    intros j hj. assert (hj' : j < #|source p|) by lia.
    exact (transpS (fun X => _ ∈ X) (ty j hj') (mem j hj')). }
  assert (dom : dom_ok g w δ (source p)).
  { have base := typed_fix_dom_ok Σ g Γ mf hdepth hp.2.2.2.2.2.2 v γ hv hγ.
    intros l hl mem k m inner hk strip rel.
    have strip' := strip_lambdas_inst m (up #|source p| σ) _ _ (PCUICFixShapeUnivSubst.strip_lambdas_si i m _ _ strip).
    have rel0 : RecursionSyntax.relprods m (fdty (source p) k)@[i] by (rw PCUICFixShapeUnivSubst.relprods_si; exact rel).
    have rel' := relprods_inst σ m _ rel0.
    rw (bodies k hk) in strip'. rw (types k hk) in rel'. rw F.relprods_strip_up in rel'.
    have at_mf := base l ltac:(lia) ltac:(intros j hj; assert (hj' : j < #|source p|) by lia;
      exact (transpS (fun X => _ ∈ X) (ty j hj') (mem j hj'))) k m _ ltac:(lia) strip' rel'.
    rw -F.dom_sem_strip_up -(types k hk) -(bodies k hk) -len in at_mf.
    apply (dom_sem_su_back g v i ok).
    refine (dom_sem_inst_back g v m _ _ _ σ (up #|source p| σ) γ _ δ _
      (PCUICFixShapeUnivSubst.strip_lambdas_si i m _ _ strip) rel0 (fun _ => ltac:(reflexivity)) _ at_mf).
    intros j. apply interp_up. }
  assert (sol : exS (list ZFSet) (uniqueS (fix_sol #|source p| (fix_tys g w δ (source p))
      (fix_bods g w δ (source p))))).
  { destruct (justified Σ g env Γ mf hp same ready b form v γ hv hγ) as [kn md u n nest m family params major ind cert].
    destruct cert as [inner hm hr hs branches|hm hp' branches].
    - exact (nested_fix_solution g kn md u w n nest δ _ m family params major inner
        ind hm hr branches hs head body dom).
    - exact (nested_proof_solution g kn md u w n nest δ _ m family params major
        ind hm hp' branches body). }
  assert (et : fix_tys g v γ (trim mf) ≡ fix_tys g v γ mf).
  { unfold fix_tys, trim. rw map_map. apply map_eqS, All_refl. intros d. constructor.
    cbn [canonical_def dtype]. rw RecursionSyntax.strip_up_s_fst. apply F.interp_strip. }
  assert (eb : forall k vals, nth k (fix_bods g v γ (trim mf)) (fun _ => ∅) vals ≡
                              nth k (fix_bods g v γ mf) (fun _ => ∅) vals).
  { unfold fix_bods, trim. rw length_map map_map. intros. reflexivity. }
  destruct sol as [l [hl hu]]. exists l. split.
  - pose proof (fix_inst_back g v γ (subst_instance_mfix (source p) i) σ l
      (fix_su_back g v δ (source p) i l ok hl)) as pl.
    rw -form' in pl. unfold trim in pl. rw length_map in pl. exact (fix_sol_ext _ _ _ _ _ _ et eb pl).
  - intros l' hl'. apply hu. apply (fix_su g v δ (source p) i _ ok), (fix_inst g v γ (subst_instance_mfix (source p) i) σ).
    rw -form'. unfold trim. rw length_map.
    exact (fix_sol_ext _ _ _ _ _ _ (sym et) (fun k vals => sym (eb k vals)) hl').
Qed.

(** Only a block whose full annotated presentation is recovered by the
    decoder can have well-typed obligations. *)
Lemma exact_form {cf : checker_flags} {gc : GuardChecker} Σ g Γ mf (hp : @fix_prems cf gc Σ g Γ mf)
    (same : @guard_obligations gc Σ mf = obligations Σ mf) :
  trim mf = plug p (decode p (trim mf)).
Proof.
  have obs := hp.2.2.2.2.2.1. rw same in obs.
  unfold obligations, project in obs. cbn zeta in obs.
  destruct (_ == _) eqn:h.
  - apply eqb_eq in h. now injection h.
  - inversion obs as [|? ? [[ill _] _]]. exact (False_rect _ (typing_annotation_mismatch ill)).
Qed.

Definition nested_guard_solves {cf : checker_flags} {pc : PositivityCriterion} (spines : bool) :
  @D.GuardSolves cf checker pc spines.
Proof.
  constructor.
  - intros Σ g _ env _ Γ mf hp. exact (solution Σ g env Γ mf hp (fun d => le_n _) eq_refl (proj1 hp.2.1) _ (exact_form Σ g Γ mf hp eq_refl)).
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

Import A.B.U.
Theorem solutions {cf : checker_flags} : guard_solutions_at (base:=structural_guard_checker) checker.
Proof.
  intros Σ φ hm hpb hbm hu nd Γ mf hp.
  have wf0 := wf_univs (cf:=cf) (gc:=structural_guard_checker)
    (pc:=@pcuic_positivity_criterion cf structural_guard_checker) _ Retroknowledge.empty hu.
  pose proof (@gm_guard_environment cf structural_guard_checker
    (@pcuic_positivity_criterion cf structural_guard_checker) _ (fun _ _ _ => True)
    (fun _ _ _ _ => I) Σ _ φ _ (env_gm _ hm) wf0 eq_refl) as env.
  exact (solution (Σ,φ) _ env Γ mf hp (fun d => le_n _) eq_refl (proj1 hp.2.1) _ (exact_form _ _ _ _ hp eq_refl)).
Qed.

Definition model {cf : checker_flags} :=
  @direct_model_for cf checker (fun _ _ _ h => h) (fun _ d => le_n _) solutions.
Definition consistency {cf : checker_flags} :=
  @direct_consistency_for cf checker (fun _ _ _ h => h) (fun _ d => le_n _) solutions.
Definition empty_inductive {cf : checker_flags} :=
  @direct_empty_for cf checker (fun _ _ _ h => h) (fun _ d => le_n _) solutions.

Section Certificates.
Context {cf : checker_flags}.
Hypothesis steady_source : steady = true.
Local Instance laws : GuardCheckerCorrect := correct cf steady_source.

Definition check (Σ : global_env_ext) Γ mf :=
  wf_fixpoint Σ mf && source_ready Σ &&
  (tFix (trim mf) 0 == tFix (plug p (decode p (trim mf))) 0) &&
  match ReplayCases.remaining Σ Γ mf (obligations Σ mf) with [] => true | _ => false end.

Lemma members Σ Γ mf :
  wf_local Σ Γ ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mf ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mf) Γ) mf ->
  check Σ Γ mf = true ->
  All (fun ob => Σ ⨾ Γ ,,, fix_context mf ,,, ob_ctx ob ⊢ ob_term ob : ob_type ob)
    (domain_obligations Σ mf) ->
  forall i d, nth_error mf i = Some d -> Σ ⨾ Γ ⊢ tFix mf i : d.(dtype).
Proof.
  unfold check. intros local sigs defs [[[shape ok]%andb_true_iff eq]%andb_true_iff rest]%andb_true_iff doms i d sel.
  refine (type_Fix Σ Γ mf i d local _ sel (All_def_type_c_of sigs)
    (All_def_body_c_of defs) shape _ doms).
  - split; [exact ok|]. exists (decode p (trim mf)). apply eqb_eq in eq. apply f_equal. now injection eq.
  - refine (ReplayCases.complete Σ Γ mf (obligations Σ mf) local defs _).
    destruct (ReplayCases.remaining _ _ _ _); [constructor|discriminate].
Qed.

Theorem witness Σ ds Γ mf :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mf ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mf) Γ) mf ->
  check Σ Γ mf = true ->
  All (fun ob => Σ ⨾ Γ ,,, fix_context mf ,,, ob_ctx ob ⊢ ob_term ob : ob_type ob)
    (domain_obligations Σ mf) ->
  direct_recursive_witness_at (Σ:=Σ) (NestedCertificate.run Σ ds) Γ false
    (map template_erased_definition mf).
Proof.
  intros sigs defs done doms initial erased local _ _ _.
  constructor. exists mf. split; [symmetry; exact erased|exact (members Σ Γ mf local sigs defs done doms)].
Qed.

Context {pc : PositivityCriterion} {pst : PositivityStable}.
Theorem witness_inst (Σ : global_env_ext) {wfΣ : wf Σ} ds Γ Δ σ mf :
  wf_local Σ Γ -> Σ ⨾ Δ ⊢s σ : Γ ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mf ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mf) Γ) mf ->
  check Σ Γ mf = true ->
  All (fun ob => Σ ⨾ Γ ,,, fix_context mf ,,, ob_ctx ob ⊢ ob_term ob : ob_type ob)
    (domain_obligations Σ mf) ->
  direct_recursive_witness_at (Σ:=Σ) (NestedCertificate.run Σ ds) Δ false
    (map template_erased_definition (inst_mfix mf σ)).
Proof.
  intros local sub sigs defs done doms initial erased dst _ _ _.
  constructor. exists (inst_mfix mf σ). split; [symmetry; exact erased|].
  intros i d selected. unfold inst_mfix in selected. rw nth_error_map in selected.
  destruct (nth_error mf i) as [decl|] eqn:sel; [|discriminate].
  inversion selected; subst d.
  exact (type_inst dst sub (members Σ Γ mf local sigs defs done doms i decl sel)).
Qed.

(** Use the shape check on the actual source and recover one common
    representative before selecting any member. The family check is on
    that representative, so other annotations of the input may differ. *)
Theorem from_annotation (Σ : global_env_ext) ds Γ src out (well : wf Σ) inj norm cmp
    (tr : staged_declarations_translation Σ.1.(declarations) ds)
    (trace : checked_reannotation (fun Σ _ _ Γ _ out =>
        source_ready Σ = true /\ trim out = plug p (decode p (trim out)) /\
        ReplayCases.remaining Σ Γ out (obligations Σ out) = [])
      Σ ds false Γ src out well inj norm cmp)
    (same : template_guard_view Σ ds src = map template_erased_definition out) :
    direct_recursive_witness_at (Σ:=Σ) (NestedCertificate.run Σ ds) Γ false
      (template_guard_view Σ ds src).
Proof.
  intros initial erased local types bodies accepted.
  destruct trace as [[[[ready [form empty]] derivation] sigs] defs].
  apply andb_true_iff in accepted as [_ formed]. rw same in formed.
  pose proof (direct_wf_fixpoint_sound well inj norm tr sigs defs formed) as shape.
  constructor. exists out. split; [now rw erased|].
  apply (members Σ Γ out local sigs defs).
  - unfold check. change (wf_fixpoint Σ out = true) in shape.
    rw shape ready empty. apply andb_true_iff. split; [|reflexivity].
    apply andb_true_iff. split; [reflexivity|]. now rw (f_equal (fun l => tFix l 0) form) eqb_refl.
  - have gd : fix_guard Σ Γ out.
    { split; [exact ready|]. exists (decode p (trim out)). now apply f_equal. }
    refine (PCUICFixDomainTyping.domain_obligations_typed well norm inj Γ out gd _ defs).
    refine (ReplayCases.complete Σ Γ out (obligations Σ out) local defs _).
    rw empty. constructor.
Qed.
End Certificates.

End Policy.
End MethodInstances.
