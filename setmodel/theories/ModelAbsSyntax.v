(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst
  PCUICSigmaCalculus.
From MetaRocq.PCUIC Require Import PCUICRecursionSyntax PCUICRecursionSyntaxLemmas.
From MetaRocq.PCUIC.Conversion Require Import PCUICInstConv PCUICWeakeningConv.
From MetaRocq.SetModel Require Import ModelPCUICLemmas.
Import PCUICRecursionSyntax.RecursionSyntax.

(** * Replacing recursive calls: syntax

    Facts about [PCUICRecursionSyntax.RecursionSyntax.abstract] that the typed replacement lemma needs:
    the spine view of an abstracted term (its head is either kept or a
    call), how the stack of arguments is passed through, and that the
    preimage of an abstracted term is determined up to the application
    annotations the model ignores ([abstract_inj]). *)

Set Default Goal Selector "!".

Section AbsSpine.
  Context (nloc nfix nih : nat) (call : nat -> nat -> list app_annot -> option term).

  #[local] Abbreviation abs := (abstract nloc nfix nih call).

  (** The variable [i] is one of the block's functions at depth [k]. *)
  Definition is_fixvar (k i : nat) : bool := (k + nloc <=? i) && (i <? k + nloc + nfix).

  (** [a'] is the abstraction of the application node [a] at depth [k]. *)
  Definition annot_abs (k : nat) (a a' : app_annot) : Prop :=
    a'.(aa_name) = a.(aa_name) /\ a'.(aa_sdom) = a.(aa_sdom) /\ a'.(aa_scod) = a.(aa_scod) /\
    abs k [] a.(aa_dom) = Some a'.(aa_dom) /\ abs (S k) [] a.(aa_cod) = Some a'.(aa_cod) /\
    abs k [] a.(aa_arg) = Some a'.(aa_arg).

  (** A head [abstract] keeps: neither an application nor a call. *)
  Definition plain_head (k : nat) (h : term) : bool :=
    ~~ isApp h && match h with tRel i => ~~ is_fixvar k i | _ => true end.

  Lemma abstract_head k stk h : plain_head k h ->
    abs k stk h = option_map (fun h' => mkApps h' stk) (abs k [] h).
  Proof.
    destruct h; cbn [plain_head isApp negb andb]; try discriminate; intros hp; cbn [abstract].
    1: move/negbTE: hp => hp; rw /is_fixvar in hp; rw hp; reflexivity.
    all: repeat match goal with |- context [obind ?o _] => destruct o; cbn [obind] end.
    all: reflexivity.
  Qed.

  Lemma abstract_mkApps k stk h args args' : All2 (annot_abs k) args args' ->
    abs k stk (mkApps h args) = abs k (args' ++ stk) h.
  Proof.
    intros hl. induction hl as [|a a' args args' ha _ IH] in h, stk |- *; [reflexivity|].
    cbn [mkApps app]. rw IH. destruct ha as [e1 [e2 [e3 [e4 [e5 e6]]]]].
    cbn [mkApp abstract]. rw e4 e5 e6. cbn [obind]. rw -e1 -e2 -e3. reflexivity.
  Qed.

  (** The spine view: an abstracted term is either a kept head applied to
      the abstracted arguments, or a call. *)
  Lemma abstract_spine t : forall k stk r, abs k stk t = Some r ->
    (∑ h args h' args', (t = mkApps h args) × (plain_head k h) × (abs k [] h = Some h') ×
       All2 (annot_abs k) args args' × (r = mkApps h' (args' ++ stk))) +
    (∑ i args args', (t = mkApps (tRel i) args) × (is_fixvar k i) × All2 (annot_abs k) args args' ×
       (call k (k + nloc + nfix - 1 - i) (args' ++ stk) = Some r)).
  Proof.
    induction t; intros d stk r e.
    2-7,9-16: left; match type of e with abstract _ _ _ _ _ _ ?t = _ =>
      have hp : plain_head d t by reflexivity end;
      rw (abstract_head _ _ _ hp) in e;
      destruct (abs d [] _) as [h'|] eqn:eh; cbn in e; [|discriminate];
      injection e as <-; eexists _, [], h', []; repeat split; [exact eh|constructor].
    - (* tRel *)
      cbn [abstract] in e. destruct (is_fixvar d n) eqn:hf.
      + right. rw /is_fixvar in hf. rw hf in e.
        exists n, [], []. repeat split; [rw /is_fixvar hf //|constructor|exact e].
      + left. rw /is_fixvar in hf. rw hf in e. injection e as <-.
        exists (tRel n), [], (abstract_var nloc nfix nih d n), []. repeat split.
        * rw /plain_head /= /is_fixvar hf //.
        * cbn [abstract]. rw hf //.
        * constructor.
    - (* tApp *)
      cbn [abstract] in e.
      destruct (abs d [] t1) as [A'|] eqn:eA; cbn [obind] in e; [|discriminate].
      destruct (abs (S d) [] t2) as [B'|] eqn:eB; cbn [obind] in e; [|discriminate].
      destruct (abs d [] t4) as [v'|] eqn:ev; cbn [obind] in e; [|discriminate].
      have ha : annot_abs d (mk_app_annot na sA sB t1 t2 t4) (mk_app_annot na sA sB A' B' v').
      { repeat split; assumption. }
      destruct (IHt3 _ _ _ e) as [[h [args [h' [args' [et [hp [eh [hl er]]]]]]]]|
                                   [i [args [args' [et [hf [hl ec]]]]]]].
      + left. exists h, (args ++ [mk_app_annot na sA sB t1 t2 t4]), h', (args' ++ [mk_app_annot na sA sB A' B' v']).
        repeat split; [|exact hp|exact eh|..].
        * rw mkApps_app et //.
        * apply All2_app; [exact hl|constructor; [exact ha|constructor]].
        * rw er -app_assoc //.
      + right. exists i, (args ++ [mk_app_annot na sA sB t1 t2 t4]), (args' ++ [mk_app_annot na sA sB A' B' v']).
        repeat split; [|exact hf|..].
        * rw mkApps_app et //.
        * apply All2_app; [exact hl|constructor; [exact ha|constructor]].
        * rw -app_assoc. exact ec.
  Qed.

  Lemma abstract_fixvar k stk i : is_fixvar k i ->
    abs k stk (tRel i) = call k (k + nloc + nfix - 1 - i) stk.
  Proof. rw /is_fixvar. intros h. cbn [abstract]. rw h //. Qed.

  Lemma abstract_plain_noapp k h h' : plain_head k h -> abs k [] h = Some h' -> ~~ isApp h'.
  Proof.
    destruct h; cbn [plain_head isApp negb andb]; try discriminate; intros hp; cbn [abstract].
    1: move/negbTE: hp => hp; rw /is_fixvar in hp; rw hp; intros [= <-];
       rw /abstract_var; repeat destruct (_ <? _); reflexivity.
    all: repeat match goal with |- context [obind ?o _] => destruct o; cbn [obind] end.
    all: first [discriminate|intros [= <-]; reflexivity].
  Qed.

  (** An abstracted variable that is not an induction hypothesis comes from
      a variable. *)
  Lemma abstract_plain_rel k h j : plain_head k h -> abs k [] h = Some (tRel j) ->
    ∑ i, (h = tRel i) × (is_fixvar k i = false) × (abstract_var nloc nfix nih k i = tRel j).
  Proof.
    destruct h; cbn [plain_head isApp negb andb]; try discriminate; intros hp; cbn [abstract].
    1: move/negbTE: hp => hp; rw /is_fixvar in hp; rw hp; intros [= e];
       exists n; repeat split; [rw /is_fixvar hp //|exact e].
    all: repeat match goal with |- context [obind ?o _] => destruct o; cbn [obind] end.
    all: discriminate.
  Qed.

  Section Calls.
    (** A call needs more than [n1 k'] arguments and reads only the first
        [n1 k' + 1] of them. *)
    Context (n1 : nat -> nat).
    Context (hcall_short : forall k k' stk, #|stk| <= n1 k' -> call k k' stk = None).
    Context (hcall_app : forall k k' stk stk2, n1 k' < #|stk| ->
      call k k' (stk ++ stk2) = option_map (fun r => mkApps r stk2) (call k k' stk)).

    Lemma call_long k k' stk r : call k k' stk = Some r -> n1 k' < #|stk|.
    Proof.
      intros e. destruct (Nat.lt_ge_cases (n1 k') #|stk|) as [h|h]; [exact h|].
      rw hcall_short in e; [exact h|discriminate].
    Qed.

    Lemma abstract_app_stack k stk stk2 t r : abs k stk t = Some r ->
      abs k (stk ++ stk2) t = Some (mkApps r stk2).
    Proof.
      intros e. destruct (abstract_spine _ _ _ _ e) as [[h [args [h' [args' [et [hp [eh [hl er]]]]]]]]|
                                                        [i [args [args' [et [hf [hl ec]]]]]]]; subst t.
      - rw (abstract_mkApps _ _ _ _ _ hl) (abstract_head _ _ _ hp) eh /= er -mkApps_app -app_assoc //.
      - rw (abstract_mkApps _ _ _ _ _ hl) (abstract_fixvar _ _ _ hf) app_assoc hcall_app.
        + exact (call_long _ _ _ _ ec).
        + rw ec //.
    Qed.

    Lemma abstract_nil_stack k stk t r : abs k [] t = Some r -> abs k stk t = Some (mkApps r stk).
    Proof. exact (abstract_app_stack k [] stk t r). Qed.

    (** An abstracted application: either its function abstracts on its own,
        or it is a call that takes exactly [n1 k' + 1] arguments. *)
    Lemma abstract_tApp_inv k na sA sB A B f a r :
      abs k [] (tApp na sA sB A B f a) = Some r ->
      ∑ A' B' a', (abs k [] A = Some A') × (abs (S k) [] B = Some B') × (abs k [] a = Some a') ×
        ((∑ f', (abs k [] f = Some f') × (r = tApp na sA sB A' B' f' a')) +
         (∑ i args args', (f = mkApps (tRel i) args) × (is_fixvar k i) × All2 (annot_abs k) args args' ×
            (#|args'| = n1 (k + nloc + nfix - 1 - i)) ×
            (call k (k + nloc + nfix - 1 - i) (args' ++ [mk_app_annot na sA sB A' B' a']) = Some r))).
    Proof.
      cbn [abstract]. intros e.
      destruct (abs k [] A) as [A'|] eqn:eA; cbn [obind] in e; [|discriminate].
      destruct (abs (S k) [] B) as [B'|] eqn:eB; cbn [obind] in e; [|discriminate].
      destruct (abs k [] a) as [a'|] eqn:ea; cbn [obind] in e; [|discriminate].
      exists A', B', a'. do 3 (split; [reflexivity|]).
      destruct (abstract_spine _ _ _ _ e) as [[h [args [h' [args' [et [hp [eh [hl er]]]]]]]]|
                                             [i [args [args' [et [hf [hl ec]]]]]]]; subst f.
      - left. exists (mkApps h' args'). split.
        + rw (abstract_mkApps _ _ _ _ _ hl) (abstract_head _ _ _ hp) eh /= app_nil_r //.
        + rw er mkApps_app //.
      - have hlong := call_long _ _ _ _ ec. rw length_app /= in hlong.
        destruct (Compare_dec.lt_dec (n1 (k + nloc + nfix - 1 - i)) #|args'|) as [hl'|hl'].
        + left. rw hcall_app in ec; [exact hl'|].
          destruct (call k _ args') as [f'|] eqn:ef; cbn in ec; [|discriminate].
          injection ec as <-. exists f'. split; [|reflexivity].
          rw (abstract_mkApps _ _ _ _ _ hl) (abstract_fixvar _ _ _ hf) app_nil_r //.
        + right. exists i, args, args'. repeat split; [exact hf|exact hl|lia|exact ec].
    Qed.
  End Calls.

  Section Heads.
    (** The result of a call is an induction hypothesis applied. *)
    Context (hcall_head : forall k k' stk r, call k k' stk = Some r ->
      exists q args, q < nih /\ r = mkApps (tRel (k + q)) args).

    Lemma abs_spine_inv k t j args' : abs k [] t = Some (mkApps (tRel j) args') -> (j < k \/ k + nih <= j) ->
      ∑ i args, (t = mkApps (tRel i) args) × (is_fixvar k i = false) ×
        (abstract_var nloc nfix nih k i = tRel j) × All2 (annot_abs k) args args'.
    Proof.
      intros e hj.
      destruct (abstract_spine _ _ _ _ e) as [[h [args [h' [args'' [et [hp [eh [hl er]]]]]]]]|
                                             [i [args [args'' [et [hf [hl ec]]]]]]].
      - rw app_nil_r in er.
        destruct (mkApps_eq_inj er eq_refl (abstract_plain_noapp _ _ _ hp eh)) as [<- <-].
        destruct (abstract_plain_rel _ _ _ hp eh) as [i [-> [hf ev]]].
        exists i, args. repeat split; [exact et|exact hf|exact ev|exact hl].
      - exfalso. destruct (hcall_head _ _ _ _ ec) as [q [argsq [hq erq]]].
        (* the heads are distinct *)
        destruct (mkApps_eq_inj erq eq_refl eq_refl) as [[= ej] _]. lia.
    Qed.

    Lemma abs_rel_inv k t j : abs k [] t = Some (tRel j) -> (j < k \/ k + nih <= j) ->
      ∑ i, (t = tRel i) × (is_fixvar k i = false) × (abstract_var nloc nfix nih k i = tRel j).
    Proof.
      intros e hj. destruct (abs_spine_inv k t j [] e hj) as [i [args [et [hf [ev hl]]]]].
      have hn := All2_length hl. destruct args; [|discriminate]. exists i. repeat split; assumption.
    Qed.
  End Heads.
End AbsSpine.





(** ** Erasing the annotations the model does not read

    The value of [tApp na sA sB A B u w] reads [u], [w] and only whether [sB]
    is propositional; [erase] forgets the rest of every application node. *)

Definition erase_sort (s : sort) : sort := if Sort.is_propositional s then sProp else Sort.type0.
Definition erase_name : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition erase_dummy : term := tSort sProp.

Fixpoint erase (t : term) : term :=
  match t with
  | tEvar ev args => tEvar ev (map erase args)
  | tLambda na sA sB T C M => tLambda na sA sB (erase T) (erase C) (erase M)
  | tApp na sA sB A B u v => tApp erase_name sProp (erase_sort sB) erase_dummy erase_dummy (erase u) (erase v)
  | tProd na sA sB A B => tProd na sA sB (erase A) (erase B)
  | tLetIn na sB b B t T => tLetIn na sB (erase b) (erase B) (erase t) (erase T)
  | tCase ci p c brs =>
    tCase ci (map_predicate id id erase erase id p) (erase c) (map_branches erase id brs)
  | tInd ind ui args => tInd ind ui (map erase args)
  | tConstruct ind c ui args => tConstruct ind c ui (map erase args)
  | tProj p ui pars s c => tProj p ui (map erase pars) s (erase c)
  | tFix mfix idx => tFix (map (map_def erase erase) mfix) idx
  | tCoFix mfix idx => tCoFix (map (map_def erase erase) mfix) idx
  | tPrim p => tPrim (map_prim erase p)
  | x => x
  end.

Definition erase_annot (a : app_annot) : app_annot :=
  mk_app_annot erase_name sProp (erase_sort a.(aa_scod)) erase_dummy erase_dummy (erase a.(aa_arg)).

Lemma erase_sort_propositional s : Sort.is_propositional (erase_sort s) = Sort.is_propositional s.
Proof. destruct s; reflexivity. Qed.

Lemma erase_mkApps t l : erase (mkApps t l) = mkApps (erase t) (map erase_annot l).
Proof. induction l in t |- *; [reflexivity|]. cbn [mkApps map]. rw IHl. reflexivity. Qed.

Lemma erase_isApp t : isApp (erase t) = isApp t.
Proof. destruct t; reflexivity. Qed.

Lemma erase_rel_inv t j : erase t = tRel j -> t = tRel j.
Proof. destruct t; cbn; congruence. Qed.

(** Equal erasures of two spines with heads that are not applications. *)
Lemma erase_mkApps_inj h1 h2 l1 l2 : ~~ isApp h1 -> ~~ isApp h2 ->
  erase (mkApps h1 l1) = erase (mkApps h2 l2) ->
  erase h1 = erase h2 /\ map erase_annot l1 = map erase_annot l2.
Proof.
  intros n1 n2. rw !erase_mkApps. intros e.
  apply (mkApps_eq_inj e); rw erase_isApp; assumption.
Qed.

Lemma erase_lift n k t : erase (lift n k t) = lift n k (erase t).
Proof.
  revert k. induction t using term_forall_list_ind; intros k; cbn; f_equal; auto; solve_all.
  rw /map_branches !map_map. apply All_map_eq. solve_all.
Qed.

Lemma erase_subst s k t : erase (subst s k t) = subst (map erase s) k (erase t).
Proof.
  revert k. induction t using term_forall_list_ind; intros k; cbn; f_equal; auto; solve_all.
  - destruct (k <=? n); [|reflexivity]. rw nth_error_map.
    destruct (nth_error s (n - k)); cbn; [apply erase_lift|rw ?length_map //].
  - rw /map_branches !map_map. apply All_map_eq. solve_all.
Qed.

(** ** The preimage of an abstracted term is determined up to [erase] *)

Definition head_tag (t : term) : nat :=
  match t with
  | tRel _ => 0 | tVar _ => 1 | tEvar _ _ => 2 | tSort _ => 3 | tProd _ _ _ _ _ => 4
  | tLambda _ _ _ _ _ _ => 5 | tLetIn _ _ _ _ _ _ => 6 | tApp _ _ _ _ _ _ _ => 7
  | tConst _ _ => 8 | tInd _ _ _ => 9 | tConstruct _ _ _ _ => 10 | tCase _ _ _ _ => 11
  | tProj _ _ _ _ _ => 12 | tFix _ _ => 13 | tCoFix _ _ => 14 | tPrim _ => 15
  end.

Lemma head_tag_erase t : head_tag (erase t) = head_tag t.
Proof. destruct t; reflexivity. Qed.

Lemma mkApps_nil_of_noapp h l : ~~ isApp (mkApps h l) -> l = [].
Proof.
  destruct l as [|a l] using rev_ind; [reflexivity|]. rw mkApps_app. cbn. discriminate.
Qed.

Definition prim_array_of (t : term) : option (array_model term) :=
  match t with
  | tPrim (existT _ (primArrayModel a)) => Some a
  | _ => None
  end.

Ltac obinds h :=
  repeat match type of h with
  | obind ?o _ = Some _ => let e := fresh "eo" in destruct o eqn:e; cbn [obind] in h; [|discriminate h]
  end.

Section AbsInj.
  Context (nloc nfix nih : nat) (call : nat -> nat -> list app_annot -> option term).
  #[local] Abbreviation abs := (abstract nloc nfix nih call).
  #[local] Abbreviation fixv := (is_fixvar nloc nfix).

  Lemma abstract_var_range k i : fixv k i = false ->
    exists j, abstract_var nloc nfix nih k i = tRel j /\ (j < k \/ k + nih <= j).
  Proof.
    rw /is_fixvar /abstract_var. intros hf.
    destruct (Nat.ltb_spec i k); [eexists; split; [reflexivity|lia]|].
    destruct (Nat.ltb_spec i (k + nloc)); [eexists; split; [reflexivity|lia]|].
    eexists; split; [reflexivity|].
    move: hf. destruct (Nat.leb_spec (k + nloc) i); destruct (Nat.ltb_spec i (k + nloc + nfix));
      cbn; try discriminate; lia.
  Qed.

  Lemma abstract_var_inj k i1 i2 : fixv k i1 = false -> fixv k i2 = false ->
    abstract_var nloc nfix nih k i1 = abstract_var nloc nfix nih k i2 -> i1 = i2.
  Proof.
    rw /is_fixvar /abstract_var.
    repeat match goal with |- context [?a <? ?b] => destruct (Nat.ltb_spec a b)
                         | |- context [?a <=? ?b] => destruct (Nat.leb_spec a b) end;
      cbn; intros h1 h2 e; try discriminate h1; try discriminate h2; injection e; lia.
  Qed.

  Lemma abstract_plain_tag k h h' : plain_head nloc nfix k h -> abs k [] h = Some h' -> head_tag h' = head_tag h.
  Proof.
    destruct h; cbn [plain_head isApp negb andb]; try discriminate; intros hp; cbn [abstract].
    1: move/negbTE: hp => hp; rw /is_fixvar in hp; rw hp; intros [= <-];
       rw /abstract_var; repeat destruct (_ <? _); reflexivity.
    all: repeat match goal with |- context [obind ?o _] => destruct o; cbn [obind] end.
    all: first [discriminate|intros [= <-]; reflexivity].
  Qed.

  Context (hcall_head : forall k k' stk r, call k k' stk = Some r ->
    exists q args, q < nih /\ r = mkApps (tRel (k + q)) args).
  Context (hcall_inj : forall k k1 k2 stk1 stk2 r1 r2, call k k1 stk1 = Some r1 -> call k k2 stk2 = Some r2 ->
    erase r1 = erase r2 -> k1 = k2 /\ map erase_annot stk1 = map erase_annot stk2).

  (** A kept head and a call never have the same erasure. *)
  Lemma plain_not_call k h h' l k' stk r : plain_head nloc nfix k h -> abs k [] h = Some h' ->
    call k k' stk = Some r -> erase (mkApps h' l) = erase r -> False.
  Proof.
    intros hp eh ec e. destruct (hcall_head _ _ _ _ ec) as [q [args [hq ->]]].
    destruct (erase_mkApps_inj _ (tRel (k + q)) _ _ (abstract_plain_noapp _ _ _ _ _ _ _ hp eh) eq_refl e) as [e1 _].
    cbn in e1. apply erase_rel_inv in e1. subst h'.
    destruct (abstract_plain_rel _ _ _ _ _ _ _ hp eh) as [i [_ [hf ev]]].
    destruct (abstract_var_range _ _ hf) as [j [ej hj]]. rw ej in ev. injection ev as ->. lia.
  Qed.

  Definition InjP (t1 : term) : Prop :=
    forall k stk1 stk2 t2 r1 r2, abs k stk1 t1 = Some r1 -> abs k stk2 t2 = Some r2 ->
      erase r1 = erase r2 -> #|stk1| = #|stk2| ->
      erase t1 = erase t2 /\ map erase_annot stk1 = map erase_annot stk2.

  Lemma inj0 t1 k t2 r1 r2 : InjP t1 -> abs k [] t1 = Some r1 -> abs k [] t2 = Some r2 ->
    erase r1 = erase r2 -> erase t1 = erase t2.
  Proof. intros h e1 e2 e. exact (proj1 (h k [] [] t2 r1 r2 e1 e2 e eq_refl)). Qed.

  Lemma inj_list k l1 l2 l1' l2' : All InjP l1 ->
    map_option_out (map (abs k []) l1) = Some l1' -> map_option_out (map (abs k []) l2) = Some l2' ->
    map erase l1' = map erase l2' -> map erase l1 = map erase l2.
  Proof.
    intros hl e1 e2. apply map_option_out_map_Some in e1, e2.
    induction e1 as [|a a' l1 l1' ha _ IH] in hl, l2, l2', e2 |- *; destruct e2 as [|b b' l2 l2' hb e2];
      cbn; try discriminate; [reflexivity|].
    intros e. injection e as e es. inversion hl as [|? ? hia hl']; subst.
    rw (inj0 _ _ _ _ _ hia ha hb e) (IH _ _ hl' e2 es). reflexivity.
  Qed.

  (** A kept head of the first term: the second is a kept head as well. *)
  Lemma plain_case k stk1 stk2 t1 t2 r1 r2 : plain_head nloc nfix k t1 ->
    abs k stk1 t1 = Some r1 -> abs k stk2 t2 = Some r2 -> erase r1 = erase r2 -> #|stk1| = #|stk2| ->
    ∑ h1' h2', (abs k [] t1 = Some h1') × (abs k [] t2 = Some h2') × (plain_head nloc nfix k t2) ×
      (erase h1' = erase h2') × (head_tag t1 = head_tag t2) × (map erase_annot stk1 = map erase_annot stk2).
  Proof.
    intros hp e1 e2 he hl. rw (abstract_head _ _ _ _ _ _ _ hp) in e1.
    destruct (abs k [] t1) as [h1'|] eqn:eh1; cbn in e1; [|discriminate]. injection e1 as <-.
    destruct (abstract_spine _ _ _ _ _ _ _ _ e2) as [[h [args [h' [args' [et [hp2 [eh [hl2 er]]]]]]]]|
                                                [i [args [args' [et [hf [hl2 ec]]]]]]].
    - subst r2.
      destruct (erase_mkApps_inj _ _ _ _ (abstract_plain_noapp _ _ _ _ _ _ _ hp eh1)
                  (abstract_plain_noapp _ _ _ _ _ _ _ hp2 eh) he) as [eh' es].
      have hlen := f_equal (@length _) es. rw !length_map length_app in hlen.
      have ha : args' = [] by (destruct args'; [reflexivity|cbn in hlen; lia]).
      subst args'. inversion hl2. subst args t2. cbn [mkApps app] in *.
      exists h1', h'. repeat split; try assumption.
      rw -(abstract_plain_tag _ _ _ hp eh1) -(abstract_plain_tag _ _ _ hp2 eh) -head_tag_erase eh'.
      apply head_tag_erase.
    - exfalso. exact (plain_not_call _ _ _ _ _ _ _ hp eh1 ec he).
  Qed.

  Lemma inj_brs k l1 l2 l1' l2' : All (fun br => InjP br.(bbody)) l1 ->
    map_option_out (map (fun br => obind (abs (#|br.(bcontext)| + k) [] br.(bbody))
       (fun b' => Some {| bcontext := br.(bcontext); bbody := b' |})) l1) = Some l1' ->
    map_option_out (map (fun br => obind (abs (#|br.(bcontext)| + k) [] br.(bbody))
       (fun b' => Some {| bcontext := br.(bcontext); bbody := b' |})) l2) = Some l2' ->
    map_branches erase id l1' = map_branches erase id l2' -> map_branches erase id l1 = map_branches erase id l2.
  Proof.
    rw /map_branches. intros hl e1 e2. apply map_option_out_map_Some in e1, e2.
    induction e1 as [|a a' l1 l1' ha _ IH] in hl, l2, l2', e2 |- *; destruct e2 as [|b b' l2 l2' hb e2];
      cbn; try discriminate; [reflexivity|].
    intros e. injection e as ec eb es. inversion hl as [|? ? hia hl']; subst.
    obinds ha. obinds hb. injection ha as <-. injection hb as <-. cbn in ec, eb.
    rw (IH _ _ hl' e2 es). f_equal. rw /map_branch /= ec. f_equal.
    rw ec in eo. exact (inj0 _ _ _ _ _ hia eo eo0 eb).
  Qed.

  Lemma inj_mfix k N (l1 l2 l1' l2' : mfixpoint) : All (fun d => InjP d.(dtype) × InjP d.(dbody)) l1 ->
    map_option_out (map (fun d => obind (abs k [] d.(dtype)) (fun ty => obind (abs (N + k) [] d.(dbody))
      (fun bo => Some {| dname := d.(dname); dtype := ty; dbody := bo; rarg := d.(rarg); dsort := d.(dsort) |}))) l1)
      = Some l1' ->
    map_option_out (map (fun d => obind (abs k [] d.(dtype)) (fun ty => obind (abs (N + k) [] d.(dbody))
      (fun bo => Some {| dname := d.(dname); dtype := ty; dbody := bo; rarg := d.(rarg); dsort := d.(dsort) |}))) l2)
      = Some l2' ->
    map (map_def erase erase) l1' = map (map_def erase erase) l2' ->
    map (map_def erase erase) l1 = map (map_def erase erase) l2.
  Proof.
    intros hl e1 e2. apply map_option_out_map_Some in e1, e2.
    induction e1 as [|a a' l1 l1' ha _ IH] in hl, l2, l2', e2 |- *; destruct e2 as [|b b' l2 l2' hb e2];
      cbn; try discriminate; [reflexivity|].
    intros e. injection e as en ety ebo era eso es. inversion hl as [|? ? [hty hbo] hl']; subst.
    obinds ha. obinds hb. injection ha as <-. injection hb as <-. cbn in *.
    rw (IH _ _ hl' e2 es). f_equal. rw /map_def /=. f_equal; try assumption.
    - exact (inj0 _ _ _ _ _ hty eo eo1 ety).
    - exact (inj0 _ _ _ _ _ hbo eo0 eo2 ebo).
  Qed.

  Lemma abstract_inj_gen t1 : InjP t1.
  Proof.
    induction t1 using term_forall_list_ind; intros k stk1 stk2 t2 r1 r2 e1 e2 he hl.
    1: { (* tRel *)
      destruct (fixv k n) eqn:hf.
      + rw (abstract_fixvar _ _ _ _ _ _ _ hf) in e1.
        destruct (abstract_spine _ _ _ _ _ _ _ _ e2) as [[h [args [h' [args' [et [hp2 [eh [hl2 er]]]]]]]]|
                                                       [i [args [args' [et [hf2 [hl2 ec]]]]]]].
        * exfalso. subst r2. exact (plain_not_call _ _ _ _ _ _ _ hp2 eh e1 (eq_sym he)).
        * destruct (hcall_inj _ _ _ _ _ _ _ e1 ec he) as [ek es].
          have hlen := f_equal (@length _) es. rw !length_map length_app in hlen.
          have ha : args' = [] by (destruct args'; [reflexivity|cbn in hlen; lia]).
          subst args'. inversion hl2. subst args t2. cbn [mkApps app] in *.
          split; [|exact es]. cbn. f_equal.
          move: hf hf2 ek. rw /is_fixvar.
          move/andP => [/Nat.leb_le h1 /Nat.ltb_lt h2]. move/andP => [/Nat.leb_le h3 /Nat.ltb_lt h4]. lia.
      + have hp : plain_head nloc nfix k (tRel n) by rw /plain_head /= hf.
        destruct (plain_case _ _ _ _ _ _ _ hp e1 e2 he hl) as [h1' [h2' [H1 [H2 [hp2 [HE [htag hst]]]]]]].
        split; [|exact hst]. destruct t2; try discriminate htag.
        move: hp2. rw /plain_head /=. move/negbTE => hf2.
        cbn [abstract] in H1, H2. rw /is_fixvar in hf hf2. rw hf in H1. rw hf2 in H2.
        injection H1 as <-. injection H2 as <-. cbn [mkApps] in HE.
        destruct (abstract_var_range k n) as [j1 [ej1 _]]; [rw /is_fixvar hf //|].
        destruct (abstract_var_range k n0) as [j2 [ej2 _]]; [rw /is_fixvar hf2 //|].
        rw ej1 ej2 in HE. cbn in HE. injection HE as ->.
        rw (abstract_var_inj k n n0) ?ej1 ?ej2 //; rw /is_fixvar ?hf ?hf2 //. }
    7: { (* tApp *)
      cbn [abstract] in e1. obinds e1.
      destruct (isApp t2) eqn:happ.
      - destruct t2; try discriminate happ. cbn [abstract] in e2. obinds e2.
        destruct (IHt1_3 _ _ _ _ _ _ e1 e2 he ltac:(cbn; lia)) as [ef es].
        cbn [map] in es. injection es as esort earg es.
        split; [|exact es]. cbn [erase]. rw esort ef. f_equal. eauto using inj0.
      - exfalso.
        destruct (abstract_spine _ _ _ _ _ _ _ _ e1) as [[h [args [h' [args' [et [hp [eh [hl1 er]]]]]]]]|
                                                       [i [args [args' [et [hf [hl1 ec]]]]]]];
        destruct (abstract_spine _ _ _ _ _ _ _ _ e2) as [[h2 [args2 [h2' [args2' [et2 [hp2 [eh2 [hl2 er2]]]]]]]]|
                                                       [i2 [args2 [args2' [et2 [hf2 [hl2 ec2]]]]]]].
        all: have ha2 : args2 = [] by
          (match type of et2 with _ = mkApps ?hh _ => apply (mkApps_nil_of_noapp hh) end; rw -et2 happ //).
        all: subst args2; inversion hl2; subst args2'; cbn [app] in *.
        + subst r1 r2.
          destruct (erase_mkApps_inj _ _ _ _ (abstract_plain_noapp _ _ _ _ _ _ _ hp eh)
                      (abstract_plain_noapp _ _ _ _ _ _ _ hp2 eh2) he) as [_ es].
          have := f_equal (@length _) es. rw !length_map length_app /=. lia.
        + subst r1. exact (plain_not_call _ _ _ _ _ _ _ hp eh ec2 he).
        + subst r2. exact (plain_not_call _ _ _ _ _ _ _ hp2 eh2 ec (eq_sym he)).
        + destruct (hcall_inj _ _ _ _ _ _ _ ec ec2 he) as [_ es].
          have := f_equal (@length _) es. rw !length_map length_app /=. lia. }
    all: match goal with e1 : abstract _ _ _ _ _ _ ?t = _ |- _ =>
           have hp : plain_head nloc nfix k t by reflexivity end;
         destruct (plain_case _ _ _ _ _ _ _ hp e1 e2 he hl) as [h1' [h2' [H1 [H2 [hp2 [HE [htag hst]]]]]]];
         split; [|exact hst]; destruct t2; try discriminate htag; clear htag hp hp2 e1 e2 he hst;
         cbn [abstract] in H1, H2; obinds H1; obinds H2; injection H1 as <-; injection H2 as <-;
         cbn [mkApps erase] in HE |- *.
    all: try (injection HE; intros; subst; f_equal; eauto using inj0, inj_list; fail).
    - (* tCase *)
      destruct X as [hpars [hinds [_ hret]]].
      injection HE as eci epars einds esort eui ectx eret ec ebrs. subst indn.
      rw /id in esort eui ectx.
      f_equal.
      + destruct p, p0; cbn in *. rw /map_predicate /=. subst. f_equal.
        * exact (inj_list _ _ _ _ _ hpars eo eo4 epars).
        * exact (inj_list _ _ _ _ _ hinds eo0 eo5 einds).
        * exact (inj0 _ _ _ _ _ hret eo1 eo6 eret).
      + exact (inj0 _ _ _ _ _ IHt1 eo2 eo7 ec).
      + refine (inj_brs _ _ _ _ _ _ eo3 eo8 ebrs). eapply All_impl; [exact X0|]. intros br [_ h]. exact h.
    - (* tFix *)
      injection HE as em ->.
      have hlen1 := All2_length (map_option_out_map_Some _ _ _ eo).
      have hlen2 := All2_length (map_option_out_map_Some _ _ _ eo0).
      have hlen := f_equal (@length _) em. rw !length_map in hlen.
      rw -hlen1 -hlen2 in hlen. rw hlen in eo. f_equal.
      exact (inj_mfix _ _ _ _ _ _ X eo eo0 em).
    - (* tCoFix *)
      injection HE as em ->.
      have hlen1 := All2_length (map_option_out_map_Some _ _ _ eo).
      have hlen2 := All2_length (map_option_out_map_Some _ _ _ eo0).
      have hlen := f_equal (@length _) em. rw !length_map in hlen.
      rw -hlen1 -hlen2 in hlen. rw hlen in eo. f_equal.
      exact (inj_mfix _ _ _ _ _ _ X eo eo0 em).
    - (* tPrim *)
      destruct p as [tg pm]; destruct pm; destruct prim as [tg' pm']; destruct pm';
        cbn in eo, eo0; obinds eo; obinds eo0; try injection eo as <-; try injection eo0 as <-;
        cbn in HE |- *; try discriminate HE; try exact HE.
      have ea := f_equal prim_array_of HE. cbn in ea. injection ea as eu ety edef evals.
      cbn in X. destruct X as [hty [hdef hvals]].
      have eM : map_array_model erase a = map_array_model erase a0.
      { destruct a, a0. rw /mapu_array_model /=. cbn in *. f_equal.
        - exact eu.
        - exact (inj0 _ _ _ _ _ hty eo1 eo4 ety).
        - exact (inj0 _ _ _ _ _ hdef eo2 eo5 edef).
        - exact (inj_list _ _ _ _ _ hvals eo3 eo6 evals). }
      rw eM. reflexivity.
  Qed.

  (** The preimage of an abstracted term is determined up to [erase]. *)
  Lemma abstract_inj k t1 t2 r1 r2 : abs k [] t1 = Some r1 -> abs k [] t2 = Some r2 ->
    erase r1 = erase r2 -> erase t1 = erase t2.
  Proof. intros e1 e2 e. exact (inj0 _ _ _ _ _ (abstract_inj_gen t1) e1 e2 e). Qed.
End AbsInj.

(** ** Lifting an abstracted term *)

Section AbsLift.
  Context (nloc nfix nih : nat) (call : nat -> nat -> list app_annot -> option term).
  #[local] Abbreviation abs := (abstract nloc nfix nih call).

  (** Lifting by [j] at a cutoff [c] below the depth commutes with the
      calls, which only read variables above the depth. *)
  Context (hcall_lift : forall j c k k' stk r, c <= k -> call k k' stk = Some r ->
    call (j + k) k' (map (map_annot_k (lift j) c) stk) = Some (lift j c r)).

  Definition LiftP (t : term) : Prop :=
    forall j c k k2 stk r, c <= k -> k2 = j + k -> abs k stk t = Some r ->
      abs k2 (map (map_annot_k (lift j) c) stk) (lift j c t) = Some (lift j c r).

  Lemma lift_list j c k l l' : All LiftP l -> c <= k ->
    map_option_out (map (abs k []) l) = Some l' ->
    map_option_out (map (abs (j + k) []) (map (lift j c) l)) = Some (map (lift j c) l').
  Proof.
    intros hl hc e. apply map_option_out_map_Some in e. rw map_map.
    apply map_option_out_map_All2. eapply All2_impl; [eapply All2_All_mix_left; [exact hl|exact e]|].
    cbn. intros x y [ih h]. exact (ih j c k _ [] y hc eq_refl h).
  Qed.

  Lemma abstract_var_lift j c k n : c <= k -> is_fixvar nloc nfix k n = false ->
    abstract_var nloc nfix nih (j + k) (if c <=? n then j + n else n) =
    lift j c (abstract_var nloc nfix nih k n).
  Proof.
    rw /is_fixvar /abstract_var. intros hc.
    repeat (match goal with |- context [?a <? ?b] => destruct (Nat.ltb_spec a b)
                          | |- context [?a <=? ?b] => destruct (Nat.leb_spec a b) end; cbn [lift]);
      cbn; intros hf; try discriminate hf; f_equal; lia.
  Qed.

  Lemma abstract_lift t : LiftP t.
  Proof.
    induction t using term_forall_list_ind; intros j c k k2 stk r hc hk e; subst k2.
    1: { (* tRel *)
      cbn [lift]. destruct (is_fixvar nloc nfix k n) eqn:hf.
      - rw (abstract_fixvar _ _ _ _ _ _ _ hf) in e.
        have hf' : is_fixvar nloc nfix (j + k) (if c <=? n then j + n else n).
        { move: hf. rw /is_fixvar. move/andP => [/Nat.leb_le h1 /Nat.ltb_lt h2].
          destruct (Nat.leb_spec c n); [|lia]. apply/andP; split; [apply/Nat.leb_le|apply/Nat.ltb_lt]; lia. }
        rw (abstract_fixvar _ _ _ _ _ _ _ hf').
        have -> : j + k + nloc + nfix - 1 - (if c <=? n then j + n else n) = k + nloc + nfix - 1 - n.
        { move: hf. rw /is_fixvar. move/andP => [/Nat.leb_le h1 /Nat.ltb_lt h2].
          destruct (Nat.leb_spec c n); lia. }
        exact (hcall_lift _ _ _ _ _ _ hc e).
      - cbn [abstract] in e |- *. move: (hf). rw /is_fixvar => hf0. rw hf0 in e.
        injection e as <-.
        have hf' : is_fixvar nloc nfix (j + k) (if c <=? n then j + n else n) = false.
        { move: hf. rw /is_fixvar. destruct (Nat.leb_spec c n);
          repeat match goal with |- context [?a <? ?b] => destruct (Nat.ltb_spec a b)
                               | |- context [?a <=? ?b] => destruct (Nat.leb_spec a b) end;
            cbn; intros h; try discriminate h; try reflexivity; lia. }
        move: hf'. rw /is_fixvar => ->. rw lift_mkApps abstract_var_lift //. }
    7: { (* tApp *)
      cbn [abstract] in e. obinds e. cbn [lift abstract].
      rw (IHt1 j c k _ [] _ hc eq_refl eo) /=.
      rw (IHt2 j (S c) (S k) (S (j + k)) [] _ ltac:(lia) ltac:(lia) eo0) /=.
      rw (IHt4 j c k _ [] _ hc eq_refl eo1) /=.
      exact (IHt3 j c k _ (_ :: stk) r hc eq_refl e). }
    all: cbn [abstract] in e; obinds e; injection e as <-; cbn [lift abstract]; rw lift_mkApps.
    all: try reflexivity.
    - (* tEvar *) rw (lift_list _ _ _ _ _ X hc eo) //.
    - (* tProd *)
      rw (IHt1 j c k _ [] _ hc eq_refl eo) /=.
      rw (IHt2 j (S c) (S k) (S (j + k)) [] _ ltac:(lia) ltac:(lia) eo0) //.
    - (* tLambda *)
      rw (IHt1 j c k _ [] _ hc eq_refl eo) /=.
      rw (IHt2 j (S c) (S k) (S (j + k)) [] _ ltac:(lia) ltac:(lia) eo0) /=.
      rw (IHt3 j (S c) (S k) (S (j + k)) [] _ ltac:(lia) ltac:(lia) eo1) //.
    - (* tLetIn *)
      rw (IHt1 j c k _ [] _ hc eq_refl eo) /= (IHt2 j c k _ [] _ hc eq_refl eo0) /=.
      rw (IHt3 j (S c) (S k) (S (j + k)) [] _ ltac:(lia) ltac:(lia) eo1) /=.
      rw (IHt4 j (S c) (S k) (S (j + k)) [] _ ltac:(lia) ltac:(lia) eo2) //.
    - (* tInd *) rw (lift_list _ _ _ _ _ X hc eo) //.
    - (* tConstruct *) rw (lift_list _ _ _ _ _ X hc eo) //.
    - (* tCase *)
      destruct X as [hpars [hinds [_ hret]]]. cbn [map_predicate_k pparams pindices preturn pcontext].
      rw (lift_list _ _ _ _ _ hpars hc eo) /= (lift_list _ _ _ _ _ hinds hc eo0) /=.
      rw (hret j (#|pcontext p| + c) (#|pcontext p| + k) (#|pcontext p| + (j + k)) [] _
                 ltac:(lia) ltac:(lia) eo1) /=.
      rw (IHt j c k _ [] _ hc eq_refl eo2) /=.
      apply map_option_out_map_Some in eo3. rw map_map.
      rw (map_option_out_map_All2 _ (map_branch_k (lift j) id c) _ l2).
      { eapply All2_impl; [eapply All2_All_mix_left; [exact X0|exact eo3]|].
        cbn. intros br br' [[_ ihb] hb]. obinds hb. injection hb as <-.
        rw (ihb j (#|bcontext br| + c) (#|bcontext br| + k) (#|bcontext br| + (j + k)) [] _
                   ltac:(lia) ltac:(lia) ltac:(eassumption)) //. }
      reflexivity.
    - (* tProj *)
      rw (lift_list _ _ _ _ _ X hc eo) /= (IHt j c k _ [] _ hc eq_refl eo0) //.
    - (* tFix *)
      have hlen := All2_length (map_option_out_map_Some _ _ _ eo).
      apply map_option_out_map_Some in eo. rw map_map length_map.
      rw (map_option_out_map_All2 _ (map_def (lift j c) (lift j (#|m| + c))) _ l).
      { eapply All2_impl; [eapply All2_All_mix_left; [exact X|exact eo]|].
        cbn. intros d d' [[iht ihb] hd]. obinds hd. injection hd as <-.
        rw (iht j c k _ [] _ hc eq_refl ltac:(eassumption)) /=.
        rw (ihb j (#|m| + c) (#|m| + k) (#|m| + (j + k)) [] _ ltac:(lia) ltac:(lia) ltac:(eassumption)) //. }
      rw hlen //.
    - (* tCoFix *)
      have hlen := All2_length (map_option_out_map_Some _ _ _ eo).
      apply map_option_out_map_Some in eo. rw map_map length_map.
      rw (map_option_out_map_All2 _ (map_def (lift j c) (lift j (#|m| + c))) _ l).
      { eapply All2_impl; [eapply All2_All_mix_left; [exact X|exact eo]|].
        cbn. intros d d' [[iht ihb] hd]. obinds hd. injection hd as <-.
        rw (iht j c k _ [] _ hc eq_refl ltac:(eassumption)) /=.
        rw (ihb j (#|m| + c) (#|m| + k) (#|m| + (j + k)) [] _ ltac:(lia) ltac:(lia) ltac:(eassumption)) //. }
      rw hlen //.
    - (* tPrim *)
      destruct p as [? []]; cbn in eo |- *; obinds eo; injection eo as <-; try reflexivity.
      destruct X as [hty [hdef hval]].
      rw (hty j c k _ [] _ hc eq_refl eo0) /= (hdef j c k _ [] _ hc eq_refl eo1) /=.
      rw (lift_list _ _ _ _ _ hval hc eo2) //.
  Qed.

  Lemma abstract_lift0 j k t r : abs k [] t = Some r -> abs (j + k) [] (lift0 j t) = Some (lift0 j r).
  Proof. intros e. exact (abstract_lift t j 0 k _ [] r ltac:(lia) eq_refl e). Qed.
End AbsLift.

(** ** A canonical preimage of a term without recursive calls

    A term [lift nih d w] mentions none of the [nih] induction hypotheses
    above depth [d]; renaming [w] back into the context of the block's
    functions gives a preimage [unabs d w], and substituting preimages into
    it gives a preimage of the substitution. *)

Section AbsSubst.
  Context (nloc nfix nih : nat) (call : nat -> nat -> list app_annot -> option term).
  #[local] Abbreviation abs := (abstract nloc nfix nih call).

  Definition unabs_ren (i : nat) : nat := if i <? nloc then i else i + nfix.
  Definition unabs (d : nat) (w : term) : term := rename (shiftn d unabs_ren) w.

  Lemma abstract_unabs d stk w : abs d stk (unabs d w) = Some (mkApps (lift nih d w) stk).
  Proof.
    rw /unabs lift_rename. apply abstract_rename.
    intros i. rw /shiftn /unabs_ren /abs_ren /lift_renaming.
    repeat (match goal with |- context [?a <? ?b] => destruct (Nat.ltb_spec a b)
                          | |- context [?a <=? ?b] => destruct (Nat.leb_spec a b) end; cbn [negb andb]);
      first [split; [reflexivity|lia] | exfalso; lia].
  Qed.

  Lemma shiftn_ext_add n m f g : (forall i, f i = shiftn m g i) -> forall i, shiftn n f i = shiftn (n + m) g i.
  Proof. intros h i. rw -shiftn_add. apply shiftn_ext. exact h. Qed.

  Context (n1 : nat -> nat).
  Context (hcall_short : forall k k' stk, #|stk| <= n1 k' -> call k k' stk = None).
  Context (hcall_app : forall k k' stk stk2, n1 k' < #|stk| ->
    call k k' (stk ++ stk2) = option_map (fun r => mkApps r stk2) (call k k' stk)).
  Context (hcall_lift : forall j c k k' stk r, c <= k -> call k k' stk = Some r ->
    call (j + k) k' (map (map_annot_k (lift j) c) stk) = Some (lift j c r)).

  Context (k : nat) (s s' : list term) (hs : All2 (fun a a' => abs k [] a = Some a') s s').

  Lemma subst_unabs_var j f stk i : (forall i, f i = shiftn (j + (#|s| + k)) unabs_ren i) ->
    abs (j + k) stk (subst s j (tRel (f i))) =
    Some (mkApps (subst s' j (lift nih (j + (#|s| + k)) (tRel i))) stk).
  Proof.
    intros hf. have hlen := All2_length hs. rw hf. cbn [lift subst].
    rw /shiftn /unabs_ren.
    destruct (Nat.ltb_spec i (j + (#|s| + k))) as [hi|hi].
    - destruct (Nat.leb_spec (j + (#|s| + k)) i); [lia|].
      destruct (Nat.leb_spec j i) as [hj|hj].
      + destruct (Compare_dec.lt_dec (i - j) #|s|) as [hn|hn].
        * destruct (nth_error s (i - j)) as [a|] eqn:ea; [|apply nth_error_None in ea; lia].
          destruct (All2_nth_error_Some _ _ hs ea) as [a' [ea' ha]]. rw ea'.
          apply abstract_nil_stack with (n1 := n1); [exact hcall_short|exact hcall_app|].
          exact (abstract_lift0 _ _ _ _ hcall_lift j k a a' ha).
        * rw (proj2 (nth_error_None _ _)); [lia|]. rw (proj2 (nth_error_None s' _)); [lia|].
          cbn [abstract]. rw -hlen.
          destruct (Nat.leb_spec (j + k + nloc) (i - #|s|)); [lia|]. cbn.
          rw /abstract_var. destruct (Nat.ltb_spec (i - #|s|) (j + k)); [reflexivity|lia].
      + cbn [abstract]. destruct (Nat.leb_spec (j + k + nloc) i); [lia|]. cbn.
        rw /abstract_var. destruct (Nat.ltb_spec i (j + k)); [reflexivity|lia].
    - destruct (Nat.leb_spec (j + (#|s| + k)) i); [|lia].
      set (x := i - (j + (#|s| + k))).
      set (y := if x <? nloc then x else x + nfix).
      have hy : y = (if x <? nloc then x else x + nfix) by reflexivity.
      destruct (Nat.leb_spec j (j + (#|s| + k) + y)); [|lia].
      rw (proj2 (nth_error_None _ _)); [lia|].
      destruct (Nat.leb_spec j (nih + i)); [|lia].
      rw (proj2 (nth_error_None s' _)); [lia|].
      cbn [abstract]. rw -hlen.
      destruct (Nat.ltb_spec x nloc) as [hx|hx]; subst y.
      + destruct (Nat.leb_spec (j + k + nloc) (j + (#|s| + k) + x - #|s|)); [lia|]. cbn.
        rw /abstract_var.
        destruct (Nat.ltb_spec (j + (#|s| + k) + x - #|s|) (j + k)); [lia|].
        destruct (Nat.ltb_spec (j + (#|s| + k) + x - #|s|) (j + k + nloc)); [|lia].
        do 3 f_equal. lia.
      + destruct (Nat.leb_spec (j + k + nloc) (j + (#|s| + k) + (x + nfix) - #|s|)); [|lia].
        destruct (Nat.ltb_spec (j + (#|s| + k) + (x + nfix) - #|s|) (j + k + nloc + nfix)); [lia|]. cbn.
        rw /abstract_var.
        destruct (Nat.ltb_spec (j + (#|s| + k) + (x + nfix) - #|s|) (j + k)); [lia|].
        destruct (Nat.ltb_spec (j + (#|s| + k) + (x + nfix) - #|s|) (j + k + nloc)); [lia|].
        do 3 f_equal. lia.
  Qed.

  Definition SubstP (w : term) : Prop :=
    forall j f d2 d3 stk, (forall i, f i = shiftn (j + (#|s| + k)) unabs_ren i) ->
      d2 = j + k -> d3 = j + (#|s| + k) ->
      abs d2 stk (subst s j (rename f w)) = Some (mkApps (subst s' j (lift nih d3 w)) stk).

  Lemma subst_list j f l : All SubstP l -> (forall i, f i = shiftn (j + (#|s| + k)) unabs_ren i) ->
    map_option_out (map (abs (j + k) []) (map (subst s j) (map (rename f) l))) =
    Some (map (subst s' j) (map (lift nih (j + (#|s| + k))) l)).
  Proof.
    intros hl hf. rw !map_map. apply map_option_out_map_eq.
    eapply All_impl; [exact hl|]. cbn. intros x ih. exact (ih j f _ _ [] hf eq_refl eq_refl).
  Qed.

  Lemma abstract_subst_gen w : SubstP w.
  Proof.
    induction w using term_forall_list_ind; intros j f d2 d3 stk hf hd2 hd3; subst d2 d3.
    1: exact (subst_unabs_var j f stk n hf).
    all: have hf1 : forall i, shiftn 1 f i = shiftn (S j + (#|s| + k)) unabs_ren i
           by exact (shiftn_ext_add 1 _ _ _ hf).
    7: { (* tApp *)
      cbn [rename subst lift abstract].
      rw (IHw1 j f _ _ [] hf eq_refl eq_refl) /=.
      rw (IHw2 (S j) _ (S (j + k)) (S (j + (#|s| + k))) [] hf1 eq_refl eq_refl) /=.
      rw (IHw4 j f _ _ [] hf eq_refl eq_refl) /=.
      exact (IHw3 j f _ _ (_ :: stk) hf eq_refl eq_refl). }
    all: cbn [rename subst lift abstract]; try reflexivity.
    - (* tEvar *) rw (subst_list _ _ _ X hf) //.
    - (* tProd *)
      rw (IHw1 j f _ _ [] hf eq_refl eq_refl) /=.
      rw (IHw2 (S j) _ (S (j + k)) (S (j + (#|s| + k))) [] hf1 eq_refl eq_refl) //.
    - (* tLambda *)
      rw (IHw1 j f _ _ [] hf eq_refl eq_refl) /=.
      rw (IHw2 (S j) _ (S (j + k)) (S (j + (#|s| + k))) [] hf1 eq_refl eq_refl) /=.
      rw (IHw3 (S j) _ (S (j + k)) (S (j + (#|s| + k))) [] hf1 eq_refl eq_refl) //.
    - (* tLetIn *)
      rw (IHw1 j f _ _ [] hf eq_refl eq_refl) /= (IHw2 j f _ _ [] hf eq_refl eq_refl) /=.
      rw (IHw3 (S j) _ (S (j + k)) (S (j + (#|s| + k))) [] hf1 eq_refl eq_refl) /=.
      rw (IHw4 (S j) _ (S (j + k)) (S (j + (#|s| + k))) [] hf1 eq_refl eq_refl) //.
    - (* tInd *) rw (subst_list _ _ _ X hf) //.
    - (* tConstruct *) rw (subst_list _ _ _ X hf) //.
    - (* tCase *)
      destruct X as [hpars [hinds [_ hret]]].
      cbn [map_predicate_k map_predicate_shift pparams pindices preturn pcontext].
      rw (subst_list _ _ _ hpars hf) /= (subst_list _ _ _ hinds hf) /=.
      have hfc : forall i, shiftn #|pcontext p| f i = shiftn ((#|pcontext p| + j) + (#|s| + k)) unabs_ren i.
      { intros i. rw (shiftn_ext_add _ _ _ _ hf) Nat.add_assoc //. }
      rw (hret (#|pcontext p| + j) _ (#|pcontext p| + (j + k)) (#|pcontext p| + (j + (#|s| + k))) []
                 hfc ltac:(lia) ltac:(lia)) /=.
      rw (IHw j f _ _ [] hf eq_refl eq_refl) /=.
      rw !map_map.
      rw (map_option_out_map_eq _ (fun br => map_branch_k (subst s') id j (map_branch_k (lift nih) id (j + (#|s| + k)) br))).
      { eapply All_impl; [exact X0|]. cbn. intros br [_ ihb].
        have hfb : forall i, shiftn #|bcontext br| f i = shiftn ((#|bcontext br| + j) + (#|s| + k)) unabs_ren i.
        { intros i. rw (shiftn_ext_add _ _ _ _ hf) Nat.add_assoc //. }
        rw (ihb (#|bcontext br| + j) _ (#|bcontext br| + (j + k)) (#|bcontext br| + (j + (#|s| + k))) []
                   hfb ltac:(lia) ltac:(lia)) //. }
      cbn [obind]. rw /map_predicate_k /= !map_map. reflexivity.
    - (* tProj *)
      rw (subst_list _ _ _ X hf) /= (IHw j f _ _ [] hf eq_refl eq_refl) //.
    - (* tFix *)
      rw !map_map !length_map.
      rw (map_option_out_map_eq _ (fun d => map_def (subst s' j) (subst s' (#|m| + j))
                 (map_def (lift nih (j + (#|s| + k))) (lift nih (#|m| + (j + (#|s| + k)))) d))).
      { eapply All_impl; [exact X|]. cbn. intros d [iht ihb].
        have hfb : forall i, shiftn #|m| f i = shiftn ((#|m| + j) + (#|s| + k)) unabs_ren i.
        { intros i. rw (shiftn_ext_add _ _ _ _ hf) Nat.add_assoc //. }
        rw (iht j f _ _ [] hf eq_refl eq_refl) /=.
        rw (ihb (#|m| + j) _ (#|m| + (j + k)) (#|m| + (j + (#|s| + k))) [] hfb ltac:(lia) ltac:(lia)) //. }
      reflexivity.
    - (* tCoFix *)
      rw !map_map !length_map.
      rw (map_option_out_map_eq _ (fun d => map_def (subst s' j) (subst s' (#|m| + j))
                 (map_def (lift nih (j + (#|s| + k))) (lift nih (#|m| + (j + (#|s| + k)))) d))).
      { eapply All_impl; [exact X|]. cbn. intros d [iht ihb].
        have hfb : forall i, shiftn #|m| f i = shiftn ((#|m| + j) + (#|s| + k)) unabs_ren i.
        { intros i. rw (shiftn_ext_add _ _ _ _ hf) Nat.add_assoc //. }
        rw (iht j f _ _ [] hf eq_refl eq_refl) /=.
        rw (ihb (#|m| + j) _ (#|m| + (j + k)) (#|m| + (j + (#|s| + k))) [] hfb ltac:(lia) ltac:(lia)) //. }
      reflexivity.
    - (* tPrim *)
      destruct p as [? []]; cbn; try reflexivity.
      destruct X as [hty [hdef hval]].
      rw (hty j f _ _ [] hf eq_refl eq_refl) /= (hdef j f _ _ [] hf eq_refl eq_refl) /=.
      rw (subst_list _ _ _ hval hf) //.
  Qed.

  (** Substituting abstractions into the canonical preimage. *)
  Lemma abstract_subst_clean w :
    abs k [] (subst s 0 (unabs (#|s| + k) w)) = Some (subst s' 0 (lift nih (#|s| + k) w)).
  Proof. exact (abstract_subst_gen w 0 _ _ _ [] (fun i => eq_refl) eq_refl eq_refl). Qed.
End AbsSubst.



Lemma lift_context_lift_context_le j c L Γ : c <= L ->
  lift_context j c (lift_context L 0 Γ) = lift_context (j + L) 0 Γ.
Proof.
  intros hc. induction Γ as [|d Γ IH]; [reflexivity|].
  change (d :: Γ) with (Γ ,, d). rw !lift_context_snoc IH lift_context_length.
  f_equal. rw /lift_decl compose_map_decl. apply map_decl_ext. intros t.
  cbn. apply simpl_lift; lia.
Qed.

Lemma map_annot_k_lift_rename j c a :
  map_annot_k (lift j) c a = map_annot_shift rename shiftn (lift_renaming j c) a.
Proof.
  rw /map_annot_k /map_annot_shift /=. rw !lift_rename. f_equal.
  apply rename_ext. intros i. rw shiftn_lift_renaming //.
Qed.

Lemma lift_app_spine j c Δ s T args :
  map (map_annot_k (lift j) c) (app_spine Δ s T args) =
  app_spine (lift_context j c Δ) s (lift j (#|Δ| + c) T) (map (lift j c) args).
Proof.
  rw (map_ext _ _ _ (map_annot_k_lift_rename j c)) rename_app_spine rename_context_lift_context.
  f_equal.
  - rw lift_rename. apply rename_ext. intros i. rw shiftn_lift_renaming //.
  - apply map_ext. intros x. rw lift_rename //.
Qed.





Lemma erase_sort_eq s1 s2 : Sort.is_propositional s1 = Sort.is_propositional s2 -> erase_sort s1 = erase_sort s2.
Proof. rw /erase_sort. intros ->. reflexivity. Qed.

Lemma map_eq_nth {A B} (f : A -> B) l1 l2 : #|l1| = #|l2| ->
  (forall p a1 a2, nth_error l1 p = Some a1 -> nth_error l2 p = Some a2 -> f a1 = f a2) ->
  map f l1 = map f l2.
Proof.
  induction l1 as [|a l1 IH] in l2 |- *; destruct l2 as [|b l2]; cbn; try discriminate; [reflexivity|].
  intros hl h. f_equal; [exact (h 0 a b eq_refl eq_refl)|].
  apply IH; [lia|]. intros p a1 a2 h1 h2. exact (h (S p) a1 a2 h1 h2).
Qed.

Lemma nth_error_firstn_lt {A} n (l : list A) i : i < n -> nth_error (firstn n l) i = nth_error l i.
Proof.
  induction n as [|n IH] in l, i |- *; [lia|]. destruct l as [|a l]; [reflexivity|].
  destruct i as [|i]; [reflexivity|]. cbn. intros h. apply IH. lia.
Qed.

(** An application spine along a telescope of assumptions, as long as the
    telescope, keeps its arguments. *)
Lemma app_spine_tel_args Δt s T σ args :
  Forall (fun d => d.(decl_body) = None) Δt -> #|args| = #|Δt| ->
  map aa_arg (app_spine_tel Δt s T σ args) = args.
Proof.
  induction Δt as [|d Δt IH] in σ, args |- *; intros hd hl; destruct args as [|a args]; cbn in hl |- *;
    try discriminate; try reflexivity.
  inversion hd as [|? ? hb hd']; subst. rw hb /=. f_equal. apply IH; [exact hd'|lia].
Qed.

Lemma app_spine_args Δ s T args :
  Forall (fun d => d.(decl_body) = None) Δ -> #|args| = #|Δ| ->
  map aa_arg (app_spine Δ s T args) = args.
Proof.
  intros hd hl. apply app_spine_tel_args; [apply Forall_rev; exact hd|rw List.length_rev //].
Qed.

Lemma lift_context_assumptions n k Δ :
  Forall (fun d => d.(decl_body) = None) Δ -> Forall (fun d => d.(decl_body) = None) (lift_context n k Δ).
Proof.
  induction Δ as [|d Δ IH]; [constructor|]. intros h. inversion h as [|? ? hb h']; subst.
  change (d :: Δ) with (Δ ,, d). rw lift_context_snoc. constructor; [|exact (IH h')].
  rw /lift_decl /map_decl /= hb //.
Qed.



(** ** The syntactic properties of a call handler, bundled *)

Record CallSyn (nloc nfix nih : nat) (call : nat -> nat -> list app_annot -> option term)
    (n1 : nat -> nat) : Prop := {
  cs_short : forall k k' stk, #|stk| <= n1 k' -> call k k' stk = None;
  cs_app : forall k k' stk stk2, n1 k' < #|stk| ->
    call k k' (stk ++ stk2) = option_map (fun r => mkApps r stk2) (call k k' stk);
  cs_head : forall k k' stk r, call k k' stk = Some r ->
    exists q args, q < nih /\ r = mkApps (tRel (k + q)) args;
  cs_inj : forall k k1 k2 stk1 stk2 r1 r2, call k k1 stk1 = Some r1 -> call k k2 stk2 = Some r2 ->
    erase r1 = erase r2 -> k1 = k2 /\ map erase_annot stk1 = map erase_annot stk2;
  cs_lift : forall j c k k' stk r, c <= k -> call k k' stk = Some r ->
    call (j + k) k' (map (map_annot_k (lift j) c) stk) = Some (lift j c r) }.

Lemma no_call_syn nloc nfix nih : CallSyn nloc nfix nih no_call (fun _ => 0).
Proof. split; cbn; intros; first [reflexivity|discriminate]. Qed.



(** An abstracted term that is neither an application nor a variable comes
    from a kept head with the same head constructor. *)
Lemma abs_atom nloc nfix nih call n1 k body t' : CallSyn nloc nfix nih call n1 ->
  abstract nloc nfix nih call k [] body = Some t' -> isApp t' = false -> head_tag t' <> 0 ->
  plain_head nloc nfix k body /\ head_tag body = head_tag t'.
Proof.
  intros hcs e hna hnr.
  destruct (abstract_spine _ _ _ _ _ _ _ _ e) as [[h [args [h' [args' [et [hp [eh [hl er]]]]]]]]|
                                                [i [args [args' [et [hf [hl ec]]]]]]].
  - rw app_nil_r in er. subst t'.
    have ha : args' = [] by (apply (mkApps_nil_of_noapp h'); rw hna //).
    subst args'. inversion hl. subst args body. cbn in *.
    split; [exact hp|]. exact (eq_sym (abstract_plain_tag _ _ _ _ _ _ _ hp eh)).
  - exfalso. destruct (cs_head _ _ _ _ _ hcs _ _ _ _ ec) as [q [argsq [_ ->]]].
    destruct argsq as [|a argsq] using rev_ind; [exact (hnr eq_refl)|].
    rw mkApps_app in hna. discriminate hna.
Qed.
