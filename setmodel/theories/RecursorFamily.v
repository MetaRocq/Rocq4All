(* Distributed under the terms of the MIT license. *)
(** Read translated Lean recursor signatures before closing their bodies.
    [products] lists binders from the outside in. Each binder type stays
    in its own scope, including the dependencies on earlier parameters.
    This reader produces data for the obligation generator. It does not
    authorize any computation rule. *)
From Stdlib Require Import ssreflect List Bool Lia Sorting.Permutation.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.TemplatePCUIC Require Import TemplateSyntaxEquality.
From MetaRocq.Export Require Import LeanQuotient LeanTranslate LeanListElimination.
Import ListNotations.
Module RecFamily.

Record signature := {
  params : Env.context;
  motives : Env.context;
  minors : Env.context
}.
Definition prefix s := params s ++ motives s ++ minors s.
Definition read_prefix (r : xrec) (ty : term) :=
  let ds := fst (products ty) in
  let after := skipn (xrec_nparams r) ds in
  {| params := firstn (xrec_nparams r) ds;
     motives := firstn (xrec_nmotives r) after;
     minors := firstn (xrec_nminors r) (skipn (xrec_nmotives r) after) |}.

(** [depth] counts all binders after the motives. A result can only
    select a motive, never a field, earlier minor or global constant. *)
Definition target (count depth : nat) (t : term) :=
  match deapp t with
  | (tRel n, args) =>
    if (depth <=? n) && (n <? depth + count)
    then Some (depth + count - S n, args) else None
  | _ => None
  end.

Lemma target_spec count depth t i args :
  target count depth t = Some (i,args) ->
  i < count /\ deapp t = (tRel (depth + count - S i),args).
Proof.
  unfold target. destruct (deapp t) as [hd xs]. destruct hd; try discriminate.
  destruct (_ && _) eqn:ok; [|discriminate].
  apply andb_true_iff in ok as [lo hi]. apply Nat.leb_le in lo. apply Nat.ltb_lt in hi.
  injection 1 as <- <-. split; [lia|]. f_equal. f_equal. lia.
Qed.

Definition same_types (xs ys : Env.context) :=
  forallb2 eqb_template_term (map decl_type xs) (map decl_type ys).

Lemma same_types_spec xs ys : same_types xs ys = true ->
  map decl_type xs = map decl_type ys.
Proof.
  induction xs as [|x xs ih] in ys |- *; destruct ys as [|y ys]; try discriminate; [reflexivity|].
  cbn [same_types map forallb2]. intros [h t]%andb_true_iff.
  destruct (eqb_template_term_spec (decl_type x) (decl_type y)); [|discriminate].
  f_equal; [assumption|now apply ih].
Qed.

Definition member_ok s (j : nat) (r : xrec) (ty : term) :=
  let '(ds,res) := products ty in
  let n := #|prefix s| in let k := xrec_nindices r in
  Nat.eqb (xrec_nparams r) #|params s| &&
  Nat.eqb (xrec_nmotives r) #|motives s| &&
  Nat.eqb (xrec_nminors r) #|minors s| &&
  Nat.eqb #|ds| (n + S k) &&
  same_types (prefix s) (firstn n ds) &&
  match target #|motives s| (#|minors s| + S k) res with
  | Some (i,args) => Nat.eqb i j && forallb2 is_rel (rev (seq 0 (S k))) args
  | None => false
  end.

Fixpoint members_ok s j (rs : list xrec) (tys : list term) :=
  match rs, tys with
  | [], [] => Nat.eqb j #|motives s|
  | r :: rs, t :: tys => member_ok s j r t && members_ok s (S j) rs tys
  | _, _ => false
  end.

Definition read_ordered (rs : list xrec) (tys : list term) :=
  match rs, tys with
  | r :: _, t :: _ =>
     let s := read_prefix r t in if members_ok s 0 rs tys then Some s else None
  | _,_ => None
  end.

Lemma members_spec s j rs tys :
  members_ok s j rs tys = true ->
  #|rs| = #|tys| /\ j + #|rs| = #|motives s| /\
  forall i r ty, nth_error rs i = Some r -> nth_error tys i = Some ty ->
    member_ok s (j+i) r ty = true.
Proof.
  induction rs as [|r rs ih] in j,tys |- *; destruct tys as [|t ts]; try discriminate.
  - cbn. intros e%Nat.eqb_eq. split; [reflexivity|]. split; [lia|].
    intros [|i]; discriminate.
  - cbn [members_ok]. intros [h t']%andb_true_iff.
    destruct (ih _ _ t') as [len [total rest]].
    cbn [length]. split; [lia|]. split; [lia|].
    intros [|i] a b; cbn [nth_error].
    + injection 1 as <-. injection 1 as <-. now rw Nat.add_0_r.
    + replace (j + S i) with (S j + i) by lia. apply rest.
Qed.

Theorem read_spec rs tys s i r ty :
  read_ordered rs tys = Some s ->
  nth_error rs i = Some r -> nth_error tys i = Some ty ->
  let k := xrec_nindices r in let '(ds,res) := products ty in
  #|rs| = #|tys| /\ #|rs| = #|motives s| /\ i < #|motives s| /\
  #|ds| = #|prefix s| + S k /\
  map decl_type (prefix s) = map decl_type (firstn #|prefix s| ds) /\
  deapp res = (tRel (#|minors s| + S k + #|motives s| - S i),
                map rel (rev (seq 0 (S k)))).
Proof.
  assert (read_ok : read_ordered rs tys = Some s -> members_ok s 0 rs tys = true).
  { destruct rs, tys; try discriminate. unfold read_ordered.
    destruct (members_ok _ _ _ _) eqn:h; [|discriminate]. now injection 1 as <-. }
  intros gen hr ht. destruct (members_spec _ _ _ _ (read_ok gen)) as [len [total all]].
  have m := all _ _ _ hr ht. cbn [Nat.add] in m. unfold member_ok in m.
  destruct (products ty) as [ds res].
  repeat rw andb_true_iff in m. destruct m as [[[[_ _] size] types] e].
  destruct (target _ _ _) as [[which args]|] eqn:tar; [|discriminate].
  apply andb_true_iff in e as [eq actuals]. apply Nat.eqb_eq in eq. subst which.
  destruct (target_spec _ _ _ _ _ tar) as [bound result].
  assert (args_eq : forall ns xs, forallb2 is_rel ns xs = true -> xs = map rel ns).
  { intros ns. induction ns as [|n ns ih]; intros [|x xs]; try discriminate; [reflexivity|].
    cbn [forallb2]. intros [ok tail]%andb_true_iff. destruct x; try discriminate.
    apply Nat.eqb_eq in ok. subst. now rw (ih _ tail). }
  apply args_eq in actuals. subst args. apply Nat.eqb_eq in size.
  apply same_types_spec in types. repeat split; assumption.
Qed.

(** In the export, auxiliary recursors can precede their parent or
    another real member. Use the result of the recursor to locate it. *)
Definition entry := (xrec * term)%type.
Definition ordered s (es : list entry) :=
  flat_map (fun j => filter (fun e => member_ok s j e.1 e.2) es)
    (seq 0 #|motives s|).
Definition read (rs : list xrec) (tys : list term) :=
  match rs, tys with
  | r :: _, t :: _ =>
    let es := ordered (read_prefix r t) (combine rs tys) in
    if Nat.eqb #|rs| #|tys| && Nat.eqb #|rs| #|es| then
      match read_ordered (map fst es) (map snd es) with
      | Some s => Some (s, es)
      | None => None
      end
    else None
  | _, _ => None
  end.

Lemma ordered_in s es e : In e (ordered s es) -> In e es.
Proof.
  unfold ordered. intros [i [_ present]]%in_flat_map.
  now apply filter_In in present as [present _].
Qed.

Lemma read_members rs tys s es :
  read rs tys = Some (s,es) ->
  #|rs| = #|tys| /\ #|rs| = #|es| /\ incl es (combine rs tys) /\
  read_ordered (map fst es) (map snd es) = Some s.
Proof.
  destruct rs, tys; try discriminate. unfold read.
  destruct (_ && _) eqn:sizes; [|discriminate].
  destruct (read_ordered _ _) eqn:ok; [|discriminate].
  injection 1 as <- <-. apply andb_true_iff in sizes as [l r].
  apply Nat.eqb_eq in l,r. repeat split; try assumption. intros e. apply ordered_in.
Qed.

Lemma member_at rs tys s es j e :
  read rs tys = Some (s,es) -> nth_error es j = Some e ->
  let k := xrec_nindices e.1 in let '(ds,res) := products e.2 in
  #|es| = #|motives s| /\ j < #|motives s| /\
  map decl_type (prefix s) = map decl_type (firstn #|prefix s| ds) /\
  deapp res = (tRel (#|minors s| + S k + #|motives s| - S j),
                map rel (rev (seq 0 (S k)))).
Proof.
  intros ok atj. destruct (read_members _ _ _ _ ok) as [_ [_ [_ gen]]].
  have h := read_spec _ _ _ j e.1 e.2 gen
    ltac:(now rw nth_error_map atj) ltac:(now rw nth_error_map atj).
  destruct (products e.2) as [ds res]. rw length_map in h. destruct h as [_ [len [lt [_ [ty resq]]]]]. repeat split; assumption.
Qed.

(** A field of function type can contribute an IH with its own
    telescope. Record that telescope along with the actual motive. *)
Record hypothesis := {
  domain : Env.context;
  destination : nat;
  actuals : list term
}.
Definition read_ih count depth (d : Env.context_decl) :=
  let '(ds,res) := products d.(decl_type) in
  match target count (depth + #|ds|) res with
  | Some (i,args) => Some {| domain := ds; destination := i; actuals := args |}
  | None => None
  end.

Fixpoint ihs count depth ds :=
  match ds with
  | [] => Some []
  | d :: rest =>
    match read_ih count depth d, ihs count (S depth) rest with
    | Some h, Some hs => Some (h::hs)
    | _,_ => None
    end
  end.

Record minor := {
  owner : nat;
  constructor_index : nat;
  fields : Env.context;
  hypotheses : list hypothesis;
  conclusion : term
}.

Definition read_minor s (es : list entry) j (d : Env.context_decl) :=
  let '(ds,res) := products d.(decl_type) in
  match target #|motives s| (j + #|ds|) res with
  | Some (i,args) =>
    match rev args, nth_error es i with
    | major :: _, Some (r,_) =>
      match deapp major with
      | (tConstruct _ c _,_) =>
        match nth_error (xrec_rules r) c with
        | Some rule =>
          let n := xru_nfields rule in
          if n <=? #|ds| then
            match ihs #|motives s| (j+n) (skipn n ds) with
            | Some hs => Some {| owner := i; constructor_index := c;
               fields := firstn n ds; hypotheses := hs; conclusion := res |}
            | _ => None
            end
          else None
        | _ => None
        end
      | _ => None
      end
    | _,_ => None
    end
  | _ => None
  end.

Definition read_minors s es := mapi (read_minor s es) (minors s).

(** In particular no exported signature can silently disappear when
    two entries claim the same motive. *)
Theorem read_permutation rs tys s es :
  read rs tys = Some (s,es) -> Permutation es (combine rs tys).
Proof.
  intro ok. destruct (read_members _ _ _ _ ok) as [size [len [sub _]]].
  apply NoDup_Permutation_bis; [|rw length_combine; lia|exact sub].
  apply NoDup_nth_error. intros i j lt eq.
  destruct (nth_error es i) as [e|] eqn:idx; [|apply nth_error_None in idx; lia].
  have hi := member_at _ _ _ _ _ _ ok idx.
  have hj := member_at _ _ _ _ _ _ ok (eq_sym eq).
  destruct (products e.2). destruct hi as [_ [bi [_ a]]], hj as [_ [bj [_ b]]].
  rw a in b. injection b. lia.
Qed.

Lemma ihs_spec count depth ds hs :
  ihs count depth ds = Some hs ->
  #|ds| = #|hs| /\ forall i d h,
    nth_error ds i = Some d -> nth_error hs i = Some h ->
    read_ih count (depth + i) d = Some h.
Proof.
  induction ds as [|d ds ih] in hs,depth |- *.
  - cbn. injection 1 as <-. split; [reflexivity|intros [|i]; discriminate].
  - cbn [ihs]. destruct (read_ih _ _ _) as [h|] eqn:hd; [|discriminate].
    destruct (ihs _ _ _) as [tail|] eqn:ht; [|discriminate].
    injection 1 as <-. destruct (ih _ _ ht) as [len rest].
    split; [cbn; now rw len|]. intros [|i] a b; cbn [nth_error].
    + injection 1 as <-. injection 1 as <-. now rw Nat.add_0_r.
    + replace (depth + S i) with (S depth + i) by lia. apply rest.
Qed.

Lemma read_ih_spec count depth d h :
  read_ih count depth d = Some h ->
  let '(ds,res) := products d.(decl_type) in
  ds = domain h /\ destination h < count /\
  deapp res = (tRel (depth + #|ds| + count - S (destination h)), actuals h).
Proof.
  unfold read_ih. destruct (products _) as [ds res].
  destruct (target _ _ _) as [[i args]|] eqn:tar; [|discriminate].
  injection 1 as <-. split; [reflexivity|exact (target_spec _ _ _ _ _ tar)].
Qed.

Theorem minor_spec s es j d m :
  read_minor s es j d = Some m ->
  let '(ds,res) := products d.(decl_type) in
  exists args major rest ind u cargs r ty rule,
    conclusion m = res /\
    target #|motives s| (j + #|ds|) res = Some (owner m,args) /\
    rev args = major :: rest /\
    deapp major = (tConstruct ind (constructor_index m) u, cargs) /\
    nth_error es (owner m) = Some (r,ty) /\
    nth_error (xrec_rules r) (constructor_index m) = Some rule /\
    #|fields m| = xru_nfields rule /\ fields m = firstn #|fields m| ds /\
    #|ds| = #|fields m| + #|hypotheses m| /\
    ihs #|motives s| (j + #|fields m|) (skipn #|fields m| ds) = Some (hypotheses m).
Proof.
  unfold read_minor. destruct (products _) as [ds res].
  destruct (target _ _ _) as [[i args]|] eqn:tar; [|discriminate].
  destruct (rev args) as [|major rest] eqn:last; [discriminate|].
  destruct (nth_error es i) as [[r ty]|] eqn:mem; [|discriminate].
  destruct (deapp major) as [hd cargs] eqn:ctor. destruct hd; try discriminate.
  destruct (nth_error (xrec_rules r) _) as [rule|] eqn:atc; [|discriminate].
  destruct (_ <=? _) eqn:le; [|discriminate]. apply Nat.leb_le in le.
  destruct (ihs _ _ _) as [hs|] eqn:got; [|discriminate].
  injection 1 as <-. have len := proj1 (ihs_spec _ _ _ _ got). rw length_skipn in len.
  exists args, major, rest, ind, u, cargs, r, ty, rule. cbn [owner conclusion constructor_index fields hypotheses].
  rw length_firstn (Nat.min_l _ _ le).
  repeat split; first [eassumption|lia].
Qed.
End RecFamily.
